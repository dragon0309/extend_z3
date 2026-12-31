#include "util/range_lift.hpp"

#include <gmpxx.h>
#include <z3.h>

#include <algorithm>
#include <atomic>
#include <cctype>
#include <cerrno>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <deque>
#include <filesystem>
#include <fstream>
#include <functional>
#include <iterator>
#include <limits>
#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <queue>
#include <random>
#include <set>
#include <sstream>
#include <stdexcept>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <utility>

#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

namespace util::rangelift
{
namespace
{

using clk = std::chrono::steady_clock;

// ---------------------------------------------------------------------------
// Polynomials over atoms (integer leaves of Poly terms)
// ---------------------------------------------------------------------------

using Mono = std::vector<int>;          // sorted atom ids; a power repeats the id
using Poly = std::map<Mono, mpz_class>; // monomial -> non-zero coefficient

constexpr std::size_t max_poly_terms = 20000;
constexpr unsigned max_power = 16;

// The scripts given to Singular compute in the dp order over the integers,
// where Singular does not notice an exponent that outgrows its field, which
// can be as narrow as 16 bits. The scripts therefore set
// "degBound = singular_degree_bound", and are not run when a polynomial they
// contain has a larger total degree. Singular then drops every S-polynomial
// whose degree is above the bound before it works on it; it never drops a
// generator, hence the test on the input. Every element of its working basis
// so has a total degree of at most the bound. The S-polynomial of two of them
// has one of at most twice the bound, 65,534, and in the dp order a reduction
// does not raise the total degree: no exponent reaches 65,536. A basis that
// the bound cut short still consists of elements of the ideal, which is all
// that the facts taken from it need.
constexpr std::size_t singular_degree_bound = 32767;

bool within_singular_degree_bound(const Poly &p)
{
    for (const auto &[mono, coeff] : p)
        if (mono.size() > singular_degree_bound)
            return false;
    return true;
}

struct Unsupported : std::runtime_error
{
    using std::runtime_error::runtime_error;
};

void add_scaled(Poly &target, const Poly &other, long factor)
{
    for (const auto &[mono, coeff] : other)
    {
        auto it = target.find(mono);
        if (it == target.end())
        {
            target.emplace(mono, coeff * factor);
            continue;
        }
        it->second += coeff * factor;
        if (it->second == 0)
            target.erase(it);
    }
}

Poly poly_mul(const Poly &a, const Poly &b)
{
    Poly result;
    for (const auto &[m1, c1] : a)
        for (const auto &[m2, c2] : b)
        {
            Mono mono;
            mono.reserve(m1.size() + m2.size());
            std::merge(m1.begin(), m1.end(), m2.begin(), m2.end(),
                       std::back_inserter(mono));
            mpz_class coeff = c1 * c2;
            auto it = result.find(mono);
            if (it == result.end())
                result.emplace(std::move(mono), std::move(coeff));
            else
            {
                it->second += coeff;
                if (it->second == 0)
                    result.erase(it);
            }
        }
    if (result.size() > max_poly_terms)
        throw Unsupported("polynomial too large");
    return result;
}

Poly poly_const(const mpz_class &value)
{
    Poly p;
    if (value != 0)
        p.emplace(Mono{}, value);
    return p;
}

Poly poly_atom(int atom)
{
    Poly p;
    p.emplace(Mono{atom}, mpz_class(1));
    return p;
}

std::optional<mpz_class> poly_constant(const Poly &p)
{
    if (p.empty())
        return mpz_class(0);
    if (p.size() == 1 && p.begin()->first.empty())
        return p.begin()->second;
    return std::nullopt;
}

std::vector<int> poly_vars(const Poly &p)
{
    std::vector<int> vars;
    for (const auto &[mono, coeff] : p)
        vars.insert(vars.end(), mono.begin(), mono.end());
    std::sort(vars.begin(), vars.end());
    vars.erase(std::unique(vars.begin(), vars.end()), vars.end());
    return vars;
}

// Coefficients reduced to (-n/2, n/2]; the result differs from p by a multiple of n.
Poly reduce_mod(const Poly &p, const mpz_class &n)
{
    Poly out;
    const mpz_class half = n / 2;
    for (const auto &[mono, coeff] : p)
    {
        mpz_class r;
        mpz_fdiv_r(r.get_mpz_t(), coeff.get_mpz_t(), n.get_mpz_t());
        if (r > half)
            r -= n;
        if (r != 0)
            out.emplace(mono, std::move(r));
    }
    return out;
}

// Equal for polynomials that differ by a non-zero constant factor.
std::string normal_key(const Poly &p)
{
    if (p.empty())
        return std::string();
    mpz_class g = 0;
    for (const auto &[mono, coeff] : p)
        mpz_gcd(g.get_mpz_t(), g.get_mpz_t(), coeff.get_mpz_t());
    const bool flip = p.begin()->second < 0;
    std::string key;
    for (const auto &[mono, coeff] : p)
    {
        for (int v : mono)
        {
            key += std::to_string(v);
            key += '.';
        }
        mpz_class q;
        mpz_divexact(q.get_mpz_t(), coeff.get_mpz_t(), g.get_mpz_t());
        if (flip)
            q = -q;
        key += ':';
        key += q.get_str();
        key += ';';
    }
    return key;
}

mpz_class pow2(unsigned long k)
{
    mpz_class r;
    mpz_ui_pow_ui(r.get_mpz_t(), 2, k);
    return r;
}

mpz_class abs_value(const mpz_class &x)
{
    return x < 0 ? mpz_class(-x) : x;
}

// ---------------------------------------------------------------------------
// Intervals
// ---------------------------------------------------------------------------

struct Interval
{
    mpz_class lo;
    mpz_class hi;
};

Interval iv_mul(const Interval &a, const Interval &b)
{
    const mpz_class p[4] = {a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi};
    Interval r{p[0], p[0]};
    for (const mpz_class &x : p)
    {
        if (x < r.lo)
            r.lo = x;
        if (x > r.hi)
            r.hi = x;
    }
    return r;
}

Interval term_interval(const Mono &mono, const mpz_class &coeff,
                       const std::vector<Interval> &bounds)
{
    Interval t{coeff, coeff};
    for (int v : mono)
        t = iv_mul(t, bounds[v]);
    return t;
}

Interval poly_interval(const Poly &p, const std::vector<Interval> &bounds)
{
    Interval r{0, 0};
    for (const auto &[mono, coeff] : p)
    {
        const Interval t = term_interval(mono, coeff, bounds);
        r.lo += t.lo;
        r.hi += t.hi;
    }
    return r;
}

bool strictly_inside(const Interval &iv, const mpz_class &n)
{
    return -n < iv.lo && iv.hi < n;
}

// ---------------------------------------------------------------------------
// Extended intervals: an end may be infinite. Used by the bound inference for
// the Int constants in collect().
// ---------------------------------------------------------------------------

struct XVal
{
    int inf = 0; // -1: -infinity, +1: +infinity, 0: the finite value v
    mpz_class v = 0;
};

bool xv_less(const XVal &a, const XVal &b)
{
    if (a.inf != b.inf)
        return a.inf < b.inf;
    return a.inf == 0 && a.v < b.v;
}

XVal xv_mul(const XVal &a, const XVal &b)
{
    if ((a.inf == 0 && a.v == 0) || (b.inf == 0 && b.v == 0))
        return XVal{0, 0}; // 0 * infinity = 0 for interval end points
    if (a.inf == 0 && b.inf == 0)
        return XVal{0, a.v * b.v};
    const int sa = a.inf != 0 ? a.inf : sgn(a.v);
    const int sb = b.inf != 0 ? b.inf : sgn(b.v);
    return XVal{sa * sb, 0};
}

struct XIv
{
    std::optional<mpz_class> lo; // nullopt: -infinity
    std::optional<mpz_class> hi; // nullopt: +infinity
};

XVal xlo(const XIv &a) { return a.lo ? XVal{0, *a.lo} : XVal{-1, 0}; }
XVal xhi(const XIv &a) { return a.hi ? XVal{0, *a.hi} : XVal{1, 0}; }

XIv x_point(const mpz_class &c) { return XIv{c, c}; }

bool x_empty(const XIv &a) { return a.lo && a.hi && *a.lo > *a.hi; }

bool x_finite(const XIv &a) { return a.lo && a.hi; }

XIv x_add(const XIv &a, const XIv &b)
{
    XIv r;
    if (a.lo && b.lo)
        r.lo = *a.lo + *b.lo;
    if (a.hi && b.hi)
        r.hi = *a.hi + *b.hi;
    return r;
}

XIv x_neg(const XIv &a)
{
    XIv r;
    if (a.hi)
        r.lo = -*a.hi;
    if (a.lo)
        r.hi = -*a.lo;
    return r;
}

// Finite ends of more than x_max_bits bits are widened (sound): repeated
// products would otherwise double the size of the numbers each time. A lower
// end above 2^x_max_bits becomes 2^x_max_bits and an upper end below
// -2^x_max_bits becomes -2^x_max_bits, so the sign is kept; the other ends
// become infinite.
constexpr std::size_t x_max_bits = 4096;

void x_cap(XIv &a)
{
    static const mpz_class limit = pow2(x_max_bits);
    if (a.lo && mpz_sizeinbase(a.lo->get_mpz_t(), 2) > x_max_bits)
    {
        if (*a.lo > 0)
            a.lo = limit;
        else
            a.lo.reset();
    }
    if (a.hi && mpz_sizeinbase(a.hi->get_mpz_t(), 2) > x_max_bits)
    {
        if (*a.hi < 0)
            a.hi = mpz_class(-limit);
        else
            a.hi.reset();
    }
}

// The exact range of x^k for x in a (k >= 1), with the ends widened as in
// x_cap. A power of more than about x_max_bits bits is not computed: its sign
// is known, so it is a lower end of 2^x_max_bits or an upper end of
// -2^x_max_bits, or infinite.
XIv x_pow(const XIv &a, std::size_t k)
{
    static const mpz_class limit = pow2(x_max_bits);
    if (k == 1)
        return a;
    // c^k; nullopt: |c^k| >= 2^x_max_bits (|c| >= 2)
    const auto power = [&](const mpz_class &c) -> std::optional<mpz_class>
    {
        const mpz_class m = abs_value(c);
        if (m <= 1)
            return mpz_class(c < 0 && k % 2 == 1 ? -1 : (m == 0 ? 0 : 1));
        if ((mpz_sizeinbase(m.get_mpz_t(), 2) - 1) * k >= x_max_bits)
            return std::nullopt;
        mpz_class r;
        mpz_pow_ui(r.get_mpz_t(), c.get_mpz_t(), k);
        return r;
    };
    // an end of the result from the power of an end (sign: of that power)
    const auto low = [&](const mpz_class &c, int sign) -> std::optional<mpz_class>
    {
        const std::optional<mpz_class> p = power(c);
        if (p)
            return p;
        if (sign > 0)
            return limit;
        return std::nullopt;
    };
    const auto high = [&](const mpz_class &c, int sign) -> std::optional<mpz_class>
    {
        const std::optional<mpz_class> p = power(c);
        if (p)
            return p;
        if (sign < 0)
            return mpz_class(-limit);
        return std::nullopt;
    };
    XIv r;
    if (k % 2 == 1)
    {
        // increasing
        if (a.lo)
            r.lo = low(*a.lo, sgn(*a.lo));
        if (a.hi)
            r.hi = high(*a.hi, sgn(*a.hi));
    }
    else if (a.lo && *a.lo >= 0)
    {
        r.lo = low(*a.lo, 1);
        if (a.hi)
            r.hi = high(*a.hi, 1);
    }
    else if (a.hi && *a.hi <= 0)
    {
        r.lo = low(*a.hi, 1);
        if (a.lo)
            r.hi = high(*a.lo, 1);
    }
    else
    {
        // the range contains 0
        r.lo = mpz_class(0);
        if (a.lo && a.hi)
            r.hi = high(std::max(abs_value(*a.lo), abs_value(*a.hi)), 1);
    }
    x_cap(r);
    return r;
}

XIv x_mul(const XIv &a0, const XIv &b0)
{
    XIv a = a0;
    XIv b = b0;
    x_cap(a);
    x_cap(b);
    const XVal p[4] = {xv_mul(xlo(a), xlo(b)), xv_mul(xlo(a), xhi(b)),
                       xv_mul(xhi(a), xlo(b)), xv_mul(xhi(a), xhi(b))};
    XVal lo = p[0], hi = p[0];
    for (const XVal &x : p)
    {
        if (xv_less(x, lo))
            lo = x;
        if (xv_less(hi, x))
            hi = x;
    }
    XIv r;
    if (lo.inf == 0)
        r.lo = lo.v;
    if (hi.inf == 0)
        r.hi = hi.v;
    x_cap(r);
    return r;
}

XIv x_hull(const XIv &a, const XIv &b)
{
    XIv r;
    if (a.lo && b.lo)
        r.lo = std::min(*a.lo, *b.lo);
    if (a.hi && b.hi)
        r.hi = std::max(*a.hi, *b.hi);
    return r;
}

XIv x_meet(const XIv &a, const XIv &b)
{
    XIv r = a;
    if (b.lo && (!r.lo || *b.lo > *r.lo))
        r.lo = b.lo;
    if (b.hi && (!r.hi || *b.hi < *r.hi))
        r.hi = b.hi;
    return r;
}

bool x_same(const XIv &a, const XIv &b)
{
    return a.lo == b.lo && a.hi == b.hi;
}

std::string x_string(const XIv &a)
{
    return "[" + (a.lo ? a.lo->get_str() : std::string("-inf")) + ", " +
           (a.hi ? a.hi->get_str() : std::string("+inf")) + "]";
}

// Atom ranges: a vector, optionally overridden (inside an ite branch) by the
// ranges narrowed with the branch condition; views nest for nested ite.
struct XView
{
    const std::vector<XIv> *base = nullptr;
    const XView *parent = nullptr;
    std::map<int, XIv> own;
    unsigned level = 0; // number of enclosing branch views
    // ranges of the terms evaluated in this view (a term DAG shares subterms)
    mutable std::unordered_map<Z3_ast, XIv> memo;

    const XIv &at(int v) const
    {
        static const XIv unbounded;
        auto it = own.find(v);
        if (it != own.end())
            return it->second;
        if (parent)
            return parent->at(v);
        // an atom created after the ranges were set up: no range
        return static_cast<std::size_t>(v) < base->size() ? (*base)[v] : unbounded;
    }
};

// The range of coeff * mono. A monomial lists an atom once per power: up to
// x_small_degree atoms it is evaluated factor by factor, a longer one by the
// exact power of each atom (x_pow), in steps that do not grow with the degree.
constexpr std::size_t x_small_degree = 64;

template <class Get>
XIv x_mono(const Mono &mono, const mpz_class &coeff, const Get &get)
{
    XIv t = x_point(coeff);
    if (mono.size() <= x_small_degree)
    {
        for (int v : mono)
            t = x_mul(t, get(v));
        return t;
    }
    for (std::size_t i = 0; i < mono.size();)
    {
        std::size_t j = i + 1;
        while (j < mono.size() && mono[j] == mono[i])
            ++j;
        t = x_mul(t, x_pow(get(mono[i]), j - i));
        i = j;
    }
    return t;
}

XIv x_term(const Mono &mono, const mpz_class &coeff, const XView &B)
{
    return x_mono(mono, coeff, [&](int v) -> const XIv & { return B.at(v); });
}

XIv x_poly(const Poly &p, const XView &B)
{
    XIv r = x_point(0);
    for (const auto &[mono, coeff] : p)
        r = x_add(r, x_term(mono, coeff, B));
    return r;
}

// The sum of term ranges with the number of infinite ends, so that the range
// of "all terms but one" is available for every term.
struct XSum
{
    mpz_class lo = 0, hi = 0;
    std::size_t lo_inf = 0, hi_inf = 0;
    void add(const XIv &t)
    {
        if (t.lo)
            lo += *t.lo;
        else
            ++lo_inf;
        if (t.hi)
            hi += *t.hi;
        else
            ++hi_inf;
    }
    XIv without(const XIv &t) const
    {
        XIv r;
        if (lo_inf == (t.lo ? 0u : 1u))
            r.lo = lo - (t.lo ? *t.lo : mpz_class(0));
        if (hi_inf == (t.hi ? 0u : 1u))
            r.hi = hi - (t.hi ? *t.hi : mpz_class(0));
        return r;
    }
};

mpz_class cdiv_q(const mpz_class &a, const mpz_class &b)
{
    mpz_class q;
    mpz_cdiv_q(q.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
    return q;
}

mpz_class fdiv_q(const mpz_class &a, const mpz_class &b)
{
    mpz_class q;
    mpz_fdiv_q(q.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
    return q;
}

// ---------------------------------------------------------------------------
// z3 helpers
// ---------------------------------------------------------------------------

std::string decl_name(const z3::expr &e)
{
    return e.decl().name().str();
}

bool is_uninterpreted_const(const z3::expr &e)
{
    return e.is_app() && e.num_args() == 0 &&
           e.decl().decl_kind() == Z3_OP_UNINTERPRETED;
}

bool is_uninterpreted_app(const z3::expr &e, const char *name, unsigned arity)
{
    return e.is_app() && e.num_args() == arity &&
           e.decl().decl_kind() == Z3_OP_UNINTERPRETED && decl_name(e) == name;
}

bool is_eqp(const z3::expr &e)
{
    return is_uninterpreted_app(e, "eqP", 2);
}

// The Int value of a Poly term without indeterminates, as an Int term:
// (PConst t) is t, and PNeg, PAdd, PSub and PMul of such terms are the
// integer operations. Nothing for any other term, one with a PVar included,
// or when the term, written as a tree, has more nodes than `budget`.
std::optional<z3::expr> constant_poly_value(const z3::expr &e, unsigned &budget)
{
    if (budget == 0)
        return std::nullopt;
    --budget;
    if (is_uninterpreted_const(e) || !e.is_app())
        return std::nullopt;
    const std::string name = decl_name(e);
    if (name == "PConst" && e.num_args() == 1)
        return e.arg(0).get_sort().is_int() ? std::optional<z3::expr>(e.arg(0))
                                            : std::nullopt;
    if (name == "PNeg" && e.num_args() == 1)
    {
        const std::optional<z3::expr> a = constant_poly_value(e.arg(0), budget);
        return a ? std::optional<z3::expr>(-*a) : std::nullopt;
    }
    if (e.num_args() != 2 || (name != "PAdd" && name != "PSub" && name != "PMul"))
        return std::nullopt;
    const std::optional<z3::expr> a = constant_poly_value(e.arg(0), budget);
    if (!a)
        return std::nullopt;
    const std::optional<z3::expr> b = constant_poly_value(e.arg(1), budget);
    if (!b)
        return std::nullopt;
    return name == "PAdd" ? *a + *b : name == "PSub" ? *a - *b : *a * *b;
}

// The two sides of an equation between integers: (= a b) over Int, or
// (eqP A B) when neither side has an indeterminate.
std::optional<std::pair<z3::expr, z3::expr>> int_equation(const z3::expr &e)
{
    if (!e.is_app() || e.num_args() != 2)
        return std::nullopt;
    if (e.decl().decl_kind() == Z3_OP_EQ && e.arg(0).get_sort().is_int())
        return std::make_pair(e.arg(0), e.arg(1));
    if (!is_eqp(e))
        return std::nullopt;
    unsigned budget = 1000;
    const std::optional<z3::expr> a = constant_poly_value(e.arg(0), budget);
    const std::optional<z3::expr> b = constant_poly_value(e.arg(1), budget);
    if (!a || !b)
        return std::nullopt;
    return std::make_pair(*a, *b);
}

// k for (eqmodPk A B M1 ... Mk), else 0.
unsigned eqmod_arity(const z3::expr &e)
{
    if (!e.is_app() || e.decl().decl_kind() != Z3_OP_UNINTERPRETED)
        return 0;
    const std::string name = decl_name(e);
    if (name.size() != 7 || name.compare(0, 6, "eqmodP") != 0 ||
        name[6] < '1' || name[6] > '4')
        return 0;
    const unsigned k = static_cast<unsigned>(name[6] - '0');
    return e.num_args() == k + 2 ? k : 0;
}

// (bv2nat t), (bv2int t), (ubv_to_int t): unsigned; (sbv_to_int t): signed.
bool is_bv_to_int(const z3::expr &e, bool &is_signed)
{
    if (!e.is_app() || e.num_args() != 1 || !e.get_sort().is_int() ||
        !e.arg(0).get_sort().is_bv())
        return false;
    switch (e.decl().decl_kind())
    {
    case Z3_OP_BV2INT:
        is_signed = false;
        return true;
    case Z3_OP_SBV2INT:
        is_signed = true;
        return true;
    default:
        break;
    }
    const std::string name = decl_name(e);
    if (name == "bv2nat" || name == "bv2int" || name == "ubv_to_int")
    {
        is_signed = false;
        return true;
    }
    if (name == "sbv_to_int")
    {
        is_signed = true;
        return true;
    }
    return false;
}

mpz_class numeral_value(const z3::expr &e)
{
    mpz_class value;
    if (value.set_str(Z3_get_numeral_string(e.ctx(), e), 10) != 0)
        throw Unsupported("numeral " + e.to_string());
    return value;
}

bool small_numeral(const z3::expr &e, unsigned limit, unsigned &out)
{
    if (!e.is_numeral() || !e.get_sort().is_int())
        return false;
    const mpz_class v = numeral_value(e);
    if (v < 0 || v > limit)
        return false;
    out = static_cast<unsigned>(v.get_ui());
    return true;
}

void flatten_and(const z3::expr &e, std::vector<z3::expr> &out)
{
    if (e.is_app() && e.decl().decl_kind() == Z3_OP_AND)
    {
        for (unsigned i = 0; i < e.num_args(); ++i)
            flatten_and(e.arg(i), out);
        return;
    }
    out.push_back(e);
}

// true if an uninterpreted constant of sort Int occurs in one of the terms
bool has_int_constant(const std::vector<z3::expr> &terms)
{
    std::unordered_set<Z3_ast> seen;
    std::vector<z3::expr> todo(terms.begin(), terms.end());
    while (!todo.empty())
    {
        const z3::expr e = todo.back();
        todo.pop_back();
        if (!seen.insert(e).second)
            continue;
        if (is_uninterpreted_const(e))
        {
            if (e.get_sort().is_int())
                return true;
            continue;
        }
        if (e.is_app())
            for (unsigned i = 0; i < e.num_args(); ++i)
                todo.push_back(e.arg(i));
    }
    return false;
}

z3::expr mk_num(z3::context &ctx, const mpz_class &v)
{
    return ctx.int_val(v.get_str().c_str());
}

// ---------------------------------------------------------------------------
// Singular executable
// ---------------------------------------------------------------------------

struct SingularRun
{
    bool started = false;
    bool timed_out = false;
    int exit_status = -1;
    std::vector<std::string> lines;
};

// True when Singular reported an error during the run. Singular goes on with
// the next statement after one that failed, and a variable that the failed
// statement was to assign keeps its old value: what such a run prints for one
// ideal can be the result of the ideal before it. An error is printed as
// "   ? ..."; the lines of a run are kept without white space.
bool reported_error(const SingularRun &run)
{
    for (const std::string &line : run.lines)
        if (!line.empty() && line[0] == '?')
            return true;
    return false;
}

// An anonymous in-memory file with the given contents (close-on-exec); a
// child reads it as /proc/self/fd/3 after dup2(fd, 3). Nothing is left behind
// when the solver is killed.
int memory_file(const std::string &contents)
{
    const int fd = static_cast<int>(::memfd_create("rangelift", MFD_CLOEXEC));
    if (fd < 0)
        return -1;
    const char *data = contents.data();
    std::size_t left = contents.size();
    while (left > 0)
    {
        const ssize_t n = ::write(fd, data, left);
        if (n < 0)
        {
            if (errno == EINTR)
                continue;
            ::close(fd);
            return -1;
        }
        data += n;
        left -= static_cast<std::size_t>(n);
    }
    return fd;
}

constexpr const char *child_input_path = "/proc/self/fd/3";

// Absolute path of an executable, so that the child only needs execv (which
// is async-signal-safe) between fork and exec.
std::string resolve_executable(const std::string &name)
{
    if (name.find('/') != std::string::npos)
        return name;
    const char *env = std::getenv("PATH");
    const std::string dirs = env ? env : "/usr/local/bin:/usr/bin:/bin";
    std::size_t start = 0;
    while (start <= dirs.size())
    {
        std::size_t end = dirs.find(':', start);
        if (end == std::string::npos)
            end = dirs.size();
        const std::string dir = end > start ? dirs.substr(start, end - start) : ".";
        const std::string candidate = dir + "/" + name;
        if (::access(candidate.c_str(), X_OK) == 0)
            return candidate;
        start = end + 1;
    }
    return name;
}

SingularRun run_singular(const std::string &exe, const std::string &script,
                         double timeout_seconds, std::size_t mem_mb)
{
    SingularRun run;
    const int script_fd = memory_file(script);
    if (script_fd < 0)
        return run;
    int out_pipe[2];
    if (::pipe2(out_pipe, O_CLOEXEC) != 0)
    {
        ::close(script_fd);
        return run;
    }
    const pid_t parent = ::getpid();
    const pid_t pid = ::fork();
    if (pid < 0)
    {
        ::close(out_pipe[0]);
        ::close(out_pipe[1]);
        ::close(script_fd);
        return run;
    }
    if (pid == 0)
    {
        // A Singular run must not outlive the solver.
        ::prctl(PR_SET_PDEATHSIG, SIGKILL);
        if (::getppid() != parent)
            ::_exit(127);
        if (mem_mb > 0)
        {
            const rlim_t bytes = mem_mb >= (std::size_t(1) << 40)
                                     ? RLIM_INFINITY
                                     : static_cast<rlim_t>(mem_mb) << 20;
            const struct rlimit limit = {bytes, bytes};
            ::setrlimit(RLIMIT_AS, &limit);
        }
        const int null_fd = ::open("/dev/null", O_RDWR | O_CLOEXEC);
        if (null_fd >= 0)
        {
            ::dup2(null_fd, STDIN_FILENO);
            ::dup2(null_fd, STDERR_FILENO);
        }
        ::dup2(out_pipe[1], STDOUT_FILENO);
        if (script_fd == 3)
            ::fcntl(3, F_SETFD, 0); // dup2(3, 3) would keep close-on-exec
        else
            ::dup2(script_fd, 3);
        ::execl(exe.c_str(), exe.c_str(), "-q", "--no-rc", "--no-warn", child_input_path,
                static_cast<char *>(nullptr));
        ::_exit(127);
    }
    ::close(out_pipe[1]);
    ::close(script_fd);
    run.started = true;

    std::string output;
    const auto deadline =
        clk::now() + std::chrono::duration_cast<clk::duration>(
                         std::chrono::duration<double>(timeout_seconds));
    char chunk[1 << 16];
    for (;;)
    {
        const auto now = clk::now();
        if (now >= deadline)
        {
            run.timed_out = true;
            break;
        }
        const auto remaining =
            std::chrono::duration_cast<std::chrono::milliseconds>(deadline - now).count();
        pollfd pfd{out_pipe[0], POLLIN, 0};
        const int rc = ::poll(&pfd, 1, static_cast<int>(std::min<long long>(remaining + 1, 1000)));
        if (rc < 0)
        {
            if (errno == EINTR)
                continue;
            break;
        }
        if (rc == 0)
            continue;
        const ssize_t n = ::read(out_pipe[0], chunk, sizeof chunk);
        if (n < 0)
        {
            if (errno == EINTR || errno == EAGAIN)
                continue;
            break;
        }
        if (n == 0)
            break;
        output.append(chunk, static_cast<std::size_t>(n));
    }
    ::close(out_pipe[0]);
    if (run.timed_out)
        ::kill(pid, SIGKILL);
    int status = 0;
    while (::waitpid(pid, &status, 0) < 0 && errno == EINTR)
    {
    }
    if (!run.timed_out && WIFEXITED(status))
        run.exit_status = WEXITSTATUS(status);

    // the last line may be cut off (timeout, or Singular killed by a signal)
    if (!output.empty() && output.back() != '\n')
        output.erase(output.rfind('\n') == std::string::npos ? 0 : output.rfind('\n') + 1);
    std::istringstream lines(output);
    std::string line;
    while (std::getline(lines, line))
    {
        std::string trimmed;
        trimmed.reserve(line.size());
        for (char ch : line)
            if (!std::isspace(static_cast<unsigned char>(ch)))
                trimmed.push_back(ch);
        if (!trimmed.empty())
            run.lines.push_back(std::move(trimmed));
    }
    return run;
}

// Ring variables x1..xN for the atoms of one Singular run.
struct RingNames
{
    std::vector<int> back{0}; // index k -> atom id (k >= 1)
    std::vector<int> fwd;     // atom id -> k, 0 if absent

    RingNames(const std::vector<int> &atoms, std::size_t atom_count)
        : fwd(atom_count, 0)
    {
        for (int atom : atoms)
        {
            fwd[atom] = static_cast<int>(back.size());
            back.push_back(atom);
        }
    }

    std::string declaration() const
    {
        std::string s;
        for (std::size_t k = 1; k < back.size(); ++k)
        {
            if (k > 1)
                s += ',';
            s += 'x';
            s += std::to_string(k);
        }
        return s;
    }

    std::string text(const Poly &p) const
    {
        if (p.empty())
            return "0";
        std::string s;
        bool first = true;
        for (const auto &[mono, coeff] : p)
        {
            if (!first && coeff > 0)
                s += '+';
            first = false;
            s += coeff.get_str();
            for (int v : mono)
            {
                s += "*x";
                s += std::to_string(fwd[v]);
            }
        }
        return s;
    }

    // A polynomial as Singular prints it (short=0), e.g. "3*x1^2*x4-x2+5".
    bool parse(const std::string &text, Poly &out) const
    {
        out.clear();
        if (text.empty() || text == "0")
            return true;
        std::size_t i = 0;
        while (i < text.size())
        {
            long sign = 1;
            if (text[i] == '+' || text[i] == '-')
            {
                if (text[i] == '-')
                    sign = -1;
                ++i;
            }
            std::size_t j = i;
            while (j < text.size() && text[j] != '+' && text[j] != '-')
                ++j;
            if (j == i)
                return false;
            const std::string term = text.substr(i, j - i);
            i = j;
            mpz_class coeff = 1;
            Mono mono;
            std::size_t a = 0;
            while (true)
            {
                std::size_t b = term.find('*', a);
                if (b == std::string::npos)
                    b = term.size();
                const std::string factor = term.substr(a, b - a);
                if (factor.empty())
                    return false;
                if (std::all_of(factor.begin(), factor.end(),
                                [](unsigned char ch) { return std::isdigit(ch) != 0; }))
                {
                    mpz_class f;
                    if (f.set_str(factor, 10) != 0)
                        return false;
                    coeff *= f;
                }
                else if (factor[0] == 'x')
                {
                    const std::size_t caret = factor.find('^');
                    const std::string index = factor.substr(
                        1, caret == std::string::npos ? std::string::npos : caret - 1);
                    if (index.empty() || index.size() > 9 ||
                        !std::all_of(index.begin(), index.end(),
                                     [](unsigned char ch) { return std::isdigit(ch) != 0; }))
                        return false;
                    const unsigned long k = std::stoul(index);
                    if (k == 0 || k >= back.size())
                        return false;
                    unsigned long exponent = 1;
                    if (caret != std::string::npos)
                    {
                        const std::string e = factor.substr(caret + 1);
                        if (e.empty() || e.size() > 4 ||
                            !std::all_of(e.begin(), e.end(),
                                         [](unsigned char ch) { return std::isdigit(ch) != 0; }))
                            return false;
                        exponent = std::stoul(e);
                        if (exponent > 64)
                            return false;
                    }
                    for (unsigned long r = 0; r < exponent; ++r)
                        mono.push_back(back[k]);
                }
                else
                    return false;
                if (b == term.size())
                    break;
                a = b + 1;
            }
            std::sort(mono.begin(), mono.end());
            auto it = out.find(mono);
            if (it == out.end())
                out.emplace(std::move(mono), coeff * sign);
            else
            {
                it->second += coeff * sign;
                if (it->second == 0)
                    out.erase(it);
            }
        }
        return true;
    }
};

// ---------------------------------------------------------------------------
// Facts
// ---------------------------------------------------------------------------

struct Fact
{
    Poly poly;
    std::vector<int> vars;
};

Fact make_fact(Poly p)
{
    Fact f{std::move(p), {}};
    f.vars = poly_vars(f.poly);
    return f;
}

struct ModFact
{
    Fact fact;
    mpz_class n;
};

struct Lifted
{
    const char *kind;
    mpz_class n;
    Poly poly;
};

const char *const child_goals_marker = ";;@@GOALS";

// A fresh process of this executable (`exe flag file`, see child_mode),
// with `input` in a temporary file. Collects the complete lines it prints
// until it exits, the timeout passes or *stop becomes true; then it is killed.
struct ChildRun
{
    bool started = false;
    bool stopped = false;
    int status = 0;
    std::vector<std::string> lines;
};

ChildRun run_child(const std::string &exe, const char *flag, const std::string &input,
                   double timeout_seconds, const std::atomic<bool> *stop)
{
    ChildRun run;
    if (exe.empty())
        return run;
    const int input_fd = memory_file(input);
    if (input_fd < 0)
        return run;
    int fds[2];
    if (::pipe2(fds, O_CLOEXEC) != 0)
    {
        ::close(input_fd);
        return run;
    }
    const pid_t parent = ::getpid();
    const pid_t pid = ::fork();
    if (pid == 0)
    {
        ::prctl(PR_SET_PDEATHSIG, SIGKILL);
        if (::getppid() != parent)
            ::_exit(127);
        const int null_fd = ::open("/dev/null", O_RDWR | O_CLOEXEC);
        if (null_fd >= 0)
        {
            ::dup2(null_fd, STDIN_FILENO);
            ::dup2(null_fd, STDERR_FILENO);
        }
        ::dup2(fds[1], STDOUT_FILENO);
        if (input_fd == 3)
            ::fcntl(3, F_SETFD, 0); // dup2(3, 3) would keep close-on-exec
        else
            ::dup2(input_fd, 3);
        // /proc/self/exe still names this image if the file has been replaced
        ::execl("/proc/self/exe", exe.c_str(), flag, child_input_path, static_cast<char *>(nullptr));
        ::_exit(127);
    }
    ::close(fds[1]);
    ::close(input_fd);
    if (pid < 0)
    {
        ::close(fds[0]);
        return run;
    }
    run.started = true;
    const auto t0 = clk::now();
    std::string output;
    char chunk[1 << 16];
    for (;;)
    {
        if ((stop && *stop) ||
            (timeout_seconds > 0 &&
             std::chrono::duration<double>(clk::now() - t0).count() > timeout_seconds))
        {
            run.stopped = true;
            break;
        }
        pollfd pfd{fds[0], POLLIN, 0};
        const int rc = ::poll(&pfd, 1, 50);
        if (rc < 0 && errno != EINTR)
            break;
        if (rc <= 0)
            continue;
        const ssize_t n = ::read(fds[0], chunk, sizeof chunk);
        if (n < 0)
        {
            if (errno == EINTR || errno == EAGAIN)
                continue;
            break;
        }
        if (n == 0)
            break;
        output.append(chunk, static_cast<std::size_t>(n));
    }
    ::close(fds[0]);
    if (run.stopped)
        ::kill(pid, SIGKILL);
    while (::waitpid(pid, &run.status, 0) < 0 && errno == EINTR)
    {
    }
    if (!output.empty() && output.back() != '\n')
        output.erase(output.rfind('\n') == std::string::npos ? 0 : output.rfind('\n') + 1);
    std::istringstream lines(output);
    std::string line;
    while (std::getline(lines, line))
        run.lines.push_back(line);
    return run;
}

} // namespace

// ---------------------------------------------------------------------------
// Prepass
// ---------------------------------------------------------------------------

struct Prepass::Impl
{
    z3::context &ctx;
    std::vector<z3::expr> asserts;
    Options opt;
    util::Logger &log;
    Stats stats;
    clk::time_point start;

    std::vector<z3::expr> facts; // top-level conjuncts

    // atoms
    std::vector<z3::expr> atom_term;
    std::vector<std::string> atom_text;
    std::vector<std::optional<mpz_class>> atom_lo;
    std::vector<std::optional<mpz_class>> atom_hi;
    std::unordered_map<Z3_ast, int> atom_id;
    std::unordered_map<Z3_ast, std::vector<int>> unsigned_of; // BV constant -> its unsigned atoms

    struct Memo
    {
        bool ok;
        Poly poly;
        std::string reason;
    };
    std::unordered_map<Z3_ast, Memo> memo;
    std::map<std::string, std::size_t> skipped;

    std::deque<Fact> eqs;
    std::vector<ModFact> mods;
    std::vector<Fact> ineqs; // p <= 0, from top-level bit-vector comparisons
    // top-level disjunctions of comparisons: some p_i <= 0 holds
    std::vector<std::vector<Fact>> disjunctions;
    // top-level negated congruences (not (p = 0 mod n))
    std::vector<ModFact> negated;
    // Linear candidates found redundant (the integer facts imply them over Z):
    // not added for the solver, but used for bounds, where only linear
    // combinations count.
    std::deque<Fact> aux_eqs;
    std::unordered_set<std::string> aux_known;
    std::vector<Interval> bounds;
    std::vector<bool> bounded;
    std::vector<Lifted> lifted;
    std::optional<z3::sort> poly_sort;
    std::string singular_exe;
    std::string self_exe; // for the child processes
    std::mutex stats_mutex; // Singular runs may run in parallel

    // Candidates of the last Groebner step per modulus. The pool only grows,
    // so the same pool size means the same ideals: the candidates are reused
    // (filtered again with the current bounds) instead of recomputed.
    struct CachedStage
    {
        std::size_t pool_size = 0;
        std::size_t skipped_implied = 0;
        std::vector<std::vector<int>> blocks;
        std::vector<std::vector<Poly>> per_block;
    };
    std::map<mpz_class, CachedStage> stage_cache;

    Impl(z3::context &c, const std::vector<z3::expr> &a, Options o, util::Logger &l)
        : ctx(c), asserts(a), opt(std::move(o)), log(l),
          singular_exe(resolve_executable(opt.singular))
    {
        std::error_code ec;
        const std::filesystem::path self = std::filesystem::read_symlink("/proc/self/exe", ec);
        if (!ec)
            self_exe = self.string();
    }

    template <class Body>
    void run_parallel(std::size_t count, const Body &body)
    {
        const std::size_t workers =
            std::min<std::size_t>(std::max<std::size_t>(opt.jobs, 1), count);
        if (workers <= 1)
        {
            for (std::size_t i = 0; i < count; ++i)
                body(i);
            return;
        }
        std::atomic<std::size_t> next{0};
        std::vector<std::thread> threads;
        for (std::size_t w = 0; w < workers; ++w)
            threads.emplace_back(
                [&]()
                {
                    for (std::size_t i = next.fetch_add(1); i < count; i = next.fetch_add(1))
                        body(i);
                });
        for (std::thread &t : threads)
            t.join();
    }

    double elapsed() const
    {
        return std::chrono::duration<double>(clk::now() - start).count();
    }

    // The time limit in seconds since start: opt.budget, or less for the
    // derivations of a case split.
    double limit_s = 0;
    bool over_budget() const { return elapsed() > limit_s; }

    double left(double cap) const
    {
        return std::max(1.0, std::min(cap, limit_s - elapsed()));
    }

    // Set when the bounds of an atom become empty: the input has no model.
    bool contradiction = false;
    // Set when root_bound() tightened a bound (the round is not a fixpoint).
    bool bounds_changed = false;
    std::map<mpz_class, bool> prime_cache;

    // ---- bound inference for the Int constants --------------------------------
    // Set in collect() when opt.int_infer is on and a top-level fact has an
    // Int constant; otherwise none of the native Int constraints are read.
    bool int_active = false;
    // a top-level fact has an Int constant (the "auto" of the early refute,
    // also without opt.int_infer)
    bool has_int = false;

    bool early_refute() const
    {
        return opt.early_refute == "on" || (opt.early_refute == "auto" && has_int);
    }

    struct IntDef
    {
        int atom;
        z3::expr term; // (= v term), term with ite / mod
    };
    struct IntDomain
    {
        int atom;
        std::vector<z3::expr> terms; // (or (= v t1) ... (= v tk))
    };
    std::vector<Poly> raw_native_eqs; // top-level Int (= a b), both sides polynomial
    std::vector<IntDef> int_defs;
    std::vector<IntDomain> int_domains;
    std::vector<std::pair<int, mpz_class>> int_fixed; // (= v c)
    bool int_infer_ran = false;
    // term evaluations: steps of the current one, and the ones cut off
    // (the rest of such an evaluation is unbounded, which is sound)
    static constexpr std::size_t x_step_limit = 100000;
    static constexpr unsigned x_max_level = 64; // nesting of branch views
    std::size_t x_steps = 0;
    std::size_t x_ticks = 0;
    std::size_t int_capped = 0;
    // without narrowing by the ite conditions (linear in the term DAG with
    // the memo): for the terms whose evaluation was cut off, with int_updates
    // at that time (the ranges have not changed since while it is the same)
    bool x_plain = false;
    std::unordered_map<Z3_ast, std::size_t> x_plain_since;
    // ite conditions as p <= 0 (they do not depend on the ranges); nullopt:
    // not translatable
    std::map<std::pair<Z3_ast, bool>, std::optional<std::vector<Poly>>> x_cond_cache;
    // the start of the inference: opt.int_infer_seconds is checked inside
    // evaluations too (seconds as a double, like spent())
    clk::time_point x_t0;
    bool x_timed_out = false;

    bool x_past_deadline() const
    {
        return std::chrono::duration<double>(clk::now() - x_t0).count() > opt.int_infer_seconds;
    }

    // work of a polynomial: its monomials and their degrees
    static std::size_t poly_work(const Poly &p)
    {
        std::size_t w = 0;
        for (const auto &[mono, coeff] : p)
            w += mono.size() + 1;
        return w;
    }
    std::unordered_set<Z3_ast> registered; // terms seen by register_term
    std::size_t int_missing = 0, int_now_bounded = 0, int_rounds = 0, int_updates = 0;
    std::size_t int_refuted_parts = 0;
    double int_seconds = 0;

    // ---- atoms and polynomials -------------------------------------------

    int atom_for(const z3::expr &e)
    {
        auto it = atom_id.find(e);
        if (it != atom_id.end())
            return it->second;
        const int id = static_cast<int>(atom_term.size());
        atom_term.push_back(e);
        atom_text.push_back(e.to_string());
        bool is_signed = false;
        if (is_bv_to_int(e, is_signed))
        {
            const z3::expr bv = e.arg(0);
            const unsigned w = bv.get_sort().bv_size();
            if (is_signed)
            {
                atom_lo.emplace_back(mpz_class(-pow2(w - 1)));
                atom_hi.emplace_back(mpz_class(pow2(w - 1) - 1));
            }
            else
            {
                atom_lo.emplace_back(mpz_class(0));
                atom_hi.emplace_back(mpz_class(pow2(w) - 1));
                if (is_uninterpreted_const(bv))
                    unsigned_of[bv].push_back(id);
            }
        }
        else
        {
            atom_lo.emplace_back(std::nullopt);
            atom_hi.emplace_back(std::nullopt);
        }
        atom_id.emplace(e, id);
        return id;
    }

    Poly compute_int_poly(const z3::expr &e)
    {
        if (e.is_numeral())
            return poly_const(numeral_value(e));
        bool is_signed = false;
        if (is_bv_to_int(e, is_signed))
            return poly_atom(atom_for(e));
        if (is_uninterpreted_const(e))
            return poly_atom(atom_for(e));
        if (!e.is_app())
            throw Unsupported("Int term");
        switch (e.decl().decl_kind())
        {
        case Z3_OP_UMINUS:
        {
            Poly r;
            add_scaled(r, poly_of(e.arg(0)), -1);
            return r;
        }
        case Z3_OP_ADD:
        {
            Poly r;
            for (unsigned i = 0; i < e.num_args(); ++i)
                add_scaled(r, poly_of(e.arg(i)), 1);
            return r;
        }
        case Z3_OP_SUB:
        {
            Poly r = poly_of(e.arg(0));
            for (unsigned i = 1; i < e.num_args(); ++i)
                add_scaled(r, poly_of(e.arg(i)), -1);
            return r;
        }
        case Z3_OP_MUL:
        {
            Poly r = poly_const(1);
            for (unsigned i = 0; i < e.num_args(); ++i)
                r = poly_mul(r, poly_of(e.arg(i)));
            return r;
        }
        default:
            throw Unsupported("int operator " + decl_name(e));
        }
    }

    Poly compute_poly(const z3::expr &e)
    {
        if (e.get_sort().is_int())
            return compute_int_poly(e);
        if (!e.is_app())
            throw Unsupported("Poly term");
        const std::string name = decl_name(e);
        const unsigned n = e.num_args();
        if (name == "PConst" && n == 1)
            return poly_of(e.arg(0));
        if (name == "PNeg" && n == 1)
        {
            Poly r;
            add_scaled(r, poly_of(e.arg(0)), -1);
            return r;
        }
        if ((name == "PAdd" || name == "PSub") && n == 2)
        {
            Poly r = poly_of(e.arg(0));
            add_scaled(r, poly_of(e.arg(1)), name == "PAdd" ? 1 : -1);
            return r;
        }
        if (name == "PMul" && n == 2)
            return poly_mul(poly_of(e.arg(0)), poly_of(e.arg(1)));
        if (name == "PPow" && n == 2)
        {
            unsigned k = 0;
            if (!small_numeral(e.arg(1), max_power, k))
                throw Unsupported("PPow exponent");
            const Poly base = poly_of(e.arg(0));
            Poly r = poly_const(1);
            for (unsigned i = 0; i < k; ++i)
                r = poly_mul(r, base);
            return r;
        }
        throw Unsupported("Poly constructor " + name);
    }

    // Integer polynomial of a Poly or Int term (throws Unsupported).
    const Poly &poly_of(const z3::expr &e)
    {
        auto it = memo.find(e);
        if (it != memo.end())
        {
            if (!it->second.ok)
                throw Unsupported(it->second.reason);
            return it->second.poly;
        }
        try
        {
            Poly p = compute_poly(e);
            auto [pos, inserted] = memo.emplace(e, Memo{true, std::move(p), {}});
            return pos->second.poly;
        }
        catch (const Unsupported &ex)
        {
            memo.emplace(e, Memo{false, {}, ex.what()});
            throw;
        }
    }

    // ---- poly_of within a work budget (the new Int paths) -------------------
    //
    // poly_mul does |a|*|b| merges of monomials (a monomial is a vector of
    // atoms, as long as its degree), and the results are checked against
    // max_poly_terms only at the end: a short native Int term such as
    // a_{k+1} = a_k*a_k - a_k expands exponentially. The paths added for Int
    // constants (native equations, Int comparisons, ite conditions, the
    // affine rule) expand a term only within limits; a term beyond them is
    // not expanded (equations are then evaluated as intervals):
    // - the work of one expansion: native_poly_work, charged per monomial with
    //   its degree, the size of its coefficient and the depth of the map it is
    //   merged into;
    // - the result: monomials of degree at most native_max_degree, and
    //   coefficients of at most native_max_coeff_bits bits;
    // - the time: --range-lift-int-infer-seconds, from the start of the Int
    //   work in collect() (x_t0); past it, an expansion gets only
    //   native_poly_work_late (a linear comparison or a short sum still fits).
    // Completed expansions are shared with poly_of through the memo; a stopped
    // one leaves no entry there, so poly_of behaves as before on the eqP facts.
    // A stopped one is noted in limited_failed instead: the same term is not
    // expanded again with at most the budget it had then.
    struct BudgetExceeded
    {
        bool permanent = false; // beyond a limit on the result, not on the work
    };
    static constexpr std::size_t native_poly_work = 20000000;
    static constexpr std::size_t native_poly_work_late = 10000;
    static constexpr std::size_t native_max_degree = 64;
    static constexpr std::size_t native_max_coeff_bits = 2 * x_max_bits;
    std::size_t poly_budget = 0;
    std::size_t poly_clock = 0; // work since the clock was last read
    std::size_t poly_spent = 0; // work of the current poly_of_limited call
    std::size_t last_limited_work = 0; // of the last poly_of_limited call
    // terms whose expansion stopped: the budget they had (SIZE_MAX: any budget)
    std::unordered_map<Z3_ast, std::size_t> limited_failed;
    // the terms poly_of_limited was asked for and did not expand
    std::unordered_set<Z3_ast> limited_refused;

    void poly_charge(std::size_t work)
    {
        if (work > poly_budget)
            throw BudgetExceeded{};
        poly_budget -= work;
        poly_spent += work;
        poly_clock += work;
        if (poly_clock >= 65536)
        {
            poly_clock = 0;
            if (x_past_deadline())
            {
                x_timed_out = true;
                poly_budget = std::min(poly_budget, native_poly_work_late);
            }
        }
    }

    static std::size_t poly_degree(const Poly &p)
    {
        std::size_t d = 0;
        for (const auto &[mono, coeff] : p)
            d = std::max(d, mono.size());
        return d;
    }

    // the largest coefficient in limbs (at least 1)
    static std::size_t poly_limbs(const Poly &p)
    {
        std::size_t l = 1;
        for (const auto &[mono, coeff] : p)
            l = std::max(l, mpz_size(coeff.get_mpz_t()));
        return l;
    }

    // 1 + log2(n + 1): the depth of a map of n monomials
    static std::size_t map_depth(double n)
    {
        return 1 + static_cast<std::size_t>(std::log2(n + 1.0));
    }

    // work of adding p into a map of n monomials
    static std::size_t add_work(const Poly &p, std::size_t n)
    {
        std::size_t w = 0;
        for (const auto &[mono, coeff] : p)
            w += mono.size() + 1 + mpz_size(coeff.get_mpz_t());
        return w * map_depth(static_cast<double>(n));
    }

    static void check_result_limits(const Poly &p)
    {
        for (const auto &[mono, coeff] : p)
            if (mono.size() > native_max_degree ||
                mpz_sizeinbase(coeff.get_mpz_t(), 2) > native_max_coeff_bits)
                throw BudgetExceeded{true};
    }

    // false: not expanded (unsupported, or beyond a limit)
    bool poly_of_limited(const z3::expr &e, const Poly *&out)
    {
        if (!x_timed_out && x_past_deadline())
            x_timed_out = true;
        poly_budget = x_timed_out ? native_poly_work_late : native_poly_work;
        poly_spent = 0;
        try
        {
            out = &limited_poly(e);
            // the limits are checked on the way, but not on a term taken
            // whole from the memo (poly_of, for an eqP fact)
            check_result_limits(*out);
            last_limited_work = poly_spent;
            return true;
        }
        catch (const Unsupported &)
        {
            last_limited_work = poly_spent;
            return false;
        }
        catch (const BudgetExceeded &)
        {
            last_limited_work = poly_spent;
            limited_refused.insert(e);
            return false;
        }
    }

    const Poly &limited_poly(const z3::expr &e)
    {
        auto it = memo.find(e);
        if (it != memo.end())
        {
            if (!it->second.ok)
                throw Unsupported(it->second.reason);
            return it->second.poly;
        }
        if (!e.get_sort().is_int())
            return poly_of(e);
        auto failed = limited_failed.find(e);
        if (failed != limited_failed.end() && poly_budget <= failed->second)
            throw BudgetExceeded{failed->second == SIZE_MAX};
        const std::size_t budget = poly_budget;
        Poly r;
        try
        {
            r = limited_compute(e);
        }
        catch (const Unsupported &ex)
        {
            memo.emplace(e, Memo{false, {}, ex.what()}); // as poly_of
            throw;
        }
        catch (const BudgetExceeded &ex)
        {
            std::size_t &noted = limited_failed[e];
            noted = std::max(noted, ex.permanent ? SIZE_MAX : budget);
            throw;
        }
        auto [pos, inserted] = memo.emplace(e, Memo{true, std::move(r), {}});
        return pos->second.poly;
    }

    // compute_int_poly with the work charged and the result limited
    // (BudgetExceeded is not memoized in memo)
    Poly limited_compute(const z3::expr &e)
    {
        poly_charge(1);
        if (e.is_numeral())
        {
            Poly r = poly_const(numeral_value(e));
            check_result_limits(r);
            return r;
        }
        bool is_signed = false;
        if (is_bv_to_int(e, is_signed) || is_uninterpreted_const(e))
            return poly_atom(atom_for(e));
        if (!e.is_app())
            throw Unsupported("Int term");
        switch (e.decl().decl_kind())
        {
        case Z3_OP_UMINUS:
        {
            const Poly &a = limited_poly(e.arg(0));
            poly_charge(add_work(a, 0));
            Poly r;
            add_scaled(r, a, -1);
            check_result_limits(r); // a may come from poly_of (the memo)
            return r;
        }
        case Z3_OP_ADD:
        case Z3_OP_SUB:
        {
            const bool sub = e.decl().decl_kind() == Z3_OP_SUB;
            Poly r;
            for (unsigned i = 0; i < e.num_args(); ++i)
            {
                const Poly &a = limited_poly(e.arg(i));
                poly_charge(add_work(a, r.size()));
                add_scaled(r, a, sub && i > 0 ? -1 : 1);
            }
            check_result_limits(r); // a sum adds at most one bit per term
            return r;
        }
        case Z3_OP_MUL:
        {
            Poly r = poly_const(1);
            for (unsigned i = 0; i < e.num_args(); ++i)
            {
                const Poly &a = limited_poly(e.arg(i));
                // the top degree of a product is the sum of the top degrees
                if (poly_degree(r) + poly_degree(a) > native_max_degree)
                    throw BudgetExceeded{true};
                // |r|*|a| products: the merge of two monomials and its insertion
                // into the result, and the product of two coefficients
                const double pairs = static_cast<double>(r.size()) * static_cast<double>(a.size());
                const double work =
                    pairs * (static_cast<double>(poly_degree(r) + poly_degree(a) + 1) *
                                 static_cast<double>(map_depth(pairs)) +
                             static_cast<double>(poly_limbs(r)) * static_cast<double>(poly_limbs(a)));
                if (work > static_cast<double>(poly_budget))
                    throw BudgetExceeded{};
                poly_charge(static_cast<std::size_t>(work));
                r = poly_mul(r, a);
                check_result_limits(r);
            }
            return r;
        }
        default:
            throw Unsupported("int operator " + decl_name(e));
        }
    }

    std::optional<mpz_class> constant_of(const z3::expr &e)
    {
        try
        {
            return poly_constant(poly_of(e));
        }
        catch (const Unsupported &)
        {
            return std::nullopt;
        }
    }

    // gcd of the moduli of an eqmod fact if they are all constants
    std::optional<mpz_class> eqmod_modulus(const z3::expr &g, unsigned k)
    {
        mpz_class n = 0;
        for (unsigned i = 0; i < k; ++i)
        {
            const std::optional<mpz_class> c = constant_of(g.arg(2 + i));
            if (!c)
                return std::nullopt;
            mpz_gcd(n.get_mpz_t(), n.get_mpz_t(), c->get_mpz_t());
        }
        return n;
    }

    // ---- collection --------------------------------------------------------

    struct BvBound
    {
        z3::expr bv;
        mpz_class lo;
        mpz_class hi;
    };
    struct IntBound
    {
        z3::expr var;
        std::optional<mpz_class> lo;
        std::optional<mpz_class> hi;
    };

    static bool int_numeral(const z3::expr &e, mpz_class &out)
    {
        if (e.is_numeral() && e.get_sort().is_int())
        {
            out = numeral_value(e);
            return true;
        }
        if (e.is_app() && e.decl().decl_kind() == Z3_OP_UMINUS && e.num_args() == 1 &&
            e.arg(0).is_numeral() && e.arg(0).get_sort().is_int())
        {
            out = -numeral_value(e.arg(0));
            return true;
        }
        return false;
    }

    void bv_bound(const z3::expr &g, Z3_decl_kind kind, std::vector<BvBound> &out)
    {
        const z3::expr a = g.arg(0);
        const z3::expr b = g.arg(1);
        if (!a.get_sort().is_bv())
            return;
        bool flip = false;
        z3::expr var = a;
        mpz_class c;
        if (is_uninterpreted_const(a) && b.is_numeral())
            c = numeral_value(b);
        else if (is_uninterpreted_const(b) && a.is_numeral())
        {
            var = b;
            c = numeral_value(a);
            flip = true;
        }
        else
            return;
        if (kind == Z3_OP_EQ)
        {
            out.push_back({var, c, c});
            return;
        }
        if (flip)
            kind = kind == Z3_OP_ULEQ ? Z3_OP_UGEQ
                 : kind == Z3_OP_ULT  ? Z3_OP_UGT
                 : kind == Z3_OP_UGEQ ? Z3_OP_ULEQ
                                      : Z3_OP_ULT;
        mpz_class lo = 0;
        mpz_class hi = pow2(var.get_sort().bv_size()) - 1;
        if (kind == Z3_OP_ULEQ)
            hi = c;
        else if (kind == Z3_OP_ULT)
            hi = c - 1;
        else if (kind == Z3_OP_UGEQ)
            lo = c;
        else
            lo = c + 1;
        out.push_back({var, lo, hi});
    }

    void int_bound(const z3::expr &g, Z3_decl_kind kind, std::vector<IntBound> &out)
    {
        const z3::expr a = g.arg(0);
        const z3::expr b = g.arg(1);
        mpz_class c;
        z3::expr var = a;
        if (is_uninterpreted_const(a) && a.get_sort().is_int() && int_numeral(b, c))
        {
        }
        else if (is_uninterpreted_const(b) && b.get_sort().is_int() && int_numeral(a, c))
        {
            var = b;
            kind = kind == Z3_OP_LE ? Z3_OP_GE
                 : kind == Z3_OP_LT ? Z3_OP_GT
                 : kind == Z3_OP_GE ? Z3_OP_LE
                                    : Z3_OP_LT;
        }
        else
            return;
        if (kind == Z3_OP_LE)
            out.push_back({var, std::nullopt, c});
        else if (kind == Z3_OP_LT)
            out.push_back({var, std::nullopt, mpz_class(c - 1)});
        else if (kind == Z3_OP_GE)
            out.push_back({var, c, std::nullopt});
        else
            out.push_back({var, mpz_class(c + 1), std::nullopt});
    }

    // ---- top-level bit-vector comparisons as linear facts -------------------

    struct BvPoly
    {
        bool ok;
        Poly poly;     // integer value of the bit-vector term, over atoms
        Interval range;
    };
    std::unordered_map<Z3_ast, BvPoly> bv_memo;
    std::unordered_map<Z3_ast, Interval> const_range; // BV constant -> top-level bounds

    Interval bv_const_range(const z3::expr &x)
    {
        Interval r{0, pow2(x.get_sort().bv_size()) - 1};
        auto it = const_range.find(x);
        if (it != const_range.end())
            r = Interval{std::max(r.lo, it->second.lo), std::min(r.hi, it->second.hi)};
        return r;
    }

    // The value of a bit-vector term as a polynomial over atoms, when no
    // operation in it wraps around (given the bounds); nullptr otherwise.
    const BvPoly *bv_poly(const z3::expr &t)
    {
        auto it = bv_memo.find(t);
        if (it != bv_memo.end())
            return it->second.ok ? &it->second : nullptr;
        BvPoly r{false, {}, {0, 0}};
        const mpz_class top = pow2(t.get_sort().bv_size());
        try
        {
            if (t.is_numeral())
            {
                const mpz_class v = numeral_value(t);
                r = {true, poly_const(v), {v, v}};
            }
            else if (is_uninterpreted_const(t))
            {
                auto u = unsigned_of.find(t);
                const int id = u != unsigned_of.end() && !u->second.empty()
                                   ? u->second.front()
                                   : atom_for(z3::bv2int(t, false));
                r = {true, poly_atom(id), bv_const_range(t)};
            }
            else if (t.is_app())
            {
                const Z3_decl_kind kind = t.decl().decl_kind();
                const auto sub = [&](unsigned i) { return bv_poly(t.arg(i)); };
                if (kind == Z3_OP_ZERO_EXT)
                {
                    if (const BvPoly *a = sub(0))
                        r = *a;
                }
                else if (kind == Z3_OP_CONCAT)
                {
                    r = {true, {}, {0, 0}};
                    for (unsigned i = 0; i < t.num_args() && r.ok; ++i)
                    {
                        const BvPoly *a = sub(i);
                        if (!a)
                        {
                            r.ok = false;
                            break;
                        }
                        const mpz_class m = pow2(t.arg(i).get_sort().bv_size());
                        Poly scaled = poly_mul(r.poly, poly_const(m));
                        add_scaled(scaled, a->poly, 1);
                        r = {true, std::move(scaled),
                             {r.range.lo * m + a->range.lo, r.range.hi * m + a->range.hi}};
                    }
                }
                else if (kind == Z3_OP_BADD || kind == Z3_OP_BSUB || kind == Z3_OP_BMUL)
                {
                    const BvPoly *a = sub(0);
                    if (a)
                    {
                        r = *a;
                        for (unsigned i = 1; i < t.num_args() && r.ok; ++i)
                        {
                            const BvPoly *b = sub(i);
                            if (!b)
                            {
                                r.ok = false;
                                break;
                            }
                            if (kind == Z3_OP_BADD)
                            {
                                add_scaled(r.poly, b->poly, 1);
                                r.range = {r.range.lo + b->range.lo, r.range.hi + b->range.hi};
                            }
                            else if (kind == Z3_OP_BSUB)
                            {
                                add_scaled(r.poly, b->poly, -1);
                                r.range = {r.range.lo - b->range.hi, r.range.hi - b->range.lo};
                            }
                            else
                            {
                                r.poly = poly_mul(r.poly, b->poly);
                                r.range = iv_mul(r.range, b->range);
                            }
                            if (r.range.lo < 0 || r.range.hi >= top)
                                r.ok = false;
                        }
                    }
                }
            }
        }
        catch (const Unsupported &)
        {
            r.ok = false;
        }
        auto [pos, inserted] = bv_memo.emplace(t, std::move(r));
        return pos->second.ok ? &pos->second : nullptr;
    }

    // a < b (strict) or a <= b on the bit-vector terms a, b, as p <= 0
    // (false if the terms cannot be translated exactly).
    bool bv_inequality(const z3::expr &a, const z3::expr &b, bool strict, bool is_signed, Poly &p)
    {
        const BvPoly *pa = bv_poly(a);
        const BvPoly *pb = bv_poly(b);
        if (!pa || !pb)
            return false;
        if (is_signed)
        {
            // the signed value is the unsigned one below 2^(w-1)
            const mpz_class half = pow2(a.get_sort().bv_size() - 1);
            if (pa->range.hi >= half || pb->range.hi >= half)
                return false;
        }
        p = pa->poly;
        add_scaled(p, pb->poly, -1);
        if (strict)
            add_scaled(p, poly_const(1), 1);
        return true;
    }

    // A (possibly negated) comparison of bit-vector terms as p <= 0.
    // An Int comparison a op b (or its negation) as p <= 0.
    bool int_comparison_poly(const z3::expr &g, bool negated, Poly &p)
    {
        if (!g.is_app() || g.num_args() != 2 || !g.arg(0).get_sort().is_int())
            return false;
        Z3_decl_kind kind = g.decl().decl_kind();
        if (kind != Z3_OP_LE && kind != Z3_OP_LT && kind != Z3_OP_GE && kind != Z3_OP_GT)
            return false;
        // references into the memo of poly_of (an unordered_map: they stay valid)
        const Poly *a = nullptr;
        const Poly *b = nullptr;
        if (!poly_of_limited(g.arg(0), a) || !poly_of_limited(g.arg(1), b))
            return false;
        x_steps += poly_work(*a) + poly_work(*b); // the copy and the subtraction below
        if (negated)
            kind = kind == Z3_OP_LE ? Z3_OP_GT
                 : kind == Z3_OP_LT ? Z3_OP_GE
                 : kind == Z3_OP_GE ? Z3_OP_LT
                                    : Z3_OP_LE;
        if (kind == Z3_OP_LE || kind == Z3_OP_LT)
        {
            p = *a;
            add_scaled(p, *b, -1);
        }
        else
        {
            p = *b;
            add_scaled(p, *a, -1);
        }
        if (kind == Z3_OP_LT || kind == Z3_OP_GT)
            add_scaled(p, poly_const(1), 1);
        return true;
    }

    bool comparison_poly(const z3::expr &g, bool negated, Poly &p)
    {
        if (int_active && g.is_app() && g.num_args() == 2 && g.arg(0).get_sort().is_int())
            return int_comparison_poly(g, negated, p);
        if (!g.is_app() || g.num_args() != 2 || !g.arg(0).get_sort().is_bv())
            return false;
        const z3::expr a = g.arg(0);
        const z3::expr b = g.arg(1);
        bool is_signed = false;
        switch (g.decl().decl_kind())
        {
        case Z3_OP_SLEQ: is_signed = true; [[fallthrough]];
        case Z3_OP_ULEQ:
            return negated ? bv_inequality(b, a, true, is_signed, p) : bv_inequality(a, b, false, is_signed, p);
        case Z3_OP_SLT: is_signed = true; [[fallthrough]];
        case Z3_OP_ULT:
            return negated ? bv_inequality(b, a, false, is_signed, p) : bv_inequality(a, b, true, is_signed, p);
        case Z3_OP_SGEQ: is_signed = true; [[fallthrough]];
        case Z3_OP_UGEQ:
            return negated ? bv_inequality(a, b, true, is_signed, p) : bv_inequality(b, a, false, is_signed, p);
        case Z3_OP_SGT: is_signed = true; [[fallthrough]];
        case Z3_OP_UGT:
            return negated ? bv_inequality(a, b, false, is_signed, p) : bv_inequality(b, a, true, is_signed, p);
        default:
            return false;
        }
    }

    void comparison_fact(const z3::expr &g, bool negated, std::vector<Poly> &out)
    {
        Poly p;
        if (comparison_poly(g, negated, p) && !p.empty() && !poly_constant(p))
        {
            // an Int "v op c" is already an atom bound (int_bound)
            mpz_class c;
            if (int_active && g.arg(0).get_sort().is_int() &&
                ((is_uninterpreted_const(g.arg(0)) && int_numeral(g.arg(1), c)) ||
                 (is_uninterpreted_const(g.arg(1)) && int_numeral(g.arg(0), c))))
                return;
            out.push_back(std::move(p));
        }
    }

    // ---- native Int constraints and the bound inference ---------------------

    // every atom of t (Int constants and bit-vector values, also inside ite
    // conditions) gets its id now, so that the inference never creates atoms
    void register_term(const z3::expr &t, std::unordered_set<Z3_ast> &seen)
    {
        if (!seen.insert(t).second)
            return;
        bool is_signed = false;
        if (is_bv_to_int(t, is_signed))
        {
            atom_for(t);
            return;
        }
        if (is_uninterpreted_const(t))
        {
            if (t.get_sort().is_int())
                atom_for(t);
            return;
        }
        if (t.is_app())
            for (unsigned i = 0; i < t.num_args(); ++i)
                register_term(t.arg(i), seen);
    }

    void native_int_fact(const z3::expr &g)
    {
        if (!g.is_app())
            return;
        std::unordered_set<Z3_ast> &seen = registered;
        const Z3_decl_kind kind = g.decl().decl_kind();
        if (kind == Z3_OP_EQ && g.num_args() == 2 && g.arg(0).get_sort().is_int())
        {
            const z3::expr a = g.arg(0);
            const z3::expr b = g.arg(1);
            mpz_class c;
            for (int side = 0; side < 2; ++side)
            {
                const z3::expr v = side ? b : a;
                const z3::expr o = side ? a : b;
                if (is_uninterpreted_const(v) && int_numeral(o, c))
                {
                    int_fixed.emplace_back(atom_for(v), c); // R1: (= v c)
                    return;
                }
            }
            // not expanded (ite, mod, or beyond the budget): a definition below
            const Poly *pa = nullptr;
            const Poly *pb = nullptr;
            if (poly_of_limited(a, pa) && poly_of_limited(b, pb))
            {
                Poly p = *pa;
                add_scaled(p, *pb, -1);
                if (!p.empty() && !poly_constant(p))
                    raw_native_eqs.push_back(std::move(p)); // R2 source
                return;
            }
            for (int side = 0; side < 2; ++side)
            {
                const z3::expr v = side ? b : a;
                const z3::expr o = side ? a : b;
                if (is_uninterpreted_const(v))
                {
                    register_term(o, seen);
                    int_defs.push_back({atom_for(v), o}); // R4 (ite) / R7 (mod)
                    return;
                }
            }
            return;
        }
        if (kind == Z3_OP_OR && g.num_args() >= 1)
        {
            // R5: (or (= v t1) ... (= v tk)) with a common Int constant v; a
            // disjunct may also be written (eqP (PConst v) ti)
            std::vector<std::pair<z3::expr, z3::expr>> equations;
            std::vector<Z3_ast> cands;
            for (unsigned i = 0; i < g.num_args(); ++i)
            {
                const std::optional<std::pair<z3::expr, z3::expr>> d = int_equation(g.arg(i));
                if (!d)
                    return;
                std::vector<Z3_ast> here;
                for (const z3::expr &side : {d->first, d->second})
                    if (is_uninterpreted_const(side))
                        here.push_back(side);
                if (i == 0)
                    cands = here;
                else
                    cands.erase(std::remove_if(cands.begin(), cands.end(),
                                               [&](Z3_ast x)
                                               { return std::find(here.begin(), here.end(), x) == here.end(); }),
                                cands.end());
                if (cands.empty())
                    return;
                equations.push_back(*d);
            }
            for (Z3_ast vast : cands)
            {
                std::vector<z3::expr> terms;
                std::optional<z3::expr> var;
                bool ok = true;
                for (const auto &[a, b] : equations)
                {
                    const bool left = static_cast<Z3_ast>(a) == vast;
                    const z3::expr other = left ? b : a;
                    var = left ? a : b;
                    if (static_cast<Z3_ast>(other) == vast)
                    {
                        ok = false;
                        break;
                    }
                    terms.push_back(other);
                }
                if (!ok || !var)
                    continue;
                for (const z3::expr &t : terms)
                    register_term(t, seen);
                int_domains.push_back({atom_for(*var), std::move(terms)});
                return;
            }
        }
    }

    bool x_narrow(std::vector<XIv> &B, int v, const XIv &iv)
    {
        if (static_cast<std::size_t>(v) >= B.size())
            return false; // created after the ranges were set up
        const XIv next = x_meet(B[v], iv);
        if (x_same(next, B[v]))
            return false;
        if (x_empty(next))
        {
            contradiction = true; // UnsatBds: the input has no model
            return false;
        }
        B[v] = next;
        ++int_updates;
        return true;
    }

    // R2 (eq: sum = 0) / R3 (!eq: sum <= 0) through the atoms that occur only
    // in one linear monomial; get / set read and narrow an atom's range.
    template <class Get, class Set>
    bool x_tighten(const Poly &p, bool eq, const Get &get, const Set &set)
    {
        std::vector<int> elsewhere;
        for (const auto &[mono, coeff] : p)
            if (mono.size() != 1)
                elsewhere.insert(elsewhere.end(), mono.begin(), mono.end());
        std::sort(elsewhere.begin(), elsewhere.end());
        std::vector<XIv> terms;
        terms.reserve(p.size());
        XSum sum;
        for (const auto &[mono, coeff] : p)
        {
            XIv t = x_mono(mono, coeff, get);
            sum.add(t);
            terms.push_back(std::move(t));
        }
        bool changed = false;
        std::size_t k = 0;
        for (const auto &[mono, coeff] : p)
        {
            const std::size_t i = k++;
            if (mono.size() != 1 || std::binary_search(elsewhere.begin(), elsewhere.end(), mono[0]))
                continue;
            const int v = mono[0];
            const XIv rest = sum.without(terms[i]);
            XIv iv;
            if (eq)
            {
                const XIv neg = x_neg(rest); // coeff * v in neg
                if (coeff > 0)
                {
                    if (neg.lo)
                        iv.lo = cdiv_q(*neg.lo, coeff);
                    if (neg.hi)
                        iv.hi = fdiv_q(*neg.hi, coeff);
                }
                else
                {
                    if (neg.hi)
                        iv.lo = cdiv_q(*neg.hi, coeff);
                    if (neg.lo)
                        iv.hi = fdiv_q(*neg.lo, coeff);
                }
            }
            else
            {
                if (!rest.lo)
                    continue;
                const mpz_class lim = -*rest.lo; // coeff * v <= lim
                if (coeff > 0)
                    iv.hi = fdiv_q(lim, coeff);
                else
                    iv.lo = cdiv_q(lim, coeff);
            }
            if (set(v, iv))
            {
                changed = true;
                XIv t = x_mul(x_point(coeff), get(v));
                // replace term i in the sum
                if (terms[i].lo)
                    sum.lo -= *terms[i].lo;
                else
                    --sum.lo_inf;
                if (terms[i].hi)
                    sum.hi -= *terms[i].hi;
                else
                    --sum.hi_inf;
                sum.add(t);
                terms[i] = std::move(t);
            }
        }
        return changed;
    }

    // a condition (or its negation) as a conjunction of p <= 0
    bool x_condition(const z3::expr &c, bool negated, std::vector<Poly> &out)
    {
        if (!c.is_app())
            return false;
        const Z3_decl_kind k = c.decl().decl_kind();
        if (k == Z3_OP_NOT)
            return x_condition(c.arg(0), !negated, out);
        if ((k == Z3_OP_AND && !negated) || (k == Z3_OP_OR && negated))
        {
            for (unsigned i = 0; i < c.num_args(); ++i)
                if (!x_condition(c.arg(i), negated, out))
                    return false;
            return true;
        }
        if (k == Z3_OP_EQ && !negated && c.num_args() == 2 && c.arg(0).get_sort().is_int())
        {
            const Poly *pa = nullptr;
            const Poly *pb = nullptr;
            if (!poly_of_limited(c.arg(0), pa) || !poly_of_limited(c.arg(1), pb))
                return false;
            x_steps += poly_work(*pa) + poly_work(*pb);
            Poly p = *pa;
            add_scaled(p, *pb, -1);
            Poly q;
            add_scaled(q, p, -1);
            out.push_back(std::move(p));
            out.push_back(std::move(q));
            return true;
        }
        Poly p;
        if (int_comparison_poly(c, negated, p))
        {
            out.push_back(std::move(p));
            return true;
        }
        return false;
    }

    // one evaluation of t in the ranges of V (V does not change on the way).
    // An evaluation cut off by the step limit is done again without
    // narrowing by the ite conditions; both results contain the values of t,
    // so their intersection does. In the later rounds t is evaluated only
    // without narrowing, until the ranges change.
    XIv x_eval(const z3::expr &t, const XView &V)
    {
        auto since = x_plain_since.find(t);
        if (since != x_plain_since.end() && since->second == int_updates)
        {
            XIv r = x_eval_once(t, V, true);
            if (x_steps > x_step_limit)
                ++int_capped;
            return r;
        }
        XIv r = x_eval_once(t, V, false);
        if (x_steps > x_step_limit && !x_timed_out)
        {
            ++int_capped;
            x_plain_since[t] = int_updates;
            const XIv plain = x_eval_once(t, V, true);
            if (x_steps > x_step_limit)
                ++int_capped;
            r = x_meet(r, plain);
        }
        return r;
    }

    XIv x_eval_once(const z3::expr &t, const XView &V, bool plain)
    {
        V.memo.clear();
        x_steps = 0;
        x_plain = plain;
        XIv r = x_range(t, V);
        x_plain = false;
        return r;
    }

    // depth: a guard against deep recursion (the memo keeps the work linear).
    // Past the step limit or the deadline the range is unbounded (sound).
    XIv x_range(const z3::expr &t, const XView &B, unsigned depth = 0)
    {
        if ((++x_ticks & 1023) == 0 && x_past_deadline())
            x_timed_out = true;
        if (x_timed_out || depth > 1000 || ++x_steps > x_step_limit)
            return XIv{};
        auto hit = B.memo.find(t);
        if (hit != B.memo.end())
            return hit->second;
        XIv r = x_range_term(t, B, depth);
        B.memo.emplace(t, r);
        return r;
    }

    XIv x_range_term(const z3::expr &t, const XView &B, unsigned depth)
    {
        mpz_class c;
        if (int_numeral(t, c))
            return x_point(c);
        bool is_signed = false;
        if (is_bv_to_int(t, is_signed))
        {
            auto it = atom_id.find(t);
            if (it != atom_id.end())
                return B.at(it->second);
            const unsigned w = t.arg(0).get_sort().bv_size();
            return is_signed ? XIv{mpz_class(-pow2(w - 1)), mpz_class(pow2(w - 1) - 1)}
                             : XIv{mpz_class(0), mpz_class(pow2(w) - 1)};
        }
        if (is_uninterpreted_const(t))
        {
            auto it = atom_id.find(t);
            return it == atom_id.end() ? XIv{} : B.at(it->second);
        }
        if (!t.is_app() || !t.get_sort().is_int())
            return XIv{};
        switch (t.decl().decl_kind())
        {
        case Z3_OP_UMINUS:
            return x_neg(x_range(t.arg(0), B, depth + 1));
        case Z3_OP_ADD:
        {
            XIv r = x_point(0);
            for (unsigned i = 0; i < t.num_args(); ++i)
                r = x_add(r, x_range(t.arg(i), B, depth + 1));
            return r;
        }
        case Z3_OP_SUB:
        {
            XIv r = x_range(t.arg(0), B, depth + 1);
            for (unsigned i = 1; i < t.num_args(); ++i)
                r = x_add(r, x_neg(x_range(t.arg(i), B, depth + 1)));
            return r;
        }
        case Z3_OP_MUL:
        {
            XIv r = x_point(1);
            for (unsigned i = 0; i < t.num_args(); ++i)
                r = x_mul(r, x_range(t.arg(i), B, depth + 1));
            return r;
        }
        case Z3_OP_MOD: // R7
        {
            mpz_class n;
            if (!int_numeral(t.arg(1), n) || n <= 0)
                return XIv{};
            const XIv e = x_range(t.arg(0), B, depth + 1);
            if (e.lo && e.hi && *e.lo >= 0 && *e.hi < n)
                return e;
            return XIv{mpz_class(0), mpz_class(n - 1)};
        }
        case Z3_OP_ITE: // R4
        {
            const std::optional<XIv> a = x_branch(t.arg(0), false, t.arg(1), B, depth);
            const std::optional<XIv> b = x_branch(t.arg(0), true, t.arg(2), B, depth);
            if (!a && !b)
                return XIv{mpz_class(1), mpz_class(0)}; // neither branch is possible
            if (!a)
                return *b;
            if (!b)
                return *a;
            return x_hull(*a, *b);
        }
        default:
            return XIv{};
        }
    }

    const std::vector<Poly> *x_condition_cached(const z3::expr &cond, bool negated)
    {
        const auto key = std::make_pair(static_cast<Z3_ast>(cond), negated);
        auto it = x_cond_cache.find(key);
        if (it == x_cond_cache.end())
        {
            std::vector<Poly> qs;
            std::optional<std::vector<Poly>> value;
            if (x_condition(cond, negated, qs))
                value = std::move(qs);
            it = x_cond_cache.emplace(key, std::move(value)).first;
        }
        return it->second ? &*it->second : nullptr;
    }

    // range of an ite branch in the models where its condition (negated: the
    // negation) holds; nullopt when no model within the ranges satisfies it
    std::optional<XIv> x_branch(const z3::expr &cond, bool negated, const z3::expr &branch,
                                const XView &B, unsigned depth)
    {
        // past the limits: unbounded (sound); the clock is read here as well,
        // since one call can be expensive
        if (x_timed_out || x_steps > x_step_limit || x_past_deadline())
        {
            x_timed_out = x_timed_out || x_past_deadline();
            return XIv{};
        }
        const std::vector<Poly> *qsp = nullptr;
        if (opt.int_infer_cond && !x_plain && B.level < x_max_level)
            qsp = x_condition_cached(cond, negated);
        if (!qsp)
            return x_range(branch, B, depth + 1);
        const std::vector<Poly> &qs = *qsp;
        for (const Poly &q : qs)
            x_steps += poly_work(q); // the work below grows with the condition
        if (x_steps > x_step_limit)
            return XIv{}; // cut off (the evaluation is redone without conditions)
        XView L;
        L.base = B.base;
        L.parent = &B;
        L.level = B.level + 1;
        const auto get = [&](int v) -> const XIv & { return L.at(v); };
        const auto set = [&](int v, const XIv &iv)
        {
            const XIv next = x_meet(L.at(v), iv);
            if (x_same(next, L.at(v)))
                return false;
            L.own[v] = next;
            return true;
        };
        for (int pass = 0; pass < 3; ++pass)
        {
            bool ch = false;
            for (const Poly &q : qs)
                ch |= x_tighten(q, false, get, set);
            for (const auto &[v, iv] : L.own)
                if (x_empty(iv))
                    return std::nullopt;
            if (!ch)
                break;
        }
        for (const Poly &q : qs)
        {
            const XIv r = x_poly(q, L);
            if (r.lo && *r.lo > 0)
                return std::nullopt;
        }
        XIv res = x_range(branch, L, depth + 1);
        if (x_steps > x_step_limit)
        {
            // cut off: the evaluation is redone without conditions
            if (x_empty(res))
                return std::nullopt;
            return res;
        }
        // branch = s*q + k for a condition q <= 0: branch in s*[min q, min(max q, 0)] + k
        const Poly *bpp = nullptr;
        if (!poly_of_limited(branch, bpp))
        {
            x_steps += last_limited_work; // a stopped expansion is work as well
            return res;
        }
        const Poly &bp = *bpp;
        x_steps += poly_work(bp);
        for (const Poly &q : qs)
        {
            std::optional<mpz_class> s;
            bool ok = true;
            for (const auto &[mono, coeff] : bp)
            {
                if (mono.empty())
                    continue;
                auto it = q.find(mono);
                if (it == q.end() || !mpz_divisible_p(coeff.get_mpz_t(), it->second.get_mpz_t()))
                {
                    ok = false;
                    break;
                }
                const mpz_class r = coeff / it->second;
                if (s && *s != r)
                {
                    ok = false;
                    break;
                }
                s = r;
            }
            for (const auto &[mono, coeff] : q)
                if (ok && !mono.empty() && !bp.count(mono))
                    ok = false;
            if (!ok || !s)
                continue;
            mpz_class k = 0;
            if (auto it = bp.find(Mono{}); it != bp.end())
                k = it->second;
            if (auto it = q.find(Mono{}); it != q.end())
                k -= *s * it->second;
            XIv qr = x_poly(q, L);
            if (!qr.hi || *qr.hi > 0)
                qr.hi = mpz_class(0);
            if (x_empty(qr))
                return std::nullopt;
            res = x_meet(res, x_add(x_mul(x_point(*s), qr), x_point(k)));
        }
        if (x_empty(res))
            return std::nullopt;
        return res;
    }

    // R6: an equation p = 0 in one atom v. Its integer roots are 0 or divide
    // the lowest non-zero coefficient a_m, so they lie in [-|a_m|, |a_m|].
    // Returns v and the hull of the roots (an empty interval: no integer
    // root), or nullopt when p is not of this form. It does not depend on the
    // ranges. The candidates are checked exactly only when that is cheap: c^D
    // has about D * bits(c) bits.
    std::optional<std::pair<int, XIv>> x_univariate(const Poly &p)
    {
        int v = -1;
        std::map<std::size_t, mpz_class> deg;
        for (const auto &[mono, coeff] : p)
        {
            for (int x : mono)
            {
                if (v >= 0 && x != v)
                    return std::nullopt;
                v = x;
            }
            deg[mono.size()] += coeff;
        }
        for (auto it = deg.begin(); it != deg.end();)
            it = it->second == 0 ? deg.erase(it) : std::next(it);
        if (v < 0 || deg.empty() || deg.rbegin()->first == 0)
            return std::nullopt;
        if (deg.size() == 1)
            return std::make_pair(v, x_point(0)); // a*v^k = 0
        const std::size_t m = deg.begin()->first;
        const mpz_class am = abs_value(deg.begin()->second);
        const XIv all{mpz_class(-am), am};
        if (am > 1000000 || deg.rbegin()->first * mpz_sizeinbase(am.get_mpz_t(), 2) > x_max_bits)
            return std::make_pair(v, all);
        std::vector<mpz_class> cands;
        if (m >= 1)
            cands.push_back(0);
        const unsigned long a = am.get_ui();
        for (unsigned long d = 1; d * d <= a; ++d)
            if (a % d == 0)
                for (unsigned long e : {d, a / d})
                {
                    cands.push_back(mpz_class(e));
                    cands.push_back(mpz_class(-static_cast<long>(e)));
                }
        std::optional<mpz_class> lo, hi;
        for (const mpz_class &x : cands)
        {
            if (x_past_deadline())
            {
                x_timed_out = true;
                return std::make_pair(v, all);
            }
            mpz_class val = 0;
            for (const auto &[d, c] : deg)
            {
                mpz_class pw;
                mpz_pow_ui(pw.get_mpz_t(), x.get_mpz_t(), d);
                val += c * pw;
            }
            if (val != 0)
                continue;
            if (!lo || x < *lo)
                lo = x;
            if (!hi || x > *hi)
                hi = x;
        }
        if (!lo)
            return std::make_pair(v, XIv{mpz_class(1), mpz_class(0)});
        return std::make_pair(v, XIv{lo, hi});
    }

    void infer_int_bounds(const std::vector<Poly> &eq_polys, const std::vector<Poly> &ineq_polys)
    {
        if (!int_active)
            return;
        const std::size_t n = atom_term.size();
        std::vector<char> missing(n, 0);
        for (std::size_t i = 0; i < n; ++i)
            if (!atom_lo[i] || !atom_hi[i])
            {
                missing[i] = 1;
                ++int_missing;
            }
        if (int_missing == 0)
            return;
        int_infer_ran = true;
        std::vector<XIv> B(n);
        for (std::size_t i = 0; i < n; ++i)
            B[i] = XIv{atom_lo[i], atom_hi[i]};
        for (const auto &[v, c] : int_fixed)
            x_narrow(B, v, x_point(c));
        std::vector<const Poly *> eq_list;
        std::unordered_set<std::string> keys;
        const std::vector<Poly> *lists[] = {&eq_polys, &raw_native_eqs};
        for (const std::vector<Poly> *list : lists)
            for (const Poly &p : *list)
                if (keys.insert(normal_key(p)).second)
                    eq_list.push_back(&p);
        std::vector<const Poly *> uni;
        for (const Poly *p : eq_list)
            if (poly_vars(*p).size() == 1)
                uni.push_back(p);
        // R6 does not depend on the ranges: once per equation
        std::vector<std::optional<std::pair<int, XIv>>> uni_roots(uni.size());
        std::vector<char> uni_done(uni.size(), 0);
        XView V;
        V.base = &B;
        const auto get = [&](int v) -> const XIv & { return V.at(v); };
        const auto set = [&](int v, const XIv &iv) { return x_narrow(B, v, iv); };
        std::size_t round = 0;
        // since the start of the Int work in collect() (x_t0)
        const auto spent = [&]() { return std::chrono::duration<double>(clk::now() - x_t0).count(); };
        const auto out_of_time = [&]()
        {
            x_timed_out = x_timed_out || x_past_deadline();
            return x_timed_out;
        };
        while (round < opt.int_infer_rounds && !contradiction)
        {
            ++round;
            bool changed = false;
            for (const IntDomain &d : int_domains)
            {
                if (out_of_time())
                    break;
                std::optional<XIv> h;
                for (const z3::expr &t : d.terms)
                {
                    // an evaluation stopped by the deadline is unbounded: still a sound hull
                    const XIv r = x_meet(x_eval(t, V), B[d.atom]);
                    if (!x_empty(r))
                        h = h ? x_hull(*h, r) : r;
                }
                if (!h)
                    contradiction = true;
                else
                    changed |= x_narrow(B, d.atom, *h);
            }
            for (const IntDef &d : int_defs)
            {
                if (out_of_time())
                    break;
                changed |= x_narrow(B, d.atom, x_eval(d.term, V));
            }
            for (std::size_t k = 0; k < uni.size(); ++k)
            {
                if (out_of_time())
                    break;
                if (!uni_done[k])
                {
                    uni_roots[k] = x_univariate(*uni[k]);
                    uni_done[k] = 1;
                }
                if (!uni_roots[k])
                    continue;
                const auto &[v, roots] = *uni_roots[k];
                if (x_empty(roots))
                    contradiction = true; // no integer root
                else
                    changed |= x_narrow(B, v, roots);
            }
            for (const Poly *p : eq_list)
                if (!out_of_time())
                    changed |= x_tighten(*p, true, get, set);
            for (const Poly &p : ineq_polys)
                if (!out_of_time())
                    changed |= x_tighten(p, false, get, set);
            if (!changed || out_of_time())
                break;
        }
        int_rounds = round;
        std::size_t shown = 0;
        for (std::size_t i = 0; i < n; ++i)
        {
            // only the Int constants get the inferred ranges; the ranges of
            // the bit-vector atoms stay as they are
            if (!is_uninterpreted_const(atom_term[i]) || !atom_term[i].get_sort().is_int())
                continue;
            atom_lo[i] = B[i].lo;
            atom_hi[i] = B[i].hi;
            if (missing[i] && x_finite(B[i]))
            {
                ++int_now_bounded;
                if (shown++ < 200)
                    LOG_DEBUG(log, "rangelift", "int bound " + atom_text[i] + " in " + x_string(B[i]));
            }
        }
        int_seconds = spent();
        LOG_INFO(log, "rangelift",
                 "int bound inference: " + std::to_string(int_now_bounded) + " of " +
                     std::to_string(int_missing) + " atoms without a finite range now bounded, " +
                     std::to_string(int_rounds) + " rounds, " + std::to_string(int_updates) +
                     " updates, " + std::to_string(raw_native_eqs.size()) + " native equations, " +
                     std::to_string(int_defs.size()) + " definitions, " +
                     std::to_string(int_domains.size()) + " domains, " +
                     std::to_string(ineq_polys.size()) + " inequalities" +
                     (int_capped ? ", " + std::to_string(int_capped) + " evaluation(s) cut off (" +
                                       std::to_string(x_plain_since.size()) + " term(s) without conditions)"
                                 : "") +
                     (limited_refused.empty() ? ""
                                              : ", " + std::to_string(limited_refused.size()) +
                                                    " term(s) not expanded") +
                     (x_timed_out ? ", time limit" : "") +
                     (contradiction ? ", contradiction" : "") + ", " +
                     std::to_string(int_seconds) + " s");
    }

    // A top-level disjunction of comparisons ((or C1 ... Cn), or (not (and A1
    // ... An))) as the list of its disjuncts p_i <= 0. Constant disjuncts are
    // decided here: a true one makes the whole assertion useless (false is
    // returned), a false one is left out.
    bool disjunction_polys(const z3::expr &g, std::vector<Poly> &out)
    {
        std::vector<std::pair<z3::expr, bool>> parts;
        if (g.is_app() && g.decl().decl_kind() == Z3_OP_OR)
            for (unsigned i = 0; i < g.num_args(); ++i)
                parts.emplace_back(g.arg(i), false);
        else if (g.is_app() && g.decl().decl_kind() == Z3_OP_NOT && g.arg(0).is_app() &&
                 g.arg(0).decl().decl_kind() == Z3_OP_AND)
            for (unsigned i = 0; i < g.arg(0).num_args(); ++i)
                parts.emplace_back(g.arg(0).arg(i), true);
        else
            return false;
        for (auto &[e, negated] : parts)
        {
            // (not C) inside an or
            bool neg = negated;
            z3::expr c = e;
            if (c.is_app() && c.decl().decl_kind() == Z3_OP_NOT)
            {
                neg = !neg;
                c = c.arg(0);
            }
            Poly p;
            if (!comparison_poly(c, neg, p))
                return false;
            const std::optional<mpz_class> k = poly_constant(p);
            if (k)
            {
                if (*k <= 0)
                    return false; // this disjunct always holds
                continue;         // never holds
            }
            out.push_back(std::move(p));
        }
        return true;
    }

    // poly_interval / term_interval multiply the ends exactly: a monomial of
    // degree D over b-bit ranges reaches about D*b bits. For inputs with Int
    // constants, whose ranges can have any width, this work is limited: per
    // evaluation (exact_interval_work), and the evaluations above
    // exact_interval_free share exact_interval_total over the prepass (the
    // cheap ones are not counted, so that costly
    // facts cannot use up the work of the others). Beyond it an evaluation is
    // not done: a bound is then not narrowed, a fact not lifted or a part not
    // refuted, which is sound. Pure bit-vector inputs: no limit, as before.
    static constexpr double exact_interval_work = 1e8;
    static constexpr double exact_interval_free = 1e5;
    static constexpr double exact_interval_total = 2e9;
    double exact_work_used = 0; // of the counted evaluations
    double exact_work_free = 0; // of the others (for the log)
    bool exact_work_exhausted = false;

    // The work of one exact evaluation of p over the bounds, in GMP limb
    // operations: iv_mul makes four products, each 1 + limbs(x) * limbs(y)
    // (a zero end has no limbs); the ends of the partial products are followed
    // with their signs (non-negative ranges give one large product, not four);
    // each term is copied and added (lo and hi). for_tighten: tighten_* also
    // subtract a term from the total and divide by its coefficient, per linear
    // atom. It stops counting past exact_interval_work.
    double exact_interval_estimate(const Poly &p, bool for_tighten) const
    {
        double work = 0;
        double top = 0;         // the largest end of a term, in limbs
        double linear_limbs = 0; // sum over the linear terms of limbs(coeff) + 1
        const auto mul = [](double x, double y) { return x == 0 || y == 0 ? 0.0 : x + y; };
        for (const auto &[mono, coeff] : p)
        {
            double lo = static_cast<double>(mpz_size(coeff.get_mpz_t()));
            double hi = lo;
            int sign = sgn(coeff); // +1: the range is >= 0, -1: <= 0, 0: either
            for (int v : mono)
            {
                const Interval &b = bounds[v];
                const double blo = static_cast<double>(mpz_size(b.lo.get_mpz_t()));
                const double bhi = static_cast<double>(mpz_size(b.hi.get_mpz_t()));
                work += 4 + lo * blo + lo * bhi + hi * blo + hi * bhi;
                const int bs = b.lo >= 0 ? 1 : b.hi <= 0 ? -1 : 0;
                double nlo, nhi;
                if (sign == 1 && bs == 1)
                    nlo = mul(lo, blo), nhi = mul(hi, bhi);
                else if (sign == 1 && bs == -1)
                    nlo = mul(hi, blo), nhi = mul(lo, bhi);
                else if (sign == -1 && bs == 1)
                    nlo = mul(lo, bhi), nhi = mul(hi, blo);
                else if (sign == -1 && bs == -1)
                    nlo = mul(hi, bhi), nhi = mul(lo, blo);
                else
                    nlo = nhi = std::max({mul(lo, blo), mul(lo, bhi), mul(hi, blo), mul(hi, bhi)});
                sign = sign == 0 || bs == 0 ? 0 : sign * bs;
                lo = nlo;
                hi = nhi;
            }
            work += 4 + 3 * (lo + hi);
            top = std::max({top, lo, hi});
            if (mono.size() == 1)
                linear_limbs += static_cast<double>(mpz_size(coeff.get_mpz_t())) + 1;
            if (work > exact_interval_work)
                return work;
        }
        if (for_tighten)
            work += 8 * (linear_limbs + (top + 1) * linear_limbs);
        return work;
    }

    bool exact_interval_cheap(const Poly &p, bool for_tighten = false)
    {
        if (!has_int)
            return true;
        const double work = exact_interval_estimate(p, for_tighten);
        if (work > exact_interval_work)
            return false;
        if (work <= exact_interval_free)
        {
            exact_work_free += work;
            return true;
        }
        if (exact_work_exhausted)
            return false;
        if (exact_work_used + work > exact_interval_total)
        {
            exact_work_exhausted = true;
            LOG_INFO(log, "rangelift", "exact interval work limit reached: later evaluations are skipped");
            return false;
        }
        exact_work_used += work;
        return true;
    }

    // Lemma 1 on the current bounds: the range of p lies in [1-n, n-1]. With
    // --range-lift-bitsum-lift-only, p must also have one of the forms of
    // bitsum_form; every lift of a congruence goes through this test.
    bool inside_mod(const Poly &p, const mpz_class &n)
    {
        if (opt.bitsum_lift_only && !bitsum_form(p))
        {
            ++bitsum_refused;
            return false;
        }
        return exact_interval_cheap(p) && strictly_inside(poly_interval(p, bounds), n);
    }

    // (--range-lift-bitsum-lift-only) The integer facts that the procedure of
    // CAV'24 (BitSplit, Sect. 4.3) derives in effect: (1) X - Y, X - c, c - X
    // and X, the equalities its sparse basis admits (isEq); (2) a difference of
    // two bit sums plus a constant, sum 2^i X_i - sum 2^j Y_j + c, every X_i and
    // Y_j an atom with bounds within [0, 1] (a bit) and no exponent twice on the
    // same side: from equal bit sums its extraProp propagates equal bits, and
    // from a bit sum equal to a constant the bits of the constant - what the
    // radix split derives from such a fact. A constant is kept too (a non-zero
    // one is a contradiction, like 1 in a basis).
    std::size_t bitsum_refused = 0; // lifts refused for the form (for the summary)

    bool bitsum_form(const Poly &p) const
    {
        std::vector<std::pair<int, const mpz_class *>> terms;
        bool constant = false;
        for (const auto &[mono, coeff] : p)
        {
            if (mono.empty())
            {
                constant = true;
                continue;
            }
            if (mono.size() != 1)
                return false;
            terms.emplace_back(mono[0], &coeff);
        }
        if (terms.size() == 1 && abs_value(*terms[0].second) == 1)
            return true; // X - c, c - X, X
        if (terms.size() == 2 && !constant && abs_value(*terms[0].second) == 1 &&
            *terms[0].second == -*terms[1].second)
            return true; // X - Y
        std::set<std::size_t> pos, neg;
        for (const auto &[v, c] : terms)
        {
            if (static_cast<std::size_t>(v) >= bounded.size() || !bounded[v] || bounds[v].lo < 0 ||
                bounds[v].hi > 1)
                return false; // not a bit
            const mpz_class a = abs_value(*c);
            if (mpz_popcount(a.get_mpz_t()) != 1)
                return false; // not a power of two
            const std::size_t k = mpz_sizeinbase(a.get_mpz_t(), 2) - 1;
            if (!(*c > 0 ? pos : neg).insert(k).second)
                return false; // the same power twice on a side
        }
        return true;
    }

    // false: gated
    bool collect()
    {
        for (const z3::expr &a : asserts)
            flatten_and(a, facts);

        // Cheap gate first: without a top-level eqmod fact with a constant
        // modulus there is nothing to lift (spec 3.1).
        bool candidate = false;
        for (const z3::expr &g : facts)
            if (const unsigned k = eqmod_arity(g))
            {
                const std::optional<mpz_class> n = eqmod_modulus(g, k);
                if (n && *n >= 2)
                {
                    candidate = true;
                    if (!poly_sort)
                        poly_sort = g.arg(0).get_sort();
                }
            }
        if (opt.require_mod_facts && !candidate)
            return false;
        has_int = has_int_constant(facts);
        int_active = opt.int_infer && has_int;
        if (opt.int_infer && !int_active)
            LOG_DEBUG(log, "rangelift", "int inference: inactive (no Int constant)");
        // --range-lift-int-infer-seconds limits the Int work from here on: the
        // expansion of the native Int constraints and the bound inference
        if (int_active)
            x_t0 = clk::now();

        std::vector<Poly> raw_eqs;
        std::vector<std::pair<Poly, mpz_class>> raw_mods;
        std::vector<std::pair<Poly, mpz_class>> raw_negated;
        std::vector<std::vector<std::pair<Poly, mpz_class>>> raw_or_mods;
        std::vector<BvBound> bv_bounds;
        std::vector<IntBound> int_bounds;
        for (const z3::expr &g : facts)
        {
            if (!g.is_app())
                continue;
            try
            {
                if (is_eqp(g))
                {
                    if (!poly_sort)
                        poly_sort = g.arg(0).get_sort();
                    Poly p = poly_of(g.arg(0));
                    add_scaled(p, poly_of(g.arg(1)), -1);
                    if (!p.empty())
                        raw_eqs.push_back(std::move(p));
                }
                else if (const unsigned k = eqmod_arity(g))
                {
                    Poly p = poly_of(g.arg(0));
                    add_scaled(p, poly_of(g.arg(1)), -1);
                    const std::optional<mpz_class> n = eqmod_modulus(g, k);
                    if (!n)
                        throw Unsupported("non-constant modulus");
                    if (*n >= 2 && !p.empty())
                        raw_mods.emplace_back(std::move(p), *n);
                }
                else if (g.decl().decl_kind() == Z3_OP_NOT && g.arg(0).is_app() &&
                         eqmod_arity(g.arg(0)))
                {
                    // (not (A = B mod n)): the property of a value check
                    const z3::expr x = g.arg(0);
                    const std::optional<mpz_class> n = eqmod_modulus(x, eqmod_arity(x));
                    if (n && *n >= 2)
                    {
                        Poly p = poly_of(x.arg(0));
                        add_scaled(p, poly_of(x.arg(1)), -1);
                        raw_negated.emplace_back(std::move(p), *n);
                    }
                }
                else
                {
                    const Z3_decl_kind kind = g.decl().decl_kind();
                    if (g.num_args() == 2 &&
                        (kind == Z3_OP_ULEQ || kind == Z3_OP_ULT || kind == Z3_OP_UGEQ ||
                         kind == Z3_OP_UGT || kind == Z3_OP_EQ))
                        bv_bound(g, kind, bv_bounds);
                    else if (g.num_args() == 2 &&
                             (kind == Z3_OP_LE || kind == Z3_OP_LT || kind == Z3_OP_GE ||
                              kind == Z3_OP_GT))
                        int_bound(g, kind, int_bounds);
                    else if (int_active && kind == Z3_OP_NOT && g.arg(0).is_app() &&
                             g.arg(0).num_args() == 2)
                    {
                        // (not (v op c)) bounds v like the opposite comparison
                        const Z3_decl_kind k = g.arg(0).decl().decl_kind();
                        if (k == Z3_OP_LE)
                            int_bound(g.arg(0), Z3_OP_GT, int_bounds);
                        else if (k == Z3_OP_LT)
                            int_bound(g.arg(0), Z3_OP_GE, int_bounds);
                        else if (k == Z3_OP_GE)
                            int_bound(g.arg(0), Z3_OP_LT, int_bounds);
                        else if (k == Z3_OP_GT)
                            int_bound(g.arg(0), Z3_OP_LE, int_bounds);
                    }
                    if ((opt.uniq_or_domains || opt.uniq_or_split) && kind == Z3_OP_OR)
                        uq_collect_or(g, raw_or_mods);
                    if (int_active)
                        native_int_fact(g);
                }
            }
            catch (const Unsupported &ex)
            {
                ++skipped[ex.what()];
                ++stats.skipped_facts;
            }
        }
        stats.eq_facts = raw_eqs.size();
        stats.mod_facts = raw_mods.size();

        // Top-level comparisons of compound bit-vector terms (for example the
        // range of a multi-word number) become linear facts for the bounds.
        for (const BvBound &b : bv_bounds)
        {
            auto [it, inserted] = const_range.emplace(b.bv, Interval{b.lo, b.hi});
            if (!inserted)
                it->second = Interval{std::max(it->second.lo, b.lo), std::min(it->second.hi, b.hi)};
        }
        std::vector<Poly> raw_ineqs;
        std::vector<std::vector<Poly>> raw_disjunctions;
        for (const z3::expr &g : facts)
        {
            if (g.is_app() && g.decl().decl_kind() == Z3_OP_NOT)
                comparison_fact(g.arg(0), true, raw_ineqs);
            else
                comparison_fact(g, false, raw_ineqs);
            std::vector<Poly> parts;
            if (disjunction_polys(g, parts))
            {
                if (parts.empty())
                    contradiction = true; // every disjunct is false
                else if (parts.size() == 1)
                    raw_ineqs.push_back(std::move(parts[0]));
                else
                    raw_disjunctions.push_back(std::move(parts));
            }
        }

        for (const BvBound &b : bv_bounds)
        {
            auto it = unsigned_of.find(b.bv);
            if (it == unsigned_of.end())
                continue;
            for (int id : it->second)
            {
                if (b.lo > *atom_lo[id])
                    atom_lo[id] = b.lo;
                if (b.hi < *atom_hi[id])
                    atom_hi[id] = b.hi;
            }
        }
        for (const IntBound &b : int_bounds)
        {
            auto it = atom_id.find(b.var);
            if (it == atom_id.end())
                continue;
            const int id = it->second;
            if (b.lo && (!atom_lo[id] || *b.lo > *atom_lo[id]))
                atom_lo[id] = b.lo;
            if (b.hi && (!atom_hi[id] || *b.hi < *atom_hi[id]))
                atom_hi[id] = b.hi;
        }

        if (!limited_refused.empty())
            LOG_INFO(log, "rangelift",
                     std::to_string(limited_refused.size()) +
                         " native Int term(s) not expanded (work, degree or coefficient limit, or "
                         "the time limit)");
        // Ranges for the Int constants that still miss a bound, before the
        // usable classification below.
        infer_int_bounds(raw_eqs, raw_ineqs);

        // Renumber the atoms in the order of their text, so that Singular
        // sees the variables in the same order as the reference implementation.
        const std::size_t count = atom_term.size();
        std::vector<int> order(count);
        for (std::size_t i = 0; i < count; ++i)
            order[i] = static_cast<int>(i);
        std::sort(order.begin(), order.end(),
                  [&](int x, int y) { return atom_text[x] < atom_text[y]; });
        std::vector<int> rank(count);
        for (std::size_t i = 0; i < count; ++i)
            rank[order[i]] = static_cast<int>(i);
        const auto remap = [&](const Poly &p)
        {
            Poly r;
            for (const auto &[mono, coeff] : p)
            {
                Mono m;
                m.reserve(mono.size());
                for (int v : mono)
                    m.push_back(rank[v]);
                std::sort(m.begin(), m.end());
                r.emplace(std::move(m), coeff);
            }
            return r;
        };
        {
            std::vector<z3::expr> terms;
            std::vector<std::string> texts;
            std::vector<std::optional<mpz_class>> los, his;
            for (int old : order)
            {
                terms.push_back(atom_term[old]);
                texts.push_back(atom_text[old]);
                los.push_back(atom_lo[old]);
                his.push_back(atom_hi[old]);
            }
            atom_term = std::move(terms);
            atom_text = std::move(texts);
            atom_lo = std::move(los);
            atom_hi = std::move(his);
            for (auto &[ast, id] : atom_id)
                id = rank[id];
            for (auto &[ast, ids] : unsigned_of)
                for (int &id : ids)
                    id = rank[id];
        }
        bounds.assign(count, Interval{0, 0});
        bounded.assign(count, false);
        for (std::size_t i = 0; i < count; ++i)
            if (atom_lo[i] && atom_hi[i])
            {
                bounds[i] = Interval{*atom_lo[i], *atom_hi[i]};
                bounded[i] = true;
            }
        const auto usable = [&](const Fact &f)
        {
            return std::all_of(f.vars.begin(), f.vars.end(), [&](int v) { return bounded[v]; });
        };
        for (const Poly &p : raw_eqs)
        {
            Fact f = make_fact(remap(p));
            if (usable(f))
                eqs.push_back(std::move(f));
        }
        for (const auto &[p, n] : raw_mods)
        {
            Fact f = make_fact(remap(p));
            if (usable(f))
                mods.push_back({std::move(f), n});
        }
        for (const Poly &p : raw_ineqs)
        {
            Fact f = make_fact(remap(p));
            if (usable(f))
                ineqs.push_back(std::move(f));
        }
        for (const auto &[p, n] : raw_negated)
            negated.push_back({make_fact(remap(p)), n});
        for (const std::vector<std::pair<Poly, mpz_class>> &d : raw_or_mods)
        {
            std::vector<std::pair<Poly, mpz_class>> parts;
            for (const auto &[p, n] : d)
                parts.emplace_back(remap(p), n);
            uq_or_mods.push_back(std::move(parts));
        }
        for (const std::vector<Poly> &d : raw_disjunctions)
        {
            std::vector<Fact> parts;
            for (const Poly &p : d)
                parts.push_back(make_fact(remap(p)));
            if (!std::all_of(parts.begin(), parts.end(), usable))
                continue;
            if (int_infer_ran && opt.int_disj_refute)
            {
                // A part p <= 0 with min p > 0 never holds (R8). Only
                // a fully refuted disjunction is used (a contradiction); a
                // partly refuted one stays as it is for the LP checks, which
                // decide it faster than an inequality in the LP (8bitword_range).
                std::size_t refuted_here = 0;
                for (const Fact &f : parts)
                    if (exact_interval_cheap(f.poly) && poly_interval(f.poly, bounds).lo > 0)
                        ++refuted_here;
                if (refuted_here == parts.size())
                {
                    int_refuted_parts += refuted_here;
                    contradiction = true;
                    LOG_DEBUG(log, "rangelift", "disjunction refuted by the atom ranges");
                    continue;
                }
            }
            disjunctions.push_back(std::move(parts));
        }
        stats.inequalities = ineqs.size();
        stats.disjunctions = disjunctions.size();
        stats.negated = negated.size();
        stats.usable_eq_facts = eqs.size();
        stats.usable_mod_facts = mods.size();
        if (int_infer_ran && contradiction)
            return true; // derive() reports it (1 = 0)
        return !(opt.require_mod_facts && mods.empty());
    }

    // ---- derivation --------------------------------------------------------

    // Interval propagation through the atoms that occur only linearly in an
    // integer fact (spec 3.3).
    void tighten()
    {
        for (int round = 0; round < 100; ++round)
        {
            bool changed = false;
            const auto tighten_equation = [&](const Fact &f)
            {
                const Poly &p = f.poly;
                std::vector<int> elsewhere;
                std::vector<std::pair<std::size_t, std::pair<int, const mpz_class *>>> linear;
                std::size_t index = 0;
                for (const auto &[mono, coeff] : p)
                {
                    if (mono.size() == 1)
                        linear.push_back({index, {mono[0], &coeff}});
                    else
                        elsewhere.insert(elsewhere.end(), mono.begin(), mono.end());
                    ++index;
                }
                std::sort(elsewhere.begin(), elsewhere.end());
                // only an atom that occurs just linearly can be narrowed
                if (std::all_of(linear.begin(), linear.end(),
                                [&](const auto &l)
                                { return std::binary_search(elsewhere.begin(), elsewhere.end(), l.second.first); }) ||
                    !exact_interval_cheap(p, true))
                    return;
                std::vector<Interval> terms;
                terms.reserve(p.size());
                Interval total{0, 0};
                for (const auto &[mono, coeff] : p)
                {
                    terms.push_back(term_interval(mono, coeff, bounds));
                    total.lo += terms.back().lo;
                    total.hi += terms.back().hi;
                }
                for (const auto &[i, entry] : linear)
                {
                    const int v = entry.first;
                    const mpz_class &a = *entry.second;
                    if (std::binary_search(elsewhere.begin(), elsewhere.end(), v))
                        continue;
                    // a*v = -rest
                    const mpz_class neg_lo = -(total.hi - terms[i].hi);
                    const mpz_class neg_hi = -(total.lo - terms[i].lo);
                    mpz_class lo, hi;
                    if (a > 0)
                    {
                        mpz_cdiv_q(lo.get_mpz_t(), neg_lo.get_mpz_t(), a.get_mpz_t());
                        mpz_fdiv_q(hi.get_mpz_t(), neg_hi.get_mpz_t(), a.get_mpz_t());
                    }
                    else
                    {
                        mpz_cdiv_q(lo.get_mpz_t(), neg_hi.get_mpz_t(), a.get_mpz_t());
                        mpz_fdiv_q(hi.get_mpz_t(), neg_lo.get_mpz_t(), a.get_mpz_t());
                    }
                    Interval next{std::max(bounds[v].lo, lo), std::min(bounds[v].hi, hi)};
                    if (next.lo > next.hi)
                        contradiction = true;
                    if ((next.lo != bounds[v].lo || next.hi != bounds[v].hi) && next.lo <= next.hi)
                    {
                        bounds[v] = next;
                        changed = true;
                        const Interval t = term_interval(Mono{v}, a, bounds);
                        total.lo += t.lo - terms[i].lo;
                        total.hi += t.hi - terms[i].hi;
                        terms[i] = t;
                    }
                }
            };
            for (const Fact &f : eqs)
                tighten_equation(f);
            for (const Fact &f : aux_eqs)
                tighten_equation(f);
            for (const Fact &f : ineqs)
                changed |= tighten_inequality(f.poly);
            if (!changed)
                return;
        }
    }

    // p <= 0: a*v <= -rest for an atom v that occurs only linearly.
    bool tighten_inequality(const Poly &p)
    {
        bool changed = false;
        std::vector<int> elsewhere;
        for (const auto &[mono, coeff] : p)
            if (mono.size() != 1)
                elsewhere.insert(elsewhere.end(), mono.begin(), mono.end());
        std::sort(elsewhere.begin(), elsewhere.end());
        // only an atom that occurs just linearly can be narrowed
        bool free_atom = false;
        for (const auto &[mono, coeff] : p)
            if (mono.size() == 1 && !std::binary_search(elsewhere.begin(), elsewhere.end(), mono[0]))
                free_atom = true;
        if (!free_atom || !exact_interval_cheap(p, true))
            return false;
        std::vector<Interval> terms;
        Interval total{0, 0};
        for (const auto &[mono, coeff] : p)
        {
            terms.push_back(term_interval(mono, coeff, bounds));
            total.lo += terms.back().lo;
            total.hi += terms.back().hi;
        }
        std::size_t i = 0;
        for (const auto &[mono, coeff] : p)
        {
            const std::size_t index = i++;
            if (mono.size() != 1 || std::binary_search(elsewhere.begin(), elsewhere.end(), mono[0]))
                continue;
            const int v = mono[0];
            const mpz_class limit = -(total.lo - terms[index].lo);
            Interval next = bounds[v];
            mpz_class q;
            if (coeff > 0)
            {
                mpz_fdiv_q(q.get_mpz_t(), limit.get_mpz_t(), coeff.get_mpz_t());
                next.hi = std::min(next.hi, q);
            }
            else
            {
                mpz_cdiv_q(q.get_mpz_t(), limit.get_mpz_t(), coeff.get_mpz_t());
                next.lo = std::max(next.lo, q);
            }
            if (next.lo > next.hi)
                contradiction = true;
            if ((next.lo != bounds[v].lo || next.hi != bounds[v].hi) && next.lo <= next.hi)
            {
                bounds[v] = next;
                changed = true;
                const Interval t = term_interval(mono, coeff, bounds);
                total.lo += t.lo - terms[index].lo;
                total.hi += t.hi - terms[index].hi;
                terms[index] = t;
            }
        }
        return changed;
    }

    // Bounds from the linear relaxation: maximize and minimize every atom of
    // the linear facts subject to all linear facts, inequalities and bounds
    // (over the reals, so the bounds hold for every integer model as well).
    // Interval propagation sees one fact at a time; this sees their linear
    // combinations, e.g. R*s = T + m*p from the carry equations of a
    // multi-word Montgomery reduction together with T < p*R.
    static constexpr std::size_t lp_one_shot_atoms = 2000;
    std::size_t lp_signature = 0;
    std::size_t lp_probe_signature = 0;
    std::vector<char> lp_done; // atoms maximized by an earlier call
    std::size_t lp_dumps = 0;
    // parts of disjunctions[i] shown infeasible by the relaxation
    std::vector<std::vector<char>> refuted;
    // a disjunct just became an inequality: the next relaxation may well be
    // infeasible, and gets more time to show it
    bool lp_decisive = false;

    // probes_only: one feasibility check per bound (fast; allowed a few
    // seconds past the budget), without the optimization.
    bool lp_tighten(bool probes_only = false)
    {
        if (opt.lp_timeout <= 0 || (!probes_only && over_budget()) ||
            (probes_only && elapsed() > limit_s + opt.lp_probe_timeout))
            return false;
        std::vector<const Poly *> linear_eqs;
        for (const Fact &f : eqs)
            if (std::all_of(f.poly.begin(), f.poly.end(),
                            [](const auto &t) { return t.first.size() <= 1; }))
                linear_eqs.push_back(&f.poly);
        for (const Fact &f : aux_eqs)
            linear_eqs.push_back(&f.poly);
        std::vector<const Poly *> linear_ineqs;
        for (const Fact &f : ineqs)
            if (std::all_of(f.poly.begin(), f.poly.end(),
                            [](const auto &t) { return t.first.size() <= 1; }))
                linear_ineqs.push_back(&f.poly);
        const std::size_t signature = linear_eqs.size() * 1000003 + linear_ineqs.size();
        std::size_t &last = probes_only ? lp_probe_signature : lp_signature;
        if (linear_eqs.empty() || signature == last)
            return false;
        last = signature;

        // Presolve: atoms equal by a fact a*x - a*y = 0 share one LP variable.
        std::vector<int> rep(atom_term.size());
        for (std::size_t v = 0; v < rep.size(); ++v)
            rep[v] = static_cast<int>(v);
        const auto find = [&](int v)
        {
            while (rep[v] != v)
                v = rep[v] = rep[rep[v]];
            return v;
        };
        for (const Fact &f : eqs)
        {
            const Poly &p = f.poly;
            if (p.size() == 2 && p.begin()->first.size() == 1 &&
                std::next(p.begin())->first.size() == 1 &&
                p.begin()->second == -std::next(p.begin())->second)
            {
                const int a = find(p.begin()->first[0]);
                const int b = find(std::next(p.begin())->first[0]);
                if (a != b)
                    rep[std::max(a, b)] = std::min(a, b);
            }
        }
        const auto substitute = [&](const Poly &p)
        {
            Poly r;
            for (const auto &[mono, coeff] : p)
                add_scaled(r, mono.empty() ? poly_const(coeff)
                                           : poly_mul(poly_atom(find(mono[0])), poly_const(coeff)),
                           1);
            return r;
        };
        // (after the substitution many equations are the same)
        std::vector<Poly> lp_eqs;
        std::unordered_set<std::string> lp_eq_keys;
        for (const Poly *p : linear_eqs)
        {
            Poly r = substitute(*p);
            if (!r.empty() && lp_eq_keys.insert(normal_key(r)).second)
                lp_eqs.push_back(std::move(r));
        }
        std::vector<Poly> lp_ineqs;
        for (const Poly *p : linear_ineqs)
            lp_ineqs.push_back(substitute(*p));
        // The linear parts of the top-level disjunctions, each checked on its
        // own: when every part of one is infeasible the input has no model,
        // and when all but one are, that one holds in every model.
        refuted.resize(disjunctions.size());
        std::vector<std::pair<std::size_t, std::size_t>> checks;
        std::vector<Poly> check_polys;
        for (std::size_t i = 0; i < disjunctions.size(); ++i)
        {
            refuted[i].resize(disjunctions[i].size(), 0);
            if (std::count(refuted[i].begin(), refuted[i].end(), 0) <= 1)
                continue; // already decided
            for (std::size_t j = 0; j < disjunctions[i].size(); ++j)
            {
                const Poly &p = disjunctions[i][j].poly;
                if (!refuted[i][j] && std::all_of(p.begin(), p.end(),
                                                  [](const auto &t) { return t.first.size() <= 1; }))
                {
                    checks.emplace_back(i, j);
                    check_polys.push_back(substitute(p));
                }
            }
        }
        std::vector<Interval> class_bounds(atom_term.size());
        std::vector<char> in_lp(atom_term.size(), 0);
        std::vector<int> atoms;
        for (const std::vector<Poly> *list : {&lp_eqs, &lp_ineqs, &check_polys})
            for (const Poly &p : *list)
                for (const auto &[mono, coeff] : p)
                    for (int v : mono)
                        if (!in_lp[v])
                        {
                            in_lp[v] = 1;
                            atoms.push_back(v);
                            class_bounds[v] = bounds[v];
                        }
        for (std::size_t v = 0; v < atom_term.size(); ++v)
        {
            const int r = find(static_cast<int>(v));
            if (in_lp[r] && bounded[v])
                class_bounds[r] = Interval{std::max(class_bounds[r].lo, bounds[v].lo),
                                           std::min(class_bounds[r].hi, bounds[v].hi)};
        }
        if (atoms.empty() || atoms.size() > opt.lp_max_atoms)
            return false;

        // Goals: the upper and the lower bound of every variable, those not
        // optimized by an earlier call first, then by weight (the largest
        // coefficient of the variable in a linear equation: the top word of a
        // multi-word number comes first), then the smaller ranges (a probe
        // can fix a top word or a carry, hardly a whole number). One
        // objective at a time: z3's box mode is much slower here.
        std::vector<mpz_class> weight(atom_term.size(), 0);
        for (const Poly &p : lp_eqs)
            for (const auto &[mono, coeff] : p)
                if (mono.size() == 1)
                    weight[mono[0]] = std::max(weight[mono[0]], abs_value(coeff));
        std::vector<int> goals; // v >= 0: maximize atom v; ~v: minimize it
        for (int v : atoms)
            if (class_bounds[v].lo != class_bounds[v].hi)
            {
                goals.push_back(v);
                goals.push_back(~v);
            }
        lp_done.resize(2 * atom_term.size(), 0);
        const auto done_index = [&](int g)
        { return g >= 0 ? static_cast<std::size_t>(g) : atom_term.size() + static_cast<std::size_t>(~g); };
        std::stable_sort(goals.begin(), goals.end(),
                         [&](int x, int y)
                         {
                             if (lp_done[done_index(x)] != lp_done[done_index(y)])
                                 return lp_done[done_index(x)] < lp_done[done_index(y)];
                             const int u = x >= 0 ? x : ~x;
                             const int w = y >= 0 ? y : ~y;
                             if (weight[u] != weight[w])
                                 return weight[u] > weight[w];
                             return class_bounds[u].hi - class_bounds[u].lo <
                                    class_bounds[w].hi - class_bounds[w].lo;
                         });

        if (goals.empty() && checks.empty())
            return false;
        const auto t0 = clk::now();
        // (on a large relaxation every check solves it from scratch; more
        // time where a check can decide the input)
        const double scale = (atoms.size() >= lp_one_shot_atoms ? 3.0 : 1.0) * (lp_decisive ? 4.0 : 1.0);
        lp_decisive = false;
        const double limit = probes_only ? scale * opt.lp_probe_timeout
                                         : std::min(scale * opt.lp_timeout, std::max(1.0, limit_s - elapsed()));
        // The relaxation as SMT-LIB text for a child process (z3's optimizer
        // does not stop at its timeout inside the simplex; the child is killed).
        const auto real = [](const mpz_class &v)
        { return v < 0 ? "(- " + mpz_class(-v).get_str() + ".0)" : v.get_str() + ".0"; };
        const auto linear = [&](const Poly &p)
        {
            std::string terms;
            std::size_t count = 0;
            for (const auto &[mono, coeff] : p)
            {
                terms += ' ';
                terms += mono.empty() ? real(coeff)
                                      : "(* " + real(coeff) + " a" + std::to_string(mono[0]) + ")";
                ++count;
            }
            return count == 0 ? std::string("0.0") : count == 1 ? terms.substr(1) : "(+" + terms + ")";
        };
        // Carries: the variable with the largest coefficient of an equation
        // (q in x + y + q' = r + 2^w*q) that occurs in exactly one other
        // equation, with coefficient 1 or -1 (the next step adds it), and
        // nowhere else. Their bounds follow from the equations up to
        // rounding, and z3's simplex is much faster without them on long
        // carry chains: every claim is checked without them first (an
        // infeasible claim stays infeasible with them).
        std::vector<char> carry(atom_term.size(), 0);
        {
            std::vector<std::size_t> uses(atom_term.size(), 0);
            std::vector<std::size_t> unit_uses(atom_term.size(), 0);
            std::vector<char> elsewhere(atom_term.size(), 0);
            for (const Poly &p : lp_eqs)
                for (const auto &[mono, coeff] : p)
                    if (!mono.empty())
                    {
                        ++uses[mono[0]];
                        if (abs_value(coeff) == 1)
                            ++unit_uses[mono[0]];
                    }
            for (const std::vector<Poly> *list : {&lp_ineqs, &check_polys})
                for (const Poly &p : *list)
                    for (const auto &[mono, coeff] : p)
                        if (!mono.empty())
                            elsewhere[mono[0]] = 1;
            for (const Poly &p : lp_eqs)
            {
                int best = -1;
                bool unique = false;
                mpz_class top = 1;
                for (const auto &[mono, coeff] : p)
                {
                    if (mono.empty())
                        continue;
                    const mpz_class a = abs_value(coeff);
                    if (a > top)
                    {
                        top = a;
                        best = mono[0];
                        unique = true;
                    }
                    else if (a == top)
                        unique = false;
                }
                if (best >= 0 && unique && uses[best] == 2 && unit_uses[best] == 1 && !elsewhere[best])
                    carry[best] = 1;
            }
        }
        std::string text = probes_only ? std::string(";;@@PROBES_ONLY\n") : std::string();
        // a fresh solver for every check on large relaxations (see run_lp_child)
        if (atoms.size() >= lp_one_shot_atoms)
            text += ";;@@ONESHOT\n";
        bool any_carry = false;
        for (int v : atoms)
        {
            const std::string x = "a" + std::to_string(v);
            const bool relax = carry[v] && class_bounds[v].lo != class_bounds[v].hi;
            if (relax && !any_carry)
            {
                text += "(declare-const bnd Bool)\n";
                any_carry = true;
            }
            const std::string guard = relax ? "(assert (=> bnd " : "(assert ";
            const std::string close = relax ? ")))\n" : "))\n";
            text += "(declare-const " + x + " Real)\n" + guard + "(<= " + real(class_bounds[v].lo) +
                    " " + x + close + guard + "(<= " + x + " " + real(class_bounds[v].hi) + close;
        }
        for (const Poly &p : lp_eqs)
            text += "(assert (= " + linear(p) + " 0.0))\n";
        for (const Poly &p : lp_ineqs)
            if (!p.empty())
                text += "(assert (<= " + linear(p) + " 0.0))\n";
        // a part to refute is asserted under its own name
        for (std::size_t k = 0; k < checks.size(); ++k)
        {
            const std::string name = "k" + std::to_string(k);
            text += "(declare-const " + name + " Bool)\n(assert (=> " + name + " (<= " +
                    linear(check_polys[k]) + " 0.0)))\n";
        }
        text += std::string(child_goals_marker) + "\n";
        for (std::size_t k = 0; k < checks.size(); ++k)
            text += "chk k" + std::to_string(k) + "\n";
        for (int g : goals)
        {
            const int v = g >= 0 ? g : ~g;
            text += (g >= 0 ? "max a" : "min a") + std::to_string(v) + " " +
                    class_bounds[v].lo.get_str() + " " + class_bounds[v].hi.get_str() + "\n";
        }
        if (!opt.lp_dump.empty())
        {
            std::ofstream dump(opt.lp_dump, std::ios::app);
            dump << "; ---- LP " << ++lp_dumps << " ----\n";
            for (int v : atoms)
                dump << "; a" << v << " = " << atom_text[v] << "\n";
            dump << text;
        }
        const ChildRun run = run_child(self_exe, lp_child_flag, text, limit, nullptr);
        bool changed = false;
        std::size_t solved = 0;
        std::size_t refuted_now = 0;
        for (const std::string &line : run.lines)
        {
            if (line == "infeasible")
            {
                // no real solution: no integer one either
                contradiction = true;
                changed = true;
                break;
            }
            // "chk k<k>\tunsat"
            if (line.rfind("chk k", 0) == 0 && line.size() > 5)
            {
                const std::size_t k = std::strtoul(line.c_str() + 5, nullptr, 10);
                if (k < checks.size() && line.substr(line.find('\t') + 1) == "unsat")
                {
                    refuted[checks[k].first][checks[k].second] = 1;
                    ++refuted_now;
                }
                continue;
            }
            // "max a<v>\t<value>" or "min a<v>\t<value>"
            const std::size_t tab = line.find('\t');
            if (line.size() < 6 || line.compare(3, 2, " a") != 0 || tab == std::string::npos)
                continue;
            const bool is_max = line.compare(0, 3, "max") == 0;
            const int v = std::atoi(line.c_str() + 5);
            if (v < 0 || static_cast<std::size_t>(v) >= atom_term.size())
                continue;
            ++solved;
            lp_done[done_index(is_max ? v : ~v)] = 1;
            mpq_class value;
            if (value.set_str(line.substr(tab + 1), 10) != 0)
                continue;
            value.canonicalize();
            mpz_class r;
            if (is_max)
                mpz_fdiv_q(r.get_mpz_t(), value.get_num_mpz_t(), value.get_den_mpz_t());
            else
                mpz_cdiv_q(r.get_mpz_t(), value.get_num_mpz_t(), value.get_den_mpz_t());
            for (std::size_t u = 0; u < atom_term.size(); ++u)
            {
                if (!bounded[u] || find(static_cast<int>(u)) != v)
                    continue;
                Interval next = bounds[u];
                if (is_max)
                    next.hi = std::min(next.hi, r);
                else
                    next.lo = std::max(next.lo, r);
                if ((next.lo != bounds[u].lo || next.hi != bounds[u].hi) && next.lo <= next.hi)
                {
                    bounds[u] = next;
                    changed = true;
                    ++stats.lp_bounds;
                }
            }
        }
        if (refuted_now > 0)
        {
            stats.refuted_parts += refuted_now;
            // every disjunction checked here had two or more open parts
            std::vector<std::size_t> checked;
            for (const auto &[i, j] : checks)
                if (checked.empty() || checked.back() != i)
                    checked.push_back(i);
            for (std::size_t i : checked)
            {
                const auto open = std::find(refuted[i].begin(), refuted[i].end(), 0);
                if (open == refuted[i].end())
                    contradiction = true;
                else if (std::count(refuted[i].begin(), refuted[i].end(), 0) == 1)
                {
                    // the last open part holds in every model
                    ineqs.push_back(disjunctions[i][open - refuted[i].begin()]);
                    changed = true;
                    lp_decisive = true;
                }
            }
            if (contradiction)
                changed = true;
        }
        LOG_DEBUG(log, "rangelift",
                  "LP bounds: " + std::to_string(atoms.size()) + " variable(s) for " +
                      std::to_string(atom_term.size()) + " atom(s), " +
                      std::to_string(lp_eqs.size()) + " equation(s), " +
                      std::to_string(lp_ineqs.size()) + " inequalit(ies); " +
                      std::to_string(solved) + "/" + std::to_string(goals.size()) +
                      " objectives, " + std::to_string(refuted_now) + "/" +
                      std::to_string(checks.size()) + " disjunct(s) refuted in " +
                      std::to_string(std::chrono::duration<double>(clk::now() - t0).count()) +
                      " s, " + std::to_string(stats.lp_bounds) + " bound(s) so far");
        return changed;
    }

    // ---- values of an atom from a congruence ---------------------------------

    bool is_prime(const mpz_class &n)
    {
        auto it = prime_cache.find(n);
        if (it != prime_cache.end())
            return it->second;
        const bool prime = mpz_probab_prime_p(n.get_mpz_t(), 50) > 0;
        prime_cache.emplace(n, prime);
        return prime;
    }

    static mpz_class mod_of(const mpz_class &a, const mpz_class &n)
    {
        mpz_class r;
        mpz_fdiv_r(r.get_mpz_t(), a.get_mpz_t(), n.get_mpz_t());
        return r;
    }

    // A square root of a modulo the odd prime p (Tonelli-Shanks).
    static bool sqrt_mod(const mpz_class &a0, const mpz_class &p, mpz_class &root)
    {
        const mpz_class a = mod_of(a0, p);
        if (a == 0)
        {
            root = 0;
            return true;
        }
        const mpz_class e = (p - 1) / 2;
        mpz_class t;
        mpz_powm(t.get_mpz_t(), a.get_mpz_t(), e.get_mpz_t(), p.get_mpz_t());
        if (t != 1)
            return false; // not a quadratic residue
        mpz_class q = p - 1;
        unsigned long s = 0;
        while (mpz_even_p(q.get_mpz_t()))
        {
            q /= 2;
            ++s;
        }
        mpz_class z = 2;
        for (;; ++z)
        {
            mpz_powm(t.get_mpz_t(), z.get_mpz_t(), e.get_mpz_t(), p.get_mpz_t());
            if (t == p - 1)
                break;
        }
        mpz_class c, r, x;
        mpz_powm(c.get_mpz_t(), z.get_mpz_t(), q.get_mpz_t(), p.get_mpz_t());
        mpz_powm(x.get_mpz_t(), a.get_mpz_t(), q.get_mpz_t(), p.get_mpz_t());
        const mpz_class q1 = (q + 1) / 2;
        mpz_powm(r.get_mpz_t(), a.get_mpz_t(), q1.get_mpz_t(), p.get_mpz_t());
        unsigned long m = s;
        while (x != 1)
        {
            unsigned long i = 0;
            mpz_class y = x;
            while (y != 1)
            {
                y = mod_of(y * y, p);
                ++i;
                if (i == m)
                    return false;
            }
            mpz_class b = c;
            for (unsigned long k = 0; k + i + 1 < m; ++k)
                b = mod_of(b * b, p);
            m = i;
            c = mod_of(b * b, p);
            x = mod_of(x * c, p);
            r = mod_of(r * b, p);
        }
        root = r;
        return true;
    }

    // g = 0 (mod n) with g a polynomial in one atom v of degree 1 (any n), or
    // of degree 2 (n prime): v lies in a few residue classes, which tightens
    // its bounds. Empty bounds mean that the input has no model.
    void root_bound(const Poly &g, const mpz_class &n)
    {
        int v = -1;
        mpz_class c0 = 0, c1 = 0, c2 = 0;
        for (const auto &[mono, coeff] : g)
        {
            if (mono.empty())
            {
                c0 = coeff;
                continue;
            }
            if (mono.size() > 2 || (mono.size() == 2 && mono[0] != mono[1]) ||
                (v >= 0 && v != mono[0]))
                return;
            v = mono[0];
            (mono.size() == 1 ? c1 : c2) = coeff;
        }
        if (v < 0 || !bounded[v] || n < 2)
            return;
        c0 = mod_of(c0, n);
        c1 = mod_of(c1, n);
        c2 = mod_of(c2, n);
        std::vector<mpz_class> roots;
        mpz_class m = n; // the roots are residues modulo m
        if (c2 == 0)
        {
            // c1 v + c0 = 0 (mod n): v = -c0/d * (c1/d)^-1 (mod n/d)
            mpz_class d;
            mpz_gcd(d.get_mpz_t(), c1.get_mpz_t(), n.get_mpz_t());
            if (c1 == 0)
            {
                if (c0 != 0)
                    contradiction = true;
                return;
            }
            if (!mpz_divisible_p(c0.get_mpz_t(), d.get_mpz_t()))
            {
                contradiction = true;
                return;
            }
            m = n / d;
            if (m == 1)
                return;
            const mpz_class a = mod_of(c1 / d, m);
            mpz_class inv;
            if (mpz_invert(inv.get_mpz_t(), a.get_mpz_t(), m.get_mpz_t()) == 0)
                return;
            roots.push_back(mod_of(-(c0 / d) * inv, m));
        }
        else
        {
            if (!is_prime(n))
                return;
            if (n == 2)
            {
                for (int x = 0; x < 2; ++x)
                    if (mod_of(c2 * x * x + c1 * x + c0, n) == 0)
                        roots.push_back(x);
            }
            else
            {
                const mpz_class disc = mod_of(c1 * c1 - 4 * c2 * c0, n);
                mpz_class root;
                if (!sqrt_mod(disc, n, root))
                {
                    contradiction = true;
                    return;
                }
                mpz_class inv;
                const mpz_class two_a = mod_of(2 * c2, n);
                if (mpz_invert(inv.get_mpz_t(), two_a.get_mpz_t(), n.get_mpz_t()) == 0)
                    return;
                roots.push_back(mod_of((-c1 + root) * inv, n));
                roots.push_back(mod_of((-c1 - root) * inv, n));
            }
            if (roots.empty())
            {
                contradiction = true;
                return;
            }
        }
        // the smallest value >= lo and the largest value <= hi in these classes
        const Interval cur = bounds[v];
        std::optional<mpz_class> lo, hi;
        for (const mpz_class &r : roots)
        {
            mpz_class first = cur.lo + mod_of(r - cur.lo, m);
            mpz_class last = cur.hi - mod_of(cur.hi - r, m);
            if (first > cur.hi)
                continue;
            if (!lo || first < *lo)
                lo = first;
            if (!hi || last > *hi)
                hi = last;
        }
        if (!lo)
        {
            contradiction = true;
            return;
        }
        if (*lo != cur.lo || *hi != cur.hi)
        {
            bounds[v] = Interval{*lo, *hi};
            bounds_changed = true;
            ++stats.root_bounds;
        }
    }

    // Atoms whose bounds have shrunk to one value become facts.
    bool fix_atoms(std::unordered_set<std::string> &known)
    {
        bool fresh = false;
        for (std::size_t v = 0; v < bounds.size(); ++v)
        {
            if (!bounded[v] || bounds[v].lo != bounds[v].hi)
                continue;
            Poly p = poly_atom(static_cast<int>(v));
            add_scaled(p, poly_const(bounds[v].lo), -1);
            fresh |= add("bound", 0, p, known);
        }
        return fresh;
    }

    bool add(const char *kind, const mpz_class &n, const Poly &p,
             std::unordered_set<std::string> &known)
    {
        if (p.empty())
            return false;
        std::string key = normal_key(p);
        if (!known.insert(std::move(key)).second)
            return false;
        eqs.push_back(make_fact(p));
        lifted.push_back({kind, n, p});
        if (std::strcmp(kind, "static") == 0)
            ++stats.static_facts;
        else if (std::strcmp(kind, "bound") == 0)
            ++stats.bound_facts;
        else if (std::strcmp(kind, "case") == 0 || std::strcmp(kind, "infeasible") == 0)
            ++stats.case_facts;
        else
        {
            ++stats.gb_facts;
            if (std::strcmp(kind, "linear") == 0)
                ++stats.uniq_linear_facts;
            else if (std::strcmp(kind, "radix") == 0)
                ++stats.uniq_radix_facts;
            else if (std::strcmp(kind, "small-gb") == 0)
                ++stats.uniq_gb_facts;
            else if (std::strcmp(kind, "subst") == 0)
                ++uq_subst_facts;
        }
        return true;
    }

    SingularRun singular(const std::string &script, double timeout, const std::string &what)
    {
        const auto t0 = clk::now();
        SingularRun run = run_singular(singular_exe, script, timeout, opt.singular_mem_mb);
        LOG_DEBUG(log, "rangelift",
                  "Singular " + what + ": " + std::to_string(script.size()) + " bytes, " +
                      std::to_string(std::chrono::duration<double>(clk::now() - t0).count()) +
                      " s" + (run.timed_out ? " (timeout " + std::to_string(timeout) + " s)" : "") +
                      ", " + std::to_string(run.lines.size()) + " lines");
        std::lock_guard<std::mutex> lock(stats_mutex);
        ++stats.singular_runs;
        const bool error = reported_error(run);
        if (run.timed_out)
            ++stats.singular_timeouts;
        else if (!run.started || run.exit_status != 0 || error)
        {
            ++stats.singular_failures;
            if (stats.singular_failures == 1)
                LOG_WARN(log, "rangelift",
                         "Singular run failed (executable \"" + singular_exe +
                             "\", exit status " + std::to_string(run.exit_status) +
                             (error ? ", it reported an error" : "") + ")");
        }
        return run;
    }

    // Candidates for each ideal <block, n> (spec 3.4): Groebner basis
    // elements, v - NF(v), and u - v for atoms with the same normal form.
    std::vector<std::vector<Poly>> candidates(
        const std::vector<std::vector<const Fact *>> &blocks, const mpz_class &n,
        double timeout)
    {
        std::vector<std::vector<Poly>> out(blocks.size());
        std::vector<std::vector<int>> block_vars(blocks.size());
        std::vector<int> all;
        for (std::size_t k = 0; k < blocks.size(); ++k)
        {
            std::vector<int> &vs = block_vars[k];
            for (const Fact *f : blocks[k])
                vs.insert(vs.end(), f->vars.begin(), f->vars.end());
            std::sort(vs.begin(), vs.end());
            vs.erase(std::unique(vs.begin(), vs.end()), vs.end());
            all.insert(all.end(), vs.begin(), vs.end());
        }
        std::sort(all.begin(), all.end());
        all.erase(std::unique(all.begin(), all.end()), all.end());
        if (all.empty())
            return out;
        for (const auto &block : blocks)
            for (const Fact *f : block)
                if (!within_singular_degree_bound(f->poly))
                    return out;
        const RingNames names(all, atom_term.size());
        std::string script = "short=0;\nring r = integer, (" + names.declaration() +
                             "), dp;\ndegBound = " + std::to_string(singular_degree_bound) +
                             ";\nideal I; ideal G; int i;\n";
        const std::string modulus = n.get_str();
        for (std::size_t k = 0; k < blocks.size(); ++k)
        {
            script += "I = ";
            for (const Fact *f : blocks[k])
            {
                script += names.text(f->poly);
                script += ", ";
            }
            script += modulus;
            script += ";\nG = std(I);\nprint(\"@@GB " + std::to_string(k) +
                      "\");\nfor (i = 1; i <= size(G); i++) { print(G[i]); }\nprint(\"@@NF " +
                      std::to_string(k) + "\");\n";
            for (int v : block_vars[k])
                script += "print(reduce(x" + std::to_string(names.fwd[v]) + ", G));\n";
        }
        script += "print(\"@@END\");\nquit;\n";
        const SingularRun run =
            singular(script, timeout,
                     "GB mod " + n.get_str() + ", " + std::to_string(blocks.size()) +
                         " ideal(s), " + std::to_string(all.size()) + " vars");
        // Only the output of a complete run: every polynomial printed by a run
        // that did not finish normally could be a prefix of a longer one. And
        // nothing of a run in which Singular reported an error.
        if (run.timed_out || run.exit_status != 0 || reported_error(run) ||
            std::find(run.lines.begin(), run.lines.end(), "@@END") == run.lines.end())
            return out;

        std::vector<std::vector<std::string>> nf_lines(blocks.size());
        long k = -1;
        int mode = 0; // 1: basis, 2: normal forms
        for (const std::string &line : run.lines)
        {
            if (line.rfind("@@GB", 0) == 0 || line.rfind("@@NF", 0) == 0)
            {
                const long index = std::strtol(line.c_str() + 4, nullptr, 10);
                if (index < 0 || static_cast<std::size_t>(index) >= blocks.size())
                {
                    mode = 0;
                    continue;
                }
                k = index;
                mode = line[2] == 'G' ? 1 : 2;
                continue;
            }
            if (line.rfind("@@END", 0) == 0)
                break;
            if (k < 0 || mode == 0)
                continue;
            if (mode == 1)
            {
                Poly p;
                if (names.parse(line, p) && !p.empty())
                    out[k].push_back(std::move(p));
            }
            else
                nf_lines[k].push_back(line);
        }
        for (std::size_t b = 0; b < blocks.size(); ++b)
        {
            const std::vector<int> &vs = block_vars[b];
            if (nf_lines[b].size() != vs.size())
                continue;
            std::vector<std::pair<std::string, std::vector<int>>> groups;
            std::unordered_map<std::string, std::size_t> group_of;
            for (std::size_t i = 0; i < vs.size(); ++i)
            {
                Poly nf;
                if (!names.parse(nf_lines[b][i], nf))
                    continue;
                Poly cand = poly_atom(vs[i]);
                add_scaled(cand, nf, -1);
                if (!cand.empty())
                    out[b].push_back(std::move(cand));
                auto [it, inserted] = group_of.emplace(nf_lines[b][i], groups.size());
                if (inserted)
                    groups.push_back({nf_lines[b][i], {}});
                groups[it->second].second.push_back(vs[i]);
            }
            for (const auto &[text, group] : groups)
                for (std::size_t i = 0; i + 1 < group.size(); ++i)
                {
                    Poly diff = poly_atom(group[i]);
                    add_scaled(diff, poly_atom(group[i + 1]), -1);
                    out[b].push_back(std::move(diff));
                }
        }
        return out;
    }

    struct Check
    {
        std::vector<const Poly *> facts; // integer facts of the block
        std::vector<Poly> candidates;
    };

    // For each candidate: does it already lie in the ideal that the integer
    // facts of its block generate over Z (spec 3.5)?
    std::vector<std::vector<bool>> redundant(const std::vector<Check> &checks, double timeout)
    {
        std::vector<std::vector<bool>> out;
        for (const Check &c : checks)
            out.emplace_back(c.candidates.size(), false);
        std::vector<int> all;
        for (const Check &c : checks)
        {
            for (const Poly *p : c.facts)
                for (const auto &[mono, coeff] : *p)
                    all.insert(all.end(), mono.begin(), mono.end());
            for (const Poly &p : c.candidates)
                for (const auto &[mono, coeff] : p)
                    all.insert(all.end(), mono.begin(), mono.end());
        }
        std::sort(all.begin(), all.end());
        all.erase(std::unique(all.begin(), all.end()), all.end());
        if (all.empty())
            return out;
        for (const Check &c : checks)
        {
            for (const Poly *p : c.facts)
                if (!within_singular_degree_bound(*p))
                    return out;
            for (const Poly &p : c.candidates)
                if (!within_singular_degree_bound(p))
                    return out;
        }
        const RingNames names(all, atom_term.size());
        std::string script = "short=0;\nring r = integer, (" + names.declaration() +
                             "), dp;\ndegBound = " + std::to_string(singular_degree_bound) +
                             ";\nideal I; ideal G;\n";
        for (std::size_t k = 0; k < checks.size(); ++k)
        {
            script += "I = ";
            if (checks[k].facts.empty())
                script += "0";
            for (std::size_t i = 0; i < checks[k].facts.size(); ++i)
            {
                if (i)
                    script += ", ";
                script += names.text(*checks[k].facts[i]);
            }
            script += ";\nG = std(I);\nprint(\"@@B " + std::to_string(k) + "\");\n";
            for (const Poly &p : checks[k].candidates)
                script += "print(reduce(" + names.text(p) + ", G));\n";
        }
        script += "print(\"@@END\");\nquit;\n";
        const SingularRun run =
            singular(script, timeout,
                     "redundancy check, " + std::to_string(checks.size()) + " ideal(s), " +
                         std::to_string(all.size()) + " vars");
        // No verdict is taken from a run in which Singular reported an error:
        // every candidate stays.
        if (reported_error(run))
            return out;
        // After a timeout, the blocks printed completely are still usable
        // (a missing verdict only keeps a candidate).
        std::vector<std::vector<bool>> seen(checks.size());
        long k = -1;
        for (const std::string &line : run.lines)
        {
            if (line.rfind("@@B", 0) == 0)
            {
                const long index = std::strtol(line.c_str() + 3, nullptr, 10);
                k = (index >= 0 && static_cast<std::size_t>(index) < checks.size()) ? index : -1;
                continue;
            }
            if (line.rfind("@@END", 0) == 0)
                break;
            if (k >= 0)
                seen[k].push_back(line == "0");
        }
        for (std::size_t i = 0; i < checks.size(); ++i)
            if (seen[i].size() == checks[i].candidates.size())
                out[i] = seen[i];
        return out;
    }

    // Two-hop neighbourhoods of the seeds in the pool (sets of pool indices).
    std::vector<std::vector<int>> neighbourhoods(const std::vector<const Fact *> &pool,
                                                 const std::vector<const Fact *> &seeds)
    {
        std::vector<std::vector<int>> occ(atom_term.size());
        for (std::size_t j = 0; j < pool.size(); ++j)
            for (int v : pool[j]->vars)
                occ[v].push_back(static_cast<int>(j));
        std::vector<char> chosen_flag(pool.size(), 0);
        std::vector<char> mark(atom_term.size(), 0);
        std::set<std::vector<int>> seen;
        std::vector<std::vector<int>> result;
        for (const Fact *seed : seeds)
        {
            std::vector<int> frontier = seed->vars;
            std::vector<int> chosen;
            for (std::size_t d = 0; d < opt.local_depth; ++d)
            {
                std::vector<int> next;
                for (int v : frontier)
                    for (int j : occ[v])
                    {
                        if (chosen_flag[j])
                            continue;
                        chosen_flag[j] = 1;
                        chosen.push_back(j);
                        for (int u : pool[j]->vars)
                            if (!mark[u])
                            {
                                mark[u] = 1;
                                next.push_back(u);
                            }
                    }
                for (int u : next)
                    mark[u] = 0;
                frontier = std::move(next);
            }
            for (int j : chosen)
                chosen_flag[j] = 0;
            std::sort(chosen.begin(), chosen.end());
            if (!chosen.empty() && seen.insert(chosen).second)
                result.push_back(std::move(chosen));
        }
        return result;
    }

    std::size_t var_count(const std::vector<const Fact *> &facts) const
    {
        std::vector<int> vs;
        for (const Fact *f : facts)
            vs.insert(vs.end(), f->vars.begin(), f->vars.end());
        std::sort(vs.begin(), vs.end());
        return static_cast<std::size_t>(std::unique(vs.begin(), vs.end()) - vs.begin());
    }

    // r = 0 (mod n) in one atom holds at every value the bounds of the atom
    // leave (at most two): the bounds imply it (z^2 - z for z in [0, 1]).
    bool uq_bound_implied(const Poly &r, const mpz_class &n)
    {
        int v = -1;
        for (const auto &[mono, coeff] : r)
            for (int u : mono)
            {
                if (v >= 0 && u != v)
                    return false;
                v = u;
            }
        if (v < 0 || !bounded[v] || bounds[v].hi - bounds[v].lo > 1)
            return false;
        for (mpz_class x = bounds[v].lo; x <= bounds[v].hi; ++x)
        {
            mpz_class sum = 0;
            for (const auto &[mono, coeff] : r)
            {
                mpz_class t = coeff;
                for (std::size_t i = 0; i < mono.size(); ++i)
                    t *= x;
                sum += t;
            }
            if (!mpz_divisible_p(sum.get_mpz_t(), n.get_mpz_t()))
                return false;
        }
        return true;
    }

    // ---- Groebner lifting (spec 3.4) ------------------------------------------

    struct Stage
    {
        mpz_class n;
        std::vector<const Fact *> pool;
        std::vector<bool> integer;
        std::vector<std::vector<int>> blocks; // pool indices; the global block last
        std::vector<std::size_t> global;      // index of the global block, if any
        std::vector<std::vector<Poly>> per_block;
        bool computed = false;
        std::size_t skipped_implied = 0; // facts left out with --range-lift-gb-skip-implied
    };

    // The ideals for modulus n on the current facts.
    Stage build_stage(const mpz_class &n, const std::vector<mpz_class> &mod_moduli)
    {
        Stage st;
        st.n = n;
        // --range-lift-gb-skip-implied: a fact in one atom that the bounds of
        // the atom imply adds nothing to the ideal that the bounds do not give,
        // and next to a bit sum it is what makes the basis expensive
        const auto implied = [&](const Poly &p)
        { return opt.uniq_gb_skip_implied && uq_bound_implied(reduce_mod(p, n), n); };
        std::size_t skipped_implied = 0;
        for (const Fact &f : eqs)
        {
            if (implied(f.poly))
            {
                ++skipped_implied;
                continue;
            }
            st.pool.push_back(&f);
            st.integer.push_back(true);
        }
        for (const ModFact &m : mods)
            if (mpz_divisible_p(m.n.get_mpz_t(), n.get_mpz_t()))
            {
                if (implied(m.fact.poly))
                {
                    ++skipped_implied;
                    continue;
                }
                st.pool.push_back(&m.fact);
                st.integer.push_back(false);
            }
        st.skipped_implied = skipped_implied;
        auto cached = stage_cache.find(n);
        if (cached != stage_cache.end() && cached->second.pool_size == st.pool.size() &&
            cached->second.skipped_implied == skipped_implied)
        {
            st.blocks = cached->second.blocks;
            st.per_block = cached->second.per_block;
            st.computed = true;
            return st;
        }
        std::vector<const Fact *> seeds;
        if (std::find(mod_moduli.begin(), mod_moduli.end(), n) != mod_moduli.end())
        {
            for (const ModFact &m : mods)
                if (mpz_divisible_p(m.n.get_mpz_t(), n.get_mpz_t()))
                    seeds.push_back(&m.fact);
        }
        else
            for (const Fact *f : st.pool)
                for (const auto &[mono, coeff] : f->poly)
                    if (mono.size() == 1 && abs_value(coeff) == n)
                    {
                        seeds.push_back(f);
                        break;
                    }
        bool covers_pool = false;
        for (std::vector<int> &b : neighbourhoods(st.pool, seeds))
        {
            std::vector<const Fact *> facts;
            for (int j : b)
                facts.push_back(st.pool[j]);
            if (var_count(facts) <= opt.max_gb_vars)
            {
                covers_pool |= b.size() == st.pool.size();
                st.blocks.push_back(std::move(b));
            }
        }
        // the whole system, unless a local block already is the whole system
        if (!covers_pool && var_count(st.pool) <= opt.max_gb_vars)
        {
            std::vector<int> whole(st.pool.size());
            for (std::size_t j = 0; j < st.pool.size(); ++j)
                whole[j] = static_cast<int>(j);
            st.global.push_back(st.blocks.size());
            st.blocks.push_back(std::move(whole));
        }
        st.per_block.resize(st.blocks.size());
        return st;
    }

    // Singular runs of the stages not computed yet, all in parallel (opt.jobs).
    void compute_stages(const std::vector<Stage *> &stages)
    {
        struct Task
        {
            Stage *stage;
            std::size_t begin;
            std::size_t end;
            bool global;
            std::vector<std::vector<Poly>> result;
            bool skipped = false;
        };
        std::vector<Task> tasks;
        for (Stage *st : stages)
        {
            if (st->computed)
                continue;
            const std::size_t local = st->global.empty() ? st->blocks.size() : st->global[0];
            for (std::size_t k = 0; k < local; k += opt.batch)
                tasks.push_back({st, k, std::min(local, k + opt.batch), false, {}});
            for (std::size_t g : st->global)
                tasks.push_back({st, g, g + 1, true, {}});
        }
        run_parallel(tasks.size(),
                     [&](std::size_t i)
                     {
                         Task &t = tasks[i];
                         if (over_budget())
                         {
                             t.skipped = true;
                             return;
                         }
                         std::vector<std::vector<const Fact *>> chunk;
                         for (std::size_t b = t.begin; b < t.end; ++b)
                         {
                             std::vector<const Fact *> facts;
                             for (int j : t.stage->blocks[b])
                                 facts.push_back(t.stage->pool[j]);
                             chunk.push_back(std::move(facts));
                         }
                         t.result = candidates(chunk, t.stage->n,
                                               left(t.global ? opt.global_gb_timeout : opt.gb_timeout));
                     });
        std::unordered_set<Stage *> incomplete;
        for (Task &t : tasks)
        {
            if (t.skipped)
                incomplete.insert(t.stage);
            for (std::size_t b = t.begin; b < t.end && b - t.begin < t.result.size(); ++b)
                t.stage->per_block[b] = std::move(t.result[b - t.begin]);
        }
        for (Stage *st : stages)
        {
            if (st->computed)
                continue;
            st->computed = true;
            if (incomplete.count(st))
                continue;
            CachedStage &c = stage_cache[st->n];
            c.pool_size = st->pool.size();
            c.skipped_implied = st->skipped_implied;
            c.blocks = st->blocks;
            c.per_block = st->per_block;
        }
    }

    // A linear integer fact kept for bounds only (see aux_eqs).
    void add_aux(const Poly &g)
    {
        if (g.empty() ||
            !std::all_of(g.begin(), g.end(), [](const auto &t) { return t.first.size() <= 1; }))
            return;
        if (aux_known.insert(normal_key(g)).second)
            aux_eqs.push_back(make_fact(g));
    }

    // The liftable linear candidates of a stage computed on earlier facts
    // are still sound integer facts (that ideal is contained in the current
    // one). The recomputed stage can miss them (candidates are a finite
    // selection from the ideal), so they are added as well: linear facts are
    // cheap for the solver and can let later Groebner bases find more.
    bool harvest(const Stage &st, std::unordered_set<std::string> &known)
    {
        bool added = false;
        for (const std::vector<Poly> &cands : st.per_block)
            for (const Poly &g : cands)
            {
                Poly r = reduce_mod(g, st.n);
                if (!r.empty())
                    root_bound(r, st.n);
                if (r.empty() || known.count(normal_key(r)) ||
                    !std::all_of(r.begin(), r.end(), [](const auto &t) { return t.first.size() <= 1; }) ||
                    !inside_mod(r, st.n))
                    continue;
                if (lifted.size() < opt.max_facts)
                    added |= add("gb", st.n, r, known);
            }
        return added;
    }

    // Keep the liftable candidates of a stage and drop those that the integer
    // facts of their block already imply over Z (spec 3.5); add the rest.
    bool finish_stage(const Stage &st, std::unordered_set<std::string> &known)
    {
        std::vector<Check> checks;
        for (std::size_t b = 0; b < st.blocks.size(); ++b)
        {
            Check check;
            std::unordered_set<std::string> keys;
            for (const Poly &g : st.per_block[b])
            {
                Poly r = reduce_mod(g, st.n);
                if (r.empty())
                    continue;
                root_bound(r, st.n);
                std::string key = normal_key(r);
                if (known.count(key))
                    continue;
                if (inside_mod(r, st.n) && keys.insert(std::move(key)).second)
                    check.candidates.push_back(std::move(r));
            }
            if (check.candidates.empty())
                continue;
            for (int j : st.blocks[b])
                if (st.integer[j])
                    check.facts.push_back(&st.pool[j]->poly);
            checks.push_back(std::move(check));
        }
        // The candidates are integer facts (Lemma 1), redundant or not: a
        // negated congruence they refute needs no redundancy check.
        if (early_refute() && !negated.empty() && !checks.empty() && !contradiction)
        {
            std::vector<Poly> extra;
            for (const Check &c : checks)
                extra.insert(extra.end(), c.candidates.begin(), c.candidates.end());
            for (const ModFact &m : negated)
            {
                const auto t0 = clk::now();
                const bool implied = reduces_to_zero(m.fact.poly, m.n, &extra);
                LOG_DEBUG(log, "rangelift",
                          std::string("negated congruence mod ") + m.n.get_str() +
                              " with the candidates mod " + st.n.get_str() +
                              (implied ? ": refuted" : ": not refuted") + " in " +
                              std::to_string(std::chrono::duration<double>(clk::now() - t0).count()) + " s");
                if (implied)
                {
                    ++stats.refuted_negated;
                    contradiction = true;
                    return false;
                }
            }
        }
        std::vector<std::vector<bool>> verdicts;
        for (const Check &c : checks)
            verdicts.emplace_back(c.candidates.size(), false);
        if (!opt.keep_redundant && !over_budget())
        {
            std::vector<std::pair<std::size_t, std::size_t>> chunks;
            for (std::size_t k = 0; k < checks.size(); k += opt.batch)
                chunks.emplace_back(k, std::min(checks.size(), k + opt.batch));
            std::vector<std::vector<std::vector<bool>>> results(chunks.size());
            run_parallel(chunks.size(),
                         [&](std::size_t i)
                         {
                             const std::vector<Check> chunk(checks.begin() + chunks[i].first,
                                                            checks.begin() + chunks[i].second);
                             results[i] = redundant(chunk, left(opt.global_gb_timeout));
                         });
            for (std::size_t i = 0; i < chunks.size(); ++i)
                for (std::size_t k = chunks[i].first; k < chunks[i].second; ++k)
                    verdicts[k] = std::move(results[i][k - chunks[i].first]);
        }
        bool added = false;
        for (std::size_t i = 0; i < checks.size(); ++i)
            for (std::size_t j = 0; j < checks[i].candidates.size(); ++j)
            {
                const Poly &g = checks[i].candidates[j];
                if (verdicts[i][j])
                {
                    ++stats.redundant;
                    known.insert(normal_key(g));
                    add_aux(g);
                }
                else if (lifted.size() < opt.max_facts)
                    added |= add("gb", st.n, g, known);
            }
        return added;
    }

    // One modulus after the other, each on the facts that the ones before
    // have added (the reference implementation). With parallel_moduli, the
    // ideals of all moduli are computed in parallel on the facts at the start;
    // a modulus whose facts have changed by the time it is processed is
    // recomputed, so the result is the same as one after the other.
    bool gb_round(const std::vector<mpz_class> &moduli, const std::vector<mpz_class> &mod_moduli,
                  std::unordered_set<std::string> &known)
    {
        std::vector<Stage> speculative;
        const std::size_t start_size = eqs.size();
        if (opt.parallel_moduli)
        {
            for (const mpz_class &n : moduli)
                speculative.push_back(build_stage(n, mod_moduli));
            std::vector<Stage *> all;
            for (Stage &st : speculative)
                all.push_back(&st);
            compute_stages(all);
        }
        bool added = false;
        for (std::size_t k = 0; k < moduli.size(); ++k)
        {
            if (lifted.size() >= opt.max_facts || (contradiction && early_refute()))
                break;
            // Candidates already computed are used even after the budget is
            // spent (without the redundancy check, which costs Singular runs).
            if (opt.parallel_moduli && eqs.size() == start_size)
            {
                added |= finish_stage(speculative[k], known);
                continue;
            }
            if (over_budget())
            {
                if (opt.parallel_moduli)
                    added |= harvest(speculative[k], known);
                continue;
            }
            Stage st = build_stage(moduli[k], mod_moduli);
            compute_stages({&st});
            added |= finish_stage(st, known);
            if (opt.parallel_moduli)
                added |= harvest(speculative[k], known);
        }
        return added;
    }

    // Static lifting of the congruences whose value range now fits, with
    // interval propagation after every pass that lifted something, until
    // nothing changes: in a multi-word computation the top word of one step
    // is bounded only once the step before has been lifted.
    bool lift_static(std::vector<std::size_t> &pending, std::unordered_set<std::string> &known)
    {
        bool fresh = false;
        for (int pass = 0; pass < 1000 && !contradiction; ++pass)
        {
            if (!lift_static_pass(pending, known))
                break;
            fresh = true;
            tighten();
        }
        return fresh;
    }

    bool lift_static_pass(std::vector<std::size_t> &pending, std::unordered_set<std::string> &known)
    {
        bool fresh = false;
        std::vector<std::size_t> still;
        for (std::size_t i : pending)
        {
            const ModFact &m = mods[i];
            root_bound(reduce_mod(m.fact.poly, m.n), m.n);
            if (inside_mod(m.fact.poly, m.n))
                fresh |= add("static", m.n, m.fact.poly, known);
            else
                still.push_back(i);
        }
        pending = std::move(still);
        fresh |= pair_lift(pending, known);
        return fresh;
    }

    // Pair reduction: P = 0 (mod n) and a fact E = 0 over the integers (or
    // E = 0 modulo a multiple of n) sharing an atom v give D = P - c*E = 0
    // (mod n) for c*coeff_E(v) = coeff_P(v) (mod n); with its coefficients
    // reduced mod n, D = 0 holds over the integers when its range fits in
    // (-n, n). This finds, without a Groebner basis, the equality of a word
    // computed twice: once with its carry (t + c*m = r + 2^w*q) and once only
    // modulo the word size (t + c*m = r' mod 2^w) gives r' - r = 0.
    std::vector<std::size_t> pair_checked; // per mod fact: eqs checked so far
    std::vector<char> pair_done;           // per mod fact: reduced already

    bool pair_lift(const std::vector<std::size_t> &pending, std::unordered_set<std::string> &known)
    {
        pair_checked.resize(mods.size(), 0);
        pair_done.resize(mods.size(), 0);
        // Atoms equal by a fact a*x - a*y = 0 are replaced by one of them
        // (m = r' in m = 69*t (mod 2^w) and t + c*m = r + 2^w*q must meet).
        std::vector<int> rep(atom_term.size());
        for (std::size_t v = 0; v < rep.size(); ++v)
            rep[v] = static_cast<int>(v);
        const auto find = [&](int v)
        {
            while (rep[v] != v)
                v = rep[v] = rep[rep[v]];
            return v;
        };
        for (const Fact &f : eqs)
        {
            const Poly &p = f.poly;
            if (p.size() == 2 && p.begin()->first.size() == 1 &&
                std::next(p.begin())->first.size() == 1 &&
                p.begin()->second == -std::next(p.begin())->second)
            {
                const int a = find(p.begin()->first[0]);
                const int b = find(std::next(p.begin())->first[0]);
                if (a != b)
                    rep[std::max(a, b)] = std::min(a, b);
            }
        }
        const auto canonical = [&](const Poly &p)
        {
            Poly r;
            for (const auto &[mono, coeff] : p)
            {
                Mono m;
                for (int v : mono)
                    m.push_back(find(v));
                std::sort(m.begin(), m.end());
                Poly t;
                t.emplace(std::move(m), coeff);
                add_scaled(r, t, 1);
            }
            return r;
        };
        // Facts are lifted from the polynomials as they are; the canonical
        // ones only give root bounds (lifting them as well changes the facts
        // in a way that made the relaxation of some inputs much harder for
        // z3).
        std::vector<Poly> eq_canon;
        eq_canon.reserve(eqs.size());
        for (const Fact &f : eqs)
            eq_canon.push_back(canonical(f.poly));
        const auto index = [&](const auto &polys)
        {
            std::vector<std::vector<std::size_t>> by_atom(atom_term.size());
            for (std::size_t k = 0; k < polys.size(); ++k)
                for (const auto &[mono, coeff] : polys[k])
                    if (mono.size() == 1)
                        by_atom[mono[0]].push_back(k);
            return by_atom;
        };
        std::vector<Poly> eq_raw;
        eq_raw.reserve(eqs.size());
        for (const Fact &f : eqs)
            eq_raw.push_back(f.poly);
        std::vector<Poly> mod_raw;
        mod_raw.reserve(mods.size());
        for (const ModFact &m : mods)
            mod_raw.push_back(m.fact.poly);
        const std::vector<std::vector<std::size_t>> eq_by_atom = index(eq_raw);
        const std::vector<std::vector<std::size_t>> mod_by_atom = index(mod_raw);
        const std::vector<std::vector<std::size_t>> canon_by_atom = index(eq_canon);
        constexpr std::size_t max_partners = 64;
        bool fresh = false;
        for (std::size_t i : pending)
        {
            if (pair_done[i] || contradiction)
                continue;
            const std::size_t first_eq = pair_checked[i];
            const bool first_time = first_eq == 0;
            pair_checked[i] = eqs.size();
            const mpz_class &n = mods[i].n;
            Poly p = reduce_mod(mods[i].fact.poly, n);
            // the atoms of P, widest terms first
            std::vector<std::pair<mpz_class, int>> wide;
            for (const auto &[mono, coeff] : p)
                if (mono.size() == 1)
                {
                    const Interval t = term_interval(mono, coeff, bounds);
                    wide.emplace_back(t.hi - t.lo, mono[0]);
                }
            std::sort(wide.begin(), wide.end(),
                      [](const auto &x, const auto &y) { return x.first > y.first; });
            // true: D = 0 lifted, or P implied by E; without lift only root bounds
            bool lift = true;
            const auto reduce_by = [&](const Poly &e, int v)
            {
                const auto it = e.find(Mono{v});
                if (it == e.end())
                    return false;
                const mpz_class &a = p.at(Mono{v});
                const mpz_class &b = it->second;
                // c*b = a (mod n): with g = gcd(b, n), c = (a/g) * (b/g)^-1 mod n/g
                mpz_class g, c;
                mpz_gcd(g.get_mpz_t(), b.get_mpz_t(), n.get_mpz_t());
                if (!mpz_divisible_p(a.get_mpz_t(), g.get_mpz_t()))
                    return false;
                const mpz_class ng = n / g;
                mpz_class bg = b / g;
                if (ng == 1)
                    c = 0;
                else if (mpz_invert(c.get_mpz_t(), bg.get_mpz_t(), ng.get_mpz_t()) == 0)
                    return false;
                c *= a / g;
                mpz_fdiv_r(c.get_mpz_t(), c.get_mpz_t(), ng.get_mpz_t());
                if (c > ng / 2)
                    c -= ng;
                if (c == 0)
                    return false;
                Poly d = p;
                add_scaled(d, poly_mul(e, poly_const(c)), -1);
                d = reduce_mod(d, n);
                if (!lift)
                {
                    if (!d.empty() && !poly_constant(d))
                        root_bound(d, n);
                    return false;
                }
                if (d.empty())
                    return true; // P is implied by E
                if (poly_constant(d))
                {
                    contradiction = true; // a non-zero constant is 0 (mod n)
                    return true;
                }
                if (!inside_mod(d, n))
                {
                    // still a congruence: e.g. 69*r = 0 (mod 256) gives r = 0
                    root_bound(d, n);
                    return false;
                }
                fresh |= add("static", n, d, known);
                return true;
            };
            bool done = false;
            for (const auto &[range, v] : wide)
            {
                std::size_t tried = 0;
                for (auto k = std::lower_bound(eq_by_atom[v].begin(), eq_by_atom[v].end(), first_eq);
                     !done && k != eq_by_atom[v].end() && tried < max_partners; ++k, ++tried)
                    done = reduce_by(eq_raw[*k], v);
                tried = 0;
                for (auto k = mod_by_atom[v].begin();
                     first_time && !done && k != mod_by_atom[v].end() && tried < max_partners; ++k)
                    if (*k != i && mpz_divisible_p(mods[*k].n.get_mpz_t(), n.get_mpz_t()))
                    {
                        ++tried;
                        done = reduce_by(mod_raw[*k], v);
                    }
                if (done)
                    break;
            }
            if (!done && first_time)
            {
                // with the atoms of the alias classes merged:
                // 69*t - m' = 0 and t + 115*m - r = 2^w*q (m' = m) give 69*r = 0
                lift = false;
                p = reduce_mod(canonical(mods[i].fact.poly), n);
                wide.clear();
                for (const auto &[mono, coeff] : p)
                    if (mono.size() == 1)
                        wide.emplace_back(mpz_class(0), mono[0]);
                for (const auto &[range, v] : wide)
                {
                    std::size_t tried = 0;
                    for (auto k = canon_by_atom[v].begin();
                         k != canon_by_atom[v].end() && tried < max_partners; ++k, ++tried)
                        reduce_by(eq_canon[*k], v);
                }
            }
            pair_done[i] = done;
        }
        return fresh;
    }

    // ---- bit uniqueness -------------------------------------------------------
    // Named after the main case: equal bit sums give equal bits. The rules:
    // alias classes, radix split, linear elimination, small Groebner blocks.
    // Like the rest of the prepass, everything here derives integer equalities
    // that hold in every model of the top-level facts. Nothing of it runs
    // without one of --range-lift-linear, -radix, -alias, -small-gb.

    bool uq_enabled() const
    {
        return opt.uniq_linear || opt.uniq_radix || opt.uniq_alias || opt.uniq_small_gb || opt.uniq_defs ||
               opt.uniq_products || opt.uniq_or_split;
    }

    // Alias classes: atoms equal by an integer fact a*x - a*y = 0; the smallest
    // atom id of a class represents it. Without --range-lift-alias every atom
    // is its own class.
    std::vector<int> uq_rep;

    int uq_find(int v)
    {
        while (uq_rep[v] != v)
            v = uq_rep[v] = uq_rep[uq_rep[v]];
        return v;
    }

    void uq_classes()
    {
        uq_rep.resize(atom_term.size());
        for (std::size_t v = 0; v < uq_rep.size(); ++v)
            uq_rep[v] = static_cast<int>(v);
        if (!opt.uniq_alias)
            return;
        for (const Fact &f : eqs)
        {
            const Poly &p = f.poly;
            if (p.size() == 2 && p.begin()->first.size() == 1 &&
                std::next(p.begin())->first.size() == 1 &&
                p.begin()->second == -std::next(p.begin())->second)
            {
                const int a = uq_find(p.begin()->first[0]);
                const int b = uq_find(std::next(p.begin())->first[0]);
                if (a != b)
                    uq_rep[std::max(a, b)] = std::min(a, b);
            }
        }
    }

    // p over the class representatives, with every atom whose bounds are one
    // value replaced by that value: the same value as p in every model.
    // (Without --range-lift-alias: p.) uq_classes() must have run.
    Poly uq_rewrite(const Poly &p)
    {
        if (!opt.uniq_alias)
            return p;
        Poly r;
        for (const auto &[mono, coeff] : p)
        {
            mpz_class c = coeff;
            Mono m;
            for (int v : mono)
            {
                const int u = uq_find(v);
                if (bounded[u] && bounds[u].lo == bounds[u].hi)
                    c *= bounds[u].lo;
                else
                    m.push_back(u);
            }
            if (c == 0)
                continue;
            std::sort(m.begin(), m.end());
            const auto it = r.find(m);
            if (it == r.end())
                r.emplace(std::move(m), std::move(c));
            else
            {
                it->second += c;
                if (it->second == 0)
                    r.erase(it);
            }
        }
        return r;
    }

    // p divided by the gcd of its coefficients, the first coefficient positive.
    static Poly uq_primitive(const Poly &p)
    {
        if (p.empty())
            return p;
        mpz_class g = 0;
        for (const auto &[mono, coeff] : p)
            mpz_gcd(g.get_mpz_t(), g.get_mpz_t(), coeff.get_mpz_t());
        if (p.begin()->second < 0)
            g = -g;
        Poly r;
        for (const auto &[mono, coeff] : p)
        {
            mpz_class q;
            mpz_divexact(q.get_mpz_t(), coeff.get_mpz_t(), g.get_mpz_t());
            r.emplace(mono, std::move(q));
        }
        return r;
    }

    // Radix split. An integer fact E = sum c_i*t_i + c0 = 0 and
    // m > 1: with low = the terms whose c_i is not a multiple of m, E = 0
    // gives low = -c0 (mod m). If exactly one value u of that class lies in the
    // range of low, then low - u = 0 and (E - (low - u)) / m = 0; if none does,
    // the facts have no model. The candidates for m: the gcd of the
    // coefficients of magnitude >= x, for each magnitude x that occurs.
    // Equal bit sums give equal bits this way, one bit per split.
    bool uq_radix(std::unordered_set<std::string> &known)
    {
        bool fresh = false;
        for (std::size_t k = 0; k < eqs.size() && !contradiction; ++k)
        {
            if (lifted.size() >= opt.max_facts)
                break;
            const Poly q = uq_primitive(uq_rewrite(eqs[k].poly));
            if (q.empty())
                continue;
            if (poly_constant(q))
            {
                contradiction = true; // a non-zero constant is 0
                break;
            }
            if (opt.bitsum_lift_only && !bitsum_form(q))
                continue; // only the bit sums of CAV'24's extraProp
            if (!exact_interval_cheap(q))
                continue;
            mpz_class c0 = 0;
            std::vector<mpz_class> mags;
            for (const auto &[mono, coeff] : q)
            {
                if (mono.empty())
                    c0 = coeff;
                else
                    mags.push_back(abs_value(coeff));
            }
            std::sort(mags.begin(), mags.end());
            mags.erase(std::unique(mags.begin(), mags.end()), mags.end());
            mpz_class content = 0;
            for (const mpz_class &a : mags)
                mpz_gcd(content.get_mpz_t(), content.get_mpz_t(), a.get_mpz_t());
            if (content > 1)
            {
                // q is primitive, so the content does not divide c0
                contradiction = true;
                break;
            }
            std::vector<mpz_class> tried;
            for (std::size_t j = 1; j < mags.size(); ++j)
            {
                mpz_class m = 0;
                for (std::size_t i = j; i < mags.size(); ++i)
                    mpz_gcd(m.get_mpz_t(), m.get_mpz_t(), mags[i].get_mpz_t());
                if (m <= 1 || std::find(tried.begin(), tried.end(), m) != tried.end())
                    continue;
                tried.push_back(m);
                Poly low, high;
                for (const auto &[mono, coeff] : q)
                {
                    if (mono.empty())
                        continue;
                    if (mpz_divisible_p(coeff.get_mpz_t(), m.get_mpz_t()))
                    {
                        mpz_class h;
                        mpz_divexact(h.get_mpz_t(), coeff.get_mpz_t(), m.get_mpz_t());
                        high.emplace(mono, std::move(h));
                    }
                    else
                        low.emplace(mono, coeff);
                }
                const Interval iv = poly_interval(low, bounds);
                // the smallest value >= iv.lo that is -c0 modulo m
                mpz_class shift = -c0 - iv.lo;
                mpz_fdiv_r(shift.get_mpz_t(), shift.get_mpz_t(), m.get_mpz_t());
                const mpz_class u = iv.lo + shift;
                if (u > iv.hi)
                {
                    contradiction = true; // no value of low is -c0 modulo m
                    break;
                }
                if (u + m <= iv.hi)
                    continue; // more than one value
                if (u != 0)
                    low.emplace(Mono{}, -u);
                mpz_class rest = c0 + u;
                mpz_divexact(rest.get_mpz_t(), rest.get_mpz_t(), m.get_mpz_t());
                if (rest != 0)
                    high.emplace(Mono{}, rest);
                const bool a = add("radix", 0, low, known);
                const bool b = add("radix", 0, high, known);
                fresh |= a || b;
                break;
            }
        }
        return fresh;
    }

    // One column per monomial of the rewritten polynomials.
    struct UqColumns
    {
        std::map<Mono, int> id;
        std::vector<Mono> mono;

        int of(const Mono &m)
        {
            const auto it = id.find(m);
            if (it != id.end())
                return it->second;
            const int k = static_cast<int>(mono.size());
            id.emplace(m, k);
            mono.push_back(m);
            return k;
        }
    };
    using UqRow = std::map<int, mpz_class>; // column (-1: the constant) -> coefficient

    static mpz_class uq_centered(const mpz_class &c, const mpz_class &n)
    {
        mpz_class r;
        mpz_fdiv_r(r.get_mpz_t(), c.get_mpz_t(), n.get_mpz_t());
        if (r > n / 2)
            r -= n;
        return r;
    }

    // false: p has a monomial of degree > 1, which is a column only with
    // --range-lift-alias
    bool uq_row(const Poly &p, const mpz_class &n, UqColumns &cols, UqRow &r)
    {
        if (!opt.uniq_alias)
            for (const auto &[mono, coeff] : p)
                if (mono.size() > 1)
                    return false;
        for (const auto &[mono, coeff] : p)
        {
            mpz_class c = uq_centered(coeff, n);
            if (c != 0)
                r[mono.empty() ? -1 : cols.of(mono)] = std::move(c);
        }
        return true;
    }

    static Poly uq_poly(const UqRow &r, const UqColumns &cols)
    {
        Poly p;
        for (const auto &[c, coeff] : r)
            p.emplace(c < 0 ? Mono{} : cols.mono[c], coeff);
        return p;
    }

    // Linear elimination. Rows: the integer facts and
    // the congruences not lifted yet, modulo n. The columns are eliminated in
    // this order: monomials of degree >= 2, then atoms, the widest range first;
    // an atom with fewer than uniq_elim_min_width + 1 values is not eliminated.
    // A pivot row is taken out; every other row with the column becomes
    // a*row - b*pivot for the smallest integers a, b that cancel the column.
    // A changed row is an integer combination of facts reduced modulo n, so
    // it is 0 modulo n in every model; when its range lies in (-n, n) it is 0
    // over the integers (Lemma 1), a new fact. This finds S1 - S2 = 0 from
    // S1 = a + b and S2 = a + b (mod n), which no single congruence gives.
    // Two pivot rows c*x + E and c'*y + E' with E/c = E'/c' modulo n give
    // x - y = 0 (mod n): two atoms defined by the same expression.
    bool uq_linear(const mpz_class &n, const std::vector<std::size_t> &pending,
                   std::unordered_set<std::string> &known)
    {
        UqColumns cols;
        std::vector<UqRow> rows;
        bool fresh = false;
        // Two rows that are equal up to one atom each, with coefficient 1 or -1
        // (x in one row, y in the other): x - y = 0 (mod n). Two atoms defined
        // by the same expression are found here whatever the order of the
        // elimination below is. A new fact x - y = 0 joins the two classes at
        // once and the rows are built again, until nothing is found: a chain
        // of definitions (each one equal only after the one before) costs one
        // rebuild of the rows per link, not one pass of the whole stage.
        std::size_t def_work = 0;
        constexpr std::size_t max_def_work = 200000000;
        for (;;)
        {
            cols = UqColumns();
            rows.clear();
            const auto take = [&](const Poly &p)
            {
                UqRow r;
                if (uq_row(uq_rewrite(p), n, cols, r) && !r.empty())
                    rows.push_back(std::move(r));
            };
            for (const Fact &f : eqs)
                take(f.poly);
            for (std::size_t i : pending)
                if (mpz_divisible_p(mods[i].n.get_mpz_t(), n.get_mpz_t()))
                    take(mods[i].fact.poly);
            if (!opt.uniq_alias)
                break; // without the classes, a second look at the same rows finds nothing new
            std::map<std::string, std::vector<int>> defs; // the rest of the row -> atoms
            for (const UqRow &r : rows)
                for (const auto &[c, coeff] : r)
                {
                    if (c < 0 || cols.mono[c].size() != 1 || abs_value(coeff) != 1)
                        continue;
                    def_work += r.size();
                    if (def_work > max_def_work)
                        break;
                    std::string key;
                    for (const auto &[u, other] : r)
                    {
                        if (u == c)
                            continue;
                        mpz_class v = other * coeff; // the row scaled so that the atom has coefficient 1
                        mpz_fdiv_r(v.get_mpz_t(), v.get_mpz_t(), n.get_mpz_t());
                        key += std::to_string(u);
                        key += ':';
                        key += v.get_str();
                        key += ';';
                    }
                    std::vector<int> &atoms = defs[key];
                    if (std::find(atoms.begin(), atoms.end(), c) == atoms.end())
                        atoms.push_back(c);
                }
            bool joined = false;
            for (const auto &[key, atoms] : defs)
                for (std::size_t j = 1; j < atoms.size() && lifted.size() < opt.max_facts; ++j)
                {
                    const int x = cols.mono[atoms[0]][0], y = cols.mono[atoms[j]][0];
                    Poly p;
                    p.emplace(Mono{x}, mpz_class(1));
                    p.emplace(Mono{y}, mpz_class(-1));
                    if (inside_mod(p, n) && add("linear", n, p, known))
                    {
                        fresh = joined = true;
                        const int a = uq_find(x), b = uq_find(y);
                        if (a != b)
                            uq_rep[std::max(a, b)] = std::min(a, b);
                    }
                }
            if (!joined || def_work > max_def_work || over_budget())
                break;
        }
        std::vector<std::set<std::size_t>> col(cols.mono.size());
        for (std::size_t k = 0; k < rows.size(); ++k)
            for (const auto &[c, coeff] : rows[k])
                if (c >= 0)
                    col[c].insert(k);
        struct Entry
        {
            int cls;
            mpz_class width;
            std::size_t degree;
            int column;
        };
        std::vector<Entry> order;
        const mpz_class min_width(static_cast<unsigned long>(opt.uniq_elim_min_width));
        for (std::size_t c = 0; c < cols.mono.size(); ++c)
        {
            if (col[c].empty())
                continue;
            const Mono &m = cols.mono[c];
            const Interval t = term_interval(m, mpz_class(1), bounds);
            mpz_class width = t.hi - t.lo;
            if (m.size() == 1 && width < min_width)
                continue;
            order.push_back({m.size() > 1 ? 0 : 1, std::move(width), m.size(), static_cast<int>(c)});
        }
        std::sort(order.begin(), order.end(),
                  [](const Entry &a, const Entry &b)
                  {
                      if (a.cls != b.cls)
                          return a.cls < b.cls;
                      if (a.width != b.width)
                          return a.width > b.width;
                      if (a.degree != b.degree)
                          return a.degree > b.degree;
                      return a.column < b.column;
                  });
        std::size_t work = 0;
        constexpr std::size_t max_work = 20000000;
        std::vector<std::pair<int, std::size_t>> pivots; // column, row
        for (const Entry &e : order)
        {
            const int c = e.column;
            if (col[c].empty())
                continue;
            if (contradiction || work > max_work || over_budget())
                break;
            std::size_t best = rows.size();
            for (std::size_t k : col[c])
            {
                if (best == rows.size())
                {
                    best = k;
                    continue;
                }
                const mpz_class a = abs_value(rows[k].at(c));
                const mpz_class b = abs_value(rows[best].at(c));
                const bool unit_a = a == 1, unit_b = b == 1;
                if (unit_a != unit_b ? unit_a : (a != b ? a < b : rows[k].size() < rows[best].size()))
                    best = k;
            }
            const UqRow pivot = rows[best];
            const mpz_class cp = pivot.at(c);
            const std::vector<std::size_t> others(col[c].begin(), col[c].end());
            for (const auto &[u, coeff] : pivot)
                if (u >= 0)
                    col[u].erase(best);
            pivots.emplace_back(c, best);
            for (std::size_t k : others)
            {
                if (k == best)
                    continue;
                UqRow &r = rows[k];
                const mpz_class ct = r.at(c);
                mpz_class g;
                mpz_gcd(g.get_mpz_t(), cp.get_mpz_t(), ct.get_mpz_t());
                mpz_class a = cp / g, b = ct / g;
                if (a < 0)
                {
                    a = -a;
                    b = -b;
                }
                UqRow next;
                for (const auto &[u, coeff] : r)
                    next[u] = coeff * a;
                for (const auto &[u, coeff] : pivot)
                    next[u] -= b * coeff;
                for (auto it = next.begin(); it != next.end();)
                {
                    it->second = uq_centered(it->second, n);
                    if (it->second == 0)
                        it = next.erase(it);
                    else
                        ++it;
                }
                for (const auto &[u, coeff] : r)
                    if (u >= 0 && !next.count(u))
                        col[u].erase(k);
                for (const auto &[u, coeff] : next)
                    if (u >= 0 && !r.count(u))
                        col[u].insert(k);
                work += r.size() + pivot.size();
                r = std::move(next);
                if (r.empty())
                    continue;
                if (r.size() == 1 && r.begin()->first == -1)
                {
                    contradiction = true; // a non-zero constant is 0 (mod n)
                    break;
                }
                if (lifted.size() < opt.max_facts)
                {
                    const Poly p = uq_poly(r, cols);
                    if (inside_mod(p, n))
                        fresh |= add("linear", n, p, known);
                }
            }
        }
        if (contradiction)
            return true;
        std::map<std::string, std::vector<int>> same; // E/c -> pivot columns
        for (const auto &[c, k] : pivots)
        {
            if (cols.mono[c].size() != 1)
                continue;
            mpz_class inv;
            if (mpz_invert(inv.get_mpz_t(), rows[k].at(c).get_mpz_t(), n.get_mpz_t()) == 0)
                continue;
            std::string key;
            for (const auto &[u, coeff] : rows[k])
            {
                if (u == c)
                    continue;
                mpz_class v = coeff * inv;
                mpz_fdiv_r(v.get_mpz_t(), v.get_mpz_t(), n.get_mpz_t());
                key += std::to_string(u);
                key += ':';
                key += v.get_str();
                key += ';';
            }
            same[key].push_back(c);
        }
        for (const auto &[key, columns] : same)
            for (std::size_t j = 1; j < columns.size() && lifted.size() < opt.max_facts; ++j)
            {
                Poly p;
                p.emplace(cols.mono[columns[0]], mpz_class(1));
                p.emplace(cols.mono[columns[j]], mpz_class(-1));
                if (inside_mod(p, n))
                    fresh |= add("linear", n, p, known);
            }
        return fresh;
    }

    // reduces_to_zero() on the polynomials rewritten with the alias classes and
    // the fixed atoms, with one column per monomial: a negated
    // congruence between two outputs is refuted once the outputs are products
    // of atoms known to be equal.
    bool uq_zero(const Poly &target, const mpz_class &n)
    {
        uq_classes();
        UqColumns cols;
        const auto to_row = [&](const Poly &p, UqRow &r)
        {
            for (const auto &[mono, coeff] : uq_rewrite(p))
            {
                mpz_class c;
                mpz_fdiv_r(c.get_mpz_t(), coeff.get_mpz_t(), n.get_mpz_t());
                if (c != 0)
                    r[mono.empty() ? -1 : cols.of(mono)] = std::move(c);
            }
        };
        UqRow d;
        to_row(target, d);
        if (d.empty())
            return true; // zero after the rewriting
        std::vector<UqRow> rows;
        const auto take = [&](const Poly &p)
        {
            UqRow r;
            to_row(p, r);
            if (!r.empty())
                rows.push_back(std::move(r));
        };
        for (const Fact &f : aux_eqs)
            take(f.poly);
        for (const Fact &f : eqs)
            take(f.poly);
        for (const ModFact &m : mods)
            if (mpz_divisible_p(m.n.get_mpz_t(), n.get_mpz_t()))
                take(m.fact.poly);
        std::vector<std::set<std::size_t>> col(cols.mono.size());
        for (std::size_t k = 0; k < rows.size(); ++k)
            for (const auto &[v, c] : rows[k])
                if (v >= 0)
                    col[v].insert(k);
        using Entry = std::pair<std::size_t, int>; // column count, column
        std::priority_queue<Entry, std::vector<Entry>, std::greater<Entry>> queue;
        for (std::size_t v = 0; v < col.size(); ++v)
            if (!col[v].empty())
                queue.push({col[v].size(), static_cast<int>(v)});
        std::vector<std::pair<int, std::size_t>> basis; // pivot column, row
        std::vector<char> pivoted(col.size(), 0);
        std::size_t work = 0;
        constexpr std::size_t max_work = 20000000;
        while (!queue.empty())
        {
            const auto [count, v] = queue.top();
            queue.pop();
            if (pivoted[v] || col[v].empty())
                continue;
            if (col[v].size() != count)
            {
                queue.push({col[v].size(), v});
                continue;
            }
            std::size_t best = rows.size();
            for (std::size_t k : col[v])
            {
                mpz_class g;
                mpz_gcd(g.get_mpz_t(), rows[k].at(v).get_mpz_t(), n.get_mpz_t());
                if (g == 1 && (best == rows.size() || rows[k].size() < rows[best].size()))
                    best = k;
            }
            if (best == rows.size())
                continue; // no unit coefficient: not a pivot
            mpz_class inv;
            mpz_invert(inv.get_mpz_t(), rows[best].at(v).get_mpz_t(), n.get_mpz_t());
            const UqRow pivot = rows[best];
            const std::vector<std::size_t> others(col[v].begin(), col[v].end());
            for (std::size_t k : others)
            {
                if (k == best)
                    continue;
                UqRow &r = rows[k];
                mpz_class factor = r.at(v) * inv;
                mpz_fdiv_r(factor.get_mpz_t(), factor.get_mpz_t(), n.get_mpz_t());
                for (const auto &[u, c] : pivot)
                {
                    auto it = r.find(u);
                    mpz_class next = (it == r.end() ? mpz_class(0) : it->second) - factor * c;
                    mpz_fdiv_r(next.get_mpz_t(), next.get_mpz_t(), n.get_mpz_t());
                    if (next == 0)
                    {
                        if (it != r.end())
                        {
                            r.erase(it);
                            if (u >= 0)
                                col[u].erase(k);
                        }
                    }
                    else if (it == r.end())
                    {
                        r.emplace(u, std::move(next));
                        if (u >= 0)
                            col[u].insert(k);
                    }
                    else
                        it->second = std::move(next);
                }
                work += pivot.size();
                if (r.size() == 1 && r.begin()->first == -1)
                    return true; // the facts alone have no solution mod n
            }
            for (const auto &[u, c] : pivot)
                if (u >= 0)
                {
                    col[u].erase(best);
                    if (!col[u].empty() && !pivoted[u])
                        queue.push({col[u].size(), u});
                }
            pivoted[v] = 1;
            basis.emplace_back(v, best);
            if (work > max_work)
                return false;
        }
        for (const auto &[v, k] : basis)
        {
            const auto it = d.find(v);
            if (it == d.end())
                continue;
            const UqRow &pivot = rows[k];
            mpz_class inv;
            mpz_invert(inv.get_mpz_t(), pivot.at(v).get_mpz_t(), n.get_mpz_t());
            mpz_class factor = it->second * inv;
            mpz_fdiv_r(factor.get_mpz_t(), factor.get_mpz_t(), n.get_mpz_t());
            for (const auto &[u, c] : pivot)
            {
                auto jt = d.find(u);
                mpz_class next = (jt == d.end() ? mpz_class(0) : jt->second) - factor * c;
                mpz_fdiv_r(next.get_mpz_t(), next.get_mpz_t(), n.get_mpz_t());
                if (next == 0)
                {
                    if (jt != d.end())
                        d.erase(jt);
                }
                else if (jt == d.end())
                    d.emplace(u, std::move(next));
                else
                    jt->second = std::move(next);
            }
        }
        return d.empty();
    }

    // Groebner bases of small blocks. Generators: the
    // congruences not lifted yet and the non-linear integer facts, rewritten,
    // without those the bounds imply (a bit constraint next to a bit sum is
    // what makes the basis of a whole block expensive). Blocks: the connected
    // components (shared atoms) of the generators with at most T terms, T
    // running through the term counts that occur, smallest first; a larger T
    // only when the smaller ones gave nothing. The candidates of a block are
    // kept, and filtered again with the current bounds on a later call.
    std::map<std::string, std::vector<Poly>> uq_gb_cache; // block -> candidates
    double uq_gb_spent = 0;

    bool uq_small_gb(const mpz_class &n, const std::vector<std::size_t> &pending,
                     std::unordered_set<std::string> &known)
    {
        std::deque<Fact> gens;
        const auto take = [&](const Poly &p, bool integer)
        {
            Poly r = reduce_mod(uq_rewrite(p), n);
            if (r.empty())
                return;
            if (poly_constant(r))
            {
                contradiction = true; // a non-zero constant is 0 (mod n)
                return;
            }
            if (integer && std::all_of(r.begin(), r.end(), [](const auto &t) { return t.first.size() <= 1; }))
                return; // linear integer facts are left to the elimination
            if (uq_bound_implied(r, n))
                return;
            gens.push_back(make_fact(std::move(r)));
        };
        for (std::size_t i : pending)
            if (mpz_divisible_p(mods[i].n.get_mpz_t(), n.get_mpz_t()))
                take(mods[i].fact.poly, false);
        for (const Fact &f : eqs)
            take(f.poly, true);
        if (contradiction)
            return true;
        std::vector<std::size_t> sizes;
        for (const Fact &f : gens)
            sizes.push_back(f.poly.size());
        std::sort(sizes.begin(), sizes.end());
        sizes.erase(std::unique(sizes.begin(), sizes.end()), sizes.end());
        if (sizes.size() > opt.uniq_gb_tiers)
        {
            sizes.resize(opt.uniq_gb_tiers);
            sizes.push_back(std::numeric_limits<std::size_t>::max());
        }
        bool fresh = false;
        for (std::size_t limit : sizes)
        {
            // connected components of the generators with at most `limit` terms
            std::vector<int> part;
            for (std::size_t k = 0; k < gens.size(); ++k)
                if (gens[k].poly.size() <= limit)
                    part.push_back(static_cast<int>(k));
            std::vector<int> parent(part.size());
            for (std::size_t i = 0; i < part.size(); ++i)
                parent[i] = static_cast<int>(i);
            const auto find = [&](int i)
            {
                while (parent[i] != i)
                    i = parent[i] = parent[parent[i]];
                return i;
            };
            std::unordered_map<int, int> owner; // atom -> an index into part
            for (std::size_t i = 0; i < part.size(); ++i)
                for (int v : gens[part[i]].vars)
                {
                    const auto [it, is_new] = owner.emplace(v, static_cast<int>(i));
                    if (!is_new)
                        parent[find(static_cast<int>(i))] = find(it->second);
                }
            std::map<int, std::vector<const Fact *>> comps;
            for (std::size_t i = 0; i < part.size(); ++i)
                comps[find(static_cast<int>(i))].push_back(&gens[part[i]]);
            for (const auto &[root, block] : comps)
            {
                if (block.size() < 2 || var_count(block) > opt.max_gb_vars || contradiction)
                    continue;
                std::vector<std::string> keys;
                for (const Fact *f : block)
                    keys.push_back(normal_key(f->poly));
                std::sort(keys.begin(), keys.end());
                std::string sig = n.get_str();
                for (const std::string &key : keys)
                {
                    sig += '|';
                    sig += key;
                }
                auto cached = uq_gb_cache.find(sig);
                if (cached == uq_gb_cache.end())
                {
                    if (uq_gb_spent >= opt.uniq_gb_total || over_budget())
                        continue;
                    const auto t0 = clk::now();
                    std::vector<std::vector<Poly>> result =
                        candidates({block}, n, left(std::min(opt.uniq_gb_timeout, opt.uniq_gb_total - uq_gb_spent)));
                    uq_gb_spent += std::chrono::duration<double>(clk::now() - t0).count();
                    ++stats.uniq_gb_blocks;
                    cached = uq_gb_cache.emplace(std::move(sig), std::move(result[0])).first;
                }
                for (const Poly &g : cached->second)
                {
                    const Poly r = reduce_mod(g, n);
                    if (r.empty())
                        continue;
                    if (poly_constant(r))
                    {
                        contradiction = true; // the block has no solution mod n
                        break;
                    }
                    root_bound(r, n);
                    if (lifted.size() < opt.max_facts && inside_mod(r, n))
                        fresh |= add("small-gb", n, r, known);
                }
            }
            if (fresh || contradiction)
                return true;
        }
        return false;
    }

    // ---- disjunctions of congruences in one atom --------------------------------
    // (or D1 ... Dk) at the top level with every Di a congruence: a native
    // (= (mod T n) 0) / (= 0 (mod T n)), or an eqmodP1 atom with a constant
    // modulus. Collected with --range-lift-or-domains.
    std::vector<std::vector<std::pair<Poly, mpz_class>>> uq_or_mods;

    void uq_collect_or(const z3::expr &g, std::vector<std::vector<std::pair<Poly, mpz_class>>> &out)
    {
        std::vector<std::pair<Poly, mpz_class>> parts;
        for (unsigned i = 0; i < g.num_args(); ++i)
        {
            const z3::expr d = g.arg(i);
            if (!d.is_app())
                return;
            if (eqmod_arity(d) == 1)
            {
                const std::optional<mpz_class> n = eqmod_modulus(d, 1);
                if (!n || *n < 2)
                    return;
                Poly p = poly_of(d.arg(0));
                add_scaled(p, poly_of(d.arg(1)), -1);
                parts.emplace_back(std::move(p), *n);
                continue;
            }
            if (d.decl().decl_kind() != Z3_OP_EQ || d.num_args() != 2)
                return;
            bool found = false;
            for (unsigned side = 0; side < 2 && !found; ++side)
            {
                const z3::expr m = d.arg(side);
                const z3::expr z = d.arg(1 - side);
                if (!z.is_numeral() || !z.get_sort().is_int() || numeral_value(z) != 0)
                    continue;
                if (!m.is_app() || m.decl().decl_kind() != Z3_OP_MOD || m.num_args() != 2 ||
                    !m.arg(1).is_numeral())
                    continue;
                const mpz_class n = numeral_value(m.arg(1));
                if (n < 2)
                    continue;
                const Poly *p = nullptr;
                if (!poly_of_limited(m.arg(0), p))
                    return;
                parts.emplace_back(*p, n);
                found = true;
            }
            if (!found)
                return;
        }
        if (!parts.empty())
            out.push_back(std::move(parts));
    }

    // One of the congruences of a disjunction holds. When each of them, after
    // the rewriting, is a non-zero constant (it never holds) or c*v + d with c
    // a unit, all for the same atom v, then v lies in one of the classes
    // -d/c: the smallest and the largest such value in the bounds of v are new
    // bounds, as in root_bound(). No value: the facts have no model.
    // uq_classes() must have run.
    bool uq_or_domains()
    {
        bool changed = false;
        for (const std::vector<std::pair<Poly, mpz_class>> &disj : uq_or_mods)
        {
            if (contradiction)
                break;
            int v = -1;
            bool usable = true;
            std::vector<std::pair<mpz_class, mpz_class>> classes; // residue, modulus
            for (const auto &[poly, n] : disj)
            {
                const Poly r = reduce_mod(uq_rewrite(poly), n);
                if (r.empty())
                {
                    usable = false; // this congruence always holds: nothing follows
                    break;
                }
                if (poly_constant(r))
                    continue; // this one never holds
                int a = -1;
                mpz_class c1 = 0, c0 = 0;
                for (const auto &[mono, coeff] : r)
                {
                    if (mono.empty())
                        c0 = coeff;
                    else if (mono.size() == 1 && (a < 0 || a == mono[0]))
                    {
                        a = mono[0];
                        c1 = coeff;
                    }
                    else
                        usable = false;
                }
                mpz_class inv;
                if (!usable || a < 0 || (v >= 0 && a != v) ||
                    mpz_invert(inv.get_mpz_t(), c1.get_mpz_t(), n.get_mpz_t()) == 0)
                {
                    usable = false;
                    break;
                }
                v = a;
                classes.emplace_back(mod_of(-c0 * inv, n), n);
            }
            if (!usable)
                continue;
            if (v < 0)
            {
                contradiction = true; // every congruence of the disjunction is false
                break;
            }
            if (opt.uniq_or_bits_only &&
                !std::all_of(classes.begin(), classes.end(),
                             [](const auto &c) { return c.first == 0 || c.first == 1; }))
                continue; // --range-lift-or-bits: only x = 0 or x = 1
            if (!bounded[v])
                continue;
            const Interval cur = bounds[v];
            std::optional<mpz_class> lo, hi;
            for (const auto &[residue, n] : classes)
            {
                const mpz_class first = cur.lo + mod_of(residue - cur.lo, n);
                const mpz_class last = cur.hi - mod_of(cur.hi - residue, n);
                if (first > cur.hi)
                    continue;
                if (!lo || first < *lo)
                    lo = first;
                if (!hi || last > *hi)
                    hi = last;
            }
            if (!lo)
            {
                contradiction = true;
                break;
            }
            if (*lo != cur.lo || *hi != cur.hi)
            {
                bounds[v] = Interval{*lo, *hi};
                bounds_changed = true;
                ++stats.root_bounds;
                changed = true;
            }
        }
        return changed;
    }

    // ---- model search ------------------------------------------------------------
    // --range-lift-guess. Nothing here derives a fact: the result is either a
    // model that was checked against every assertion, or nothing.
    bool model_found = false;
    std::vector<std::pair<z3::expr, z3::expr>> model_values; // constant, value
    std::size_t guess_attempts = 0;
    std::size_t guess_checked = 0; // complete assignments given to uq_verify
    double guess_used = 0;
    int uq_native_state = 0; // 0: not built; 1: usable; -1: not usable
    // the assertions with every eqP / eqmodP1 atom written out over the integers
    std::vector<z3::expr> uq_native_asserts;
    std::vector<std::size_t> uq_native_order;

    // A Poly term as an Int term: PConst t is t.
    std::optional<z3::expr> uq_poly_int(const z3::expr &e, std::unordered_map<Z3_ast, z3::expr> &memo)
    {
        if (e.get_sort().is_int())
            return e;
        const auto it = memo.find(e);
        if (it != memo.end())
            return it->second;
        if (!e.is_app())
            return std::nullopt;
        const std::string name = decl_name(e);
        const unsigned n = e.num_args();
        std::optional<z3::expr> r;
        if (name == "PConst" && n == 1)
        {
            if (e.arg(0).get_sort().is_int())
                r = e.arg(0);
        }
        else if (name == "PNeg" && n == 1)
        {
            const std::optional<z3::expr> a = uq_poly_int(e.arg(0), memo);
            if (a)
                r = -*a;
        }
        else if ((name == "PAdd" || name == "PSub" || name == "PMul") && n == 2)
        {
            const std::optional<z3::expr> a = uq_poly_int(e.arg(0), memo);
            const std::optional<z3::expr> b = uq_poly_int(e.arg(1), memo);
            if (a && b)
                r = name == "PAdd" ? *a + *b : name == "PSub" ? *a - *b : *a * *b;
        }
        else if (name == "PPow" && n == 2)
        {
            unsigned k = 0;
            const std::optional<z3::expr> a = uq_poly_int(e.arg(0), memo);
            if (a && small_numeral(e.arg(1), max_power, k))
            {
                z3::expr prod = ctx.int_val(1);
                for (unsigned i = 0; i < k; ++i)
                    prod = prod * *a;
                r = prod;
            }
        }
        if (r)
            memo.emplace(e, *r);
        return r;
    }

    // e with (eqP A B) replaced by A = B over the integers and
    // (eqmodP1 A B M), M a positive numeral, by (A - B) mod M = 0. Any other
    // eqmodPk atom: not usable.
    std::optional<z3::expr> uq_native(const z3::expr &e, std::unordered_map<Z3_ast, z3::expr> &memo,
                                      std::unordered_map<Z3_ast, z3::expr> &poly_memo)
    {
        if (!e.is_app())
            return std::nullopt;
        if (!e.get_sort().is_bool())
            return e; // the atoms in question are Boolean
        const auto it = memo.find(e);
        if (it != memo.end())
            return it->second;
        std::optional<z3::expr> r;
        if (is_eqp(e))
        {
            const std::optional<z3::expr> a = uq_poly_int(e.arg(0), poly_memo);
            const std::optional<z3::expr> b = uq_poly_int(e.arg(1), poly_memo);
            if (a && b)
                r = *a == *b;
        }
        else if (const unsigned k = eqmod_arity(e))
        {
            if (k == 1)
            {
                const std::optional<z3::expr> a = uq_poly_int(e.arg(0), poly_memo);
                const std::optional<z3::expr> b = uq_poly_int(e.arg(1), poly_memo);
                const std::optional<z3::expr> m = uq_poly_int(e.arg(2), poly_memo);
                if (a && b && m)
                {
                    const z3::expr modulus = m->simplify();
                    if (modulus.is_numeral() && numeral_value(modulus) >= 1)
                        r = z3::mod(*a - *b, modulus) == 0;
                }
            }
        }
        else if (e.num_args() == 0)
            r = e;
        else
        {
            z3::expr_vector args(ctx);
            bool changed = false;
            bool ok = true;
            for (unsigned i = 0; i < e.num_args() && ok; ++i)
            {
                const z3::expr arg = e.arg(i);
                const std::optional<z3::expr> x = uq_native(arg, memo, poly_memo);
                if (!x)
                {
                    ok = false;
                    break;
                }
                changed |= static_cast<Z3_ast>(*x) != static_cast<Z3_ast>(arg);
                args.push_back(*x);
            }
            if (ok)
                r = changed ? e.decl()(args) : e;
        }
        if (r)
            memo.emplace(e, *r);
        return r;
    }

    bool uq_native_build()
    {
        std::unordered_map<Z3_ast, z3::expr> memo, poly_memo;
        uq_native_asserts.clear();
        for (const z3::expr &a : asserts)
        {
            const std::optional<z3::expr> n = uq_native(a, memo, poly_memo);
            if (!n)
                return false;
            uq_native_asserts.push_back(*n);
        }
        return true;
    }

    // The assertions under the values val of the atoms (all of them, or those
    // marked in `assigned`): the atoms are replaced by numerals and z3
    // simplifies each assertion. All true: 1. One false: -1. Otherwise what is
    // left (assertions with other constants - Boolean selectors, atoms without
    // a value) goes to a solver: sat 1, unsat -1, unknown 0. With 1,
    // model_values has a value for every constant.
    int uq_check(const std::vector<mpz_class> &val, const std::vector<char> *assigned = nullptr)
    {
        ++guess_checked;
        z3::expr_vector src(ctx), dst(ctx);
        for (std::size_t v = 0; v < atom_term.size(); ++v)
            if (!assigned || (*assigned)[v])
            {
                src.push_back(atom_term[v]);
                dst.push_back(mk_num(ctx, val[v]));
            }
        // The assertions are looked at in the order uq_native_order; one that is
        // false moves to the front (in a case analysis it is usually the same
        // one, the negated property, that closes a case).
        if (uq_native_order.size() != uq_native_asserts.size())
        {
            uq_native_order.resize(uq_native_asserts.size());
            for (std::size_t i = 0; i < uq_native_order.size(); ++i)
                uq_native_order[i] = i;
        }
        std::vector<z3::expr> rest;
        for (std::size_t k = 0; k < uq_native_order.size(); ++k)
        {
            z3::expr copy = uq_native_asserts[uq_native_order[k]];
            const z3::expr b = copy.substitute(src, dst).simplify();
            if (b.is_true())
                continue;
            if (b.is_false())
            {
                std::rotate(uq_native_order.begin(), uq_native_order.begin() + static_cast<std::ptrdiff_t>(k),
                            uq_native_order.begin() + static_cast<std::ptrdiff_t>(k) + 1);
                return -1;
            }
            rest.push_back(b);
        }
        std::vector<std::pair<z3::expr, z3::expr>> values;
        if (!rest.empty())
        {
            z3::solver s(ctx);
            z3::params p(ctx);
            p.set("timeout", 5000u);
            s.set(p);
            for (const z3::expr &b : rest)
                s.add(b);
            const z3::check_result r = s.check();
            if (r == z3::unsat)
                return -1;
            if (r != z3::sat)
                return 0;
            const z3::model m = s.get_model();
            for (unsigned i = 0; i < m.num_consts(); ++i)
            {
                const z3::func_decl d = m.get_const_decl(i);
                // only the declared constants: the model also lists the 0-ary
                // define-funs of the file that occur in what was left
                if (d.decl_kind() != Z3_OP_UNINTERPRETED)
                    continue;
                values.emplace_back(d(), m.get_const_interp(d));
            }
        }
        for (std::size_t v = 0; v < atom_term.size(); ++v)
            if (!assigned || (*assigned)[v])
                values.emplace_back(atom_term[v], mk_num(ctx, val[v]));
        model_values = std::move(values);
        found_val = val;
        found_assigned = assigned ? *assigned : std::vector<char>(atom_term.size(), 1);
        return 1;
    }

    bool uq_verify(const std::vector<mpz_class> &val)
    {
        return uq_check(val) == 1;
    }

    // The equations of the search: every congruence, and every integer fact
    // taken modulo p. false: the preconditions do not hold (one prime modulus
    // p for all congruences and negated congruences; every atom an Int
    // constant with bounds inside [0, p); every eqP / eqmodPk atom of the
    // assertions can be written out over the integers).
    struct UqTerm
    {
        mpz_class c;
        Mono m;
    };
    struct UqSystem
    {
        mpz_class p;
        std::vector<std::vector<UqTerm>> eq, neq;
        std::vector<std::vector<int>> occ; // atom -> equations
        std::vector<char> in_negated;
    };

    bool uq_system(UqSystem &S)
    {
        if (mods.empty())
            return false;
        S.p = mods[0].n;
        const mpz_class &p = S.p;
        for (const ModFact &m : mods)
            if (m.n != p)
                return false;
        for (const ModFact &m : negated)
            if (m.n != p)
                return false;
        if (p < 2 || !is_prime(p))
            return false;
        const std::size_t count = atom_term.size();
        for (std::size_t v = 0; v < count; ++v)
            if (!bounded[v] || bounds[v].lo < 0 || bounds[v].hi >= p ||
                !is_uninterpreted_const(atom_term[v]) || !atom_term[v].get_sort().is_int())
                return false;
        if (uq_native_state == 0)
            uq_native_state = uq_native_build() ? 1 : -1;
        if (uq_native_state < 0)
            return false;
        const auto terms_of = [&](const Poly &poly)
        {
            std::vector<UqTerm> ts;
            for (const auto &[mono, coeff] : poly)
            {
                mpz_class c = mod_of(coeff, p);
                if (c != 0)
                    ts.push_back({std::move(c), mono});
            }
            return ts;
        };
        for (const ModFact &m : mods)
            S.eq.push_back(terms_of(m.fact.poly));
        for (const Fact &f : eqs)
            S.eq.push_back(terms_of(f.poly));
        for (const ModFact &m : negated)
            S.neq.push_back(terms_of(m.fact.poly));
        S.occ.assign(count, {});
        for (std::size_t i = 0; i < S.eq.size(); ++i)
            for (const UqTerm &t : S.eq[i])
                for (int a : t.m)
                    if (S.occ[a].empty() || S.occ[a].back() != static_cast<int>(i))
                        S.occ[a].push_back(static_cast<int>(i));
        S.in_negated.assign(count, 0);
        for (const std::vector<UqTerm> &ts : S.neq)
            for (const UqTerm &t : ts)
                for (int a : t.m)
                    S.in_negated[a] = 1;
        return true;
    }

    // Equation `ts` with the values of the assigned atoms put in; terms with the
    // same atoms left are added up first (they may cancel).
    // 0: more than one atom is left (x = -2), or the equation is satisfied
    //    (x = -1, coef = {0});
    // 1: a polynomial coef[0] + coef[1]*x + ... in the single atom x that is
    //    left; x = -1 with coef = {c}, c != 0: the equation fails.
    static int uq_residual(const std::vector<UqTerm> &ts, const std::vector<mpz_class> &val,
                           const std::vector<char> &assigned, const mpz_class &p, int &x,
                           std::vector<mpz_class> &coef)
    {
        x = -1;
        coef.assign(1, mpz_class(0));
        std::map<Mono, mpz_class> rest; // what is left of a term -> coefficient
        for (const UqTerm &t : ts)
        {
            mpz_class c = t.c;
            Mono left;
            for (int a : t.m)
            {
                if (assigned[a])
                {
                    c = mod_of(c * val[a], p);
                    if (c == 0)
                        break;
                }
                else
                    left.push_back(a);
            }
            if (c == 0)
                continue;
            if (left.empty())
            {
                coef[0] = mod_of(coef[0] + c, p);
                continue;
            }
            mpz_class &slot = rest[left];
            slot = mod_of(slot + c, p);
        }
        for (const auto &[left, c] : rest)
        {
            if (c == 0)
                continue;
            const int var = left.front(); // left is sorted: one atom iff front == back
            if (left.back() != var || (x >= 0 && var != x))
            {
                x = -2;
                return 0;
            }
            x = var;
            if (coef.size() <= left.size())
                coef.resize(left.size() + 1, mpz_class(0));
            coef[left.size()] = c;
        }
        while (coef.size() > 1 && coef.back() == 0)
            coef.pop_back();
        if (coef.size() == 1)
        {
            x = -1;
            return coef[0] == 0 ? 0 : 1;
        }
        return 1;
    }

    // The values of x in its bounds with coef(x) = 0 (mod p). false: not
    // computed (degree above 2 with a large p and wide bounds).
    bool uq_roots(const std::vector<mpz_class> &coef, int x, const mpz_class &p, std::vector<mpz_class> &roots)
    {
        roots.clear();
        if (bounds[x].hi - bounds[x].lo < 64)
        {
            // few values (a bit, a digit): try them (no square root needed)
            for (mpz_class u = bounds[x].lo; u <= bounds[x].hi; ++u)
            {
                mpz_class acc = 0;
                for (std::size_t k = coef.size(); k-- > 0;)
                    acc = mod_of(acc * u + coef[k], p);
                if (acc == 0)
                    roots.push_back(u);
            }
            return true;
        }
        if (coef.size() == 2)
        {
            mpz_class inv;
            mpz_invert(inv.get_mpz_t(), coef[1].get_mpz_t(), p.get_mpz_t());
            roots.push_back(mod_of(-coef[0] * inv, p));
        }
        else if (coef.size() == 3 && p > 2)
        {
            const mpz_class disc = mod_of(coef[1] * coef[1] - 4 * coef[2] * coef[0], p);
            mpz_class root, inv;
            if (sqrt_mod(disc, p, root))
            {
                const mpz_class two_a = mod_of(2 * coef[2], p);
                mpz_invert(inv.get_mpz_t(), two_a.get_mpz_t(), p.get_mpz_t());
                roots.push_back(mod_of((-coef[1] + root) * inv, p));
                if (root != 0)
                    roots.push_back(mod_of((-coef[1] - root) * inv, p));
            }
        }
        else if (p <= 65536)
        {
            const unsigned long small_p = p.get_ui();
            std::vector<unsigned long> c(coef.size());
            for (std::size_t k = 0; k < coef.size(); ++k)
                c[k] = coef[k].get_ui();
            for (unsigned long u = 0; u < small_p; ++u)
            {
                unsigned long acc = 0;
                for (std::size_t k = c.size(); k-- > 0;)
                    acc = (acc * u + c[k]) % small_p;
                if (acc == 0)
                    roots.push_back(mpz_class(u));
            }
        }
        else
            return false;
        roots.erase(std::remove_if(roots.begin(), roots.end(),
                                   [&](const mpz_class &r) { return r < bounds[x].lo || r > bounds[x].hi; }),
                    roots.end());
        return true;
    }

    // Case analysis (--range-lift-enum). 1: a model (model_found is set);
    // -1: no model exists; 0: no result within the limits.
    // A node: the equations with one atom left are solved for it as long as the
    // value is unique (no value: the case is closed). Then a split on the atom
    // with the fewest possible values - the values of its bounds when they are
    // fewer than 8, or the roots of an equation that has only this atom left;
    // the split covers every value the atom can have. No such atom: the
    // assertions under the values so far go to uq_check(), with the remaining
    // atoms left open (not at the root, where that would be the whole problem);
    // its answer closes the case, gives the
    // model, or (unknown) ends the analysis without a result. So does a path
    // with more than 22 splits.
    std::size_t enum_nodes = 0;
    std::size_t enum_leaves = 0;
    double enum_used = 0;
    int enum_result = 0;

    int uq_enumerate(double seconds)
    {
        if (model_found || contradiction || seconds <= 0)
            return 0;
        UqSystem S;
        if (!uq_system(S))
            return 0;
        const auto t_start = clk::now();
        const auto used = [&]()
        { return std::chrono::duration<double>(clk::now() - t_start).count(); };
        const mpz_class &p = S.p;
        const std::size_t count = atom_term.size();
        std::vector<mpz_class> val(count);
        std::vector<char> assigned(count, 0), queued(S.eq.size(), 0);
        std::vector<int> queue, trail;
        constexpr std::size_t max_nodes = 2000000;
        // More than max_depth splits on one path: the analysis ends without a
        // result (2^max_depth cases would be needed if the splits were all
        // necessary; with the inputs of a circuit split, the rest is forced).
        constexpr std::size_t max_depth = 22;
        std::size_t depth = 0;
        bool aborted = false;
        const auto assign = [&](int a, const mpz_class &v)
        {
            val[a] = v;
            assigned[a] = 1;
            trail.push_back(a);
            for (int i : S.occ[a])
                if (!queued[i])
                {
                    queued[i] = 1;
                    queue.push_back(i);
                }
        };
        // forced steps; false: an equation fails
        const auto propagate = [&]()
        {
            int x = -1;
            std::vector<mpz_class> coef, roots;
            while (!queue.empty())
            {
                const int i = queue.back();
                queue.pop_back();
                queued[i] = 0;
                if (uq_residual(S.eq[i], val, assigned, p, x, coef) == 0)
                    continue;
                bool fail = x < 0;
                if (!fail && uq_roots(coef, x, p, roots))
                {
                    if (roots.empty())
                        fail = true;
                    else if (roots.size() == 1)
                        assign(x, roots[0]);
                }
                if (fail)
                {
                    for (int j : queue)
                        queued[j] = 0;
                    queue.clear();
                    return false;
                }
            }
            return true;
        };
        const std::function<int()> node = [&]() -> int
        {
            // 1: a model below; -1: closed; 0: stop
            if (aborted)
                return 0;
            if (++enum_nodes > max_nodes || used() > seconds)
            {
                aborted = true;
                return 0;
            }
            const std::size_t mark = trail.size();
            const auto undo = [&]()
            {
                while (trail.size() > mark)
                {
                    assigned[trail.back()] = 0;
                    trail.pop_back();
                }
            };
            if (!propagate())
            {
                undo();
                return -1;
            }
            // the atom to split on
            int best = -1;
            std::vector<mpz_class> best_values;
            std::size_t open = 0;
            for (std::size_t v = 0; v < count; ++v)
            {
                if (assigned[v])
                    continue;
                ++open;
                const mpz_class width = bounds[v].hi - bounds[v].lo;
                if (width < 8 && (best < 0 || width.get_ui() + 1 < best_values.size()))
                {
                    best = static_cast<int>(v);
                    best_values.clear();
                    for (mpz_class u = bounds[v].lo; u <= bounds[v].hi; ++u)
                        best_values.push_back(u);
                }
            }
            if (best < 0 && open > 0)
            {
                int x = -1;
                std::vector<mpz_class> coef, roots;
                for (const std::vector<UqTerm> &ts : S.eq)
                    if (uq_residual(ts, val, assigned, p, x, coef) == 1 && x >= 0 && uq_roots(coef, x, p, roots) &&
                        roots.size() >= 2 && roots.size() <= 8 && (best < 0 || roots.size() < best_values.size()))
                    {
                        best = x;
                        best_values = roots;
                    }
            }
            if (best < 0)
            {
                int r = 0;
                if (open > 4096 || (open > 0 && depth == 0))
                {
                    // too much is left open (or nothing was split: the whole problem)
                    std::string names;
                    std::size_t shown = 0;
                    for (std::size_t v = 0; v < count && shown < 6; ++v)
                        if (!assigned[v])
                        {
                            names += " " + atom_text[v];
                            ++shown;
                        }
                    LOG_DEBUG(log, "rangelift",
                              "case analysis: " + std::to_string(open) + " atom(s) open after " +
                                  std::to_string(depth) + " split(s):" + names);
                }
                else
                {
                    ++enum_leaves;
                    bool negated_ok = true;
                    if (open == 0)
                        for (const std::vector<UqTerm> &ts : S.neq)
                        {
                            int x = -1;
                            std::vector<mpz_class> coef;
                            if (uq_residual(ts, val, assigned, p, x, coef) == 0)
                                negated_ok = false; // the negated congruence holds here: closed
                        }
                    r = negated_ok ? uq_check(val, &assigned) : -1;
                }
                if (r == 0)
                    aborted = true;
                undo();
                return r;
            }
            if (depth >= max_depth)
            {
                aborted = true;
                undo();
                return 0;
            }
            for (const mpz_class &u : best_values)
            {
                const std::size_t inner = trail.size();
                assign(best, u);
                ++depth;
                const int r = node();
                --depth;
                while (trail.size() > inner)
                {
                    assigned[trail.back()] = 0;
                    trail.pop_back();
                }
                if (r >= 0)
                {
                    undo();
                    return r;
                }
            }
            undo();
            return -1;
        };
        for (std::size_t i = 0; i < S.eq.size(); ++i)
        {
            queued[i] = 1;
            queue.push_back(static_cast<int>(i));
        }
        const int r = node();
        enum_used += used();
        enum_result = r;
        if (r == 1)
            model_found = true;
        LOG_DEBUG(log, "rangelift",
                  "case analysis: " + std::to_string(enum_nodes) + " node(s), " + std::to_string(enum_leaves) +
                      " given to the solver, " + std::to_string(used()) + " s: " +
                      (r == 1 ? "a model" : r == -1 ? "no model exists" : "no result"));
        return r;
    }

    // The search. Preconditions: one prime modulus p for all congruences and
    // negated congruences, and every atom an Int constant with bounds inside
    // [0, p). An attempt: the atoms get values in a random order (those of the
    // negated congruences first on every second attempt). Whenever an
    // equation - a congruence, or an integer fact taken modulo p - has exactly
    // one atom without a value, it is solved for that atom (degree 1:
    // division; degree 2: a square root; any degree when p is small: all
    // residues are tried), with a random choice among several roots; an
    // equation that fails ends the attempt. When the bounds of the atom hold
    // fewer than 64 values, they are tried instead. A guessed value is uniform in the
    // bounds of the atom when they hold fewer than 64 values; otherwise 0 or
    // 1 with probability 0.3 each (a selector or a flag is often one of them),
    // else uniform. A complete assignment that satisfies the equations, the
    // negated congruences and the disjunctions is given to uq_verify().
    // The search ends after `seconds`, or after max_attempts attempts (0: no
    // such limit).
    // small_field_only: nothing is done when p has more than
    // opt.uniq_guess_long_bits bits.
    bool uq_guess(double seconds, std::size_t max_attempts = 0, bool small_field_only = false)
    {
        if (model_found || mods.empty() || seconds <= 0)
            return false;
        const auto t_start = clk::now();
        const auto used = [&]()
        { return std::chrono::duration<double>(clk::now() - t_start).count(); };
        UqSystem S;
        if (!uq_system(S))
            return false;
        const mpz_class &p = S.p;
        if (small_field_only && mpz_sizeinbase(p.get_mpz_t(), 2) > opt.uniq_guess_long_bits)
            return false;
        const std::size_t count = atom_term.size();
        const std::vector<std::vector<UqTerm>> &eq = S.eq;
        const std::vector<std::vector<UqTerm>> &neq = S.neq;
        const std::vector<std::vector<int>> &occ = S.occ;
        const std::vector<char> &in_negated = S.in_negated;
        std::mt19937_64 gen(20261207 + guess_attempts);
        gmp_randclass big(gmp_randinit_mt);
        big.seed(static_cast<unsigned long>(20261207 + guess_attempts));
        std::vector<mpz_class> val(count);
        std::vector<char> assigned(count), done(eq.size()), queued(eq.size());
        std::vector<int> order(count), queue;
        for (std::size_t attempt = 0; used() < seconds && (max_attempts == 0 || attempt < max_attempts); ++attempt)
        {
            ++guess_attempts;
            std::fill(assigned.begin(), assigned.end(), 0);
            std::fill(done.begin(), done.end(), 0);
            std::fill(queued.begin(), queued.end(), 1);
            queue.resize(eq.size());
            for (std::size_t i = 0; i < eq.size(); ++i)
                queue[i] = static_cast<int>(i);
            for (std::size_t v = 0; v < count; ++v)
                order[v] = static_cast<int>(v);
            std::shuffle(order.begin(), order.end(), gen);
            if (guess_attempts % 2 == 1)
                std::stable_partition(order.begin(), order.end(), [&](int a) { return in_negated[a] != 0; });
            const auto assign = [&](int a, const mpz_class &v)
            {
                val[a] = v;
                assigned[a] = 1;
                for (int i : occ[a])
                    if (!done[i] && !queued[i])
                    {
                        queued[i] = 1;
                        queue.push_back(i);
                    }
            };
            bool ok = true;
            std::size_t pos = 0;
            for (;;)
            {
                while (ok && !queue.empty())
                {
                    const int i = queue.back();
                    queue.pop_back();
                    queued[i] = 0;
                    if (done[i])
                        continue;
                    int x = -1;
                    std::vector<mpz_class> coef, roots;
                    if (uq_residual(eq[i], val, assigned, p, x, coef) == 0)
                    {
                        if (coef.size() == 1 && coef[0] == 0)
                        {
                            // satisfied, or more than one atom left: tell them apart
                            bool open = false;
                            for (const UqTerm &t : eq[i])
                                for (int a : t.m)
                                    open |= !assigned[a];
                            if (!open)
                                done[i] = 1;
                        }
                        continue;
                    }
                    if (x < 0)
                    {
                        ok = false;
                        continue;
                    }
                    if (!uq_roots(coef, x, p, roots))
                        continue; // not solved here: x gets a guessed value later
                    if (roots.empty())
                    {
                        ok = false;
                        continue;
                    }
                    done[i] = 1;
                    assign(x, roots[roots.size() == 1 ? 0 : gen() % roots.size()]);
                }
                if (!ok)
                    break;
                while (pos < count && assigned[order[pos]])
                    ++pos;
                if (pos == count)
                    break;
                const int a = order[pos];
                const mpz_class width = bounds[a].hi - bounds[a].lo;
                mpz_class v;
                if (width < 64)
                    v = bounds[a].lo + mpz_class(static_cast<unsigned long>(gen() % (width.get_ui() + 1)));
                else
                {
                    const unsigned long r = gen() % 10;
                    if (r < 3 && bounds[a].lo == 0)
                        v = 0;
                    else if (r < 6 && bounds[a].lo <= 1)
                        v = 1;
                    else
                        v = bounds[a].lo + big.get_z_range(width + 1);
                }
                assign(a, v);
            }
            if (!ok || std::find(done.begin(), done.end(), 0) != done.end())
                continue;
            bool good = true;
            for (const std::vector<UqTerm> &ts : neq)
            {
                int x = -1;
                std::vector<mpz_class> coef;
                if (uq_residual(ts, val, assigned, p, x, coef) == 0)
                    good = false; // a negated congruence holds
            }
            for (const std::vector<std::pair<Poly, mpz_class>> &disj : uq_or_mods)
            {
                if (!good)
                    break;
                bool some = false;
                for (const auto &[poly, n] : disj)
                {
                    mpz_class sum = 0;
                    for (const auto &[mono, coeff] : poly)
                    {
                        mpz_class c = coeff;
                        for (int a : mono)
                            c *= val[a];
                        sum += c;
                    }
                    if (mpz_divisible_p(sum.get_mpz_t(), n.get_mpz_t()))
                    {
                        some = true;
                        break;
                    }
                }
                good = some;
            }
            if (good && uq_verify(val))
            {
                model_found = true;
                guess_used += used();
                LOG_DEBUG(log, "rangelift",
                          "model search: a model after " + std::to_string(guess_attempts) + " attempt(s), " +
                              std::to_string(guess_checked) + " complete assignment(s) checked");
                return true;
            }
        }
        guess_used += used();
        return false;
    }

    // ---- definitions of atoms with the whole range ------------------------------
    // (--range-lift-defs) A congruence not lifted yet of the form
    // c*x + E = 0 (mod n) with c = +-1, x an atom whose bounds are a whole
    // system of residues, x not in E and every atom of E with a smaller range,
    // defines x: x = -c*E (mod n). Replacing x by -c*E in another congruence
    // gives that congruence minus a polynomial multiple of the defining one,
    // which is 0 modulo n in every model. The definitions are found one after
    // the other, each with the earlier ones substituted, so a definition has
    // no atom with the whole range. A congruence that changes and then passes
    // Lemma 1 is an integer fact (kind "subst").
    // The division circuit: q*b = a - r and b = r + 2^w - C (mod p), for two
    // copies with the same a and b, give (q - q')*(r + 2^w - C) = r' - r over
    // the integers.
    std::size_t uq_subst_facts = 0;

    bool uq_substitute(const Poly &p, const std::map<int, Poly> &defs, const mpz_class &n, Poly &out)
    {
        out.clear();
        try
        {
            for (const auto &[mono, coeff] : p)
            {
                Poly term = poly_const(coeff);
                for (int v : mono)
                {
                    const auto it = defs.find(v);
                    term = reduce_mod(poly_mul(term, it == defs.end() ? poly_atom(v) : it->second), n);
                    if (term.empty())
                        break;
                }
                add_scaled(out, term, 1);
                if (out.size() > 5000)
                    return false;
            }
        }
        catch (const Unsupported &)
        {
            return false;
        }
        out = reduce_mod(out, n);
        return true;
    }

    bool uq_definitions(const mpz_class &n, const std::vector<std::size_t> &pending,
                        std::unordered_set<std::string> &known)
    {
        const auto full = [&](int v) { return !bounded[v] || bounds[v].hi - bounds[v].lo + 1 >= n; };
        std::vector<Poly> rows;
        for (std::size_t i : pending)
            if (mods[i].n == n)
                rows.push_back(reduce_mod(uq_rewrite(mods[i].fact.poly), n));
        std::map<int, Poly> defs;
        std::vector<char> used(rows.size(), 0);
        for (bool progress = true; progress && !over_budget();)
        {
            progress = false;
            for (std::size_t k = 0; k < rows.size(); ++k)
            {
                if (used[k])
                    continue;
                Poly s;
                if (!uq_substitute(rows[k], defs, n, s))
                    continue;
                int x = -1;
                bool plus = false;
                for (const auto &[mono, coeff] : s)
                {
                    if (mono.size() != 1 || (coeff != 1 && coeff != -1) || !full(mono[0]))
                        continue;
                    bool ok = true;
                    for (const auto &[other, c2] : s)
                    {
                        if (other == mono)
                            continue;
                        for (int a : other)
                            ok = ok && a != mono[0] && !full(a);
                        if (!ok)
                            break;
                    }
                    if (ok)
                    {
                        x = mono[0];
                        plus = coeff == 1;
                        break;
                    }
                }
                if (x < 0)
                    continue;
                Poly rest; // s = c*x + E: x = -c*E
                for (const auto &[mono, coeff] : s)
                    if (!(mono.size() == 1 && mono[0] == x))
                        rest.emplace(mono, plus ? mpz_class(-coeff) : coeff);
                defs.emplace(x, std::move(rest));
                used[k] = 1;
                progress = true;
            }
        }
        if (defs.empty())
            return false;
        bool fresh = false;
        for (std::size_t k = 0; k < rows.size() && !contradiction; ++k)
        {
            if (used[k])
                continue;
            Poly s;
            if (!uq_substitute(rows[k], defs, n, s) || s.empty() || s == rows[k])
                continue;
            bool small = true;
            for (const auto &[mono, coeff] : s)
                for (int a : mono)
                    small = small && !full(a);
            if (!small)
                continue;
            if (poly_constant(s))
            {
                // a constant that is not a multiple of n is 0 modulo n: no model
                contradiction = true;
                LOG_DEBUG(log, "rangelift", "definitions: a congruence becomes " + poly_string(s) + " = 0");
                return true;
            }
            if (inside_mod(s, n) && add("subst", n, s, known))
            {
                fresh = true;
                LOG_DEBUG(log, "rangelift",
                          "definitions (" + std::to_string(defs.size()) + "): " + poly_string(s) + " = 0");
            }
        }
        return fresh;
    }

    // ---- sign rules on products ----------------------------------------------------
    // (--range-lift-products) An integer fact of degree 2 whose degree-2 part
    // is a product of two linear forms over disjoint atoms is written as
    // P * L = M with P, L, M of degree 1 (uq_factor). Over the integers, with
    // L >= 1 in every model:
    //   M <= L - 1 gives P <= 0,   M >= 1 - L gives P >= 0   (|P*L| >= L if P != 0)
    //   M >= 1 gives P >= 1,       M <= -1 gives P <= -1     (P has the sign of M)
    //   M >= 0 gives P >= 0,       M <= 0 gives P <= 0
    //   P >= 1 gives M >= L,       P <= -1 gives M <= -L
    //   P >= 0 gives M >= 0,       P <= 0 gives M <= 0
    // and the same with -L, -M when L <= -1, and with P and L exchanged;
    // P = 0 gives M = 0. "In every model" is decided on a linear relaxation:
    // the linear integer facts, the bounds of the atoms and the inequalities
    // found so far, over the reals (z3's simplex); F >= k is taken to hold when
    // F <= k - 1 has no real solution (F has integer coefficients). A two-valued
    // atom that is one factor of a product is a case split.
    // The rules only serve to refute a negated congruence: N is not a multiple
    // of n, so N >= 1 or N <= -1; when both have no solution there is no model.
    struct UqProduct
    {
        Poly P, L, M;
    };
    std::size_t products_queries = 0, products_learned = 0, products_nodes = 0;
    bool products_refuted = false;
    std::size_t products_seen = static_cast<std::size_t>(-1);
    double products_deadline = 0;
    double products_used = 0;

    static bool uq_is_linear(const Poly &p)
    {
        for (const auto &[mono, coeff] : p)
            if (mono.size() > 1)
                return false;
        return true;
    }

    // target += factor * other
    static void uq_add(Poly &target, const Poly &other, const mpz_class &factor)
    {
        if (factor == 0)
            return;
        for (const auto &[mono, coeff] : other)
        {
            const auto it = target.find(mono);
            if (it == target.end())
            {
                target.emplace(mono, coeff * factor);
                continue;
            }
            it->second += coeff * factor;
            if (it->second == 0)
                target.erase(it);
        }
    }

    static Poly uq_shift(const Poly &p, const mpz_class &k)
    {
        Poly r = p;
        uq_add(r, poly_const(1), k);
        return r;
    }

    static Poly uq_fix(const Poly &p, const std::map<int, mpz_class> &fixed)
    {
        if (fixed.empty())
            return p;
        Poly r;
        for (const auto &[mono, coeff] : p)
        {
            mpz_class c = coeff;
            Mono m;
            for (int v : mono)
            {
                const auto it = fixed.find(v);
                if (it == fixed.end())
                    m.push_back(v);
                else
                    c *= it->second;
            }
            if (c == 0)
                continue;
            const auto it = r.find(m);
            if (it == r.end())
                r.emplace(std::move(m), std::move(c));
            else
            {
                it->second += c;
                if (it->second == 0)
                    r.erase(it);
            }
        }
        return r;
    }

    // The ways to write q = 0 (q of degree 2) as P * L = M. The degree-2 part
    // must be P0 * L0 with P0, L0 linear forms without constant over disjoint
    // sets of atoms (every pair of atoms occurs, with coefficient
    // alpha_u * beta_v). With q = P0*L0 + lin:
    //   (P0 + cP) * (L0 + cL) = cL*P0 + cP*L0 + cP*cL - lin
    // for any integers cP, cL; tried are (0, 0), (0, c) with lin = c*P0 + (a
    // rest without the atoms of P0), and (c, 0) the same way for L0.
    static void uq_factor(const Poly &q, std::vector<UqProduct> &out)
    {
        Poly lin;
        std::map<std::pair<int, int>, mpz_class> quad;
        std::map<int, std::vector<int>> adj;
        for (const auto &[mono, coeff] : q)
        {
            if (mono.size() <= 1)
            {
                lin.emplace(mono, coeff);
                continue;
            }
            if (mono.size() != 2 || mono[0] == mono[1])
                return;
            quad.emplace(std::make_pair(mono[0], mono[1]), coeff);
            adj[mono[0]].push_back(mono[1]);
            adj[mono[1]].push_back(mono[0]);
        }
        if (quad.empty())
            return;
        std::map<int, int> side;
        std::vector<int> todo{adj.begin()->first};
        side[todo[0]] = 0;
        while (!todo.empty())
        {
            const int a = todo.back();
            todo.pop_back();
            for (int b : adj[a])
            {
                const auto it = side.find(b);
                if (it == side.end())
                {
                    side[b] = 1 - side[a];
                    todo.push_back(b);
                }
                else if (it->second == side[a])
                    return;
            }
        }
        if (side.size() != adj.size())
            return; // more than one product
        std::vector<int> U, V;
        for (const auto &[a, s] : side)
            (s == 0 ? U : V).push_back(a);
        if (quad.size() != U.size() * V.size())
            return;
        const auto h = [&](int u, int v) -> mpz_class
        {
            const auto it = quad.find(std::make_pair(std::min(u, v), std::max(u, v)));
            return it == quad.end() ? mpz_class(0) : it->second;
        };
        std::vector<mpz_class> beta;
        mpz_class g = 0;
        for (int v : V)
        {
            beta.push_back(h(U[0], v));
            if (beta.back() == 0)
                return;
            mpz_gcd(g.get_mpz_t(), g.get_mpz_t(), beta.back().get_mpz_t());
        }
        for (mpz_class &b : beta)
            mpz_divexact(b.get_mpz_t(), b.get_mpz_t(), g.get_mpz_t());
        Poly P0, L0;
        for (int u : U)
        {
            const mpz_class first = h(u, V[0]);
            if (first == 0 || !mpz_divisible_p(first.get_mpz_t(), beta[0].get_mpz_t()))
                return;
            mpz_class k;
            mpz_divexact(k.get_mpz_t(), first.get_mpz_t(), beta[0].get_mpz_t());
            for (std::size_t j = 0; j < V.size(); ++j)
                if (h(u, V[j]) != k * beta[j])
                    return;
            P0.emplace(Mono{u}, k);
        }
        for (std::size_t j = 0; j < V.size(); ++j)
            L0.emplace(Mono{V[j]}, beta[j]);
        const auto ratio = [&](const Poly &form) -> std::optional<mpz_class>
        {
            std::optional<mpz_class> r;
            for (const auto &[mono, k] : form)
            {
                const auto it = lin.find(mono);
                const mpz_class c = it == lin.end() ? mpz_class(0) : it->second;
                if (!mpz_divisible_p(c.get_mpz_t(), k.get_mpz_t()))
                    return std::nullopt;
                mpz_class x;
                mpz_divexact(x.get_mpz_t(), c.get_mpz_t(), k.get_mpz_t());
                if (r && *r != x)
                    return std::nullopt;
                r = x;
            }
            return r;
        };
        std::vector<std::pair<mpz_class, mpz_class>> shifts;
        shifts.emplace_back(0, 0);
        if (const std::optional<mpz_class> r = ratio(P0); r && *r != 0)
            shifts.emplace_back(0, *r);
        if (const std::optional<mpz_class> r = ratio(L0); r && *r != 0)
            shifts.emplace_back(*r, 0);
        for (const auto &[cP, cL] : shifts)
        {
            UqProduct t;
            t.P = uq_shift(P0, cP);
            t.L = uq_shift(L0, cL);
            uq_add(t.M, P0, cL);
            uq_add(t.M, L0, cP);
            uq_add(t.M, poly_const(1), cP * cL);
            uq_add(t.M, lin, -1);
            out.push_back(std::move(t));
        }
    }

    struct UqLp
    {
        z3::context c; // its own: nothing is added to the context of the solver
        z3::solver s;
        std::map<int, z3::expr> var;
        std::size_t &queries;
        explicit UqLp(std::size_t &q) : s(c, "QF_LRA"), queries(q)
        {
            z3::params p(c);
            p.set("timeout", 2000u);
            s.set(p);
        }
        z3::expr atom(int v)
        {
            auto it = var.find(v);
            if (it == var.end())
                it = var.emplace(v, c.real_const(("uq!lp!" + std::to_string(v)).c_str())).first;
            return it->second;
        }
        z3::expr term(const Poly &lin)
        {
            z3::expr e = c.real_val(0);
            for (const auto &[mono, coeff] : lin)
            {
                const z3::expr k = c.real_val(coeff.get_str().c_str());
                e = mono.empty() ? e + k : e + k * atom(mono[0]);
            }
            return e;
        }
        void add(const Poly &lin, int op) // lin >= 0 (1), lin <= 0 (-1), lin = 0 (0)
        {
            const z3::expr e = term(lin);
            s.add(op > 0 ? e >= 0 : op < 0 ? e <= 0 : e == 0);
        }
        bool feasible() // false: the constraints have no real solution
        {
            ++queries;
            return s.check() != z3::unsat;
        }
        bool feasible_with(const Poly &lin, int op)
        {
            s.push();
            add(lin, op);
            const bool r = feasible();
            s.pop();
            return r;
        }
    };

    // true: the facts, with the atoms of `fixed` at their values and the
    // inequalities `assumed` (form >= 0 for 1, form <= 0 for -1), have no
    // integer solution within the bounds.
    bool uq_products_refute(const std::vector<Poly> &facts, std::map<int, mpz_class> &fixed,
                            const std::vector<std::pair<Poly, int>> &assumed, int depth)
    {
        std::vector<Poly> lin_facts;
        std::vector<UqProduct> triples;
        for (const Poly &q : facts)
        {
            const Poly s = uq_fix(q, fixed);
            if (s.empty())
                continue;
            if (poly_constant(s))
                return true; // a non-zero constant is 0
            if (uq_is_linear(s))
            {
                lin_facts.push_back(s);
                continue;
            }
            std::vector<UqProduct> ways;
            uq_factor(s, ways);
            for (UqProduct &t : ways)
            {
                triples.push_back({t.L, t.P, t.M});
                triples.push_back(std::move(t));
            }
        }
        UqLp lp(products_queries);
        std::set<int> atoms;
        const auto note = [&](const Poly &p)
        {
            for (const auto &[mono, coeff] : p)
                atoms.insert(mono.begin(), mono.end());
        };
        std::vector<std::pair<Poly, int>> given;
        for (const auto &[form, op] : assumed)
            given.emplace_back(uq_fix(form, fixed), op);
        for (const Poly &p : lin_facts)
            note(p);
        for (const UqProduct &t : triples)
        {
            note(t.P);
            note(t.L);
            note(t.M);
        }
        for (const auto &[form, op] : given)
            note(form);
        for (int v : atoms)
        {
            Poly lo = poly_atom(v), hi = poly_atom(v);
            uq_add(lo, poly_const(1), -bounds[v].lo);
            uq_add(hi, poly_const(1), -bounds[v].hi);
            lp.add(lo, 1);
            lp.add(hi, -1);
        }
        for (const Poly &p : lin_facts)
            lp.add(p, 0);
        for (const auto &[form, op] : given)
            lp.add(form, op);
        if (!lp.feasible())
            return true;
        // form >= k / form <= k in every integer solution
        const auto ge = [&](const Poly &form, long k) { return !lp.feasible_with(uq_shift(form, -(k - 1)), -1); };
        const auto le = [&](const Poly &form, long k) { return !lp.feasible_with(uq_shift(form, -(k + 1)), 1); };
        const auto learn = [&](const Poly &form, int op, long k)
        {
            if (op > 0 ? ge(form, k) : le(form, k))
                return false;
            lp.add(uq_shift(form, -k), op);
            ++products_learned;
            return true;
        };
        for (bool changed = true; changed;)
        {
            changed = false;
            for (const UqProduct &t : triples)
            {
                if (elapsed() > products_deadline)
                    return false;
                for (int sign = 1; sign >= -1; sign -= 2)
                {
                    Poly L, M; // P * L = M with the sign for which L >= 1
                    uq_add(L, t.L, sign);
                    uq_add(M, t.M, sign);
                    if (!ge(L, 1))
                        continue;
                    Poly diff = M, sum = M;
                    uq_add(diff, L, -1);
                    uq_add(sum, L, 1);
                    if (le(diff, -1))
                        changed |= learn(t.P, -1, 0);
                    if (ge(sum, 1))
                        changed |= learn(t.P, 1, 0);
                    if (ge(M, 1))
                        changed |= learn(t.P, 1, 1);
                    if (le(M, -1))
                        changed |= learn(t.P, -1, -1);
                    if (ge(M, 0))
                        changed |= learn(t.P, 1, 0);
                    if (le(M, 0))
                        changed |= learn(t.P, -1, 0);
                    if (ge(t.P, 1))
                        changed |= learn(diff, 1, 0);
                    if (le(t.P, -1))
                        changed |= learn(sum, -1, 0);
                    if (ge(t.P, 0))
                        changed |= learn(M, 1, 0);
                    if (le(t.P, 0))
                        changed |= learn(M, -1, 0);
                }
                if (ge(t.P, 0) && le(t.P, 0))
                {
                    changed |= learn(t.M, 1, 0);
                    changed |= learn(t.M, -1, 0);
                }
                if (changed && !lp.feasible())
                    return true;
            }
        }
        // a case split on a two-valued atom that is a factor
        if (depth >= 6 || products_nodes >= 200)
            return false;
        int g = -1;
        for (const UqProduct &t : triples)
        {
            int atom = -1;
            std::size_t count = 0;
            for (const auto &[mono, coeff] : t.P)
                if (!mono.empty())
                {
                    ++count;
                    atom = mono[0];
                }
            if (count == 1 && bounds[atom].hi - bounds[atom].lo == 1)
            {
                g = atom;
                break;
            }
        }
        if (g < 0)
            return false;
        for (int k = 0; k < 2; ++k)
        {
            ++products_nodes;
            fixed[g] = k == 0 ? bounds[g].lo : bounds[g].hi;
            const bool closed = uq_products_refute(facts, fixed, assumed, depth + 1);
            fixed.erase(g);
            if (!closed)
                return false;
        }
        return true;
    }

    void uq_products()
    {
        if (negated.empty() || eqs.size() == products_seen)
            return;
        products_seen = eqs.size();
        const double t0 = elapsed();
        products_deadline = std::min(limit_s, t0 + opt.uniq_products_seconds);
        uq_classes();
        std::vector<Poly> facts;
        std::unordered_set<std::string> seen;
        bool any_product = false;
        for (const Fact &f : eqs)
        {
            Poly q = uq_primitive(uq_rewrite(f.poly));
            if (q.empty())
                continue;
            if (poly_constant(q))
            {
                contradiction = true; // a non-zero constant is 0
                return;
            }
            bool usable = true;
            std::size_t degree = 0;
            for (const auto &[mono, coeff] : q)
            {
                degree = std::max(degree, mono.size());
                for (int v : mono)
                    usable = usable && bounded[v];
                if (mono.size() == 2 && mono[0] == mono[1])
                    usable = false;
            }
            if (!usable || degree > 2 || !seen.insert(normal_key(q)).second)
                continue;
            if (degree == 2)
            {
                std::vector<UqProduct> ways;
                uq_factor(q, ways);
                if (ways.empty())
                    continue; // not a product: not used
                any_product = true;
            }
            facts.push_back(std::move(q));
        }
        if (any_product)
            for (const ModFact &m : negated)
            {
                const Poly N = reduce_mod(uq_rewrite(m.fact.poly), m.n);
                bool usable = !N.empty() && uq_is_linear(N);
                for (const auto &[mono, coeff] : N)
                    for (int v : mono)
                        usable = usable && bounded[v];
                if (!usable)
                    continue;
                // N is not a multiple of n in any model: N >= 1 or N <= -1
                std::map<int, mpz_class> fixed;
                const std::vector<std::pair<Poly, int>> up{{uq_shift(N, -1), 1}};
                const std::vector<std::pair<Poly, int>> down{{uq_shift(N, 1), -1}};
                if (uq_products_refute(facts, fixed, up, 0) && uq_products_refute(facts, fixed, down, 0))
                {
                    products_refuted = true;
                    ++stats.refuted_negated;
                    contradiction = true;
                    LOG_DEBUG(log, "rangelift",
                              "products: negated congruence refuted mod " + m.n.get_str() + ": " +
                                  poly_string(m.fact.poly));
                    break;
                }
                if (elapsed() > products_deadline)
                    break;
            }
        products_used += elapsed() - t0;
    }

    // lift_static() without the pair reduction, which looks at every new
    // integer fact for every congruence: it runs once per round, not after
    // every pass of the stage.
    bool uq_static(std::vector<std::size_t> &pending, std::unordered_set<std::string> &known)
    {
        bool fresh = false;
        for (int pass = 0; pass < 1000 && !contradiction; ++pass)
        {
            bool now = false;
            std::vector<std::size_t> still;
            for (std::size_t i : pending)
            {
                const ModFact &m = mods[i];
                root_bound(reduce_mod(m.fact.poly, m.n), m.n);
                if (inside_mod(m.fact.poly, m.n))
                    now |= add("static", m.n, m.fact.poly, known);
                else
                    still.push_back(i);
            }
            pending = std::move(still);
            if (!now)
                break;
            fresh = true;
            tighten();
        }
        return fresh;
    }

    // The stage, run after the static lifting of a round: radix split, then
    // elimination, then (only when both gave nothing, and not inside a case of
    // a case split) the small Groebner blocks; after every pass that found a
    // fact, the bounds are propagated, the congruences are tried again and the
    // negated congruences are tested.
    bool uq_stage(std::vector<std::size_t> &pending, const std::vector<mpz_class> &mod_moduli,
                  std::unordered_set<std::string> &known, bool top)
    {
        bool any = false;
        const auto since = [](clk::time_point t0)
        { return std::chrono::duration<double>(clk::now() - t0).count(); };
        for (int pass = 0; pass < 1000 && !contradiction && !over_budget(); ++pass)
        {
            ++stats.uniq_rounds;
            const std::size_t before = lifted.size();
            auto t0 = clk::now();
            uq_classes();
            bool fresh = false;
            if (opt.uniq_or_domains && uq_or_domains() && !contradiction)
            {
                // new bounds: propagate them, try the congruences again
                tighten();
                uq_static(pending, known);
                fix_atoms(known);
                uq_classes();
                fresh = true;
            }
            fresh |= !contradiction && opt.uniq_radix && uq_radix(known);
            const double radix_s = since(t0);
            t0 = clk::now();
            if (!fresh && !contradiction && opt.uniq_linear)
                for (const mpz_class &n : mod_moduli)
                {
                    fresh |= uq_linear(n, pending, known);
                    if (contradiction)
                        break;
                }
            if (!fresh && !contradiction && opt.uniq_defs && top)
                for (const mpz_class &n : mod_moduli)
                {
                    fresh |= uq_definitions(n, pending, known);
                    if (contradiction)
                        break;
                }
            if (!fresh && !contradiction && opt.uniq_products && top)
                uq_products();
            const double linear_s = since(t0);
            t0 = clk::now();
            if (!fresh && !contradiction && opt.uniq_small_gb && top)
                for (const mpz_class &n : mod_moduli)
                {
                    fresh |= uq_small_gb(n, pending, known);
                    if (contradiction)
                        break;
                }
            const double gb_s = since(t0);
            t0 = clk::now();
            if (fresh && !contradiction)
            {
                any = true;
                tighten();
                uq_static(pending, known);
                fix_atoms(known);
            }
            const double static_s = since(t0);
            t0 = clk::now();
            if (fresh && !contradiction)
                refute_negated();
            LOG_DEBUG(log, "rangelift",
                      "uniq pass " + std::to_string(pass) + ": " + std::to_string(lifted.size() - before) +
                          " fact(s); radix " + std::to_string(radix_s) + " s, elimination " +
                          std::to_string(linear_s) + " s, small blocks " + std::to_string(gb_s) +
                          " s, bounds and static lifting " + std::to_string(static_s) + " s, refutation " +
                          std::to_string(since(t0)) + " s" + (contradiction ? "; contradiction" : ""));
            if (!fresh || contradiction)
                break;
        }
        return any;
    }

    // ---- case split on a disjunction over several atoms ----------------------------
    // (--range-lift-or-split) A top-level disjunction of congruences (the ones
    // collected for --range-lift-or-domains). On the current state each part is
    // rewritten; a part that is a non-zero constant cannot hold and is left
    // out. The disjunction is used when every other part is c*x + d = 0 (mod n)
    // in one atom x with c invertible and exactly one value of that class
    // within the bounds of x, and the parts are about at least two atoms
    // (x = 0 or y = 0: how x*y = 0 is written). Every model satisfies one part,
    // so when the stage finds a contradiction with x fixed to its value for
    // every part, the facts have no model. A case that stays open is split on
    // the next such disjunction.
    struct UqOrCase
    {
        int atom;
        mpz_class value;
    };
    std::size_t or_split_cases = 0;
    int or_split_result = 0; // 1: every case closed

    // false: the disjunction is not of this form on the current state (or one
    // of its parts holds already). With true and no case: no part can hold.
    bool uq_or_cases(const std::vector<std::pair<Poly, mpz_class>> &disj, std::vector<UqOrCase> &out)
    {
        out.clear();
        std::set<int> atoms;
        for (const auto &[poly, n] : disj)
        {
            const Poly r = reduce_mod(uq_rewrite(poly), n);
            if (r.empty())
                return false; // holds already
            if (poly_constant(r))
                continue; // cannot hold
            int a = -1;
            mpz_class c1 = 0, c0 = 0;
            for (const auto &[mono, coeff] : r)
            {
                if (mono.empty())
                    c0 = coeff;
                else if (mono.size() == 1 && a < 0)
                {
                    a = mono[0];
                    c1 = coeff;
                }
                else
                    return false;
            }
            mpz_class inv;
            if (a < 0 || !bounded[a] || mpz_invert(inv.get_mpz_t(), c1.get_mpz_t(), n.get_mpz_t()) == 0)
                return false;
            atoms.insert(a);
            const mpz_class residue = mod_of(-c0 * inv, n);
            const mpz_class first = bounds[a].lo + mod_of(residue - bounds[a].lo, n);
            if (first > bounds[a].hi)
                continue; // no value of the class within the bounds
            if (first + n <= bounds[a].hi)
                return false; // more than one value
            out.push_back({a, first});
        }
        // (the parts in one atom only are the domain of that atom: uq_or_domains)
        return out.empty() || atoms.size() >= 2;
    }

    // true: every model of the current state is excluded.
    bool uq_or_split(std::vector<std::size_t> &pending, const std::vector<mpz_class> &mod_moduli,
                     std::unordered_set<std::string> &known, int depth)
    {
        if (over_budget())
            return false;
        uq_classes();
        std::vector<UqOrCase> cases;
        bool found = false;
        for (const std::vector<std::pair<Poly, mpz_class>> &disj : uq_or_mods)
            if (uq_or_cases(disj, cases))
            {
                found = true;
                break;
            }
        if (!found || depth >= 6)
        {
            LOG_DEBUG(log, "rangelift",
                      "or split, depth " + std::to_string(depth) +
                          (found ? ": too deep" : ": no disjunction left to split on"));
            return false;
        }
        for (const UqOrCase &c : cases)
        {
            if (or_split_cases >= 64 || over_budget())
                return false;
            ++or_split_cases;
            SavedState saved = save_state();
            std::unordered_set<std::string> case_known = known;
            std::vector<std::size_t> case_pending = pending;
            Poly assume = poly_atom(c.atom);
            add_scaled(assume, poly_const(c.value), -1);
            eqs.push_back(make_fact(assume));
            case_known.insert(normal_key(assume));
            bounds[c.atom] = Interval{c.value, c.value};
            products_seen = static_cast<std::size_t>(-1);
            tighten();
            if (!contradiction)
                uq_static(case_pending, case_known);
            if (!contradiction)
                fix_atoms(case_known);
            if (!contradiction)
                refute_negated();
            if (!contradiction)
                uq_stage(case_pending, mod_moduli, case_known, true);
            const bool closed = contradiction || uq_or_split(case_pending, mod_moduli, case_known, depth + 1);
            LOG_DEBUG(log, "rangelift",
                      "or split, depth " + std::to_string(depth) + ": " + atom_text[c.atom] + " = " +
                          c.value.get_str() + (closed ? ": no model" : ": open"));
            restore_state(saved);
            uq_classes(); // (the classes of the case are not those of this state)
            products_seen = static_cast<std::size_t>(-1);
            if (!closed)
                return false;
        }
        return true;
    }

    // ---- the search and the case analysis in a child process -----------------------
    // uq_guess() and uq_enumerate() build terms in the z3 context (every
    // assertion written out over the integers, and its copies with values
    // substituted). Terms built here change what the solver does with the same
    // assertions afterwards, so a probe that decides nothing would no longer be
    // without effect. Both therefore run in a forked child. The parent reads
    // the outcome and the counters from a pipe; for a model it reads the values
    // of the atoms and checks them itself with uq_check() - only then does the
    // parent build terms, and then the assertions are replaced by the model.
    std::vector<mpz_class> found_val;
    std::vector<char> found_assigned;

    // The conditions of uq_system() that need no new term.
    bool uq_system_possible()
    {
        if (mods.empty() || uq_native_state < 0)
            return false;
        const mpz_class &p = mods[0].n;
        for (const ModFact &m : mods)
            if (m.n != p)
                return false;
        for (const ModFact &m : negated)
            if (m.n != p)
                return false;
        if (p < 2 || !is_prime(p))
            return false;
        for (std::size_t v = 0; v < atom_term.size(); ++v)
            if (!bounded[v] || bounds[v].lo < 0 || bounds[v].hi >= p || !is_uninterpreted_const(atom_term[v]) ||
                !atom_term[v].get_sort().is_int())
                return false;
        return true;
    }

    // enumerate: uq_enumerate(seconds); otherwise uq_guess(seconds, 0, small_field_only).
    // 1: a model (model_found and model_values are set); -1: no model exists; 0: no result.
    int uq_search_child(bool enumerate, double seconds, bool small_field_only)
    {
        if (model_found || contradiction || seconds <= 0 || !uq_system_possible())
            return 0;
        if (small_field_only && mpz_sizeinbase(mods[0].n.get_mpz_t(), 2) > opt.uniq_guess_long_bits)
            return 0;
        int fd[2];
        if (::pipe(fd) != 0)
            return 0;
        const pid_t pid = ::fork();
        if (pid < 0)
        {
            ::close(fd[0]);
            ::close(fd[1]);
            return 0;
        }
        if (pid == 0)
        {
            ::close(fd[0]);
            ::prctl(PR_SET_PDEATHSIG, SIGKILL);
            int r = 0;
            try
            {
                r = enumerate ? uq_enumerate(seconds) : (uq_guess(seconds, 0, small_field_only) ? 1 : 0);
            }
            catch (...)
            {
                r = 0;
            }
            std::ostringstream out;
            out.precision(17);
            out << r << ' ' << guess_attempts << ' ' << guess_checked << ' ' << enum_nodes << ' ' << enum_leaves << ' '
                << guess_used << ' ' << enum_used << ' ' << uq_native_state << '\n';
            if (r == 1 && found_assigned.size() == atom_term.size())
                for (std::size_t v = 0; v < found_assigned.size(); ++v)
                    if (found_assigned[v])
                        out << v << ' ' << found_val[v].get_str() << '\n';
            out << "end\n";
            const std::string text = out.str();
            std::size_t done = 0;
            while (done < text.size())
            {
                const ssize_t n = ::write(fd[1], text.data() + done, text.size() - done);
                if (n > 0)
                    done += static_cast<std::size_t>(n);
                else if (errno != EINTR)
                    break;
            }
            ::close(fd[1]);
            ::_exit(0);
        }
        ::close(fd[1]);
        std::string text;
        const auto deadline = clk::now() + std::chrono::duration<double>(seconds + 20.0);
        bool timed_out = false;
        for (;;)
        {
            const long long left =
                std::chrono::duration_cast<std::chrono::milliseconds>(deadline - clk::now()).count();
            if (left <= 0)
            {
                timed_out = true;
                break;
            }
            struct pollfd pfd = {fd[0], POLLIN, 0};
            const int rc = ::poll(&pfd, 1, static_cast<int>(std::min<long long>(left, 1000)));
            if (rc < 0 && errno != EINTR)
                break;
            if (rc <= 0)
                continue;
            char buf[65536];
            const ssize_t n = ::read(fd[0], buf, sizeof buf);
            if (n > 0)
                text.append(buf, static_cast<std::size_t>(n));
            else if (n == 0 || errno != EINTR)
                break;
        }
        ::close(fd[0]);
        if (timed_out)
            ::kill(pid, SIGKILL);
        int status = 0;
        while (::waitpid(pid, &status, 0) < 0 && errno == EINTR)
        {
        }
        // complete only with the last line "end"
        if (text.size() < 4 || text.compare(text.size() - 4, 4, "end\n") != 0)
            return 0;
        std::istringstream in(text);
        int r = 0, native_state = 0;
        std::size_t attempts = 0, checked = 0, nodes = 0, leaves = 0;
        double g_used = 0, e_used = 0;
        if (!(in >> r >> attempts >> checked >> nodes >> leaves >> g_used >> e_used >> native_state))
            return 0;
        guess_attempts = attempts;
        guess_checked = checked;
        enum_nodes = nodes;
        enum_leaves = leaves;
        guess_used = g_used;
        enum_used = e_used;
        if (native_state < 0)
            uq_native_state = -1; // the assertions cannot be written out: no further attempt
        if (enumerate)
            enum_result = r == 1 ? 0 : r; // (a model counts once the parent has checked it)
        if (r == -1 && enumerate)
            return -1;
        if (r != 1)
            return 0;
        std::vector<mpz_class> val(atom_term.size());
        std::vector<char> assigned(atom_term.size(), 0);
        std::string token;
        while (in >> token && token != "end")
        {
            std::string value;
            if (!(in >> value))
                return 0;
            const std::size_t v = std::stoul(token);
            if (v >= val.size() || val[v].set_str(value, 10) != 0)
                return 0;
            assigned[v] = 1;
        }
        // The parent's own check of the reported values (terms are built from here on).
        UqSystem S;
        if (!uq_system(S) || uq_check(val, &assigned) != 1)
            return 0;
        model_found = true;
        if (enumerate)
            enum_result = 1;
        return 1;
    }

    // --range-lift-uniq-refute-only: the stage on a copy of the state, like a
    // case of a case split. true: a contradiction, which is kept (the input
    // has no model). false: the facts, bounds and counters are those from
    // before the call, so what follows is the derivation of a run without the
    // stage; only the counters of the stage and of its Singular runs stay, and
    // the time spent is added to the limit of the derivation.
    bool uq_probe(const std::vector<std::size_t> &pending, const std::vector<mpz_class> &mod_moduli,
                  const std::unordered_set<std::string> &known)
    {
        SavedState saved = save_state();
        std::unordered_set<std::string> probe_known = known;
        std::vector<std::size_t> probe_pending = pending;
        const bool saved_bounds_changed = bounds_changed;
        const double saved_used = exact_work_used, saved_free = exact_work_free;
        const bool saved_exhausted = exact_work_exhausted;
        const double saved_limit = limit_s;
        const double t0 = elapsed();
        limit_s = std::min(limit_s, t0 + opt.uniq_probe_seconds);
        if (opt.uniq_guess)
        {
            // a short search first: most models are found within a few attempts
            uq_classes();
            if (opt.uniq_or_domains && uq_or_domains() && !contradiction)
                tighten();
            if (!contradiction && uq_search_child(false, std::min(0.25, opt.uniq_guess_seconds), false) == 1)
            {
                limit_s = saved_limit;
                return false; // model_found is set
            }
        }
        if (!contradiction)
            refute_negated();
        if (!contradiction)
            uq_stage(probe_pending, mod_moduli, probe_known, true);
        if (!contradiction && opt.uniq_or_split && uq_or_split(probe_pending, mod_moduli, probe_known, 0))
        {
            or_split_result = 1;
            contradiction = true; // every case of the disjunctions is closed
        }
        if (opt.uniq_enum && !contradiction)
        {
            // the case analysis over values, with the bounds and facts the stage
            // found: it stops by itself after 22 splits on a path, and has its
            // own time limit
            limit_s = saved_limit + (elapsed() - t0);
            const int r = uq_search_child(true, opt.uniq_enum_seconds, false);
            if (r > 0)
            {
                limit_s = saved_limit;
                return false; // model_found is set
            }
            if (r < 0)
                contradiction = true; // every case is closed: no model
        }
        if (contradiction)
        {
            limit_s = saved_limit;
            return true;
        }
        if (opt.uniq_guess)
        {
            // the longer search, with the bounds the stage found (its own
            // time limit); only in a small field
            limit_s = saved_limit + (elapsed() - t0);
            if (uq_search_child(false, opt.uniq_guess_seconds, true) == 1)
                return false;
        }
        const Stats probe = stats;
        restore_state(saved);
        bounds_changed = saved_bounds_changed;
        exact_work_used = saved_used;
        exact_work_free = saved_free;
        exact_work_exhausted = saved_exhausted;
        stats.uniq_linear_facts = probe.uniq_linear_facts;
        stats.uniq_radix_facts = probe.uniq_radix_facts;
        stats.uniq_gb_facts = probe.uniq_gb_facts;
        stats.uniq_gb_blocks = probe.uniq_gb_blocks;
        stats.uniq_rounds = probe.uniq_rounds;
        stats.singular_runs = probe.singular_runs;
        stats.singular_timeouts = probe.singular_timeouts;
        stats.singular_failures = probe.singular_failures;
        limit_s = saved_limit + (elapsed() - t0);
        LOG_DEBUG(log, "rangelift",
                  "uniq probe: no contradiction in " + std::to_string(elapsed() - t0) +
                      " s; its facts are dropped");
        return false;
    }

    // top: the derivation itself, not a case of a case split
    void run_rounds(std::size_t rounds, std::vector<std::size_t> &pending,
                    const std::vector<mpz_class> &moduli, const std::vector<mpz_class> &mod_moduli,
                    std::unordered_set<std::string> &known, bool top)
    {
        for (std::size_t round = 0; round < rounds && !contradiction; ++round)
        {
            ++stats.rounds;
            bounds_changed = false;
            tighten();
            bool fresh = lift_static(pending, known);
            if (fresh)
                tighten();
            fresh |= fix_atoms(known);
            if (uq_enabled() && !contradiction)
            {
                if (!opt.uniq_refute_only)
                {
                    fresh |= uq_stage(pending, mod_moduli, known, top);
                    if (top && round == 0 && opt.uniq_or_split && !contradiction &&
                        uq_or_split(pending, mod_moduli, known, 0))
                    {
                        or_split_result = 1;
                        contradiction = true;
                    }
                    if (top && round == 0 && opt.uniq_guess && !contradiction &&
                        uq_search_child(false, std::min(0.25, opt.uniq_guess_seconds), false) != 1)
                        uq_search_child(false, opt.uniq_guess_seconds, true);
                    if (top && round == 0 && opt.uniq_enum && !contradiction && !model_found &&
                        uq_search_child(true, opt.uniq_enum_seconds, false) < 0)
                        contradiction = true;
                }
                else if (top && round == 0)
                    uq_probe(pending, mod_moduli, known);
                if (contradiction || model_found)
                    break;
            }
            // The first round: probes and the refutation of the property
            // before the Groebner bases (which may use up the budget on large
            // inputs). A second probe sees a disjunct the first one turned
            // into an inequality.
            if (round == 0)
            {
                for (int k = 0; k < 2 && !contradiction && (k == 0 || lp_decisive) && lp_tighten(true); ++k)
                {
                    tighten();
                    fresh |= lift_static(pending, known);
                    fresh |= fix_atoms(known);
                }
                refute_negated();
                if (contradiction)
                    break;
            }
            fresh |= gb_round(moduli, mod_moduli, known);
            if (contradiction && early_refute())
                break;
            fresh |= bounds_changed;
            // Bounds from the linear relaxation may unlock more static
            // lifting: cheap probes after every round (large inputs may not
            // reach a fixpoint within the budget), the optimization at the
            // fixpoint.
            if (lp_tighten(true))
            {
                tighten();
                fresh |= lift_static(pending, known);
                fresh |= fix_atoms(known);
            }
            if (!fresh && lp_tighten())
            {
                tighten();
                fresh |= lift_static(pending, known);
                fresh |= fix_atoms(known);
            }
            if (!fresh)
                break;
            if (round + 1 == rounds && lp_tighten())
            {
                // the rounds are used up: still let the linear relaxation fix atoms
                tighten();
                lift_static(pending, known);
                fix_atoms(known);
            }
        }
    }

    // ---- negated congruences ----------------------------------------------

    // A top-level (not (A = B mod n)) contradicts the facts when A - B
    // reduces to 0 modulo n by the linear equations and the congruences
    // modulo multiples of n: then A = B (mod n) in every model. Sparse
    // Gaussian elimination over Z/n with unit pivots, the column with the
    // fewest entries first (little fill-in on carry chains).
    void refute_negated()
    {
        for (const ModFact &m : negated)
        {
            // (bounded work, and decisive: also past the budget)
            if (contradiction)
                return;
            const auto t0 = clk::now();
            const bool implied = reduces_to_zero(m.fact.poly, m.n) ||
                                 (opt.uniq_alias && uq_zero(m.fact.poly, m.n));
            LOG_DEBUG(log, "rangelift",
                      std::string("negated congruence mod ") + m.n.get_str() +
                          (implied ? ": refuted" : ": not refuted") + " in " +
                          std::to_string(std::chrono::duration<double>(clk::now() - t0).count()) + " s");
            if (implied)
            {
                ++stats.refuted_negated;
                contradiction = true;
                LOG_DEBUG(log, "rangelift",
                          "negated congruence refuted mod " + m.n.get_str() + ": " +
                              poly_string(m.fact.poly));
            }
        }
    }

    // extra: more integer equations (linear ones are used)
    bool reduces_to_zero(const Poly &target, const mpz_class &n,
                         const std::vector<Poly> *extra = nullptr)
    {
        using Row = std::map<int, mpz_class>; // atom (-1: the constant) -> coefficient in [1, n)
        const auto to_row = [&](const Poly &p, Row &r)
        {
            for (const auto &[mono, coeff] : p)
            {
                if (mono.size() > 1)
                    return false;
                mpz_class c;
                mpz_fdiv_r(c.get_mpz_t(), coeff.get_mpz_t(), n.get_mpz_t());
                if (c != 0)
                    r[mono.empty() ? -1 : mono[0]] = std::move(c);
            }
            return true;
        };
        std::vector<Row> rows;
        for (const std::deque<Fact> *list : {&aux_eqs})
            for (const Fact &f : *list)
                if (Row r; to_row(f.poly, r) && !r.empty())
                    rows.push_back(std::move(r));
        for (const Fact &f : eqs)
            if (Row r; to_row(f.poly, r) && !r.empty())
                rows.push_back(std::move(r));
        if (extra)
            for (const Poly &p : *extra)
                if (Row r; to_row(p, r) && !r.empty())
                    rows.push_back(std::move(r));
        for (const ModFact &m : mods)
            if (mpz_divisible_p(m.n.get_mpz_t(), n.get_mpz_t()))
                if (Row r; to_row(m.fact.poly, r) && !r.empty())
                    rows.push_back(std::move(r));
        std::vector<std::set<std::size_t>> col(atom_term.size());
        for (std::size_t k = 0; k < rows.size(); ++k)
            for (const auto &[v, c] : rows[k])
                if (v >= 0)
                    col[v].insert(k);
        using Entry = std::pair<std::size_t, int>; // column count, atom
        std::priority_queue<Entry, std::vector<Entry>, std::greater<Entry>> queue;
        for (std::size_t v = 0; v < col.size(); ++v)
            if (!col[v].empty())
                queue.push({col[v].size(), static_cast<int>(v)});
        std::vector<std::pair<int, std::size_t>> basis; // pivot atom, row
        std::vector<char> pivoted(atom_term.size(), 0);
        std::size_t work = 0;
        constexpr std::size_t max_work = 20000000;
        while (!queue.empty())
        {
            const auto [count, v] = queue.top();
            queue.pop();
            if (pivoted[v] || col[v].empty())
                continue;
            if (col[v].size() != count)
            {
                queue.push({col[v].size(), v});
                continue;
            }
            std::size_t best = rows.size();
            for (std::size_t k : col[v])
            {
                mpz_class g;
                mpz_gcd(g.get_mpz_t(), rows[k].at(v).get_mpz_t(), n.get_mpz_t());
                if (g == 1 && (best == rows.size() || rows[k].size() < rows[best].size()))
                    best = k;
            }
            if (best == rows.size())
                continue; // no unit coefficient: not a pivot
            mpz_class inv;
            mpz_invert(inv.get_mpz_t(), rows[best].at(v).get_mpz_t(), n.get_mpz_t());
            const Row pivot = rows[best];
            const std::vector<std::size_t> others(col[v].begin(), col[v].end());
            for (std::size_t k : others)
            {
                if (k == best)
                    continue;
                Row &r = rows[k];
                mpz_class factor = r.at(v) * inv;
                mpz_fdiv_r(factor.get_mpz_t(), factor.get_mpz_t(), n.get_mpz_t());
                for (const auto &[u, c] : pivot)
                {
                    auto it = r.find(u);
                    mpz_class next = (it == r.end() ? mpz_class(0) : it->second) - factor * c;
                    mpz_fdiv_r(next.get_mpz_t(), next.get_mpz_t(), n.get_mpz_t());
                    if (next == 0)
                    {
                        if (it != r.end())
                        {
                            r.erase(it);
                            if (u >= 0)
                                col[u].erase(k);
                        }
                    }
                    else if (it == r.end())
                    {
                        r.emplace(u, std::move(next));
                        if (u >= 0)
                            col[u].insert(k);
                    }
                    else
                        it->second = std::move(next);
                }
                work += pivot.size();
                if (r.size() == 1 && r.begin()->first == -1)
                    return true; // the equations alone have no solution mod n
            }
            for (const auto &[u, c] : pivot)
                if (u >= 0)
                {
                    col[u].erase(best);
                    if (!col[u].empty() && !pivoted[u])
                        queue.push({col[u].size(), u});
                }
            pivoted[v] = 1;
            basis.emplace_back(v, best);
            if (work > max_work)
                return false;
        }
        Row d;
        if (!to_row(target, d))
            return false;
        for (const auto &[v, k] : basis)
        {
            const auto it = d.find(v);
            if (it == d.end())
                continue;
            const Row &pivot = rows[k];
            mpz_class inv;
            mpz_invert(inv.get_mpz_t(), pivot.at(v).get_mpz_t(), n.get_mpz_t());
            mpz_class factor = it->second * inv;
            mpz_fdiv_r(factor.get_mpz_t(), factor.get_mpz_t(), n.get_mpz_t());
            for (const auto &[u, c] : pivot)
            {
                auto jt = d.find(u);
                mpz_class next = (jt == d.end() ? mpz_class(0) : jt->second) - factor * c;
                mpz_fdiv_r(next.get_mpz_t(), next.get_mpz_t(), n.get_mpz_t());
                if (next == 0)
                {
                    if (jt != d.end())
                        d.erase(jt);
                }
                else if (jt == d.end())
                    d.emplace(u, std::move(next));
                else
                    jt->second = std::move(next);
            }
        }
        return d.empty();
    }

    // ---- case splits ----------------------------------------------------------

    // Everything a derivation changes, to run one on an assumption and undo it.
    struct SavedState
    {
        std::size_t eqs_size;
        std::size_t lifted_size;
        std::size_t aux_size;
        std::size_t ineqs_size;
        std::vector<std::vector<char>> refuted;
        bool lp_decisive;
        std::vector<std::size_t> pair_checked;
        std::vector<char> pair_done;
        std::vector<Interval> bounds;
        std::unordered_set<std::string> aux_known;
        std::map<mpz_class, CachedStage> stage_cache;
        std::size_t lp_signature;
        std::size_t lp_probe_signature;
        std::vector<char> lp_done;
        Stats stats;
        bool contradiction;
        double limit_s;
    };

    SavedState save_state() const
    {
        return {eqs.size(), lifted.size(), aux_eqs.size(), ineqs.size(), refuted, lp_decisive, pair_checked, pair_done, bounds, aux_known, stage_cache,
                lp_signature, lp_probe_signature, lp_done, stats, contradiction, limit_s};
    }

    void restore_state(SavedState &st)
    {
        while (eqs.size() > st.eqs_size)
            eqs.pop_back();
        lifted.resize(st.lifted_size);
        while (aux_eqs.size() > st.aux_size)
            aux_eqs.pop_back();
        ineqs.erase(ineqs.begin() + static_cast<std::ptrdiff_t>(st.ineqs_size), ineqs.end());
        refuted = std::move(st.refuted);
        lp_decisive = st.lp_decisive;
        pair_checked = std::move(st.pair_checked);
        pair_done = std::move(st.pair_done);
        bounds = std::move(st.bounds);
        aux_known = std::move(st.aux_known);
        stage_cache = std::move(st.stage_cache);
        lp_signature = st.lp_signature;
        lp_probe_signature = st.lp_probe_signature;
        lp_done = std::move(st.lp_done);
        stats = st.stats;
        contradiction = st.contradiction;
        limit_s = st.limit_s;
    }

    // For an atom v with two possible values a < b, derive under v = a and
    // under v = b. A fact f found under v = a holds as (b - v) * f = 0 (zero
    // when v = b), one found under v = b as (v - a) * f = 0, one found under
    // both as f = 0; an impossible case fixes v to the other value. Every
    // model has v = a or v = b, so all of these hold in every model.
    void case_splits(std::vector<std::size_t> &pending, const std::vector<mpz_class> &moduli,
                     const std::vector<mpz_class> &mod_moduli, std::unordered_set<std::string> &known)
    {
        if (opt.case_splits == 0 || contradiction || over_budget())
            return;
        // atoms with two values that occur in products, most frequent first
        std::vector<std::size_t> uses(atom_term.size(), 0);
        const auto count = [&](const Poly &p)
        {
            for (const auto &[mono, coeff] : p)
                if (mono.size() >= 2)
                    for (int v : mono)
                        ++uses[v];
        };
        for (const Fact &f : eqs)
            count(f.poly);
        for (const ModFact &m : mods)
            count(m.fact.poly);
        std::vector<int> atoms;
        for (std::size_t v = 0; v < atom_term.size(); ++v)
            if (bounded[v] && uses[v] > 0 && bounds[v].hi - bounds[v].lo == 1)
                atoms.push_back(static_cast<int>(v));
        std::stable_sort(atoms.begin(), atoms.end(), [&](int x, int y) { return uses[x] > uses[y]; });
        if (atoms.size() > opt.case_splits)
            atoms.resize(opt.case_splits);
        bool added = false;
        // all case splits share opt.case_budget seconds
        const double case_deadline = std::min(limit_s, elapsed() + opt.case_budget);
        for (int v : atoms)
        {
            if (elapsed() >= case_deadline)
                break;
            if (bounds[v].hi - bounds[v].lo != 1)
                continue;
            const mpz_class a = bounds[v].lo;
            const mpz_class b = bounds[v].hi;
            std::vector<Poly> found[2];
            bool impossible[2] = {false, false};
            for (int k = 0; k < 2; ++k)
            {
                const mpz_class c = k == 0 ? a : b;
                SavedState saved = save_state();
                std::unordered_set<std::string> case_known = known;
                std::vector<std::size_t> case_pending = pending;
                limit_s = std::min(case_deadline, elapsed() + opt.case_timeout);
                Poly assume = poly_atom(v);
                add_scaled(assume, poly_const(c), -1);
                eqs.push_back(make_fact(assume));
                case_known.insert(normal_key(assume));
                bounds[v] = Interval{c, c};
                run_rounds(opt.case_rounds, case_pending, moduli, mod_moduli, case_known, false);
                impossible[k] = contradiction;
                for (std::size_t i = saved.lifted_size; i < lifted.size(); ++i)
                {
                    if (poly_constant(lifted[i].poly))
                        impossible[k] = true; // a nonzero constant is zero: no model
                    else
                        found[k].push_back(lifted[i].poly);
                }
                restore_state(saved);
            }
            ++stats.case_splits;
            if (impossible[0] && impossible[1])
            {
                contradiction = true;
                return;
            }
            if (impossible[0] || impossible[1])
            {
                Poly p = poly_atom(v);
                add_scaled(p, poly_const(impossible[0] ? b : a), -1);
                bounds[v] = impossible[0] ? Interval{b, b} : Interval{a, a};
                added |= add("case", 0, p, known);
                continue;
            }
            std::unordered_set<std::string> under_b;
            for (const Poly &f : found[1])
                under_b.insert(normal_key(f));
            std::unordered_set<std::string> both;
            Poly ind_a = poly_const(b); // b - v: 1 when v = a, 0 when v = b
            add_scaled(ind_a, poly_atom(v), -1);
            Poly ind_b = poly_atom(v); // v - a
            add_scaled(ind_b, poly_const(a), -1);
            for (const Poly &f : found[0])
            {
                if (lifted.size() >= opt.max_facts)
                    break;
                const std::string key = normal_key(f);
                if (under_b.count(key))
                {
                    both.insert(key);
                    added |= add("case", 0, f, known);
                }
                else
                    added |= add("case", 0, poly_mul(ind_a, f), known);
            }
            for (const Poly &f : found[1])
                if (lifted.size() < opt.max_facts && !both.count(normal_key(f)))
                    added |= add("case", 0, poly_mul(ind_b, f), known);
        }
        if (added && !contradiction)
        {
            tighten();
            lift_static(pending, known);
            fix_atoms(known);
        }
    }

    void derive()
    {
        limit_s = opt.budget;
        std::unordered_set<std::string> known;
        for (const Fact &f : eqs)
            known.insert(normal_key(f.poly));

        std::vector<mpz_class> mod_moduli;
        for (const ModFact &m : mods)
            if (std::find(mod_moduli.begin(), mod_moduli.end(), m.n) == mod_moduli.end())
                mod_moduli.push_back(m.n);
        std::sort(mod_moduli.begin(), mod_moduli.end(),
                  [](const mpz_class &a, const mpz_class &b) { return a > b; });
        std::map<mpz_class, std::size_t> count;
        const auto count_poly = [&](const Poly &p)
        {
            for (const auto &[mono, coeff] : p)
                if (mono.size() == 1 && abs_value(coeff) >= 2)
                    ++count[abs_value(coeff)];
        };
        for (const Fact &f : eqs)
            count_poly(f.poly);
        for (const ModFact &m : mods)
            count_poly(m.fact.poly);
        std::vector<std::pair<mpz_class, std::size_t>> by_count(count.begin(), count.end());
        std::sort(by_count.begin(), by_count.end(),
                  [](const auto &a, const auto &b)
                  { return a.second != b.second ? a.second > b.second : a.first > b.first; });
        std::vector<mpz_class> moduli = mod_moduli;
        std::size_t aux = 0;
        for (const auto &[c, k] : by_count)
        {
            if (aux >= opt.aux_moduli)
                break;
            if (std::find(mod_moduli.begin(), mod_moduli.end(), c) != mod_moduli.end())
                continue;
            moduli.push_back(c);
            ++aux;
        }

        std::vector<std::size_t> pending(mods.size());
        for (std::size_t i = 0; i < mods.size(); ++i)
            pending[i] = i;
        run_rounds(opt.rounds, pending, moduli, mod_moduli, known, true);
        if (model_found)
        {
            lifted.clear(); // the result is the model: no facts are added
            return;
        }
        case_splits(pending, moduli, mod_moduli, known);
        refute_negated();
        {
            std::size_t reduced = 0;
            for (std::size_t i : pending)
                reduced += i < pair_done.size() && pair_done[i];
            LOG_DEBUG(log, "rangelift",
                      std::to_string(pending.size()) + " congruence(s) not lifted (" +
                          std::to_string(reduced) + " reduced by a pair)");
            std::size_t shown = 0;
            for (std::size_t i : pending)
                if (!(i < pair_done.size() && pair_done[i]) && shown++ < 200)
                {
                    std::string range = "?";
                    if (exact_interval_cheap(mods[i].fact.poly))
                    {
                        const Interval iv = poly_interval(mods[i].fact.poly, bounds);
                        range = "[" + iv.lo.get_str() + ", " + iv.hi.get_str() + "]";
                    }
                    LOG_DEBUG(log, "rangelift",
                              "not lifted mod " + mods[i].n.get_str() + ": " +
                                  poly_string(mods[i].fact.poly) + " in " + range);
                }
        }
        if (contradiction)
        {
            add("infeasible", 0, poly_const(1), known); // 1 = 0: the input has no model
            stats.infeasible = true;
        }
    }

    // ---- output ------------------------------------------------------------

    std::string poly_string(const Poly &p) const
    {
        std::string s;
        for (const auto &[mono, coeff] : p)
        {
            if (!s.empty())
                s += coeff < 0 ? " - " : " + ";
            else if (coeff < 0)
                s += "-";
            const mpz_class a = abs_value(coeff);
            if (mono.empty() || a != 1)
                s += a.get_str();
            for (std::size_t i = 0; i < mono.size(); ++i)
            {
                if (i || a != 1)
                    s += "*";
                s += atom_text[mono[i]];
            }
        }
        return s.empty() ? "0" : s;
    }

    std::vector<z3::expr> fact_exprs()
    {
        std::vector<z3::expr> out;
        if (lifted.empty())
            return out;
        if (!poly_sort)
        {
            LOG_WARN(log, "rangelift", "no Poly sort found; derived facts are not added");
            return out;
        }
        std::unordered_map<std::string, z3::func_decl> ctor;
        const unsigned count = Z3_get_datatype_sort_num_constructors(ctx, *poly_sort);
        for (unsigned i = 0; i < count; ++i)
        {
            z3::func_decl d(ctx, Z3_get_datatype_sort_constructor(ctx, *poly_sort, i));
            ctor.emplace(d.name().str(), d);
        }
        for (const char *name : {"PConst", "PNeg", "PAdd", "PMul"})
            if (!ctor.count(name))
            {
                LOG_WARN(log, "rangelift",
                         std::string("Poly constructor ") + name + " not found; derived facts are not added");
                return out;
            }
        std::optional<z3::func_decl> eqp;
        {
            std::vector<z3::expr> todo(asserts.begin(), asserts.end());
            std::unordered_set<Z3_ast> visited;
            while (!todo.empty() && !eqp)
            {
                const z3::expr e = todo.back();
                todo.pop_back();
                if (!e.is_app() || !visited.insert(e).second)
                    continue;
                if (is_eqp(e) && e.arg(0).get_sort().id() == poly_sort->id())
                {
                    eqp = e.decl();
                    break;
                }
                if (e.get_sort().is_bool())
                    for (unsigned i = 0; i < e.num_args(); ++i)
                        todo.push_back(e.arg(i));
            }
        }
        if (!eqp)
            eqp = ctx.function("eqP", *poly_sort, *poly_sort, ctx.bool_sort());
        const z3::func_decl &pconst = ctor.at("PConst");
        const z3::func_decl &pneg = ctor.at("PNeg");
        const z3::func_decl &padd = ctor.at("PAdd");
        const z3::func_decl &pmul = ctor.at("PMul");
        const auto pc = [&](const mpz_class &c) { return pconst(mk_num(ctx, c)); };
        for (const Lifted &l : lifted)
        {
            std::optional<z3::expr> sum;
            for (const auto &[mono, coeff] : l.poly)
            {
                std::optional<z3::expr> term;
                if (mono.empty())
                    term = pc(coeff);
                else
                {
                    const bool unit = coeff == 1 || coeff == -1;
                    if (!unit)
                        term = pc(coeff);
                    for (int v : mono)
                    {
                        const z3::expr factor = pconst(atom_term[v]);
                        term = term ? pmul(*term, factor) : factor;
                    }
                    if (coeff == -1)
                        term = pneg(*term);
                }
                sum = sum ? padd(*sum, *term) : *term;
            }
            std::optional<z3::expr> native;
            if (opt.native_facts)
            {
                // the same fact as a native Int equation (--range-lift-native-facts)
                bool all_int = true;
                for (const auto &[mono, coeff] : l.poly)
                    for (int v : mono)
                        all_int = all_int && atom_term[v].get_sort().is_int();
                if (all_int)
                {
                    std::optional<z3::expr> isum;
                    for (const auto &[mono, coeff] : l.poly)
                    {
                        z3::expr term = mk_num(ctx, coeff);
                        for (int v : mono)
                            term = term * atom_term[v];
                        isum = isum ? *isum + term : term;
                    }
                    native = *isum == mk_num(ctx, 0);
                }
            }
            // --range-lift-int-facts-only (eqp_facts false): the native equation
            // alone; a fact without one (an atom that is not Int) keeps its eqP
            if (opt.eqp_facts || !native)
                out.push_back((*eqp)(*sum, pc(0)));
            if (native)
                out.push_back(*native);
            LOG_DEBUG(log, "rangelift",
                      std::string(l.kind) + " mod " + l.n.get_str() + ": " +
                          poly_string(l.poly) + " = 0");
        }
        return out;
    }
};

Prepass::Prepass(z3::context &context, const std::vector<z3::expr> &assertions,
                 Options options, util::Logger &log)
    : impl_(std::make_unique<Impl>(context, assertions, std::move(options), log))
{
}

Prepass::~Prepass() = default;

std::vector<z3::expr> Prepass::derive()
{
    Impl &s = *impl_;
    s.start = clk::now();
    if (!s.collect())
        s.stats.gated = true;
    else
        s.derive();
    std::vector<z3::expr> out = s.fact_exprs();
    s.stats.seconds = s.elapsed();
    std::string skipped;
    for (const auto &[reason, k] : s.skipped)
        skipped += (skipped.empty() ? "" : ", ") + reason + " x" + std::to_string(k);
    LOG_INFO(s.log, "rangelift", summary() + (skipped.empty() ? "" : "; skipped: " + skipped));
    if (s.has_int)
        LOG_INFO(s.log, "rangelift",
                 "exact interval work: " + std::to_string(static_cast<long long>(s.exact_work_used)) +
                     " counted (limit " + std::to_string(static_cast<long long>(Impl::exact_interval_total)) +
                     "), " + std::to_string(static_cast<long long>(s.exact_work_free)) +
                     " in evaluations of at most " +
                     std::to_string(static_cast<long long>(Impl::exact_interval_free)));
    return out;
}

const Stats &Prepass::stats() const
{
    return impl_->stats;
}

bool Prepass::has_model() const
{
    return impl_->model_found;
}

const std::vector<std::pair<z3::expr, z3::expr>> &Prepass::model() const
{
    return impl_->model_values;
}

std::string Prepass::summary() const
{
    const Stats &s = impl_->stats;
    std::ostringstream out;
    if (s.gated)
    {
        out << "skipped: no top-level eqmod fact with a constant modulus";
        if (s.mod_facts != 0)
            out << " and bounded atoms";
        if (impl_->int_infer_ran)
            out << " (int bounds " << impl_->int_now_bounded << "/" << impl_->int_missing
                << (impl_->int_capped ? ", " + std::to_string(impl_->int_capped) + " cut off" : "")
                << (impl_->limited_refused.empty()
                        ? ""
                        : ", " + std::to_string(impl_->limited_refused.size()) + " not expanded")
                << (impl_->x_timed_out ? ", time limit" : "") << ")";
        else if (impl_->int_active && (!impl_->limited_refused.empty() || impl_->x_timed_out))
            out << " (int terms: " << impl_->limited_refused.size() << " not expanded"
                << (impl_->x_timed_out ? ", time limit" : "") << ")";
        if (impl_->exact_work_exhausted)
            out << " (exact interval work limit)";
        return out.str();
    }
    out << (s.static_facts + s.bound_facts + s.gb_facts + s.case_facts) << " fact(s) (static "
        << s.static_facts << ", bound " << s.bound_facts << ", gb " << s.gb_facts << ", case "
        << s.case_facts << "), redundant " << s.redundant << ", LP bounds " << s.lp_bounds
        << ", root bounds " << s.root_bounds << ", case splits " << s.case_splits << ", rounds "
        << s.rounds
        << ", Singular runs " << s.singular_runs << " (" << s.singular_timeouts << " timeouts";
    if (s.singular_failures)
        out << ", " << s.singular_failures << " failed";
    out << "), facts eq " << s.usable_eq_facts << "/" << s.eq_facts << " mod "
        << s.usable_mod_facts << "/" << s.mod_facts << " ineq " << s.inequalities;
    if (s.disjunctions)
        out << " disjunctions " << s.disjunctions << " (refuted parts " << s.refuted_parts << ")";
    if (s.negated)
        out << " negated congruences " << s.negated << " (refuted " << s.refuted_negated << ")";
    if (impl_->int_infer_ran)
        out << " int bounds " << impl_->int_now_bounded << "/" << impl_->int_missing << " ("
            << impl_->int_rounds << " rounds, " << impl_->int_seconds << " s, refuted parts "
            << impl_->int_refuted_parts
            << (impl_->int_capped ? ", " + std::to_string(impl_->int_capped) + " cut off" : "")
            << (impl_->limited_refused.empty()
                    ? ""
                    : ", " + std::to_string(impl_->limited_refused.size()) + " not expanded")
            << (impl_->x_timed_out ? ", time limit" : "") << ")"
            << (impl_->contradiction ? " contradiction" : "");
    else if (impl_->int_active && (!impl_->limited_refused.empty() || impl_->x_timed_out))
        // no Int constant without a bound: no inference, but the native Int
        // terms were expanded (for the comparisons)
        out << " int terms (" << impl_->limited_refused.size() << " not expanded"
            << (impl_->x_timed_out ? ", time limit" : "") << ")";
    if (impl_->exact_work_exhausted)
        out << " exact interval work limit";
    if (impl_->uq_enabled())
        out << " uniq (linear " << s.uniq_linear_facts << ", radix " << s.uniq_radix_facts
            << ", small-gb " << s.uniq_gb_facts << " from " << s.uniq_gb_blocks
            << " block(s), passes " << s.uniq_rounds
            << (impl_->opt.uniq_refute_only ? (s.infeasible ? ", refute only: kept" : ", refute only: dropped") : "")
            << ")";
    if (impl_->opt.uniq_guess)
        out << " guess (" << impl_->guess_attempts << " attempts, " << impl_->guess_checked << " checked, "
            << impl_->guess_used << " s, " << (impl_->model_found ? "model found" : "no model") << ")";
    if (impl_->opt.uniq_enum)
        out << " enum (" << impl_->enum_nodes << " nodes, " << impl_->enum_leaves << " to the solver, "
            << impl_->enum_used << " s, "
            << (impl_->enum_result == 1 ? "model" : impl_->enum_result == -1 ? "no model exists" : "no result")
            << ")";
    if (impl_->opt.uniq_defs || impl_->opt.uniq_products)
        out << " products (subst " << impl_->uq_subst_facts << ", " << impl_->products_queries << " LP queries, "
            << impl_->products_learned << " learned, " << impl_->products_nodes << " case(s), "
            << impl_->products_used << " s, " << (impl_->products_refuted ? "refuted" : "not refuted") << ")";
    if (impl_->opt.uniq_or_split)
        out << " or-split (" << impl_->or_split_cases << " case(s), "
            << (impl_->or_split_result == 1 ? "all closed" : "open") << ")";
    if (impl_->opt.bitsum_lift_only)
        out << " bitsum-lift-only (" << impl_->bitsum_refused << " lift(s) refused)";
    return out.str();
}

int run_lp_child(const char *path)
{
    std::ifstream in(path, std::ios::binary);
    std::stringstream buffer;
    buffer << in.rdbuf();
    const std::string input = buffer.str();
    const std::size_t goals_at = input.rfind(std::string(child_goals_marker) + "\n");
    if (!in || goals_at == std::string::npos)
        return 0;
    std::vector<std::string> goals;
    {
        std::istringstream lines(input.substr(goals_at + std::strlen(child_goals_marker) + 1));
        std::string line;
        while (std::getline(lines, line))
            if (!line.empty())
                goals.push_back(line);
    }
    try
    {
        z3::context c;
        z3::optimize solver(c);
        const z3::expr_vector assertions = c.parse_string(input.substr(0, goals_at).c_str());
        // (=> bnd <bound>): the bound of a carry; (=> <name> <part>): a
        // disjunct to refute
        const z3::expr bnd = c.bool_const("bnd");
        std::vector<z3::expr> base, carry_bounds;
        std::map<std::string, z3::expr> parts;
        for (unsigned i = 0; i < assertions.size(); ++i)
        {
            const z3::expr a = assertions[i];
            if (a.is_app() && a.decl().decl_kind() == Z3_OP_IMPLIES && a.arg(0).is_const())
            {
                if (z3::eq(a.arg(0), bnd))
                    carry_bounds.push_back(a.arg(1));
                else
                    parts.emplace(a.arg(0).decl().name().str(), a.arg(1));
                continue;
            }
            base.push_back(a);
        }
        for (const z3::expr &a : base)
            solver.add(a);
        for (const z3::expr &a : carry_bounds)
            solver.add(a);
        const bool relaxed = !carry_bounds.empty();
        // Large relaxations: a fresh solver for every check (z3 then
        // preprocesses the problem and solves it from scratch, far faster
        // than its incremental solver on long carry chains with large
        // coefficients). Otherwise one incremental solver for all checks.
        const bool one_shot = input.find(";;@@ONESHOT\n") != std::string::npos;
        // every optimum is confirmed by a plain solver (z3's optimizer has
        // reported wrong bounds here in box mode)
        z3::solver confirm(c);
        if (!one_shot)
        {
            for (const z3::expr &a : base)
                confirm.add(a);
            for (const z3::expr &a : carry_bounds)
                confirm.add(z3::implies(bnd, a));
        }
        // Is the problem with these extra constraints infeasible? Mode 0:
        // without the carry bounds (an infeasible claim stays infeasible
        // with them), mode 1: with them; at most about timeout_ms (0: no
        // limit). (In the incremental solver bnd must be decided: left open,
        // z3 is far slower.)
        const auto infeasible_with = [&](const std::vector<z3::expr> &extra, int mode, unsigned timeout_ms)
        {
            z3::params limit(c);
            limit.set("timeout", timeout_ms ? timeout_ms : 4294967295u);
            if (one_shot)
            {
                z3::solver fresh(c);
                fresh.set(limit);
                for (const z3::expr &a : base)
                    fresh.add(a);
                if (mode == 1)
                    for (const z3::expr &a : carry_bounds)
                        fresh.add(a);
                for (const z3::expr &e : extra)
                    fresh.add(e);
                return fresh.check() == z3::unsat;
            }
            confirm.push();
            for (const z3::expr &e : extra)
                confirm.add(e);
            z3::expr_vector assumptions(c);
            if (relaxed)
                assumptions.push_back(mode == 0 ? !bnd : bnd);
            confirm.set(limit);
            const z3::check_result r = confirm.check(assumptions);
            z3::params unlimited(c);
            unlimited.set("timeout", 4294967295u);
            confirm.set(unlimited);
            confirm.pop();
            return r == z3::unsat;
        };
        // a time limit only where the checks can be slow
        const unsigned check_ms = one_shot ? 3000u : relaxed ? 1000u : 0u;
        const auto infeasible = [&](const std::vector<z3::expr> &extra)
        {
            return infeasible_with(extra, 0, check_ms) ||
                   (relaxed && infeasible_with(extra, 1, check_ms));
        };
        // goal lines: "max <variable> <lo> <hi>", "min <variable> <lo> <hi>" or
        // "chk <name>"
        struct Goal
        {
            bool is_max;
            std::string var;
            std::string lo;
            std::string hi;
        };
        std::vector<Goal> parsed;
        std::vector<std::string> checks;
        for (const std::string &goal : goals)
        {
            std::istringstream in(goal);
            Goal g;
            std::string kind;
            if (!(in >> kind >> g.var))
                continue;
            if (kind == "chk")
            {
                checks.push_back(g.var);
                continue;
            }
            if (!(in >> g.lo >> g.hi) || (kind != "max" && kind != "min"))
                continue;
            g.is_max = kind == "max";
            parsed.push_back(g);
        }
        // 0. is there a solution at all, and which disjuncts are infeasible?
        //    (the first check solves the relaxation from scratch: no limit)
        const auto no_solution = []()
        {
            std::puts("infeasible");
            std::fflush(stdout);
            return 0;
        };
        if (infeasible_with({}, 0, 0))
            return no_solution();
        for (const std::string &name : checks)
        {
            const auto part = parts.find(name);
            if (part != parts.end() && infeasible({part->second}))
            {
                std::printf("chk %s\tunsat\n", name.c_str());
                std::fflush(stdout);
            }
        }
        if (relaxed && infeasible_with({}, 1, check_ms))
            return no_solution();
        const auto report = [](const Goal &g, const std::string &value)
        {
            std::printf("%s %s\t%s\n", g.is_max ? "max" : "min", g.var.c_str(), value.c_str());
            std::fflush(stdout);
        };
        // 1. probes (one feasibility check each): can the variable leave the
        //    end of its range at all? Fast, and enough to fix top words and
        //    carries.
        //    With carries, every goal on the relaxation first, then the
        //    remaining ones with the carry bounds.
        std::vector<char> proven(parsed.size(), 0);
        for (int mode = relaxed ? 0 : 1; mode <= 1; ++mode)
            for (std::size_t k = 0; k < parsed.size(); ++k)
            {
                if (proven[k])
                    continue;
                const Goal &g = parsed[k];
                const z3::expr x = c.real_const(g.var.c_str());
                const mpz_class lo(g.lo), hi(g.hi);
                const mpz_class beyond = g.is_max ? mpz_class(lo + 1) : mpz_class(hi - 1);
                const z3::expr leave = g.is_max ? x >= c.real_val(beyond.get_str().c_str())
                                                : x <= c.real_val(beyond.get_str().c_str());
                if (infeasible_with({leave}, mode, check_ms))
                {
                    proven[k] = 1;
                    report(g, g.is_max ? g.lo : g.hi);
                }
            }
        // 2. the optimum of each goal, as long as time allows
        const bool probes_only = input.rfind(";;@@PROBES_ONLY", 0) == 0;
        for (const Goal &g : probes_only ? std::vector<Goal>() : parsed)
        {
            const z3::expr x = c.real_const(g.var.c_str());
            solver.push();
            const z3::optimize::handle h = g.is_max ? solver.maximize(x) : solver.minimize(x);
            const z3::check_result r = solver.check();
            if (r != z3::sat)
                break;
            const z3::expr bound = g.is_max ? solver.upper(h) : solver.lower(h);
            if (bound.is_numeral() && infeasible({g.is_max ? x > bound : x < bound}))
                report(g, Z3_get_numeral_string(c, bound));
            solver.pop();
        }
    }
    catch (const z3::exception &)
    {
    }
    return 0;
}

bool child_mode(int argc, char **argv, int &exit_code)
{
    if (argc != 3 || std::strcmp(argv[1], lp_child_flag) != 0)
        return false;
    exit_code = run_lp_child(argv[2]);
    return true;
}

} // namespace util::rangelift
