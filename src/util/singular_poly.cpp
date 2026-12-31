#include "util/singular_poly.hpp"

#include <polys/templates/p_Procs.h>

#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <mutex>

namespace util::singular
{
namespace
{

std::atomic<bool> g_exponent_limit_exceeded{false};
std::mutex g_exponent_limit_mutex;
std::string g_exponent_limit_message;

} // namespace

bool exponent_limit_exceeded() noexcept
{
    return g_exponent_limit_exceeded.load();
}

std::string exponent_limit_message()
{
    std::lock_guard<std::mutex> lock(g_exponent_limit_mutex);
    return g_exponent_limit_message;
}

void note_exponent_limit(const std::string &message)
{
    std::lock_guard<std::mutex> lock(g_exponent_limit_mutex);
    if (!g_exponent_limit_exceeded.exchange(true))
        g_exponent_limit_message = message;
}

void note_exponent_limit_in(const std::string &text)
{
    const std::size_t at = text.find(exponent_limit_prefix);
    if (at != std::string::npos)
        note_exponent_limit(text.substr(at));
}

void throw_exponent_limit(const std::string &detail)
{
    const std::string message = exponent_limit_prefix + detail;
    note_exponent_limit(message);
    throw ExponentLimitError(message);
}

namespace
{

// The original procedures of one guarded ring. Entries are never freed: a
// ring that takes the address of a deleted one reuses its entry.
struct ExponentGuard
{
    ring guarded = nullptr;
    p_Procs_s original;
};
std::mutex g_guard_mutex;
std::vector<ExponentGuard *> g_guards;
thread_local const ExponentGuard *t_last_guard = nullptr;

const ExponentGuard *guard_of(const ring R)
{
    const ExponentGuard *guard = t_last_guard;
    if (guard != nullptr && guard->guarded == R)
        return guard;
    std::lock_guard<std::mutex> lock(g_guard_mutex);
    for (const ExponentGuard *candidate : g_guards)
        if (candidate->guarded == R)
            return t_last_guard = candidate;
    std::fputs("exponent guard: the ring of a wrapped procedure is not registered\n", stderr);
    std::abort();
}

// True when no field of the exponent vector overflows in m * t, for every
// term t of p.
//
// First a cheap test: a sum of two exponents reaches the range of the field
// only if one of them has the top bit of the field set, so when no exponent
// of m or of p has it, every product fits. Only otherwise the exact test: a
// carry out of a field shows in the lowest bit of the next one, which
// R->divmask marks; a carry out of the last field of a word shows as the
// word wrapping around (the test of Singular's p_LmExpVectorAddIsOk).
inline bool product_fits(poly p, const poly m, const ring R)
{
    const unsigned long divmask = R->divmask;
    const unsigned long top_bits = divmask << (R->BitsPerExp - 1);
    const int words = R->VarL_Size;
    const int *offset = R->VarL_Offset;
    unsigned long seen = 0;
    if (R->VarL_LowIndex >= 0)
    {
        const int low = R->VarL_LowIndex;
        for (int i = 0; i < words; ++i)
            seen |= m->exp[low + i];
        for (poly t = p; t != nullptr; t = pNext(t))
        {
            const unsigned long *e = t->exp + low;
            for (int i = 0; i < words; ++i)
                seen |= e[i];
        }
    }
    else
    {
        for (int i = 0; i < words; ++i)
            seen |= m->exp[offset[i]];
        for (poly t = p; t != nullptr; t = pNext(t))
            for (int i = 0; i < words; ++i)
                seen |= t->exp[offset[i]];
    }
    if ((seen & top_bits) == 0)
        return true;

    unsigned long overflow = 0;
    for (; p != nullptr; p = pNext(p))
        for (int i = 0; i < words; ++i)
        {
            const unsigned long a = m->exp[offset[i]];
            const unsigned long b = p->exp[offset[i]];
            const unsigned long sum = a + b;
            overflow |= static_cast<unsigned long>(sum < a);
            overflow |= (a ^ b ^ sum) & divmask;
        }
    return overflow == 0;
}

std::string head_text(const poly term, const ring R)
{
    if (term == nullptr)
        return "?";
    poly head = p_Head(term, R);
    char *text = p_String(head, R, R);
    std::string out = text ? text : "?";
    if (text)
        omFree(text);
    p_Delete(&head, R);
    return out;
}

void note_overflow(poly p, const poly m, const ring R)
{
    if (exponent_limit_exceeded())
        return;
    poly t = p;
    while (t != nullptr && p_LmExpVectorAddIsOk(m, t, R))
        t = pNext(t);
    note_exponent_limit(
        std::string(exponent_limit_prefix) +
        "inside a Singular computation, the product (" + head_text(m, R) +
        ") * (" + head_text(t, R) + ") has an exponent that does not fit its " +
        std::to_string(static_cast<int>(R->BitsPerExp)) + "-bit field");
}

inline void test_product(poly p, const poly m, const ring R)
{
    if (m != nullptr && !product_fits(p, m, R))
        note_overflow(p, m, R);
}

poly guarded_pp_Mult_mm(poly p, const poly m, const ring R)
{
    const ExponentGuard *guard = guard_of(R);
    test_product(p, m, R);
    return guard->original.pp_Mult_mm(p, m, R);
}

poly guarded_pp_mm_Mult(poly p, const poly m, const ring R)
{
    const ExponentGuard *guard = guard_of(R);
    test_product(p, m, R);
    return guard->original.pp_mm_Mult(p, m, R);
}

poly guarded_p_Mult_mm(poly p, const poly m, const ring R)
{
    const ExponentGuard *guard = guard_of(R);
    test_product(p, m, R);
    return guard->original.p_Mult_mm(p, m, R);
}

poly guarded_p_mm_Mult(poly p, const poly m, const ring R)
{
    const ExponentGuard *guard = guard_of(R);
    test_product(p, m, R);
    return guard->original.p_mm_Mult(p, m, R);
}

poly guarded_pp_Mult_mm_Noether(poly p, const poly m, const poly spNoether,
                                int &length, const ring R)
{
    const ExponentGuard *guard = guard_of(R);
    test_product(p, m, R);
    return guard->original.pp_Mult_mm_Noether(p, m, spNoether, length, R);
}

poly guarded_p_Minus_mm_Mult_qq(poly p, poly m, poly q, int &shorter,
                                const poly spNoether, const ring R)
{
    const ExponentGuard *guard = guard_of(R);
    test_product(q, m, R);
    return guard->original.p_Minus_mm_Mult_qq(p, m, q, shorter, spNoether, R);
}

// p * coefficient(m) * a / b on the terms that m divides: a term times a
// already has to fit.
poly guarded_pp_Mult_Coeff_mm_DivSelectMult(poly p, const poly m, const poly a,
                                            const poly b, int &shorter,
                                            const ring R)
{
    const ExponentGuard *guard = guard_of(R);
    test_product(p, a, R);
    return guard->original.pp_Mult_Coeff_mm_DivSelectMult(p, m, a, b, shorter, R);
}

} // namespace

void install_exponent_guard(ring R)
{
    if (R == nullptr || R->p_Procs == nullptr)
        return;
    std::lock_guard<std::mutex> lock(g_guard_mutex);
    if (R->p_Procs->pp_Mult_mm == guarded_pp_Mult_mm)
        return;
    ExponentGuard *guard = nullptr;
    for (ExponentGuard *candidate : g_guards)
        if (candidate->guarded == R)
            guard = candidate;
    if (guard == nullptr)
    {
        guard = new ExponentGuard;
        guard->guarded = R;
        g_guards.push_back(guard);
    }
    guard->original = *R->p_Procs;
    R->p_Procs->pp_Mult_mm = guarded_pp_Mult_mm;
    R->p_Procs->pp_mm_Mult = guarded_pp_mm_Mult;
    R->p_Procs->p_Mult_mm = guarded_p_Mult_mm;
    R->p_Procs->p_mm_Mult = guarded_p_mm_Mult;
    R->p_Procs->pp_Mult_mm_Noether = guarded_pp_Mult_mm_Noether;
    R->p_Procs->p_Minus_mm_Mult_qq = guarded_p_Minus_mm_Mult_qq;
    R->p_Procs->pp_Mult_Coeff_mm_DivSelectMult =
        guarded_pp_Mult_Coeff_mm_DivSelectMult;
}

void check_exponents(poly value, ring R, const char *where)
{
    // The fields of R hold exponents up to R->bitmask.
    if (!value || R->bitmask <= max_exponent)
        return;
    const unsigned long largest = p_GetMaxExp(value, R);
    if (largest > max_exponent)
        throw_exponent_limit(
            std::string(where) + " has the exponent " +
            std::to_string(largest) + ", above " +
            std::to_string(max_exponent));
}

void check_product_exponents(poly lhs, poly rhs, ring R)
{
    if (!lhs || !rhs)
        return;
    // The largest exponents of the two factors, of whichever variables. No
    // sum below can wrap: an exponent is below 2^63.
    const unsigned long left = p_GetMaxExp(lhs, R);
    const unsigned long right = p_GetMaxExp(rhs, R);
    if (left <= max_exponent && right <= max_exponent &&
        left + right <= max_exponent)
        return;
    // Variable by variable. The coefficients are integers, so the product
    // has, in every variable, exactly the sum of the degrees of the factors.
    poly left_degrees = p_GetMaxExpP(lhs, R);
    poly right_degrees = p_GetMaxExpP(rhs, R);
    int variable = 0;
    unsigned long degree = 0;
    for (int i = 1; i <= R->N && variable == 0; ++i)
    {
        degree = static_cast<unsigned long>(p_GetExp(left_degrees, i, R)) +
                 static_cast<unsigned long>(p_GetExp(right_degrees, i, R));
        if (degree > max_exponent)
            variable = i;
    }
    p_LmFree(left_degrees, R);
    p_LmFree(right_degrees, R);
    if (variable != 0)
        throw_exponent_limit(
            "a product would have the exponent " + std::to_string(degree) +
            " in " + std::string(R->names[variable - 1]) + ", above " +
            std::to_string(max_exponent));
}

number num_from_si(long value, coeffs coefficients)
{
    mpz_t integer;
    mpz_init_set_si(integer, value);
    number result = n_InitMPZ(integer, coefficients);
    mpz_clear(integer);
    return result;
}

poly poly_from_mpz(const mpz_class &value, ring R)
{
    mpz_t integer;
    mpz_init_set(integer, value.get_mpz_t());
    number coefficient = n_InitMPZ(integer, R->cf);
    mpz_clear(integer);
    return p_NSet(coefficient, R);
}

poly poly_from_si(long value, ring R)
{
    return p_NSet(num_from_si(value, R->cf), R);
}

poly poly_one(ring R)
{
    return poly_from_si(1, R);
}

poly copy_poly_or_null(poly value, ring R)
{
    return value ? p_Copy(value, R) : nullptr;
}

void delete_poly_if_nonnull(poly &value, ring R)
{
    if (value)
        p_Delete(&value, R);
    value = nullptr;
}

void delete_polys(std::vector<poly> &values, ring R)
{
    if (R)
        rChangeCurrRing(R);
    for (poly &value : values)
        delete_poly_if_nonnull(value, R);
    values.clear();
}

ScopedPolyOwner::~ScopedPolyOwner()
{
    if (value_ && ring_)
    {
        rChangeCurrRing(ring_);
        delete_poly_if_nonnull(value_, ring_);
    }
}

ScopedPolyOwner::ScopedPolyOwner(ScopedPolyOwner &&other) noexcept
    : value_(other.release()), ring_(other.ring_)
{
}

ScopedPolyOwner &ScopedPolyOwner::operator=(ScopedPolyOwner &&other) noexcept
{
    if (this == &other)
        return *this;
    reset();
    ring_ = other.ring_;
    value_ = other.release();
    return *this;
}

poly ScopedPolyOwner::release() noexcept
{
    poly value = value_;
    value_ = nullptr;
    return value;
}

void ScopedPolyOwner::reset(poly value) noexcept
{
    if (value_ && ring_)
    {
        rChangeCurrRing(ring_);
        delete_poly_if_nonnull(value_, ring_);
    }
    value_ = value;
}

ScopedPolyVectorOwner::~ScopedPolyVectorOwner()
{
    delete_polys(values_, ring_);
}

std::vector<poly> ScopedPolyVectorOwner::release() noexcept
{
    std::vector<poly> values = std::move(values_);
    values_.clear();
    return values;
}

poly poly_mul_owned(poly lhs, poly rhs, ring R)
{
    try
    {
        check_product_exponents(lhs, rhs, R);
    }
    catch (...)
    {
        delete_poly_if_nonnull(lhs, R);
        delete_poly_if_nonnull(rhs, R);
        throw;
    }
    return p_Mult_q(lhs, rhs, R);
}

poly poly_mul_clone(poly lhs, poly rhs, ring R)
{
    check_product_exponents(lhs, rhs, R);
    return p_Mult_q(p_Copy(lhs, R), p_Copy(rhs, R), R);
}

poly poly_mul_clone_or_zero(poly lhs, poly rhs, ring R)
{
    if (!lhs || !rhs)
        return nullptr;
    return poly_mul_clone(lhs, rhs, R);
}

poly poly_negate_owned(poly value, ring R)
{
    if (!value)
        return nullptr;
    number minus_one = num_from_si(-1, R->cf);
    poly result = p_Mult_nn(value, minus_one, R);
    n_Delete(&minus_one, R->cf);
    return result;
}

poly poly_add_owned(poly lhs, poly rhs, ring R)
{
    if (!lhs)
        return rhs;
    if (!rhs)
        return lhs;
    return p_Add_q(lhs, rhs, R);
}

poly poly_sub_product_clone(poly base,
                            poly multiplier,
                            poly modulus,
                            ring R)
{
    return poly_add_owned(
        copy_poly_or_null(base, R),
        poly_negate_owned(
            poly_mul_clone_or_zero(multiplier, modulus, R), R),
        R);
}

poly build_eqmodP2_true_gen(poly difference,
                            poly first_multiplier,
                            poly first_modulus,
                            poly second_multiplier,
                            poly second_modulus,
                            ring R)
{
    poly intermediate = poly_sub_product_clone(
        difference, first_multiplier, first_modulus, R);
    poly result = poly_sub_product_clone(
        intermediate, second_multiplier, second_modulus, R);
    delete_poly_if_nonnull(intermediate, R);
    return result;
}

std::string poly_to_string(poly value, ring R)
{
    if (!value)
        return "0";
    char *raw = p_String(value, R);
    const std::string result = raw ? std::string(raw) : std::string("?");
    if (raw)
        omFree(raw);
    return result;
}

std::string number_to_decimal_string(number value, ring R)
{
    poly temporary = p_NSet(n_Copy(value, R->cf), R);
    const std::string result = poly_to_string(temporary, R);
    delete_poly_if_nonnull(temporary, R);
    return result;
}

bool poly_equal(poly lhs, poly rhs, ring R)
{
    rChangeCurrRing(R);
    if (!lhs && !rhs)
        return true;
    if (!lhs || !rhs)
        return false;
    poly difference = poly_add_owned(
        p_Copy(lhs, R), poly_negate_owned(p_Copy(rhs, R), R), R);
    const bool equal = difference == nullptr;
    delete_poly_if_nonnull(difference, R);
    return equal;
}

} // namespace util::singular
