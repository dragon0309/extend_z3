#pragma once

#include <Singular/libsingular.h>
#include <gmpxx.h>

#include <stdexcept>
#include <string>
#include <vector>

namespace util::singular
{

// Singular stores every exponent in a field of fixed width and does not
// detect an exponent that no longer fits: the field wraps around, and the
// carry goes to the neighbouring variable or is lost. The rings here have
// Singular's default width, which depends on the number of variables and is
// 16 bits from seven variables on: an exponent of 65,536 already wraps.
//
// max_exponent is therefore the largest exponent of one variable that this
// code accepts. An input term with a larger one stops the run with an error:
// every product formed here is refused when it would pass it (poly_mul_owned,
// poly_mul_clone), and so is a power above max_pow_expand of the lowering. A
// polynomial that Singular returns with a larger exponent, which only a ring
// of few variables can hold, is refused as well (check_exponents).
//
// Singular's own computations (kStd, kNF) multiply polynomials that are all
// within the limit, and a product of theirs can still outgrow its field: from
// the generators a1 - a0^256 and a2 - a1^256, a basis has a2 - a0^65536. The
// guard below (install_exponent_guard) turns that into the same error.
inline constexpr unsigned long max_exponent = 65535UL; // 2^16 - 1

// Raised when a polynomial would pass max_exponent, and by the lowering for
// a power above its expansion limit. The run that raised it ends with this
// error, whoever catches it first: exponent_limit_exceeded() stays true for
// the rest of the process and main() raises the error again before it would
// print an answer.
class ExponentLimitError : public std::runtime_error
{
public:
    explicit ExponentLimitError(const std::string &message)
        : std::runtime_error(message) {}
};

// Every ExponentLimitError message starts with this text; a worker process
// reports the error to its parent as text only.
inline constexpr const char *exponent_limit_prefix = "exponent limit exceeded: ";

bool exponent_limit_exceeded() noexcept;
// The message of the first event, or the empty string.
std::string exponent_limit_message();
// Records the event without throwing; message is what() of the error.
void note_exponent_limit(const std::string &message);
// note_exponent_limit when text carries an ExponentLimitError message.
void note_exponent_limit_in(const std::string &text);
[[noreturn]] void throw_exponent_limit(const std::string &detail);

// Throws ExponentLimitError when an exponent of value is above max_exponent.
void check_exponents(poly value, ring R, const char *where);

// Makes an overflow inside Singular's own computations visible. With integer
// coefficients Singular 4.4.1 notices one only in a few cases during a
// Groebner basis computation, and never in a normal form. Both form every
// product "monomial times polynomial" through the ring's table of procedures
// (ring->p_Procs). This replaces the entries that do so (pp_Mult_mm,
// pp_mm_Mult, p_Mult_mm, p_mm_Mult, pp_Mult_mm_Noether, p_Minus_mm_Mult_qq
// and pp_Mult_Coeff_mm_DivSelectMult) by wrappers that first test whether a
// field of the exponent vector would overflow in the product (the test of
// Singular's p_LmExpVectorAddIsOk) and then call the original procedure. An
// overflow is recorded with note_exponent_limit; the computation goes on as
// before, and groebner, normal_form and lift (singular_dump.cpp) raise the
// error when Singular returns. A ring that Singular builds for itself during
// a call, as idLift does, is not covered.
// Call it once for a ring, after rComplete.
void install_exponent_guard(ring R);
// Throws ExponentLimitError when lhs * rhs has an exponent above max_exponent,
// that is, when for some variable the degrees of the two factors in it add up
// to more.
void check_product_exponents(poly lhs, poly rhs, ring R);

number num_from_si(long value, coeffs coefficients);
poly poly_from_mpz(const mpz_class &value, ring R);
poly poly_from_si(long value, ring R);
poly poly_one(ring R);

poly copy_poly_or_null(poly value, ring R);
void delete_poly_if_nonnull(poly &value, ring R);
void delete_polys(std::vector<poly> &values, ring R);

// Small transaction guard for lowering code.  Singular polynomials are raw
// pointers whose deletion also needs the owning ring, so std::unique_ptr is
// not a natural fit.  This guard keeps partially lowered expressions from
// leaking when a later child is unsupported or another C++ exception is
// raised.
class ScopedPolyOwner
{
    poly value_ = nullptr;
    ring ring_ = nullptr;

public:
    explicit ScopedPolyOwner(ring R, poly value = nullptr) noexcept
        : value_(value), ring_(R) {}
    ~ScopedPolyOwner();

    ScopedPolyOwner(const ScopedPolyOwner &) = delete;
    ScopedPolyOwner &operator=(const ScopedPolyOwner &) = delete;

    ScopedPolyOwner(ScopedPolyOwner &&other) noexcept;
    ScopedPolyOwner &operator=(ScopedPolyOwner &&other) noexcept;

    poly get() const noexcept { return value_; }
    poly release() noexcept;
    void reset(poly value = nullptr) noexcept;
};

class ScopedPolyVectorOwner
{
    std::vector<poly> values_;
    ring ring_ = nullptr;

public:
    explicit ScopedPolyVectorOwner(ring R) noexcept : ring_(R) {}
    ~ScopedPolyVectorOwner();

    ScopedPolyVectorOwner(const ScopedPolyVectorOwner &) = delete;
    ScopedPolyVectorOwner &operator=(const ScopedPolyVectorOwner &) = delete;

    std::vector<poly> &values() noexcept { return values_; }
    std::vector<poly> release() noexcept;
};

// lhs * rhs; both factors are consumed, also when the product is refused
// (check_product_exponents).
poly poly_mul_owned(poly lhs, poly rhs, ring R);
// lhs * rhs; the factors are kept. Refused like poly_mul_owned.
poly poly_mul_clone(poly lhs, poly rhs, ring R);
poly poly_mul_clone_or_zero(poly lhs, poly rhs, ring R);
poly poly_negate_owned(poly value, ring R);
poly poly_add_owned(poly lhs, poly rhs, ring R);
poly poly_sub_product_clone(poly base, poly multiplier, poly modulus, ring R);
poly build_eqmodP2_true_gen(poly difference,
                            poly first_multiplier,
                            poly first_modulus,
                            poly second_multiplier,
                            poly second_modulus,
                            ring R);

std::string poly_to_string(poly value, ring R);
std::string number_to_decimal_string(number value, ring R);
bool poly_equal(poly lhs, poly rhs, ring R);

} // namespace util::singular
