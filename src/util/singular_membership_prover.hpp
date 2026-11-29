#pragma once

#include <Singular/libsingular.h>

#include <chrono>
#include <cstddef>
#include <string>
#include <vector>

#include "util/logger.hpp"

namespace util::singular
{

struct GroebnerTiming
{
    std::size_t calls = 0;
    std::chrono::nanoseconds elapsed{0};
};

struct MembershipOptions
{
    bool preprocess = false;
    bool verify_preprocess = false;
    bool ideal_rewrite = false;
    // Disable textual normal-form materialization when callers only need the
    // membership bits. Verification may still materialize temporary strings
    // for diagnostics, but they are not retained in the result.
    bool return_normal_forms = true;
    // When set, the Groebner bases and normal forms are computed in this ring
    // instead of R. It must have the variables and the coefficient domain of
    // R; only the monomial order may differ, and membership does not depend
    // on it. Preprocessing and ideal rewriting still run in R. Requests sent
    // to worker processes do not carry this field.
    ring basis_ring = nullptr;
};

struct MembershipBatchResult
{
    std::vector<bool> membership;
    std::vector<std::string> normal_forms;
    bool used_preprocess = false;
    GroebnerTiming groebner;
};

// generators and targets are borrowed. All Singular objects created by this
// workflow are copied and owned internally. The ring must use integer (n_Z)
// coefficients and remain alive for the call. Like libSingular itself, this
// workflow mutates currRing and must not run concurrently with another
// in-process Singular workflow.
MembershipBatchResult prove_membership(
    const std::vector<poly> &generators,
    const std::vector<poly> &targets,
    ring R,
    const MembershipOptions &options,
    const std::string &label,
    util::Logger *log = nullptr);

// Shared implementation hooks for other Singular workflows such as lift.
// Inputs retain ownership unless explicitly described as owned.
namespace membership_detail
{

ideal ideal_from_owned_polys(std::vector<poly> &polys, ring R);

ideal timed_groebner(ideal input,
                     ring R,
                     const std::string &label,
                     GroebnerTiming &timing,
                     util::Logger *log = nullptr);

// basis_ring is MembershipOptions::basis_ring; null keeps the bases in R.
void verify_ideal_equality(const std::vector<poly> &raw_generators,
                           const std::vector<poly> &optimized_generators,
                           ring R,
                           const std::string &label,
                           GroebnerTiming &timing,
                           util::Logger *log = nullptr,
                           ring basis_ring = nullptr);

} // namespace membership_detail

} // namespace util::singular
