#pragma once

#include <z3++.h>

#include <cstddef>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "util/logger.hpp"
#include "util/range_lift_options.hpp"

namespace util::rangelift
{

// Range lifting (work/rangelift_prepass_spec.md; reference implementation
// scripts/rangelift_prepass.py).
//
// A top-level fact A = B (mod n) whose difference has a value range inside
// (-n, n) holds over the integers. The prepass finds such differences with
// interval bounds and Groebner bases over Z, and returns them as
// (eqP <poly> (PConst 0)) assertions; every one of them holds in every model
// of the top-level facts, so adding them keeps the set of models.

struct Stats
{
    bool gated = false;
    std::size_t eq_facts = 0;
    std::size_t mod_facts = 0;
    std::size_t usable_eq_facts = 0;
    std::size_t usable_mod_facts = 0;
    std::size_t skipped_facts = 0;
    std::size_t inequalities = 0;
    std::size_t static_facts = 0;
    std::size_t bound_facts = 0;
    std::size_t gb_facts = 0;
    std::size_t redundant = 0;
    std::size_t lp_bounds = 0;
    std::size_t root_bounds = 0;
    // top-level disjunctions of comparisons, and the parts of them shown
    // infeasible by the relaxation
    std::size_t disjunctions = 0;
    std::size_t refuted_parts = 0;
    // top-level negated congruences, and those the linear facts contradict
    std::size_t negated = 0;
    std::size_t refuted_negated = 0;
    std::size_t case_splits = 0;
    std::size_t case_facts = 0;
    std::size_t rounds = 0;
    std::size_t singular_runs = 0;
    std::size_t singular_timeouts = 0;
    std::size_t singular_failures = 0;
    // bit uniqueness (--range-lift-linear, -radix, -alias, -small-gb): the
    // facts of each kind (also counted in gb_facts), the blocks given to
    // Singular, and the passes of the stage
    std::size_t uniq_linear_facts = 0;
    std::size_t uniq_radix_facts = 0;
    std::size_t uniq_gb_facts = 0;
    std::size_t uniq_gb_blocks = 0;
    std::size_t uniq_rounds = 0;
    // the prepass derived 1 = 0: the top-level facts have no model
    bool infeasible = false;
    double seconds = 0.0;
};

// The linear relaxation runs in a fresh process of the executable
// (`<executable> <flag> <file>`): main() must call child_mode() before
// anything else touches z3, and return exit_code when it returns true.
inline constexpr const char *lp_child_flag = "--range-lift-lp-child";
bool child_mode(int argc, char **argv, int &exit_code);
int run_lp_child(const char *path);

class Prepass
{
public:
    Prepass(z3::context &context, const std::vector<z3::expr> &assertions,
            Options options, util::Logger &log);
    ~Prepass();
    Prepass(const Prepass &) = delete;
    Prepass &operator=(const Prepass &) = delete;

    std::vector<z3::expr> derive();

    const Stats &stats() const;
    std::string summary() const;

    // --range-lift-guess: a model of the assertions was found and checked.
    // model() gives a value for every constant; the assertions (c = value)
    // have this model only.
    bool has_model() const;
    const std::vector<std::pair<z3::expr, z3::expr>> &model() const;

private:
    struct Impl;
    std::unique_ptr<Impl> impl_;
};

} // namespace util::rangelift
