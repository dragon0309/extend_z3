#pragma once

#include <cstddef>
#include <string>

namespace util::rangelift
{

// Parameters of the range-lifting prepass (work/rangelift_prepass_spec.md,
// section 5). The defaults are the ones of scripts/rangelift_prepass.py.
struct Options
{
    // Singular executable used for Groebner bases over the integers.
    std::string singular = "Singular";
    std::size_t rounds = 4;
    // Constants that multiply a single atom, tried as extra moduli.
    std::size_t aux_moduli = 8;
    std::size_t local_depth = 2;
    std::size_t max_gb_vars = 400;
    // Seconds per Singular run: local ideals / whole system and redundancy checks.
    double gb_timeout = 30.0;
    double global_gb_timeout = 10.0;
    std::size_t batch = 50;
    // Seconds for the whole derivation.
    double budget = 120.0;
    std::size_t max_facts = 2000;
    // Bounds from the linear relaxation (seconds per round; 0 disables), for
    // at most this many atoms.
    double lp_timeout = 10.0;
    // Seconds for the quick probes after every round.
    double lp_probe_timeout = 5.0;
    std::size_t lp_max_atoms = 5000;
    // Case splits on atoms with two possible values (at most this many atoms;
    // 0 disables), each case with this many rounds and seconds, all of them
    // within case_budget seconds.
    std::size_t case_splits = 4;
    std::size_t case_rounds = 2;
    double case_timeout = 5.0;
    double case_budget = 30.0;
    // Debugging aid: append every LP relaxation to this file.
    std::string lp_dump;
    bool keep_redundant = false;
    // Also give each derived fact to the main solver as a native Int equation
    // (the sum of coeff * atoms = 0), next to its eqP atom.
    bool native_facts = false;
    // Give each derived fact as an eqP atom. --range-lift-int-facts-only sets
    // this to false and native_facts to true: a fact whose atoms are all Int is
    // then given only as the native equation; any other fact keeps its eqP.
    bool eqp_facts = true;
    // Singular processes at a time.
    std::size_t jobs = 8;
    // Address-space limit of every Singular process in MiB (0: none). A run
    // over the limit fails, like a timeout: no facts from it.
    std::size_t singular_mem_mb = 0;
    // All moduli of a round in one parallel step; otherwise one modulus after
    // the other, each seeing the facts of the previous ones (the reference
    // implementation).
    bool parallel_moduli = true;
    // Do nothing unless there is a top-level eqmod fact with a constant modulus.
    bool require_mod_facts = true;

    // Bounds of the Int constants inferred from the native Int constraints
    // (equations, ite definitions, or-domains, comparisons) before the facts
    // are classified; only for inputs with an Int constant.
    bool int_infer = true;
    // An ite branch evaluated under its condition (otherwise: the hull).
    bool int_infer_cond = true;
    // A disjunction whose parts are all false in the inferred ranges is a
    // contradiction.
    bool int_disj_refute = true;
    std::size_t int_infer_rounds = 200;
    // Time limit of the Int work: the expansion of the native Int constraints
    // into polynomials and the bound inference. It is counted from the start
    // of the collection of the facts (the expansion of the eqP / eqmod facts
    // runs in that time as well). Past it, nothing is inferred any more, and a
    // native term is expanded only within a small work budget (0: from the
    // start).
    double int_infer_seconds = 10.0;
    // Refute the negated congruences with the candidates of every Groebner
    // stage before their redundancy check, and stop the derivation at a
    // contradiction: "on", "off", or "auto" (only for inputs with an Int
    // constant).
    std::string early_refute = "auto";
};

} // namespace util::rangelift
