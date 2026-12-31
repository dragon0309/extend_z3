#pragma once

#include <cstddef>
#include <string>

namespace util::rangelift
{

// Parameters of the range-lifting prepass (work/rangelift_prepass_spec.md,
// section 5). The defaults are the ones of scripts/rangelift_prepass.py,
// except the number of rounds (4 there).
struct Options
{
    // Singular executable used for Groebner bases over the integers.
    std::string singular = "Singular";
    // At most this many rounds; a round that finds nothing new is the last
    // one. The mul_cor_32b products of input/multimod_cav25 need up to 7.
    std::size_t rounds = 7;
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

    // Bit uniqueness (named after the main case: equal bit sums give equal
    // bits). All off by default; --range-lift-uniq turns on the next four and
    // uniq_or_domains.
    // Elimination modulo n on the integer facts and the congruences not lifted
    // yet, the widest columns first; a row whose range fits is a new fact.
    bool uniq_linear = false;
    // An integer fact low + m*high = 0 with one value of the right class
    // modulo m in the range of low gives low = u and high = -u/m.
    bool uniq_radix = false;
    // The two steps above and the refutation of the negated congruences work
    // on polynomials rewritten with the alias classes (x - y = 0) and the fixed
    // atoms, with one column per monomial.
    bool uniq_alias = false;
    // Groebner bases of small blocks of the congruences not lifted yet and the
    // non-linear integer facts, without those the bounds already imply.
    bool uniq_small_gb = false;
    // The Groebner bases of the rounds (the existing local and global blocks)
    // leave out the facts in one atom that the bounds of the atom imply
    // (z^2 - z = 0 for z in [0, 1]).
    bool uniq_gb_skip_implied = false;
    // Atoms whose range has fewer than this many values + 1 are not eliminated.
    std::size_t uniq_elim_min_width = 2;
    // How many term counts get a block size of their own (then: all facts).
    std::size_t uniq_gb_tiers = 8;
    // Seconds for one Singular run of a small block, and for all of them.
    double uniq_gb_timeout = 20.0;
    double uniq_gb_total = 60.0;
    // The stage runs once, on a copy of the state, before the first round: a
    // contradiction is kept; otherwise everything it derived is dropped, and
    // the derivation and the facts for the solver are those of a run without
    // the stage. uniq_probe_seconds limits that run; its time is not taken
    // from the budget of the derivation.
    bool uniq_refute_only = false;
    double uniq_probe_seconds = 30.0;
    // A top-level disjunction of congruences that are all of degree 1 in the
    // same atom (or false): the atom lies in one of the classes. A bit written
    // as "v = 0 or v = 1 (mod n)" gets the bounds [0, 1] this way.
    bool uniq_or_domains = false;
    // Model search: with one prime modulus p and every atom an Int constant in
    // [0, p), assign the atoms in a random order; a congruence with one
    // unassigned atom is solved for it. A complete assignment is checked
    // against every assertion (the eqP / eqmodP1 atoms written out over the
    // integers) before it is given to the solver as the model.
    bool uniq_guess = false;
    double uniq_guess_seconds = 10.0;
    // The search runs for 0.25 s in any case; it goes on for
    // uniq_guess_seconds only when p has at most this many bits. (With a large
    // p the longer search found one model in 1,680 files and cost its whole
    // time on every file without a model.)
    std::size_t uniq_guess_long_bits = 20;
    // Case analysis, under the same preconditions: split on an atom with few
    // possible values, solve the equations that have one atom left when the
    // solution is unique, and give what is left of the assertions in each case
    // to a solver. Every case closed: no model. A case with a model: the model.
    bool uniq_enum = false;
    double uniq_enum_seconds = 60.0;
    // A congruence not lifted yet that has an atom x with the whole range of
    // residues, with coefficient +-1 and in no other term, defines x by the
    // rest. The definitions are substituted into the other congruences; a
    // result that passes Lemma 1 is an integer fact (kind "subst").
    bool uniq_defs = false;
    // Integer facts of degree 2 that are a product, P * L = M with P, L, M of
    // degree 1: with the linear facts and the bounds as a linear relaxation,
    // L >= 1 and |M| < L give P = 0, L >= 1 and M >= 1 give P >= 1, and so on.
    // Used only to show that a negated congruence N != 0 has no model
    // (N >= 1 and N <= -1 are both impossible); it adds no facts.
    bool uniq_products = false;
    double uniq_products_seconds = 10.0;
    // A top-level disjunction of congruences whose parts each fix one atom
    // (one value within its bounds) and are about more than one atom, the
    // form in which x*y = 0 is written: the stage runs once under each part;
    // a contradiction under every part is a contradiction. Nested at most 6
    // deep and 64 cases; no facts are kept.
    bool uniq_or_split = false;
    // Lifting only in the forms of CAV'24's BitSplit (its Sect. 4.3): a
    // congruence becomes an integer fact only when it is X - Y, X - c or
    // c - X (the equalities its sparse basis admits, isEq), or a difference of
    // two bit sums plus a constant (sum 2^i X_i - sum 2^j Y_j + c, every X_i
    // and Y_j with bounds within [0, 1], no exponent twice on a side: its
    // extraProp turns equal bit sums into equal bits, and a bit sum equal to
    // a constant into the bits of the constant). The radix split uses only
    // integer facts of these forms. Every other lift (Lemma 1 of CAV'25 on any
    // polynomial whose range fits) is left out.
    bool bitsum_lift_only = false;
    // The disjunctions of --range-lift-or-domains, but only "x = 0 or x = 1"
    // (every class 0 or 1): the bit constraints that cvc5, the solver of
    // CAV'24, turns into x * x = x before solving (its --ff-disjunctive-bit,
    // off by default: "leave disjunctive bit constraints (or (= x 1) (= x 0))
    // alone; otherwise, preprocess to (= (* x x) x)"). --range-lift-or-bits
    // sets this and uniq_or_domains.
    bool uniq_or_bits_only = false;

    bool uniq_any() const
    {
        return uniq_linear || uniq_radix || uniq_alias || uniq_small_gb || uniq_gb_skip_implied ||
               uniq_or_domains || uniq_guess || uniq_enum || uniq_defs || uniq_products || uniq_or_split ||
               bitsum_lift_only;
    }
};

} // namespace util::rangelift
