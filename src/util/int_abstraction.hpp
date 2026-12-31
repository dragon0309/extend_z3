#pragma once

#include <z3++.h>

#include <cstddef>
#include <string>
#include <vector>

namespace util::intabs
{

struct Abstraction
{
    std::vector<z3::expr> assertions; // one for each input assertion, in order
    std::size_t hidden = 0;           // distinct terms replaced by a constant
    std::size_t changed = 0;          // assertions that contained such a term
};

// Takes the Int constraints out of `assertions` (--no-int-constraints).
//
// Outside the eqP and eqmodP atoms, every term that is not Int itself but has
// an Int argument (a comparison, an equation, int2bv, ...) is replaced by a
// fresh constant of its sort; the same term always gets the same constant.
// A quantified formula that mentions Int is replaced as a whole. The Poly
// atoms, with the Int terms under their PConsts, stay as they are. Real
// counts as Int here.
//
// Every model of `assertions` extends to a model of the result, by giving each
// constant the value of its term, so an unsat answer carries over. A sat
// answer does not: the caller has to evaluate `assertions` in the model.
Abstraction hide_int_constraints(z3::context &context,
                                 const std::vector<z3::expr> &assertions);

// True for the name of a constant made by hide_int_constraints.
bool is_hidden_constant_name(const std::string &name);

} // namespace util::intabs
