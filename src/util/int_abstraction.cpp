#include "util/int_abstraction.hpp"

#include <unordered_map>
#include <unordered_set>

namespace util::intabs
{
namespace
{

// Z3_mk_fresh_const names the constants "hidden_int!0", "hidden_int!1", ...
constexpr const char *kConstantPrefix = "hidden_int";

bool is_poly_atom(const z3::expr &e)
{
    const std::string name = e.decl().name().str();
    return name == "eqP" || name.rfind("eqmodP", 0) == 0;
}

bool mentions_int(const z3::expr &root)
{
    std::unordered_set<unsigned> seen;
    std::vector<z3::expr> pending{root};
    while (!pending.empty())
    {
        const z3::expr e = pending.back();
        pending.pop_back();
        if (!seen.insert(e.id()).second)
            continue;
        if (e.is_quantifier())
        {
            pending.push_back(e.body());
            continue;
        }
        if (e.is_arith())
            return true;
        if (e.is_app())
            for (unsigned i = 0; i < e.num_args(); ++i)
                pending.push_back(e.arg(i));
    }
    return false;
}

class Hider
{
public:
    explicit Hider(z3::context &context) : m_context(context) {}

    // Never called on an Int term: a term with an Int argument is replaced
    // before its arguments are visited.
    z3::expr rewrite(const z3::expr &e)
    {
        if (const auto found = m_rewritten.find(e.id());
            found != m_rewritten.end())
            return found->second;

        z3::expr result = e;
        if (!e.is_app())
        {
            if (mentions_int(e))
                result = hide(e);
        }
        else if (!is_poly_atom(e))
        {
            bool has_int_argument = false;
            for (unsigned i = 0; i < e.num_args() && !has_int_argument; ++i)
                has_int_argument = e.arg(i).is_arith();
            if (has_int_argument)
                result = hide(e);
            else
                result = rewrite_arguments(e);
        }
        m_rewritten.emplace(e.id(), result);
        return result;
    }

    std::size_t hidden() const { return m_hidden; }

private:
    z3::expr rewrite_arguments(const z3::expr &e)
    {
        z3::expr_vector arguments(m_context);
        bool changed = false;
        for (unsigned i = 0; i < e.num_args(); ++i)
        {
            const z3::expr argument = rewrite(e.arg(i));
            changed = changed || !z3::eq(argument, e.arg(i));
            arguments.push_back(argument);
        }
        return changed ? e.decl()(arguments) : e;
    }

    z3::expr hide(const z3::expr &e)
    {
        ++m_hidden;
        return z3::expr(m_context,
                        Z3_mk_fresh_const(m_context, kConstantPrefix,
                                          e.get_sort()));
    }

    z3::context &m_context;
    std::unordered_map<unsigned, z3::expr> m_rewritten; // by AST id
    std::size_t m_hidden = 0;
};

} // namespace

Abstraction hide_int_constraints(z3::context &context,
                                 const std::vector<z3::expr> &assertions)
{
    Hider hider(context);
    Abstraction result;
    result.assertions.reserve(assertions.size());
    for (const z3::expr &assertion : assertions)
    {
        result.assertions.push_back(hider.rewrite(assertion));
        if (!z3::eq(result.assertions.back(), assertion))
            ++result.changed;
    }
    result.hidden = hider.hidden();
    return result;
}

bool is_hidden_constant_name(const std::string &name)
{
    return name.rfind(std::string(kConstantPrefix) + "!", 0) == 0;
}

} // namespace util::intabs
