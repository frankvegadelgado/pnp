# Max-2SAT to Max-OrXor gadget — formalization notes

## Result

For Boolean values `x`, `y`, and `z` of the literals in one Max-E3-SAT clause,
use fresh Boolean variables `a` and `b` in the following Max-OrXor formulas:

1. `x ∨ (¬y ⊕ a)`;
2. `y ∨ (a ⊕ b)`;
3. `z ∨ (¬y ⊕ b)`.

Lean theorem `PNP.Identity.gadgetOpt_eq` proves

```
max_{a,b} score(x,y,z,a,b) = 2 + 1[x ∨ y ∨ z].
```

The proof is a kernel-checked exhaustive Boolean calculation.  The companion
lemmas `gadgetScore_le` and `exists_gadgetScore_eq` state the upper bound and
its attainability separately.

## Global ORXOR barrier

For `P(x,y,z) = x OR (y XOR z)`, the accepting odd-parity inputs are `001`,
`010`, `100`, and `111`.  Their uniform distribution has uniform one-bit
marginals and uniform two-bit marginals, and all four inputs satisfy `P`.
Lean checks the support implication in `PNP.Identity.oddParity_satisfies`.
The UGC approximation-resistance criterion of [Austrin and Mossel](https://arxiv.org/abs/0802.2300) then gives the external conclusion that unrestricted Max-CSP(`P`) is hard to approximate above its random value `3/4`.

Any algorithmic project above `3/4` must first state and use a narrower promise
class on which this direct predicate-hardness result does not apply.

## Consequence for an instance construction

If each source clause receives its own two fresh variables, its gadget
contributes two satisfied formulas unconditionally and one additional formula
exactly when the source clause is satisfied.  Thus the intended global
identity is

```
OPT_ORXOR(ψ) = OPT_3SAT(φ) + 2 |φ|.
```

This is the reverse of neither side of the former claimed identity
`3 OPT_3SAT = 3 OPT_ORXOR + 2m`; that former equation is false for this
gadget.  It also does not yield the former conditional `P = NP` argument.

## Scope

`PNP/OrXor.lean` formalizes the generic clause and OPT definitions and also
contains averaging and replication lemmas.  `PNP/Identity.lean` contains the
gadget theorem.  The repository does not yet formalize the list-level
construction, its auxiliary-variable encoding, or its running time.

To prove a target-side `Distinct` condition, the source Max-E3-SAT clauses
must themselves use three distinct variables; otherwise the displayed gadget
can repeat a variable within a target clause.

## Distinct-variable Max-2SAT gadget

For a source clause with distinct variables and literal values `x` and `y`,
take fresh `b`, `u`, and `v` and use:

1. `x OR (y XOR b)`;
2. `NOT b OR (u XOR v)`;
3. `NOT b OR (u XOR NOT v)`.

If `b` is false, the last two formulas are both true.  If `b` is true, their
XOR arguments are complementary, so exactly one is true.  Lean theorem
`PNP.TwoSatDistinct.gadgetOpt_eq` proves

```
max_{b,u,v} score(x, y, b, u, v) = 2 + 1[x OR y].
```

All three target formulas use three distinct variables.  A clause-by-clause
construction therefore has the intended identity

```
OPT_ORXOR(psi) = OPT_2SAT(phi) + 2 |phi|.
```

For the concrete `47/50 = 0.94` source ratio, Lean theorem
`PNP.TwoSatDistinct.transfer_94_to_98` proves the numerical implication

```
47 * source_value >= 50 * source_optimum
source_optimum <= m
------------------------------------------
150 * (source_value + 2m) >= 147 * (source_optimum + 2m).
```

Thus completion with `b = false` has ratio at least `147/150 = 0.98` on the
image of this particular reduction.  The repository does not yet formalize
the list-level encoding that connects these arithmetic variables to an
instance construction.

## List-level score aggregation and decoder

`PNP.TwoSatDistinct.ListLevel` formalizes the aggregation layer over a list of
five-value gadget evaluations.  Its theorem `decoder_bound` states that the
value of arbitrary target choices is at most `2m` plus the score obtained by
forgetting the fresh values.  Its theorem `completion_score` states that the
canonical completion `b = u = v = false` reaches exactly this baseline plus
the decoded source score.  `score_sandwich` packages both facts.

This is a list-level semantic result.  It does not yet allocate target
variable names, prove their freshness, or connect the semantic lists to the
repository's finite-type definitions of `orOpt` and `oxOpt`; those are the
remaining syntactic reduction obligations.

## Toolchain

Lean `v4.35.0-rc2` and Mathlib tag `v4.35.0-rc2`.
