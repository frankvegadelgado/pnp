# Max-2SAT to Max-OrXor gadget

This repository contains Lean 4 definitions for Max-E3-SAT and Max-OrXor and a
machine-checked truth-table analysis of a three-clause reduction gadget.

## Global ORXOR barrier

The ORXOR predicate `P(x,y,z) = x OR (y XOR z)` accepts six of eight Boolean
inputs, so a uniform random assignment satisfies `3/4` of every distinct-
variable clause.  More importantly, the four accepting odd-parity inputs
`001`, `010`, `100`, and `111` are balanced and pairwise independent.  The
uniform distribution on them is therefore a balanced pairwise-independent
distribution supported by `P`.  Lean verifies the support fact as
`PNP.Identity.oddParity_satisfies`.

Under the approximation-resistance criterion of [Austrin and Mossel](https://arxiv.org/abs/0802.2300), this gives UGC-hardness of beating the random `3/4` value for unrestricted Max-CSP instances of this predicate.  Any approximation result above `3/4` must therefore use a narrower promise class.

For a source clause whose literal values are `x`, `y`, and `z`, introduce fresh
variables `a` and `b` and use the three Max-OrXor formulas

```
x ∨ (¬y ⊕ a)
y ∨ (a ⊕ b)
z ∨ (¬y ⊕ b)
```

The gadget optimum is three if `x ∨ y ∨ z` is true, and two otherwise.  Its
exact contribution is therefore `2 + 1[x ∨ y ∨ z]`.  With two fresh variables
per source clause, the corresponding instance-level relation is

```
OPT_ORXOR(ψ) = OPT_3SAT(φ) + 2m.
```

The previously stated equation
`3 OPT_3SAT(φ) = 3 OPT_ORXOR(ψ) + 2m` is incompatible with this gadget and is
not claimed here.

## Distinct-variable MAX-2SAT gadget

For a source clause `x OR y`, with distinct source variables and fresh `b`,
`u`, and `v`, use

```
x OR (y XOR b)
NOT b OR (u XOR v)
NOT b OR (u XOR NOT v)
```

For `b = false` the last two formulas are true; for `b = true` their XOR
parts are complementary, so exactly one is true.  The local optimum is
`2 + 1[x OR y]`.  Thus this distinct-variable construction has

```
OPT_ORXOR(psi) = OPT_2SAT(phi) + 2m.
```

If a MAX-2SAT assignment satisfies at least `47/50` of its optimum, completing
the gadget with `b = false` satisfies at least `147/150 = 0.98` of the target
optimum on this reduction image.  The arithmetic transfer is formalized as
`PNP.TwoSatDistinct.transfer_94_to_98`; it uses `OPT_2SAT ≤ m`.

## List-level score layer

`PNP.TwoSatDistinct.ListLevel` now aggregates the local gadget inequalities
over a list of clause evaluations.  `decoder_bound` proves that an arbitrary
target evaluation loses at most `2m` when fresh values are forgotten, and
`completion_score` proves that setting all fresh values to false realizes
exactly the baseline plus the decoded source score.  The remaining syntactic
task is to encode source clauses with genuinely fresh variable names and link
these score lists to `orOpt` and `oxOpt`.

## Repository layout

| Path | Content |
| --- | --- |
| `PNP/OrXor.lean` | Definitions of literals, clauses, OPT, averaging, and replication lemmas. |
| `PNP/Identity.lean` | Verified local gadget lemmas for the Max-3SAT and distinct-variable Max-2SAT gadgets. |
| `doc/paper.tex` | Short manuscript describing the gadget and its exact identity. |
| `doc/formalization.md` | Scope and formalization status. |
| `formalization.yaml` | Machine-readable project inventory. |

## Formalized result

`PNP.Identity.gadgetOpt_eq` proves, by exhaustive evaluation of the finite
truth table,

```
gadgetOpt x y z = 2 + Bool.toNat (x || y || z).
```

An instance-level theorem remains future work: it must define the encoding of
source variables and the two fresh variables attached to each clause, then
combine the independent local optima.  If target clauses must have pairwise
distinct variables, source clauses need the same distinctness condition.

## Toolchain

Lean `v4.35.0-rc2` with Mathlib tag `v4.35.0-rc2`.
