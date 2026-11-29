# P=NP conditional on UGC: Max-2SAT to Max-OrXor gadget

This repository contains Lean 4 definitions for Max-E3-SAT and Max-OrXor and a
machine-checked truth-table analysis of a three-clause reduction gadget.

## Conditional consequence

The distinct-variable Max-2SAT gadget below maps a source instance with optimum
`O` and `m` clauses to an ORXOR instance of optimum `O + 2m`.  If a polynomial
algorithm achieved a global `123/125 = 0.984` approximation for distinct-variable
ORXOR, decoding its output would give a `941/1000 = 0.941` approximation for
distinct-variable Max-2SAT.  The arithmetic implication is formalized as
`PNP.TwoSatDistinct.reverse_transfer_984_to_941`.

Brakensiek, Huang, and Zwick establish the MAX-2SAT threshold
`β₂SAT ≈ 0.94016567` under UGC in [their paper](https://arxiv.org/abs/2310.12911).
Consequently, if the claimed OpenAI proof of UGC in [The Unique Games Theorem](https://github.com/openai/math/tree/main/preprints/The-Unique-Games-Theorem-September-23-2026) is correct, a global `0.984` approximation for the specified ORXOR problem would imply `P = NP`.  This repository does not provide such an ORXOR algorithm, the list-level reduction, or a verification of either external result.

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
not claimed here.  This Max-3SAT gadget is separate from the conditional
Max-2SAT consequence above.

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

Conversely, a global `123/125` ORXOR approximation yields a `941/1000`
MAX-2SAT approximation after decoding, provided the source clauses use
distinct variables.  The Lean arithmetic theorem takes as assumptions
`3m ≤ 4 OPT_2SAT`, the target approximation inequality, and the decoding loss
of at most `2m`.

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
