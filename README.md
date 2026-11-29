# Max-SAT to Max-OrXor clause gadgets

This repository contains Lean 4 definitions for Max-E3-SAT and Max-OrXor and a
machine-checked truth-table analysis of a three-clause reduction gadget.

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
not claimed here.  In particular, this development does not claim a proof that
`P = NP`.

## Max-2SAT gadget with repeated occurrences

For a Max-2SAT clause `x OR y`, give that clause its own fresh variable `b`
and emit

```
x OR (y XOR b)
NOT b OR (NOT b XOR NOT b)
```

The second formula is `NOT b`.  The local optimum is exactly
`1 + 1[x OR y]`.  Thus, when repeated occurrences inside an ORXOR formula
are allowed and each source clause gets a separate `b`, the instance-level
identity is

```
OPT_ORXOR(psi) = OPT_2SAT(phi) + m.
```

This additive baseline does not transfer a multiplicative approximation ratio:
recovering the Max-2SAT score requires subtracting `m` from the target score.
There is a quantified forward transfer.  A ratio `r` Max-2SAT solution,
completed with every `b = false`, has target ratio at least `(1 + r) / 2` on
this reduction's image; hence `r = 0.94` gives `0.97` on that subclass.
There is no converse constant-ratio statement from this additive identity
without an independently established lower bound on the source optimum.

This fact does not transfer either an algorithm or hardness result to all ORXOR
instances: this reduction's pinning clause repeats `b` and is outside the
distinct-variable variant.  In fact,
The distinct-variable theorems now use the explicit `WellFormed` condition:
it requires both `Distinct` and `NOT Tautological`.  In particular,
`x OR (NOT x XOR x)` is excluded as a tautological ORXOR formula.

## Repository layout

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

It is formalized as `PNP.TwoSatDistinct.gadgetOpt_eq`.

| Path | Content |
| --- | --- |
| `PNP/OrXor.lean` | Definitions of literals, clauses, OPT, averaging, and replication lemmas. |
| `PNP/Identity.lean` | Verified local gadget lemmas for the Max-3SAT and repeated-occurrence Max-2SAT gadgets. |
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
