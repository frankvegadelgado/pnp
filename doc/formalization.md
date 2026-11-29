# Max-3SAT to Max-OrXor clause gadget — formalization notes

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

## Toolchain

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

## Max-2SAT with a repeated-occurrence pin

For a source Max-2SAT clause with literal values `x` and `y`, introduce a
fresh variable `b` for that source clause and write:

1. `x OR (y XOR b)`;
2. `NOT b OR (NOT b XOR NOT b)`.

The second formula equals `NOT b`.  Lean theorem
`PNP.TwoSat.gadgetOpt_eq` proves

```
max_b score(x, y, b) = 1 + 1[x OR y].
```

Using a different fresh `b` for every one of `m` source clauses gives the
intended list-level equality

```
OPT_ORXOR(psi) = OPT_2SAT(phi) + |phi|.
```

This construction deliberately repeats `b`, so it is outside the
`WellFormed`-based three-quarters results in `PNP.OrXor`.  `WellFormed`
requires both `Distinct` and `NOT Tautological`; hence it explicitly excludes
`x OR (NOT x XOR x)`, which is tautological.
The equality also has an additive baseline, so it does not by itself preserve
multiplicative approximation ratios.  More precisely, an `r`-approximation
for Max-2SAT gives a `(1+r)/2`-approximation on the image of this reduction:
use its source assignment and set every fresh `b` to false.  Thus `r = 0.94`
gives `0.97` on this subclass.  No converse constant-ratio statement follows
from the additive identity without a separate lower bound on the source
optimum.  This does not establish a guarantee for all ORXOR instances, and
the repeated-variable pin is outside the distinct-variable three-quarters
theorem.

Lean `v4.35.0-rc2` and Mathlib tag `v4.35.0-rc2`.
