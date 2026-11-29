# P=NP conditional on UGC — formalization notes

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

## Conditional P=NP consequence

The reverse calculation requires a global ORXOR approximation, rather than an
approximation only on this reduction image.  Let `O` be the source optimum,
`A` the ORXOR value returned by such an algorithm, and `S` the value after
decoding.  For distinct-variable two-clauses, `3m <= 4O`.  The following
fully formalized arithmetic statement is
`PNP.TwoSatDistinct.reverse_transfer_984_to_941`:

```
3m <= 4O
123 (O + 2m) <= 125 A
A <= S + 2m
-----------------
941 O <= 1000 S.
```

Thus a global `123/125 = 0.984` approximation for distinct-variable ORXOR
would yield a `941/1000 = 0.941` approximation for the indicated MAX-2SAT
class.  More generally, the decoded ratio is at least `(11 alpha - 8) / 3`;
it exceeds the UGC MAX-2SAT threshold `beta_2SAT approximately 0.94016567`
when `alpha > (8 + 3 beta_2SAT) / 11 approximately 0.98368155`.

The complexity consequence is conditional on four external or unfinished
components: the MAX-2SAT UGC-hardness theorem of [Brakensiek, Huang, and
Zwick](https://arxiv.org/abs/2310.12911) applying to this distinct-variable
source class; the claimed OpenAI proof of UGC in [The Unique Games
Theorem](https://github.com/openai/math/tree/main/preprints/The-Unique-Games-Theorem-September-23-2026)
being correct; a polynomial-time list-level gadget construction and decoder;
and a polynomial-time global `0.984` ORXOR approximation algorithm.  Under
all four assumptions, the `0.941` approximation exceeds the cited UGC
threshold, yielding `P = NP`.  Only the local Boolean identities and the
displayed arithmetic are currently Lean-checked.

## Toolchain

Lean `v4.35.0-rc2` and Mathlib tag `v4.35.0-rc2`.
