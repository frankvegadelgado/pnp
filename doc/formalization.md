# P = NP conditional on the NP-hardness of MAX-XOROR instances obtained from MAX NAE-3SAT — formalization notes

## Main result

Theorem `thm:main`: **if there is a polynomial-time many-one reduction from satisfiability to the family `F` of MAX-XOROR instances `Ξ(Φ)` mapping satisfiable formulas to `OPT(Ξ) ≥ y|Ξ|` and unsatisfiable ones to `OPT(Ξ) ≤ n|Ξ|`, with `n < 0.977·y`, then `P = NP`.** `Ξ(Φ)` replaces each clause `(ℓ₁, ℓ₂, ℓ₃)` of a MAX NAE-3SAT instance `Φ` by `a ∨ (ℓ₁ ⊕ ℓ₂)`, `b ∨ (ℓ₂ ⊕ ℓ₃)`, `c ∨ (ℓ₃ ⊕ ℓ₁)`, `¬c ∨ (a ⊕ b)` with `a, b, c` literals (either sign) of three distinct fresh variables.

## Chain

1. **Gadget (Lean):** for every Boolean values of the three literals the maximum over `a, b, c` of the number of satisfied clauses is `3` if the literals are equal and `4` otherwise (`nae_gadget_value`).
2. **Composition (not in Lean):** `OPT(Ξ(Φ)) = 3m + OPT(Φ)`, and every assignment of `Φ` extends to one of `Ξ(Φ)` with value `3m + val`.
3. **BHPZ (cited, not in Lean):** a polynomial-time algorithm of ratio `ρ ≈ 0.9089 ≥ 0.908` for MAX NAE-3SAT.
4. **Ratio on `F` (inequality in Lean):** the ratio is `(3 + ρx)/(3 + x) ≥ (3 + ρ)/4 ≥ 0.977`, `x = OPT(Φ)/m ≤ 1` (`ratio_lower`, `family_ratio`).
5. **Separation (comparison in Lean):** `n < 0.977·y` gives `n < r·y` for every `r ≥ 0.977` (`decide_gap`), so the algorithm decides the gap problem.

## Proved in Lean

| Paper | Module | Theorems |
|---|---|---|
| Lemma `lem:gadget` | Gadget | `nae_gadget_value` |
| Proposition `prop:ratio` (inequality) | Gadget | `ratio_lower`, `family_ratio` |
| Theorem `thm:main` (comparison) | Gadget | `decide_gap` |
| Distinct variables in the gadget clauses | Gadget | `gadget_distinct` (`Distinct`, `gadgetClauses`) |

`comparator.json` lists the public versions (namespace `PNP.Public`) of these theorems; `Challenge.lean` imports only Mathlib and `Solution.lean` proves the same statements from the project module.

## Hypotheses

- **Cited, not proved here:** the algorithm of Brakensiek–Huang–Potechin–Zwick for MAX NAE-3SAT.
- **Not established:** NP-hardness of the gap problem on `F` stated in Theorem `thm:main`.

## Toolchain

Lean `v4.35.0-rc2` and Mathlib tag `v4.35.0-rc2`.
