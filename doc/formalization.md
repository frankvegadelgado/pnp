# A Distinct-Variable MAX-XOROR Gadget and a Conditional P = NP Consequence — formalization notes

## Main result

Theorem `thm:main`: **if there is a polynomial-time many-one reduction from satisfiability to the family `F` of MAX-XOROR instances `Ξ(Φ)` mapping satisfiable formulas to `OPT(Ξ) ≥ y|Ξ|` and unsatisfiable ones to `OPT(Ξ) ≤ n|Ξ|`, with `n < 0.977·y`, then `P = NP`.** `Ξ(Φ)` replaces each clause `(ℓ₁, ℓ₂, ℓ₃)` of a MAX NAE-3SAT instance `Φ` by `a ∨ (ℓ₁ ⊕ ℓ₂)`, `b ∨ (ℓ₂ ⊕ ℓ₃)`, `c ∨ (ℓ₃ ⊕ ℓ₁)`, `¬c ∨ (a ⊕ b)` with `a, b, c` literals (either sign) of three distinct fresh variables.

## Background cited, not formalized

Håstad's *Some Optimal Inapproximability Results* (JACM, 2001, Theorem 6.14 / Section 6.3) establishes the optimal $3/4$ approximation-resistance threshold for general distinct-variable MAX-XOROR (`x₁ ∨ (x₂ ⊕ x₃)`, which accepts $6$ of $8$ triples and contains the odd-parity set $S = \{(0,0,1),(0,1,0),(1,0,0),(1,1,1)\}$ supporting a uniform pairwise-independent distribution $\mu$ in Håstad's folded Long Code PCP verifier). Proposition `prop:distinct` (formalized at the single-gadget level by `PNP.Gadget.gadget_distinct`) proves that the fresh literals ensure every target clause uses three distinct variables. Proposition `prop:hastad_coverage` (proved in the manuscript, not formalized in Lean) verifies that every instance in `F` satisfies Håstad's syntactic preconditions (three distinct variables per clause and free literal polarity) while showing quantitatively that any gap reduction into `F` matching Håstad's `(1 - ε)` versus `(3/4 + ε)` threshold for `0 < ε < 0.227 / 1.977 ≈ 0.1148` satisfies `n < 0.977·y`. Håstad's general worst-case theorem does not establish the structured-image restriction of the gap hypothesis on `F`.

## Chain

1. **Gadget (Lean):** for every Boolean values of the three literals the maximum over `a, b, c` of the number of satisfied clauses is `3` if the literals are equal and `4` otherwise (`PNP.Gadget.nae_gadget_value`, `PNP.Public.nae_gadget_value`).
2. **Distinct variables (Lean for single gadget):** when `x, y, z, a, b, c` are on six distinct variables, each of the four gadget clauses is on three distinct variables (`PNP.Gadget.gadget_distinct`, supporting Proposition `prop:distinct`).
3. **Composition (not in Lean):** `OPT(Ξ(Φ)) = 3m + OPT(Φ)`, and every assignment of `Φ` extends to one of `Ξ(Φ)` with value `3m + val` (`Lemma lem:comp`).
4. **BHPZ (cited, not in Lean):** a polynomial-time algorithm of ratio `ρ ≈ 0.9089 ≥ 0.908` for MAX NAE-3SAT (`Theorem thm:alg`).
5. **Ratio on `F` (inequality in Lean):** the ratio is `(3 + ρx)/(3 + x) ≥ (3 + ρ)/4 ≥ 0.977`, `x = OPT(Φ)/m ≤ 1` (`PNP.Gadget.ratio_lower`, `PNP.Gadget.family_ratio`, and their `PNP.Public` counterparts).
6. **Precondition & $3/4$ comparison (not in Lean):** Proposition `prop:hastad_coverage` verifies in the manuscript that instances in `F` satisfy Håstad's distinct-variable and free-polarity preconditions and that Håstad's `(1 - ε)` vs. `(3/4 + ε)` parameters satisfy `n < 0.977·y` for `0 < ε < 0.227 / 1.977`.
7. **Separation (comparison in Lean):** `n < 0.977·y` gives `n < r·y` for every `r ≥ 0.977` (`PNP.Gadget.decide_gap`, `PNP.Public.decide_gap`), so the algorithm decides the gap problem.

## Proved in Lean vs. Comparator Scope

| Paper | Module | Declaration | Checked by `comparator.json` |
|---|---|---|---|
| Lemma `lem:gadget` | `PNP.Gadget` / `PNP.Public` | `nae_gadget_value` | Yes (`PNP.Public.nae_gadget_value`) |
| Proposition `prop:distinct` (single gadget) | `PNP.Gadget` | `gadget_distinct` (`Distinct`, `gadgetClauses`) | No (proved in `PNP.Gadget`, excluded from `comparator.json`) |
| Proposition `prop:ratio` (inequality) | `PNP.Gadget` / `PNP.Public` | `ratio_lower`, `family_ratio` | Yes (`PNP.Public.ratio_lower`, `PNP.Public.family_ratio`) |
| Theorem `thm:main` (comparison) | `PNP.Gadget` / `PNP.Public` | `decide_gap` | Yes (`PNP.Public.decide_gap`) |

`comparator.json` checks the four public declarations in namespace `PNP.Public` (`Challenge.lean` imports only Mathlib and `Solution.lean` proves those four statements from `PNP.Gadget`). `PNP.Gadget.gadget_distinct` is proved in `PNP/Gadget.lean` and type-checked by `lake build`, but is not among the declarations compared by `lake comparator`. Proposition `prop:hastad_coverage` is proved in `doc/paper.tex` and is not formalized in Lean.

## Hypotheses

- **Cited, not proved here:** the algorithm of Brakensiek–Huang–Potechin–Zwick for MAX NAE-3SAT, and Håstad's $3/4$ approximation resistance for worst-case MAX-XOROR.
- **Not established:** NP-hardness of the gap problem restricted to the structured image family `F` stated in Theorem `thm:main`.

## Toolchain

Lean `v4.35.0-rc2` and Mathlib tag `v4.35.0-rc2`.