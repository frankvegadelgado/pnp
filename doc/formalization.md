# A Distinct-Variable MAX-XOROR Gadget and a Conditional P = NP Consequence — formalization notes

## Main result

Theorem `thm:main`: **if there is a polynomial-time many-one reduction from satisfiability to the family `F` of MAX-XOROR instances `Ξ(Φ)` mapping satisfiable formulas to `OPT(Ξ) ≥ y|Ξ|` and unsatisfiable ones to `OPT(Ξ) ≤ n|Ξ|`, with `n < 0.977·y`, then `P = NP`.** `Ξ(Φ)` replaces each clause `(ℓ₁, ℓ₂, ℓ₃)` of a MAX NAE-3SAT instance `Φ` by `a ∨ (ℓ₁ ⊕ ℓ₂)`, `b ∨ (ℓ₂ ⊕ ℓ₃)`, `c ∨ (ℓ₃ ⊕ ℓ₁)`, `¬c ∨ (a ⊕ b)` with `a, b, c` literals (either sign) of three distinct fresh variables.

## Background cited, not formalized

Håstad's *Some Optimal Inapproximability Results* (JACM, 2001, Theorem 6.14 / Section 6.3) establishes the optimal $3/4$ approximation-resistance threshold for general distinct-variable MAX-XOROR (`x₁ ∨ (x₂ ⊕ x₃)`, which accepts $6$ of $8$ triples and contains the odd-parity set $S = \{(0,0,1),(0,1,0),(1,0,0),(1,1,1)\}$ supporting a uniform pairwise-independent distribution $\mu$ in Håstad's folded Long Code PCP verifier). Proposition `prop:distinct` (formalized by `PNP.Gadget.gadget_distinct` for one gadget and by `PNP.Gadget.xi_distinct` for every clause of `Ξ(Φ)`) proves that the fresh literals ensure every target clause uses three distinct variables, for every choice of signs. Proposition `prop:hastad_coverage` verifies that every instance in `F` satisfies Håstad's syntactic preconditions (three distinct variables per clause, formalized by `xi_distinct`, and free literal polarity, formalized by `distinct_polarity_free`) while showing quantitatively that any gap reduction into `F` matching Håstad's `(1 - ε)` versus `(3/4 + ε)` threshold for `0 < ε < 0.227 / 1.977 ≈ 0.1148` satisfies `n < 0.977·y` (`ratio_three_quarters`, `hastad_threshold_iff`, `hastad_gap_decides`, `floor_three_quarters`).

## Chain

1. **Gadget (Lean):** for every Boolean values of the three literals the maximum over `a, b, c` of the number of satisfied clauses is `3` if the literals are equal and `4` otherwise (`PNP.Gadget.nae_gadget_value`, `PNP.Public.nae_gadget_value`).
2. **Distinct variables and free polarity (Lean):** when `x, y, z, a, b, c` are on six distinct variables, each of the four gadget clauses is on three distinct variables (`PNP.Gadget.gadget_distinct`). If every clause of `Φ` is on three distinct variables, every clause of `Ξ(Φ)` is, for every choice of the signs of the source and fresh literals (`PNP.Gadget.xi_distinct`, Proposition `prop:distinct`), each block has four clauses (`PNP.Gadget.xiBlock_length`), and being `Distinct` does not depend on the signs (`PNP.Gadget.distinct_polarity_free`).
3. **Composition (Lean):** `val(Ξ(Φ), τ) ≤ 3m + val(Φ, σ)` for the restriction `σ` of `τ`, every assignment `σ` of `Φ` extends to one of `Ξ(Φ)` with value `3m + val(Φ, σ)`, and `OPT(Ξ(Φ)) = 3m + OPT(Φ)` (`PNP.Semantics.xiVal_le`, `exists_extension`, `opt_identity`; `Lemma lem:comp`).
4. **BHPZ (cited hypothesis in Lean):** the ratio guarantee `ρ ≈ 0.9089 ≥ 0.908` for MAX NAE-3SAT is the hypothesis `PNP.Cited.NaeRatio ρ A` (`Theorem thm:alg`); polynomial running time is not formalized.
5. **Ratio on `F` (Lean):** an assignment of `Φ` of value at least `ρ·OPT(Φ)`, `ρ ≥ 0.908`, extends to an assignment of `Ξ(Φ)` of value at least `0.977·OPT(Ξ(Φ))` (`PNP.Semantics.ratio_on_image`, `Proposition prop:ratio`), through `(3 + ρx)/(3 + x) ≥ (3 + ρ)/4 ≥ 0.977`, `x = OPT(Φ)/m ≤ 1` (`PNP.Gadget.ratio_lower`, `PNP.Gadget.family_ratio`, and their `PNP.Public` counterparts).
6. **Precondition & $3/4$ comparison (Lean):** Proposition `prop:hastad_coverage`: the distinct-variable and free-polarity properties of step 2, and `n ≤ (3/4)·y` with `y > 0` gives `n < 0.977·y` (`PNP.Gadget.ratio_three_quarters`); `3/4 + ε < 0.977·(1 - ε)` exactly when `ε < 0.227 / 1.977` (`PNP.Gadget.hastad_threshold_iff`), so an algorithm of ratio `r ≥ 0.977` separates `1 - ε` from `3/4 + ε` (`PNP.Gadget.hastad_gap_decides`); the baseline `3m` is `3/4` of the `4m` clauses (`PNP.Gadget.floor_three_quarters`).
7. **Separation (Lean):** `n < 0.977·y` gives `n < r·y` for every `r ≥ 0.977` (`PNP.Gadget.decide_gap`, `PNP.Public.decide_gap`). With the hypothesis `PNP.Cited.GapReduction` (the MAX-XOROR Gap-Hardness Hypothesis on `F`, not established), `PNP.Cited.main_decides` shows that for every `f` there is an assignment `τ` of `Ξ(Φ_f)` such that `f` is satisfiable exactly when `τ` has value at least `0.977·y·|Ξ|`. The conclusion `P = NP` (polynomial running time of the reduction and of the algorithm, NP-hardness) is not formalized.

## Proved in Lean vs. Comparator Scope

| Paper | Module | Declaration | Checked by `comparator.json` |
|---|---|---|---|
| Lemma `lem:gadget` | `PNP.Gadget` / `PNP.Public` | `nae_gadget_value` | Yes (`PNP.Public.nae_gadget_value`) |
| Proposition `prop:distinct` (single gadget) | `PNP.Gadget` / `PNP.Public` | `gadget_distinct` (`Distinct`, `gadgetClauses`) | Yes (`PNP.Public.gadget_distinct`) |
| Proposition `prop:distinct` (every clause of `Ξ(Φ)`) | `PNP.Gadget` / `PNP.Public` | `xi_distinct`, `xiBlock_length` (`Target`, `liftLit`, `freshLit`, `xiBlock`) | Yes (`PNP.Public.image_distinct`, `PNP.Public.image_block_length`) |
| Proposition `prop:hastad_coverage` (free polarity) | `PNP.Gadget` / `PNP.Public` | `distinct_polarity_free` | Yes (`PNP.Public.polarity_free`) |
| Proposition `prop:hastad_coverage` (threshold) | `PNP.Gadget` / `PNP.Public` | `ratio_three_quarters`, `hastad_threshold_iff`, `hastad_gap_decides`, `floor_three_quarters` | Yes (the four `PNP.Public` counterparts) |
| Lemma `lem:comp` (1), (2), (3) | `PNP.Semantics` / `PNP.Public` | `xiVal_le`, `exists_extension`, `opt_identity` (`litVal`, `naeClause`, `naeVal`, `xorOrClause`, `xiBlockVal`, `xiVal`, `restrict`, `NaeOpt`, `XiOpt`) | Yes (`PNP.Public.comp_upper`, `PNP.Public.comp_extend`, `PNP.Public.comp_opt`) |
| Proposition `prop:ratio` (ratio on `Ξ(Φ)`) | `PNP.Semantics` / `PNP.Public` | `ratio_on_image` | Yes (`PNP.Public.ratio_on_image`) |
| Proposition `prop:ratio` (inequality) | `PNP.Gadget` / `PNP.Public` | `ratio_lower`, `family_ratio` | Yes (`PNP.Public.ratio_lower`, `PNP.Public.family_ratio`) |
| Theorem `thm:main` (comparison) | `PNP.Gadget` / `PNP.Public` | `decide_gap` | Yes (`PNP.Public.decide_gap`) |
| Theorem `thm:main` (combinatorial core) | `PNP.Cited` / `PNP.Public` | `main_decides` (`NaeRatio`, `GapReduction`) | Yes (`PNP.Public.main_decides`) |

`comparator.json` checks the seventeen public declarations in namespace `PNP.Public` (`Challenge.lean` imports only Mathlib, contains the definitions and proofs of `PNP/Gadget.lean`, `PNP/Semantics.lean` and `PNP/CitedResults.lean` in the namespaces `PNP.Gadget`, `PNP.Semantics` and `PNP.Cited`, and `Solution.lean` proves the same statements from those modules). The identification of Håstad's syntactic preconditions with the properties proved in Lean is a matter of the manuscript, and Håstad's theorem is cited.

## Hypotheses

- **Cited, stated as a hypothesis in Lean (`PNP/CitedResults.lean`):** the ratio guarantee of the algorithm of Brakensiek–Huang–Potechin–Zwick for MAX NAE-3SAT (`NaeRatio`); its polynomial running time is not formalized.
- **Cited, not stated in Lean:** Håstad's $3/4$ approximation resistance for worst-case MAX-XOROR; the arithmetic comparing its parameters with `0.977` is in `PNP.Gadget`.
- **Not established, stated as a hypothesis in Lean:** the gap reduction into the structured image family `F` of Theorem `thm:main` (`GapReduction`); polynomial running time and NP-hardness are not formalized.
- **Not formalized:** the class equality `P = NP`.

## Toolchain

Lean `v4.35.0-rc2` and Mathlib tag `v4.35.0-rc2`.