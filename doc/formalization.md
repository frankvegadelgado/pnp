# Formalization notes

This document states what the Lean development proves, what it takes from the literature, and what it does not touch.

## Main result

Theorem `thm:mmm-main`: **UGC + the Brakensiek–Huang–Zwick hard distribution + cubic edge domination (minimum maximal matching) + violation-preserving realization ⟹ P = NP**, assuming the BHZ matching-hardness construction with `c ≥ 229/250` and `s ≤ 0.95398 c`, and a polynomial map `Ψ ↦ G_Ψ` into connected cubic graphs with `μ(G_Ψ) = λ Viol(Ψ)`, where `λ` is a fixed, effectively known positive rational constant.

Lean proves the arithmetic of the implication in `PNP.CitedResults`: `bhz_violation_gap_above_cubic_mmm` (`(25/18)(1 - 229/250) < 1 - 0.95398 · 229/250`, the crossing `eq:mmm-crossing`), `bhz_violation_gap_above_cubic_mmm_with_slack` (the same crossing with the explicit rational loss `η = 1/1000`), and `mmm_yes_below_no_threshold` (from `r(1 - c) < 1 - s` and `A ≤ r λ (1 - c) K` with `λ, K > 0`, the output satisfies `A < λ(1 - s)K`). The specialized theorem `bhz_mmm_yes_below_no_threshold_with_slack` combines the certified slack with the decision inequality. The Unique Games Conjecture and the BHZ hardness theorem are not formalized.

## Implication for P = NP

The chain proved or assumed in this repository is:

1. **UGC + the BHZ hardness theorem (cited):** for `c, s` with `s ≤ 0.95398 c` it is NP-hard to distinguish `OPT ≥ cK` from `OPT ≤ sK` for MAX CSP over `{x ∨ y, ¬x}`.
2. **(H1)** `c ≥ 229/250` for the BHZ matching distribution (not a result of any reference).
3. **(H2)** A polynomial-time map `Ψ ↦ G_Ψ` to connected cubic graphs with `μ(G_Ψ) = λ Viol(Ψ)` (not a result of any reference).
4. **Lean (`PNP.Realization`):** with the cited Cames van Batenburg bound, a maximal matching of size at most `(25/18 + 1/1000) μ(G_Ψ)` exists, and its size decides the promise (`decides_promise_bhz`).
5. **Outside Lean:** an NP-hard promise problem decided in polynomial time gives `P = NP`.

Hence **UGC + (H1) + (H2) ⟹ P = NP** (Theorem `thm:mmm-main`). Steps 1, 2, 3 and 5 are not proved in Lean; (H2) is open and is the condition that would have to be established for the implication to apply.

## Hypotheses

The hypotheses are of two kinds, and the Lean statements and the manuscript keep them apart.

- **Results of the references (cited, not proved here):** the Unique Games Conjecture; the Brakensiek–Huang–Zwick hardness theorem; the Cames van Batenburg bound `5n/12 + 1/2` for connected cubic graphs (hypotheses `halg` and `hMn` in `PNP.Realization`).
- **Conditions that are not a result of any reference (remain to be proved):** (H1) a certified interval proof of `c ≥ 229/250` for the BHZ matching distribution (hypothesis `hc`), and (H2) a polynomial-time realization `μ(G_Ψ) = λ Viol(Ψ)` by connected cubic graphs (hypothesis `hμ`). The implication is stated under them; they are not assumed to hold.

## Toolchain

The development builds with Lean `v4.35.0-rc2` and the Mathlib tag `v4.35.0-rc2`, as the Palomar comparator requires.

## Definitions

In `PNP.CitedResults`, `cubicMMMApproxRatio = 25/18` is the factor of the cited cubic algorithm, `bhzMatchingCompletenessFloor = 229/250` is the conservative completeness floor, and `bhzThresholdCeiling = 47699/50000 = 0.95398` is the upper endpoint of the BHZ threshold.

## Proved in Lean

| Paper | Lean module (`PNP.*`) | Lean theorems |
|---|---|---|
| `eq:mmm-crossing` | CitedResults | `bhz_violation_gap_above_cubic_mmm` |
| Explicit rational slack | CitedResults | `bhz_violation_gap_above_cubic_mmm_with_slack` |
| Decision step of `lem:mmm-realization` | CitedResults | `mmm_yes_below_no_threshold` |
| Explicit BHZ decision step | CitedResults | `bhz_mmm_yes_below_no_threshold_with_slack` |
| Maximal matchings, `μ(G)` = edge domination number | EdgeDomination | `isMaximalMatching_iff`, `exists_maximalMatching_le`, `mu_eq_edgeDomNumber` |
| `3n ≤ 10 μ(G)` on cubic graphs | EdgeDomination | `three_mul_card_le_ten_mul_mu` |
| `Viol(Ψ)` is the minimum violated weight; complement of the promise | Violation | `viol_eq_min`, `promise_complement` |
| Factor `25/18 + 5/(3n)`; loss `η`; small graphs exactly | Realization | `cubic_ratio`, `cubic_matching_ratio_loss`, `exists_approx_matching` |
| Crossing for all `c ≥ 229/250`, `s ≤ 0.95398 c` | Realization | `crossing_of_bounds`, `bhz_numerical_gap`, `exists_epsilon` |
| Lemma `lem:mmm-realization` | Realization | `decides_promise`, `decides_promise_graph`, `decides_promise_bhz` |

`comparator.json` lists the public versions (namespace `PNP.Public`) of these two theorems; `Challenge.lean` imports only Mathlib and contains the definitions and theorems, and `Solution.lean` proves the same statements from the project module.

## Cited results

- The Cames van Batenburg algorithm: connected cubic graphs have a polynomial-time constructible maximal matching of size at most `5n/12 + 1/2` (Electron. J. Combin. 29, 2022), giving a `25/18 + o(1)` approximation of minimum maximal matching.
- The Unique Games Conjecture and the Brakensiek–Huang–Zwick hardness theorem for MAX CSP over `{x ∨ y, x, ¬x}`, whose matching distribution uses only `x ∨ y` and `¬x`.

## Not formalized in Lean

- Certified interval derivation of the BHZ matching-distribution completeness floor `c ≥ 229/250`.
- A violation-preserving reduction to connected cubic minimum maximal matching (the hypothesis of Lemma `lem:mmm-realization`).
- The Cames van Batenburg algorithm, the Unique Games Conjecture and the BHZ hardness theorem.
