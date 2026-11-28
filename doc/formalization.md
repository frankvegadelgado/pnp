# Formalization notes

This document states what the Lean development proves, what it takes from the literature, and what it does not touch.

## Main result

Theorem `thm:mmm-main`: **UGC + the Brakensiek–Huang–Zwick hard distribution + cubic edge domination (minimum maximal matching) + violation-preserving realization ⟹ P = NP**, assuming the BHZ matching-hardness construction with `c ≥ 229/250` and `s ≤ 0.95398 c`, and a polynomial map `Ψ ↦ G_Ψ` into connected cubic graphs with `μ(G_Ψ) = λ Viol(Ψ)`, where `λ` is a fixed, effectively known positive rational constant.

Lean proves the arithmetic of the implication in `PNP.CitedResults`: `bhz_violation_gap_above_cubic_mmm` (`(25/18)(1 - 229/250) < 1 - 0.95398 · 229/250`, the crossing `eq:mmm-crossing`), `bhz_violation_gap_above_cubic_mmm_with_slack` (the same crossing with the explicit rational loss `η = 1/1000`), and `mmm_yes_below_no_threshold` (from `r(1 - c) < 1 - s` and `A ≤ r λ (1 - c) K` with `λ, K > 0`, the output satisfies `A < λ(1 - s)K`). The specialized theorem `bhz_mmm_yes_below_no_threshold_with_slack` combines the certified slack with the decision inequality. The Unique Games Conjecture and the BHZ hardness theorem are not formalized.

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

`comparator.json` lists the public versions (namespace `PNP.Public`) of these two theorems; `Challenge.lean` imports only Mathlib and contains the definitions and theorems, and `Solution.lean` proves the same statements from the project module.

## Cited results

- The Cames van Batenburg algorithm: connected cubic graphs have a polynomial-time constructible maximal matching of size at most `5n/12 + 1/2` (Electron. J. Combin. 29, 2022), giving a `25/18 + o(1)` approximation of minimum maximal matching.
- The Unique Games Conjecture and the Brakensiek–Huang–Zwick hardness theorem for MAX CSP over `{x ∨ y, x, ¬x}`, whose matching distribution uses only `x ∨ y` and `¬x`.

## Not formalized in Lean

- Certified interval derivation of the BHZ matching-distribution completeness floor `c ≥ 229/250`.
- A violation-preserving reduction to connected cubic minimum maximal matching (the hypothesis of Lemma `lem:mmm-realization`).
- The Cames van Batenburg algorithm, the Unique Games Conjecture and the BHZ hardness theorem.
