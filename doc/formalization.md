# Formalization notes

This document states what the Lean development proves, what it takes from the literature, and what it does not touch.

## Main result

Theorem `thm:reverse` of the paper, `PNP.IndependentSet.decodedRatio_gt_iff`: for `q ≥ 0`, `ρ - q(1 - ρ) > τ` if and only if `1 - (1 - τ)/(q + 1) < ρ`. The bounded-degree lift of Theorems `thm:bounded` and `thm:bf` is `PNP.BoundedDegree.lift_ratio_general` together with `PNP.BoundedDegree.liftRatio_bf`. The comparison with `0.94615981` is a numerical statement about the restricted family `{F_H}`, not a hardness contradiction.

## Toolchain

The development builds with Lean `v4.35.0-rc2` and the Mathlib tag `v4.35.0-rc2`, as the Palomar comparator requires.

## Definitions

The graph `H` enters through three natural numbers: `m`, the number of edges (the padding of `F_H`), `selected`, the number of true variables, and `internal`, the number of edges with both endpoints selected. `hornValue m selected internal = selected + (m - internal)` is the number of clauses of `F_H` satisfied by the assignment. `decodedRatio q rho = rho - q (1 - rho)` and `requiredRatio q tau = 1 - (1 - tau)/(q + 1)` are the two functions of Theorem `thm:reverse`. `liftRatio c rho = (c + rho)/(c + 1)` is the guarantee obtained from a `rho` independent set when `m ≥ c α`.

## Proved in Lean

The modules are `PNP.IndependentSet`, `PNP.BoundedDegree` and `PNP.CitedResults`. The table maps each statement of the paper to its Lean theorems.

| Paper | Lean modules (`PNP.*`) | Lean theorems |
|---|---|---|
| Repair of Theorem `thm:identity` (arithmetic) | IndependentSet | `hornValue_le_padding_add_repaired` |
| `thm:reverse` | IndependentSet | `decodedRatio_gt_iff` |
| Caro–Wei padding `eq:caro-padding` (division-free) | IndependentSet | `caro_wei_padding_bound` |
| Cubic requirement `1 - (1 - τ)/7` | IndependentSet | `cubic_required_eq` |
| `thm:cubic` | IndependentSet | `cubic_ratio_27_28`, `ratio_27_28_above_horn_threshold` |
| `lem:padding`, `thm:bounded` (arithmetic) | BoundedDegree | `regular_lift_nat`, `lift_ratio_general`, `one_sub_liftRatio`, `liftRatio_sub` |
| `thm:bf` | BoundedDegree, CitedResults | `liftRatio_bf`, `one_sub_liftRatio_bf`, `liftRatio_cubic`, `liftRatio_degree_three_bf`, `bf_rho_le`, `bf_rho_le_one`, `bf_end_to_end`, `bf_regular_endpoint` |
| `thm:compare` | BoundedDegree | `bf_endpoint_above_horn_threshold`, `bf_endpoint_below_horn_threshold` |
| Reverse direction for maximum degree `Δ` | BoundedDegree | `requiredRatio_mono`, `bounded_degree_required_eq`, `bounded_degree_decoded` |

`comparator.json` lists the public versions (namespace `PNP.Public`) of `hornValue_le_padding_add_repaired`, `decodedRatio_gt_iff`, `cubic_required_eq`, `cubic_ratio_27_28`, `ratio_27_28_above_horn_threshold`, `regular_lift_nat`, `lift_ratio_general`, `one_sub_liftRatio_bf`, `liftRatio_cubic`, `bf_endpoint_above_horn_threshold` and `bounded_degree_decoded`; `Challenge.lean` imports only Mathlib and contains the definitions and lemmas that these statements need, and `Solution.lean` proves the same statements from the project modules.

## Cited results used as hypotheses

`PNP.CitedResults.BFGuarantee D ε α found` is the inequality `5 α ≤ (D + 3 + 5 ε) · found`, that is `α ≤ ((D + 3)/5 + ε) · found`: the Berman–Fujito guarantee for graphs of maximum degree `D` (Theory of Computing Systems 32, 1999). Lean states only the inequality; the algorithm and its running time are in the reference. `bf_end_to_end` and `bf_regular_endpoint` prove the consequences of this hypothesis for the lifted formula.

## Not formalized in Lean

- The explicit graph and clause semantics proving `OPT(F_H) = m + α(H)` (Theorem `thm:identity`); Lean has the arithmetic core of the repair.
- Construction and polynomial running time of the repaired independent set.
- The Caro–Wei bound itself (only its division-free consequence `caro_wei_padding_bound` is stated).
- Lemma `lem:padding` as a graph statement (`m ≥ δ α(H)`); Lean has the arithmetic lift under the hypothesis `c α ≤ m`.
- The Berman–Fujito independent-set approximation algorithm (stated as the hypothesis `BFGuarantee` in `CitedResults`), APX-completeness of cubic Maximum Independent Set, and the Unique Games hardness theorem for unrestricted weighted MAX-`{1,2}`-HORN-SAT (only the decimal constant `0.94615981` is used).
- A gap-preserving reduction from a hard Horn family into the restricted family `{F_H}`, and any complexity-class consequence that depends on it.

