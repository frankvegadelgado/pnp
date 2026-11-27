# Formalization notes

This document states what the Lean development proves, what it takes from the literature, and what it does not touch.

## Main result

Theorem `thm:reverse` of the paper, `PNP.IndependentSet.decodedRatio_gt_iff`: for `q ≥ 0`, `ρ - q(1 - ρ) > τ` if and only if `1 - (1 - τ)/(q + 1) < ρ`. The bounded-degree lift of Theorems `thm:bounded` and `thm:bf` is `PNP.BoundedDegree.lift_ratio_general` together with `PNP.BoundedDegree.liftRatio_bf`. The comparison with `0.94615981` is a numerical statement about the restricted family `{F_H}`, not a hardness contradiction.

## Toolchain

The development builds with Lean `v4.35.0-rc2` and the Mathlib tag `v4.35.0-rc2`, as the Palomar comparator requires.

## Definitions

In `PNP.GraphHorn` the graph `H` is a `SimpleGraph` on a finite type; a clause is a finite set of literals `(v, b)` (`b = true` for `x_v`), `unitClause v = {(v, true)}` and `edgeClause s(u, v) = {(u, false), (v, false)}`; `Sat x c` says that some literal of `c` is true under `x`; `val G x` counts the satisfied unit and edge clauses, `sel x` is the set of true variables, `internal G S` the edges with both endpoints in `S`, and `IsAlpha G a` says that `a` is the independence number. In the arithmetic modules the graph enters through natural numbers: `m`, the number of edges (the padding of `F_H`), `selected`, the number of true variables, and `internal`, the number of edges with both endpoints selected; `hornValue m selected internal = selected + (m - internal)` is the number of satisfied clauses. `decodedRatio q rho = rho - q (1 - rho)` and `requiredRatio q tau = 1 - (1 - tau)/(q + 1)` are the two functions of Theorem `thm:reverse`. `liftRatio c rho = (c + rho)/(c + 1)` is the guarantee obtained from a `rho` independent set when `m ≥ c α`.

## Proved in Lean

The modules are `PNP.GraphHorn`, `PNP.GraphTransfer`, `PNP.IndependentSet`, `PNP.BoundedDegree` and `PNP.CitedResults`. The table maps each statement of the paper to its Lean theorems.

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
| `thm:identity` (clause semantics), `eq:value` | GraphHorn, GraphTransfer | `val_eq`, `internal_card_le`, `val_indicator`, `exists_repair`, `repair_value`, `optimum_identity` |
| Horn and dual-Horn clauses, polarity duality (Section 2) | GraphHorn | `unit_horn`, `edge_horn`, `edge_card_le`, `sat_flip`, `unit_flip_dualHorn`, `edge_flip_dualHorn` |
| Occurrences of `x_v` | GraphHorn | `occurrences_eq` |
| `thm:reverse` (graph level) | GraphTransfer | `decode` |
| `lem:padding` | GraphTransfer | `padding_indep`, `padding_alpha` |
| `thm:bounded`, `thm:cubic` (graph level) | GraphTransfer | `lift_graph`, `cubic_graph` |
| Caro–Wei `eq:caro-wei`, `eq:caro-padding` | GraphTransfer | `caro_wei_sum`, `caro_wei_sq`, `caro_wei_max_degree`, `padding_max_degree`, `decode_max_degree` |
| `prop:mid-degree` and the values of `tab:bf` | BoundedDegree | `bf_endpoint_ge`, `bf_endpoint_eq_iff`, `shortfall_bounds`, `table_values` |
| Reverse direction for maximum degree `Δ` | BoundedDegree | `requiredRatio_mono`, `bounded_degree_required_eq`, `bounded_degree_decoded` |

`comparator.json` lists the public versions (namespace `PNP.Public`) of `hornValue_le_padding_add_repaired`, `decodedRatio_gt_iff`, `cubic_required_eq`, `cubic_ratio_27_28`, `ratio_27_28_above_horn_threshold`, `regular_lift_nat`, `lift_ratio_general`, `one_sub_liftRatio_bf`, `liftRatio_cubic`, `bf_endpoint_above_horn_threshold`, `bounded_degree_decoded`, `caro_wei_padding_bound`, `bf_endpoint_ge`, `bf_endpoint_eq_iff`, `val_eq`, `unit_horn`, `edge_horn`, `sat_flip`, `occurrences_eq`, `exists_repair`, `optimum_identity`, `decode`, `padding_alpha`, `cubic_graph`, `caro_wei_max_degree`, `padding_max_degree` and `decode_max_degree`; `Challenge.lean` imports only Mathlib and contains the definitions and lemmas that these statements need, and `Solution.lean` proves the same statements from the project modules.

## Cited results used as hypotheses

`PNP.CitedResults.BFGuarantee D ε α found` is the inequality `5 α ≤ (D + 3 + 5 ε) · found`, that is `α ≤ ((D + 3)/5 + ε) · found`: the Berman–Fujito guarantee for graphs of maximum degree `D` (Theory of Computing Systems 32, 1999). Lean states only the inequality; the algorithm and its running time are in the reference. `bf_end_to_end` and `bf_regular_endpoint` prove the consequences of this hypothesis for the lifted formula.

## Not formalized in Lean

- Construction and polynomial running time of the repaired independent set (Lean proves its existence and size).
- The Berman–Fujito independent-set approximation algorithm (stated as the hypothesis `BFGuarantee` in `CitedResults`), APX-completeness of cubic Maximum Independent Set, and the Unique Games hardness theorem for unrestricted weighted MAX-`{1,2}`-HORN-SAT (only the decimal constant `0.94615981` is used).
- The asymptotic discussion of the padding obstruction (Section 3.2 of the paper).
- A gap-preserving reduction from a hard Horn family into the restricted family `{F_H}`, and any complexity-class consequence that depends on it.
