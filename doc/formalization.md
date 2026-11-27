# Formalization notes

This document states what the Lean development proves, what it takes from the literature, and what it does not touch.

## Main result

Theorem `thm:main`: **UGC + the Brakensiek–Huang–Zwick threshold + the Berman–Fujito algorithm + zero-overhead graph realization ⟹ P = NP**, for a polynomial reduction realizing the weighted BHZ gap inside the simple graph-Horn family `{F_H}` with additive overhead `M₀ ≤ β c K`, `β < 27 - 28γ*` (cubic graphs, `r = 27/28`) or `β < 21 - 22γ*` (degree-three split images of `4`-regular graphs, `r = 21/22`), where `γ* ≈ 0.95397990` is the BHZ threshold of MAX CSP over `{x ∨ y, ¬x}`.

Lean proves the arithmetic of the implication in `PNP.CitedResults`: `zero_overhead_decision` (the margin `γ + ε + (1 - r)β < r`, the soundness bound `s ≤ (γ + ε)c`, the offset bound `M₀ ≤ β c K` and the decoding bound `W ≥ r(M₀ + cK) - M₀` give `sK < W`), `cubic_overhead_budget` and `split_overhead_budget` (`(r - γ)/(1 - r) = 27 - 28γ` and `21 - 22γ`), `cubic_overhead_budget_value` and `split_overhead_budget_value` (the budgets exceed `0.288562` and `0.012442` at `γ*`), and `margin_room` (a positive loss `δ` serves both as the Berman–Fujito `ε` and as the gap parameter). The Unique Games Conjecture and the BHZ hardness theorem are not formalized.

The ingredients are `PNP.IndependentSet.decodedRatio_gt_iff` (Theorem `thm:reverse`), the bounded-degree lift `PNP.BoundedDegree.lift_ratio_general` (Theorem `thm:bounded`), the cubic lift `27/28` (`liftRatio_cubic`, `liftRatio_cubic_loss`), the split endpoint `splitEndpoint_four : S_4 = 21/22`, and the threshold comparisons `cubic_lift_above_graph_horn_threshold` and `split_four_above_graph_horn_threshold`.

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
| `thm:cubic` | IndependentSet, CitedResults | `cubic_ratio_27_28`, `ratio_27_28_above_graph_horn_threshold`, `cubic_lift_above_graph_horn_threshold` |
| `lem:padding`, `thm:bounded` (arithmetic) | BoundedDegree | `regular_lift_nat`, `lift_ratio_general`, `one_sub_liftRatio`, `liftRatio_sub`, `liftRatio_cubic`, `liftRatio_cubic_loss` |
| Berman–Fujito hypothesis | CitedResults | `BFGuarantee`, `bf_rho_le`, `bf_rho_le_one`, `bf_end_to_end` |
| `thm:split` | BoundedDegree, CitedResults | `splitPadding`, `splitEndpoint`, `splitEndpoint_eq`, `splitEndpoint_four`, `split_four_above_graph_horn_threshold` |
| `prop:graphhorn-threshold` | CitedResults | `graphHornUGCThreshold`, `cubic_lift_above_graph_horn_threshold`, `split_four_above_graph_horn_threshold` |
| `prop:endpoints`, `tab:endpoints` | BoundedDegree, CitedResults | `liftRatio_bf`, `endpoint_table`, `regular_lift_below_graph_horn_threshold`, `regular_lift_above_graph_horn_threshold`, `split_endpoint_below_graph_horn_threshold` |
| `thm:main` (arithmetic of the final implication) | CitedResults | `zero_overhead_decision`, `cubic_overhead_budget`, `split_overhead_budget`, `cubic_overhead_budget_value`, `split_overhead_budget_value`, `margin_room` |
| `thm:occurrence` (arithmetic) | BoundedDegree, CitedResults | `liftRatio_bf`, `regular_lift_above_occurrence_barrier` |
| `thm:identity` (clause semantics), `eq:value` | GraphHorn, GraphTransfer | `val_eq`, `internal_card_le`, `val_indicator`, `exists_repair`, `repair_value`, `optimum_identity` |
| Horn and dual-Horn clauses, polarity duality (Section 2) | GraphHorn | `unit_horn`, `edge_horn`, `edge_card_le`, `sat_flip`, `unit_flip_dualHorn`, `edge_flip_dualHorn` |
| Occurrences of `x_v` | GraphHorn | `occurrences_eq` |
| `thm:reverse` (graph level) | GraphTransfer | `decode` |
| `lem:padding` | GraphTransfer | `padding_indep`, `padding_alpha` |
| `thm:bounded`, `thm:cubic` (graph level) | GraphTransfer | `lift_graph`, `cubic_graph` |
| Caro–Wei `eq:caro-wei`, `eq:caro-padding` | GraphTransfer | `caro_wei_sum`, `caro_wei_sq`, `caro_wei_max_degree`, `padding_max_degree`, `decode_max_degree` |
| Reverse direction for maximum degree `Δ` | BoundedDegree | `requiredRatio_mono`, `bounded_degree_required_eq`, `bounded_degree_decoded` |

`comparator.json` lists the public versions (namespace `PNP.Public`) of `hornValue_le_padding_add_repaired`, `decodedRatio_gt_iff`, `cubic_required_eq`, `cubic_ratio_27_28`, `ratio_27_28_above_graph_horn_threshold`, `regular_lift_nat`, `lift_ratio_general`, `liftRatio_cubic`, `liftRatio_cubic_loss`, `bounded_degree_decoded`, `caro_wei_padding_bound`, `zero_overhead_decision`, `cubic_overhead_budget_value`, `split_overhead_budget_value`, `margin_room`, `val_eq`, `unit_horn`, `edge_horn`, `sat_flip`, `occurrences_eq`, `exists_repair`, `optimum_identity`, `decode`, `padding_alpha`, `cubic_graph`, `caro_wei_max_degree`, `padding_max_degree` and `decode_max_degree`; `Challenge.lean` imports only Mathlib and contains the definitions and lemmas that these statements need, and `Solution.lean` proves the same statements from the project modules.

## Cited results used as hypotheses

`PNP.CitedResults.BFGuarantee D ε α found` is the inequality `5 α ≤ (D + 3 + 5 ε) · found`, that is `α ≤ ((D + 3)/5 + ε) · found`: the Berman–Fujito guarantee for graphs of maximum degree `D` (Theory of Computing Systems 32, 1999). Lean states only the inequality; the algorithm and its running time are in the reference. `bf_end_to_end` proves the consequence of this hypothesis for the lifted formula. The cubic guarantee `7/6 + ε` and the degree-three guarantee `6/5 + ε` of the same reference give the endpoints `27/28` and, through splitting, `S_4 = 21/22`.

`PNP.CitedResults.graphHornUGCThreshold` is the decimal constant `0.95397990` of Brakensiek, Huang and Zwick for MAX CSP over `{x ∨ y, ¬x}`; complementing every variable of `F_H` lands exactly in this language.

## Not formalized in Lean

- Construction and polynomial running time of the repaired independent set (Lean proves its existence and size).
- The Berman–Fujito algorithm, the Unique Games Conjecture and the BHZ hardness theorem (only the decimal constant `0.95397990` is used).
- The finite-graph vertex-splitting theorem `α(G') = α(G) + 1`, checked exhaustively by `scripts/verify_degree_three_split.py` on all simple graphs through five vertices.
- The reduction hypotheses of `thm:main`: the realization of the weighted gap inside the simple graph-Horn family with overhead below the stated budget.
