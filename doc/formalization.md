# Formalization notes

This document states what the Lean development proves, what it takes from the literature, and what it does not touch.

## Main result

Theorem `thm:reverse` of the paper, `PNP.IndependentSet.decodedRatio_gt_iff`: for `q ≥ 0`, `ρ - q(1 - ρ) > τ` if and only if `1 - (1 - τ)/(q + 1) < ρ`. The bounded-degree lift of Theorems `thm:bounded` and `thm:bf` is `PNP.BoundedDegree.lift_ratio_general` together with `PNP.BoundedDegree.liftRatio_bf`. The comparison with `0.94615981` is a numerical statement about the restricted family `{F_H}`, not a hardness contradiction.

`PNP.CitedResults.hornUGCThreshold` names that exact rational constant. Theorems `cubic_lift_above_ugc_threshold`, `regular_lift_above_ugc_threshold`, and `bf_regular_value_above_ugc_threshold` provide a checked quantitative interface for the UGC bridge. Definitions `conflictBridgeCompleteness` and `conflictBridgeSoundness` encode its transferred gap, and `conflict_bridge_trigger_iff` proves the exact crossing inequality used with the Brakensiek--Huang--Zwick hardness theorem. The resulting `P = NP` consequence is expressly conditional on UGC.

The cited bounded-occurrence route is represented by `GhoshHornRatio d c regularRatio`, which records Ghosh's ratio `α_H + c/d²`, and `StankovicTransferredRatio regularRatio δ sourceRatio`, which records an additive-loss transfer. The theorem `bounded_occurrence_transfer_crosses_ugc_threshold` proves that `δ < c/d²` forces the transferred source ratio strictly above `hornUGCThreshold`. The algorithmic theorems and the existence of a transfer satisfying this sharp inequality remain cited premises.

Complementing every variable of `F_H` places it in BHZ's smaller language `{x ∨ y, ¬x}`. `graphHornUGCThreshold` records its tighter threshold `0.95397990`. Lean proves `cubic_lift_above_graph_horn_threshold`, `split_four_above_graph_horn_threshold`, `split_endpoint_below_graph_horn_threshold` for every `d ≥ 5`, and `regular_lift_above_graph_horn_threshold` for every `d ≥ 15`. These results separate the exact graph-Horn comparison from the weaker full-Horn constant `0.94615981`.

For the degree-three split, `splitGapBaseline d n = (7d - 18)n/2` is the split-image edge baseline plus the additive independence-number shift. Theorems `split_gap_margin_eq` and `split_gap_crossing_iff` prove that a regular gap with completeness `C` and soundness `T` is distinguished exactly when `splitEndpoint d * C - T > (1 - splitEndpoint d) * splitGapBaseline d n`. The paper derives the conditional `P = NP` consequence under UGC from this exact trigger and an explicit regular gap-preserving reduction premise.

The paper now proves the direct conflict-graph bridge. For every unweighted MAX-`{1,2}`-SAT formula `Φ`, its clause-occurrence conflict graph satisfies `α(H_Φ) = OPT(Φ)`; composing with the formalized graph-Horn identity gives `OPT(F_{H_Φ}) = |E(H_Φ)| + OPT(Φ)` and a constructive decoder. `scripts/verify_conflict_bridge.py` exhaustively checks the equality and decoder on 494 small formulas, while `scripts/search_graph_horn_gadgets.py` independently finds surplus gadgets for all four Horn predicate types. The full conflict-graph theorem is not yet formalized in Lean.

The degree-three split realizes the zero-objective chain insight at graph level: chain edges are hard independent-set constraints but carry no vertex reward. Repeated splitting of a `d`-regular origin yields the padding coefficient `splitPadding d = (5d - 12)/(2d - 5)` and graph-Horn endpoint `splitEndpoint d = (40d - 97)/(42d - 102)`. Lean proves this endpoint is greater than `20/21` for every `d ≥ 4`, hence greater than `0.94615981`, and checks the exact values for `4 ≤ d ≤ 10`. `scripts/verify_degree_three_split.py` verifies the combinatorial split identity and final maximum degree on all 1,099 simple graphs through five vertices. The finite-graph splitting theorem itself is not yet formalized in Lean.

## Toolchain

The development builds with Lean `v4.35.0-rc2` and the Mathlib tag `v4.35.0-rc2`, as the Palomar comparator requires.

## Definitions

In `PNP.GraphHorn` the graph `H` is a `SimpleGraph` on a finite type; a clause is a finite set of literals `(v, b)` (`b = true` for `x_v`), `unitClause v = {(v, true)}` and `edgeClause s(u, v) = {(u, false), (v, false)}`; `Sat x c` says that some literal of `c` is true under `x`; `val G x` counts the satisfied unit and edge clauses, `sel x` is the set of true variables, `internal G S` the edges with both endpoints in `S`, and `IsAlpha G a` says that `a` is the independence number. In the arithmetic modules the graph enters through natural numbers: `m`, the number of edges (the padding of `F_H`), `selected`, the number of true variables, and `internal`, the number of edges with both endpoints selected; `hornValue m selected internal = selected + (m - internal)` is the number of satisfied clauses. `decodedRatio q rho = rho - q (1 - rho)` and `requiredRatio q tau = 1 - (1 - tau)/(q + 1)` are the two functions of Theorem `thm:reverse`. `liftRatio c rho = (c + rho)/(c + 1)` is the guarantee obtained from a `rho` independent set when `m ≥ c α`.

## Proved in Lean

The modules are `PNP.GraphHorn`, `PNP.GraphTransfer`, `PNP.ThreeOccurrence`, `PNP.IndependentSet`, `PNP.BoundedDegree` and `PNP.CitedResults`. The table maps each statement of the paper to its Lean theorems.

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
| `thm:split` | BoundedDegree, CitedResults | `splitPadding`, `splitEndpoint`, `splitEndpoint_eq`, `splitEndpoint_above_twenty_over_twenty_one`, `splitEndpoint_above_horn_threshold`, `splitEndpoint_table`, `split_endpoint_above_ugc_threshold`, `split_value_above_ugc_threshold` |
| `cor:split-pnp` (arithmetic trigger) | CitedResults | `splitGapBaseline`, `splitGapCompleteness`, `splitGapSoundness`, `split_gap_margin_eq`, `split_gap_crossing_iff` |
| `cor:occurrence-trigger` (arithmetic trigger) | CitedResults | `GhoshHornRatio`, `StankovicTransferredRatio`, `bounded_occurrence_transfer_crosses_ugc_threshold` |
| Quantitative UGC interface | CitedResults | `hornUGCThreshold`, `cubic_lift_above_ugc_threshold`, `regular_lift_above_ugc_threshold`, `bf_regular_value_above_ugc_threshold` |
| Exact graph-Horn UGC interface | CitedResults | `graphHornUGCThreshold`, `cubic_lift_above_graph_horn_threshold`, `split_four_above_graph_horn_threshold`, `split_endpoint_below_graph_horn_threshold`, `regular_lift_above_graph_horn_threshold` |
| `cor:ugc-trigger` (arithmetic) | CitedResults | `conflictBridgeCompleteness`, `conflictBridgeSoundness`, `conflict_bridge_trigger_iff` |
| `thm:zero-overhead-pnp` (arithmetic core) | CitedResults | `zero_overhead_decision`, `cubic_overhead_budget`, `split_overhead_budget`, `cubic_overhead_budget_value`, `split_overhead_budget_value`, `overhead_room` |
| `thm:identity` (clause semantics), `eq:value` | GraphHorn, GraphTransfer | `val_eq`, `internal_card_le`, `val_indicator`, `exists_repair`, `repair_value`, `optimum_identity` |
| Horn and dual-Horn clauses, polarity duality (Section 2) | GraphHorn | `unit_horn`, `edge_horn`, `edge_card_le`, `sat_flip`, `unit_flip_dualHorn`, `edge_flip_dualHorn` |
| Occurrences of `x_v` | GraphHorn | `occurrences_eq` |
| `thm:three-occurrence-bridge` (semantic identity and decoder) | ThreeOccurrence | `sum_deg_eq`, `constant_eq`, `repairedSet_independent`, `score_le`, `satCount_eq_score`, `optimum_identity`, `lift_satCount` |
| `thm:reverse` (graph level) | GraphTransfer | `decode` |
| `lem:padding` | GraphTransfer | `padding_indep`, `padding_alpha` |
| `thm:bounded`, `thm:cubic` (graph level) | GraphTransfer | `lift_graph`, `cubic_graph` |
| Caro–Wei `eq:caro-wei`, `eq:caro-padding` | GraphTransfer | `caro_wei_sum`, `caro_wei_sq`, `caro_wei_max_degree`, `padding_max_degree`, `decode_max_degree` |
| `prop:mid-degree` and the values of `tab:bf` | BoundedDegree | `bf_endpoint_ge`, `bf_endpoint_eq_iff`, `shortfall_bounds`, `table_values` |
| Reverse direction for maximum degree `Δ` | BoundedDegree | `requiredRatio_mono`, `bounded_degree_required_eq`, `bounded_degree_decoded` |

`comparator.json` lists the public versions (namespace `PNP.Public`) of `hornValue_le_padding_add_repaired`, `decodedRatio_gt_iff`, `cubic_required_eq`, `cubic_ratio_27_28`, `ratio_27_28_above_horn_threshold`, `regular_lift_nat`, `lift_ratio_general`, `one_sub_liftRatio_bf`, `liftRatio_cubic`, `bf_endpoint_above_horn_threshold`, `bounded_degree_decoded`, `caro_wei_padding_bound`, `bf_endpoint_ge`, `bf_endpoint_eq_iff`, `val_eq`, `unit_horn`, `edge_horn`, `sat_flip`, `occurrences_eq`, `exists_repair`, `optimum_identity`, `decode`, `padding_alpha`, `cubic_graph`, `caro_wei_max_degree`, `padding_max_degree` and `decode_max_degree`; `Challenge.lean` imports only Mathlib and contains the definitions and lemmas that these statements need, and `Solution.lean` proves the same statements from the project modules.

## Cited results used as hypotheses

`PNP.CitedResults.BFGuarantee D ε α found` is the inequality `5 α ≤ (D + 3 + 5 ε) · found`, that is `α ≤ ((D + 3)/5 + ε) · found`: the Berman–Fujito guarantee for graphs of maximum degree `D` (Theory of Computing Systems 32, 1999). Lean states only the inequality; the algorithm and its running time are in the reference. `bf_end_to_end` and `bf_regular_endpoint` prove the consequences of this hypothesis for the lifted formula.

`GhoshHornRatio` cites Mrinalkanti Ghosh's bounded-occurrence MAX-`{1,2}`-HORN-SAT theorem (arXiv:2611.32030). `StankovicTransferredRatio` is the exact inequality needed from a Stanković-style regularization (arXiv:2004.08374). Ghoshal, Huang, Lee, Konstantin Makarychev, and Yury Makarychev (arXiv:2607.11050) are included as background for the earlier `Ω(1/(d² log d))` bounded-degree MAX 2-SAT gain. These researchers are attributed under `sources` with `relationship: background`; they are not listed as manuscript coauthors.

## Not formalized in Lean

- Construction and polynomial running time of the repaired independent set (Lean proves its existence and size).
- The Berman–Fujito independent-set approximation algorithm (stated as the hypothesis `BFGuarantee` in `CitedResults`), APX-completeness of cubic Maximum Independent Set, and the Unique Games hardness theorem for unrestricted weighted MAX-`{1,2}`-HORN-SAT (only the decimal constant `0.94615981` is used).
- Ghosh's bounded-occurrence Horn algorithm, Ghoshal et al.'s bounded-degree MAX 2-SAT algorithm, and Stanković's regularization construction; Lean formalizes only their stated ratio/transfer interfaces and downstream arithmetic.
- The asymptotic discussion of the padding obstruction (Section 3.2 of the paper).
- Lean finite-graph formalizations of the manuscript's conflict-graph and vertex-splitting reductions, and a gap-preserving regular conflict-graph construction satisfying the formalized split-gap trigger.
- A polynomial regularization with additive loss `δ < c/d²`, the exact quantitative premise required by the bounded-occurrence trigger.
- An image-preserving reduction from weighted regular `{x ∨ y, ¬x}` instances to the exact simple graph-Horn family `{F_H}`. Stanković regularizes total CSP occurrence but does not enforce one unit per variable, simplicity, or absence of parallel constraints.
