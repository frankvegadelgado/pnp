# PNP: maximum independent set through graph-Horn MAX-{1,2}-SAT

Lean 4 formalization for *From Maximum Independent Set through Graph-Horn MAX-{1,2}-SAT: Exact Approximation Transfers* (`doc/paper.tex`). `formalization.yaml` is the machine-readable inventory; this file explains it.

## Main result

For a graph `H`, the formula `F_H` has a positive unit clause for every vertex and the Horn clause `¬x_u ∨ ¬x_v` for every edge. The manuscript proves `OPT(F_H) = |E(H)| + α(H)` and repairs an assignment of value `A` to an independent set of size at least `A - |E(H)|` (Theorem `thm:identity`). The main theorem in Lean is `PNP.IndependentSet.decodedRatio_gt_iff` (Theorem `thm:reverse`): for `q ≥ 0`, `ρ - q(1 - ρ)` exceeds `τ` exactly when `ρ` exceeds `1 - (1 - τ)/(q + 1)`. For every bounded degree, a graph of minimum degree at least `δ` has `|E| ≥ δ α(H)` (Lemma `lem:padding`) and a `ρ`-approximate independent set lifts to the guarantee `1 - (1 - ρ)/(δ + 1)` (Theorem `thm:bounded`, `PNP.BoundedDegree.lift_ratio_general`). With the Berman–Fujito guarantee, the direct `d`-regular endpoint `(d² + 3d + 5)/((d + 1)(d + 3))` is above `0.94615981` for `d = 3` and `d ≥ 11`, but not for `4 ≤ d ≤ 10`. The new degree-three vertex-splitting route closes that numerical interval: it gives `S_d = (40d - 97)/(42d - 102) > 20/21 > 0.94615981` for every `d ≥ 4`, with exact values from `S_4 = 21/22` through `S_10 = 101/106`.

Complementing every variable gives the value-preserving dual-Horn polarity used in Paloma. The manuscript now supplies the direct semantic bridge into `{F_H}`: the clause-occurrence conflict graph `H_Φ` of an unweighted MAX-`{1,2}`-HORN-SAT instance satisfies `α(H_Φ) = OPT(Φ)`, so `OPT(F_{H_Φ}) = |E(H_Φ)| + OPT(Φ)`, with a constructive decoder for arbitrary target assignments. Clause replication transfers weighted instances with arbitrarily small additive loss. A UGC gap `(c,s)` therefore maps explicitly to `m + K(c-η)` versus `m + K(s+η)`; a polynomial guarantee strictly crossing that transferred ratio yields `P = NP` under UGC.

The Lean development now names the UGC threshold as `PNP.CitedResults.hornUGCThreshold`, proves the cubic, degree-at-least-eleven, and split endpoints lie above it, and derives end-to-end value certificates from the cited Berman–Fujito hypothesis. It also formalizes the transferred completeness, soundness, and exact crossing inequality as `conflictBridgeCompleteness`, `conflictBridgeSoundness`, and `conflict_bridge_trigger_iff`. The manuscript and exhaustive checkers supply the combinatorial conflict-graph and vertex-splitting arguments. The remaining quantitative step is to insert the split shift `s = (d - 3)n` into the transferred UGC completeness and soundness and verify the displayed `P = NP` trigger inequality.

## Repository layout

| Path | Content |
| --- | --- |
| `doc/paper.tex` | The manuscript. |
| `doc/biblio.bib` | The bibliography (BibTeX style `plainurl`). |
| `doc/formalization.md` | What Lean proves, what is cited, what is not formalized. |
| `formalization.yaml` | Module inventory with status of each module. |
| `PNP/*.lean` | The Lean modules, listed in the table below. |
| `Challenge.lean`, `Solution.lean` | Standalone challenge (imports only Mathlib) and its solution, compared by `lake comparator`. |
| `comparator.json` | The compared theorems, in the namespace `PNP.Public`. |
| `scripts/` | Lean/comparator checks, exhaustive verification of the conflict bridge, the degree-three split on all 1,099 simple graphs through five vertices, and small graph-Horn gadget search. |

## Lean modules

| Module | Status | What it contains |
| --- | --- | --- |
| `GraphHorn` | formalized | The formula `F_H` on a finite simple graph: clauses as sets of literals, satisfied-clause count `|S| + m - e(S)`, Horn and dual-Horn properties, complementation, `deg(v) + 1` occurrences of each variable. |
| `GraphTransfer` | formalized | Repair to an independent set, `OPT(F_H) = m + α(H)`, graph-level decoding, `m ≥ δ α(H)`, graph-level bounded-degree and cubic lifts, Caro–Wei bound with `2m ≤ Δ(Δ+1)α` and the decoding bound for maximum degree `Δ`. |
| `IndependentSet` | formalized (arithmetic) | Repair inequality, exact reverse threshold, cross-multiplied Caro–Wei padding bound, cubic denominator seven, cubic `27/28` lift and `27/28 > 0.94615981`. |
| `BoundedDegree` | formalized (arithmetic) | The bounded-degree lift, the direct Berman–Fujito endpoint and comparisons, and the split padding `c_d = (5d - 12)/(2d - 5)` and endpoint `S_d = (40d - 97)/(42d - 102)`, including `S_d > 20/21` and the exact values for `4 ≤ d ≤ 10`. |
| `CitedResults` | hypotheses and UGC interface | The Berman–Fujito guarantee, threshold constant, direct and split endpoint comparisons, end-to-end value certificates, and the exact transferred conflict-bridge completeness/soundness trigger. |

## Lean theorems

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
| `thm:identity` (clause semantics), `eq:value` | GraphHorn, GraphTransfer | `val_eq`, `internal_card_le`, `val_indicator`, `exists_repair`, `repair_value`, `optimum_identity` |
| Horn and dual-Horn clauses, polarity duality (Section 2) | GraphHorn | `unit_horn`, `edge_horn`, `edge_card_le`, `sat_flip`, `unit_flip_dualHorn`, `edge_flip_dualHorn` |
| Occurrences of `x_v` | GraphHorn | `occurrences_eq` |
| `thm:reverse` (graph level) | GraphTransfer | `decode` |
| `lem:padding` | GraphTransfer | `padding_indep`, `padding_alpha` |
| `thm:bounded`, `thm:cubic` (graph level) | GraphTransfer | `lift_graph`, `cubic_graph` |
| Caro–Wei `eq:caro-wei`, `eq:caro-padding` | GraphTransfer | `caro_wei_sum`, `caro_wei_sq`, `caro_wei_max_degree`, `padding_max_degree`, `decode_max_degree` |
| `prop:mid-degree` and the values of `tab:bf` | BoundedDegree | `bf_endpoint_ge`, `bf_endpoint_eq_iff`, `shortfall_bounds`, `table_values` |
| Reverse direction for maximum degree `Δ` | BoundedDegree | `requiredRatio_mono`, `bounded_degree_required_eq`, `bounded_degree_decoded` |

## Cited, not proved

- Berman–Fujito independent-set approximation (`BFGuarantee`).
- APX-completeness of cubic Maximum Independent Set (Alimonti–Kann).
- The Unique Games threshold `0.94615981` for unrestricted weighted MAX-`{1,2}`-HORN-SAT (Brakensiek–Huang–Zwick). The Unique Games Conjecture is not formalized.

## Not formalized in Lean

- Construction and polynomial running time of the repaired independent set (Lean proves its existence and size).
- The Berman–Fujito independent-set approximation algorithm (stated as the hypothesis `BFGuarantee` in `CitedResults`), APX-completeness of cubic Maximum Independent Set, and the Unique Games hardness theorem for unrestricted weighted MAX-`{1,2}`-HORN-SAT (only the decimal constant `0.94615981` is used).
- The asymptotic discussion of the padding obstruction (Section 3.2 of the paper).
- Lean finite-graph formalizations of the conflict-graph and vertex-splitting reductions, and the final transferred-gap calculation that includes the additive split shift before drawing a complexity-class consequence.

## Toolchain

Lean `v4.35.0-rc2` with Mathlib tag `v4.35.0-rc2` (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`). The Palomar comparator requires this toolchain or later.

## Building and verifying

```bash
lake build
python3 scripts/check-lean-sources.py
bash scripts/verify-comparator.sh
```

## License

Apache-2.0 (`LICENSE`).

## Compiling the paper

`doc/paper.tex` uses the `amsart` class and `doc/biblio.bib` with the BibTeX style `plainurl` (package `urlbst`; `hyperref` is loaded because `plainurl` uses `\href`). From the `doc` folder:

```
pdflatex paper
bibtex paper
pdflatex paper
pdflatex paper
```

The resulting `paper.pdf` and the auxiliary files are ignored by git.

The complete map from the labelled statements of the paper to Lean theorems is in `doc/formalization.md`.
