# UGC + the Brakensiek–Huang–Zwick hard distribution + cubic edge domination (minimum maximal matching) + violation-preserving realization ⟹ P = NP

Lean 4 formalization for *UGC + the Brakensiek–Huang–Zwick hard distribution + cubic edge domination (minimum maximal matching) + violation-preserving realization ⟹ P = NP* (`doc/paper.tex`). `formalization.yaml` is the machine-readable inventory; this file explains it.

## Main result

**UGC + the Brakensiek–Huang–Zwick hard distribution + cubic edge domination (minimum maximal matching) + violation-preserving realization ⟹ P = NP** (Theorem `thm:mmm-main`).

The new primary route complements the BHZ maximization objective. For the BHZ matching distribution, direct evaluation gives completeness `c ≈ 0.9165449223` and soundness `s = γ*c ≈ 0.8743654333`, hence the minimization gap `(1-s)/(1-c) ≈ 1.50541549`. This exceeds the best published cubic minimum-maximal-matching ratio `25/18 + o(1) ≈ 1.388889`. Lean proves the conservative rational crossing

`(25/18)(1 - 229/250) < 1 - 0.95398(229/250)`.

Theorem `thm:mmm-main` is conditional on two items not supplied by the cited papers: a certified interval proof that the BHZ distribution has `c ≥ 229/250`, and a polynomial zero-offset realization `μ(G_Ψ) = λ(K - OPT(Ψ))` by connected cubic graphs. Under those hypotheses, a `(25/18 + η)` approximation distinguishes the BHZ promise. The classical cubic vertex-cover-to-edge-domination reduction does not suffice because its identity `μ(G′) = 2n + τ(G)` introduces a gap-compressing baseline.

The earlier Berman–Fujito route remains in the manuscript as a comparison and barrier analysis:

For a graph `H`, the formula `F_H` has a positive unit clause for every vertex and the Horn clause `¬x_u ∨ ¬x_v` for every edge. The manuscript proves `OPT(F_H) = |E(H)| + α(H)` and repairs an assignment of value `A` to an independent set of size at least `A - |E(H)|` (Theorem `thm:identity`). A `ρ`-approximate independent set lifts to the guarantee `1 - (1 - ρ)/(δ + 1)` when the minimum degree is at least `δ` (Theorem `thm:bounded`). The Berman–Fujito algorithm gives `27/28` on cubic graphs and, after degree-three vertex splitting of a `4`-regular graph, `S_4 = 21/22` on subcubic graphs. Complementing every variable turns `F_H` into MAX CSP over `{x ∨ y, ¬x}`, whose Brakensiek–Huang–Zwick threshold under UGC is `γ* ≈ 0.95397990`; both `27/28` and `21/22` exceed it.

Theorem `thm:main` states: assume UGC, and suppose a polynomial reduction realizes the weighted BHZ hard gap `(c, s)` inside the simple graph-Horn family, either on cubic graphs with additive overhead `M₀ ≤ β c K` and `β < 27 - 28γ* ≈ 0.288562`, or on degree-three split images of `4`-regular graphs with `β < 21 - 22γ* ≈ 0.012442`, with `OPT(F_H) = M₀ + OPT_w(Ψ)` and a polynomial decoder losing at most `M₀`. Then the Berman–Fujito algorithm decides the gap in polynomial time, so `P = NP`.

Theorem `thm:occurrence` gives the same implication without any offset for regular instances with unit variable weights and integer edge weights at occurrence `d = Δ + 1 ≥ 45`: the Berman–Fujito endpoint `L_Δ > 1 - 1/d` exceeds `γ* + C/d²` whenever `2C ≤ (1 - γ*)d²`, so a bounded-occurrence hardness gap at that level would be decided by the algorithm.

The paper now isolates the exact gap-preserving reduction into this regular class as Lemma `lem:regular-gap-transfer`. It proves two structural obstructions. Proposition `prop:no-affine-amplifier` shows that a common-baseline affine realization has gap ratio at least `Δ/(Δ+1) ≥ 44/45 = 0.977777...`, above the permitted `(1+γ*)/2 = 0.97698995`. Proposition `prop:baseline-separator` handles varying baselines: any successful gap transfer forces `W_E/n` into disjoint, explicitly computable intervals in the yes and no cases. Proposition `prop:baseline-equivalence` closes the logical loop with explicit `K_45` templates (edge weights `1` and `3`): such a non-common-baseline reduction exists exactly when the source BHZ promise already has a polynomial-time decider. The paper also clarifies that BHZ's hard distribution uses only `x ∨ y` and `¬x`, but its theorem supplies none of the required occurrence, simple-support, or one-unit-unary regularity. Thus neither baseline variant is an ordinary missing padding gadget; a successful construction would itself contain the claimed complexity collapse.

The Lean development proves the arithmetic of this implication in `PNP.CitedResults` (`zero_overhead_decision`, the budgets, `margin_room`, `affine_barrier_above_occurrence_target`, `variable_baseline_barrier_above_occurrence_target`, and `clique45_template_gap`). The Unique Games Conjecture, the BHZ hardness theorem, the Berman–Fujito algorithm and the reduction hypotheses of `thm:main` are not formalized.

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
| `scripts/` | Lean and comparator checks, and the exhaustive verification of the degree-three split on all 1,099 simple graphs through five vertices. |

## Lean modules

| Module | Status | What it contains |
| --- | --- | --- |
| `GraphHorn` | formalized | The formula `F_H` on a finite simple graph: clauses as sets of literals, satisfied-clause count `|S| + m - e(S)`, Horn and dual-Horn properties, complementation, `deg(v) + 1` occurrences of each variable. |
| `GraphTransfer` | formalized | Repair to an independent set, `OPT(F_H) = m + α(H)`, graph-level decoding, `m ≥ δ α(H)`, graph-level bounded-degree and cubic lifts, Caro–Wei bound with `2m ≤ Δ(Δ+1)α` and the decoding bound for maximum degree `Δ`. |
| `IndependentSet` | formalized (arithmetic) | Repair inequality, exact reverse threshold, cross-multiplied Caro–Wei padding bound, cubic denominator seven, cubic `27/28` lift and `27/28 > 0.95397990`. |
| `BoundedDegree` | formalized (arithmetic) | The bounded-degree lift, the direct endpoint `L_d` and exact endpoint table for `4 ≤ d ≤ 15`, the cubic loss formula, the split padding `c_d = (5d - 12)/(2d - 5)`, the split endpoint `S_d = (40d - 97)/(42d - 102)` and `S_4 = 21/22`. |
| `CitedResults` | cited hypothesis and final implication | The Berman–Fujito guarantee as a hypothesis; the BHZ threshold `γ*`; `27/28 > γ*`, `S_4 > γ*`, `S_d < γ*` for `d ≥ 5`, and `L_d` below `γ*` for `4 ≤ d ≤ 14` and above from `d = 15`; the end-to-end Berman–Fujito certificate; and the arithmetic of the final implication (decision inequality, overhead budgets `27 - 28γ*` and `21 - 22γ*`, room for the loss `δ`). |

## Lean theorems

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
| `thm:occurrence` and baseline barriers (arithmetic) | BoundedDegree, CitedResults | `liftRatio_bf`, `regular_lift_above_occurrence_barrier`, `affine_barrier_above_occurrence_target`, `variable_baseline_barrier_above_occurrence_target` |
| `thm:identity` (clause semantics), `eq:value` | GraphHorn, GraphTransfer | `val_eq`, `internal_card_le`, `val_indicator`, `exists_repair`, `repair_value`, `optimum_identity` |
| Horn and dual-Horn clauses, polarity duality (Section 2) | GraphHorn | `unit_horn`, `edge_horn`, `edge_card_le`, `sat_flip`, `unit_flip_dualHorn`, `edge_flip_dualHorn` |
| Occurrences of `x_v` | GraphHorn | `occurrences_eq` |
| `thm:reverse` (graph level) | GraphTransfer | `decode` |
| `lem:padding` | GraphTransfer | `padding_indep`, `padding_alpha` |
| `thm:bounded`, `thm:cubic` (graph level) | GraphTransfer | `lift_graph`, `cubic_graph` |
| Caro–Wei `eq:caro-wei`, `eq:caro-padding` | GraphTransfer | `caro_wei_sum`, `caro_wei_sq`, `caro_wei_max_degree`, `padding_max_degree`, `decode_max_degree` |
| Reverse direction for maximum degree `Δ` | BoundedDegree | `requiredRatio_mono`, `bounded_degree_required_eq`, `bounded_degree_decoded` |

## Cited, not proved

- The Berman–Fujito independent-set approximation algorithm (`BFGuarantee`): ratio `(Δ + 3)/5 + ε` for maximum degree `Δ`, and `7/6 + ε` for cubic graphs.
- The Unique Games Conjecture and the Brakensiek–Huang–Zwick threshold `γ* ≈ 0.95397990` for MAX CSP over `{x ∨ y, ¬x}`; only the decimal constant is used.
- The Caro–Wei bound is proved in Lean; the vertex-splitting operation of Alekseev (as presented by Lozin) is proved in the manuscript.

## Not formalized in Lean

- Construction and polynomial running time of the repaired independent set (Lean proves its existence and size).
- The Berman–Fujito algorithm, the Unique Games Conjecture and the BHZ hardness theorem.
- The finite-graph vertex-splitting theorem (`α(G') = α(G) + 1`), checked exhaustively by `scripts/verify_degree_three_split.py`.
- The reduction hypotheses of `thm:main`: the realization of the weighted gap inside the simple graph-Horn family with overhead below the stated budget.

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
