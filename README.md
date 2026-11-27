# PNP: maximum independent set through graph-Horn MAX-{1,2}-SAT

Lean 4 formalization for *From Maximum Independent Set through Graph-Horn MAX-{1,2}-SAT: Exact Approximation Transfers* (`doc/paper.tex`). `formalization.yaml` is the machine-readable inventory; this file explains it.

## Main result

For a graph `H`, the formula `F_H` has a positive unit clause for every vertex and the Horn clause `¬x_u ∨ ¬x_v` for every edge. The manuscript proves `OPT(F_H) = |E(H)| + α(H)` and repairs an assignment of value `A` to an independent set of size at least `A - |E(H)|` (Theorem `thm:identity`). The main theorem in Lean is `PNP.IndependentSet.decodedRatio_gt_iff` (Theorem `thm:reverse`): for `q ≥ 0`, `ρ - q(1 - ρ)` exceeds `τ` exactly when `ρ` exceeds `1 - (1 - τ)/(q + 1)`. For every bounded degree, a graph of minimum degree at least `δ` has `|E| ≥ δ α(H)` (Lemma `lem:padding`) and a `ρ`-approximate independent set lifts to the guarantee `1 - (1 - ρ)/(δ + 1)` (Theorem `thm:bounded`, `PNP.BoundedDegree.lift_ratio_general`). With the Berman–Fujito guarantee, `d`-regular graphs give `(d² + 3d + 5)/((d + 1)(d + 3))` (Theorem `thm:bf`), and the sharper cubic guarantee `6/7` gives `27/28` (Theorem `thm:cubic`). These values are compared exactly with `0.94615981`: the comparison holds for `d = 3` and `d ≥ 11` and fails for `4 ≤ d ≤ 10` (Theorem `thm:compare`).

Complementing every variable gives the value-preserving dual-Horn polarity used in Paloma. This equivalence does not prove hardness of the restricted graph-generated family. A gap-preserving reduction from a hard unrestricted Horn family into the same family `{F_H}` remains required before any `P = NP` conclusion.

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
| `scripts/` | `check-lean-sources.py`, `verify-comparator.sh`. |

## Lean modules

| Module | Status | What it contains |
| --- | --- | --- |
| `IndependentSet` | formalized (arithmetic) | Repair inequality, exact reverse threshold, cross-multiplied Caro–Wei padding bound, cubic denominator seven, cubic `27/28` lift and `27/28 > 0.94615981`. |
| `BoundedDegree` | formalized (arithmetic) | Lift of a `ρ` independent set under `m ≥ c α` (real and integral forms), the Berman–Fujito endpoint `(d² + 3d + 5)/((d + 1)(d + 3))`, the exact comparison with `0.94615981` for `d ≥ 11` and `4 ≤ d ≤ 10`, monotonicity of the required ratio and the decoding bound for maximum degree `Δ`. |
| `CitedResults` | hypotheses | The Berman–Fujito guarantee as the explicit hypothesis `BFGuarantee` and the end-to-end lift `bf_end_to_end`, `bf_regular_endpoint`. |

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
| Reverse direction for maximum degree `Δ` | BoundedDegree | `requiredRatio_mono`, `bounded_degree_required_eq`, `bounded_degree_decoded` |

## Cited, not proved

- Berman–Fujito independent-set approximation (`BFGuarantee`).
- Caro–Wei lower bound on the independence number.
- APX-completeness of cubic Maximum Independent Set (Alimonti–Kann).
- The Unique Games threshold `0.94615981` for unrestricted weighted MAX-`{1,2}`-HORN-SAT (Brakensiek–Huang–Zwick). The Unique Games Conjecture is not formalized.

## Not formalized in Lean

- The explicit graph and clause semantics proving `OPT(F_H) = m + α(H)` (Theorem `thm:identity`); Lean has the arithmetic core of the repair.
- Construction and polynomial running time of the repaired independent set.
- The Caro–Wei bound itself (only its division-free consequence `caro_wei_padding_bound` is stated).
- Lemma `lem:padding` as a graph statement (`m ≥ δ α(H)`); Lean has the arithmetic lift under the hypothesis `c α ≤ m`.
- The Berman–Fujito independent-set approximation algorithm (stated as the hypothesis `BFGuarantee` in `CitedResults`), APX-completeness of cubic Maximum Independent Set, and the Unique Games hardness theorem for unrestricted weighted MAX-`{1,2}`-HORN-SAT (only the decimal constant `0.94615981` is used).
- A gap-preserving reduction from a hard Horn family into the restricted family `{F_H}`, and any complexity-class consequence that depends on it.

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
