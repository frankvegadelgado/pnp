# Conditional cubic minimum-maximal-matching route for the BHZ violation gap

Lean 4 formalization for *UGC + the Brakensiek–Huang–Zwick hard distribution + cubic edge domination (minimum maximal matching) + violation-preserving realization ⟹ P = NP* (`doc/paper.tex`). `formalization.yaml` is the machine-readable inventory; this file explains it.

## Main result

**Conditional implication.** If the stated BHZ gap bounds and a polynomial
zero-offset cubic realization are available, the cubic minimum-maximal-matching
algorithm distinguishes the BHZ promise. Together with UGC this would imply
`P = NP` (Theorem `thm:mmm-main`).

The route complements the BHZ maximization objective. For the BHZ matching distribution, direct evaluation gives completeness `c ≈ 0.9165449223` and soundness `s = γ*c ≈ 0.8743654333`, hence the minimization gap `(1-s)/(1-c) ≈ 1.50541549`. This exceeds the best published cubic minimum-maximal-matching ratio `25/18 + o(1) ≈ 1.388889`. Lean proves the conservative rational crossing

`(25/18)(1 - 229/250) < 1 - 0.95398(229/250)`.

Theorem `thm:mmm-main` is conditional on two items not supplied by the cited papers: a certified interval proof that the BHZ distribution has `c ≥ 229/250`, and a polynomial zero-offset realization `μ(G_Ψ) = λ(K - OPT(Ψ))` by connected cubic graphs. Under those hypotheses, a `(25/18 + η)` approximation distinguishes the BHZ promise. The classical cubic vertex-cover-to-edge-domination reduction does not suffice because its identity `μ(G′) = 2n + τ(G)` introduces a gap-compressing baseline.

The Lean development proves the arithmetic of this implication in `PNP.CitedResults`. The Unique Games Conjecture, the BHZ hardness theorem, the Cames van Batenburg algorithm, the completeness-floor certification and the cubic realization are not formalized.

## Repository layout

| Path | Content |
| --- | --- |
| `doc/paper.tex` | The manuscript. |
| `doc/biblio.bib` | The bibliography (BibTeX style `plainurl`). |
| `doc/formalization.md` | What Lean proves, what is cited, what is not formalized. |
| `formalization.yaml` | Module inventory with status of each module. |
| `PNP/CitedResults.lean` | The Lean module. |
| `Challenge.lean`, `Solution.lean` | Standalone challenge (imports only Mathlib) and its solution, compared by `lake comparator`. |
| `comparator.json` | The compared theorems, in the namespace `PNP.Public`. |
| `scripts/` | Lean and comparator checks. |

## Lean module

| Module | Status | What it contains |
| --- | --- | --- |
| `CitedResults` | formalized (arithmetic) | The cubic minimum-maximal-matching factor `25/18`, a certified rational slack `η = 1/1000`, the conservative BHZ completeness floor `229/250`, the threshold ceiling `0.95398`, the complementary-gap crossings, and the zero-offset minimization decision inequalities. |

## Lean theorems

| Paper | Lean module (`PNP.*`) | Lean theorems |
|---|---|---|
| `eq:mmm-crossing` | CitedResults | `bhz_violation_gap_above_cubic_mmm` |
| Explicit slack for `eq:mmm-crossing` | CitedResults | `bhz_violation_gap_above_cubic_mmm_with_slack` |
| Decision step of `lem:mmm-realization` | CitedResults | `mmm_yes_below_no_threshold` |
| Explicit BHZ decision step | CitedResults | `bhz_mmm_yes_below_no_threshold_with_slack` |

## Cited, not proved

- The Cames van Batenburg `25/18 + o(1)` approximation of minimum maximal matching on connected cubic graphs.
- The Unique Games Conjecture and the Brakensiek–Huang–Zwick hardness theorem for MAX CSP over `{x ∨ y, ¬x}`.

## Not formalized in Lean

- Certified interval derivation of the BHZ matching-distribution completeness floor `c ≥ 229/250`.
- A violation-preserving reduction to connected cubic minimum maximal matching.
- The Cames van Batenburg algorithm, the Unique Games Conjecture and the BHZ hardness theorem.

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

The map from the labelled statements of the paper to Lean theorems is in `doc/formalization.md`.
