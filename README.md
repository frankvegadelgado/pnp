# P = NP conditional on a MAX-3-XOR gadget with small baseline-to-bonus ratio

Lean 4 formalization, search script and manuscript (`doc/paper.tex`). Håstad: it is NP-hard to distinguish MAX-3-XOR instances of value at least `(1 − ε)m` from those of value at most `(1/2 + ε)m`. Brakensiek–Huang–Zwick give a polynomial-time algorithm of ratio `θ ≈ 0.95397990` for MAX CSP({x ∨ y, x, ¬x}). An affine gadget reduction from MAX-3-XOR to MAX CSP({x ∨ y, x, ¬x}) with `A/B < (α − 1/2)/(1 − α)`, `α = 0.95397` (threshold ≈ 9.8625), would give `P = NP` (Theorem `thm:main`). The value `1/2` is the random-assignment value and Håstad's barrier for MAX-3-XOR (Håstad 2001; Håstad–Venkatesh 2004), and the condition is necessary and sufficient for the argument (Lemmas `lem:gap`, `lem:conv`). A linear program over gadgets whose auxiliary variables use 115 of the 256 possible witness vectors gives `A/B ≥ 9.9031` (Proposition `prop:lower`).

## Repository layout

| Path | Content |
| --- | --- |
| `doc/paper.tex`, `doc/biblio.bib` | The manuscript and its bibliography. |
| `doc/formalization.md` | What Lean proves, what is cited, what is not formalized. |
| `formalization.yaml` | Machine-readable inventory. |
| `PNP/Gadget.lean` | Gap separation and the threshold arithmetic. |
| `Challenge.lean`, `Solution.lean`, `comparator.json` | Standalone challenge and its solution, compared by `lake comparator`. |
| `experiments/xor3_bhz_exact_minimum.py` | Exact minimum `A/B` over all gadgets from MAX-3-XOR to MAX CSP({x ∨ y, x, ¬x}) (one auxiliary variable per witness vector, LP with constraint generation). |
| `scripts/` | Lean and comparator checks. |

## Lean theorems

| Paper | Lean (`PNP.Gadget`) |
|---|---|
| Lemma `lem:gap` | `gap_separation` |
| Lemma `lem:conv` | `gap_necessary` |
| Proposition `prop:threshold` | `threshold_value`, `gadget_misses` |
| Proposition `prop:lower` (comparison with the threshold) | `computed_bounds_above_threshold` |

## Not formalized in Lean

Håstad's theorem, the random-assignment lemma (value `1/2`), the Brakensiek–Huang–Zwick algorithm, the composition, normal-form, symmetry and relaxation lemmas, Theorem `thm:main`, the computed gadgets and the linear-programming bounds.

## Gadget search

`xor3_bhz_exact_minimum.py` bounds `A/B` over gadgets with one auxiliary variable per witness vector. By default (`--vectors 40`, seed 1) it uses a random sample of 40 vectors, closed under permuting the source variables, which gives 115 vectors (Proposition `prop:lower`); `--vectors 0` uses all 256 vectors, which treats every gadget but takes much longer.

The console output of the run with `--vectors 40` is stored in `experiments/xor3_bhz_exact_minimum.txt`. The sample is random (seed 1), so the bounds in that file hold only for gadgets whose auxiliary witness vectors lie in that sample. The script writes the same file at every run, emptying it first.

Needs `numpy` and `scipy` (≥ 1.9); no package installation.


## Toolchain

Lean `v4.35.0-rc2` with Mathlib tag `v4.35.0-rc2`.

## Building and verifying

```bash
lake build
python3 scripts/check-lean-sources.py
bash scripts/verify-comparator.sh
```

## Compiling the paper

From the `doc` folder: `pdflatex paper`, `bibtex paper`, `pdflatex paper`, `pdflatex paper`.

## License

Apache-2.0 (`LICENSE`).
