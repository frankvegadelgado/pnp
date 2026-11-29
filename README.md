# P = NP conditional on the NP-hardness of MAX-XOROR instances obtained from MAX NAE-3SAT

Lean 4 formalization and manuscript (`doc/paper.tex`). A MAX-XOROR clause is `ℓ₁ ∨ (ℓ₂ ⊕ ℓ₃)` for literals `ℓ₁, ℓ₂, ℓ₃`. Four such clauses with three auxiliary variables replace each clause of MAX NAE-3SAT (Lemma `lem:gadget`): three are satisfied when the three literals are equal and all four otherwise, so `OPT(Ξ(Φ)) = 3m + OPT(Φ)` (Lemma `lem:comp`). Brakensiek–Huang–Potechin–Zwick give a polynomial-time algorithm of ratio `ρ ≈ 0.9089` for MAX NAE-3SAT, hence the image instances have a polynomial-time algorithm of ratio at least `0.977` (Proposition `prop:ratio`). If it is NP-hard to distinguish, on these instances, `OPT ≥ y·|Ξ|` from `OPT ≤ n·|Ξ|` with `n < 0.977·y`, then `P = NP` (Theorem `thm:main`). The hypothesis is not established here.

## Repository layout

| Path | Content |
| --- | --- |
| `doc/paper.tex`, `doc/biblio.bib` | The manuscript and its bibliography. |
| `doc/formalization.md` | What Lean proves, what is cited, what is not formalized. |
| `formalization.yaml` | Machine-readable inventory. |
| `PNP/Gadget.lean` | The gadget value on every assignment, the distinct variables of its clauses and the ratio inequalities. |
| `Challenge.lean`, `Solution.lean`, `comparator.json` | Standalone challenge and its solution, compared by `lake comparator`. |
| `scripts/` | Lean and comparator checks. |

## Lean theorems

| Paper | Lean (`PNP.Gadget`) |
|---|---|
| Lemma `lem:gadget` | `nae_gadget_value` |
| Proposition `prop:ratio` (inequality) | `ratio_lower`, `family_ratio` |
| Theorem `thm:main` (comparison) | `decide_gap` |
| Distinct variables in the gadget clauses | `gadget_distinct` |

## Not formalized in Lean

The algorithm of Brakensiek–Huang–Potechin–Zwick, the composition lemma `lem:comp`, the algorithm of Proposition `prop:ratio` and the complexity-theoretic conclusion of Theorem `thm:main`.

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
