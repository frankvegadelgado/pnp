# A Distinct-Variable MAX-XOROR Gadget and a Conditional P = NP Consequence

Lean 4 formalization and manuscript (`doc/paper.tex`). A MAX-XOROR clause is `ℓ₁ ∨ (ℓ₂ ⊕ ℓ₃)` for literals `ℓ₁, ℓ₂, ℓ₃`. Four such clauses with three auxiliary variables replace each clause of MAX NAE-3SAT (Lemma `lem:gadget`): three are satisfied when the three literals are equal and all four otherwise, so `OPT(Ξ(Φ)) = 3m + OPT(Φ)` (Lemma `lem:comp`). Proposition `prop:distinct` shows that the fresh literals make every target clause use three distinct variables, and Proposition `prop:hastad_coverage` shows that every image instance satisfies Håstad's structural preconditions for $3/4$ approximation resistance on MAX-XOROR while Håstad's $(1 - \varepsilon)$ versus $(3/4 + \varepsilon)$ gap lies inside `n < 0.977·y` for `0 < ε < 0.227 / 1.977`. Brakensiek–Huang–Potechin–Zwick give a polynomial-time algorithm of ratio `ρ ≈ 0.9089` for MAX NAE-3SAT, hence the image instances have a polynomial-time algorithm of ratio at least `0.977` (Proposition `prop:ratio`). If it is NP-hard to distinguish, on these instances, `OPT ≥ y·|Ξ|` from `OPT ≤ n·|Ξ|` with `n < 0.977·y`, then `P = NP` (Theorem `thm:main`). The structured-image restriction of the hypothesis on `F` is not established here.

## Background cited, not formalized

Håstad's *Some Optimal Inapproximability Results* (JACM, 2001) establishes the optimal $3/4$ approximation resistance threshold for general MAX-XOROR (`x₁ ∨ (x₂ ⊕ x₃)`, which accepts $6$ of $8$ assignments and supports a balanced pairwise-independent distribution on its four odd-parity triples via Fourier-analytic PCPs). Proposition `prop:distinct` (formalized by `gadget_distinct`) and Proposition `prop:hastad_coverage` prove that every instance in `F` satisfies Håstad's structural preconditions—three distinct variables per clause without variable-repetition degeneracies, and free literal polarity/negation—and verify quantitatively that Håstad's $(1 - \varepsilon)$ versus $(3/4 + \varepsilon)$ threshold satisfies `n < 0.977·y` for `0 < ε < 0.227 / 1.977`, covering the gap parameters of the hypothesis. Håstad's worst-case theorem does not establish the structured-image restriction of the gap hypothesis on `F`.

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
| Proposition `prop:distinct` & `prop:hastad_coverage` (distinct variables) | `gadget_distinct` |
| Proposition `prop:ratio` (inequality) | `ratio_lower`, `family_ratio` |
| Theorem `thm:main` (comparison) | `decide_gap` |
| Distinct variables in the gadget clauses | `gadget_distinct` |

## Not formalized in Lean

The algorithm of Brakensiek–Huang–Potechin–Zwick, Håstad's worst-case $3/4$ hardness theorem, the composition lemma `lem:comp`, the algorithm of Proposition `prop:ratio`, the threshold-coverage arithmetic of Proposition `prop:hastad_coverage`, and the complexity-theoretic conclusion of Theorem `thm:main`.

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
