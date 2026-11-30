# A Distinct-Variable MAX-XOROR Gadget and a Conditional P = NP Consequence

Lean 4 formalization and manuscript (`doc/paper.tex`). A MAX-XOROR clause is `ℓ₁ ∨ (ℓ₂ ⊕ ℓ₃)` for literals `ℓ₁, ℓ₂, ℓ₃`. Four such clauses with three auxiliary variables replace each clause of MAX NAE-3SAT (Lemma `lem:gadget`): three are satisfied when the three literals are equal and all four otherwise, so `OPT(Ξ(Φ)) = 3m + OPT(Φ)` (Lemma `lem:comp`). Proposition `prop:distinct` shows that the fresh literals make every target clause use three distinct variables, and Proposition `prop:hastad_coverage` shows that every image instance satisfies Håstad's syntactic preconditions for $3/4$ approximation resistance on MAX-XOROR while Håstad's $(1 - \varepsilon)$ versus $(3/4 + \varepsilon)$ parameters satisfy `n < 0.977·y` for `0 < ε < 0.227 / 1.977`. Brakensiek–Huang–Potechin–Zwick give a polynomial-time algorithm of ratio `ρ ≈ 0.9089` for MAX NAE-3SAT, hence the image instances have a polynomial-time algorithm of ratio at least `0.977` (Proposition `prop:ratio`). If it is NP-hard to distinguish, on these instances, `OPT ≥ y·|Ξ|` from `OPT ≤ n·|Ξ|` with `n < 0.977·y`, then `P = NP` (Theorem `thm:main`). The structured-image restriction of the hypothesis on `F` is not established here.

## Background cited, not formalized

Håstad's *Some Optimal Inapproximability Results* (JACM, 2001, Theorem 6.14 / Section 6.3) establishes the optimal $3/4$ approximation-resistance threshold for general distinct-variable MAX-XOROR (`x₁ ∨ (x₂ ⊕ x₃)`, which accepts $6$ of $8$ triples and contains the odd-parity set $S = \{(0,0,1),(0,1,0),(1,0,0),(1,1,1)\}$ supporting a uniform pairwise-independent distribution $\mu$ in Håstad's folded Long Code PCP verifier). Proposition `prop:distinct` (supported at the single-gadget level by `PNP.Gadget.gadget_distinct`) proves that every instance in `F` uses three distinct variables per clause, and Proposition `prop:hastad_coverage` (proved in `doc/paper.tex`, not formalized in Lean) verifies that every instance in `F` satisfies Håstad's syntactic preconditions—three distinct variables per clause without variable-repetition degeneracies, and free literal polarity/negation—while showing quantitatively that Håstad's $(1 - \varepsilon)$ versus $(3/4 + \varepsilon)$ parameters satisfy `n < 0.977·y` for `0 < ε < 0.227 / 1.977`. Håstad's worst-case theorem does not establish the structured-image restriction of the gap hypothesis on `F`.

## Repository layout

| Path | Content |
| --- | --- |
| `doc/paper.tex`, `doc/biblio.bib` | The manuscript and its bibliography. |
| `doc/formalization.md` | What Lean proves, what `comparator.json` checks, what is cited, and what is not formalized. |
| `formalization.yaml` | Machine-readable inventory. |
| `PNP/Gadget.lean` | The gadget value on every assignment, the distinct variables of its clauses, and the ratio inequalities. |
| `Challenge.lean`, `Solution.lean`, `comparator.json` | Standalone challenge and its solution for the four core valuation and inequality theorems, compared by `lake comparator`. |
| `scripts/` | Lean and comparator checks. |

## Lean theorems and Comparator scope

| Paper | Lean (`PNP.Gadget`) | Checked by `comparator.json` |
|---|---|---|
| Lemma `lem:gadget` | `nae_gadget_value` | Yes (`PNP.Public.nae_gadget_value`) |
| Proposition `prop:distinct` (single gadget) | `gadget_distinct` | No (proved in `PNP.Gadget`, excluded from `comparator.json`) |
| Proposition `prop:ratio` (inequality) | `ratio_lower`, `family_ratio` | Yes (`PNP.Public.ratio_lower`, `PNP.Public.family_ratio`) |
| Theorem `thm:main` (comparison) | `decide_gap` | Yes (`PNP.Public.decide_gap`) |

## Not formalized in Lean

The algorithm of Brakensiek–Huang–Potechin–Zwick (`Theorem thm:alg`), Håstad's worst-case $3/4$ hardness theorem, the composition lemma (`Lemma lem:comp`), the algorithm on the image instances (`Proposition prop:ratio`), Håstad precondition and threshold comparison (`Proposition prop:hastad_coverage`), and the complexity-theoretic conclusion (`Theorem thm:main`).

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