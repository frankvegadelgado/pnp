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
| `PNP/CitedResults.lean` | Cited constants and their arithmetic. |
| `PNP/EdgeDomination.lean` | Matchings, `μ(G)`, edge domination, `3n ≤ 10 μ(G)` on cubic graphs. |
| `PNP/Violation.lean` | Weighted MAX CSP instances, `Viol(Ψ)`, complement of the promise. |
| `PNP/Realization.lean` | Cubic approximation ratio, crossing, Lemma `lem:mmm-realization`. |
| `Challenge.lean`, `Solution.lean` | Standalone challenge (imports only Mathlib) and its solution, compared by `lake comparator`. |
| `comparator.json` | The compared theorems, in the namespace `PNP.Public`. |
| `scripts/` | Lean and comparator checks. |

## Lean modules

| Module | Status | What it contains |
| --- | --- | --- |
| `EdgeDomination` | formalized | Graph semantics of maximal matchings and edge-dominating sets, `μ(G)` = edge domination number, `3n ≤ 10 μ(G)` for cubic graphs. |
| `Violation` | formalized | Weighted instances of MAX CSP over `{x ∨ y, ¬x}`, `OPT`, `Viol`, complement of the BHZ promise. |
| `Realization` | formalized | Ratio `25/18 + 5/(3n)`, small graphs exactly, crossing for all `c ≥ 229/250`, decision step of Lemma `lem:mmm-realization`. |
| `CitedResults` | formalized (arithmetic) | The cubic minimum-maximal-matching factor `25/18`, a certified rational slack `η = 1/1000`, the conservative BHZ completeness floor `229/250`, the threshold ceiling `0.95398`, the complementary-gap crossings, and the zero-offset minimization decision inequalities. |

## Lean theorems

| Paper | Lean module (`PNP.*`) | Lean theorems |
|---|---|---|
| `eq:mmm-crossing` | CitedResults | `bhz_violation_gap_above_cubic_mmm` |
| Explicit slack for `eq:mmm-crossing` | CitedResults | `bhz_violation_gap_above_cubic_mmm_with_slack` |
| Decision step of `lem:mmm-realization` | CitedResults | `mmm_yes_below_no_threshold` |
| Explicit BHZ decision step | CitedResults | `bhz_mmm_yes_below_no_threshold_with_slack` |
| Relaxed realization: two-sided bounds, additive offset, tolerance `α ≤ λK/50` | Realization | `decides_two_sided`, `offset_separates`, `offset_tolerance_bhz` |

## Implication for P = NP

The chain proved or assumed in this repository is:

1. **UGC + the BHZ hardness theorem (cited):** for `c, s` with `s ≤ 0.95398 c` it is NP-hard to distinguish `OPT ≥ cK` from `OPT ≤ sK` for MAX CSP over `{x ∨ y, ¬x}`.
2. **(H1)** `c ≥ 229/250` for the BHZ matching distribution (not a result of any reference).
3. **(H2)** A polynomial-time map `Ψ ↦ G_Ψ` to connected cubic graphs with `μ(G_Ψ) = λ Viol(Ψ)` (not a result of any reference).
4. **Lean (`PNP.Realization`):** with the cited Cames van Batenburg bound, a maximal matching of size at most `(25/18 + 1/1000) μ(G_Ψ)` exists, and its size decides the promise (`decides_promise_bhz`).
5. **Outside Lean:** an NP-hard promise problem decided in polynomial time gives `P = NP`.

Hence **UGC + (H1) + (H2) ⟹ P = NP** (Theorem `thm:mmm-main`). Steps 1, 2, 3 and 5 are not proved in Lean; (H2) is open and is the condition that would have to be established for the implication to apply.

## Hypotheses

The hypotheses are of two kinds, and the Lean statements and the manuscript keep them apart.

- **Results of the references (cited, not proved here):** the Unique Games Conjecture; the Brakensiek–Huang–Zwick hardness theorem; the Cames van Batenburg bound `5n/12 + 1/2` for connected cubic graphs (hypotheses `halg` and `hMn` in `PNP.Realization`).
- **Conditions that are not a result of any reference (remain to be proved):** (H1) a certified interval proof of `c ≥ 229/250` for the BHZ matching distribution (hypothesis `hc`), and (H2) a polynomial-time realization `μ(G_Ψ) = λ Viol(Ψ)` by connected cubic graphs (hypothesis `hμ`). The implication is stated under them; they are not assumed to hold.

## Tolerance of the realization

`PNP.Realization` also proves that (H2) need not hold with zero offset. `decides_two_sided` needs only `μ ≤ U` in the completeness case and `L ≤ μ` in the soundness case with `r U < L`. `offset_separates` shows that a realization `μ = α + λ Viol` decides the promise when `(r - 1) α < λ ((1 - s) - r (1 - c)) K`, and `offset_tolerance_bhz` instantiates this with `r = 25/18 + 1/1000`, `c ≥ 229/250` and `s ≤ 0.95398 c`: every offset `α ≤ λK/50` is tolerated.

The Yannakakis–Gavril reduction (SIAM J. Appl. Math. 38 (1980), Theorem 1, cited, not formalized) gives for a graph `G` of maximum degree 3 a graph `G′` of maximum degree 3 with `μ(G′) = 2|V(G)| + τ(G)`. In the vertex-cover form of the BHZ problem (a clause `x_u ∨ x_v` per edge and `¬x_v` per vertex) `Viol = τ(G)`, so the offset is `α = 2|V(G)|`, which exceeds the tolerance `λK/50`. The script `experiments/gadget_split.py yg` tests this construction.

## Status of (H1)

The completeness of the BHZ matching distribution is defined in Section 4.2 of Brakensiek–Huang–Zwick (Propositions 4.5 and 4.6) from the parameters `b*` and `γ*` of their Theorem 4.4: `ρ = -(1+b*)/(1-b*)`, `p₂/p₁ = Φ(√((1-ρ)/(1+ρ)) · Φ⁻¹(γ*(1+b*)/2))`, `p₁ + p₂ = 1`, `c = p₁ + p₂(1-b*)/2`. The script `experiments/bhz_completeness.py` evaluates `c` on a `21 × 21` grid of the box `b* ∈ [-0.1824167935 ± 10⁻⁶]`, `γ* ∈ [0.9539798, 0.95398]` of Theorem 4.4. It gives `c(b₀, 0.9539799) = 0.9165449223`, a minimum `c = 0.9165447062`, which exceeds `229/250` by `5.447·10⁻⁴`, and `(1-s)/(1-c) = 1.505413 > 25/18` at the minimum. This is a floating-point evaluation of a cited definition; it is not an interval-arithmetic certificate and it is not checked in Lean.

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
