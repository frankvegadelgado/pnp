# A Distinct-Variable MAX-XOROR Gadget and a Conditional P = NP Consequence

Current SDP implementation status is documented in [SDP_OUTPUT_ROUNDING.md](zwick/SDP_OUTPUT_ROUNDING.md). The compact rational output has a proved numerical contract and an O(m^2 log(m+1)) encoded-size bound; polynomial bit complexity, the TM2 solver, and deterministic rounding remain unfinished. This does not complete the mission.

Lean 4 formalization and manuscript (`doc/paper.tex`). A MAX-XOROR clause is `ℓ₁ ∨ (ℓ₂ ⊕ ℓ₃)` for literals `ℓ₁, ℓ₂, ℓ₃`. Four such clauses with three auxiliary variables replace each clause of MAX NAE-3SAT (Lemma `lem:gadget`): three are satisfied when the three literals are equal and all four otherwise, so `OPT(Ξ(Φ)) = 3m + OPT(Φ)` (Lemma `lem:comp`). Proposition `prop:distinct` shows that the fresh literals make every target clause use three distinct variables, and Proposition `prop:hastad_coverage` shows that every image instance satisfies Håstad's syntactic preconditions for $3/4$ approximation resistance on MAX-XOROR while Håstad's $(1 - \varepsilon)$ versus $(3/4 + \varepsilon)$ parameters satisfy `n < 0.977·y` for `0 < ε < 0.227 / 1.977`. Brakensiek–Huang–Potechin–Zwick give a polynomial-time algorithm of ratio `ρ ≈ 0.9089` for MAX NAE-3SAT, hence the image instances have a polynomial-time algorithm of ratio at least `0.977` (Proposition `prop:ratio`). If it is NP-hard to distinguish, on these instances, `OPT ≥ y·|Ξ|` from `OPT ≤ n·|Ξ|` with `n < 0.977·y`, then `P = NP` (Theorem `thm:main`).

## Background cited, not formalized

Håstad's *Some Optimal Inapproximability Results* (JACM, 2001, Theorem 6.14 / Section 6.3) establishes the optimal $3/4$ approximation-resistance threshold for general distinct-variable MAX-XOROR (`x₁ ∨ (x₂ ⊕ x₃)`, which accepts $6$ of $8$ triples and contains the odd-parity set $S = \{(0,0,1),(0,1,0),(1,0,0),(1,1,1)\}$ supporting a uniform pairwise-independent distribution $\mu$ in Håstad's folded Long Code PCP verifier). Proposition `prop:distinct` (`PNP.Gadget.xi_distinct`) proves that every clause of every image instance in `F` uses three distinct variables, for every choice of the signs of the source and fresh literals, and Proposition `prop:hastad_coverage` verifies that every instance in `F` satisfies Håstad's syntactic preconditions—three distinct variables per clause without variable-repetition degeneracies, and free literal polarity/negation (`PNP.Gadget.distinct_polarity_free`)—while showing quantitatively that Håstad's $(1 - \varepsilon)$ versus $(3/4 + \varepsilon)$ parameters satisfy `n < 0.977·y` for `0 < ε < 0.227 / 1.977` (`PNP.Gadget.hastad_threshold_iff`, `PNP.Gadget.hastad_gap_decides`). All of these are checked by `comparator.json`.

## Repository layout

| Path | Content |
| --- | --- |
| `doc/paper.tex`, `doc/biblio.bib` | The manuscript and its bibliography. |
| `doc/formalization.md` | What Lean proves, what `comparator.json` checks, what is cited, and what is not formalized. |
| `formalization.yaml` | Machine-readable inventory. |
| `PNP/Gadget.lean` | The gadget value on every assignment, the distinct variables and free polarity of the clauses of `Ξ(Φ)`, and the ratio and threshold inequalities. |
| `PNP/Semantics.lean` | Instances, values and optima of MAX NAE-3SAT and of `Ξ(Φ)`; Lemma `lem:comp` and Proposition `prop:ratio`. |
| `PNP/CitedResults.lean` | The cited approximation guarantee, the gap-reduction hypothesis, and the combinatorial core of Theorem `thm:main`. |
| `Challenge.lean`, `Solution.lean`, `comparator.json` | Standalone challenge and its solution for the gadget value, distinct-variable, polarity, inequality, composition, ratio and conditional-core theorems, compared by `lake comparator`. |
| `scripts/` | Lean and comparator checks. |

## Lean theorems and Comparator scope

| Paper | Lean (`PNP.Gadget`, `PNP.Semantics`, `PNP.Cited`) | Checked by `comparator.json` |
|---|---|---|
| Lemma `lem:gadget` | `nae_gadget_value` | Yes (`PNP.Public.nae_gadget_value`) |
| Proposition `prop:distinct` (single gadget) | `gadget_distinct` | Yes (`PNP.Public.gadget_distinct`) |
| Proposition `prop:distinct` (every clause of `Ξ(Φ)`, all signs) | `xi_distinct`, `xiBlock_length` | Yes (`PNP.Public.image_distinct`, `PNP.Public.image_block_length`) |
| Proposition `prop:hastad_coverage` (free polarity) | `distinct_polarity_free` | Yes (`PNP.Public.polarity_free`) |
| Proposition `prop:hastad_coverage` (threshold) | `ratio_three_quarters`, `hastad_threshold_iff`, `hastad_gap_decides`, `floor_three_quarters` | Yes (`PNP.Public.ratio_three_quarters`, `PNP.Public.hastad_threshold_iff`, `PNP.Public.hastad_gap_decides`, `PNP.Public.floor_three_quarters`) |
| Lemma `lem:comp` (1), (2), (3) | `xiVal_le`, `exists_extension`, `opt_identity` | Yes (`PNP.Public.comp_upper`, `PNP.Public.comp_extend`, `PNP.Public.comp_opt`) |
| Proposition `prop:ratio` (ratio on `Ξ(Φ)`) | `ratio_on_image` | Yes (`PNP.Public.ratio_on_image`) |
| Proposition `prop:ratio` (inequality) | `ratio_lower`, `family_ratio` | Yes (`PNP.Public.ratio_lower`, `PNP.Public.family_ratio`) |
| Theorem `thm:main` (comparison) | `decide_gap` | Yes (`PNP.Public.decide_gap`) |
| Theorem `thm:main` (combinatorial core) | `main_decides` | Yes (`PNP.Public.main_decides`) |

## Cited results and hypotheses in Lean

`PNP/CitedResults.lean` states the cited and open ingredients of Theorem `thm:main` as explicit hypotheses; no axioms are used.

- `NaeRatio ρ A` (Theorem `thm:alg`, Brakensiek–Huang–Potechin–Zwick): the assignment `A m Φ` of every MAX NAE-3SAT instance `Φ` on distinct variables has value at least `ρ·OPT(Φ)`. That `A` runs in polynomial time and that `ρ ≈ 0.9089` are the cited content and are not formalized.
- `GapReduction Form Sat y n` (the MAX-XOROR Gap-Hardness Hypothesis on `F`): instances `Ξ(Φ_f)` with `OPT ≥ y·|Ξ|` for satisfiable `f` and `OPT ≤ n·|Ξ|` otherwise. That the map is a polynomial-time many-one reduction is not formalized.
- Håstad's worst-case $3/4$ hardness theorem is cited and not stated in Lean; the arithmetic comparing its parameters with `0.977` is proved in `PNP.Gadget`.

`PNP.Cited.main_decides` (`PNP.Public.main_decides`) is the combinatorial core of Theorem `thm:main`: from `n < 0.977·y`, `NaeRatio ρ A` with `ρ ≥ 0.908`, and a `GapReduction`, every `f` has an assignment `τ` of `Ξ(Φ_f)` such that `f` is satisfiable exactly when `τ` has value at least `0.977·y·|Ξ|`.

## Not formalized in Lean

Polynomial running time, NP-hardness and the class equality `P = NP` (the final step of `Theorem thm:main`); the algorithm of Brakensiek–Huang–Potechin–Zwick and its polynomial running time (`Theorem thm:alg`); Håstad's worst-case $3/4$ hardness theorem; and the identification of Håstad's syntactic preconditions with the distinct-variable and free-polarity properties proved in Lean (`Proposition prop:hastad_coverage`).

## Prove2.me mission

The statements of the paper form the Prove2.me mission [P vs NP from MAX-XOROR gap hardness](https://prove2.me/missions/P_vs_NP_from_MAX-XOROR_gap_hardness), whose goal is `PNPMission.p_eq_np_of_gap_hardness`: the MAX-XOROR Gap-Hardness Hypothesis on `F` implies `P = NP`. The Lean proof of the goal (directory `prove2me/mission_goal`) depends only on two well-known published theorems that are not formalized in Lean yet:

- `PNPMission.sat_np_complete`: the Cook–Levin theorem (Cook 1971; Levin 1973), satisfiability of CNF formulas is NP-complete.
- `PNPMission.bhpz_algorithm`: the polynomial-time approximation algorithm of Brakensiek, Huang, Potechin and Zwick for MAX NAE-3SAT, of ratio `ρ ≈ 0.9089 ≥ 0.908`.

Everything else in the proof of the goal, including the Turing machines for every polynomial-time step, is proved in Lean.

Mission link: https://prove2.me/missions/P_vs_NP_from_MAX-XOROR_gap_hardness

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