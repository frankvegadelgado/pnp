# Conditional P = NP mission

**Status.** This directory contains a reduction of the exact Prove2Me goal to the two open mission children `PNPMission.bhpz_verdicts` and `PNPMission.sat_np_complete`. Everything else in the proof is checked by Lean. Both children need proofs before the mission can be resolved.

[Mission goal on Prove2Me](https://prove2.me/theorems/32205016-de4c-5b3e-8cb5-703d26d7e548)

```lean
theorem solution (h : GapHardness) : PEqNP
```

## Files and manual upload

Extract the archive at the project root. All additions are under `prove2me/mission_goal/`. The original project's `prove2me/upload.py` targets a different theorem.

| Path within this directory | Purpose |
| --- | --- |
| `Solutions/Sol_PNPMission_p_eq_np_of_gap_hardness.lean` | File to submit for the existing goal **as a reduction** to `bhpz_verdicts` and `sat_np_complete`. |
| `Theorems/` | The two mission children `bhpz_verdicts` and `sat_np_complete`, proved from the parts in `Theorems/Lemmas/`, and the local signature of the TM2 composition theorem, already marked Proved on Prove2Me. |
| `Theorems/Lemmas/` | The parts of the two children: proved assembly and machines, and the open parts listed below. |
| `Definitions/` | Copies of the four published definitions modules in the goal's preamble, for local checking. |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`, `CheckGoal.lean` | Reproduce the type check and inspect the proof dependencies. |

To submit the sketch, use the mission's environment (Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`) and submit the file in `Solutions/` on the linked parent theorem, with proof type `prove`. The published dependency mechanism tracks the two open children. No problem or proof was submitted during preparation.

[Prove2Me submission and reduction instructions](https://prove2.me/references/prove.md)

## What Lean checks

The file proves `solution : GapHardness → PEqNP` from `bhpz_verdicts` and `sat_np_complete`, in the following modules.

- `gapHardness_assembly`: for every formula the gap hypothesis supplies a gadget instance with optimum O, at least y times its size if the formula is satisfiable and at most n times its size otherwise. A score v with 0.977 O ≤ v ≤ O compared against 0.977 y times the size decides satisfiability.
- `PairProjection`: every language in P is in NP (a two-stack machine strips the pairing markers).
- `FormulaRepair`: a finite automaton recognizes exactly the image of `formulaBits`, which is injective. A two-stack machine returns its input when it is a formula encoding and `[false]` otherwise, so the `sat_np_complete` reduction followed by this machine outputs a well-formed formula on every input (`cookLevin_wellFormed`).
- `ImageTest`: the gadget values (`nae_gadget_value`, `exists_extension`, `opt_identity`) and `encodedImage_assembly`. The test recovers the encoding of Φ from that of Ξ(Φ), runs the algorithm of `bhpz_verdicts` on it, which writes one not-all-equal verdict per clause of Φ for an assignment σ of ratio at least 0.908, and compares the number of `true` verdicts with a fixed multiple of m. With v = 3m + val(Φ, σ), this proves the encoded image test from two polynomial-time constructions.
- `Extract`: a finite-state transducer and a two-stack machine map the encoding of Ξ(Φ) to the encoding of Φ.
- `Counter`, `Threshold`: the number of `true` verdicts of σ is val(Φ, σ) (`cntA_naeVerdicts`), and a machine with two token stacks decides P·m ≤ Q·#true for c = P/Q (`verdictThreshold`).

The composition of polynomial-time machines uses the published TM2 composition theorem. [Composition theorem](https://prove2.me/theorems/5b3ff7b0-a6cd-4c33-b40a-6fd6334ba249)

## The two mission children

Both children are proved in `Theorems/` from smaller parts in `Theorems/Lemmas/`.

`PNPMission.bhpz_verdicts` (`BHPZAssembly.lean`): the literal occurrences of an instance are numbered in clause order. A solver for the basic semidefinite relaxation with one vector per occurrence (occurrences of the same variable have correlation 1) followed by a rounding writes the value of an assignment σ at every occurrence, with val(σ) ≥ 0.9086 · 0.9999 · OPT ≥ 0.908 · OPT. The occurrence-value machine (`OccValue.lean`, proved in Lean with its running time) turns these values into the values of the literals, and the NaeFst transducer (`LinkMachines.lean`) into one verdict per clause. The SDP definitions (occurrences, feasible rational matrices with the four local-distribution inequalities per clause, relaxed value, matrix encoding) are in `BHPZDefs.lean`. The open parts are:

| Theorem | File | Status |
| --- | --- | --- |
| `PNPMission.bhpz_sdp_solver` | `Thm_PNPMission_bhpz_sdp_solver.lean` | cited: ellipsoid method (Grötschel, Lovász, Schrijver), ratio 1 − 1/10000 |
| `PNPMission.bhpz_rounding` | `Thm_PNPMission_bhpz_rounding.lean` | cited: Brakensiek, Huang, Potechin, Zwick rounding (≈ 0.9089), derandomized to 0.9086 |

`PNPMission.sat_np_complete` is the conjunction of:

| Theorem | File | Status |
| --- | --- | --- |
| `PNPMission.sat_in_np` | `Thm_PNPMission_sat_in_np.lean` | proved from the parts below |
| `PNPMission.cook_levin_hardness` | `Thm_PNPMission_cook_levin_hardness.lean` | proved in Lean (`CLHard.lean`) from the proved Prove2Me theorems `PvsNP.finite_work_realization` and `PvsNP.finite_binary_verifiers_reduce_to_sat`, with the input converter `CLConv.lean` and the CNF translator `CLTrans.lean` |

`PNPMission.sat_in_np` (`SatAssembly.lean`): the verifier reads `pairBits x w`, where `w` gives one value per literal occurrence of `x`. Its first stage (`SatStage1.lean`, proved in Lean with its running time) runs the formula automaton (`SatDfa.lean`) on `x`, checks that every clause has a literal made true by its value, and writes one record (variable, value) per occurrence, or a fixed inconsistent pair of records when a check fails. Its output always encodes a list of records whose names are lists of bits (`SatDefs.lean`). The checker then accepts when records with the same name have the same value:

| Theorem | File | Status |
| --- | --- | --- |
| `PNPMission.consistency_checker` | `Thm_PNPMission_consistency_checker.lean` | proved in Lean (`Checker.lean`, with its running time) |

## Prove2Me submission files

`PNPMission.bhpz_verdicts` replaces the published child `PNPMission.bhpz_algorithm` in the reduction: the algorithm writes one not-all-equal verdict per clause instead of an assignment. The files below are the exact uploads, checked by the workflow (`Checks/` prints their axioms).

| Upload | File |
| --- | --- |
| definition `PNPMission_BHPZRelaxation` | `Definitions/Def_PNPMission_BHPZRelaxation.lean` |
| problems `PNPMission.bhpz_sdp_solver`, `PNPMission.bhpz_rounding`, `PNPMission.cook_levin_hardness` (cited, open) | `Theorems/Thm_PNPMission_<name>.lean` |
| problems `PNPMission.bhpz_verdicts`, `PNPMission.gap_test_in_P` | statements of `Theorems/Thm_PNPMission_bhpz_verdicts.lean` and `Theorems/Thm_PNPMission_gap_test_in_P.lean` |
| proof of `PNPMission.bhpz_verdicts` (sketch on the two BHPZ parts) | `Solutions/Sol_PNPMission_bhpz_verdicts.lean` |
| proof of `PNPMission.sat_np_complete` (sketch on `cook_levin_hardness`) | `Solutions/Sol_PNPMission_sat_np_complete.lean` |
| proof of `PNPMission.cook_levin_hardness` (on the proved `PvsNP` theorems) | `Solutions/Sol_PNPMission_cook_levin_hardness.lean` |
| proof of the goal (sketch on `bhpz_verdicts` and `sat_np_complete`) | `Solutions/Sol_PNPMission_p_eq_np_of_gap_hardness.lean` |
| proof of `PNPMission.gap_test_in_P` (sketch on `bhpz_verdicts`) | `Solutions/Sol_PNPMission_gap_test_in_P.lean` |

`PNPMission.gap_test_in_P`: for rationals `0 ≤ n < y ≤ 1` with `n < 0.977·y`, a language in P contains the encoding of every image `Ξ(Φ)` (with `m > 0` clauses on distinct variables) whose optimum is at least `y·4m`, and no image whose optimum is at most `n·4m`. So on the family `𝓕` the gap of `GapHardness` is decidable in polynomial time, and `GapHardness` can hold only if P = NP.

## Reductions between 3SAT, MAX-XOROR and MAX-E3SAT

Sections 5–7 of `doc/paper.tex` are published in the mission as proved theorems and linked as milestones. The goal does not use them. The definitions are in `Definitions/Def_PNPMission_Reductions.lean` (published as `PNPMission_Reductions`); each statement is in `Theorems/Thm_PNPMission_<name>.lean` and its accepted proof in `Solutions/Sol_PNPMission_<name>.lean`.

| Paper | Theorems |
| --- | --- |
| 3SAT to MAX-XOROR (Lemma 7, Proposition 8, Lemma 9) | `sat_gadget_value`, `psi_distinct`, `psi_upper`, `psi_extend`, `psi_opt`, `sat_iff_psi_sat` |
| MAX-XOROR to MAX-E3SAT (Lemmas 10–11, Corollary 12, Proposition 13) | `xsat_gadget_value`, `xsat_distinct`, `xsat_value`, `xsat_opt`, `xor_sat_iff_xsat_sat`, `xsat_completeness`, `xsat_soundness`, `xsat_ratio`, `xsat_ratio_sat` |
| MAX NAE-3SAT to MAX-E3SAT (Lemma 14, Corollary 15, Proposition 16) | `nae_sat_distinct`, `nae_sat_value`, `nae_sat_upper`, `nae_sat_extend`, `nae_sat_opt`, `nae_sat_completeness`, `nae_sat_soundness`, `nae_sat_ratio`, `nae_sat_ratio_sat` |

The proofs import the published theorems `PNPMission.xi_distinct`, `PNPMission.xiVal_le` and `PNPMission.exists_extension`, whose local signatures are in `Theorems/`.

## Local verification

From this directory run

```sh
lake exe cache get
lake build Solutions.Sol_PNPMission_p_eq_np_of_gap_hardness
lake env lean CheckGoal.lean
```

The audit checks the exact target type, the two-stack computation and the assembly theorem with explicit premises. The local signatures of the two open children account for `sorryAx` in the final `solution` dependency report. A successful local build verifies the reduction. Prove2Me determines the server verdict and tracks proofs of its imported theorems.
