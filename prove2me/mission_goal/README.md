# Conditional P = NP mission

**Status.** This directory contains a reduction of the exact Prove2Me goal to the two open mission children `PNPMission.bhpz_algorithm` and `PNPMission.sat_np_complete`. Everything else in the proof is checked by Lean. Both children need proofs before the mission can be resolved.

[Mission goal on Prove2Me](https://prove2.me/theorems/32205016-de4c-5b3e-8cb5-703d26d7e548)

```lean
theorem solution (h : GapHardness) : PEqNP
```

## Files and manual upload

Extract the archive at the project root. All additions are under `prove2me/mission_goal/`. The original project's `prove2me/upload.py` targets a different theorem.

| Path within this directory | Purpose |
| --- | --- |
| `Solutions/Sol_PNPMission_p_eq_np_of_gap_hardness.lean` | File to submit for the existing goal **as a reduction** to `bhpz_algorithm` and `sat_np_complete`. |
| `Theorems/` | Local copies of the imported theorem signatures (`bhpz_algorithm`, `sat_np_complete` and the TM2 composition theorem). These follow the platform convention of using placeholder bodies. The composition theorem is already marked Proved on Prove2Me. |
| `Definitions/` | Copies of the four published definitions modules in the goal's preamble, for local checking. |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`, `CheckGoal.lean` | Reproduce the type check and inspect the proof dependencies. |

To submit the sketch, use the mission's environment (Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`) and submit the file in `Solutions/` on the linked parent theorem, with proof type `prove`. The published dependency mechanism tracks the two open children. No problem or proof was submitted during preparation.

[Prove2Me submission and reduction instructions](https://prove2.me/references/prove.md)

## What Lean checks

The file proves `solution : GapHardness → PEqNP` from `bhpz_algorithm` and `sat_np_complete`, in the following modules.

- `gapHardness_assembly`: for every formula the gap hypothesis supplies a gadget instance with optimum O, at least y times its size if the formula is satisfiable and at most n times its size otherwise. A score v with 0.977 O ≤ v ≤ O compared against 0.977 y times the size decides satisfiability.
- `PairProjection`: every language in P is in NP (a two-stack machine strips the pairing markers).
- `FormulaRepair`: a finite automaton recognizes exactly the image of `formulaBits`, which is injective. A two-stack machine returns its input when it is a formula encoding and `[false]` otherwise, so the `sat_np_complete` reduction followed by this machine outputs a well-formed formula on every input (`cookLevin_wellFormed`).
- `ImageTest`: the gadget values (`nae_gadget_value`, `exists_extension`, `opt_identity`) and `encodedImage_assembly`. The test recovers the encoding of Φ from that of Ξ(Φ), runs the algorithm of `bhpz_algorithm` on it, which writes one not-all-equal verdict per clause of Φ for an assignment σ of ratio at least 0.908, and compares the number of `true` verdicts with a fixed multiple of m. With v = 3m + val(Φ, σ), this proves the encoded image test from two polynomial-time constructions.
- `Extract`: a finite-state transducer and a two-stack machine map the encoding of Ξ(Φ) to the encoding of Φ.
- `Counter`, `Threshold`: the number of `true` verdicts of σ is val(Φ, σ) (`cntA_naeVerdicts`), and a machine with two token stacks decides P·m ≤ Q·#true for c = P/Q (`verdictThreshold`).

The composition of polynomial-time machines uses the published TM2 composition theorem. [Composition theorem](https://prove2.me/theorems/5b3ff7b0-a6cd-4c33-b40a-6fd6334ba249)

## Remaining proofs

1. `PNPMission.bhpz_algorithm`: a deterministic polynomial-time algorithm with ratio at least 0.908 on distinct-variable MAX NAE-3SAT, as a two-stack machine that writes, for the assignment it finds, one verdict per clause. The output has m bits whatever the size of the variable names.
2. `PNPMission.sat_np_complete`: Cook–Levin for the mission's verifier model.

## Local verification

From this directory run

```sh
lake exe cache get
lake build Solutions.Sol_PNPMission_p_eq_np_of_gap_hardness
lake env lean CheckGoal.lean
```

The audit checks the exact target type, the two-stack computation and the assembly theorem with explicit premises. The local signatures of the two open children account for `sorryAx` in the final `solution` dependency report. A successful local build verifies the reduction. Prove2Me determines the server verdict and tracks proofs of its imported theorems.
