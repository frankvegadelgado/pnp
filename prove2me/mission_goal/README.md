# Conditional P = NP mission

**Status.** This directory contains a reduction of the exact Prove2Me goal to two open statements: the proposed child `PNPMission.encoded_image_threshold` and the mission child `PNPMission.sat_np_complete`. Both need proofs before the mission can be resolved.

[Mission goal on Prove2Me](https://prove2.me/theorems/32205016-de4c-5b3e-8cb5-703d26d7e548)

```lean
theorem solution (h : GapHardness) : PEqNP
```

## Files and manual upload

Extract the archive at the project root. All additions are under `prove2me/mission_goal/`. The original project's `prove2me/upload.py` targets a different theorem.

| Path within this directory | Purpose |
| --- | --- |
| `Solutions/Sol_PNPMission_p_eq_np_of_gap_hardness.lean` | File to submit for the existing goal **as a reduction**, after the child statement `encoded_image_threshold` is registered. |
| `child-problems/PNPMission_encoded_image_threshold.json` | Proposed public child statement for the encoded image test. |
| `Theorems/` | Local copies of the imported theorem signatures (`encoded_image_threshold`, `sat_np_complete` and the TM2 composition theorem). These follow the platform convention of using placeholder bodies. The composition theorem is already marked Proved on Prove2Me. |
| `Definitions/` | Copies of the four published definitions modules in the goal's preamble, for local checking. |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`, `CheckGoal.lean` | Reproduce the type check and inspect the proof dependencies. |

To submit a sketch yourself, register the child statement `encoded_image_threshold` in the mission's environment (Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`). The JSON file is a single-problem payload for `POST /api/v1/submit-problem`. Once the child theorem module is available, submit the file in `Solutions/` on the linked parent theorem, with proof type `prove`. The published dependency mechanism tracks the two open statements. The archive itself is a transport package. No problem or proof was submitted during preparation.

[Prove2Me submission and reduction instructions](https://prove2.me/references/prove.md)

## What Lean checks

For every formula, the gap hypothesis supplies a nonempty gadget with optimum O. A positive instance has O at least y times the gadget size. A negative instance has O at most n times that size. The proposed test compares a score v satisfying 0.977 O ≤ v ≤ O against 0.977 y times the size. Multiplication of the strict gap by the positive size proves strict rejection in the negative case. This establishes correctness of the composed language test on formula encodings.

The gap hypothesis specifies its reduction on formula encodings only, so the reduction from an NP language must output a well-formed `formulaBits` string on *every* input. The module `PNPMission.FormulaRepair` proves this from `sat_np_complete`, whose reduction may output malformed strings. A finite automaton recognizes exactly the image of `formulaBits` (`accepts_iff`), and `formulaBits` is injective (`formulaBits_inj`). A two-stack machine runs the automaton while copying its input to the second stack, then returns the input if it is accepted and `[false]`, the encoding of the unsatisfiable formula `[[]]`, otherwise (`computable`, at most `2|s| + 2` steps). Composing it with the `sat_np_complete` reduction gives `cookLevin_wellFormed`. Two polynomial-time preimages then give a decider for the original verifier language. The proof uses the published TM2 composition theorem. [Composition theorem](https://prove2.me/theorems/5b3ff7b0-a6cd-4c33-b40a-6fd6334ba249)

For the reverse inclusion, the supplied two-stack machine discards marker bits and returns the data bits in order in at most input length plus two steps. A verifier uses the empty witness and calls the original decider on those data bits. The code proves the machine bound and the pairing identity.

## Remaining proofs

1. Construct a deterministic polynomial-time test with the stated score guarantee on encoded gadget images (`encoded_image_threshold`). The mission's value bound supplies an assignment existentially. The open child requires the decision bit to be computed by a single polynomial-time machine at each fixed threshold.
2. Prove the mission child `PNPMission.sat_np_complete` (Cook–Levin for the mission's verifier model).

## Local verification

From this directory run

```sh
lake exe cache get
lake build Solutions.Sol_PNPMission_p_eq_np_of_gap_hardness
lake env lean CheckGoal.lean
```

The audit checks the exact target type, the two-stack computation and the assembly theorem with explicit premises. The local theorem signatures account for `sorryAx` in the final `solution` dependency report. A successful local build verifies the reduction. Prove2Me determines the server verdict and tracks proofs of its imported theorems.
