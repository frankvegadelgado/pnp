> Later implementation correction: see `SDP_OUTPUT_ROUNDING.md` for the explicit data-materialization boundary and its regressions.

Historical oracle-stage report. Mission-specific coefficient cuts and
affine coordinates have since been added; see `SDP_OPTIMIZATION_INTERFACE.md`.

# Executable rational PSD and separation oracles

This update adds a verified computational primitive for the numerical SDP
optimizer: exact PSD testing, rational separating directions, a finite-affine
SDP separation oracle, and a weak-feasibility checker for the mission's matrix.
It does not complete the optimizer or the deterministic rounding machine.

## Modules

All module paths below are relative to `prove2me/mission_goal/Theorems/Lemmas/`.

- `RationalPsdOracle.lean`: exact recursive elimination of a symmetric rational
  matrix. The result is either a proof that its quadratic form is nonnegative
  on all rational vectors, or an explicit rational vector with strictly
  negative value. The algorithm handles negative diagonal entries, zero
  diagonal entries with nonzero rows, entirely zero rows, and positive-pivot
  Schur complements. Each recursive call reduces the dimension by one.
- `RationalPsdReal.lean`: a continuity/density proof equates the rational
  predicate with real positive semidefiniteness for symmetric matrices.
  `isPsd_eq_true_iff` certifies the executable Boolean test against Mathlib's
  real PSD definition. Negative-direction results have soundness,
  completeness and separation proofs.
- `SdpSeparation.lean`: the executable `separate` handles any supplied finite
  list of rational affine constraints plus shifted PSD. It returns either an
  accepted-point proof or an explicit rational affine cut. A returned cut
  evaluates negatively on the rejected candidate and nonnegatively on every
  feasible matrix. Its affine dependence on the matrix is proved.
- `SdpOracleIntegration.lean`: executable diagonal and local-slack tests,
  together with the PSD oracle, implement `weakCheck` for the mission.
  `weakCheck_iff` states its exact meaning. An accepted weak-feasibility
  candidate can be passed to the earlier repair theorem to prove exact
  feasibility of the repaired matrix. The objective-quality bound remains
  a separate premise when constructing `WeakGramSpec`.

## Computation and proof boundaries

The elimination routine computes with exact rational arithmetic. It does
not enumerate assignments, rational vectors, or all principal subsets.
A positive pivot uses a Schur complement. A zero pivot with a nonzero row
constructs a negative direction directly; an entirely zero row is dropped.
Matrices are materialized in finite vectors before recursive elimination,
avoiding nested lazy Schur-complement recomputation. Data choices use finite
minimum selection rather than noncomputable witness selection.

The dense-rational-to-real argument occurs only in the correctness proof.
It is not a numerical subroutine, assumed oracle, or runtime computation.
The Boolean decisions and negative witnesses were executed in the tests.

The generic separation oracle assumes its candidate is symmetric, with this
condition supplied as a proof. It scans explicitly supplied rational affine
coefficient matrices and then tests shifted PSD. The mission-specific
`weakCheck` checks the diagonal and local constraints directly; it does not
yet construct their coefficient matrices for the generic ellipsoid interface.

No bit-complexity bound or TM2 implementation/runtime theorem is proved in
this update. Dimension-decreasing elimination alone is not such a theorem.
There is also no ellipsoid iteration, termination/approximation proof, or
objective maximization guarantee. Feasibility is deliberately distinguished
from optimality: the tests include accepted feasible matrices with poor
objective value.

## Verification

The strict checker now audits 43 selected declaration dependency reports,
including the earlier repair/analytic results and the new oracle results.
Only propext, Classical.choice, and Quot.sound are allowed. All passed;
there are no new admissions, sorryAx dependencies, or numerical proof oracles.

Twenty-three runtime cases passed using exact arithmetic:

- 16 PSD/separation cases, covering the empty matrix, singular PSD matrices,
  zero/nonzero pivot rows, negative Schur complements, a negative eigenvalue
  below ordinary floating precision, an exact shifted-PSD boundary, and
  violated affine bounds. Returned directions/cuts are evaluated on the
  rejected candidates.
- 7 mission weak-feasibility cases, covering empty input, large variable
  names, poor-objective feasible points, invalid diagonals, PSD matrices with
  invalid local correlations, and both sides of the exact slack boundary.

Run from the repository root with the pinned toolchain available:

```sh
python3 zwick/check_sdp_progress.py
```

The workflow builds the new modules and executes the strict audit and
runtime tests. The YAML was parsed locally; GitHub Actions itself was not run.
Current logs are `verification/sdp-oracle-build.log` and
`verification/sdp-oracle-check.log`.

## Remaining mission obligations

The numerical optimizer must still produce a weak Gram matrix with the
required objective quality, with polynomial encoded runtime and output size.
The optimization geometry, convergence/precision proof, and TM2 compilation
are not supplied by the feasibility/separation routines alone.

The deterministic rounding machine and its polynomial TM2 runtime proof
also remain missing. The original `bhpz_sdp_solver` and `bhpz_rounding`
placeholders remain unchanged. This archive is progress on the optimizer's
computational foundation, not a completed proof of the mission.
