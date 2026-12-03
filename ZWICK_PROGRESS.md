# Current status: compact SDP output and PSD materialization fixed; mission incomplete

Read `zwick/SDP_OUTPUT_ROUNDING.md`. `compactSdp_spec` preserves exact
feasibility and the 9999/10000 score guarantee after fixed-grid output
rounding. `compactSdp_bits` proves the actual mission encoding bound
(3m)^2*(4*digits_2(m+1)+171), independently of intermediate rational sizes.

The PSD checker now materializes row data before constructing matrix lookup
functions, fixing repeated array construction exposed by the new tests.
The successful affected-component run audited 38 declarations and passed
43 runtime cases. It includes 24 new declarations and 20 new runtime cases.
The complete configured suite has 190 declarations and 94 runtime cases;
those full cumulative totals were not all rerun in this revision.

Intermediate bit growth, the polynomial-time TM2 solver, deterministic
Boolean rounding, and other original mission interfaces remain open.
The original nine `sorry` source occurrences remain. LaTeX files are
unchanged and were not compiled.

## Certificate-based intermediate state rounding

See `zwick/SDP_INTERMEDIATE_ROUNDING.md`. New rational `roundState` and
`roundAfterStep` checks certify containment and a remaining exponential volume
decrease. Inverse/error certificates are explicit inputs; automatic generation,
conditioning, a bounded grid schedule, bit complexity, and TM2 realization
remain unproved. This component has not replaced the existing search loop.

Verification for this revision passed: 25 new dependency audits with only
standard logical axioms, and 11 exact rational runtime cases. All 133
pre-existing Lean/LaTeX/BibTeX files are unchanged against the compact-output
archive. Nine original mission admissions remain.

## Automatic inverse generation

`RationalGaussJordan` and `RationalGaussJordanComplete` now implement and
prove soundness and completeness of pivoted rational inversion. The automatic
ellipsoid interface generates both inverse certificates itself and preserves
every result accepted by the explicit-certificate interface. See
`zwick/SDP_AUTOMATIC_INVERSES.md`. Uniform grid precision, intermediate bit
bounds, TM2 runtime, and full mission completion remain open.

Verification passed for this revision: 29 public theorem dependency reports
with only standard logical axioms, and 22 exact rational runtime groups,
including all 81 ternary 2x2 matrices and 16 consecutive rounded central cuts.
The returned states are materialized; equality proofs justify this execution
change. All 138 pre-existing Lean/LaTeX/BibTeX source files are unchanged
against Solution-SdpIntermediate-rounding.zip. Nine original admissions remain.

## Guaranteed per-state precision

`EllipsoidPrecision` chooses a grid from the computed inverse and proves
acceptance for every nonsingular factor of dimension at least two. It
preserves nonsingularity and the rounded central cut geometry. See
`zwick/SDP_GUARANTEED_PRECISION.md`. Uniform bounds in terms of the original
input/iteration count and polynomial bit complexity remain unproved.

Verification passed for this revision: 31 theorem dependency audits with
only standard logical axioms and 14 exact rational runtime groups, including
16 consecutive central cuts with automatically chosen grids. All 143
pre-existing Lean/LaTeX/BibTeX files are unchanged against the automatic
inverses archive. The nine original mission admissions remain unchanged.
