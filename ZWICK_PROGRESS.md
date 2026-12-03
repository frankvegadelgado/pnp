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

## Inverse growth and uniform adaptive grid width

New modules prove a cut-independent explicit inverse bound for the rational
step, inverse growth by at most 8 k^2 per actual adaptive rounded cut, and
polynomial binary width B+(3+2k)t+8k+13 for the chosen grids along valid
traces. With initial factor R I, R integer >=1, the width is at most
(3+2k)t+9k+13. Center denominators inherit the grid bound. See
`zwick/SDP_INVERSE_GROWTH.md`. This does not complete bounds for every
intermediate rational or either polynomial-time TM2 machine.

Verification for this revision passed: 32 standard-axiom dependency audits
and 13 exact rational runtime groups, including 16 adaptive cuts. All 202
Lean/LaTeX/BibTeX source files from the attached PNP.zip are unchanged; all
new formal results are in added modules. No new admission was introduced.
The nine original mission admissions remain.

## Polynomial encodings of stored adaptive states

Added magnitude recurrences, numerator and denominator bounds, and a bound
on the mission-style center/factor serialization. For the standard initial
state with integer radius R>=1, the state after cut t has encoded size at
most (k+k^2)*((16k+22)*t+54k+2R+87). See
`zwick/SDP_STORED_STATE_ENCODING.md`. Temporary arithmetic bounds, adaptive
search integration, the TM2 machines, and derandomized rounding remain open.

Verification passed: 26 new theorem dependency audits using only standard
logical axioms, and 15 exact rational runtime groups, including 16 stored
state encoding checks. All 208 Lean/LaTeX/BibTeX source files from the
conditioning archive are unchanged. The nine original admissions remain.

## Raw cut arithmetic and normalization representation sizes

Added rational arithmetic closure, finite-sum prefix bounds, bounds on the
actual integer scale/radicand/numerator/denominator of relativeUpperSqrt,
and polynomial entry bounds for the actual raw rational cut transition.
See `zwick/SDP_CUT_ARITHMETIC_SIZE.md`. Separator and elimination work
bounds, internal GCD/sqrt implementation work, search integration, TM2
machines and derandomized rounding remain open.

Verification passed: 44 new standard-axiom dependency audits and 23 exact
rational runtime groups, including 16 raw-cut work checks. All 212
Lean/LaTeX/BibTeX source files from the stored-state encoding archive are
unchanged. New lemmas are in added modules; nine original admissions remain.

## Oracle arithmetic, determinants and inverse output sizes

Added checked bounds for actual Schur updates, witness lifting, shifted
matrices, quadratic/affine evaluation and PSD cut chart pullbacks. Proved
shared-denominator clearing and polynomial representation bounds for rational
determinants and selected-minor ratios. Applied these to the actual successful
Gauss-Jordan output: each inverse entry has exponent at most
`2*(n*n+n*(B+n*n*B)+n*n*n*B)` from input exponent B.

Fresh validation: three modules built, 33 declarations passed the standard
axiom whitelist, and 22 exact rational runtime groups passed. All 217 previous
Lean/TeX/BibTeX files are unchanged. See
`zwick/SDP_ORACLE_ARITHMETIC_SIZE.md` and the new strict audit driver.

This is still incomplete: the polynomial bounds on recursive PSD elimination
states/witnesses and Gauss-Jordan temporary values need additional invariants;
TM2 machines, adaptive search integration and 0.9086 deterministic rounding
remain open. The nine tracked holes in `BHPZ_HOLES.json` are unchanged. That
inventory is not a count of every admission token in preserved sketch files.
No LaTeX was compiled.
