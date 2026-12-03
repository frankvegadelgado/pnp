# Automatic inverse certificates and ellipsoid rounding

The new component removes inverse matrices as required inputs to the executable
intermediate-rounding interface. It supplies a deterministic pivoted rational
Gauss–Jordan routine and proves both soundness and completeness for square
rational matrices. This does not complete the mission SDP solver.

## Checked mathematical specification

`RationalGaussJordan.inverse A` computes row elimination on the augmented
matrix `[A | I]`. It selects the first nonzero pivot at or below each diagonal
position, swaps that row into place, normalizes it, and eliminates that column
from every other row. Both halves are materialized as vector data at every
stage. If the reduced half is the identity, the routine returns the other
half. It does not evaluate a determinant, adjugate, permutation enumeration,
or assignment search.

The proofs follow the actual computation:

- `step_invariant` and `run_invariant` preserve `right * A = left`.
- `exists_pivot` uses injectivity of an invertible matrix and the already
  completed columns to prove that a remaining pivot exists.
- `undo_transform` supplies an inverse row transformation, so elimination
  preserves invertibility.
- `transform_prefix` extends the identity prefix by one column.
- `run_complete` proves that the finite list of pivot stages reaches identity.
- `inverse_eq_some_iff` states exactly that `inverse A = some B` if and only
  if `A*B = I` and `B*A = I`.
- `inverse_none_iff` states that the routine returns `none` exactly when A is
  not invertible. This is a statement about the matrix, not SDP infeasibility.

Invertibility appears in proof statements; no hypothetical inverse or
completeness theorem is added as an axiom. There is no new admission.

## Automatic rounding interface

`Ellipsoid.autoRoundState D c L` computes inverses of L and its grid-rounded
factor M, then calls the existing exact relative-error checker.
`autoRoundState_eq_some_iff` proves that this automatic interface returns a
particular rounded state exactly when some pair of supplied certificates
would make `roundState` return that same state. Thus generating inverses loses
no accepted rounding result.

The returned center and factor are materialized as vector data before a
subsequent cut uses them. `read_storeRoundedState` and
`materializeRoundResult_eq` prove that this storage step preserves their
values. This prevents repeated cuts from recursively recomputing earlier
function-valued states.

Containment and volume overhead are proved for the automatic result.
`autoRoundAfterStep` applies the process to an actual rational central cut;
its accepted output preserves the cut half and reduces volume by a factor
at most exp(-1/(8(k+1))), for k >= 2 and nonzero transformed cut normal.

A failure of `autoRoundState` or `autoRoundAfterStep` can also mean that the
chosen grid failed the relative-error or dimension checks. Such failures are
not used as SDP infeasibility decisions. The existing SDP search loop has not
been replaced by this optional-result routine.

## Verification and limits

Run `python3 zwick/check_auto_rounding.py` with the pinned Lean toolchain.
It builds the component, audits 29 public declarations against the standard
logical axioms only, and executes 22 exact rational runtime groups. The groups
include row swaps, negative entries, dense and cyclic matrices, dimensions
0, 1, 2, 3, 4, 6, 12, and 24, and several singular cases. A systematic test
checks all 81 two-by-two matrices with entries in {-1,0,1}, using the explicit
two-dimensional determinant formula only as a test classification oracle.
Other groups test automatic grid rejection and acceptance, six containment
samples after a central cut, and 16 consecutive automatically rounded cuts.
The formal theorems cover all dimensions; the runtime samples are additional
implementation checks.

Elimination performs a finite sequence of row operations. A formal rational
operation count, bounds on the size of intermediate rational representations,
and a polynomial TM2 realization are still needed. In particular, completeness
of inverse generation is not a proof of the full solver's bit complexity.

A per-state precision choice guaranteed to pass the checks is now proved in
`EllipsoidPrecision`; see `SDP_GUARANTEED_PRECISION.md`. The remaining global
rounding work is a bound on that precision in terms of the original input
and iteration count, a maintained conditioning and magnitude invariant, and
integration into a finite search with the rounded volume rate. The Gaussian
expectation bridge, deterministic Boolean assignment rounding, mission-model
Cook–Levin and the other original mission holes remain open. Restricted
`GapHardness` remains an explicit hypothesis. The nine pre-existing `sorry`
source occurrences are unchanged. LaTeX is unchanged and was not compiled.
