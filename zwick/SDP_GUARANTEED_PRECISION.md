# Guaranteed precision for each ellipsoid state

`EllipsoidPrecision` now chooses a grid itself and proves that rounding
succeeds for every nonsingular rational factor in dimension k >= 2. The
caller supplies neither inverse matrices nor a grid acceptance certificate.
The current SDP search loop has not yet been replaced by this new transition.

Let K be the inverse of the current factor L, and write

    mass(K) = sum over i,j of |K(i,j)|
    epsilon = 1/(32*k^3*(k+1))
    D = ceil(4*k^2*(1+mass(K))/epsilon) + 1.

The ceiling is a natural-number ceiling of an exact rational expression.
`precisionRoundState` computes K by the already proved Gauss–Jordan routine,
chooses D, and invokes the materialized automatic rounding interface. It
returns D together with the rounded center and factor. Singular inputs and
dimensions below two are rejected; this rejection is not an SDP infeasibility
verdict.

## What is proved

`RationalMatrixMass` proves finite rational absolute-sum bounds for matrix
products and matrix-vector products. Its perturbation lemma shows that a
matrix sufficiently close to an explicitly invertible matrix is invertible.
It also bounds the new inverse's absolute sum by twice that of the original
inverse. These arguments use rational injectivity and finite sums, rather
than assuming an analytic inverse theorem.

`precisionGrid_budget` proves that the chosen denominator makes all required
relative-error checks pass. `precisionGrid_upper` gives the explicit bound

    D < 4*k^2*(1+mass(K))/epsilon + 2.

`precisionGrid_certificate` constructs the certificate logically, using the
proved completeness of rational inverse computation. `autoRoundState_precisionGrid`
then proves acceptance by the actual automatic rounding procedure.
`precisionRoundState_complete` proves success for every nonsingular input of
the stated dimension. Its output is proved nonsingular, and containment and
volume overhead are inherited from the checked rounding theorem.

`rationalNext_isUnit` proves that the existing rational cut transition
preserves nonsingularity when the transformed cut normal is nonzero.
`precisionRoundAfterStep_complete` combines this with guaranteed grid choice.
Its accepted output preserves the cut half and reduces volume by a factor at
most exp(-1/(8(k+1))). The determinant used to transport the existing proof
appears only in theorem proofs; the executable precision routine evaluates
no determinant or adjugate.

## Verification

Run `python3 zwick/check_precision_rounding.py` with the pinned Lean toolchain.
It builds the new component, audits 31 public declarations against standard
logical axioms only, and runs 14 exact rational runtime groups. Cases cover
fractional, huge, and tiny center coordinates; factors scaled by 10^-40 and
10^40; a coupled factor with a 10^-30 separation from singularity; pivoted,
dense and triangular factors; singular and unsupported-dimension rejection;
six containment samples; and sixteen consecutive rounded cuts whose
precision is selected automatically at every step.

The formal completeness theorem covers all nonsingular rational inputs,
subject to k >= 2. Runtime cases supplement that theorem and do not substitute
for a complexity proof.

## What is still missing

The chosen grid is bounded in terms of the **current inverse**, not yet by a
polynomial in the original input size and iteration count. A maintained
conditioning/magnitude invariant and bounds on intermediate rational
representations remain necessary. The proofs here do not establish a formal
operation count, polynomial bit complexity, or TM2 runtime.

The rounded transition must still be integrated into the SDP search and its
finite-search completeness proof, using its slower volume rate. The Gaussian
expectation bridge, deterministic Boolean rounding machine, mission-model
Cook–Levin, and the other original mission holes are unchanged. All nine
pre-existing `sorry` source occurrences remain. Restricted `GapHardness`
remains explicit. LaTeX is unchanged and was not compiled.
