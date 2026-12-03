# Inverse growth and binary precision along adaptive cuts

This component proves uniform bounds for the inverse magnitude and the binary
width of grids selected along valid traces of the existing adaptive rounded
cut transition. It does not complete all intermediate arithmetic bounds, the
polynomial-time TM2 solver, or deterministic assignment rounding.

## Bounds tied to the actual transition

`RationalProjector` proves idempotence and entry bounds for the normalized
rational projector g g^T/(g^T g), and gives an exact inverse formula for
`a I + (b-a) P`. The identities are proved by rational matrix algebra.

`EllipsoidConditioning` applies that formula to `rationalStepMatrix`.
For k >= 2 and nonzero g, its two eigenvalue parameters lie in [1,4] and
[1/2,2]. With mass(A) = sum over all entries of |A(i,j)|, it proves

    mass(step matrix) <= 8 k^2
    mass(step inverse) <= 4 k^2.

These bounds are independent of the magnitude and denominators of g. The
explicit inverse is used for analysis; the existing Gauss–Jordan algorithm
has not been replaced or assumed correct without proof.

`EllipsoidInverseGrowth` proves that rounding at the computed precision
increases inverse mass by at most a factor of two. Combining this with the
actual central cut gives

    mass(K[t+1]) <= 8 k^2 mass(K[t]),
    mass(K[t]) <= (8 k^2)^t mass(K[0]).

The trace theorem requires the actual transition equalities, valid inverse
identities, and nonzero transformed cut normals. It does not assume the
conclusion about growth. The earlier completeness and nonsingularity
results justify individual adaptive transitions.

## Polynomial grid width

`EllipsoidPrecisionBits` proves that if mass(K[0]) <= 2^B, the selected grid
at cut t satisfies

    length(Nat.digits 2 D[t]) <= B + (3+2k)t + 8k + 13.

For the standard initial factor R I with integer R >= 1, its inverse has
mass at most 2^k, giving the specialization

    length(Nat.digits 2 D[t]) <= (3+2k)t + 9k + 13.

It also proves that each returned center coordinate has denominator at most
D, and hence its denominator has at most the grid's binary width. These are
bounds on actual reduced rational denominators, not on a decimal display.

For the mission dimension k=(3m)^2 and a polynomial cut count, these displayed
width bounds are polynomial. They do not by themselves establish that the
entire encoded computation runs in polynomial time.

## Remaining obligations

The existing `levelSearch` still calls the unrounded transition. This revision
adds the analysis needed by the adaptive replacement; it does not silently
change that solver or reuse its old completeness proof for a different loop.
Integrating the adaptive transition requires the rounded volume rate and the
corresponding finite-search proof.

Stored center/factor numerator and denominator bounds are now proved in
`EllipsoidStoredEncoding`; see `SDP_STORED_STATE_ENCODING.md`. Bounds are
still needed for rational arithmetic intermediates inside the oracle,
normalization and Gauss–Jordan elimination. A magnitude estimate alone is not
a denominator or encoding-size estimate for those computations. Formal
operation counts, polynomial TM2 implementation, Gaussian expectation and
derandomized assignment rounding at ratio 0.9086 remain open. No new axiom or
admission is introduced, and the original mission holes are not disguised.

## Verification

Run `python3 zwick/check_conditioning.py` with the pinned Lean toolchain.
It builds the new modules, audits 32 public declarations against the standard
logical axioms, and runs 13 exact rational runtime groups. Fixtures include
mixed huge/tiny and very small cut normals, dimensions up to twelve,
anisotropic factors, sixteen consecutive adaptive cuts, and grid-width
checks for inverse mass exceeding 2^200.

All original Lean source files and all paper/LaTeX/BibTeX files from the
attached PNP.zip are preserved byte-for-byte. LaTeX is not compiled.
