# Oracle arithmetic, determinants and inverse output sizes

This revision extends `PNP-Cut-arithmetic-size-bounds.zip`. It adds three
independent proof modules, an axiom audit and executable regression tests.
Every previously supplied Lean, TeX and BibTeX source is preserved byte for
byte. No LaTeX compilation is performed.

## Representation convention

`Bound q B` means that the reduced numerator's absolute value and the reduced
positive denominator of `q` are at most `2^B`. The existing mission encoding
then uses at most `4*B+7` bits for that rational. These are value representation
bounds; they do not bound every register used by integer normalization.

## Actual oracle operations

`SdpOracleArithmeticSize.lean` proves bounds for the definitions already used
by the exact PSD oracle and the affine chart, without changing those routines.
If all current matrix entries have exponent B and witness coordinates have
exponent V, the proved bounds include:

| Actual expression | Exponent |
| --- | --- |
| One Schur update entry | `4*B+1` |
| `rowDot A v` for a tail of dimension n | `n*(B+V+1)` |
| Lifted witness head `-rowDot A v/A[0,0]` | `n*(B+V+1)+B` |
| Zero-pivot witness head `-(A[j,j]+1)/(2*A[0,j])` | `2*B+2` |
| Chart entry `(A[i,j]+A[j,i])/2` | `2*B+2` |
| PSD cut coefficient `v[i]*v[j]` | `2*V` |
| PSD cut bias, slack exponent E and witness dimension n | `E+n*(2*V+1)` |
| Chart-pulled PSD cut coefficient | `4*V+2` |
| Chart-pulled PSD cut bias | `E+2*n*(2*V+1)+1` |

The file also proves bounds for the quadratic form, shifted matrices, affine
evaluation and chart pullbacks of general affine cuts. It does not assume
nonzero denominators where the executable rational operation is total.
Analytic correctness and negative-witness validity retain their existing
hypotheses in the original oracle files.

## Shared denominators and determinants

`RationalDeterminantSize.lean` defines `D` as the product of the input matrix's
reduced entry denominators and proves:

* `0 < D`, every entry denominator divides D, and `D <= 2^(n*n*B)`.
* The integer matrix Z with entries `num(A[i,j])*(D/den(A[i,j]))` satisfies
  `Z cast to rationals = D*A`.
* `abs(Z[i,j]) <= 2^(B+n*n*B)`.
* For integer entries of absolute value at most `2^H`,
  `abs(det Z) <= 2^(n*n+n*H)`.
* `det A = det Z / D^n`.

Consequently the reduced rational determinant has exponent

```
P(n,B) = n*n+n*(B+n*n*B)+n*n*n*B.
```

This is polynomial in the dimension and the input exponent. The same theorem
applies to every selected square submatrix. Ratios of two such determinants
have the sum of their exponents. This avoids the factorial denominator growth
that would result from independently bounding each reduced Leibniz term.
The determinant identities occur only in proofs and regression fixtures;
this revision introduces no determinant computation into either solver.

## The implemented inverse's returned values

`RationalInverseSize.lean` bounds adjugate entries by P(n,B), and inverse
entries by `2*P(n,B)`. It applies the existing checked Gauss-Jordan correctness
theorem to prove that **the actual returned inverse** has this entry bound
and at most `8*P(n,B)+7` encoded bits per entry. Successful return is an
explicit premise; the existing inverse completeness theorem is retained.
The bound depends on the original input sizes, not on assumed output sizes.

## Validation and remaining obligations

Run:

```
python3 zwick/check_oracle_arithmetic_size.py
```

The strict audit checks 33 public declarations against the standard Lean
axiom whitelist (`propext`, `Classical.choice`, `Quot.sound`), and rejects
admissions or executable native decision oracles in the new modules/tests.
The 22 runtime groups cover seven determinant fixtures, eight actual PSD
oracle branch fixtures, five actual inverse fixtures and two selected-minor
ratio fixtures. Determinants in
tests are restricted to dimension at most four. Tests check the real
elimination outputs and the constructed cut identities, not fabricated
witnesses. Witness sizes observed in those runtime fixtures are used only
to test local cut formulas, not to assert a universal elimination bound.

**The full solver is still incomplete.** The new one-step Schur bound cannot
be iterated to obtain polynomial growth: its naive recurrence has a factor
of four. A proof connecting recursive elimination states and witnesses to
bounded minors or another suitable invariant remains necessary. Gauss-Jordan
intermediate states, normalization internal work, operation counts and TM2
realizations remain unproved. The adaptive rounded transition still needs
integration into the finite search. The Gaussian expectation/derandomization
bridge, the deterministic 0.9086 rounding machine and the nine tracked
admitted source occurrences in `BHPZ_HOLES.json` are not discharged by this revision.

The nine-hole count refers to that explicit inventory, not every `sorry`
token in the archive: preserved platform sketches and extraction templates
contain additional occurrences. No new admission occurs in these additions.
