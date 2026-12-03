# Rational cut arithmetic and normalization sizes

This component gives polynomial representation-size bounds for the finite-depth
rational arithmetic in one raw ellipsoid cut, starting from bounds on the
encoded center, factor and normal. It also bounds the integer inputs and
outputs used by the concrete square-root construction. It does not complete
the SDP oracle's or Gauss–Jordan elimination's intermediate-size analysis,
search integration, either polynomial-time TM2 machine, or deterministic
assignment rounding at ratio 0.9086.

## Rational arithmetic closure

`RationalArithmeticBounds.Bound q B` means that the reduced numerator's
absolute value and the reduced denominator are both at most 2^B. Thus each
has at most B+1 binary digits. The module proves bounds for zero, one,
natural casts, negation, inversion, multiplication, division, addition,
subtraction, powers and finite sums. In particular:

    Bound(q,A), Bound(r,B) => Bound(q*r,A+B)
    Bound(q,A), Bound(r,B) => Bound(q/r,A+B)
    Bound(q,A), Bound(r,B) => Bound(q+r,A+B+1).

A length-k sum of values bounded by B has bound k(B+1). All prefixes of a
fixed finite sum obey the corresponding full-list bound. Reduced rational
encodings using the existing mission `ratBits` have length at most 4B+7.
The converse input lemma obtains a Bound from a supplied `ratBits` length.

These are proofs about actual reduced rational values and finite expressions.
They do not supply polynomial operation counts or bounds for every internal
step of a generic rational-normalization or GCD implementation. Iterating
closure bounds alone is not asserted to prove polynomial sizes for Gaussian
elimination.

## Concrete square-root work values

For Bound(q,B) and Bound(eps,E), `RationalSqrtSize` bounds the actual
`precision` and `relativeUpperSqrt` definitions:

    precision argument (q+1)/(eps*q): Bound 2B+E+1
    integer scale:                   <= 2^(2B+E+2)
    integer radicand:                <= 2^(6B+2E+4)
    Nat.sqrt(radicand)+1:            <= 2^(6B+2E+5)
    denominator den(q)*scale:        <= 2^(3B+E+2)
    returned rational:              Bound 6B+2E+5.

The bounds hold even on zero/negative inputs because the functions are total.
This does not extend their analytic approximation guarantees: the existing
correctness theorems retain their positivity assumptions. The integer bounds
cover the displayed argument/result expressions, not a TM2 implementation or
all recursive work registers of an integer-square-root algorithm.

## Actual cut expressions

If normal entries have bound A, factor entries have bound B and center
entries have bound C, put G=k(A+B+1) and S=k(2G+1). The new
`EllipsoidCutArithmeticSize` module proves:

    transformed normal entry:  Bound G
    squared normal norm:       Bound S
    rational norm upper bound: Bound 6S+4k+19
    step matrix entry:         Bound S+2G+60k+59
    step shift entry:          Bound 6S+5k+G+20
    next factor entry:         Bound k(B+stepMatrixBits(k,G)+1)
    next center entry:         Bound C+k(B+stepShiftBits(k,G)+1)+1.

It also proves size bounds for the actually computed dimension parameters
and connects the final next-factor/center results directly to input mission
encoding lengths. Every displayed expression is polynomial in dimension and
input representation bounds. No real-valued oracle is called by this code.

The previous stored-state results provide polynomial input sizes for center
and factor along valid adaptive traces. A bound on the separator's normal and
on the work that computes it still has to be established. The existing
unrounded `levelSearch` is not changed to the adaptive transition here.

## Verification

Run `python3 zwick/check_cut_arithmetic_size.py` with the pinned toolchain.
It builds the new component, audits 44 public declarations against standard
logical axioms only, and runs 23 exact rational runtime groups. Cases cover
signed arithmetic, large coprime denominators, every finite-sum prefix,
positive/tiny/huge/zero/negative square-root size inputs, zero tolerance,
dimensions zero and one for total arithmetic, mixed-scale normal coordinates,
and sixteen adaptive cuts whose raw work values are checked before rounding.

All pre-existing Lean sources and all paper/LaTeX/BibTeX files are unchanged
against PNP-Stored-state-encoding-bounds.zip. No new admission is introduced.
The nine original mission admissions remain. LaTeX is not compiled.
