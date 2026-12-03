# Polynomial encodings of stored adaptive ellipsoid states

This revision proves bounds for both numerators and denominators of the stored
center and factor, and for their combined serialization using the mission's
existing rational encoding. It does not bound every temporary arithmetic
value or construct a polynomial-time TM2 machine.

## Magnitudes over actual rounded cuts

Write S(c,L) = 1 + sum_i |c(i)| + sum_i_j |L(i,j)|. The new module
`EllipsoidStateMagnitude` proves that a valid adaptive rounded central cut
satisfies

    S(next center, next factor) <= C(k) S(center, factor)
    C(k) = 1 + 2k + 9k^2(1+2k^2) <= 2^(4k+5).

The normalized shift bound is derived from the actual computed rational
upper norm. The factor bound uses the earlier cut-independent matrix bound
and the actual grid rounding. Neither the magnitude recurrence nor its
iteration is assumed as an axiom.

Along transition equalities for a valid adaptive trace, if S(initial) <= 2^A,
then S(state at t) <= 2^(A+(4k+5)t).

## Numerators, denominators and encoded length

`EllipsoidStoredEncoding` proves the exact rational identity

    abs(num(q)) = abs(q) den(q).

Consequently a value bounded in magnitude by 2^A whose denominator has at
most W binary digits has a numerator with at most A+W digits. The existing
mission encoding then has length at most 2A+4W+3.

For the returned factor, the enlargement scalar is written explicitly as

    (16k(k+1)+1) / (16k(k+1)).

Its reduced denominator is bounded by 16k(k+1) <= 2^(2k+5). Thus a selected
grid of width W gives factor denominators of width at most W+2k+5; center
denominators have width at most W.

The new `storedStateBits` encodes the k center coordinates followed by the
k-by-k factor using the mission's `ratBits` and `matBits`. The dimension is
known from the instance. This definition supplies a precise length theorem;
a TM2 serializer or decoder has not been constructed here.

For a valid adaptive trace, with initial state mass <= 2^A and initial
inverse mass <= 2^B, the state returned at zero-based cut index t (state t+1) has encoded length at most

    (k+k^2) ((16k+22)t + 2A + 4B + 48k + 85).

For the standard initial center zero, factor R I and inverse (1/R) I,
where R is an integer >= 1, the specialization is

    (k+k^2) ((16k+22)t + 54k + 2R + 87).

This is polynomial in k, the cut count, and the numeric radius R. In the
mission R=6m+6 and k=(3m)^2, so it is polynomial for a polynomial cut count.
The general A,B theorem also permits tighter initial logarithmic estimates.

## Scope and remaining work

These results refer to stored states of `precisionRoundAfterStep` and valid
trace equalities, inverse identities and nonzero transformed cut normals.
They do not assume an encoding bound in those trace hypotheses. The existing
unrounded `levelSearch` remains unchanged; integration requires a new search
and completeness argument using the rounded volume rate.

Temporary fractions inside Gauss–Jordan elimination, the separation oracle,
normalization and other arithmetic still need their own bit bounds. A bound
on the stored state does not establish those bounds or an operation count.
The full polynomial-time TM2 SDP solver, Gaussian expectation bridge and
derandomized rounding at ratio 0.9086 with its TM2 machine remain unfinished.
The nine original mission admissions remain unchanged.

## Verification

Run `python3 zwick/check_stored_encoding.py` with the pinned Lean toolchain.
The audit covers 26 public declarations with standard logical axioms only.
Fifteen exact rational runtime groups cover scalar numerator bounds, large
and tiny values, enlargement denominators, dense and nearly singular stored
factors, and sixteen consecutive cuts checked against the polynomial whole
state encoding bound.

Original Lean source files and all paper/LaTeX/BibTeX files are preserved
against PNP-Conditioning-and-grid-bounds.zip. LaTeX is not compiled.
