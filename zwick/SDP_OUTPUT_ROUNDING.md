# Compact SDP output with preserved feasibility and approximation

The new `compactSdp` algorithm rounds the final weak Gram output of the
proved numerical optimizer onto a fixed rational grid, restores the exact
diagonal through the chart, and applies exact feasibility repair.

This closes the output-size obligation. It does not control the sizes of
intermediate ellipsoid states or prove a polynomial-time machine.

## New proved definitions

`RationalGrid.round D q` is `floor(D*q)/D`, implemented using integer floor
and normalized rational construction. For D>0 it satisfies

    0 <= q - round(D,q) < 1/D.

This includes negative rationals. The reduced denominator is at most D.
When |q|<=2, the reduced numerator's absolute value is at most 2D+1.
`roundMatrix` applies this same function to all entries; equal symmetric
entries remain equal after rounding.

For m source clauses, `SdpOutputRounding.lean` fixes

    D = 9600000*(m+1), lambda = 1/1600000,
    eta = m/800000.

It first scales the weak Gram matrix G by (1-lambda), rounds each entry on
the D-grid, and applies `chart` to restore unit diagonal. The grid error is
at most half the robust-box radius lambda/(3m+3). The existing level-box
proof therefore supplies weak feasibility and objective loss at most eta.
The scaling is part of the construction; rounding an arbitrary boundary
point without a margin would not give this guarantee.

The unrounded optimizer's additive error is at most m/200000. Including
the new rounding loss gives m/160000, which still suffices for the weak
Gram score contract by comparison with both the integral assignment witness
and the identity's 3m/4 score. Exact repair then gives:

    compactSdp_spec:
      Feasible (compactSdp Psi) Psi
      and, for every assignment sigma,
      (9999/10000) * naeVal(Psi,sigma) <= sdpVal(compactSdp(Psi),Psi).

Its only mathematical input premise is distinct variables in each source
clause. No optimum, optimizer, or bit-size bound is supplied as a premise.
The empty input is also covered.

## Exact mission-encoding bound

Each rounded weak Gram entry uses at most

    4 * length(Nat.digits 2 (m+1)) + 103

bits in `ratBits`. Exact repair adds at most 68 bits per entry. The actual
flattened matrix encoding therefore satisfies the proved theorem

    compactSdp_bits:
      length(matBits(compactSdp(Psi)))
      <= (3*m)^2 * (4*length(Nat.digits 2 (m+1)) + 171).

This is an O(m^2 log(m+1)) output bound, independent of all intermediate
rational numerator and denominator sizes and of variable-name magnitudes.
The theorem is about the exact mission encoding, not an approximate
floating-point representation.

## PSD checker materialization fix

A new two-clause fixture exposed a performance defect in the earlier PSD
checker: the compiler arity-expanded the matrix-valued `freeze` wrapper.
Its generated entry-lookup function rebuilt the entire array on each entry
access. Nested elimination therefore did not obtain the intended sharing.
An isolated shifted 6-by-6 identity diagnostic hit its 90-second process
timeout while in the PSD stage.

`RationalPsdOracle.lean` now materializes the row array as data before
constructing a lookup function. The non-inlining boundary keeps array
construction outside entry lookup. The theorem `matrixOfRows_materialize`
proves exact equality to the original matrix. Both recursive elimination
branches and the `inspect` entry point in `RationalPsdReal.lean` use it.
Existing theorem statements and the PSD/separation specifications are
preserved; the changed implementation and dependent proofs compile.

The retained generated-code excerpt shows array construction in
`materialize`, two array lookups in `matrixOfRows`, and explicit
materialization calls at the elimination and inspection sites. This is
code-generation evidence for the pinned Lean compiler, not a machine-time
complexity theorem.

The new shifted-identity regressions cover dimensions 6, 12, and 24. The
successful scoped run measured 1 ms, 1 ms, and 10 ms respectively inside
the checker, excluding Lean startup. These small tests do not establish a
general runtime bound. The previously slow two-clause rounding fixture now
also completes, including PSD checks.

## Verification scope

Run the affected components and their PSD regressions with:

```sh
python3 zwick/check_sdp_progress.py --output-rounding-only
```

The complete configured check remains:

```sh
python3 zwick/check_sdp_progress.py
```

The successful scoped run checked 38 transitive axiom reports: 14 existing
PSD/oracle declarations and 24 new declarations (23 rounding/encoding
results and one materialization equality). Only `propext`, `Classical.choice`,
and `Quot.sound` were accepted. It passed 43 runtime cases: 23 existing
oracle/feasibility cases, 17 new grid/output cases, and three new PSD
materialization regressions. Logs are in `verification/compact-output-audit.log`.

The complete configured suite now has 190 selected declarations and 94
runtime cases. Those are cumulative totals; the full suite was not rerun
in this revision. The affected implementation and its dependent numerical
solver proofs were rebuilt. Earlier unrelated Lean sources are unchanged.

New runtime cases include positive and negative non-grid points, exact grid
points, tiny and huge rationals, a fractional non-grid Gram fixture,
integral Gram fixtures with mixed polarities, a two-clause instance,
exact PSD and local checks after repair, the encoded-size bound, and an
actual empty `compactSdp` output. Nonempty full-optimizer execution remains
unbenchmarked; its general correctness is established by the Lean theorems.

## Remaining polynomial-time obligations

`compactSdp` still calls the unrounded numerical optimizer internally.
Small final output does not imply small intermediate values or polynomial
execution time. A finite-precision ellipsoid iteration must still prove
that rounding its centre and linear factor preserves containment and enough
volume decrease while keeping all intermediate encodings polynomially
bounded. The encoded TM2 implementation and its runtime proof remain open.

Deterministic Boolean rounding, its analytic probability interpretation and
derandomization proof, Cook–Levin-related interfaces, and polynomial-time
composition also remain unfinished. The original nine `sorry` occurrences
are unchanged. No new admission, axiom, or numerical proof oracle is added.

All incoming LaTeX files remain byte-for-byte unchanged. No LaTeX compilation
was performed. GitHub Actions was not run.
