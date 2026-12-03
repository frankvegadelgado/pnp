# Certified intermediate ellipsoid rounding

This component supplies executable rational state quantization and Lean proofs
of its geometric soundness. It does **not** complete the mission SDP solver
or deterministic Boolean rounding machine.

For dimension k >= 2, `roundState D c L J K` rounds every entry of the center
and linear factor down to the grid with denominator D, and enlarges the factor
by gamma = 1 + 2 k^2 epsilon, where epsilon = 1/(32 k^3 (k+1)).
It returns a state only after checking:

- D > 0 and k >= 2;
- M J = I, where M is the grid-rounded factor;
- K L = I;
- every entry of J L - I and K M - I has absolute value at most epsilon;
- every coordinate of J(c-b) has absolute value at most epsilon, where b is
  the grid-rounded center.

All these checks use finite rational matrix operations. J and K are explicit
inputs. The checker neither computes a determinant nor enumerates Boolean
assignments. Rejection means that the submitted certificate did not pass; it
must not be interpreted as infeasibility of an SDP or a cut.

`roundState_contains` proves containment of the original ellipsoid in the
returned one. `roundState_volume` bounds volume growth by
exp(1/(8(k+1))). `roundAfterStep` applies the checker to the existing rational
central-cut transition. For an accepted certificate and a nonzero transformed
cut normal, `roundAfterStep_contains` preserves the cut half and
`roundAfterStep_volume` proves volume decrease by exp(-1/(8(k+1))).

The real-valued norm and determinant arguments are proofs, not arithmetic
executed by the rational checker. The determinant bound uses a product of
column sums and the certified inverse identities. In particular no factorial
runtime determinant implementation is added to the solver.

## Verification

Run `python3 zwick/check_intermediate_rounding.py` from the project root with
the pinned Lean toolchain available. It builds the new component, audits 25
public theorem dependencies against only `propext`, `Classical.choice`, and
`Quot.sound`, and runs 11 exact rational runtime cases. Cases include accepted
identity, scaled and anisotropic factors; coarse grids, wrong inverses, a
singular rounded factor, zero grid, and dimensions zero and one; plus an
actual rational central-cut transition checked at six half-ball sample
points. The sample checks exercise the implementation; the Lean containment
theorem covers all points, subject to its stated hypotheses.

## Remaining work

The solver is **not wired to use this checker as its iteration routine**.
Automatic inverse generation is now implemented and proved sound and complete
in `RationalGaussJordanComplete`; `EllipsoidAutoRounding` supplies the inverses
without caller input. See `SDP_AUTOMATIC_INVERSES.md`.
A complete bounded-bit implementation still needs a proof of bounds for that
arithmetic, a maintained conditioning/state magnitude invariant,
a global bound on the automatically selected grids (see
`SDP_GUARANTEED_PRECISION.md` for per-state acceptance), and a new finite
search completeness proof using the slower rounded volume rate. It also
needs operation and intermediate bit bounds and realization in the mission
TM2 machine model. None of these is replaced by an assumed rounding theorem.

The final Gram-matrix rounding and its existing output encoding bound remain
unchanged. They alone do not bound intermediate ellipsoid arithmetic. The
Gaussian expectation bridge, deterministic assignment rounding, Cook–Levin
for the mission model, and the original mission holes remain open. Restricted
`GapHardness` remains an explicit assumption. No P = NP claim is established
by this component. LaTeX sources are unchanged and were not compiled.
