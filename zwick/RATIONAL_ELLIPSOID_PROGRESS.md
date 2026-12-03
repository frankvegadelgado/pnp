> Historical stage. See [SDP_NUMERICAL_OPTIMIZER.md](SDP_NUMERICAL_OPTIMIZER.md) for the later global-search completeness and numerical optimization proofs.

# Rational ellipsoid transition and finite level search

The incoming `LICENSE.zip` supplies real ellipsoid containment, volume,
iteration, box, and inexact-step results. This revision gives that inexact
step concrete, executable rational parameters and connects it to the actual
mission separation oracle. The full mission remains incomplete.

## New proved and executable components

- `RationalSqrt.lean`: `relativeUpperSqrt q eps` uses `Nat.sqrt`, integer
  ceiling and rational arithmetic. For positive inputs, its output r satisfies
  sqrt(q) < r ≤ (1+eps)sqrt(q). There is no real-number oracle in the function.
- `EllipsoidRationalParameters.lean`: with dimension k ≥ 2, fixes
  μ = 1/(8k²), γ = 1+μ/4, α as a rational upper approximation to
  sqrt(k²/(k²−1)), and a rational upper approximation to the cut-vector norm.
  Proves every containment and volume premise required by `EllipsoidInexact`.
- `RationalEllipsoidStep.lean`: defines a rational matrix B and shift s. For a
  nonzero rational cut vector g, writing q for its computed upper norm,

      B = γ(α I + (k/(k+1)−α) ggᵀ/(gᵀg))
      s = −g/((k+1)q).

  The real unit normal cancels from this representation. Proves that B maps
  the unit ball, shifted by s, over the retained half-ball. Its determinant is
  positive and at most exp(−1/(4(k+1))). The same bound holds for volume.
- `RationalEllipsoidIteration.lean`: defines the actual rational transition
  c' = c + Ls, L' = LB in arbitrary position. Proves cut containment,
  nonsingularity preservation, and volume decrease for those functions.
- `EllipsoidLevelSearch.lean`: implements a finite search from a supplied
  rational ellipsoid. It calls `separateChart` with the mission's `levelCuts`
  and advances by the rational transition after a separating cut. Every
  returned matrix passes `checkChartLevel`; the original weak SDP feasibility
  and objective lower bound follow. `levelCut_keeps` proves the direction of
  the oracle cut preserves accepted level points in the current ellipsoid.

These functions are computable Lean definitions. `Classical.choice` may occur
in the mathematical correctness proofs, but no `noncomputable` declaration,
custom axiom, `sorry`, real square-root evaluator, or exhaustive SAT search is
introduced in these five implementation modules.

## Verification

Pinned Lean 4.33.1 / Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

The five new modules compile. The earlier component audit plus the added
checks cover 141 selected declarations, of which 28 are newly selected here;
the accepted axiom set is only `propext`, `Classical.choice`, `Quot.sound`.
There are 67 exact rational runtime cases: the previous 39, 22 square-root and
ellipsoid cases, and 6 mission level-search cases. New cases cover very small
and very large rationals, rescaled cut normals, explicit inverse-image
containment witnesses, an actual cut followed by a successful level test,
zero fuel, and the empty instance.

Run from the project root with the pinned toolchain and Mathlib cache:

```sh
python3 zwick/check_sdp_progress.py
```

The default build now includes all modules required by the incoming ellipsoid
checks, fixing the earlier script's dependence on pre-existing build outputs.
The mission-goal workflow includes the new targets. GitHub Actions was not run.

## Exact remaining obligations

`levelSearch` has caller-supplied fuel. `none` means that no accepted matrix
was returned within that execution, or that a degenerate transformed cut was
encountered. It is NOT proved to certify infeasibility. In particular, it
cannot yet replace the global level decisions required by
`weakGram_of_bracket16`. No claimed polynomial bound on the number of steps
is attached to this search.

The required next proof must combine the finite search, preservation and
volume bounds, and the uniform interior-box construction into a complete
approximate global level decision. Rational entry growth must also be
controlled, for example by a proved finite-precision enlargement/truncation
scheme. Rational parameters alone do not give a polynomial bit bound.
Finally the resulting algorithm needs the mission's exact encoded TM2
runtime proof. An individual-step correctness theorem does not constitute a
machine-level SDP solver.

The deterministic rounding machine, including its Gaussian expectation and
derandomization connection, remains unproved. Cook–Levin-related and
polynomial-time-composition interfaces also remain admitted. The original
nine `sorry` source occurrences are unchanged, as recorded in
`BHPZ_HOLES.json`. No original `sorry` is claimed to have been discharged by
this revision.

The incoming paper and all other LaTeX sources are byte-for-byte unchanged.
No LaTeX compilation was performed on this version.
