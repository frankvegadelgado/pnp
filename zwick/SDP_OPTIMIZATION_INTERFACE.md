# Mission optimizer interface and accuracy budget

The generic separation oracle is now instantiated with the mission's actual
constraints and objective. Affine coordinates handle exact symmetry and unit
diagonal. Integral witnesses and an explicit accuracy budget connect future
optimization results to the earlier exact repair theorem.

The global optimizer, its polynomial TM2 proof, and deterministic rounding
machine are still incomplete. The original two BHPZ lemma holes remain.

## Executable mission constraints and objective

`MissionSdpCuts.lean` constructs rational coefficient matrices for:

- 2*(3m) diagonal inequalities enforcing equality to 1;
- 4m local-distribution inequalities, with the exact supplied slack;
- one optional objective-level inequality using the exact existing sdpVal.

There are 10m feasibility cuts or 10m+1 cuts including a level. Pullback
through canonical indices, literal polarities and the original out-of-range
`ext` behavior are all preserved. `missionCuts_nonneg_iff` and
`missionFeasible_iff` prove exact equivalence with the mission conditions.
`eval_objectiveCut` proves that the objective cut evaluates to sdpVal-t.

`separateLevel` returns a certified separating cut or accepted-point proof.
`checkLevel_iff` proves that its Boolean counterpart accepts exactly when
the particular candidate is weak-feasible and meets the objective threshold.
A rejected candidate does not imply that the level is globally infeasible.

## Affine coordinates

`SdpAffineChart.lean` uses

    chart(U)[i,j] = 1                         if i=j,
                   (U[i,j]+U[j,i])/2         otherwise.

Every output is symmetric with unit diagonal. Every symmetric unit-diagonal
matrix is its own image under this chart, so no valid candidate is lost.
`chartCut_eval` proves the explicit coefficient pullback of a separation cut:
off-diagonal coefficients become (C[i,j]+C[j,i])/2, diagonal coefficients
become zero, and the bias gains the trace of C.

`separateChart` accepts arbitrary parameter matrices and transports the
returned cuts correctly. `checkChartLevel_iff` specializes this to the exact
mission objective. This handles the equality constraints before optimization;
it does not establish inner/outer radius bounds or an ellipsoid algorithm.

## Assignment witnesses and accuracy

`SdpIntegralWitness.lean` constructs a rational rank-one Gram matrix from
any Boolean assignment. It proves real PSD, unit diagonal, compatibility
with canonical indexing, exact clause values and total objective equality.
Every source assignment therefore supplies a weak-feasible comparison point.
This is a witness construction, not a search over Boolean assignments.

`SdpOptimizationBudget.lean` proves:

- Weak local constraints imply a total objective upper bound
  (1+delta/4)m. The identity variable Gram matrix is weak-feasible on
  distinct-variable clauses and has objective exactly 3m/4.
- An additive optimization error at most m/200000 suffices for the precise
  WeakGramSpec required by the repair theorem. This follows from the
  explicit assignment witnesses and identity baseline; it does not assume
  an integral optimum lower-bound algorithm.
- Sixteen threshold bisections narrow the interval
  [3m/4,(1+1/400000)m] to width at most m/200000.
- A sufficiently narrow bracket, an actual lower-point witness and a
  certified global upper-bound invariant imply AdditiveOptimality and then
  WeakGramSpec (`weakGram_of_bracket16`). All these premises appear explicitly
  in the theorem type; no optimizer existence is asserted.

The sixteen-step result is an interval-arithmetic statement. It holds for
any list of sixteen Boolean choices, but correct choices and a preserved
optimum bracket require verified GLOBAL level decisions. It is not a bound
of sixteen point-separation or ellipsoid iterations. The code does not
convert a rejected point into an unproved global infeasibility decision.

## Verification

The combined strict check passed for 68 selected transitive dependency
reports. Only propext, Classical.choice and Quot.sound are allowed. No new
admission, sorryAx dependency, native-decide oracle, or numerical oracle was
introduced.

Thirty-nine exact-arithmetic runtime cases passed, including sixteen new
mission-specific cases: empty levels, exact and excessive thresholds,
integral assignment matrices, literal polarity, repeated-variable indexing,
invalid local distributions, asymmetric chart parameters and pulled-back
separation cuts. A repeated-variable test checks representation correctness;
the baseline theorem itself correctly requires distinct-variable clauses.

Reproduce with the pinned Lean 4.33.1 toolchain and Mathlib cache installed:

```sh
python3 zwick/check_sdp_progress.py
```

Current logs are `verification/optimizer-interface-build.log` and
`verification/optimizer-interface-check.log`. The workflow builds these
modules and runs the strict checks; its YAML was parsed locally, but the
GitHub Actions service was not run.

## Remaining work

A global level-search/optimization algorithm must still produce the lower
witnesses and certified upper-bound invariants used above. Its quantitative
geometry, iteration convergence, finite-precision control, bit complexity,
and TM2 implementation/runtime proofs are not supplied by this interface.
The deterministic rounding machine also remains missing.

`AdditiveOptimality` is an explicit quality premise, not an assumed solver
or executable oracle. The finite cut families and point-separation routines
are executable, but the complete numerical optimizer has not been constructed.
