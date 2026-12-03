# Exact SDP repair integrated and checked

The supplied `SdpRepair.lean` compiles. Its occurrence indexing, exact
feasibility repair, value identity, and ratio theorem have been checked.
This version extends that work with concrete parameters, canonical indices,
encoded output-size bounds, and a connection to the proved Zwick inequality.

## New results

- `SdpSolverPreparation.lean` constructs `canonicalIndex` from first occurrence
  positions and proves that indices agree exactly when variable names agree.
  It covers m=0 and arbitrarily large natural-number variable names.
- `WeakGramSpec` states the explicit input conditions for the repair. With
  PSD slack, local slack, relative objective error, and mixing weight all
  1/100000, `preparedMatrix_spec` proves exact `Feasible` and the required
  9999/10000 score bound against every source assignment.
- `SdpEncodingBounds.lean` proves that the reduced numerator and denominator
  have controlled growth. In the actual `ratBits` encoding, each repaired
  entry adds at most 68 bits to its corresponding input entry. The matrix
  encoding is bounded by (3m)^2(B+68) if every input entry uses at most B bits.
- `SdpZwickBridge.lean` applies the local analytic theorem to the repaired
  matrix and sums it over the clauses. Its analytic surrogate is at least
  45425457/50000000 = 0.90850914 times every source assignment value.
  A separate conditional value theorem gives the final 0.908 source ratio
  when the stated additive output error and 3m/4 lower bound are supplied.

The repair's raw retained multiplicative factor is
(99999/100000)^2 = 0.9999800001, exceeding the required 0.9999.
The proof conservatively uses the latter to match the mission specification.

## Verification and integration

`check_sdp_progress.py` builds the new modules and audits 29 selected
transitive dependency reports: four repair results, ten integration results,
and fifteen earlier Zwick results. Only propext, Classical.choice, and
Quot.sound are accepted. The audit passed; no custom axiom or sorryAx occurs
in these reports. The build and audit logs are in `verification/`.

Reproduce with the pinned toolchain and Mathlib cache installed:

```sh
python3 zwick/check_sdp_progress.py
```

The mission-goal workflow also builds these modules and runs this strict
audit. The workflow YAML was parsed locally; GitHub Actions itself was not run.

The identical relaxation declarations previously present in two modules
are now unified: `Theorems/Lemmas/BHPZDefs.lean` re-exports
`Definitions/Def_PNPMission_BHPZRelaxation.lean`. This lets the repair and
legacy import routes coexist without duplicate declarations. Three definition
headers now use narrower Mathlib imports; their declarations are unchanged.
Inert fallback tactics in the supplied repair proof were removed.

## Exact boundary of what is proved

`WeakGramSpec` is a premise, not an assumed solver or an existence theorem.
`preparedMatrix_spec` does not prove that a polynomial-time function produces
such a weak matrix. The encoded-size bound is not a TM2 runtime theorem.

Likewise, `analyticValue` is an explicitly defined analytic surrogate. Its
Gaussian expectation interpretation and a deterministic machine attaining
the required score have not been established here.

The numerical SDP optimizer, its bit-level polynomial-time implementation,
and the deterministic rounding machine therefore remain unproved. Both
original BHPZ lemma placeholders remain. The full mission is incomplete;
no new admission, oracle, or exhaustive-search substitute has been introduced.
