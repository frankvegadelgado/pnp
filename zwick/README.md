Latest: `SDP_CUT_ARITHMETIC_SIZE.md` and `python3 zwick/check_cut_arithmetic_size.py` cover raw cut and normalization size bounds. Oracle/elimination work, TM2 machines and deterministic rounding remain open.

Latest: `SDP_STORED_STATE_ENCODING.md` and `python3 zwick/check_stored_encoding.py` cover polynomial stored adaptive-state encodings. Temporary arithmetic bounds and the TM2 machines remain open.

Latest update: see `SDP_OPTIMIZATION_INTERFACE.md` and run
`python3 zwick/check_sdp_progress.py` for the combined checks.

# Analytic-to-Lean bridge completed; machine proofs incomplete

The local rounding inequality is now proved in the Lean kernel:

```lean
PNPMission.Zwick.analytic_bound :
  PNPMission.Zwick.AnalyticBound (979 / 1000) (4543 / 5000)
```

For every a,b,d in [-1,1] satisfying the four local constraints, it proves

    (9086/10000) * (3-a-b-d)/4
      <= [acos((979/1000)a)+acos((979/1000)b)+acos((979/1000)d)]/(2*pi).

The proof uses no Python result, numerical oracle, custom axiom, or `sorry`.
Its dependency report lists only `propext`, `Classical.choice`, and `Quot.sound`.

**The SDP solver and deterministic rounding machine have not been completed.**
The original `bhpz_sdp_solver` and `bhpz_rounding` holes remain. The full
mission is not solved. The Gaussian probability interpretation must also be
connected to assignment-valued rounding and its encoded machine.

## Proof modules

The files below are under `prove2me/mission_goal/Theorems/Lemmas/`.

| Module | Result |
| --- | --- |
| `ZwickCore.lean` | Shared-variable noise covariance, real and executable rational rotation, consistency, numeric error budget and gadget lift |
| `ZwickAnalysis.lean` | Sine tangent support, convexity of arcsine, generic scalar bounds, propagation of sine/cosine enclosures |
| `ZwickTrigCertificates.lean` | Six rational trigonometric enclosures, each using sixteen double-angle steps |
| `ZwickScalarCertificates.lean` | Thirteen scalar inequalities derived from the certified enclosures |
| `ZwickAnalyticBound.lean` | Finite case analysis and the final unconditional local analytic inequality |

`Checks/Check_ZwickAnalytic.lean` checks the fourteen earlier public core
results and the analytic theorem. The latter dependency report transitively
covers every analytic and numeric certificate used in its proof.

## How the proof works

Let rho=4543/5000 and c=979/1000. Multiplication by 2*pi and the identity
acos(t)=pi/2-asin(t) reduce the desired inequality to nonnegativity of

    F = 3(1-rho)pi/2 + sum_x [rho*pi*x/2 - asin(cx)].

For lambda>=0 and a+b+d>=-1, this is bounded below by

    3(1-rho)pi/2 - lambda
      + sum_x [(rho*pi/2-lambda)x - asin(cx)].

On negative intervals, a tangent upper support for sine gives a lower bound
for arcsine after reflection. On nonnegative intervals, convexity of arcsine
reduces the lower bound to interval endpoints. Thirteen explicit scalar
bounds cover sorted triples; permutations cover all orders.

The trigonometric enclosures start with the bounds q-q^3/6<=sin(q)<=q and
1-q^2/2<=cos(q), together with sin(q)^2+cos(q)^2=1. Sixteen double-angle steps
enclose each required rational angle. Every rational endpoint is verified
by Lean arithmetic tactics. The generator's numerical choices are irrelevant
to trust: incorrect endpoints would fail to compile.

## What remains

1. Construct a rational SDP solver and prove its parsing, exact feasibility,
   approximation, polynomial output length, and TM2 running-time bound.
2. Formalize Gaussian sign-disagreement probabilities and construct the
   deterministic rounding machine, including consistent occurrence output,
   finite-precision loss, and a polynomial TM2 running-time bound.
3. Connect those machines to the mission transducers and audit the external
   result signatures used by the complete mission.

The checked precision theorem shows that o>=3m/4, s>=0.9999o, e>=0.9086s,
and v>=e-m/10000 imply v>=0.908o. The affine gadget theorem then gives 0.977.
These implications do not assert existence of the solver or rounder.

The correct covariance rotation is cX+(1-c)B with B[p,q]=[name(p)=name(q)].
It shares noise between equal-variable occurrences. Using independent
occurrence noise would violate assignment consistency, as the core proves.
The executable rational matrix transform is not an encoded SDP solver.

## Reproduce

Use the existing pinned Lean 4.33.1 and Mathlib revision:

```sh
cd prove2me/mission_goal
lake exe cache get
lake build Theorems.Lemmas.ZwickAnalyticBound
lake env lean Checks/Check_ZwickAnalytic.lean
cd ../..
python3 zwick/check_zwick.py
```

The combined check builds the analytic theorem, audits fifteen dependency
reports and reruns the independent exact interval checker and its five
Python tests. The Python code is retained as a separate cross-check; it is
not part of the Lean proof. Current logs are in `verification/`.

All original mission source files are unchanged. Their nine source lines
containing `sorry` remain listed in `BHPZ_HOLES.json`. The new Zwick modules
introduce no `sorry` or custom axioms.

## Sources

- Zwick, *Outward rotations*, STOC 1999, Theorem 4.1 and following paragraph:
  https://www.cs.tau.ac.il/~zwick/papers/outward-rotation-STOC.ps.gz .
- Mahajan and Ramesh, *Derandomizing Approximation Algorithms Based on
  Semidefinite Programming* (1999): https://doi.org/10.1137/S0097539796309326 .
- Brakensiek, Huang, Potechin and Zwick, *On the Mysteries of MAX NAE-SAT*:
  https://arxiv.org/html/2009.10677v2 , Section 1.2.

The sources motivate the route; none is imported as an axiom. Their full
machine-level algorithmic formalizations remain necessary.
