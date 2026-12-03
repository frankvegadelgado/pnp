> Later output-size progress: see [SDP_OUTPUT_ROUNDING.md](SDP_OUTPUT_ROUNDING.md).

# Numerical SDP optimizer: correctness versus bit complexity

This stage connects the rational ellipsoid transition to an implemented
optimizer. The machine-level `bhpz_sdp_solver` and the complete mission are
still unfinished. No theorem interface has been assumed proved or removed.

## Actual global search, with proved iteration fuel

`EllipsoidSearchVolume.lean` proves a failure-volume inequality for the
existing executable `levelSearch`. A valid cut cannot have zero normal when
a level witness exists, and an invertible factor preserves nonzero normals.
Thus the search's degenerate-cut branch cannot evade the completeness proof.
Every rejected step keeps the target body and decreases volume by the
previously proved factor exp(−1/(4(k+1))).

`EllipsoidSearchBox.lean` turns that inequality into a bound of
4(k+1)k log(R/rho) on consecutive rejections when the target contains a
positive-radius box. The conclusion concerns the same implemented search,
not a supplied feasibility oracle or a postulated transcript.

`EllipsoidGlobalLevel.lean` makes all parameters uniform for m>0:

- dimension k = (3m)^2;
- additive level margin eta = m/800000;
- mixing weight lambda = 1/1600000;
- box radius rho = lambda/(3m+3);
- initial ellipsoid radius R = 6m+6;
- query fuel N(m) = 4(k+1)k(25+2m)+1.

The proof first replaces any parameter matrix U by chart(U), removing
unbounded coordinates that do not affect the represented SDP point. The
canonical entries are bounded, so the interior box lies in the initial
ellipsoid. Since R/rho = 28800000(m+1)^2 and
log(R/rho) <= 25+2m, N(m) is sufficient. It is a degree-five polynomial
iteration bound, not a polynomial bit-complexity bound.

For queries t no greater than the general weak objective upper bound:

- a returned parameter matrix passes the exact mission level test;
- `none` certifies that every weakly feasible rational matrix has objective
  strictly below t+eta.

The exact level set at t can be too thin for an exact feasibility decision;
the additive margin is part of the proved specification.

## Implemented bisection and numerical solver

`RationalSdpOptimizer.lean` keeps a feasible lower witness and a global upper
bound. A successful query moves the lower bound to the midpoint; a failed
query intersects the old upper bound with midpoint+eta. Both updates have
proved invariants for the implemented search.

After n actual queries, the bracket width is at most

    initial_width / 2^n + 2 eta.

Seventeen queries give width at most m/200000, which supplies the existing
`WeakGramSpec` repair contract. The empty instance is handled separately.

The definitions `rawOptimizer` and `numericalSdp` are computable rational
functions. `numericalSdp_spec` states exact feasibility and, for every Boolean
assignment sigma,

    (9999/10000) * naeVal(Psi, sigma) <= sdpVal(numericalSdp(Psi), Psi).

Unlike the earlier preparation theorem, this result does not take an
unimplemented optimizer, a global decision oracle, an approximate optimum,
or a pre-certified bracket as a hypothesis. Its premises are only the source
instance and distinct variables in each clause.

## What remains

The implementation uses unrounded exact rationals. The polynomial iteration
bound does not control the bit size of its intermediate matrices. A
finite-precision version with proved rounding/enlargement bounds is still
needed to establish polynomial bit complexity. The current exact-rational
program is not claimed to have polynomial running time or practical speed.

The mission also requires input/output bit-string encoding and a finite TM2
implementation with a polynomial running-time proof. `numericalSdp_spec`
therefore does not discharge `bhpz_sdp_solver`, whose type includes
`PolyTimeComputable` on encoded bit strings.

The deterministic rounding machine, its analytic expectation and
derandomization link, Cook–Levin-related interfaces, and polynomial-time
composition interfaces remain open. All original nine `sorry` occurrences
remain. No new admission or external numerical oracle is introduced.

## Verification scope

The strict check completed successfully with Lean 4.33.1: 166 selected
declaration dependency reports and 74 exact runtime cases passed. The only
accepted axioms were `propext`, `Classical.choice`, and `Quot.sound`. Logs are
in `verification/numerical-sdp-audit.log`. The check script includes all new
modules and dependency audits. Runtime regression cases cover empty solver outputs, the accepted
and rejected bisection branches, actual repeated decisions, and the preceding
rational step and mission-oracle tests. Full execution of the unrounded
optimizer on nonempty instances is not benchmarked. Correctness on those
instances is established by the general Lean theorems.

The incoming `paper.tex` and all other LaTeX sources remain unchanged.
LaTeX was not compiled.
