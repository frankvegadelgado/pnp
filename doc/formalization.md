# MAX-NAE-3SAT to exact MAX-kSAT — formalization notes

For exact MAX-7SAT, the random ratio (127/128) requires affine
baseline-to-bonus ratio below (7.9956) to cross the (0.9089) NAE target.
Lean theorem `PNP.NaeFive.required_seven_baseline_bound` proves this arithmetic.

The independent full-width model has three source variables and four fresh
variables per source triple. Each of its exact seven-literal clauses is false
on one local assignment. There are 32 extensions of the two constant triples
and 96 extensions of the six NAE triples. Therefore

\[
32r_C+96r_N\le L,qquad A=L-r_C,qquad B=r_C-r_N.
\]

`PNP.NaeFive.fullWidthSeven_baseline_bound` proves (31B\le A). The
PowerShell search exhaustively confirms that no distinguishing profile exists
through ten clauses; at least 32 clauses are needed.

The open promise candidate shares the four selector variables globally across
the instance. It requires an aggregate decoder, so it is outside the local
independent bound.
