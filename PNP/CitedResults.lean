module

public import Mathlib

@[expose] public section

/-!
# Cited results

The only reference used by the paper is the minimum-cut theorem of Ford and Fulkerson
[Canad. J. Math. 8 (1956), 399--404], which gives the polynomial-time computation of a
maximum-weight independent set of a bipartite graph with polynomially bounded integer weights
(Lemma `lem:oracle`).

Lean does not model running times, so no statement of this reference enters a Lean proof.
`PNP.Algorithm` takes the outputs `A μ` and `B μ` of the oracle as arguments constrained
only by `IsMinOpt` and `IsMaxOpt`, and `PNP.Algorithm.tiebreak` proves that the integer
weights `(n+1)(p deg v - q) ± 1` of the paper produce maximizers with these properties.
-/
