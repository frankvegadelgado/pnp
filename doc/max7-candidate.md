# Promise candidate: selector-coupled exact MAX-7SAT

Exact MAX-7SAT has the random-assignment ratio (127/128). For an affine
NAE gadget (A+B\mathbf1[\mathrm{NAE}]), this can beat the (0.9089) NAE
target when

\[
 A/B<7.9956.
\]

The independent local model is ruled out: four fresh variables per source
triple give sixteen completions, and the counting bound is (A\ge31B). The
exhaustive search through ten clauses has no distinguishing profile at all;
the first possible profile requires 32 clauses.

The candidate that remains is the **selector-coupled promise**. Use four
selector variables shared by the entire target instance, rather than four
fresh variables per source clause. Every target clause is an exact seven
literal clause consisting of three source literals and the four selectors.
The search problem is no longer a separate local maximization: a decoder must
show that every one of the 16 global selector orientations yields, or can be
mapped to, one common source assignment with a controlled score.

This promise is a legitimate MAX-7SAT subclass, so the global (127/128)
algorithm is available without an additional algorithmic assumption. What is
open is the reduction/decoder identity. The next exhaustive search should
enumerate selector-sign clause families and test their **aggregate** score over
multiple source triples, not their per-triple local optimum.
