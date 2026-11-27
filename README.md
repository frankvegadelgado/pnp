# PNP

Lean 4 arithmetic and an AMS manuscript for the exact approximation transfer from maximum independent set to graph-Horn MAX-`{1,2}`-SAT.

For a graph `H`, the formula `F_H` has a positive unit clause for every vertex and the Horn clause `¬x_u ∨ ¬x_v` for every edge. The manuscript proves

```text
OPT(F_H) = |E(H)| + α(H)
```

and repairs an assignment of value `A` to an independent set of size at least `A - |E(H)|`. The Lean module `PNP.IndependentSet` formalizes the repair arithmetic, exact approximation threshold, cubic `27/28` lift from a `6/7` independent set, and the comparison `27/28 > 0.94615981`.

Complementing every variable gives the value-preserving dual-Horn polarity used in Paloma. This equivalence does not prove hardness of the restricted graph-generated family. A gap-preserving reduction from a hard unrestricted Horn family into the same family `{F_H}` remains required before any `P = NP` conclusion.

Verification:

```text
lake build
bash scripts/verify-comparator.sh
```
