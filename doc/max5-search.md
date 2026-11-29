# Exhaustive full-width MAX-5SAT gadget search

The search model has source values `x`, `y`, `z` and two fresh local values
`a`, `b`. Every target clause contains exactly these five variables, once each,
with arbitrary signs. Such a clause is false on exactly one of the (32)
assignments. Therefore a multiset of clauses is exactly a vector of 32
nonnegative falsification counts; this makes the profile search exhaustive.

For a fixed source triple, four assignments extend it to `a,b`. There are two
constant source triples and six NAE triples. If the minimum falsification
counts are (r_C) and (r_N), respectively, then a distinguishing gadget has

\[
A=L-r_C,qquad B=r_C-r_N,qquad r_N<r_C,
\]

where (L) is the number of target clauses. The profile is feasible only if

\[
8r_C+24r_N\le L.
\]

Consequently (A\ge7B). The exhaustive search through ten clauses confirms
the first possible profile occurs at (L=8,r_C=1,r_N=0), with (A=7,B=1).
The required value for the MAX-5SAT route is (A/B<1.4364), so no gadget in
this full-width local model can work. The Lean theorem
`PNP.NaeFive.fullWidth_baseline_bound` proves the stronger all-size bound.

Run the reproducible search with:

```powershell
.\tools\search_max5_fullwidth.ps1
```
