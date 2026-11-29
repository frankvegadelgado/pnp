# MAX-NAE-3SAT to exact MAX-kSAT gadget search

The active route is a reduction to exact MAX-7SAT. Its random-assignment
ratio is (127/128). For a gadget of affine score

\[
A+B\mathbf1[\operatorname{NAE}(x,y,z)],
\]

the decoded NAE ratio is at least

\[
\alpha-\frac{4A}{3B}(1-\alpha).
\]

At (alpha=127/128), crossing the (0.9089) MAX-NAE-3SAT UGC target
requires (A/B<7.9956). A global reduction and decoder meeting this bound
would conditionally imply (P=NP) under UGC.

## Candidate promise

The candidate is selector-coupled exact MAX-7SAT: four selector variables are
shared by the entire target instance. Each clause has three source literals
and the four selectors. The required decoder must control the aggregate score
for all 16 selector orientations. See [max7-candidate.md](doc/max7-candidate.md).

Independent full-width gadgets are excluded: with four fresh selectors per
source clause they satisfy (A/B\ge31), and no distinguishing profile exists
through ten clauses. Run the exhaustive profile search with:

```powershell
powershell.exe -NoProfile -ExecutionPolicy Bypass -File .\tools\search_max7_fullwidth.ps1
```

The earlier independent MAX-5SAT model is also retained as a negative control;
it satisfies (A/B\ge7). See [max5-search.md](doc/max5-search.md).

## Formalization

`PNP.NaeFive.required_seven_baseline_bound` computes (7.9956), and
`PNP.NaeFive.fullWidthSeven_baseline_bound` proves (31B\le A) for the
independent full-width family.
