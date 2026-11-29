# MAX-2SAT to MAX-NAE-3SAT — formalization notes

`PNP.Nae` formalizes the shared-anchor reduction at value and list level. For Boolean literal values `x`, `y` and anchor `f`, it proves

```text
nae x y f = decodeLiteral f x OR decodeLiteral f y.
```

The decoder is global: `decodeLiteral false x = x`, while `decodeLiteral true x = NOT x`. The list theorem gives equality between encoded NAE score and the decoded source score.

Mathematically the encoding satisfies

\[
\OPT_{\mathrm{NAE\text{-}3SAT}}(R(\phi))=\OPT_{\mathrm{2SAT}}(\phi).
\]

The Lean representation currently uses the literal values of the source clauses. A syntax-level extension should represent literals and assignments explicitly, map each source clause to a target triple using one shared fresh variable, and prove target distinctness from source distinctness plus freshness.

## Reverse gadget

For a NAE triple `(x,y,z)`, the formalization also uses the three pairs `(x,y)`, `(y,z)`, and `(z,x)`. Each pair emits its two complementary 2-clauses. `PNP.Nae.reverseScore_eq` proves the local identity

```text
reverseScore x y z = 3 + 2 * 1[nae x y z].
```

`PNP.Nae.reverseScoreList_eq` aggregates it over a list, giving the instance-level identity \(\OPT_{\mathrm{2SAT}}=3m+2\OPT_{\mathrm{NAE\text{-}3SAT}}\) once the syntax-level representation is supplied.

The rational arithmetic is formalized too: `reverse_ratio_above_random` proves that the transferred ratio \(3\alpha-2\) exceeds \(3/4\) whenever \(\alpha>11/12\); `reverse_ratio_94` instantiates this with \(47/50\), obtaining \(41/50\).
