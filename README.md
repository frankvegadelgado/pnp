# Max-2SAT to Max-NAE-3SAT

This repository formalizes the value-preserving shared-anchor reduction from distinct-variable MAX-2SAT to MAX-NAE-3SAT.

For every source clause \((\ell_1\lor\ell_2)\), use one fresh variable \(f\), shared by all clauses, and emit \(\operatorname{NAE}(\ell_1,\ell_2,f)\). If \(f=0\), this is exactly \(\ell_1\lor\ell_2\). If \(f=1\), complement every source variable; all literal values flip and the target clause again has the decoded source value. Hence

\[
\operatorname{val}_{\mathrm{NAE}}(\psi,\tau)=\operatorname{val}_{\mathrm{2SAT}}(\phi,D(\tau)),
\qquad \OPT_{\mathrm{NAE}}(\psi)=\OPT_{\mathrm{2SAT}}(\phi).
\]

The shared anchor is essential: it gives one global decoder orientation. If each source clause uses two different variables and the anchor is fresh, each target clause has three different variables.

## Formalization

`PNP.Nae.nae_decode` proves the one-clause Boolean identity. `PNP.Nae.targetScore_eq_sourceScore` proves its exact aggregation over a list of clause evaluations, and `PNP.Nae.targetScore_eq_decodedScore` uses an explicit decoded list. The remaining step is a syntax-level representation of literals, assignments, and the fresh anchor; the current Lean result is the complete value-level/list-level decoder.

## Implication for the solution idea

An approximation with ratio \(r\) on this reduction image decodes to a MAX-2SAT approximation with the same ratio:

\[
\operatorname{val}_{\mathrm{2SAT}}(D(\tau))=\operatorname{val}_{\mathrm{NAE}}(\tau)
\ge r\OPT_{\mathrm{NAE}}=r\OPT_{\mathrm{2SAT}}.
\]

Conversely, fixing the anchor to false lets a MAX-2SAT ratio \(r\) solve this image with the same ratio. This is a MAX-2SAT-equivalent promise subclass, not a global statement about arbitrary MAX-NAE-3SAT instances.

## Reverse direction

For a NAE clause with literal values \(x,y,z\), produce the six MAX-2SAT clauses

\[
(x\lor y),(\neg x\lor\neg y),
(y\lor z),(\neg y\lor\neg z),
(z\lor x),(\neg z\lor\neg x).
\]

Each pair contributes \(1+\mathbf1[x\ne y]\). A NAE triple has exactly two unequal pairs, while an equal triple has none, so the gadget satisfies

\[
\operatorname{score}_{\mathrm{2SAT}}=3+2\mathbf1[\operatorname{NAE}(x,y,z)],
\qquad
\OPT_{\mathrm{2SAT}}=3m+2\OPT_{\mathrm{NAE}}.
\]

This direction is assignment-preserving and has no auxiliary variables. Its additive baseline yields the NAE ratio \(3\alpha-2\) from a global MAX-2SAT ratio \(\alpha\), using \(\OPT_{\mathrm{NAE}}\ge3m/4\). This exceeds \(3/4\) exactly when \(\alpha>11/12\). In particular, \(\alpha=47/50=0.94\) gives \(3\alpha-2=41/50=0.82\): a global MAX-2SAT approximation at that ratio therefore gives a global MAX-NAE-3SAT approximation strictly above its random-assignment value.

## Toolchain

Lean `v4.35.0-rc2` and Mathlib tag `v4.35.0-rc2`.
