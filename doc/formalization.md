# P = NP conditional on a MAX-3-XOR gadget with small baseline-to-bonus ratio — formalization notes

## Main result

Theorem `thm:main`: **a gadget from MAX-3-XOR to MAX CSP({x ∨ y, x, ¬x}) with `A/B < (α − 1/2)/(1 − α)`, `α = 0.95397`, implies P = NP.** A gadget (Definition `def:gadget`) is a pair of weighted instances `Γ₀, Γ₁` over `x, y, z` and auxiliary variables with `max_t val(Γ_b, (a, t)) = A + B·[a₁ ⊕ a₂ ⊕ a₃ = b]` for all `a`. The threshold is `45397/4603 ≈ 9.8625`. The computed minima are `A/B = 26, 24, 21, 21` for `1, 2, 3, 4` auxiliary variables (`21` best found with five), all above the threshold.

## Chain

1. **Håstad (cited):** it is NP-hard to distinguish MAX-3-XOR value `≥ (1 − ε)m` from `≤ (1/2 + ε)m`.
2. **BHZ (cited):** a polynomial-time algorithm of ratio `α = 0.95397 ≤ θ ≈ 0.95397990` for MAX CSP({x ∨ y, x, ¬x}).
3. **Barrier `1/2` (cited, not in Lean):** a random assignment satisfies half of every MAX-3-XOR instance (Lemma `lem:random`), and `1/2 + ε` is NP-hard to beat on `(1 − ε)`-satisfiable instances (Håstad 2001); see also Håstad–Venkatesh 2004.
4. **Composition (not in Lean):** `OPT(I_Ψ) = A m + B·OPT(Ψ)` and `val(I_Ψ, c) ≤ A m + B·val(Ψ, c|_X)`.
5. **Gap separation and converse (Lean):** `A(1 − α) < B(α − 1/2)` gives a rational `ε > 0` with `A + B(1/2 + ε) < α(A + B(1 − ε))` (`gap_separation`); if `B(α − 1/2) ≤ A(1 − α)` no `ε ≥ 0` separates (`gap_necessary`), so the threshold is the limit of the method.
6. **Outside Lean:** comparing the value of the approximate solution of `I_Ψ` with `α(A + B(1 − ε))m` decides Håstad's problem.

## Proved in Lean

| Paper | Module | Theorems |
|---|---|---|
| Lemma `lem:gap` | Gadget | `gap_separation` |
| Lemma `lem:conv` | Gadget | `gap_necessary` |
| Proposition `prop:threshold` | Gadget | `threshold_value`, `gadget_misses` |
| Proposition `prop:lower` (comparison with the threshold) | Gadget | `computed_bounds_above_threshold` |

`comparator.json` lists the public versions (namespace `PNP.Public`) of these theorems; `Challenge.lean` imports only Mathlib and `Solution.lean` proves the same statements from the project module.

## Computed, not in Lean

The minima of `A/B` and the gadget with three auxiliary variables come from an exact MILP (HiGHS; weights in `[0, 200]`, `A ≤ 40`).

## Lower bound (computed, not in Lean)

Lemmas `lem:normal` (one auxiliary variable per witness vector, at most 256), `lem:sym` (weights invariant under permuting x, y, z) and `lem:relax` (an LP over finitely many assignments bounds `A` from below) reduce the search to a linear program with constraint generation. For `--vectors 40` (115 vectors) the bounds are `A ≥ 9.906206` (`b = 0`) and `A ≥ 9.903148` (`b = 1`), above the threshold `45397/4603`; `experiments/xor3_bhz_exact_minimum.py` computes them. Lean checks the comparison of these numbers with the threshold. The console output of this run is `experiments/xor3_bhz_exact_minimum.txt`; it was produced with `--vectors 40` (random sample, seed 1), so the bounds cover only gadgets whose auxiliary witness vectors lie in that sample of 115 vectors.

## Hypotheses

- **Cited, not proved here:** Håstad's theorem and the barrier `1/2`; the BHZ algorithm.
- **Open:** a gadget with `A/B` below the threshold.

## Toolchain

Lean `v4.35.0-rc2` and Mathlib tag `v4.35.0-rc2`.
