module

public import Mathlib
public import PNP.BoundedDegree

@[expose] public section

/-!
# Published results used as explicit hypotheses

Some steps of the paper rest on published theorems whose proofs are not formalized here.
This module states exactly what the paper uses from them, as hypotheses with references,
and proves everything that follows from them.

* `BFGuarantee`: the Berman--Fujito independent-set guarantee on graphs of maximum degree
  `D` [Berman and Fujito, Theory Comput. Syst. 32 (1999)]: for every `ε > 0` a
  polynomial-time algorithm returns an independent set of size `found` with
  `α ≤ ((D + 3)/5 + ε) · found`.  Lean states only the inequality; the algorithm and its
  running time are in the reference.

The Caro--Wei bound, the APX-completeness of cubic Maximum Independent Set, and the
hardness threshold `0.94615981` of unrestricted weighted MAX-`{1,2}`-HORN-SAT under the
Unique Games Conjecture (Brakensiek--Huang--Zwick) are not used as hypotheses by any Lean
statement; the threshold enters only as the decimal constant in the numerical comparisons of
`PNP.IndependentSet` and `PNP.BoundedDegree`.
-/

namespace PNP.CitedResults

open PNP.IndependentSet PNP.BoundedDegree

/-- Cited: Berman--Fujito. For maximum degree `D` and `ε > 0`, the independent set found
has `α ≤ ((D + 3)/5 + ε) · found`, written without division. -/
def BFGuarantee (D eps alpha found : ℚ) : Prop :=
  5 * alpha ≤ (D + 3 + 5 * eps) * found

/-- The Berman--Fujito guarantee in the form `rho α ≤ found` with `rho = 5/(D + 3 + 5ε)`. -/
theorem bf_rho_le (D eps alpha found : ℚ) (hD : 2 ≤ D) (heps : 0 ≤ eps)
    (h : BFGuarantee D eps alpha found) :
    5 / (D + 3 + 5 * eps) * alpha ≤ found := by
  unfold BFGuarantee at h
  have hden : (0 : ℚ) < D + 3 + 5 * eps := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  linarith

/-- `5/(D + 3 + 5ε) ≤ 1` for `D ≥ 2`. -/
theorem bf_rho_le_one (D eps : ℚ) (hD : 2 ≤ D) (heps : 0 ≤ eps) :
    5 / (D + 3 + 5 * eps) ≤ 1 := by
  have hden : (0 : ℚ) < D + 3 + 5 * eps := by linarith
  rw [div_le_one hden]
  linarith

/-- End to end: a graph of minimum degree at least `c` (`c α ≤ m`) and maximum degree `D ≥ 2`,
with the cited guarantee, has an independent set whose lift satisfies the fraction
`liftRatio c (5/(D + 3 + 5ε))` of the optimum `m + α`. -/
theorem bf_end_to_end (c D eps m alpha found : ℚ) (hc : 0 ≤ c) (hD : 2 ≤ D)
    (heps : 0 ≤ eps) (hpadding : c * alpha ≤ m)
    (hbf : BFGuarantee D eps alpha found) :
    liftRatio c (5 / (D + 3 + 5 * eps)) * (m + alpha) ≤ m + found :=
  lift_ratio_general c _ m alpha found hc (bf_rho_le_one D eps hD heps) hpadding
    (bf_rho_le D eps alpha found hD heps hbf)

/-- `d`-regular case at `ε = 0`: `m ≥ d α` and the cited guarantee give the value
`(d² + 3d + 5)/((d + 1)(d + 3))`. -/
theorem bf_regular_endpoint (d m alpha found : ℚ) (hd : 2 ≤ d)
    (hpadding : d * alpha ≤ m) (hbf : BFGuarantee d 0 alpha found) :
    (d ^ 2 + 3 * d + 5) / ((d + 1) * (d + 3)) * (m + alpha) ≤ m + found := by
  have hd0 : 0 ≤ d := by linarith
  have h := bf_end_to_end d d 0 m alpha found hd0 hd (le_refl _) hpadding hbf
  simpa [liftRatio_bf d hd0] using h

end PNP.CitedResults
