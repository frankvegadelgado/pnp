module

public import Mathlib

@[expose] public section

/-!
# Gap separation for the gadget from MAX-3-XOR to MAX CSP({x ∨ y, x, ¬x})

`α = 95397/100000 = 0.95397` is a rational below the ratio `θ ≈ 0.95397990` of the
Brakensiek--Huang--Zwick algorithm for MAX CSP({x ∨ y, x, ¬x}).  Håstad's theorem distinguishes
value `≥ (1 - ε)m` from value `≤ (1/2 + ε)m` for MAX-3-XOR.  A gadget with baseline `A` and bonus
`B` maps these to `A + B(1 - ε)` and `A + B(1/2 + ε)` per equation, and an `α`-approximation
separates them exactly when `α(A + B(1 - ε)) > A + B(1/2 + ε)`.

`gap_separation` shows that this holds for some rational `ε > 0` as soon as
`A(1 - α) < B(α - 1/2)`.  `threshold_value` and `gadget_misses` are the arithmetic for `α = 0.95397`
and the computed gadget with `A = 21`, `B = 1`.
-/

namespace PNP.Gadget

/-- `A(1 - α) < B(α - 1/2)` gives a rational `ε > 0` with `A + B(1/2 + ε) < α(A + B(1 - ε))`. -/
theorem gap_separation (α A B : ℚ) (hA : 0 ≤ A) (hα : α ≤ 1) (hB : 0 < B)
    (h : A * (1 - α) < B * (α - 1 / 2)) :
    ∃ ε : ℚ, 0 < ε ∧ A + B * (1 / 2 + ε) < α * (A + B * (1 - ε)) := by
  have h0 : 0 ≤ A * (1 - α) := mul_nonneg hA (by linarith)
  have hα2 : 1 / 2 < α := by
    by_contra hcon
    have hle : α ≤ 1 / 2 := not_lt.mp hcon
    nlinarith [mul_nonneg hB.le (sub_nonneg.mpr hle)]
  have hα1 : 0 < 1 + α := by linarith
  have hBne : B ≠ 0 := hB.ne'
  have h1ne : (1 + α) ≠ 0 := hα1.ne'
  have hden : 0 < 2 * B * (1 + α) := mul_pos (mul_pos two_pos hB) hα1
  have hD : 0 < B * (α - 1 / 2) - A * (1 - α) := by linarith
  obtain ⟨D, hDdef⟩ : ∃ D : ℚ, D = B * (α - 1 / 2) - A * (1 - α) := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hDdef]; exact hD
  obtain ⟨e, he⟩ : ∃ e : ℚ, e = D / (2 * B * (1 + α)) := ⟨_, rfl⟩
  have hepos : 0 < e := by rw [he]; exact div_pos hDpos hden
  have key : B * e * (1 + α) = D / 2 := by
    rw [he]
    field_simp
  refine ⟨e, hepos, ?_⟩
  nlinarith [key, hDpos, hDdef]

/-- Converse: if `B(α - 1/2) ≤ A(1 - α)`, then no `ε ≥ 0` separates the two cases. -/
theorem gap_necessary (α A B ε : ℚ) (hα : 0 ≤ α) (hB : 0 < B) (hε : 0 ≤ ε)
    (h : B * (α - 1 / 2) ≤ A * (1 - α)) :
    α * (A + B * (1 - ε)) ≤ A + B * (1 / 2 + ε) := by
  nlinarith [mul_nonneg (mul_nonneg hα hB.le) hε, mul_nonneg hB.le hε, h]

/-- The threshold `(α - 1/2)/(1 - α)` for `α = 0.95397` lies between `9.8` and `9.9`. -/
theorem threshold_value :
    (98 : ℚ) / 10 < (95397 / 100000 - 1 / 2) / (1 - 95397 / 100000) ∧
    (95397 / 100000 - 1 / 2) / (1 - 95397 / 100000) < 99 / 10 := by
  norm_num

/-- The computed gadget with `A = 21`, `B = 1` does not satisfy `A(1 - α) < B(α - 1/2)`. -/
theorem gadget_misses :
    ¬ ((21 : ℚ) * (1 - 95397 / 100000) < 1 * (95397 / 100000 - 1 / 2)) := by
  norm_num

/-- The computed lower bounds `9.903148` and `9.906206` exceed the threshold for `α = 0.95397`. -/
theorem computed_bounds_above_threshold :
    (95397 / 100000 - 1 / 2) / (1 - 95397 / 100000) < (9903148 : ℚ) / 1000000 ∧
    (95397 / 100000 - 1 / 2) / (1 - 95397 / 100000) < (9906206 : ℚ) / 1000000 := by
  norm_num

end PNP.Gadget
