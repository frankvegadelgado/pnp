module

public import Mathlib

@[expose] public section

namespace PNP.Public

def hornValue (m selected internal : ℕ) : ℕ :=
  selected + (m - internal)

def decodedRatio (q rho : ℚ) : ℚ :=
  rho - q * (1 - rho)

def requiredRatio (q tau : ℚ) : ℚ :=
  1 - (1 - tau) / (q + 1)

theorem hornValue_le_padding_add_repaired (m selected internal repaired : ℕ)
    (hinternal : internal ≤ m)
    (hrepair : selected ≤ repaired + internal) :
    hornValue m selected internal ≤ m + repaired := by
  unfold hornValue
  omega

theorem decodedRatio_gt_iff (q rho tau : ℚ) (hq : 0 ≤ q) :
    tau < decodedRatio q rho ↔ requiredRatio q tau < rho := by
  unfold decodedRatio requiredRatio
  have hden : (0 : ℚ) < q + 1 := by linarith
  constructor
  · intro h
    have hreq : 1 - rho < (1 - tau) / (q + 1) := by
      rw [lt_div_iff₀ hden]
      nlinarith
    linarith
  · intro h
    have hreq : 1 - rho < (1 - tau) / (q + 1) := by
      linarith
    rw [lt_div_iff₀ hden] at hreq
    nlinarith

theorem cubic_required_eq (tau : ℚ) :
    requiredRatio 6 tau = 1 - (1 - tau) / 7 := by
  norm_num [requiredRatio]

theorem cubic_ratio_27_28 (m alpha found : ℕ)
    (hpadding : 3 * alpha ≤ m)
    (hmis : 6 * alpha ≤ 7 * found) :
    27 * (m + alpha) ≤ 28 * (m + found) := by
  omega

theorem ratio_27_28_above_horn_threshold :
    (94615981 : ℚ) / 100000000 < 27 / 28 := by
  norm_num

def liftRatio (c rho : ℚ) : ℚ :=
  (c + rho) / (c + 1)

theorem regular_lift_nat (c a b m alpha found : ℕ)
    (hab : a ≤ b)
    (hpadding : c * alpha ≤ m)
    (hmis : a * alpha ≤ b * found) :
    (b * c + a) * (m + alpha) ≤ b * (c + 1) * (m + found) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hpadding
  nlinarith [Nat.mul_le_mul_left (c + 1) hmis, Nat.zero_le (k * t)]

theorem lift_ratio_general (c rho m alpha found : ℚ)
    (hc : 0 ≤ c) (hrho : rho ≤ 1)
    (hpadding : c * alpha ≤ m) (hfound : rho * alpha ≤ found) :
    liftRatio c rho * (m + alpha) ≤ m + found := by
  unfold liftRatio
  have hden : (0 : ℚ) < c + 1 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  nlinarith [mul_le_mul_of_nonneg_left hpadding (sub_nonneg.mpr hrho),
    mul_le_mul_of_nonneg_left hfound hden.le]

theorem liftRatio_bf (d : ℚ) (hd : 0 ≤ d) :
    liftRatio d (5 / (d + 3)) = (d ^ 2 + 3 * d + 5) / ((d + 1) * (d + 3)) := by
  unfold liftRatio
  have h1 : d + 1 ≠ 0 := by linarith
  have h3 : d + 3 ≠ 0 := by linarith
  field_simp

theorem one_sub_liftRatio_bf (d : ℚ) (hd : 0 ≤ d) :
    1 - liftRatio d (5 / (d + 3)) = (d - 2) / ((d + 1) * (d + 3)) := by
  rw [liftRatio_bf d hd]
  have h1 : d + 1 ≠ 0 := by linarith
  have h3 : d + 3 ≠ 0 := by linarith
  field_simp
  ring

theorem liftRatio_cubic : liftRatio 3 (6 / 7) = 27 / 28 := by
  norm_num [liftRatio]

theorem bf_endpoint_above_horn_threshold (d : ℚ) (hd : 11 ≤ d) :
    (94615981 : ℚ) / 100000000 < liftRatio d (5 / (d + 3)) := by
  have hd0 : 0 ≤ d := by linarith
  rw [liftRatio_bf d hd0]
  have h1 : 0 < (d + 1) * (d + 3) := by positivity
  rw [div_lt_div_iff₀ (by norm_num) h1]
  nlinarith

theorem requiredRatio_mono (q q' tau : ℚ) (hq : 0 ≤ q) (hqq : q ≤ q')
    (htau : tau ≤ 1) :
    requiredRatio q tau ≤ requiredRatio q' tau := by
  unfold requiredRatio
  have h : (1 - tau) / (q' + 1) ≤ (1 - tau) / (q + 1) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  linarith

theorem bounded_degree_required_eq (D tau : ℚ) (hD : 0 ≤ D) :
    requiredRatio (D * (D + 1) / 2) tau = 1 - 2 * (1 - tau) / (D * (D + 1) + 2) := by
  unfold requiredRatio
  have h : D * (D + 1) + 2 ≠ 0 := by positivity
  field_simp

theorem bounded_degree_decoded (D q rho tau : ℚ) (hD' : 0 ≤ D) (hq : 0 ≤ q)
    (hqD : q ≤ D * (D + 1) / 2) (htau : tau ≤ 1)
    (hrho : 1 - 2 * (1 - tau) / (D * (D + 1) + 2) < rho) :
    tau < decodedRatio q rho := by
  rw [decodedRatio_gt_iff q rho tau hq]
  have := requiredRatio_mono q (D * (D + 1) / 2) tau hq hqD htau
  rw [bounded_degree_required_eq D tau hD'] at this
  linarith

end PNP.Public
