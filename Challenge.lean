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

end PNP.Public
