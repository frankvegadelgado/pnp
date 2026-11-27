module

public import PNP

public section

namespace PNP.Public

def hornValue (m selected internal : ℕ) : ℕ :=
  PNP.IndependentSet.hornValue m selected internal

def decodedRatio (q rho : ℚ) : ℚ :=
  PNP.IndependentSet.decodedRatio q rho

def requiredRatio (q tau : ℚ) : ℚ :=
  PNP.IndependentSet.requiredRatio q tau

theorem hornValue_le_padding_add_repaired (m selected internal repaired : ℕ)
    (hinternal : internal ≤ m)
    (hrepair : selected ≤ repaired + internal) :
    hornValue m selected internal ≤ m + repaired :=
  PNP.IndependentSet.hornValue_le_padding_add_repaired
    m selected internal repaired hinternal hrepair

theorem decodedRatio_gt_iff (q rho tau : ℚ) (hq : 0 ≤ q) :
    tau < decodedRatio q rho ↔ requiredRatio q tau < rho :=
  PNP.IndependentSet.decodedRatio_gt_iff q rho tau hq

theorem cubic_required_eq (tau : ℚ) :
    requiredRatio 6 tau = 1 - (1 - tau) / 7 :=
  PNP.IndependentSet.cubic_required_eq tau

theorem cubic_ratio_27_28 (m alpha found : ℕ)
    (hpadding : 3 * alpha ≤ m)
    (hmis : 6 * alpha ≤ 7 * found) :
    27 * (m + alpha) ≤ 28 * (m + found) :=
  PNP.IndependentSet.cubic_ratio_27_28 m alpha found hpadding hmis

theorem ratio_27_28_above_horn_threshold :
    (94615981 : ℚ) / 100000000 < 27 / 28 :=
  PNP.IndependentSet.ratio_27_28_above_horn_threshold

end PNP.Public
