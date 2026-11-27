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

def liftRatio (c rho : ℚ) : ℚ :=
  PNP.BoundedDegree.liftRatio c rho

theorem regular_lift_nat (c a b m alpha found : ℕ)
    (hab : a ≤ b)
    (hpadding : c * alpha ≤ m)
    (hmis : a * alpha ≤ b * found) :
    (b * c + a) * (m + alpha) ≤ b * (c + 1) * (m + found) :=
  PNP.BoundedDegree.regular_lift_nat c a b m alpha found hab hpadding hmis

theorem lift_ratio_general (c rho m alpha found : ℚ)
    (hc : 0 ≤ c) (hrho : rho ≤ 1)
    (hpadding : c * alpha ≤ m) (hfound : rho * alpha ≤ found) :
    liftRatio c rho * (m + alpha) ≤ m + found :=
  PNP.BoundedDegree.lift_ratio_general c rho m alpha found hc hrho hpadding hfound

theorem liftRatio_bf (d : ℚ) (hd : 0 ≤ d) :
    liftRatio d (5 / (d + 3)) = (d ^ 2 + 3 * d + 5) / ((d + 1) * (d + 3)) :=
  PNP.BoundedDegree.liftRatio_bf d hd

theorem one_sub_liftRatio_bf (d : ℚ) (hd : 0 ≤ d) :
    1 - liftRatio d (5 / (d + 3)) = (d - 2) / ((d + 1) * (d + 3)) :=
  PNP.BoundedDegree.one_sub_liftRatio_bf d hd

theorem liftRatio_cubic : liftRatio 3 (6 / 7) = 27 / 28 :=
  PNP.BoundedDegree.liftRatio_cubic

theorem bf_endpoint_above_horn_threshold (d : ℚ) (hd : 11 ≤ d) :
    (94615981 : ℚ) / 100000000 < liftRatio d (5 / (d + 3)) :=
  PNP.BoundedDegree.bf_endpoint_above_horn_threshold d hd

theorem requiredRatio_mono (q q' tau : ℚ) (hq : 0 ≤ q) (hqq : q ≤ q')
    (htau : tau ≤ 1) :
    requiredRatio q tau ≤ requiredRatio q' tau :=
  PNP.BoundedDegree.requiredRatio_mono q q' tau hq hqq htau

theorem bounded_degree_required_eq (D tau : ℚ) (hD : 0 ≤ D) :
    requiredRatio (D * (D + 1) / 2) tau = 1 - 2 * (1 - tau) / (D * (D + 1) + 2) :=
  PNP.BoundedDegree.bounded_degree_required_eq D tau hD

theorem bounded_degree_decoded (D q rho tau : ℚ) (hD' : 0 ≤ D) (hq : 0 ≤ q)
    (hqD : q ≤ D * (D + 1) / 2) (htau : tau ≤ 1)
    (hrho : 1 - 2 * (1 - tau) / (D * (D + 1) + 2) < rho) :
    tau < decodedRatio q rho :=
  PNP.BoundedDegree.bounded_degree_decoded D q rho tau hD' hq hqD htau hrho

end PNP.Public
