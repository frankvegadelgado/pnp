module

public import Mathlib
public import PNP.IndependentSet

@[expose] public section

/-!
# Graph-Horn lift for every bounded degree

If every vertex of the graph has degree at least `c`, the edge padding satisfies
`m ≥ c α`.  An independent set of size at least `rho α` then lifts to a
`liftRatio c rho = (c + rho)/(c + 1)` fraction of the optimum `m + α` of the
graph-Horn formula.  The Berman--Fujito endpoint `rho = 5/(d + 3)` on `d`-regular
graphs gives `(d² + 3d + 5)/((d + 1)(d + 3))`, compared exactly with `0.94615981`.
-/

namespace PNP.BoundedDegree

open PNP.IndependentSet

/-- Guarantee on the graph-Horn formula obtained from a `rho` independent-set
guarantee when the edge padding satisfies `m ≥ c α` (`c` is a lower bound on the
minimum degree). -/
def liftRatio (c rho : ℚ) : ℚ :=
  (c + rho) / (c + 1)

/-- Integral cross-multiplied lift for every padding level `m ≥ c α` and every
rational independent-set guarantee `found ≥ (a/b) α` with `a ≤ b`. -/
theorem regular_lift_nat (c a b m alpha found : ℕ)
    (hab : a ≤ b)
    (hpadding : c * alpha ≤ m)
    (hmis : a * alpha ≤ b * found) :
    (b * c + a) * (m + alpha) ≤ b * (c + 1) * (m + found) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hpadding
  nlinarith [Nat.mul_le_mul_left (c + 1) hmis, Nat.zero_le (k * t)]

/-- Bounded-degree lift: if `m ≥ c α` and the independent set has size at least
`rho α`, the assignment selecting it satisfies a `liftRatio c rho` fraction of
the optimum `m + α`. -/
theorem lift_ratio_general (c rho m alpha found : ℚ)
    (hc : 0 ≤ c) (hrho : rho ≤ 1)
    (hpadding : c * alpha ≤ m) (hfound : rho * alpha ≤ found) :
    liftRatio c rho * (m + alpha) ≤ m + found := by
  unfold liftRatio
  have hden : (0 : ℚ) < c + 1 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  nlinarith [mul_le_mul_of_nonneg_left hpadding (sub_nonneg.mpr hrho),
    mul_le_mul_of_nonneg_left hfound hden.le]

/-- The loss of the lifted guarantee is the independent-set loss divided by
`c + 1`. -/
theorem one_sub_liftRatio (c rho : ℚ) (hc : 0 ≤ c) :
    1 - liftRatio c rho = (1 - rho) / (c + 1) := by
  unfold liftRatio
  have hden : c + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Perturbing the independent-set guarantee perturbs the lifted guarantee by
the same amount divided by `c + 1`. -/
theorem liftRatio_sub (c rho rho' : ℚ) (hc : 0 ≤ c) :
    liftRatio c rho - liftRatio c rho' = (rho - rho') / (c + 1) := by
  unfold liftRatio
  have hden : c + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Berman--Fujito endpoint `rho = 5/(d+3)` on `d`-regular graphs (`c = d`). -/
theorem liftRatio_bf (d : ℚ) (hd : 0 ≤ d) :
    liftRatio d (5 / (d + 3)) = (d ^ 2 + 3 * d + 5) / ((d + 1) * (d + 3)) := by
  unfold liftRatio
  have h1 : d + 1 ≠ 0 := by linarith
  have h3 : d + 3 ≠ 0 := by linarith
  field_simp

/-- Loss of the Berman--Fujito endpoint on `d`-regular graphs. -/
theorem one_sub_liftRatio_bf (d : ℚ) (hd : 0 ≤ d) :
    1 - liftRatio d (5 / (d + 3)) = (d - 2) / ((d + 1) * (d + 3)) := by
  rw [liftRatio_bf d hd]
  have h1 : d + 1 ≠ 0 := by linarith
  have h3 : d + 3 ≠ 0 := by linarith
  field_simp
  ring

/-- Degree three with the sharper cubic guarantee `6/7` recovers `27/28`. -/
theorem liftRatio_cubic : liftRatio 3 (6 / 7) = 27 / 28 := by
  norm_num [liftRatio]

/-- Degree three with the guarantee `5/6` for graphs of degree at most three. -/
theorem liftRatio_degree_three_bf : liftRatio 3 (5 / 6) = 23 / 24 := by
  norm_num [liftRatio]

/-- Exact comparison with `0.94615981` of the Berman--Fujito endpoint on
`d`-regular graphs: the endpoint is above the constant for every `d ≥ 11`. -/
theorem bf_endpoint_above_horn_threshold (d : ℚ) (hd : 11 ≤ d) :
    (94615981 : ℚ) / 100000000 < liftRatio d (5 / (d + 3)) := by
  have hd0 : 0 ≤ d := by linarith
  rw [liftRatio_bf d hd0]
  have h1 : 0 < (d + 1) * (d + 3) := by positivity
  rw [div_lt_div_iff₀ (by norm_num) h1]
  nlinarith

/-- Exact comparison for `d = 4, …, 10`: the endpoint is at most the constant. -/
theorem bf_endpoint_below_horn_threshold (d : ℚ) (hd : 4 ≤ d) (hd' : d ≤ 10) :
    liftRatio d (5 / (d + 3)) ≤ (94615981 : ℚ) / 100000000 := by
  have hd0 : 0 ≤ d := by linarith
  rw [liftRatio_bf d hd0]
  have h1 : 0 < (d + 1) * (d + 3) := by positivity
  rw [div_le_div_iff₀ h1 (by norm_num)]
  nlinarith

/-- The required Horn ratio is monotone in the padding ratio `q`. -/
theorem requiredRatio_mono (q q' tau : ℚ) (hq : 0 ≤ q) (hqq : q ≤ q')
    (htau : tau ≤ 1) :
    requiredRatio q tau ≤ requiredRatio q' tau := by
  unfold requiredRatio
  have h : (1 - tau) / (q' + 1) ≤ (1 - tau) / (q + 1) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  linarith

/-- Maximum degree `D` gives the padding bound `q ≤ D (D + 1) / 2`, hence this
closed form for the required Horn ratio. -/
theorem bounded_degree_required_eq (D tau : ℚ) (hD : 0 ≤ D) :
    requiredRatio (D * (D + 1) / 2) tau = 1 - 2 * (1 - tau) / (D * (D + 1) + 2) := by
  unfold requiredRatio
  have h : D * (D + 1) + 2 ≠ 0 := by positivity
  field_simp

/-- Bounded-degree decoding: a Horn ratio above the closed-form requirement
decodes to an independent set above `tau` whenever `q ≤ D (D + 1) / 2`. -/
theorem bounded_degree_decoded (D q rho tau : ℚ) (hD' : 0 ≤ D) (hq : 0 ≤ q)
    (hqD : q ≤ D * (D + 1) / 2) (htau : tau ≤ 1)
    (hrho : 1 - 2 * (1 - tau) / (D * (D + 1) + 2) < rho) :
    tau < decodedRatio q rho := by
  rw [decodedRatio_gt_iff q rho tau hq]
  have := requiredRatio_mono q (D * (D + 1) / 2) tau hq hqD htau
  rw [bounded_degree_required_eq D tau hD'] at this
  linarith

end PNP.BoundedDegree
