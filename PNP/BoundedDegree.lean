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

/-- Padding ratio certified after repeatedly splitting every vertex of a
`d`-regular graph until the resulting graph has maximum degree at most three.
Each split adds two edges and one to the independence number. -/
def splitPadding (d : ℚ) : ℚ :=
  (5 * d - 12) / (2 * d - 5)

/-- Graph-Horn endpoint obtained by combining the degree-three split padding
with the Berman--Fujito `5/6` independent-set endpoint. -/
def splitEndpoint (d : ℚ) : ℚ :=
  liftRatio (splitPadding d) (5 / 6)

/-- Closed form of the degree-three split endpoint. -/
theorem splitEndpoint_eq (d : ℚ) (hd : 4 ≤ d) :
    splitEndpoint d = (40 * d - 97) / (42 * d - 102) := by
  unfold splitEndpoint splitPadding liftRatio
  have hden : 0 < 2 * d - 5 := by linarith
  have hnum : 0 < 5 * d - 12 := by linarith
  have hbase : (5 * d - 12) / (2 * d - 5) + 1 ≠ 0 := by
    have : 0 < (5 * d - 12) / (2 * d - 5) + 1 := by positivity
    exact ne_of_gt this
  have hclosed : 42 * d - 102 ≠ 0 := by linarith
  apply (div_eq_div_iff hbase hclosed).2
  have hden' : -5 + d * 2 ≠ 0 := by linarith
  have hinv : (-5 + d * 2) * (-5 + d * 2)⁻¹ = 1 :=
    mul_inv_cancel₀ hden'
  ring_nf at hinv ⊢
  nlinarith [hinv]

/-- The split endpoint is uniformly better than `20/21` for every original
regular degree at least four. -/
theorem splitEndpoint_above_twenty_over_twenty_one (d : ℚ) (hd : 4 ≤ d) :
    (20 : ℚ) / 21 < splitEndpoint d := by
  rw [splitEndpoint_eq d hd]
  have hden : (0 : ℚ) < 42 * d - 102 := by linarith
  rw [div_lt_div_iff₀ (by norm_num) hden]
  linarith

/-- In particular the degree-three split endpoint crosses the numerical Horn
UGC constant for all original degrees `d ≥ 4`, covering `4 ≤ d ≤ 10`. -/
theorem splitEndpoint_above_horn_threshold (d : ℚ) (hd : 4 ≤ d) :
    (94615981 : ℚ) / 100000000 < splitEndpoint d := by
  calc
    (94615981 : ℚ) / 100000000 < 20 / 21 := by norm_num
    _ < splitEndpoint d := splitEndpoint_above_twenty_over_twenty_one d hd

/-- Exact split endpoints for the formerly missing degrees `4, …, 10`. -/
theorem splitEndpoint_table :
    splitEndpoint 4 = 21 / 22 ∧ splitEndpoint 5 = 103 / 108 ∧
    splitEndpoint 6 = 143 / 150 ∧ splitEndpoint 7 = 61 / 64 ∧
    splitEndpoint 8 = 223 / 234 ∧ splitEndpoint 9 = 263 / 276 ∧
    splitEndpoint 10 = 101 / 106 := by
  norm_num [splitEndpoint, splitPadding, liftRatio]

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

/-- Proposition `prop:mid-degree`: the Berman--Fujito endpoint is at least `59/63` for every
integer `d ≥ 3`. -/
theorem bf_endpoint_ge (d : ℕ) (hd : 3 ≤ d) :
    (59 : ℚ) / 63 ≤ liftRatio d (5 / (d + 3)) := by
  have hd0 : (0 : ℚ) ≤ d := by positivity
  rw [liftRatio_bf d hd0]
  have h1 : (0 : ℚ) < (d + 1) * (d + 3) := by positivity
  rw [div_le_div_iff₀ (by norm_num) h1]
  have hprod : (0 : ℚ) ≤ ((d : ℚ) - 6) * (4 * d - 23) := by
    rcases le_or_gt d 5 with h | h
    · have h' : (d : ℚ) ≤ 5 := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h' : (6 : ℚ) ≤ d := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Equality in `bf_endpoint_ge` holds exactly for `d = 6`. -/
theorem bf_endpoint_eq_iff (d : ℕ) (hd : 3 ≤ d) :
    liftRatio d (5 / (d + 3)) = 59 / 63 ↔ d = 6 := by
  have hd0 : (0 : ℚ) ≤ d := by positivity
  constructor
  · intro h
    rw [liftRatio_bf d hd0] at h
    have h1 : ((d : ℚ) + 1) * (d + 3) ≠ 0 := by positivity
    rw [div_eq_div_iff h1 (by norm_num)] at h
    have hprod : ((d : ℚ) - 6) * (4 * d - 23) = 0 := by nlinarith
    rcases mul_eq_zero.mp hprod with h6 | h23
    · exact_mod_cast (by linarith : (d : ℚ) = 6)
    · have : (4 * d : ℚ) = 23 := by linarith
      have h' : 4 * d = 23 := by exact_mod_cast this
      omega
  · rintro rfl
    norm_num [liftRatio]

/-- Shortfalls of Proposition `prop:mid-degree` below `0.94615981`. -/
theorem shortfall_bounds :
    (94615981 : ℚ) / 100000000 - 59 / 63 < 9652 / 1000000 ∧
    (94615981 : ℚ) / 100000000 - liftRatio 4 (5 / 7) < 3303 / 1000000 ∧
    (94615981 : ℚ) / 100000000 - liftRatio 10 (5 / 13) < 2104 / 1000000 := by
  norm_num [liftRatio]

/-- The values `L_d` of the table of `thm:bf`. -/
theorem table_values :
    liftRatio 3 (5 / 6) = 23 / 24 ∧ liftRatio 4 (5 / 7) = 33 / 35 ∧
    liftRatio 5 (5 / 8) = 15 / 16 ∧ liftRatio 6 (5 / 9) = 59 / 63 ∧
    liftRatio 7 (5 / 10) = 15 / 16 ∧ liftRatio 8 (5 / 11) = 31 / 33 ∧
    liftRatio 9 (5 / 12) = 113 / 120 ∧ liftRatio 10 (5 / 13) = 135 / 143 ∧
    liftRatio 11 (5 / 14) = 53 / 56 ∧ liftRatio 12 (5 / 15) = 37 / 39 := by
  norm_num [liftRatio]

end PNP.BoundedDegree
