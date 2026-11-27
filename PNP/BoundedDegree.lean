module

public import Mathlib
public import PNP.IndependentSet

@[expose] public section

/-!
# Graph-Horn lift for every bounded degree

If every vertex of the graph has degree at least `c`, the edge padding satisfies
`m ≥ c α`.  An independent set of size at least `rho α` then lifts to a
`liftRatio c rho = (c + rho)/(c + 1)` fraction of the optimum `m + α` of the
graph-Horn formula.  The cubic endpoint `rho = 6/7` gives `27/28`, and the degree-three split of a
`d`-regular graph gives the endpoint `(40d - 97)/(42d - 102)`, equal to `21/22` at `d = 4`.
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

/-- Degree three with the sharper cubic guarantee `6/7` recovers `27/28`. -/
theorem liftRatio_cubic : liftRatio 3 (6 / 7) = 27 / 28 := by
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

/-- Berman--Fujito endpoint `rho = 5/(d+3)` on `d`-regular graphs (`c = d`). -/
theorem liftRatio_bf (d : ℚ) (hd : 0 ≤ d) :
    liftRatio d (5 / (d + 3)) = (d ^ 2 + 3 * d + 5) / ((d + 1) * (d + 3)) := by
  unfold liftRatio
  have h1 : d + 1 ≠ 0 := by linarith
  have h3 : d + 3 ≠ 0 := by linarith
  field_simp

/-- Exact values of the direct endpoint `L_d` and the split endpoint `S_d` for
`4 ≤ d ≤ 15`. -/
theorem endpoint_table :
    liftRatio 4 (5 / 7) = 33 / 35 ∧ splitEndpoint 4 = 21 / 22 ∧
    liftRatio 5 (5 / 8) = 15 / 16 ∧ splitEndpoint 5 = 103 / 108 ∧
    liftRatio 6 (5 / 9) = 59 / 63 ∧ splitEndpoint 6 = 143 / 150 ∧
    liftRatio 7 (5 / 10) = 15 / 16 ∧ splitEndpoint 7 = 61 / 64 ∧
    liftRatio 8 (5 / 11) = 31 / 33 ∧ splitEndpoint 8 = 223 / 234 ∧
    liftRatio 9 (5 / 12) = 113 / 120 ∧ splitEndpoint 9 = 263 / 276 ∧
    liftRatio 10 (5 / 13) = 135 / 143 ∧ splitEndpoint 10 = 101 / 106 ∧
    liftRatio 11 (5 / 14) = 53 / 56 ∧ splitEndpoint 11 = 343 / 360 ∧
    liftRatio 12 (5 / 15) = 37 / 39 ∧ splitEndpoint 12 = 383 / 402 ∧
    liftRatio 13 (5 / 16) = 213 / 224 ∧ splitEndpoint 13 = 141 / 148 ∧
    liftRatio 14 (5 / 17) = 81 / 85 ∧ splitEndpoint 14 = 463 / 486 ∧
    liftRatio 15 (5 / 18) = 275 / 288 ∧ splitEndpoint 15 = 503 / 528 := by
  norm_num [splitEndpoint, splitPadding, liftRatio]

/-- Loss of the cubic lift: a `rho` independent set lifts to `27/28 - (6/7 - rho)/4`. -/
theorem liftRatio_cubic_loss (rho : ℚ) :
    liftRatio 3 rho = 27 / 28 - (6 / 7 - rho) / 4 := by
  unfold liftRatio
  ring

/-- The degree-three split endpoint of a `4`-regular graph is `21/22`. -/
theorem splitEndpoint_four : splitEndpoint 4 = 21 / 22 := by
  norm_num [splitEndpoint, splitPadding, liftRatio]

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
