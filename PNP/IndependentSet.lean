module

public import Mathlib

@[expose] public section

/-!
# Maximum independent set to graph-Horn MAX-{1,2}-SAT

For a graph with `m` edges, give every vertex a positive unit clause and every
edge `uv` the Horn clause `¬x_u ∨ ¬x_v`.  If a selected set has `internal`
internal edges, its value is `selected + (m - internal)`.  Deleting endpoints
of internal edges repairs it to an independent set.
-/

namespace PNP.IndependentSet

/-- Clause value of the graph-Horn assignment, expressed by its selected
vertices and internal edges. -/
def hornValue (m selected internal : ℕ) : ℕ :=
  selected + (m - internal)

/-- Arithmetic core of the repair: if at most `internal` selected vertices
must be deleted, the repaired independent set accounts for every clause above
the fixed edge padding `m`. -/
theorem hornValue_le_padding_add_repaired (m selected internal repaired : ℕ)
    (hinternal : internal ≤ m)
    (hrepair : selected ≤ repaired + internal) :
    hornValue m selected internal ≤ m + repaired := by
  unfold hornValue
  omega

/-- Ratio guaranteed on the independent-set origin when the Horn instance has
padding-to-optimum ratio `q = m / α`. -/
def decodedRatio (q rho : ℚ) : ℚ :=
  rho - q * (1 - rho)

/-- Horn approximation ratio required for the decoded independent set to
exceed `tau`. -/
def requiredRatio (q tau : ℚ) : ℚ :=
  1 - (1 - tau) / (q + 1)

/-- Cross-multiplied Caro--Wei padding control.  If `d` bounds the average
degree in the form `2m ≤ dn`, and the Caro--Wei lower bound is recorded as
`n ≤ (d+1)α`, then `m/α ≤ d(d+1)/2` after division by the positive
quantities.  The division-free form is convenient for exact verification. -/
theorem caro_wei_padding_bound (d n m alpha : ℕ)
    (hedges : 2 * m ≤ d * n)
    (hcaro : n ≤ (d + 1) * alpha) :
    2 * m ≤ d * (d + 1) * alpha := by
  calc
    2 * m ≤ d * n := hedges
    _ ≤ d * ((d + 1) * alpha) := Nat.mul_le_mul_left d hcaro
    _ = d * (d + 1) * alpha := by simp [Nat.mul_assoc]

/-- Exact reverse threshold for the graph-Horn affine objective `m + α`. -/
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

/-- With the cubic bound `m / α ≤ 6`, the worst required Horn ratio has
denominator seven. -/
theorem cubic_required_eq (tau : ℚ) :
    requiredRatio 6 tau = 1 - (1 - tau) / 7 := by
  norm_num [requiredRatio]

/-- A `6/7` independent set on a cubic graph lifts to a `27/28` approximation
of the graph-Horn formula whenever `m ≥ 3α`, as holds because `α ≤ n/2` and
`m = 3n/2`. -/
theorem cubic_ratio_27_28 (m alpha found : ℕ)
    (hpadding : 3 * alpha ≤ m)
    (hmis : 6 * alpha ≤ 7 * found) :
    27 * (m + alpha) ≤ 28 * (m + found) := by
  omega

/-- Exact numerical comparison with the unrestricted weighted Horn UGC
threshold quoted in the manuscript.  This arithmetic statement does not place
the restricted graph-Horn class under that hardness theorem. -/
theorem ratio_27_28_above_horn_threshold :
    (94615981 : ℚ) / 100000000 < 27 / 28 := by
  norm_num

end PNP.IndependentSet
