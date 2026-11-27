module

public import Mathlib
public import PNP.BoundedDegree

@[expose] public section

/-!
# Published results used as explicit hypotheses, and the final implication

The main result of the paper is the implication

  UGC + the Brakensiek--Huang--Zwick threshold + the Berman--Fujito algorithm ⟹ P = NP

for reductions realizing the weighted hard gap inside the graph-Horn family `{F_H}` with a
sufficiently small additive overhead.  Lean proves all arithmetic of this implication.  The
published results enter as follows.

* `BFGuarantee`: the Berman--Fujito independent-set guarantee on graphs of maximum degree
  `D` [Berman and Fujito, Theory Comput. Syst. 32 (1999)]: for every `ε > 0` a
  polynomial-time algorithm returns an independent set of size `found` with
  `α ≤ ((D + 3)/5 + ε) · found`.  Lean states only the inequality; the algorithm and its
  running time are in the reference.
* `graphHornUGCThreshold`: the decimal constant `γ* ≈ 0.95397990` of Brakensiek, Huang and
  Zwick for `MAX CSP({x ∨ y, ¬x})`, the language obtained from `F_H` by complementing every
  variable.  The Unique Games Conjecture and the hardness theorem are not formalized.
-/

namespace PNP.CitedResults

open PNP.IndependentSet PNP.BoundedDegree

/-- The BHZ threshold for the complemented graph-Horn predicate language `{x ∨ y, ¬x}`. -/
def graphHornUGCThreshold : ℚ := 95397990 / 100000000

/-- The cubic `6/7` independent-set lift lies strictly above `γ*`. -/
theorem cubic_lift_above_graph_horn_threshold :
    graphHornUGCThreshold < liftRatio 3 (6 / 7) := by
  norm_num [graphHornUGCThreshold, liftRatio]

/-- The degree-three split endpoint of a `4`-regular graph lies strictly above `γ*`. -/
theorem split_four_above_graph_horn_threshold :
    graphHornUGCThreshold < splitEndpoint 4 := by
  norm_num [graphHornUGCThreshold, splitEndpoint, splitPadding, liftRatio]

/-- From original degree five onward, the split endpoint is below `γ*`. -/
theorem split_endpoint_below_graph_horn_threshold (d : ℚ) (hd : 5 ≤ d) :
    splitEndpoint d < graphHornUGCThreshold := by
  rw [splitEndpoint_eq d (by linarith)]
  unfold graphHornUGCThreshold
  have hden : (0 : ℚ) < 42 * d - 102 := by linarith
  rw [div_lt_div_iff₀ hden (by norm_num)]
  linarith

/-- The direct Berman--Fujito regular endpoint `L_d` exceeds `γ*` from degree fifteen. -/
theorem regular_lift_above_graph_horn_threshold (d : ℚ) (hd : 15 ≤ d) :
    graphHornUGCThreshold < liftRatio d (5 / (d + 3)) := by
  have hd0 : 0 ≤ d := by linarith
  rw [liftRatio_bf d hd0]
  unfold graphHornUGCThreshold
  have hden : (0 : ℚ) < (d + 1) * (d + 3) := by positivity
  rw [div_lt_div_iff₀ (by norm_num) hden]
  have hfactor : 0 ≤ 4602010 * (d + 15) - 81591960 := by linarith
  have hprod : 0 ≤ (d - 15) * (4602010 * (d + 15) - 81591960) :=
    mul_nonneg (by linarith) hfactor
  nlinarith

/-- For degrees four through fourteen, `L_d` is below `γ*`. -/
theorem regular_lift_below_graph_horn_threshold (d : ℚ) (hd : 4 ≤ d)
    (hd' : d ≤ 14) :
    liftRatio d (5 / (d + 3)) < graphHornUGCThreshold := by
  have hd0 : 0 ≤ d := by linarith
  rw [liftRatio_bf d hd0]
  unfold graphHornUGCThreshold
  have hden : (0 : ℚ) < (d + 1) * (d + 3) := by positivity
  rw [div_lt_div_iff₀ hden (by norm_num)]
  have hprod : (d - 4) * (d - 14) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  nlinarith

/-! ### Bounded-occurrence barrier -/

/-- For occurrence `d = Δ + 1` large enough, the direct Berman--Fujito endpoint `L_Δ` on
`Δ`-regular graphs lies strictly above `γ* + C/d²`, the best a bounded-occurrence
hardness threshold can be. -/
theorem regular_lift_above_occurrence_barrier (Δ C : ℚ) (hΔ : 44 ≤ Δ) (_hC : 0 ≤ C)
    (hCd : 2 * C ≤ (1 - graphHornUGCThreshold) * (Δ + 1) ^ 2) :
    graphHornUGCThreshold + C / (Δ + 1) ^ 2 < liftRatio Δ (5 / (Δ + 3)) := by
  have hΔ0 : 0 ≤ Δ := by linarith
  have hd : (0 : ℚ) < Δ + 1 := by linarith
  have hd2 : (0 : ℚ) < (Δ + 1) ^ 2 := by positivity
  rw [liftRatio_bf Δ hΔ0]
  have hκ : (1 - graphHornUGCThreshold) = 4602010 / 100000000 := by
    unfold graphHornUGCThreshold; norm_num
  have h1 : Δ / (Δ + 1) < (Δ ^ 2 + 3 * Δ + 5) / ((Δ + 1) * (Δ + 3)) := by
    rw [div_lt_div_iff₀ hd (by positivity)]
    nlinarith
  have h2 : C / (Δ + 1) ^ 2 ≤ (1 - graphHornUGCThreshold) / 2 := by
    rw [div_le_iff₀ hd2]
    nlinarith
  have h3 : 1 / (Δ + 1) ≤ (1 - graphHornUGCThreshold) / 2 := by
    rw [div_le_iff₀ hd, hκ]
    nlinarith
  have h4 : Δ / (Δ + 1) = 1 - 1 / (Δ + 1) := by
    field_simp; ring
  linarith

/-- The structural floor `Δ/(Δ+1)` for a common-baseline affine realization is
strictly above every target `γ* + C/(Δ+1)²` allowed by the occurrence theorem. -/
theorem affine_barrier_above_occurrence_target (Δ C : ℚ) (hΔ : 44 ≤ Δ) (_hC : 0 ≤ C)
    (hCd : 2 * C ≤ (1 - graphHornUGCThreshold) * (Δ + 1) ^ 2) :
    graphHornUGCThreshold + C / (Δ + 1) ^ 2 < Δ / (Δ + 1) := by
  have hd : (0 : ℚ) < Δ + 1 := by linarith
  have hd2 : (0 : ℚ) < (Δ + 1) ^ 2 := by positivity
  have hC : C / (Δ + 1) ^ 2 ≤ (1 - graphHornUGCThreshold) / 2 := by
    rw [div_le_iff₀ hd2]
    calc
      C ≤ ((1 - graphHornUGCThreshold) * (Δ + 1) ^ 2) / 2 := by linarith
      _ = ((1 - graphHornUGCThreshold) / 2) * (Δ + 1) ^ 2 := by ring
  have hbase : (1 + graphHornUGCThreshold) / 2 < (44 : ℚ) / 45 := by
    norm_num [graphHornUGCThreshold]
  have hmono : (44 : ℚ) / 45 ≤ Δ / (Δ + 1) := by
    rw [div_le_div_iff₀ (by norm_num) hd]
    linarith
  linarith

/-- Even when the edge baseline may vary between instances, the smallest possible ratio
between a low-independence-density and a high-independence-density image at one baseline
is still strictly above the occurrence target. -/
theorem variable_baseline_barrier_above_occurrence_target (Δ C : ℚ)
    (hΔ : 44 ≤ Δ) (hC : 0 ≤ C)
    (hCd : 2 * C ≤ (1 - graphHornUGCThreshold) * (Δ + 1) ^ 2) :
    graphHornUGCThreshold + C / (Δ + 1) ^ 2 <
      (Δ / 2 + 1 / (Δ + 1)) / (Δ / 2 + 1 / 2) := by
  have h := affine_barrier_above_occurrence_target Δ C hΔ hC hCd
  have hd : (0 : ℚ) < Δ + 1 := by linarith
  have heq :
      (Δ / 2 + 1 / (Δ + 1)) / (Δ / 2 + 1 / 2) =
        Δ / (Δ + 1) + 2 / (Δ + 1) ^ 2 := by
    field_simp
  rw [heq]
  have hpos : (0 : ℚ) < 2 / (Δ + 1) ^ 2 := by positivity
  linarith

/-- Exact arithmetic for the two `K₄₅` templates: unit edge weights give optimum
density `991/1035`, edge weight three gives `2971/3015`, and their ratio is below
the maximal allowed occurrence target `(1 + γ*)/2`. -/
theorem clique45_template_gap :
    ((991 : ℚ) / 1035) / ((2971 : ℚ) / 3015) <
      (1 + graphHornUGCThreshold) / 2 := by
  norm_num [graphHornUGCThreshold]

/-! ### The violation-gap route through cubic minimum maximal matching -/

/-- The asymptotic approximation factor for minimum maximal matching on connected cubic
graphs proved by Cames van Batenburg.  The cited algorithm has an additive `O(1/n)` term;
for every fixed positive loss this gives a `(25/18 + loss)` approximation by solving the
finitely many smaller graphs exactly. -/
def cubicMMMApproxRatio : ℚ := 25 / 18

/-- A conservative rational floor below the numerical SDP completeness
`c ≈ 0.9165449223` of the BHZ matching distribution.  Establishing this floor by certified
interval evaluation of the Gaussian formula is deliberately kept as an external premise. -/
def bhzMatchingCompletenessFloor : ℚ := 229 / 250

/-- The proved upper endpoint `0.95398` for the BHZ threshold. -/
def graphHornUGCThresholdCeiling : ℚ := 47699 / 50000

/-- At completeness `c ≥ 229/250` and soundness `s ≤ 0.95398 c`, the complementary
minimization gap is already strictly larger than `25/18`.  Written without division, this
is exactly the inequality needed by a cubic minimum-maximal-matching approximation. -/
theorem bhz_violation_gap_above_cubic_mmm :
    cubicMMMApproxRatio * (1 - bhzMatchingCompletenessFloor) <
      1 - graphHornUGCThresholdCeiling * bhzMatchingCompletenessFloor := by
  norm_num [cubicMMMApproxRatio, bhzMatchingCompletenessFloor,
    graphHornUGCThresholdCeiling]

/-- Arithmetic decision lemma for a zero-offset violation-preserving realization.  In a
yes instance the approximation output `A` is at most `r λ (1-c)K`; if this lies below the
no-instance floor `λ(1-s)K`, comparing with that floor decides the promise. -/
theorem mmm_yes_below_no_threshold
    (r c s scale K A : ℚ) (hscalePos : 0 < scale) (hK : 0 < K)
    (hgap : r * (1 - c) < 1 - s)
    (hA : A ≤ r * scale * (1 - c) * K) :
    A < scale * (1 - s) * K := by
  have hscale : 0 < scale * K := mul_pos hscalePos hK
  have := mul_lt_mul_of_pos_right hgap hscale
  nlinarith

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

/-! ### Zero-overhead simple-graph realization -/

/-- Arithmetic core of the final implication.  `M0` is the efficiently computable additive
offset, `W` the decoded weight, and `hs`, `hM`, `hW` are the soundness bound, the offset bound
and the decoding guarantee of an `r`-approximate solution of `F_H`. -/
theorem zero_overhead_decision
    (r γ ε β c K M0 s W : ℚ) (hr : r < 1) (hc : 0 < c) (hK : 0 < K)
    (hmargin : γ + ε + (1 - r) * β < r)
    (hs : s ≤ (γ + ε) * c) (hM : M0 ≤ β * c * K)
    (hW : r * (M0 + c * K) - M0 ≤ W) :
    s * K < W := by
  have hcK : 0 < c * K := mul_pos hc hK
  have h1 : (1 - r) * M0 ≤ (1 - r) * (β * c * K) :=
    mul_le_mul_of_nonneg_left hM (by linarith)
  have h2 : s * K ≤ (γ + ε) * c * K :=
    mul_le_mul_of_nonneg_right hs hK.le
  have h3 : (γ + ε + (1 - r) * β) * (c * K) < r * (c * K) :=
    mul_lt_mul_of_pos_right hmargin hcK
  nlinarith

/-- Overhead budget in the cubic case: `(r-γ)/(1-r) = 27 - 28γ`. -/
theorem cubic_overhead_budget (γ : ℚ) :
    (27 / 28 - γ) / (1 - 27 / 28) = 27 - 28 * γ := by
  ring

/-- Overhead budget in the degree-four split case: `(r-γ)/(1-r) = 21 - 22γ`. -/
theorem split_overhead_budget (γ : ℚ) :
    (21 / 22 - γ) / (1 - 21 / 22) = 21 - 22 * γ := by
  ring

/-- Numerical cubic budget at the Brakensiek--Huang--Zwick threshold. -/
theorem cubic_overhead_budget_value :
    (288562 : ℚ) / 1000000 < 27 - 28 * graphHornUGCThreshold := by
  unfold graphHornUGCThreshold; norm_num

/-- Numerical split budget at the Brakensiek--Huang--Zwick threshold. -/
theorem split_overhead_budget_value :
    (12442 : ℚ) / 1000000 < 21 - 22 * graphHornUGCThreshold := by
  unfold graphHornUGCThreshold; norm_num

/-- A budget `β` below `(r-γ)/(1-r)` leaves room for a loss `δ > 0` both in the
approximation ratio (`r - δ`, the Berman--Fujito `ε`-loss) and in the gap (`ε = δ`). -/
theorem margin_room (r γ β : ℚ) (hr : r < 1) (hβ0 : 0 ≤ β)
    (hβ : β < (r - γ) / (1 - r)) :
    ∃ δ : ℚ, 0 < δ ∧ γ + δ + (1 - (r - δ)) * β < r - δ := by
  have h1 : 0 < 1 - r := by linarith
  have hM : 0 < r - γ - (1 - r) * β := by
    have := (lt_div_iff₀ h1).mp hβ
    linarith
  refine ⟨(r - γ - (1 - r) * β) / (3 + β), by positivity, ?_⟩
  set t := (r - γ - (1 - r) * β) / (3 + β) with ht
  have htβ : t * (3 + β) = r - γ - (1 - r) * β := by
    rw [ht]; exact div_mul_cancel₀ _ (by positivity)
  have htpos : 0 < t := by positivity
  nlinarith

end PNP.CitedResults
