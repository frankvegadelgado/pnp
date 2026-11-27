module

public import Mathlib
public import PNP.BoundedDegree

@[expose] public section

/-!
# Published results used as explicit hypotheses

Some steps of the paper rest on published theorems whose proofs are not formalized here.
This module states exactly what the paper uses from them, as hypotheses with references,
and proves everything that follows from them.

* `BFGuarantee`: the Berman--Fujito independent-set guarantee on graphs of maximum degree
  `D` [Berman and Fujito, Theory Comput. Syst. 32 (1999)]: for every `ε > 0` a
  polynomial-time algorithm returns an independent set of size `found` with
  `α ≤ ((D + 3)/5 + ε) · found`.  Lean states only the inequality; the algorithm and its
  running time are in the reference.
* `GhoshHornRatio`: the ratio interface used from Ghosh's bounded-occurrence
  MAX-`{1,2}`-HORN-SAT theorem: for an absolute constant `c > 0`, occurrence
  degree at most `d` admits ratio `α_H + c/d²`.
* `StankovicTransferredRatio`: the additive-loss interface for a
  Stanković-style regularization.  The cited construction and its running time
  are not formalized; Lean checks the exact loss needed to preserve Ghosh's gain.

The Caro--Wei bound, the APX-completeness of cubic Maximum Independent Set, and the
hardness threshold `0.94615981` of unrestricted weighted MAX-`{1,2}`-HORN-SAT under the
Unique Games Conjecture (Brakensiek--Huang--Zwick) are not used as hypotheses by any Lean
statement; the threshold enters only as the decimal constant in the numerical comparisons of
`PNP.IndependentSet` and `PNP.BoundedDegree`.
-/

namespace PNP.CitedResults

open PNP.IndependentSet PNP.BoundedDegree

/-- The unrestricted weighted MAX-`{1,2}`-HORN-SAT UGC threshold used in the paper. -/
def hornUGCThreshold : ℚ := 94615981 / 100000000

/-- The tighter BHZ threshold for the complemented graph-Horn predicate language
`{x ∨ y, ¬x}`.  Complementing all variables turns `F_H` into exactly this
language. -/
def graphHornUGCThreshold : ℚ := 95397990 / 100000000

/-- The cubic `6/7` independent-set lift crosses the UGC threshold of the exact
complemented graph-Horn predicate language. -/
theorem cubic_lift_above_graph_horn_threshold :
    graphHornUGCThreshold < liftRatio 3 (6 / 7) := by
  norm_num [graphHornUGCThreshold, liftRatio]

/-- The degree-four split endpoint still crosses the tighter graph-Horn
threshold. -/
theorem split_four_above_graph_horn_threshold :
    graphHornUGCThreshold < splitEndpoint 4 := by
  norm_num [graphHornUGCThreshold, splitEndpoint, splitPadding, liftRatio]

/-- From original degree five onward, the present split endpoint is below the
tighter threshold for `{x ∨ y, ¬x}`.  Thus the general-Horn comparison alone
cannot discharge the direct graph-Horn UGC reduction. -/
theorem split_endpoint_below_graph_horn_threshold (d : ℚ) (hd : 5 ≤ d) :
    splitEndpoint d < graphHornUGCThreshold := by
  rw [splitEndpoint_eq d (by linarith)]
  unfold graphHornUGCThreshold
  have hden : (0 : ℚ) < 42 * d - 102 := by linarith
  rw [div_lt_div_iff₀ hden (by norm_num)]
  linarith

/-- The direct Berman--Fujito regular endpoint crosses the tighter graph-Horn
threshold from degree fifteen onward. -/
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

/-- For the integer degrees four through fourteen, the direct regular endpoint
is still below the tighter graph-Horn threshold. -/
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

/-- Completeness value of the unweighted conflict-graph bridge after `K`-fold
weight simulation with additive loss `eta`. -/
def conflictBridgeCompleteness (m K c eta : ℚ) : ℚ := m + K * (c - eta)

/-- Soundness value of the unweighted conflict-graph bridge after `K`-fold
weight simulation with additive loss `eta`. -/
def conflictBridgeSoundness (m K s eta : ℚ) : ℚ := m + K * (s + eta)

/-- Exact arithmetic trigger used by the conflict-graph UGC bridge: a target
ratio crosses the transferred gap precisely when its guaranteed completeness
value is strictly larger than the soundness value. -/
theorem conflict_bridge_trigger_iff (m K c s eta r : ℚ)
    (hpos : 0 < conflictBridgeCompleteness m K c eta) :
    conflictBridgeSoundness m K s eta /
          conflictBridgeCompleteness m K c eta < r ↔
      conflictBridgeSoundness m K s eta <
          r * conflictBridgeCompleteness m K c eta := by
  exact div_lt_iff₀ hpos

/-- The sharper cubic graph-Horn endpoint lies strictly above the numerical UGC threshold. -/
theorem cubic_lift_above_ugc_threshold :
    hornUGCThreshold < liftRatio 3 (6 / 7) := by
  norm_num [hornUGCThreshold, liftRatio]

/-- Every Berman--Fujito regular endpoint of degree at least eleven lies strictly above the
numerical UGC threshold. This is the checked quantitative side of the proposed UGC bridge;
applying the unrestricted hardness theorem to the graph-generated image remains a separate
reduction obligation. -/
theorem regular_lift_above_ugc_threshold (d : ℚ) (hd : 11 ≤ d) :
    hornUGCThreshold < liftRatio d (5 / (d + 3)) := by
  simpa [hornUGCThreshold] using bf_endpoint_above_horn_threshold d hd

/-- The degree-three vertex-splitting endpoint crosses the numerical UGC
threshold for every original regular degree at least four. -/
theorem split_endpoint_above_ugc_threshold (d : ℚ) (hd : 4 ≤ d) :
    hornUGCThreshold < splitEndpoint d := by
  simpa [hornUGCThreshold] using splitEndpoint_above_horn_threshold d hd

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

/-- `d`-regular case at `ε = 0`: `m ≥ d α` and the cited guarantee give the value
`(d² + 3d + 5)/((d + 1)(d + 3))`. -/
theorem bf_regular_endpoint (d m alpha found : ℚ) (hd : 2 ≤ d)
    (hpadding : d * alpha ≤ m) (hbf : BFGuarantee d 0 alpha found) :
    (d ^ 2 + 3 * d + 5) / ((d + 1) * (d + 3)) * (m + alpha) ≤ m + found := by
  have hd0 : 0 ≤ d := by linarith
  have h := bf_end_to_end d d 0 m alpha found hd0 hd (le_refl _) hpadding hbf
  simpa [liftRatio_bf d hd0] using h

/-- End-to-end quantitative certificate above the UGC threshold for regular degree at least
eleven. The theorem deliberately assumes only the cited approximation inequality and padding;
it does not assert that unrestricted UGC hardness already holds on the restricted image. -/
theorem bf_regular_value_above_ugc_threshold (d m alpha found : ℚ) (hd : 11 ≤ d)
    (hm : 0 ≤ m) (halpha : 0 ≤ alpha) (hpadding : d * alpha ≤ m)
    (hbf : BFGuarantee d 0 alpha found) :
    hornUGCThreshold * (m + alpha) ≤ m + found := by
  have hd2 : 2 ≤ d := by linarith
  have hendpoint := bf_regular_endpoint d m alpha found hd2 hpadding hbf
  have hratio : hornUGCThreshold ≤ (d ^ 2 + 3 * d + 5) / ((d + 1) * (d + 3)) := by
    have hd0 : 0 ≤ d := by linarith
    rw [← liftRatio_bf d hd0]
    exact (regular_lift_above_ugc_threshold d hd).le
  calc
    hornUGCThreshold * (m + alpha) ≤
        ((d ^ 2 + 3 * d + 5) / ((d + 1) * (d + 3))) * (m + alpha) :=
      mul_le_mul_of_nonneg_right hratio (add_nonneg hm halpha)
    _ ≤ m + found := hendpoint

/-- End-to-end value certificate for the degree-three split image.  The
combinatorial splitting theorem supplies `splitPadding d * alpha ≤ m`; the
degree-at-most-three Berman--Fujito premise supplies the `5/6` endpoint. -/
theorem split_value_above_ugc_threshold (d m alpha found : ℚ) (hd : 4 ≤ d)
    (hm : 0 ≤ m) (halpha : 0 ≤ alpha)
    (hpadding : splitPadding d * alpha ≤ m)
    (hbf : BFGuarantee 3 0 alpha found) :
    hornUGCThreshold * (m + alpha) ≤ m + found := by
  have hden : (0 : ℚ) < 2 * d - 5 := by linarith
  have hc : 0 ≤ splitPadding d := by
    unfold splitPadding
    exact div_nonneg (by linarith) hden.le
  have hend : splitEndpoint d * (m + alpha) ≤ m + found := by
    have h := bf_end_to_end (splitPadding d) 3 0 m alpha found hc
      (by norm_num) (by norm_num) hpadding hbf
    norm_num at h
    simpa [splitEndpoint] using h
  have hratio : hornUGCThreshold ≤ splitEndpoint d :=
    (split_endpoint_above_ugc_threshold d hd).le
  calc
    hornUGCThreshold * (m + alpha) ≤ splitEndpoint d * (m + alpha) :=
      mul_le_mul_of_nonneg_right hratio (add_nonneg hm halpha)
    _ ≤ m + found := hend

/-- Fixed graph-Horn baseline after splitting a `d`-regular `n`-vertex graph:
the split-image edge count plus the additive independence-number shift. -/
def splitGapBaseline (d n : ℚ) : ℚ :=
  ((7 * d - 18) * n) / 2

/-- Completeness value of a regular independent-set gap after splitting and
the graph-Horn lift. -/
def splitGapCompleteness (d n C : ℚ) : ℚ :=
  splitGapBaseline d n + C

/-- Soundness value of a regular independent-set gap after splitting and the
graph-Horn lift. -/
def splitGapSoundness (d n T : ℚ) : ℚ :=
  splitGapBaseline d n + T

/-- The split gap margin separates into the original completeness/soundness
term and the exact loss caused by the fixed additive baseline. -/
theorem split_gap_margin_eq (d n C T : ℚ) :
    splitEndpoint d * splitGapCompleteness d n C - splitGapSoundness d n T =
      splitEndpoint d * C - T -
        (1 - splitEndpoint d) * splitGapBaseline d n := by
  unfold splitGapCompleteness splitGapSoundness
  ring

/-- Exact arithmetic condition under which the split endpoint distinguishes
the transferred regular completeness/soundness gap. -/
theorem split_gap_crossing_iff (d n C T : ℚ) :
    splitGapSoundness d n T < splitEndpoint d * splitGapCompleteness d n C ↔
      0 < splitEndpoint d * C - T -
        (1 - splitEndpoint d) * splitGapBaseline d n := by
  constructor
  · intro h
    have hmargin :
        0 < splitEndpoint d * splitGapCompleteness d n C -
          splitGapSoundness d n T := sub_pos.mpr h
    rw [split_gap_margin_eq] at hmargin
    exact hmargin
  · intro h
    have hmargin :
        0 < splitEndpoint d * splitGapCompleteness d n C -
          splitGapSoundness d n T := by
      rw [split_gap_margin_eq]
      exact h
    exact sub_pos.mp hmargin

/-- Cited-ratio interface for Ghosh's bounded-occurrence Horn theorem.  Here
`regularRatio` is the ratio obtained at occurrence degree at most `d`, and `c`
is the positive absolute constant supplied by the cited theorem. -/
def GhoshHornRatio (d c regularRatio : ℚ) : Prop :=
  regularRatio = hornUGCThreshold + c / d ^ 2

/-- Additive-loss interface for transferring a bounded-occurrence guarantee
back to the source instance.  A Stanković-style regularization theorem must
supply this inequality together with its algorithmic and instance-level
conditions. -/
def StankovicTransferredRatio
    (regularRatio delta sourceRatio : ℚ) : Prop :=
  regularRatio - delta ≤ sourceRatio

/-- The precise quantitative crossing condition: if regularization loses less
than the inverse-square gain in Ghosh's cited bounded-occurrence ratio, then
the transferred source ratio is strictly above the BHZ Horn threshold. -/
theorem bounded_occurrence_transfer_crosses_ugc_threshold
    (d c delta regularRatio sourceRatio : ℚ)
    (hghosh : GhoshHornRatio d c regularRatio)
    (htransfer : StankovicTransferredRatio regularRatio delta sourceRatio)
    (hloss : delta < c / d ^ 2) :
    hornUGCThreshold < sourceRatio := by
  unfold GhoshHornRatio at hghosh
  unfold StankovicTransferredRatio at htransfer
  rw [hghosh] at htransfer
  linarith

/-! ### Zero-overhead simple-graph realization -/

/-- Arithmetic core of the zero-overhead realization theorem.  `M0` is the
efficiently computable additive offset, `W` the decoded weight, and the
hypotheses `hs`, `hM`, `hW` are the soundness bound, the offset bound and the
decoding guarantee of an `r`-approximate solution. -/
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

/-- A positive overhead budget `β` below the cubic budget leaves room for some
`ε > 0` in `zero_overhead_decision`. -/
theorem overhead_room (r γ β : ℚ) (hr : r < 1) (hβ : β < (r - γ) / (1 - r)) :
    0 < (r - γ - (1 - r) * β) / 2 := by
  have h1 : 0 < 1 - r := by linarith
  have := (lt_div_iff₀ h1).mp hβ
  linarith

end PNP.CitedResults
