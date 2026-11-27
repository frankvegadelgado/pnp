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
    simpa [splitEndpoint] using h
  have hratio : hornUGCThreshold ≤ splitEndpoint d :=
    (split_endpoint_above_ugc_threshold d hd).le
  calc
    hornUGCThreshold * (m + alpha) ≤ splitEndpoint d * (m + alpha) :=
      mul_le_mul_of_nonneg_right hratio (add_nonneg hm halpha)
    _ ≤ m + found := hend

end PNP.CitedResults
