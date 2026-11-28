module

public import Mathlib

@[expose] public section

/-!
# Cubic minimum maximal matching and the BHZ violation gap

The main result of the paper is the implication

  UGC + the Brakensiek--Huang--Zwick hard distribution + cubic edge domination
  (minimum maximal matching) + violation-preserving realization ⟹ P = NP.

Lean proves the arithmetic of this implication.  The published results and the two
unproved hypotheses enter as follows.

* `cubicMMMApproxRatio`: the factor `25/18` of the algorithm of Cames van Batenburg for
  minimum maximal matching on connected cubic graphs [Electron. J. Combin. 29 (2022)].
* `bhzMatchingCompletenessFloor`: a conservative rational floor `229/250` below the
  numerical completeness of the BHZ matching distribution.  Its certification by interval
  evaluation is an explicit hypothesis of the paper and is not formalized.
* `bhzThresholdCeiling`: the upper endpoint `0.95398` of the BHZ threshold.

The Unique Games Conjecture, the BHZ hardness theorem, the cubic algorithm and the
violation-preserving cubic realization are not formalized.
-/

namespace PNP.CitedResults

/-- The asymptotic approximation factor for minimum maximal matching on connected cubic
graphs proved by Cames van Batenburg.  The cited algorithm has an additive `O(1/n)` term;
for every fixed positive loss this gives a `(25/18 + loss)` approximation by solving the
finitely many smaller graphs exactly. -/
def cubicMMMApproxRatio : ℚ := 25 / 18

/-- A conservative rational floor below the numerical SDP completeness
`c ≈ 0.9165449223` of the BHZ matching distribution.  Establishing this floor by certified
interval evaluation of the Gaussian formula is deliberately kept as an external premise. -/
def bhzMatchingCompletenessFloor : ℚ := 229 / 250

/-- The upper endpoint `0.95398` for the BHZ threshold. -/
def bhzThresholdCeiling : ℚ := 47699 / 50000

/-- A fixed rational loss above `25/18` which still fits inside the certified
complementary BHZ gap at the conservative endpoints.  The existence of a
polynomial approximation with this loss follows from the cited asymptotic
cubic algorithm; the algorithm itself remains an external reference. -/
def cubicMMMApproxSlack : ℚ := 1 / 1000

/-- At completeness `c ≥ 229/250` and soundness `s ≤ 0.95398 c`, the complementary
minimization gap is already strictly larger than `25/18`.  Written without division, this
is exactly the inequality needed by a cubic minimum-maximal-matching approximation. -/
theorem bhz_violation_gap_above_cubic_mmm :
    cubicMMMApproxRatio * (1 - bhzMatchingCompletenessFloor) <
      1 - bhzThresholdCeiling * bhzMatchingCompletenessFloor := by
  norm_num [cubicMMMApproxRatio, bhzMatchingCompletenessFloor,
    bhzThresholdCeiling]

/-- The explicit loss `1/1000` leaves strict room in the complementary gap.
This discharges the manuscript's choice of a rational `η > 0`. -/
theorem bhz_violation_gap_above_cubic_mmm_with_slack :
    (cubicMMMApproxRatio + cubicMMMApproxSlack) *
        (1 - bhzMatchingCompletenessFloor) <
      1 - bhzThresholdCeiling * bhzMatchingCompletenessFloor := by
  norm_num [cubicMMMApproxRatio, cubicMMMApproxSlack,
    bhzMatchingCompletenessFloor, bhzThresholdCeiling]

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

/-- The decision inequality specialized to the explicit BHZ endpoints and
the fixed approximation loss `1/1000`. -/
theorem bhz_mmm_yes_below_no_threshold_with_slack
    (scale K A : ℚ) (hscalePos : 0 < scale) (hK : 0 < K)
    (hA : A ≤ (cubicMMMApproxRatio + cubicMMMApproxSlack) * scale *
      (1 - bhzMatchingCompletenessFloor) * K) :
    A < scale * (1 - bhzThresholdCeiling * bhzMatchingCompletenessFloor) * K :=
  mmm_yes_below_no_threshold
    (cubicMMMApproxRatio + cubicMMMApproxSlack)
    bhzMatchingCompletenessFloor
    (bhzThresholdCeiling * bhzMatchingCompletenessFloor)
    scale K A hscalePos hK bhz_violation_gap_above_cubic_mmm_with_slack hA

end PNP.CitedResults
