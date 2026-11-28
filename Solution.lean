module

public import PNP

public section

namespace PNP.Public

def cubicMMMApproxRatio : ℚ := PNP.CitedResults.cubicMMMApproxRatio

def bhzMatchingCompletenessFloor : ℚ := PNP.CitedResults.bhzMatchingCompletenessFloor

def bhzThresholdCeiling : ℚ := PNP.CitedResults.bhzThresholdCeiling

def cubicMMMApproxSlack : ℚ := PNP.CitedResults.cubicMMMApproxSlack

theorem bhz_violation_gap_above_cubic_mmm :
    cubicMMMApproxRatio * (1 - bhzMatchingCompletenessFloor) <
      1 - bhzThresholdCeiling * bhzMatchingCompletenessFloor :=
  PNP.CitedResults.bhz_violation_gap_above_cubic_mmm

theorem bhz_violation_gap_above_cubic_mmm_with_slack :
    (cubicMMMApproxRatio + cubicMMMApproxSlack) *
        (1 - bhzMatchingCompletenessFloor) <
      1 - bhzThresholdCeiling * bhzMatchingCompletenessFloor :=
  PNP.CitedResults.bhz_violation_gap_above_cubic_mmm_with_slack

theorem mmm_yes_below_no_threshold
    (r c s scale K A : ℚ) (hscalePos : 0 < scale) (hK : 0 < K)
    (hgap : r * (1 - c) < 1 - s)
    (hA : A ≤ r * scale * (1 - c) * K) :
    A < scale * (1 - s) * K :=
  PNP.CitedResults.mmm_yes_below_no_threshold r c s scale K A hscalePos hK hgap hA

theorem bhz_mmm_yes_below_no_threshold_with_slack
    (scale K A : ℚ) (hscalePos : 0 < scale) (hK : 0 < K)
    (hA : A ≤ (cubicMMMApproxRatio + cubicMMMApproxSlack) * scale *
      (1 - bhzMatchingCompletenessFloor) * K) :
    A < scale * (1 - bhzThresholdCeiling * bhzMatchingCompletenessFloor) * K :=
  PNP.CitedResults.bhz_mmm_yes_below_no_threshold_with_slack scale K A hscalePos hK hA

end PNP.Public
