module

public import Mathlib

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.Public

def cubicMMMApproxRatio : ℚ := 25 / 18

def bhzMatchingCompletenessFloor : ℚ := 229 / 250

def bhzThresholdCeiling : ℚ := 47699 / 50000

def cubicMMMApproxSlack : ℚ := 1 / 1000

theorem bhz_violation_gap_above_cubic_mmm :
    cubicMMMApproxRatio * (1 - bhzMatchingCompletenessFloor) <
      1 - bhzThresholdCeiling * bhzMatchingCompletenessFloor := by
  norm_num [cubicMMMApproxRatio, bhzMatchingCompletenessFloor,
    bhzThresholdCeiling]

theorem bhz_violation_gap_above_cubic_mmm_with_slack :
    (cubicMMMApproxRatio + cubicMMMApproxSlack) *
        (1 - bhzMatchingCompletenessFloor) <
      1 - bhzThresholdCeiling * bhzMatchingCompletenessFloor := by
  norm_num [cubicMMMApproxRatio, cubicMMMApproxSlack,
    bhzMatchingCompletenessFloor, bhzThresholdCeiling]

theorem mmm_yes_below_no_threshold
    (r c s scale K A : ℚ) (hscalePos : 0 < scale) (hK : 0 < K)
    (hgap : r * (1 - c) < 1 - s)
    (hA : A ≤ r * scale * (1 - c) * K) :
    A < scale * (1 - s) * K := by
  have hscale : 0 < scale * K := mul_pos hscalePos hK
  have := mul_lt_mul_of_pos_right hgap hscale
  nlinarith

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

end PNP.Public
