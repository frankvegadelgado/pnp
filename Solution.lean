module

public import PNP

public section

namespace PNP.Public

theorem gap_separation (α A B : ℚ) (hA : 0 ≤ A) (hα : α ≤ 1) (hB : 0 < B)
    (h : A * (1 - α) < B * (α - 1 / 2)) :
    ∃ ε : ℚ, 0 < ε ∧ A + B * (1 / 2 + ε) < α * (A + B * (1 - ε)) :=
  PNP.Gadget.gap_separation α A B hA hα hB h

theorem gap_necessary (α A B ε : ℚ) (hα : 0 ≤ α) (hB : 0 < B) (hε : 0 ≤ ε)
    (h : B * (α - 1 / 2) ≤ A * (1 - α)) :
    α * (A + B * (1 - ε)) ≤ A + B * (1 / 2 + ε) :=
  PNP.Gadget.gap_necessary α A B ε hα hB hε h

theorem threshold_value :
    (98 : ℚ) / 10 < (95397 / 100000 - 1 / 2) / (1 - 95397 / 100000) ∧
    (95397 / 100000 - 1 / 2) / (1 - 95397 / 100000) < 99 / 10 :=
  PNP.Gadget.threshold_value

theorem gadget_misses :
    ¬ ((21 : ℚ) * (1 - 95397 / 100000) < 1 * (95397 / 100000 - 1 / 2)) :=
  PNP.Gadget.gadget_misses

theorem computed_bounds_above_threshold :
    (95397 / 100000 - 1 / 2) / (1 - 95397 / 100000) < (9903148 : ℚ) / 1000000 ∧
    (95397 / 100000 - 1 / 2) / (1 - 95397 / 100000) < (9906206 : ℚ) / 1000000 :=
  PNP.Gadget.computed_bounds_above_threshold

end PNP.Public
