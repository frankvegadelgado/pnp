/-
Cited part of `PNPMission.sat_np_complete`: the Cook–Levin theorem (Cook 1971, Levin 1973).
Every language in NP reduces to satisfiability of CNF formulas by a polynomial-time map.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
open PNP.Gadget PNP.Semantics
open PNPMission

theorem PNPMission.cook_levin_hardness :
    ∀ L : Set (List Bool), InNP L →
      ∃ f : List Bool → List Bool, PolyTimeComputable f ∧ ∀ x : List Bool, x ∈ L ↔ f x ∈ SatLang := by
  sorry
