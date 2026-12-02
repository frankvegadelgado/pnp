-- Local signature of the mission child theorem `PNPMission.sat_np_complete`.
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Definitions.Def_PNPMission_Hypotheses
open PNP.Gadget PNP.Semantics
open PNPMission

theorem PNPMission.sat_np_complete :
    InNP SatLang ∧
      ∀ L : Set (List Bool), InNP L →
        ∃ f : List Bool → List Bool, PolyTimeComputable f ∧ ∀ x : List Bool, x ∈ L ↔ f x ∈ SatLang := by sorry
