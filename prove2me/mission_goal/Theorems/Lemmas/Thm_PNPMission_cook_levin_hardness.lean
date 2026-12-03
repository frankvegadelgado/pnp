/-
Part of `PNPMission.sat_np_complete`: the Cook–Levin theorem (Cook 1971, Levin 1973).
Every language in NP reduces to satisfiability of CNF formulas by a polynomial-time map.
Proved in `Theorems/Lemmas/CLHard.lean` from the Cook–Levin results proved on Prove2Me for the
definitions `PvsNP`, with the two machines of `CLConv.lean` and `CLTrans.lean`.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Theorems.Lemmas.CLHard
open PNP.Gadget PNP.Semantics
open PNPMission

theorem PNPMission.cook_levin_hardness :
    ∀ L : Set (List Bool), InNP L →
      ∃ f : List Bool → List Bool, PolyTimeComputable f ∧ ∀ x : List Bool, x ∈ L ↔ f x ∈ SatLang :=
  PNPMission.Link.CLHard.cook_levin_hardness_proof
