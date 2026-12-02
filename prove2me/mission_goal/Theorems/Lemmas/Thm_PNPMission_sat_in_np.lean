/-
Part of `PNPMission.sat_np_complete`: satisfiability of CNF formulas is in NP. Proved in
`Theorems/Lemmas/SatAssembly.lean` from the first stage of the verifier
(`Theorems/Lemmas/SatStage1.lean`, proved in Lean) and the consistency checker
`PNPMission.consistency_checker` (`Theorems/Lemmas/Thm_PNPMission_consistency_checker.lean`).
A witness lists one value per literal occurrence of the formula, so its length is at most the
length of the formula encoding.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Theorems.Lemmas.SatAssembly
import Theorems.Lemmas.Thm_PNPMission_consistency_checker
open PNP.Gadget PNP.Semantics
open PNPMission

theorem PNPMission.sat_in_np : InNP SatLang :=
  PNPMission.Link.SatProof.sat_in_np_of_parts PNPMission.consistency_checker
