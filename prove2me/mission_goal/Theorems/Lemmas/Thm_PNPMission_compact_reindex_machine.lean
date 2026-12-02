/-
Part of `PNPMission.bhpz_algorithm` to be proved in Lean: a polynomial-time machine that renames
the variables of an encoded instance to their positions in the list of distinct variables, in
order of first occurrence (`PNPMission.BHPZ.compactInstance`).
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Definitions.Def_PNPMission_BHPZ
open PNP.Gadget PNP.Semantics
open PNPMission

theorem PNPMission.compact_reindex_machine :
    ∃ C : List Bool → List Bool, PolyTimeComputable C ∧
      ∀ (m : ℕ) (Φ : Fin m → Clause ℕ),
        C (instanceBits (List.ofFn Φ)) = instanceBits (List.ofFn (BHPZ.compactInstance Φ)) := by
  sorry
