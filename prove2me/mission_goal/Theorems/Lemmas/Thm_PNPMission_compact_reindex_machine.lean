/-
Part of `PNPMission.bhpz_algorithm` to be proved in Lean: a polynomial-time machine that renames
every variable of an encoded instance to the position of its first occurrence in the list of the
variables of its clauses (`PNPMission.BHPZLink.compactInstance`).
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Theorems.Lemmas.Compaction
open PNP.Gadget PNP.Semantics
open PNPMission

theorem PNPMission.compact_reindex_machine :
    ∃ C : List Bool → List Bool, PolyTimeComputable C ∧
      ∀ (m : ℕ) (Φ : Fin m → Clause ℕ),
        C (instanceBits (List.ofFn Φ)) = instanceBits (List.ofFn (BHPZLink.compactInstance Φ)) := by
  sorry
