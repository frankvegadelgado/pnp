/-
Part of `PNPMission.sat_in_np` to be proved in Lean: a polynomial-time two-stack machine that
decides, on the encoding of a list of records `(v, b)`, whether records with the same variable
have the same value. It compares the variable of every record with the variables of all earlier
records, bit by bit.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Theorems.Lemmas.SatDefs
open PNPMission PNPMission.Link.Sat

theorem PNPMission.consistency_checker :
    ∃ chk : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding chk) ∧
        ∀ rs : List (ℕ × Bool), chk (recsBits rs) = true ↔ Consistent rs := by
  sorry
