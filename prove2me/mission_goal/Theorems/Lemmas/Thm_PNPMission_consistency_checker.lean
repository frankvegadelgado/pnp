/-
Part of `PNPMission.sat_in_np`, proved in Lean (`Theorems/Lemmas/Checker.lean`): a
polynomial-time two-stack machine that decides, on the encoding `encRaw rs` of a list of records
`(ds, b)` (a name `ds`, a list of bits, and a value `b`), whether records with the same name have
the same value. It compares the name of every record with the names of all later records, bit by
bit.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Theorems.Lemmas.SatDefs
import Theorems.Lemmas.Checker
open PNPMission PNPMission.Link.Sat

theorem PNPMission.consistency_checker :
    ∃ chk : List (List Bool × Bool) → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encRaw boolEncoding chk) ∧
        ∀ rs : List (List Bool × Bool), chk rs = true ↔ ConsistentRaw rs :=
  ⟨PNPMission.Link.Checker.chkF, PNPMission.Link.Checker.computable,
    PNPMission.Link.Checker.chk_spec⟩
