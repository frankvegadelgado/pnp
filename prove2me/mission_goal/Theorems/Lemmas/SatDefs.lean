/-
The record encoding used by `PNPMission.sat_in_np`: a list of records `(v, b)` (a variable and a
value) is written as `natBits v` followed by `b`, record after record.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Instances
open PNPMission

namespace PNPMission.Link.Sat

/-- The bit encoding of a list of records. -/
def recsBits : List (ℕ × Bool) → List Bool
  | [] => []
  | r :: rs => natBits r.1 ++ r.2 :: recsBits rs

/-- Records with the same variable have the same value. -/
def Consistent (rs : List (ℕ × Bool)) : Prop :=
  ∀ r ∈ rs, ∀ r' ∈ rs, r.1 = r'.1 → r.2 = r'.2

theorem recsBits_append : ∀ a b : List (ℕ × Bool), recsBits (a ++ b) = recsBits a ++ recsBits b
  | [], b => rfl
  | r :: a, b => by
    show natBits r.1 ++ r.2 :: recsBits (a ++ b) = (natBits r.1 ++ r.2 :: recsBits a) ++ recsBits b
    rw [recsBits_append a b]
    simp only [List.append_assoc, List.cons_append]

end PNPMission.Link.Sat
