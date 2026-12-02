/-
The record encodings used by `PNPMission.sat_in_np`: a list of records `(v, b)` (a variable and a
value) is written as `natBits v` followed by `b`, record after record (`recsBits`). The consistency
checker reads records `(ds, b)` whose name `ds` is a list of bits, written as `true, d` for every
bit `d` of `ds`, then `false`, then `b` (`encName`, `encRaw`).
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

/-- A name (a list of bits): `true, d` for every bit `d`, then `false`. -/
def encName : List Bool → List Bool
  | [] => [false]
  | d :: ds => true :: d :: encName ds

/-- The bit encoding of a list of records with names. -/
def encRaw : List (List Bool × Bool) → List Bool
  | [] => []
  | r :: rs => encName r.1 ++ r.2 :: encRaw rs

/-- Records with the same name have the same value. -/
def ConsistentRaw (rs : List (List Bool × Bool)) : Prop :=
  ∀ r ∈ rs, ∀ r' ∈ rs, r.1 = r'.1 → r.2 = r'.2

end PNPMission.Link.Sat
