import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat
theorem PNPMission.sat_gadget_value : ∀ x y z sa sb : Bool,
    (∀ a b : Bool,
      (x || ((!y) ^^ (a ^^ sa))).toNat + (y || ((a ^^ sa) ^^ (b ^^ sb))).toNat +
        (z || ((!y) ^^ (b ^^ sb))).toNat ≤ (if (x || y || z) = true then 3 else 2)) ∧
    ∃ a b : Bool,
      (x || ((!y) ^^ (a ^^ sa))).toNat + (y || ((a ^^ sa) ^^ (b ^^ sb))).toNat +
        (z || ((!y) ^^ (b ^^ sb))).toNat = (if (x || y || z) = true then 3 else 2) := by sorry
