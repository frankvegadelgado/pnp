import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat
theorem PNPMission.xsat_opt {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) {o : ℕ} (ho : XorOpt Ψ o) :
    XsatOpt Ψ (m + o) := by sorry
