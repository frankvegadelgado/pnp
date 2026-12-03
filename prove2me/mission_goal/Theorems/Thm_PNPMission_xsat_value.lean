import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat
theorem PNPMission.xsat_value {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (σ : V → Bool) :
    xsatVal Ψ σ = m + xorVal Ψ σ := by sorry
