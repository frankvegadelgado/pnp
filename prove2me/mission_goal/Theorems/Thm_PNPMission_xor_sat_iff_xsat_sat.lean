import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat
theorem PNPMission.xor_sat_iff_xsat_sat {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) :
    (∃ σ : V → Bool, xorVal Ψ σ = m) ↔ ∃ σ : V → Bool, xsatVal Ψ σ = 2 * m := by sorry
