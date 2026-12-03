import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat
theorem PNPMission.sat_iff_psi_sat {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) :
    (∃ σ : V → Bool, satVal Φ σ = m) ↔ ∃ τ : Target V m → Bool, psiVal Φ sg τ = 3 * m := by sorry
