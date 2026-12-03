import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat
theorem PNPMission.nae_sat_ratio_sat {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool)
    (ρ : ℚ) (τ : Target V m → Bool)
    (h : ρ * ((8 * m : ℕ) : ℚ) ≤ (naeSatVal Φ sg τ : ℚ)) :
    (8 * ρ - 7) * (m : ℚ) ≤ (naeVal Φ (restrict τ) : ℚ) := by sorry
