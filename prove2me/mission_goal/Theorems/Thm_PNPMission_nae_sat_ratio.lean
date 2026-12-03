import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat
theorem PNPMission.nae_sat_ratio {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool)
    {o : ℕ} (ρ : ℚ) (τ : Target V m → Bool)
    (h : ρ * ((7 * m + o : ℕ) : ℚ) ≤ (naeSatVal Φ sg τ : ℚ)) :
    ρ * ((7 * m + o : ℕ) : ℚ) - 7 * (m : ℚ) ≤ (naeVal Φ (restrict τ) : ℚ) := by sorry
