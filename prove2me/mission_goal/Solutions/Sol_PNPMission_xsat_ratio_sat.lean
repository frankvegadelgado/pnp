import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
import Theorems.Thm_PNPMission_xsat_value
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (ρ : ℚ)
    (σ : V → Bool) (h : ρ * ((2 * m : ℕ) : ℚ) ≤ (xsatVal Ψ σ : ℚ)) :
    (2 * ρ - 1) * (m : ℚ) ≤ (xorVal Ψ σ : ℚ) := by
  have he : (xsatVal Ψ σ : ℚ) = (m : ℚ) + (xorVal Ψ σ : ℚ) := by
    exact_mod_cast PNPMission.xsat_value Ψ σ
  push_cast at h
  linarith
