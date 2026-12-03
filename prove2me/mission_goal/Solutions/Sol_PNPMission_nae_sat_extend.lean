import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
import Theorems.Thm_PNPMission_nae_sat_value
import Theorems.Thm_PNPMission_exists_extension
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (σ : V → Bool) :
    ∃ τ : Target V m → Bool, restrict τ = σ ∧ naeSatVal Φ sg τ = 7 * m + naeVal Φ σ := by
  obtain ⟨τ, hr, hτ⟩ := PNPMission.exists_extension Φ sg σ
  refine ⟨τ, hr, ?_⟩
  rw [PNPMission.nae_sat_value, hτ]
  ring
