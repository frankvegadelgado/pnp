import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
import Theorems.Thm_PNPMission_xsat_value
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) {o : ℕ} (ho : XorOpt Ψ o) :
    XsatOpt Ψ (m + o) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := ho.1
    exact ⟨σ, by rw [PNPMission.xsat_value, hσ]⟩
  · rintro _ ⟨σ, rfl⟩
    have h : xorVal Ψ σ ≤ o := ho.2 ⟨σ, rfl⟩
    rw [PNPMission.xsat_value]
    omega
