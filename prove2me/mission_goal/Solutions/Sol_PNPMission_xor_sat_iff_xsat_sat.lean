import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
import Theorems.Thm_PNPMission_xsat_value
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

private theorem xorVal_le' {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (σ : V → Bool) :
    xorVal Ψ σ ≤ m := by
  have h : xorVal Ψ σ ≤ ∑ _i : Fin m, 1 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    unfold xorOrClause
    cases (litVal σ (Ψ i).1 || (litVal σ (Ψ i).2.1 ^^ litVal σ (Ψ i).2.2)) <;> simp
  simpa using h

theorem solution {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) :
    (∃ σ : V → Bool, xorVal Ψ σ = m) ↔ ∃ σ : V → Bool, xsatVal Ψ σ = 2 * m := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, by rw [PNPMission.xsat_value, hσ]; ring⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    rw [PNPMission.xsat_value] at hσ
    have := xorVal_le' Ψ σ
    omega
