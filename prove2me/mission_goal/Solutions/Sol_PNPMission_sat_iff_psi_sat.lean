import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
import Theorems.Thm_PNPMission_psi_upper
import Theorems.Thm_PNPMission_psi_extend
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

private theorem satVal_le' {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (σ : V → Bool) :
    satVal Φ σ ≤ m := by
  have h : satVal Φ σ ≤ ∑ _i : Fin m, 1 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    unfold orClause
    cases (litVal σ (Φ i).1 || litVal σ (Φ i).2.1 || litVal σ (Φ i).2.2) <;> simp
  simpa using h

theorem solution {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) :
    (∃ σ : V → Bool, satVal Φ σ = m) ↔ ∃ τ : Target V m → Bool, psiVal Φ sg τ = 3 * m := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨τ, -, hτ⟩ := PNPMission.psi_extend Φ sg σ
    exact ⟨τ, by rw [hτ, hσ]; ring⟩
  · rintro ⟨τ, hτ⟩
    refine ⟨restrict τ, ?_⟩
    have h1 := PNPMission.psi_upper Φ sg τ
    have h2 := satVal_le' Φ (restrict τ)
    omega
