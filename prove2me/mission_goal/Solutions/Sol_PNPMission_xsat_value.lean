import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
import Theorems.Thm_PNPMission_xsat_gadget_value
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

private theorem neg_lit_val {W : Type*} (σ : W → Bool) (l : W × Bool) :
    litVal σ (negLit l) = !litVal σ l := by
  unfold litVal negLit
  cases σ l.1 <;> cases l.2 <;> rfl

theorem solution {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (σ : V → Bool) :
    xsatVal Ψ σ = m + xorVal Ψ σ := by
  have h : ∀ i, ((xsatGadgetClauses (Ψ i)).map (orClause σ)).sum = 1 + xorOrClause σ (Ψ i) := by
    intro i
    simp only [xsatGadgetClauses, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      orClause, xorOrClause, neg_lit_val, Nat.add_zero]
    exact PNPMission.xsat_gadget_value _ _ _
  unfold xsatVal xorVal
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib]
  simp
