import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (hΨ : ∀ i, Distinct (Ψ i)) :
    ∀ i, ∀ cl ∈ xsatGadgetClauses (Ψ i), Distinct cl := by
  intro i cl hcl
  simp only [xsatGadgetClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl
  · exact hΨ i
  · exact hΨ i
