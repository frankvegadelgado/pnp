import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
import Theorems.Thm_PNPMission_xsat_distinct
import Theorems.Thm_PNPMission_xi_distinct
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (hΦ : ∀ i, Distinct (Φ i)) :
    ∀ i, ∀ cl ∈ naeSatBlock Φ sg i, Distinct cl := by
  intro i cl hcl
  unfold naeSatBlock at hcl
  rw [List.mem_flatMap] at hcl
  obtain ⟨c, hc, hcl⟩ := hcl
  have hcd := PNPMission.xi_distinct Φ sg hΦ i c hc
  exact PNPMission.xsat_distinct (fun _ : Fin 1 => c) (fun _ => hcd) 0 cl hcl
