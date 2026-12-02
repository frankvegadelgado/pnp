-- Mission child theorem `PNPMission.sat_np_complete`, proved from `PNPMission.sat_in_np`
-- (Theorems/Lemmas/Thm_PNPMission_sat_in_np.lean) and the Cook–Levin theorem
-- `PNPMission.cook_levin_hardness` (Theorems/Lemmas/Thm_PNPMission_cook_levin_hardness.lean).
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Definitions.Def_PNPMission_Hypotheses
import Theorems.Lemmas.Thm_PNPMission_sat_in_np
import Theorems.Lemmas.Thm_PNPMission_cook_levin_hardness
open PNP.Gadget PNP.Semantics
open PNPMission

namespace PNPMission.CookLevin

/-- Variables occurring in a CNF formula.  This finite support is the basis
for a compact SAT witness; it is independent of the numeric size of variable
names. -/
def cnfVars (φ : List (List (ℕ × Bool))) : List ℕ :=
  φ.flatMap (fun c => c.map Prod.fst)

/-- Replace values outside a formula's finite support by `false`. -/
def restrictAssignment (φ : List (List (ℕ × Bool))) (σ : ℕ → Bool) : ℕ → Bool :=
  fun v => if v ∈ cnfVars φ then σ v else false

def Supported (φ : List (List (ℕ × Bool))) (σ : ℕ → Bool) : Prop :=
  ∀ v, v ∉ cnfVars φ → σ v = false

theorem restrictAssignment_supported (φ : List (List (ℕ × Bool))) (σ : ℕ → Bool) :
    Supported φ (restrictAssignment φ σ) := by
  intro v hv
  simp [restrictAssignment, hv]

theorem satCNF_has_supported_assignment (φ : List (List (ℕ × Bool))) :
    SatCNF φ → ∃ σ : ℕ → Bool, Supported φ σ ∧ ∀ c ∈ φ, ∃ l ∈ c, litVal σ l = true := by
  rintro ⟨σ, hσ⟩
  refine ⟨restrictAssignment φ σ, restrictAssignment_supported φ σ, ?_⟩
  intro c hc
  obtain ⟨l, hl, hval⟩ := hσ c hc
  refine ⟨l, hl, ?_⟩
  have hv : l.1 ∈ cnfVars φ := by
    unfold cnfVars
    refine List.mem_flatMap.mpr ⟨c, hc, ?_⟩
    exact List.mem_map.mpr ⟨l, hl, rfl⟩
  show litVal (restrictAssignment φ σ) l = true
  unfold litVal restrictAssignment
  rw [if_pos hv]
  exact hval

/-- Satisfiability can be witnessed by an assignment supported exactly on the
finite variable set occurring in the formula. -/
theorem satCNF_iff_has_supported_assignment (φ : List (List (ℕ × Bool))) :
    SatCNF φ ↔ ∃ σ : ℕ → Bool, Supported φ σ ∧
      ∀ c ∈ φ, ∃ l ∈ c, litVal σ l = true := by
  constructor
  · exact satCNF_has_supported_assignment φ
  · rintro ⟨σ, _, hσ⟩
    exact ⟨σ, hσ⟩

end PNPMission.CookLevin

theorem PNPMission.sat_np_complete :
    InNP SatLang ∧
      ∀ L : Set (List Bool), InNP L →
        ∃ f : List Bool → List Bool, PolyTimeComputable f ∧ ∀ x : List Bool, x ∈ L ↔ f x ∈ SatLang :=
  ⟨PNPMission.sat_in_np, PNPMission.cook_levin_hardness⟩
