import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
open PNP.Gadget PNP.Semantics
theorem PNPMission.exists_extension {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (σ : V → Bool) :
    ∃ τ : Target V m → Bool, restrict τ = σ ∧ xiVal Φ sg τ = 3 * m + naeVal Φ σ := by sorry
