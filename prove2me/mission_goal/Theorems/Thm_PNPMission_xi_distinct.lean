import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
open PNP.Gadget PNP.Semantics
theorem PNPMission.xi_distinct {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (hΦ : ∀ i, Distinct (Φ i)) :
    ∀ i, ∀ cl ∈ xiBlock Φ sg i, Distinct cl := by sorry
