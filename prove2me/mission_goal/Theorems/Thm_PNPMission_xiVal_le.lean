import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
open PNP.Gadget PNP.Semantics
theorem PNPMission.xiVal_le {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (τ : Target V m → Bool) :
    xiVal Φ sg τ ≤ 3 * m + naeVal Φ (restrict τ) := by sorry
