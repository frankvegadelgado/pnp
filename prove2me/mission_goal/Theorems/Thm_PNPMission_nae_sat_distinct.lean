import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat
theorem PNPMission.nae_sat_distinct {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (hΦ : ∀ i, Distinct (Φ i)) :
    ∀ i, ∀ cl ∈ naeSatBlock Φ sg i, Distinct cl := by sorry
