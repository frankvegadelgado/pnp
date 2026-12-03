import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat
theorem PNPMission.nae_sat_soundness {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) {o O : ℕ} (s : ℚ) (ho : NaeOpt Φ o) (hO : NaeSatOpt Φ sg O)
    (h : (o : ℚ) ≤ s * (m : ℚ)) :
    (O : ℚ) ≤ (7 + s) / 8 * ((8 * m : ℕ) : ℚ) := by sorry
