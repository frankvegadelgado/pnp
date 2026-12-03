import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
import Theorems.Thm_PNPMission_nae_sat_opt
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) {o O : ℕ} (s : ℚ) (ho : NaeOpt Φ o) (hO : NaeSatOpt Φ sg O)
    (h : (o : ℚ) ≤ s * (m : ℚ)) :
    (O : ℚ) ≤ (7 + s) / 8 * ((8 * m : ℕ) : ℚ) := by
  have hOeq : O = 7 * m + o := IsGreatest.unique hO (PNPMission.nae_sat_opt Φ sg ho)
  have hOq : (O : ℚ) = 7 * (m : ℚ) + (o : ℚ) := by exact_mod_cast hOeq
  rw [hOq]
  push_cast
  linarith
