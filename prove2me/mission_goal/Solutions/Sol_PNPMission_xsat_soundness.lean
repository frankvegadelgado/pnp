import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
import Theorems.Thm_PNPMission_xsat_opt
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) {o O : ℕ}
    (ε : ℚ) (ho : XorOpt Ψ o) (hO : XsatOpt Ψ O)
    (h : (o : ℚ) ≤ (3 / 4 + ε) * (m : ℚ)) :
    (O : ℚ) ≤ (7 / 8 + ε / 2) * ((2 * m : ℕ) : ℚ) := by
  have hOeq : O = m + o := IsGreatest.unique hO (PNPMission.xsat_opt Ψ ho)
  have hOq : (O : ℚ) = (m : ℚ) + (o : ℚ) := by exact_mod_cast hOeq
  rw [hOq]
  push_cast
  linarith
