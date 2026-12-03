import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
import Theorems.Thm_PNPMission_nae_sat_value
import Theorems.Thm_PNPMission_xiVal_le
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (τ : Target V m → Bool) :
    naeSatVal Φ sg τ ≤ 7 * m + naeVal Φ (restrict τ) := by
  rw [PNPMission.nae_sat_value]
  have := PNPMission.xiVal_le Φ sg τ
  omega
