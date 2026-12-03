import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat
theorem PNPMission.xsat_soundness {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) {o O : ℕ}
    (ε : ℚ) (ho : XorOpt Ψ o) (hO : XsatOpt Ψ O)
    (h : (o : ℚ) ≤ (3 / 4 + ε) * (m : ℚ)) :
    (O : ℚ) ≤ (7 / 8 + ε / 2) * ((2 * m : ℕ) : ℚ) := by sorry
