import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Definitions.Def_PNPMission_BHPZRelaxation
open PNP.Gadget PNP.Semantics
open PNPMission PNPMission.BHPZLink
theorem PNPMission.bhpz_sdp_solver :
    ∃ S : List Bool → List Bool, PolyTimeComputable S ∧
      ∀ (m : ℕ) (Ψ : Fin m → Clause ℕ), (∀ i, Distinct (Ψ i)) →
        ∃ X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ,
          S (instanceBits (List.ofFn Ψ)) = matBits X ∧ Feasible X Ψ ∧
            ∀ σ : ℕ → Bool, (9999 / 10000 : ℚ) * (naeVal Ψ σ : ℚ) ≤ sdpVal X Ψ := by sorry
