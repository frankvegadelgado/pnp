import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Definitions.Def_PNPMission_BHPZRelaxation
open PNP.Gadget PNP.Semantics
open PNPMission PNPMission.BHPZLink
theorem PNPMission.bhpz_rounding :
    ∃ R : List Bool → List Bool, PolyTimeComputable R ∧
      ∀ (m : ℕ) (Ψ : Fin m → Clause ℕ), (∀ i, Distinct (Ψ i)) →
        ∀ X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ, Feasible X Ψ →
          ∃ σ : ℕ → Bool,
            R (pairBits (instanceBits (List.ofFn Ψ)) (matBits X)) = (occVars Ψ).map σ ∧
              (9086 / 10000 : ℚ) * sdpVal X Ψ ≤ (naeVal Ψ σ : ℚ) := by sorry
