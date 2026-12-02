import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Definitions.Def_PNPMission_Hypotheses
open PNP.Gadget PNP.Semantics
open PNPMission

theorem PNPMission.encoded_image_threshold :
    ∀ y : ℚ, 0 < y → y ≤ 1 →
      ∃ D : Set (List Bool), InP D ∧
        ∀ (m : ℕ) (Φ : Fin m → Clause ℕ) (sg : Fin m → Fin 3 → Bool),
          0 < m → (∀ i, Distinct (Φ i)) →
          ∃ (O v : ℕ), XiOpt Φ sg O ∧
            (977 / 1000 : ℚ) * (O : ℚ) ≤ (v : ℚ) ∧ v ≤ O ∧
            (instanceBits (xiList Φ sg) ∈ D ↔
              (977 / 1000 : ℚ) * y * ((4 * m : ℕ) : ℚ) ≤ (v : ℚ)) := by sorry
