import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
open PNP.Gadget PNP.Semantics
open PNPMission
theorem PNPMission.gap_test_in_P (y n : ℚ) (hn : 0 ≤ n) (hny : n < y) (hy : y ≤ 1)
    (hgap : n < 977 / 1000 * y) :
    ∃ D : Set (List Bool), InP D ∧
      ∀ (m : ℕ) (Φ : Fin m → Clause ℕ) (sg : Fin m → Fin 3 → Bool),
        0 < m → (∀ i, Distinct (Φ i)) →
          ((∀ O : ℕ, XiOpt Φ sg O → y * ((4 * m : ℕ) : ℚ) ≤ (O : ℚ)) →
              instanceBits (xiList Φ sg) ∈ D) ∧
          ((∀ O : ℕ, XiOpt Φ sg O → (O : ℚ) ≤ n * ((4 * m : ℕ) : ℚ)) →
              instanceBits (xiList Φ sg) ∉ D) := by sorry
