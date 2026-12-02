/-
Cited part of `PNPMission.bhpz_algorithm`: the rounding of Brakensiek, Huang, Potechin and Zwick.

Their rounding of a feasible solution of the basic relaxation satisfies, in expectation, at least
`α ≈ 0.9089` times the relaxed value of every clause on distinct variables. Derandomized, with a
loss smaller than `0.0003` in the ratio, it gives a deterministic polynomial-time machine `R` that
reads `pairBits (instance) (matrix)` and writes a dense assignment of value at least
`0.9086·sdpVal`.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Theorems.Lemmas.BHPZDefs
open PNP.Gadget PNP.Semantics
open PNPMission PNPMission.BHPZLink

theorem PNPMission.bhpz_rounding :
    ∃ R : List Bool → List Bool, PolyTimeComputable R ∧
      ∀ (m : ℕ) (Ψ : Fin m → Clause ℕ), (∀ i, Distinct (Ψ i)) → CompactInst Ψ →
        ∀ X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ, Feasible X Ψ →
          (9086 / 10000 : ℚ) * sdpVal X Ψ ≤
            (naeVal Ψ (bitsToAssignment
              (R (pairBits (instanceBits (List.ofFn Ψ)) (matBits X)))) : ℚ) := by
  sorry
