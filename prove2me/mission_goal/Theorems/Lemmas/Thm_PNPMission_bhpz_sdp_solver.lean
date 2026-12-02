/-
Cited part of `PNPMission.bhpz_algorithm`: solving the basic semidefinite relaxation.

The relaxation of an instance `Ψ` with clauses on distinct variables (one vector per literal
occurrence, `BHPZDefs.lean`) is solved in polynomial time to within a factor `1 - 1/10000` of its
optimum by the ellipsoid method (Grötschel, Lovász and Schrijver), with an exactly feasible
rational output. Every assignment `σ` gives a feasible solution of value `val(Ψ, σ)`, so the
output value is at least `(1 - 1/10000)·val(Ψ, σ)` for every `σ`. A multiplicative factor is
available because the optimum is at least `3m/4` on clauses with distinct variables.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Theorems.Lemmas.BHPZDefs
open PNP.Gadget PNP.Semantics
open PNPMission PNPMission.BHPZLink

theorem PNPMission.bhpz_sdp_solver :
    ∃ S : List Bool → List Bool, PolyTimeComputable S ∧
      ∀ (m : ℕ) (Ψ : Fin m → Clause ℕ), (∀ i, Distinct (Ψ i)) →
        ∃ X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ,
          S (instanceBits (List.ofFn Ψ)) = matBits X ∧ Feasible X Ψ ∧
            ∀ σ : ℕ → Bool, (9999 / 10000 : ℚ) * (naeVal Ψ σ : ℚ) ≤ sdpVal X Ψ := by
  sorry
