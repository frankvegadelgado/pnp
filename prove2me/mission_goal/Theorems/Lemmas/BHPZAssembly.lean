/-
Proof of `PNPMission.bhpz_algorithm` from its parts.

* `core_of_parts`: the semidefinite solver `S` and the rounding `R` give a machine
  `K = R ∘ (x ↦ pairBits x (S x))` that writes the values of an assignment `σ` at the literal
  occurrences, with `val(Ψ, σ) ≥ 0.9086·sdpVal ≥ 0.9086·0.9999·OPT ≥ 0.908·OPT`.
* `bhpz_of_parts`: the occurrence-value machine (`OccValue.lean`) and the verdict transducer turn
  the output of `K` into one not-all-equal verdict per clause.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Theorems.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.Lemmas.BHPZDefs
import Theorems.Lemmas.LinkMachines
import Theorems.Lemmas.OccValue
open PNP.Gadget PNP.Semantics
open PNPMission

namespace PNPMission.BHPZLink

/-- The solver and the rounding give the values of an assignment of ratio `0.908` at the literal
occurrences. -/
theorem core_of_parts
    (hS : ∃ S : List Bool → List Bool, PolyTimeComputable S ∧
      ∀ (m : ℕ) (Ψ : Fin m → Clause ℕ), (∀ i, Distinct (Ψ i)) →
        ∃ X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ,
          S (instanceBits (List.ofFn Ψ)) = matBits X ∧ Feasible X Ψ ∧
            ∀ σ : ℕ → Bool, (9999 / 10000 : ℚ) * (naeVal Ψ σ : ℚ) ≤ sdpVal X Ψ)
    (hR : ∃ R : List Bool → List Bool, PolyTimeComputable R ∧
      ∀ (m : ℕ) (Ψ : Fin m → Clause ℕ), (∀ i, Distinct (Ψ i)) →
        ∀ X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ, Feasible X Ψ →
          ∃ σ : ℕ → Bool,
            R (pairBits (instanceBits (List.ofFn Ψ)) (matBits X)) = (occVars Ψ).map σ ∧
              (9086 / 10000 : ℚ) * sdpVal X Ψ ≤ (naeVal Ψ σ : ℚ)) :
    ∃ K : List Bool → List Bool, PolyTimeComputable K ∧
      ∀ (m : ℕ) (Ψ : Fin m → Clause ℕ), (∀ i, Distinct (Ψ i)) →
        ∃ σ : ℕ → Bool, K (instanceBits (List.ofFn Ψ)) = (occVars Ψ).map σ ∧
          ∀ o : ℕ, NaeOpt Ψ o → (908 / 1000 : ℚ) * (o : ℚ) ≤ (naeVal Ψ σ : ℚ) := by
  obtain ⟨S, hSc, hSspec⟩ := hS
  obtain ⟨R, ⟨mR⟩, hRspec⟩ := hR
  obtain ⟨mP⟩ := Link.Pairing.pairing_closed S hSc
  refine ⟨R ∘ (fun z => pairBits z (S z)),
    Turing.TM2ComputableInPolyTime.comp_of_polytime mP mR, ?_⟩
  intro m Ψ hd
  obtain ⟨X, hSX, hX, hval⟩ := hSspec m Ψ hd
  obtain ⟨σ, hRσ, hratio⟩ := hRspec m Ψ hd X hX
  refine ⟨σ, ?_, ?_⟩
  · show R (pairBits (instanceBits (List.ofFn Ψ)) (S (instanceBits (List.ofFn Ψ)))) = _
    rw [hSX]
    exact hRσ
  · intro o ho
    obtain ⟨τ, hτ⟩ := ho.1
    have h1 := hval τ
    have h3 : (0 : ℚ) ≤ (naeVal Ψ τ : ℚ) := Nat.cast_nonneg _
    rw [← hτ]
    linarith

private theorem verdict_eq : ∀ a b c : Bool,
    (!(a == b && b == c)) = decide ((if a = b ∧ b = c then 0 else 1) = 1) := by
  decide

/-- `bhpz_algorithm` from the machine `K`, the occurrence-value machine and the verdict
transducer. -/
theorem bhpz_of_parts
    (hK : ∃ K : List Bool → List Bool, PolyTimeComputable K ∧
      ∀ (m : ℕ) (Ψ : Fin m → Clause ℕ), (∀ i, Distinct (Ψ i)) →
        ∃ σ : ℕ → Bool, K (instanceBits (List.ofFn Ψ)) = (occVars Ψ).map σ ∧
          ∀ o : ℕ, NaeOpt Ψ o → (908 / 1000 : ℚ) * (o : ℚ) ≤ (naeVal Ψ σ : ℚ)) :
    ∃ (ρ : ℚ) (A : List Bool → List Bool), 908 / 1000 ≤ ρ ∧ PolyTimeComputable A ∧
      ∀ (m : ℕ) (Φ : Fin m → Clause ℕ), (∀ i, Distinct (Φ i)) →
        ∃ σ : ℕ → Bool,
          A (instanceBits (List.ofFn Φ)) = List.ofFn (fun i => decide (naeClause σ (Φ i) = 1)) ∧
          ∀ o : ℕ, NaeOpt Φ o → ρ * (o : ℚ) ≤ (naeVal Φ σ : ℚ) := by
  obtain ⟨K, hKc, hKspec⟩ := hK
  obtain ⟨mP⟩ := Link.Pairing.pairing_closed K hKc
  obtain ⟨mv⟩ := Link.OccValue.computable
  obtain ⟨mn⟩ := Link.NaeFst.computable
  obtain ⟨m1⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime mP mv
  obtain ⟨m2⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime m1 mn
  refine ⟨908 / 1000,
    Link.NaeFst.nfrun ∘ (Link.OccValue.occValues ∘ (fun z => pairBits z (K z))),
    le_refl _, ⟨m2⟩, ?_⟩
  intro m Φ hd
  obtain ⟨σ, hKσ, hratio⟩ := hKspec m Φ hd
  refine ⟨σ, ?_, hratio⟩
  show Link.NaeFst.nfrun (Link.OccValue.occValues
    (pairBits (instanceBits (List.ofFn Φ)) (K (instanceBits (List.ofFn Φ))))) = _
  have hocc : (occVars Φ).map σ =
      (((List.ofFn Φ).flatMap (fun c : Clause ℕ => [c.1, c.2.1, c.2.2])).map Prod.fst).map σ :=
    rfl
  rw [hKσ, hocc, Link.OccValue.spec, Link.NaeFst.nfrun_spec, List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  exact verdict_eq (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2)

end PNPMission.BHPZLink
