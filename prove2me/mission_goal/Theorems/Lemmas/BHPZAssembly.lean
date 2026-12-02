/-
Proof of `PNPMission.bhpz_algorithm` from its parts.

* `compact_core_of_parts`: the semidefinite solver `S` and the rounding `R` give a machine
  `K = R ∘ (x ↦ pairBits x (S x))` with ratio `0.908` on compact instances:
  `val ≥ 0.9086·sdpVal ≥ 0.9086·0.9999·OPT ≥ 0.908·OPT`.
* `compactInstance_compact`: the canonical reindexing `BHPZ.compactInstance` is compact.
* `bhpz_of_parts`: the reindexing machine `C`, the machine `K`, the literal-value machine and the
  verdict transducer give the machine of `bhpz_algorithm`; its assignment is the one of `K` read
  through the reindexing.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Definitions.Def_PNPMission_BHPZ
import Theorems.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.Lemmas.BHPZDefs
import Theorems.Lemmas.LinkMachines
open PNP.Gadget PNP.Semantics
open PNPMission

namespace PNPMission.BHPZLink

theorem length_flatMap_three {α : Type*} (l : List α) (f : α → List ℕ)
    (h : ∀ a, (f a).length = 3) : (l.flatMap f).length = 3 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons]
    ring

theorem instanceVars_length {m : ℕ} (Φ : Fin m → Clause ℕ) :
    (BHPZ.instanceVars Φ).length = 3 * m := by
  unfold BHPZ.instanceVars
  rw [length_flatMap_three (List.finRange m) (fun i => BHPZ.clauseVars (Φ i)) (fun _ => rfl),
    List.length_finRange]

theorem compactArity_le {m : ℕ} (Φ : Fin m → Clause ℕ) : BHPZ.compactArity Φ ≤ 3 * m := by
  unfold BHPZ.compactArity BHPZ.compactVars
  exact (List.dedup_sublist _).length_le.trans (le_of_eq (instanceVars_length Φ))

theorem compactInstance_compact {m : ℕ} (Φ : Fin m → Clause ℕ) :
    CompactInst (BHPZ.compactInstance Φ) := fun i =>
  ⟨(BHPZ.compactInstance_left_lt_arity Φ i).trans_le (compactArity_le Φ),
    (BHPZ.compactInstance_middle_lt_arity Φ i).trans_le (compactArity_le Φ),
    (BHPZ.compactInstance_right_lt_arity Φ i).trans_le (compactArity_le Φ)⟩

/-- The solver and the rounding give ratio `0.908` on compact instances. -/
theorem compact_core_of_parts
    (hS : ∃ S : List Bool → List Bool, PolyTimeComputable S ∧
      ∀ (m : ℕ) (Ψ : Fin m → Clause ℕ), (∀ i, Distinct (Ψ i)) → CompactInst Ψ →
        ∃ X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ,
          S (instanceBits (List.ofFn Ψ)) = matBits X ∧ Feasible X Ψ ∧
            ∀ σ : ℕ → Bool, (9999 / 10000 : ℚ) * (naeVal Ψ σ : ℚ) ≤ sdpVal X Ψ)
    (hR : ∃ R : List Bool → List Bool, PolyTimeComputable R ∧
      ∀ (m : ℕ) (Ψ : Fin m → Clause ℕ), (∀ i, Distinct (Ψ i)) → CompactInst Ψ →
        ∀ X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ, Feasible X Ψ →
          (9086 / 10000 : ℚ) * sdpVal X Ψ ≤
            (naeVal Ψ (bitsToAssignment
              (R (pairBits (instanceBits (List.ofFn Ψ)) (matBits X)))) : ℚ)) :
    ∃ K : List Bool → List Bool, PolyTimeComputable K ∧
      ∀ (m : ℕ) (Ψ : Fin m → Clause ℕ), (∀ i, Distinct (Ψ i)) → CompactInst Ψ →
        ∀ o : ℕ, NaeOpt Ψ o →
          (908 / 1000 : ℚ) * (o : ℚ) ≤
            (naeVal Ψ (bitsToAssignment (K (instanceBits (List.ofFn Ψ)))) : ℚ) := by
  obtain ⟨S, hSc, hSspec⟩ := hS
  obtain ⟨R, ⟨mR⟩, hRspec⟩ := hR
  obtain ⟨mP⟩ := Link.Pairing.pairing_closed S hSc
  refine ⟨R ∘ (fun z => pairBits z (S z)),
    Turing.TM2ComputableInPolyTime.comp_of_polytime mP mR, ?_⟩
  intro m Ψ hd hc o ho
  obtain ⟨X, hSX, hX, hval⟩ := hSspec m Ψ hd hc
  obtain ⟨σ, hσ⟩ := ho.1
  have h1 := hval σ
  have h2 := hRspec m Ψ hd hc X hX
  have h3 : (0 : ℚ) ≤ (naeVal Ψ σ : ℚ) := Nat.cast_nonneg _
  have key : (908 / 1000 : ℚ) * (naeVal Ψ σ : ℚ) ≤
      (naeVal Ψ (bitsToAssignment
        (R (pairBits (instanceBits (List.ofFn Ψ)) (matBits X)))) : ℚ) := by
    linarith
  show (908 / 1000 : ℚ) * (o : ℚ) ≤
    (naeVal Ψ (bitsToAssignment
      (R (pairBits (instanceBits (List.ofFn Ψ)) (S (instanceBits (List.ofFn Ψ)))))) : ℚ)
  rw [hSX, ← hσ]
  exact key

private theorem verdict_eq : ∀ a b c : Bool,
    (!(a == b && b == c)) = decide ((if a = b ∧ b = c then 0 else 1) = 1) := by
  decide

/-- `bhpz_algorithm` from the reindexing machine and the compact algorithm. -/
theorem bhpz_of_parts
    (hC : ∃ C : List Bool → List Bool, PolyTimeComputable C ∧
      ∀ (m : ℕ) (Φ : Fin m → Clause ℕ),
        C (instanceBits (List.ofFn Φ)) = instanceBits (List.ofFn (BHPZ.compactInstance Φ)))
    (hK : ∃ K : List Bool → List Bool, PolyTimeComputable K ∧
      ∀ (m : ℕ) (Ψ : Fin m → Clause ℕ), (∀ i, Distinct (Ψ i)) → CompactInst Ψ →
        ∀ o : ℕ, NaeOpt Ψ o →
          (908 / 1000 : ℚ) * (o : ℚ) ≤
            (naeVal Ψ (bitsToAssignment (K (instanceBits (List.ofFn Ψ)))) : ℚ)) :
    ∃ (ρ : ℚ) (A : List Bool → List Bool), 908 / 1000 ≤ ρ ∧ PolyTimeComputable A ∧
      ∀ (m : ℕ) (Φ : Fin m → Clause ℕ), (∀ i, Distinct (Φ i)) →
        ∃ σ : ℕ → Bool,
          A (instanceBits (List.ofFn Φ)) = List.ofFn (fun i => decide (naeClause σ (Φ i) = 1)) ∧
          ∀ o : ℕ, NaeOpt Φ o → ρ * (o : ℚ) ≤ (naeVal Φ σ : ℚ) := by
  obtain ⟨C, ⟨mC⟩, hCspec⟩ := hC
  obtain ⟨K, hKc, hKspec⟩ := hK
  obtain ⟨mP⟩ := Link.Pairing.pairing_closed K hKc
  obtain ⟨mg⟩ := Link.Lookup.computable
  obtain ⟨mn⟩ := Link.NaeFst.computable
  obtain ⟨m1⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime mC mP
  obtain ⟨m2⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime m1 mg
  obtain ⟨m3⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime m2 mn
  refine ⟨908 / 1000, Link.NaeFst.nfrun ∘ (Link.Lookup.g ∘ ((fun z => pairBits z (K z)) ∘ C)),
    le_refl _, ⟨m3⟩, ?_⟩
  intro m Φ hd
  let bits : List Bool := K (instanceBits (List.ofFn (BHPZ.compactInstance Φ)))
  let σ' : ℕ → Bool := fun v => bitsToAssignment bits (BHPZ.compactName Φ v)
  refine ⟨σ', ?_, ?_⟩
  · show Link.NaeFst.nfrun (Link.Lookup.g (pairBits (C (instanceBits (List.ofFn Φ)))
      (K (C (instanceBits (List.ofFn Φ)))))) = _
    rw [hCspec m Φ, Link.Lookup.spec, Link.NaeFst.nfrun_spec, List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    exact verdict_eq (litVal σ' (Φ i).1) (litVal σ' (Φ i).2.1) (litVal σ' (Φ i).2.2)
  · intro o ho
    have hco := BHPZ.naeOpt_original_to_compact Φ o ho
    have hk := hKspec m (BHPZ.compactInstance Φ) (BHPZ.compactInstance_distinct Φ hd)
      (compactInstance_compact Φ) o hco
    have e : naeVal Φ σ' = naeVal (BHPZ.compactInstance Φ) (bitsToAssignment bits) :=
      BHPZ.naeVal_liftAssignment Φ _
    rw [e]
    exact hk

end PNPMission.BHPZLink
