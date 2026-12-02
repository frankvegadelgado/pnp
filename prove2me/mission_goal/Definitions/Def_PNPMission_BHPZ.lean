import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_CompactAssignment

namespace PNPMission

open PNP.Gadget PNP.Semantics

namespace BHPZ

/-- Apply a variable renaming to a three-literal NAE clause. -/
def renameClause (r : ℕ → ℕ) (c : Clause ℕ) : Clause ℕ :=
  ((r c.1.1, c.1.2), (r c.2.1.1, c.2.1.2), (r c.2.2.1, c.2.2.2))

/-- Apply a variable renaming pointwise to an instance. -/
def renameInstance {m : ℕ} (r : ℕ → ℕ) (Φ : Fin m → Clause ℕ) : Fin m → Clause ℕ :=
  fun i => renameClause r (Φ i)

theorem naeClause_rename (r : ℕ → ℕ) (σ : ℕ → Bool) (c : Clause ℕ) :
    naeClause (fun v => σ (r v)) c = naeClause σ (renameClause r c) := by
  simp [naeClause, litVal, renameClause]

theorem naeVal_rename {m : ℕ} (r : ℕ → ℕ) (σ : ℕ → Bool) (Φ : Fin m → Clause ℕ) :
    naeVal Φ (fun v => σ (r v)) = naeVal (renameInstance r Φ) σ := by
  unfold naeVal renameInstance
  apply Finset.sum_congr rfl
  intro i _
  exact naeClause_rename r σ (Φ i)

/-- The three variables appearing in a clause, ignoring literal signs. -/
def clauseVars (c : Clause ℕ) : List ℕ := [c.1.1, c.2.1.1, c.2.2.1]

/-- The (possibly repeated) finite list of variables occurring in an instance. -/
def instanceVars {m : ℕ} (Φ : Fin m → Clause ℕ) : List ℕ :=
  (List.finRange m).flatMap fun i => clauseVars (Φ i)

/-- Canonical finite support used for compact reindexing.  `dedup` retains the
first occurrence order, so it is deterministic and executable. -/
def compactVars {m : ℕ} (Φ : Fin m → Clause ℕ) : List ℕ :=
  (instanceVars Φ).dedup

/-- The compact index assigned to a variable.  It is meaningful on variables
occurring in `Φ`; the membership lemmas below are the bridge used later. -/
def compactName {m : ℕ} (Φ : Fin m → Clause ℕ) (v : ℕ) : ℕ :=
  (compactVars Φ).idxOf v

def compactArity {m : ℕ} (Φ : Fin m → Clause ℕ) : ℕ :=
  (compactVars Φ).length

/-- Serialize an assignment to the compact variable domain.  This uses
`List.ofFn`, rather than introducing a second list-vector implementation. -/
def compactBits {m : ℕ} (Φ : Fin m → Clause ℕ) (σ : ℕ → Bool) : List Bool :=
  List.ofFn fun i : Fin (compactArity Φ) => σ i

@[simp] theorem compactBits_length {m : ℕ} (Φ : Fin m → Clause ℕ) (σ : ℕ → Bool) :
    (compactBits Φ σ).length = compactArity Φ := by
  simp [compactBits]

theorem clauseVars_mem_left (c : Clause ℕ) : c.1.1 ∈ clauseVars c := by
  simp [clauseVars]

theorem clauseVars_mem_middle (c : Clause ℕ) : c.2.1.1 ∈ clauseVars c := by
  simp [clauseVars]

theorem clauseVars_mem_right (c : Clause ℕ) : c.2.2.1 ∈ clauseVars c := by
  simp [clauseVars]

theorem clauseVars_distinct_of_distinct {c : Clause ℕ} (h : Distinct c) :
    (clauseVars c).Nodup := by
  simp [clauseVars, h.1, h.2.1, h.2.2]

theorem clauseVars_mem_instanceVars {m : ℕ} (Φ : Fin m → Clause ℕ) (i : Fin m) {v : ℕ}
    (h : v ∈ clauseVars (Φ i)) : v ∈ instanceVars Φ := by
  unfold instanceVars
  refine List.mem_flatMap.mpr ⟨i, ?_, h⟩
  simp

theorem instanceVar_mem_compactVars {m : ℕ} (Φ : Fin m → Clause ℕ) {v : ℕ}
    (h : v ∈ instanceVars Φ) : v ∈ compactVars Φ := by
  simp [compactVars, h]

theorem leftVar_mem_compactVars {m : ℕ} (Φ : Fin m → Clause ℕ) (i : Fin m) :
    (Φ i).1.1 ∈ compactVars Φ := by
  apply instanceVar_mem_compactVars
  exact clauseVars_mem_instanceVars Φ i (clauseVars_mem_left (Φ i))

theorem middleVar_mem_compactVars {m : ℕ} (Φ : Fin m → Clause ℕ) (i : Fin m) :
    (Φ i).2.1.1 ∈ compactVars Φ := by
  apply instanceVar_mem_compactVars
  exact clauseVars_mem_instanceVars Φ i (clauseVars_mem_middle (Φ i))

theorem rightVar_mem_compactVars {m : ℕ} (Φ : Fin m → Clause ℕ) (i : Fin m) :
    (Φ i).2.2.1 ∈ compactVars Φ := by
  apply instanceVar_mem_compactVars
  exact clauseVars_mem_instanceVars Φ i (clauseVars_mem_right (Φ i))

theorem compactName_injective_of_mem {m : ℕ} (Φ : Fin m → Clause ℕ) {v w : ℕ}
    (hv : v ∈ compactVars Φ) (hname : compactName Φ v = compactName Φ w) : v = w := by
  exact (List.idxOf_inj hv).mp (by simpa [compactName] using hname)

theorem compactName_lt_arity {m : ℕ} (Φ : Fin m → Clause ℕ) {v : ℕ}
    (hv : v ∈ compactVars Φ) : compactName Φ v < compactArity Φ := by
  exact List.idxOf_lt_length_of_mem hv

/-- Decoding a compact serialized assignment agrees with its source
assignment at every variable that occurs in the instance. -/
theorem bitsToAssignment_compactBits {m : ℕ} (Φ : Fin m → Clause ℕ) (σ : ℕ → Bool)
    {v : ℕ} (hv : v ∈ compactVars Φ) :
    bitsToAssignment (compactBits Φ σ) (compactName Φ v) = σ (compactName Φ v) := by
  change (compactBits Φ σ).getD (compactName Φ v) false = σ (compactName Φ v)
  rw [List.getD_eq_getElem _ false]
  · simp [compactBits]
  · simpa [compactBits] using compactName_lt_arity Φ hv

theorem compactArity_pos_of_nonempty {m : ℕ} (Φ : Fin m → Clause ℕ) {v : ℕ}
    (hv : v ∈ compactVars Φ) : 0 < compactArity Φ := by
  exact Nat.pos_of_ne_zero (by
    intro h
    have : compactVars Φ = [] := List.length_eq_zero_iff.mp (by unfold compactArity at h; exact h)
    simpa [this] using hv)

/-- The canonical compactly reindexed instance. -/
def compactInstance {m : ℕ} (Φ : Fin m → Clause ℕ) : Fin m → Clause ℕ :=
  renameInstance (compactName Φ) Φ

theorem compactInstance_left_lt_arity {m : ℕ} (Φ : Fin m → Clause ℕ) (i : Fin m) :
    (compactInstance Φ i).1.1 < compactArity Φ := by
  simpa [compactInstance, renameInstance, renameClause] using
    compactName_lt_arity Φ (leftVar_mem_compactVars Φ i)

theorem compactInstance_middle_lt_arity {m : ℕ} (Φ : Fin m → Clause ℕ) (i : Fin m) :
    (compactInstance Φ i).2.1.1 < compactArity Φ := by
  simpa [compactInstance, renameInstance, renameClause] using
    compactName_lt_arity Φ (middleVar_mem_compactVars Φ i)

theorem compactInstance_right_lt_arity {m : ℕ} (Φ : Fin m → Clause ℕ) (i : Fin m) :
    (compactInstance Φ i).2.2.1 < compactArity Φ := by
  simpa [compactInstance, renameInstance, renameClause] using
    compactName_lt_arity Φ (rightVar_mem_compactVars Φ i)

theorem compactInstance_distinct {m : ℕ} (Φ : Fin m → Clause ℕ)
    (hΦ : ∀ i, Distinct (Φ i)) : ∀ i, Distinct (compactInstance Φ i) := by
  intro i
  have h := hΦ i
  constructor
  · intro e
    exact h.1 (compactName_injective_of_mem Φ (leftVar_mem_compactVars Φ i) e)
  constructor
  · intro e
    exact h.2.1 (compactName_injective_of_mem Φ (leftVar_mem_compactVars Φ i) e)
  · intro e
    exact h.2.2 (compactName_injective_of_mem Φ (middleVar_mem_compactVars Φ i) e)

theorem naeVal_compactInstance {m : ℕ} (Φ : Fin m → Clause ℕ) (σ : ℕ → Bool) :
    naeVal Φ (fun v => σ (compactName Φ v)) = naeVal (compactInstance Φ) σ := by
  simpa [compactInstance] using naeVal_rename (compactName Φ) σ Φ

/-- Pull an assignment on compact variable indices back to the variables of
the original instance. -/
def liftAssignment {m : ℕ} (Φ : Fin m → Clause ℕ) (σ : ℕ → Bool) : ℕ → Bool :=
  fun v => σ (compactName Φ v)

theorem liftAssignment_compactBits {m : ℕ} (Φ : Fin m → Clause ℕ) (σ : ℕ → Bool)
    {v : ℕ} (hv : v ∈ compactVars Φ) :
    liftAssignment Φ (bitsToAssignment (compactBits Φ σ)) v = σ (compactName Φ v) := by
  exact bitsToAssignment_compactBits Φ σ hv

theorem naeVal_liftAssignment {m : ℕ} (Φ : Fin m → Clause ℕ) (σ : ℕ → Bool) :
    naeVal Φ (liftAssignment Φ σ) = naeVal (compactInstance Φ) σ := by
  exact naeVal_compactInstance Φ σ

/-- Serializing a compact assignment and decoding it through the mission's
dense codec preserves its value after lifting back to the original names. -/
theorem naeVal_lift_compactBits {m : ℕ} (Φ : Fin m → Clause ℕ) (σ : ℕ → Bool) :
    naeVal Φ (liftAssignment Φ (bitsToAssignment (compactBits Φ σ))) =
      naeVal (compactInstance Φ) σ := by
  rw [← naeVal_liftAssignment Φ σ]
  unfold naeVal
  apply Finset.sum_congr rfl
  intro i _
  have h₁ := liftAssignment_compactBits Φ σ (leftVar_mem_compactVars Φ i)
  have h₂ := liftAssignment_compactBits Φ σ (middleVar_mem_compactVars Φ i)
  have h₃ := liftAssignment_compactBits Φ σ (rightVar_mem_compactVars Φ i)
  simp [naeClause, litVal, h₁, h₂, h₃]

/-- On a canonically compact instance, the standard dense list decoder is
already the correct compact assignment decoder. -/
theorem naeVal_compactInstance_compactBits {m : ℕ} (Φ : Fin m → Clause ℕ)
    (σ : ℕ → Bool) :
    naeVal (compactInstance Φ) (bitsToAssignment (compactBits Φ σ)) =
      naeVal (compactInstance Φ) σ := by
  exact (naeVal_liftAssignment Φ (bitsToAssignment (compactBits Φ σ))).symm.trans
    (naeVal_lift_compactBits Φ σ)

/-- Push an assignment on original variables down to the compact finite
domain.  Values outside the compact domain are immaterial and default to
`false`. -/
def compressAssignment {m : ℕ} (Φ : Fin m → Clause ℕ) (σ : ℕ → Bool) : ℕ → Bool :=
  fun j => if h : j < compactArity Φ then σ ((compactVars Φ).get ⟨j, h⟩) else false

theorem compressAssignment_compactName {m : ℕ} (Φ : Fin m → Clause ℕ) (σ : ℕ → Bool)
    {v : ℕ} (hv : v ∈ compactVars Φ) :
    compressAssignment Φ σ (compactName Φ v) = σ v := by
  unfold compressAssignment
  rw [dif_pos (compactName_lt_arity Φ hv)]
  exact congrArg σ (List.getElem_idxOf (List.idxOf_lt_length_of_mem hv))

theorem naeClause_compressAssignment {m : ℕ} (Φ : Fin m → Clause ℕ) (σ : ℕ → Bool)
    (i : Fin m) :
    naeClause (compressAssignment Φ σ) (compactInstance Φ i) = naeClause σ (Φ i) := by
  have h₁ := compressAssignment_compactName Φ σ (leftVar_mem_compactVars Φ i)
  have h₂ := compressAssignment_compactName Φ σ (middleVar_mem_compactVars Φ i)
  have h₃ := compressAssignment_compactName Φ σ (rightVar_mem_compactVars Φ i)
  simp [compactInstance, renameInstance, renameClause, naeClause, litVal, h₁, h₂, h₃]

theorem naeVal_compressAssignment {m : ℕ} (Φ : Fin m → Clause ℕ) (σ : ℕ → Bool) :
    naeVal (compactInstance Φ) (compressAssignment Φ σ) = naeVal Φ σ := by
  unfold naeVal
  apply Finset.sum_congr rfl
  intro i _
  exact naeClause_compressAssignment Φ σ i

theorem naeOpt_compact_to_original {m : ℕ} (Φ : Fin m → Clause ℕ) (o : ℕ)
    (ho : NaeOpt (compactInstance Φ) o) : NaeOpt Φ o := by
  constructor
  · obtain ⟨σ, hσ⟩ := ho.1
    refine ⟨liftAssignment Φ σ, ?_⟩
    rw [naeVal_liftAssignment]
    exact hσ
  · rintro v ⟨σ, rfl⟩
    apply ho.2
    refine ⟨compressAssignment Φ σ, ?_⟩
    exact naeVal_compressAssignment Φ σ

theorem naeOpt_original_to_compact {m : ℕ} (Φ : Fin m → Clause ℕ) (o : ℕ)
    (ho : NaeOpt Φ o) : NaeOpt (compactInstance Φ) o := by
  constructor
  · obtain ⟨σ, hσ⟩ := ho.1
    refine ⟨compressAssignment Φ σ, ?_⟩
    exact (naeVal_compressAssignment Φ σ).trans hσ
  · rintro v ⟨σ, rfl⟩
    apply ho.2
    refine ⟨liftAssignment Φ σ, ?_⟩
    exact naeVal_liftAssignment Φ σ

theorem naeOpt_compact_iff {m : ℕ} (Φ : Fin m → Clause ℕ) (o : ℕ) :
    NaeOpt (compactInstance Φ) o ↔ NaeOpt Φ o := by
  constructor
  · exact naeOpt_compact_to_original Φ o
  · exact naeOpt_original_to_compact Φ o

/-- The purely semantic approximation contract used by the BHPZ paper after
instances have been compactly reindexed.  Separating it from the bit-string
machine contract makes the value-preservation proof reusable. -/
def CompactApproximation (ρ : ℚ)
    (A : ∀ m : ℕ, (Fin m → Clause ℕ) → (ℕ → Bool)) : Prop :=
  ∀ (m : ℕ) (Φ : Fin m → Clause ℕ), (∀ i, Distinct (Φ i)) →
    ∀ o : ℕ, NaeOpt Φ o → ρ * (o : ℚ) ≤ (naeVal Φ (A m Φ) : ℚ)

/-- A compact approximation algorithm may emit a finite `List Bool` by
serializing its values on the compact variable domain. -/
theorem serialized_compact_approximation {ρ : ℚ}
    (A : ∀ m : ℕ, (Fin m → Clause ℕ) → (ℕ → Bool))
    (hA : CompactApproximation ρ A) {m : ℕ} (Φ : Fin m → Clause ℕ)
    (hΦ : ∀ i, Distinct (Φ i)) (o : ℕ) (ho : NaeOpt (compactInstance Φ) o) :
    ρ * (o : ℚ) ≤
      (naeVal (compactInstance Φ)
        (bitsToAssignment (compactBits Φ (A m (compactInstance Φ)))) : ℚ) := by
  rw [naeVal_compactInstance_compactBits]
  exact hA m (compactInstance Φ) hΦ o ho

theorem lift_preserves_compact_approximation {ρ : ℚ}
    (A : ∀ m : ℕ, (Fin m → Clause ℕ) → (ℕ → Bool))
    (hA : CompactApproximation ρ A) {m : ℕ} (Φ : Fin m → Clause ℕ)
    (hΦ : ∀ i, Distinct (compactInstance Φ i)) (o : ℕ)
    (ho : NaeOpt (compactInstance Φ) o) :
    ρ * (o : ℚ) ≤ (naeVal Φ (liftAssignment Φ (A m (compactInstance Φ))) : ℚ) := by
  rw [naeVal_liftAssignment]
  exact hA m (compactInstance Φ) hΦ o ho

/-- A compact-instance approximation algorithm is already an approximation
algorithm for arbitrary natural-number variable names at the semantic level.
The only work is the canonical reindexing above; this result deliberately says
nothing about the bit-string representation or running time. -/
theorem original_approximation_of_compact {ρ : ℚ}
    (A : ∀ m : ℕ, (Fin m → Clause ℕ) → (ℕ → Bool))
    (hA : CompactApproximation ρ A) {m : ℕ} (Φ : Fin m → Clause ℕ)
    (hΦ : ∀ i, Distinct (Φ i)) (o : ℕ) (ho : NaeOpt Φ o) :
    ρ * (o : ℚ) ≤
      (naeVal Φ (liftAssignment Φ (A m (compactInstance Φ))) : ℚ) := by
  rw [naeVal_liftAssignment]
  exact hA m (compactInstance Φ) (compactInstance_distinct Φ hΦ) o
    (naeOpt_original_to_compact Φ o ho)

/-- The compact guarantee in a form that explicitly passes through the
existing list-bit codec.  The outer `liftAssignment` is essential: it turns
compact positions back into the original variable names. -/
theorem serialized_original_approximation_of_compact {ρ : ℚ}
    (A : ∀ m : ℕ, (Fin m → Clause ℕ) → (ℕ → Bool))
    (hA : CompactApproximation ρ A) {m : ℕ} (Φ : Fin m → Clause ℕ)
    (hΦ : ∀ i, Distinct (Φ i)) (o : ℕ) (ho : NaeOpt Φ o) :
    ρ * (o : ℚ) ≤
      (naeVal Φ
        (liftAssignment Φ
          (bitsToAssignment (compactBits Φ (A m (compactInstance Φ))))) : ℚ) := by
  rw [naeVal_lift_compactBits]
  exact hA m (compactInstance Φ) (compactInstance_distinct Φ hΦ) o
    (naeOpt_original_to_compact Φ o ho)

end BHPZ

end PNPMission
