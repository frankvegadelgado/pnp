/-
Canonical reindexing of a MAX NAE-3SAT instance used by `PNPMission.bhpz_algorithm`.

`occVars Φ` lists the variables of the clauses of `Φ` in order, three per clause, so it has length
`3m`. A variable `v` is renamed to `compactName Φ v`, the position of its first occurrence in
`occVars Φ`. The renamed instance `compactInstance Φ` has all variables below `3m`, keeps clauses
on distinct variables, and has the same optimum (`naeOpt_compactInstance`); an assignment `τ` of
`compactInstance Φ` has the value of the assignment `v ↦ τ (compactName Φ v)` of `Φ`
(`naeVal_compactInstance`).
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Theorems.Lemmas.BHPZDefs
open PNP.Gadget PNP.Semantics

namespace PNPMission.BHPZLink

/-- The variables of the clauses of `Φ`, three per clause. -/
def occVars {m : ℕ} (Φ : Fin m → Clause ℕ) : List ℕ :=
  (List.finRange m).flatMap fun i => [(Φ i).1.1, (Φ i).2.1.1, (Φ i).2.2.1]

/-- Position of the first occurrence of `v` in `occVars Φ`. -/
def compactName {m : ℕ} (Φ : Fin m → Clause ℕ) (v : ℕ) : ℕ := (occVars Φ).idxOf v

/-- The instance with every variable `v` renamed to `compactName Φ v`. -/
def compactInstance {m : ℕ} (Φ : Fin m → Clause ℕ) : Fin m → Clause ℕ := fun i =>
  ((compactName Φ (Φ i).1.1, (Φ i).1.2), (compactName Φ (Φ i).2.1.1, (Φ i).2.1.2),
    (compactName Φ (Φ i).2.2.1, (Φ i).2.2.2))

theorem length_flatMap_three {α : Type*} (l : List α) (f : α → List ℕ)
    (h : ∀ a, (f a).length = 3) : (l.flatMap f).length = 3 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons]
    ring

theorem occVars_length {m : ℕ} (Φ : Fin m → Clause ℕ) : (occVars Φ).length = 3 * m := by
  unfold occVars
  rw [length_flatMap_three (List.finRange m)
    (fun i => [(Φ i).1.1, (Φ i).2.1.1, (Φ i).2.2.1]) (fun _ => rfl), List.length_finRange]

theorem mem_occVars {m : ℕ} (Φ : Fin m → Clause ℕ) (i : Fin m) {v : ℕ}
    (h : v ∈ [(Φ i).1.1, (Φ i).2.1.1, (Φ i).2.2.1]) : v ∈ occVars Φ :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i, h⟩

theorem left_mem {m : ℕ} (Φ : Fin m → Clause ℕ) (i : Fin m) : (Φ i).1.1 ∈ occVars Φ :=
  mem_occVars Φ i (by simp)

theorem middle_mem {m : ℕ} (Φ : Fin m → Clause ℕ) (i : Fin m) : (Φ i).2.1.1 ∈ occVars Φ :=
  mem_occVars Φ i (by simp)

theorem right_mem {m : ℕ} (Φ : Fin m → Clause ℕ) (i : Fin m) : (Φ i).2.2.1 ∈ occVars Φ :=
  mem_occVars Φ i (by simp)

theorem compactName_lt {m : ℕ} (Φ : Fin m → Clause ℕ) {v : ℕ} (hv : v ∈ occVars Φ) :
    compactName Φ v < 3 * m := by
  have h : (occVars Φ).idxOf v < (occVars Φ).length := List.idxOf_lt_length_of_mem hv
  rw [occVars_length] at h
  exact h

theorem compactName_inj {m : ℕ} (Φ : Fin m → Clause ℕ) {v w : ℕ} (hv : v ∈ occVars Φ)
    (h : compactName Φ v = compactName Φ w) : v = w :=
  (List.idxOf_inj hv).mp h

theorem getD_compactName {m : ℕ} (Φ : Fin m → Clause ℕ) {v : ℕ} (hv : v ∈ occVars Φ) :
    (occVars Φ).getD (compactName Φ v) 0 = v := by
  have hlt : (occVars Φ).idxOf v < (occVars Φ).length := List.idxOf_lt_length_of_mem hv
  unfold compactName
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_idxOf hlt]

theorem compactInstance_compact {m : ℕ} (Φ : Fin m → Clause ℕ) :
    CompactInst (compactInstance Φ) := by
  intro i
  exact ⟨compactName_lt Φ (left_mem Φ i), compactName_lt Φ (middle_mem Φ i),
    compactName_lt Φ (right_mem Φ i)⟩

theorem compactInstance_distinct {m : ℕ} (Φ : Fin m → Clause ℕ)
    (hΦ : ∀ i, Distinct (Φ i)) : ∀ i, Distinct (compactInstance Φ i) := by
  intro i
  obtain ⟨h1, h2, h3⟩ := hΦ i
  exact And.intro (fun e => h1 (compactName_inj Φ (left_mem Φ i) e))
    (And.intro (fun e => h2 (compactName_inj Φ (left_mem Φ i) e))
      (fun e => h3 (compactName_inj Φ (middle_mem Φ i) e)))

/-- The value of an assignment of the renamed instance. -/
theorem naeVal_compactInstance {m : ℕ} (Φ : Fin m → Clause ℕ) (τ : ℕ → Bool) :
    naeVal (compactInstance Φ) τ = naeVal Φ (fun v => τ (compactName Φ v)) := rfl

/-- A clause has the same value under two assignments that agree on its variables. -/
theorem naeClause_congr (σ τ : ℕ → Bool) (a b d : ℕ) (sa sb sd : Bool)
    (h1 : σ a = τ a) (h2 : σ b = τ b) (h3 : σ d = τ d) :
    naeClause σ ((a, sa), (b, sb), (d, sd)) = naeClause τ ((a, sa), (b, sb), (d, sd)) := by
  show (if (σ a ^^ sa) = (σ b ^^ sb) ∧ (σ b ^^ sb) = (σ d ^^ sd) then 0 else 1) =
    (if (τ a ^^ sa) = (τ b ^^ sb) ∧ (τ b ^^ sb) = (τ d ^^ sd) then 0 else 1)
  rw [h1, h2, h3]

/-- The renamed instance has the same optimum. -/
theorem naeOpt_compactInstance {m : ℕ} (Φ : Fin m → Clause ℕ) (o : ℕ) (ho : NaeOpt Φ o) :
    NaeOpt (compactInstance Φ) o := by
  obtain ⟨⟨σ, hσ⟩, hmax⟩ := ho
  refine ⟨⟨fun j => σ ((occVars Φ).getD j 0), ?_⟩, ?_⟩
  · rw [naeVal_compactInstance, ← hσ]
    unfold naeVal
    apply Finset.sum_congr rfl
    intro i _
    exact naeClause_congr (fun v => σ ((occVars Φ).getD (compactName Φ v) 0)) σ
      (Φ i).1.1 (Φ i).2.1.1 (Φ i).2.2.1 (Φ i).1.2 (Φ i).2.1.2 (Φ i).2.2.2
      (congrArg σ (getD_compactName Φ (left_mem Φ i)))
      (congrArg σ (getD_compactName Φ (middle_mem Φ i)))
      (congrArg σ (getD_compactName Φ (right_mem Φ i)))
  · rintro _ ⟨τ, rfl⟩
    rw [naeVal_compactInstance]
    exact hmax ⟨_, rfl⟩

end PNPMission.BHPZLink
