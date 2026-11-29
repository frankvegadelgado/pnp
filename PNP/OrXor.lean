module

public import Mathlib

@[expose] public section

/-!
# Max-E3-SAT and Max-OrXor: counting lemmas and the decision step

A literal is a pair `(v, b)` and is true under `σ` when `σ v = b`.  A clause is a triple of
literals.  `orSat` is the clause `ℓx ∨ ℓy ∨ ℓz` and `oxSat` is the clause `ℓx ∨ (ℓy ⊕ ℓz)`.
Instances are lists (multisets) of clauses; `orOpt` and `oxOpt` are the maximum numbers of
satisfied clauses.

The identity `Identity φ ψ` (`3 OPT_3SAT(φ) = 3 OPT_OrXor(ψ) + 2 m`) is the author's
hypothesis; it is never proved here.  This file proves everything that follows from it.
-/

set_option linter.unusedSectionVars false

namespace PNP.OrXor

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

abbrev Clause (V : Type*) := (V × Bool) × (V × Bool) × (V × Bool)

def litEval (l : V × Bool) (σ : V → Bool) : Bool := decide (σ l.1 = l.2)

def orSat (c : Clause V) (σ : V → Bool) : Bool :=
  litEval c.1 σ || litEval c.2.1 σ || litEval c.2.2 σ

def oxSat (c : Clause V) (σ : V → Bool) : Bool :=
  litEval c.1 σ || Bool.xor (litEval c.2.1 σ) (litEval c.2.2 σ)

/-- The three literals are on three distinct variables. -/
def Distinct (c : Clause V) : Prop :=
  c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1

/-- A clause is tautological when every assignment satisfies it. -/
def Tautological (c : Clause V) : Prop :=
  ∀ σ : V → Bool, oxSat c σ = true

/-- A clause is admissible for the distinct-variable ORXOR results. -/
def WellFormed (c : Clause V) : Prop :=
  Distinct c ∧ ¬ Tautological c

def orCount (φ : List (Clause V)) (σ : V → Bool) : ℕ := φ.countP (fun c => orSat c σ)

def oxCount (ψ : List (Clause V)) (σ : V → Bool) : ℕ := ψ.countP (fun c => oxSat c σ)

def orOpt (φ : List (Clause V)) : ℕ := Finset.univ.sup (orCount φ)

def oxOpt (ψ : List (Clause V)) : ℕ := Finset.univ.sup (oxCount ψ)

/-- The hypothesis (H) of the author, in the integral form `3 OPT₃ = 3 OPT_OX + 2 m`. -/
def Identity (φ : List (Clause V)) (ψ : List (Clause W)) : Prop :=
  3 * orOpt φ = 3 * oxOpt ψ + 2 * φ.length

def Yes (φ : List (Clause V)) : Prop := orOpt φ = φ.length

def No (φ : List (Clause V)) : Prop := 0 < φ.length ∧ 48 * orOpt φ ≤ 43 * φ.length

def rep3 (φ : List (Clause V)) : List (Clause V) := φ ++ φ ++ φ

/-! ### Flipping one variable -/

def flipVar (v : V) (σ : V → Bool) : V → Bool := Function.update σ v (!σ v)

theorem flipVar_self (v : V) (σ : V → Bool) : flipVar v σ v = !σ v := by
  simp [flipVar]

theorem flipVar_ne {v w : V} (h : w ≠ v) (σ : V → Bool) : flipVar v σ w = σ w := by
  simp [flipVar, h]

theorem flipVar_flipVar (v : V) (σ : V → Bool) : flipVar v (flipVar v σ) = σ := by
  funext w
  by_cases h : w = v
  · subst h
    rw [flipVar_self, flipVar_self, Bool.not_not]
  · rw [flipVar_ne h, flipVar_ne h]

theorem litEval_flip_same (l : V × Bool) (σ : V → Bool) :
    litEval l (flipVar l.1 σ) = !litEval l σ := by
  unfold litEval
  rw [flipVar_self]
  generalize σ l.1 = b
  generalize l.2 = p
  revert b p
  decide

theorem litEval_flip_ne (l : V × Bool) {v : V} (h : l.1 ≠ v) (σ : V → Bool) :
    litEval l (flipVar v σ) = litEval l σ := by
  unfold litEval
  rw [flipVar_ne h]

/-! ### The pair (first literal, parity of the other two) -/

def proj (c : Clause V) (σ : V → Bool) : Bool × Bool :=
  (litEval c.1 σ, Bool.xor (litEval c.2.1 σ) (litEval c.2.2 σ))

def fiber (c : Clause V) (p : Bool × Bool) : Finset (V → Bool) :=
  Finset.univ.filter (fun σ => proj c σ = p)

theorem proj_flip_fst (c : Clause V) (hd : Distinct c) (σ : V → Bool) :
    proj c (flipVar c.1.1 σ) = (!(proj c σ).1, (proj c σ).2) := by
  obtain ⟨h1, h2, h3⟩ := hd
  unfold proj
  rw [litEval_flip_same c.1, litEval_flip_ne c.2.1 h1.symm, litEval_flip_ne c.2.2 h2.symm]

theorem proj_flip_snd (c : Clause V) (hd : Distinct c) (σ : V → Bool) :
    proj c (flipVar c.2.1.1 σ) = ((proj c σ).1, !(proj c σ).2) := by
  obtain ⟨h1, h2, h3⟩ := hd
  unfold proj
  rw [litEval_flip_ne c.1 h1, litEval_flip_same c.2.1, litEval_flip_ne c.2.2 h3.symm]
  generalize litEval c.1 σ = a
  generalize litEval c.2.1 σ = b
  generalize litEval c.2.2 σ = d
  revert a b d
  decide

theorem card_fiber_of_flip (c : Clause V) (v : V) (g : Bool × Bool → Bool × Bool)
    (hg : ∀ σ, proj c (flipVar v σ) = g (proj c σ)) (hgg : ∀ p, g (g p) = p)
    (p : Bool × Bool) : (fiber c p).card = (fiber c (g p)).card := by
  apply Finset.card_nbij' (flipVar v) (flipVar v)
  · intro σ hσ
    simp only [fiber, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hσ ⊢
    rw [hg, hσ]
  · intro σ hσ
    simp only [fiber, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hσ ⊢
    rw [hg, hσ, hgg]
  · intro σ _
    exact flipVar_flipVar v σ
  · intro σ _
    exact flipVar_flipVar v σ

theorem card_fiber_fst (c : Clause V) (hd : Distinct c) (p : Bool × Bool) :
    (fiber c p).card = (fiber c (!p.1, p.2)).card :=
  card_fiber_of_flip c c.1.1 (fun p => (!p.1, p.2)) (proj_flip_fst c hd)
    (fun p => by obtain ⟨a, b⟩ := p; simp) p

theorem card_fiber_snd (c : Clause V) (hd : Distinct c) (p : Bool × Bool) :
    (fiber c p).card = (fiber c (p.1, !p.2)).card :=
  card_fiber_of_flip c c.2.1.1 (fun p => (p.1, !p.2)) (proj_flip_snd c hd)
    (fun p => by obtain ⟨a, b⟩ := p; simp) p

theorem card_univ_eq (c : Clause V) (hd : Distinct c) :
    Fintype.card (V → Bool) = 4 * (fiber c (false, false)).card := by
  have key : Fintype.card (V → Bool) = ∑ p : Bool × Bool, (fiber c p).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := proj c) (by intro x _; simp)
  have a1 : (fiber c (false, false)).card = (fiber c (true, false)).card :=
    card_fiber_fst c hd (false, false)
  have a2 : (fiber c (false, false)).card = (fiber c (false, true)).card :=
    card_fiber_snd c hd (false, false)
  have a3 : (fiber c (false, true)).card = (fiber c (true, true)).card :=
    card_fiber_fst c hd (false, true)
  rw [key]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  omega

/-! ### Each clause is satisfied by at least three quarters of all assignments -/

def satSet (c : Clause V) : Finset (V → Bool) :=
  Finset.univ.filter (fun σ => oxSat c σ = true)

theorem oxSat_iff (c : Clause V) (σ : V → Bool) :
    oxSat c σ = true ↔ ¬ proj c σ = (false, false) := by
  unfold oxSat proj
  generalize litEval c.1 σ = a
  generalize Bool.xor (litEval c.2.1 σ) (litEval c.2.2 σ) = x
  revert a x
  decide

theorem three_le (c : Clause V) (hd : Distinct c) :
    3 * Fintype.card (V → Bool) ≤ 4 * (satSet c).card := by
  have h1 : (satSet c).card + (Finset.univ.filter (fun σ => ¬ oxSat c σ = true)).card
      = Fintype.card (V → Bool) := by
    rw [← Finset.card_univ]
    first
      | exact Finset.filter_card_add_filter_neg_card_eq_card _
      | exact Finset.card_filter_add_card_filter_not _
  have h2 : (Finset.univ.filter (fun σ => ¬ oxSat c σ = true)).card
      = (fiber c (false, false)).card := by
    congr 1
    ext σ
    simp [fiber, oxSat_iff]
  have h3 := card_univ_eq c hd
  omega

theorem sum_ind (c : Clause V) :
    ∑ σ : V → Bool, (if oxSat c σ = true then 1 else 0) = (satSet c).card := by
  unfold satSet
  rw [Finset.card_filter]

theorem avg_aux : ∀ (ψ : List (Clause V)), (∀ c ∈ ψ, WellFormed c) →
    3 * ψ.length * Fintype.card (V → Bool) ≤ 4 * ∑ σ : V → Bool, oxCount ψ σ := by
  intro ψ
  induction ψ with
  | nil => intro _; simp
  | cons c ψ ih =>
    intro h
    have hc := three_le c (h c (by simp)).1
    have ih' := ih (fun d hd => h d (by simp [hd]))
    have hone : ∀ σ, oxCount (c :: ψ) σ
        = oxCount ψ σ + (if oxSat c σ = true then 1 else 0) := by
      intro σ
      simp [oxCount, List.countP_cons]
    have hsum : ∑ σ : V → Bool, oxCount (c :: ψ) σ
        = ∑ σ : V → Bool, oxCount ψ σ + (satSet c).card := by
      simp only [hone, Finset.sum_add_distrib, sum_ind]
    rw [hsum, List.length_cons]
    nlinarith [ih', hc]

theorem exists_three_quarters (ψ : List (Clause V)) (h : ∀ c ∈ ψ, WellFormed c) :
    ∃ σ : V → Bool, 3 * ψ.length ≤ 4 * oxCount ψ σ := by
  by_contra hne0
  have hne : ∀ σ : V → Bool, 4 * oxCount ψ σ < 3 * ψ.length :=
    fun σ => by
      by_contra hh
      exact hne0 ⟨σ, not_lt.mp hh⟩
  have hlt : ∑ σ : V → Bool, 4 * oxCount ψ σ < ∑ σ : V → Bool, 3 * ψ.length :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun σ _ => hne σ)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  have := avg_aux ψ h
  nlinarith [this, hlt]

/-- Averaging: `OPT_OX(ψ) ≥ (3/4) m_ψ`. -/
theorem three_mul_le_oxOpt (ψ : List (Clause V)) (h : ∀ c ∈ ψ, WellFormed c) :
    3 * ψ.length ≤ 4 * oxOpt ψ := by
  obtain ⟨σ, hσ⟩ := exists_three_quarters ψ h
  have := Finset.le_sup (f := oxCount ψ) (Finset.mem_univ σ)
  unfold oxOpt
  omega

theorem oxOpt_le_length (ψ : List (Clause V)) : oxOpt ψ ≤ ψ.length := by
  unfold oxOpt
  apply Finset.sup_le
  intro σ _
  unfold oxCount
  apply List.countP_le_length

/-! ### Replication -/

theorem orCount_rep3 (φ : List (Clause V)) (σ : V → Bool) :
    orCount (rep3 φ) σ = 3 * orCount φ σ := by
  unfold orCount rep3
  rw [List.countP_append, List.countP_append]
  omega

theorem length_rep3 (φ : List (Clause V)) : (rep3 φ).length = 3 * φ.length := by
  unfold rep3
  rw [List.length_append, List.length_append]
  omega

theorem dvd_length_rep3 (φ : List (Clause V)) : 3 ∣ (rep3 φ).length :=
  ⟨φ.length, length_rep3 φ⟩

theorem orOpt_rep3 (φ : List (Clause V)) : orOpt (rep3 φ) = 3 * orOpt φ := by
  apply le_antisymm
  · unfold orOpt
    apply Finset.sup_le
    intro σ _
    rw [orCount_rep3]
    have := Finset.le_sup (f := orCount φ) (Finset.mem_univ σ)
    omega
  · obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (V → Bool))
      Finset.univ_nonempty (orCount φ)
    have h1 := Finset.le_sup (f := orCount (rep3 φ)) (Finset.mem_univ σ)
    have h2 := orCount_rep3 φ σ
    unfold orOpt
    omega

theorem yes_rep3 {φ : List (Clause V)} (h : Yes φ) : Yes (rep3 φ) := by
  unfold Yes at *
  rw [orOpt_rep3, length_rep3, h]

theorem no_rep3 {φ : List (Clause V)} (h : No φ) : No (rep3 φ) := by
  obtain ⟨h0, h1⟩ := h
  unfold No
  rw [orOpt_rep3, length_rep3]
  constructor <;> omega

/-! ### The decision step -/

/-- Under the identity, the test `m ≤ 3 m_ψ` separates the YES and NO cases. -/
theorem separates (φ : List (Clause V)) (ψ : List (Clause W)) (hid : Identity φ ψ)
    (hψ : ∀ c ∈ ψ, WellFormed c) :
    (Yes φ → φ.length ≤ 3 * ψ.length) ∧ (No φ → ¬ φ.length ≤ 3 * ψ.length) := by
  have hlow := three_mul_le_oxOpt ψ hψ
  have hup := oxOpt_le_length ψ
  unfold Identity at hid
  constructor
  · intro hy
    unfold Yes at hy
    omega
  · intro hn
    obtain ⟨h0, h1⟩ := hn
    omega

/-- Main statement: for every `φ`, a constructed `ψ` satisfying the identity for the
replicated instance `rep3 φ` (whose length is divisible by 3) decides the promise. -/
theorem decide_promise (φ : List (Clause V)) (ψ : List (Clause W))
    (hid : Identity (rep3 φ) ψ) (hψ : ∀ c ∈ ψ, WellFormed c) :
    (Yes φ → (rep3 φ).length ≤ 3 * ψ.length) ∧ (No φ → ¬ (rep3 φ).length ≤ 3 * ψ.length) :=
  ⟨fun h => (separates (rep3 φ) ψ hid hψ).1 (yes_rep3 h),
   fun h => (separates (rep3 φ) ψ hid hψ).2 (no_rep3 h)⟩

end PNP.OrXor
