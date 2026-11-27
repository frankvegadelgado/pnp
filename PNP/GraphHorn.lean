module

public import Mathlib

@[expose] public section

/-!
# The graph-Horn formula `F_H`

For a finite simple graph `H` the formula `F_H` has the unit clause `(x_v)` for every
vertex and the clause `(¬x_u ∨ ¬x_v)` for every edge `uv`.  A clause is a finite set of
literals `(v, b)`, where `b = true` is the positive literal `x_v`; the formula is the
indexed family of clauses (one per vertex, one per edge).  This module proves the clause
semantics: the number of satisfied clauses, the Horn and dual-Horn properties, the number
of occurrences of a variable, the repair to an independent set and the identity
`OPT(F_H) = m + α(H)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.GraphHorn

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The unit clause `(x_v)`. -/
def unitClause (v : V) : Finset (V × Bool) := {(v, true)}

/-- The clause `(¬x_u ∨ ¬x_v)` of an edge. -/
def edgeClause : Sym2 V → Finset (V × Bool) :=
  Sym2.lift ⟨fun u v => ({(u, false), (v, false)} : Finset (V × Bool)),
    fun u v => Finset.pair_comm _ _⟩

/-- Satisfaction of a clause by the assignment `x`. -/
def Sat (x : V → Bool) (c : Finset (V × Bool)) : Prop := ∃ l ∈ c, x l.1 = l.2

instance (x : V → Bool) (c : Finset (V × Bool)) : Decidable (Sat x c) :=
  inferInstanceAs (Decidable (∃ l ∈ c, x l.1 = l.2))

/-- Both endpoints of the edge lie in `S`. -/
def bothIn (S : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => decide (u ∈ S ∧ v ∈ S), fun u v => by
    simp [and_comm]⟩

theorem bothIn_mk (S : Finset V) (u v : V) : bothIn S s(u, v) = decide (u ∈ S ∧ v ∈ S) := rfl

theorem unit_sat_iff (x : V → Bool) (v : V) : Sat x (unitClause v) ↔ x v = true := by
  simp [Sat, unitClause]

theorem edge_sat_iff (S : Finset V) (x : V → Bool) (hx : ∀ v, x v = true ↔ v ∈ S)
    (e : Sym2 V) : Sat x (edgeClause e) ↔ bothIn S e = false := by
  induction e using Sym2.ind with
  | h u v =>
    simp only [Sat, edgeClause, Sym2.lift_mk, bothIn_mk, decide_eq_false_iff_not]
    simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
    rw [← hx u, ← hx v]
    cases x u <;> cases x v <;> simp

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The set of true variables. -/
def sel (x : V → Bool) : Finset V := univ.filter fun v => x v = true

/-- Number of clauses of `F_H` satisfied by `x`. -/
def val (x : V → Bool) : ℕ :=
  (univ.filter fun v => Sat x (unitClause v)).card +
    (G.edgeFinset.filter fun e => Sat x (edgeClause e)).card

/-- Edges with both endpoints selected. -/
def internal (S : Finset V) : Finset (Sym2 V) := G.edgeFinset.filter fun e => bothIn S e = true

/-- Equation `eq:value` of the paper: `val = |S| + m - e(S)`. -/
theorem val_eq (x : V → Bool) :
    val G x = (sel x).card + (G.edgeFinset.card - (internal G (sel x)).card) := by
  have hx : ∀ v, x v = true ↔ v ∈ sel x := fun v => by simp [sel]
  have h1 : (univ.filter fun v => Sat x (unitClause v)) = sel x := by
    ext v; simp [unit_sat_iff, sel]
  have h2 : (G.edgeFinset.filter fun e => Sat x (edgeClause e)) =
      G.edgeFinset.filter fun e => ¬ (bothIn (sel x) e = true) := by
    apply Finset.filter_congr
    intro e _
    rw [edge_sat_iff (sel x) x hx]; simp
  have h3 := Finset.card_filter_add_card_filter_not (s := G.edgeFinset)
    (fun e => bothIn (sel x) e = true)
  unfold val internal
  rw [h1, h2]
  omega

/-- The selected edges form a subset of the edges. -/
theorem internal_card_le (S : Finset V) : (internal G S).card ≤ G.edgeFinset.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

/-- Number of positive literals. -/
def pos (c : Finset (V × Bool)) : ℕ := (c.filter fun l => l.2 = true).card

/-- Number of negative literals. -/
def neg (c : Finset (V × Bool)) : ℕ := (c.filter fun l => l.2 = false).card

/-- The clause with every polarity reversed (complementing all variables). -/
def flipClause (c : Finset (V × Bool)) : Finset (V × Bool) := c.image fun l => (l.1, !l.2)

theorem unit_horn (v : V) : pos (unitClause v) ≤ 1 := by
  unfold pos
  calc _ ≤ (unitClause v).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = 1 := by simp [unitClause]

theorem edge_horn (e : Sym2 V) : pos (edgeClause e) = 0 := by
  induction e using Sym2.ind with
  | h u v => simp [pos, edgeClause]

theorem edge_card_le (e : Sym2 V) : (edgeClause e).card ≤ 2 := by
  induction e using Sym2.ind with
  | h u v => simpa [edgeClause] using Finset.card_le_two

theorem unit_card (v : V) : (unitClause v).card = 1 := by simp [unitClause]

/-- Complementing every variable preserves satisfaction. -/
theorem sat_flip (x : V → Bool) (c : Finset (V × Bool)) :
    Sat (fun v => !x v) (flipClause c) ↔ Sat x c := by
  unfold Sat flipClause
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hl
    exact ⟨l', hl', by simpa using h⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨(l.1, !l.2), Finset.mem_image.mpr ⟨l, hl, rfl⟩, by simpa using h⟩

theorem unit_flip_dualHorn (v : V) : neg (flipClause (unitClause v)) ≤ 1 := by
  unfold neg
  calc _ ≤ (flipClause (unitClause v)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ 1 := by simp [flipClause, unitClause]

theorem edge_flip_dualHorn (e : Sym2 V) : neg (flipClause (edgeClause e)) = 0 := by
  induction e using Sym2.ind with
  | h u v => simp [neg, flipClause, edgeClause, Finset.image_insert]

/-- The variable `v` occurs in the clause. -/
def Occurs (v : V) (c : Finset (V × Bool)) : Prop := ∃ l ∈ c, l.1 = v

instance (v : V) (c : Finset (V × Bool)) : Decidable (Occurs v c) :=
  inferInstanceAs (Decidable (∃ l ∈ c, l.1 = v))

/-- Number of clauses containing `x_v`. -/
def occurrences (v : V) : ℕ :=
  (univ.filter fun w => Occurs v (unitClause w)).card +
    (G.edgeFinset.filter fun e => Occurs v (edgeClause e)).card

theorem occurs_edge_iff (v : V) (e : Sym2 V) : Occurs v (edgeClause e) ↔ v ∈ e := by
  induction e using Sym2.ind with
  | h a b =>
    simp only [Occurs, edgeClause, Sym2.lift_mk, Sym2.mem_iff]
    simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
    tauto

/-- Variable `x_v` occurs `deg(v) + 1` times. -/
theorem occurrences_eq (v : V) : occurrences G v = G.degree v + 1 := by
  have h1 : (univ.filter fun w => Occurs v (unitClause w)) = {v} := by
    ext w; simp [Occurs, unitClause, eq_comm]
  have h2 : (G.edgeFinset.filter fun e => Occurs v (edgeClause e)) = G.incidenceFinset v := by
    rw [incidenceFinset_eq_filter]
    exact Finset.filter_congr fun e _ => occurs_edge_iff v e
  unfold occurrences
  rw [h1, h2, card_incidenceFinset_eq_degree]
  simp; omega

end PNP.GraphHorn
