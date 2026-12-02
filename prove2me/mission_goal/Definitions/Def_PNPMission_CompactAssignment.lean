import Mathlib

namespace PNPMission

/-- A finite sparse Boolean assignment. This is an auxiliary witness format;
the mission's existing `bitsToAssignment` remains unchanged. -/
abbrev CompactAssignment := List (ℕ × Bool)

namespace CompactAssignment

/-- First-match lookup with the same `false` default used by the mission's
dense assignment reader. -/
def eval : CompactAssignment → ℕ → Bool
  | [], _ => false
  | (w, b) :: xs, v => if v = w then b else eval xs v

@[simp] theorem eval_nil (v : ℕ) : eval [] v = false := rfl

@[simp] theorem eval_cons_same (v : ℕ) (b : Bool) (xs : CompactAssignment) :
    eval ((v, b) :: xs) v = b := by
  simp [eval]

theorem eval_cons_ne {v w : ℕ} (h : v ≠ w) (b : Bool) (xs : CompactAssignment) :
    eval ((w, b) :: xs) v = eval xs v := by
  simp [eval, h]

def set (a : CompactAssignment) (v : ℕ) (b : Bool) : CompactAssignment :=
  (v, b) :: a

@[simp] theorem eval_set (a : CompactAssignment) (v : ℕ) (b : Bool) :
    eval (set a v b) v = b := by
  simp [set]

theorem eval_set_ne (a : CompactAssignment) {v w : ℕ} (h : w ≠ v) (b : Bool) :
    eval (set a v b) w = eval a w := by
  simp [set, eval, h]

def restrict (σ : ℕ → Bool) (vs : List ℕ) : CompactAssignment :=
  vs.map fun v => (v, σ v)

theorem eval_restrict_of_mem (σ : ℕ → Bool) :
    ∀ {vs : List ℕ} {v : ℕ}, v ∈ vs → eval (restrict σ vs) v = σ v := by
  intro vs v hv
  induction vs with
  | nil => simp at hv
  | cons w ws ih =>
    simp only [List.mem_cons] at hv
    cases hv with
    | inl h => subst h; simp [restrict]
    | inr h =>
      by_cases e : v = w
      · subst e; simp [restrict]
      · show eval ((w, σ w) :: restrict σ ws) v = σ v
        rw [eval_cons_ne e]
        exact ih h

end CompactAssignment

end PNPMission
