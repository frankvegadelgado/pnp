module

public import Mathlib

@[expose] public section

/-!
# Weighted MAX CSP over `{x ∨ y, ¬x}` and its violated weight

Instances of `MAX CSP({x ∨ y, ¬x})` with nonnegative-or-arbitrary rational clause weights,
their optimum `OPT_w(Ψ)`, the minimum violated weight `Viol(Ψ) = K - OPT_w(Ψ)` and the
complement of the BHZ promise.
-/

set_option linter.unusedSectionVars false

namespace PNP.Violation

/-- The two clause types of `MAX CSP({x ∨ y, ¬x})`. -/
inductive Clause (X : Type*) where
  | or (x y : X)
  | neg (x : X)

/-- Truth value of a clause under an assignment. -/
def Clause.eval {X : Type*} (a : X → Bool) : Clause X → Bool
  | .or x y => a x || a y
  | .neg x => !a x

/-- A weighted instance. -/
structure Inst (X ι : Type*) where
  clause : ι → Clause X
  weight : ι → ℚ

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]

/-- Total weight `K`. -/
def Inst.total (Ψ : Inst X ι) : ℚ := ∑ i, Ψ.weight i

/-- Satisfied weight of an assignment. -/
def Inst.value (Ψ : Inst X ι) (a : X → Bool) : ℚ :=
  ∑ i, if (Ψ.clause i).eval a = true then Ψ.weight i else 0

/-- Violated weight of an assignment. -/
def Inst.violated (Ψ : Inst X ι) (a : X → Bool) : ℚ :=
  ∑ i, if (Ψ.clause i).eval a = true then 0 else Ψ.weight i

/-- `OPT_w(Ψ)`: the maximum satisfied weight. -/
def Inst.opt (Ψ : Inst X ι) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty Ψ.value

/-- `Viol(Ψ) = K - OPT_w(Ψ)`. -/
def Inst.viol (Ψ : Inst X ι) : ℚ := Ψ.total - Ψ.opt

theorem value_add_violated (Ψ : Inst X ι) (a : X → Bool) :
    Ψ.value a + Ψ.violated a = Ψ.total := by
  unfold Inst.value Inst.violated Inst.total
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases h : (Ψ.clause i).eval a <;> simp

theorem exists_opt (Ψ : Inst X ι) : ∃ a, Ψ.opt = Ψ.value a := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := X → Bool)) Ψ.value
  exact ⟨a, ha⟩

theorem value_le_opt (Ψ : Inst X ι) (a : X → Bool) : Ψ.value a ≤ Ψ.opt :=
  Finset.le_sup' Ψ.value (Finset.mem_univ a)

/-- `Viol(Ψ)` is the minimum violated weight over all assignments. -/
theorem viol_eq_min (Ψ : Inst X ι) :
    (∃ a, Ψ.viol = Ψ.violated a) ∧ ∀ a, Ψ.viol ≤ Ψ.violated a := by
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha⟩ := exists_opt Ψ
    refine ⟨a, ?_⟩
    unfold Inst.viol
    rw [ha]
    linarith [value_add_violated Ψ a]
  · intro a
    unfold Inst.viol
    linarith [value_add_violated Ψ a, value_le_opt Ψ a]

/-- The complement of the BHZ promise: completeness `OPT ≥ cK` becomes
`Viol ≤ (1-c)K`, and soundness `OPT ≤ sK` becomes `Viol ≥ (1-s)K`. -/
theorem promise_complement (Ψ : Inst X ι) (c s : ℚ) :
    (c * Ψ.total ≤ Ψ.opt ↔ Ψ.viol ≤ (1 - c) * Ψ.total) ∧
    (Ψ.opt ≤ s * Ψ.total ↔ (1 - s) * Ψ.total ≤ Ψ.viol) := by
  unfold Inst.viol
  constructor <;> constructor <;> intro h <;> nlinarith [h]

end PNP.Violation
