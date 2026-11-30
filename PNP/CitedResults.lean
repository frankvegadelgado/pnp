module

public import PNP.Semantics

@[expose] public section

/-!
# Cited results and the hypothesis of Theorem `thm:main`

Variables are natural numbers. Polynomial running time and NP-hardness are not modelled in Lean;
the objects below carry only the combinatorial content of the statements.

* `NaeRatio ρ A`: the approximation guarantee of Brakensiek, Huang, Potechin and Zwick
  (Theorem `thm:alg`): the assignment `A m Φ` of every MAX NAE-3SAT instance `Φ` on distinct
  variables has value at least `ρ·OPT(Φ)`. That `A` is computable in polynomial time, and that
  `ρ ≈ 0.9089`, are the cited content.
* `GapReduction Form Sat y n`: the MAX-XOROR Gap-Hardness Hypothesis on `F`: instances `Ξ(Φ_f)`
  with `OPT ≥ y|Ξ|` if `f` is satisfiable and `OPT ≤ n|Ξ|` otherwise. That the map is a
  polynomial-time many-one reduction is the open condition.
* `main_decides`: the combinatorial core of Theorem `thm:main`.
-/

namespace PNP.Cited

open PNP.Gadget PNP.Semantics

/-- The guarantee of an assignment-producing map `A` on MAX NAE-3SAT instances on distinct variables. -/
def NaeRatio (ρ : ℚ) (A : ∀ m : ℕ, (Fin m → Clause ℕ) → (ℕ → Bool)) : Prop :=
  ∀ (m : ℕ) (Φ : Fin m → Clause ℕ), (∀ i, Distinct (Φ i)) →
    ∀ o, NaeOpt Φ o → ρ * (o : ℚ) ≤ (naeVal Φ (A m Φ) : ℚ)

/-- A gap reduction from `Form` (with satisfiability predicate `Sat`) into the family `F`. -/
structure GapReduction (Form : Type*) (Sat : Form → Prop) (y n : ℚ) where
  size : Form → ℕ
  size_pos : ∀ f, 0 < size f
  inst : (f : Form) → Fin (size f) → Clause ℕ
  signs : (f : Form) → Fin (size f) → Fin 3 → Bool
  distinct : ∀ f i, Distinct (inst f i)
  complete : ∀ f, Sat f → ∀ O, XiOpt (inst f) (signs f) O →
    y * ((4 * size f : ℕ) : ℚ) ≤ (O : ℚ)
  sound : ∀ f, ¬ Sat f → ∀ O, XiOpt (inst f) (signs f) O →
    (O : ℚ) ≤ n * ((4 * size f : ℕ) : ℚ)

/-- Theorem `thm:main`, combinatorial core: if `n < 0.977·y`, an assignment-producing map of ratio
`ρ ≥ 0.908` on MAX NAE-3SAT and a gap reduction into `F` give, for every `f`, an assignment `τ` of
`Ξ(Φ_f)` such that `f` is satisfiable exactly when `τ` has value at least `0.977·y·|Ξ|`. -/
theorem main_decides {Form : Type*} {Sat : Form → Prop} {y n : ℚ}
    (hgap : n < 977 / 1000 * y) (R : GapReduction Form Sat y n) {ρ : ℚ}
    (hρ : 908 / 1000 ≤ ρ) {A : ∀ m : ℕ, (Fin m → Clause ℕ) → (ℕ → Bool)}
    (hA : NaeRatio ρ A) (f : Form) :
    ∃ τ : Target ℕ (R.size f) → Bool,
      (Sat f ↔ (977 / 1000 : ℚ) * y * ((4 * R.size f : ℕ) : ℚ) ≤
        (xiVal (R.inst f) (R.signs f) τ : ℚ)) := by
  obtain ⟨o, ho⟩ := exists_naeOpt (R.inst f)
  have hO := opt_identity (R.inst f) (R.signs f) ho
  obtain ⟨τ, -, hτ⟩ := ratio_on_image (R.inst f) (R.signs f) ρ hρ
    (A (R.size f) (R.inst f)) o (3 * R.size f + o) ho hO
    (hA (R.size f) (R.inst f) (R.distinct f) o ho)
  have hZ : (0 : ℚ) < ((4 * R.size f : ℕ) : ℚ) :=
    Nat.cast_pos.2 (by have := R.size_pos f; omega)
  have hle : (xiVal (R.inst f) (R.signs f) τ : ℚ) ≤ ((3 * R.size f + o : ℕ) : ℚ) :=
    Nat.cast_le.2 (hO.2 ⟨τ, rfl⟩)
  refine ⟨τ, ?_⟩
  constructor
  · intro hs
    have hc := R.complete f hs (3 * R.size f + o) hO
    have h1 := mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℚ) ≤ 977 / 1000)
    nlinarith
  · intro h
    by_contra hs
    have hsd := R.sound f hs (3 * R.size f + o) hO
    nlinarith [mul_pos (sub_pos.2 hgap) hZ]

end PNP.Cited
