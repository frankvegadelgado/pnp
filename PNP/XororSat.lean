module

public import PNP.ThreeSat

@[expose] public section

/-!
# The reduction from MAX-XOROR to MAX-E3SAT

A MAX-XOROR clause `x ∨ (y ⊕ z)` on literals `x, y, z` is replaced by the two 3SAT clauses
`x ∨ y ∨ z` and `x ∨ ¬y ∨ ¬z` on the same variables; no fresh variables are introduced.

* `xsat_gadget_value`: for every assignment, the number of satisfied clauses of the pair is
  `1 + [x ∨ (y ⊕ z)]`.
* `xsat_distinct`: if every clause of `Ψ` is on three distinct variables, so is every clause of the
  image `Φ(Ψ)`.
* `xsatVal_eq`, `xsat_opt_identity`, `xor_sat_iff_xsat_sat`: `val(Φ(Ψ), σ) = m + val(Ψ, σ)` for
  every assignment `σ`, `OPT(Φ(Ψ)) = m + OPT(Ψ)`, and all `m` clauses of `Ψ` are satisfiable
  if and only if all `2m` clauses of `Φ(Ψ)` are.
* `xsat_completeness`, `xsat_soundness`, `xsat_threshold`: `OPT(Ψ) ≥ (1 - ε)m` gives
  `OPT(Φ(Ψ)) ≥ (1 - ε/2)·2m`, `OPT(Ψ) ≤ (3/4 + ε)m` gives `OPT(Φ(Ψ)) ≤ (7/8 + ε/2)·2m`,
  and `(1 + (3/4 + ε))/2 = 7/8 + ε/2`.
* `xsat_ratio`, `xsat_ratio_sat`: an assignment satisfying at least `ρ·OPT(Φ(Ψ))` clauses of
  `Φ(Ψ)` satisfies at least `ρ(m + OPT(Ψ)) - m` clauses of `Ψ`, which is `(2ρ - 1)m` when `Ψ` is
  satisfiable.
-/

namespace PNP.XororSat

open PNP.Gadget PNP.Semantics PNP.ThreeSat

/-- The two clauses satisfy `1 + [x ∨ (y ⊕ z)]`. -/
theorem xsat_gadget_value : ∀ x y z : Bool,
    (x || y || z).toNat + (x || !y || !z).toNat = 1 + (x || (y ^^ z)).toNat := by
  decide

/-- The two 3SAT clauses `x ∨ y ∨ z` and `x ∨ ¬y ∨ ¬z`. -/
def xsatGadgetClauses {V : Type*} (c : Clause V) : List (Clause V) :=
  [c, (c.1, negLit c.2.1, negLit c.2.2)]

/-- The pair has two clauses. -/
theorem xsatGadget_length {V : Type*} (c : Clause V) : (xsatGadgetClauses c).length = 2 := rfl

/-- If `c` is on three distinct variables, so are both clauses of the pair. -/
theorem xsatGadget_distinct {V : Type*} (c : Clause V) (hc : Distinct c) :
    ∀ cl ∈ xsatGadgetClauses c, Distinct cl := by
  intro cl hcl
  simp [xsatGadgetClauses] at hcl
  rcases hcl with rfl | rfl
  · exact hc
  · exact hc

/-- Every clause of the image `Φ(Ψ)` is on three distinct variables when every clause of `Ψ` is. -/
theorem xsat_distinct {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (hΨ : ∀ i, Distinct (Ψ i)) :
    ∀ i, ∀ cl ∈ xsatGadgetClauses (Ψ i), Distinct cl :=
  fun i => xsatGadget_distinct (Ψ i) (hΨ i)

/-- Number of clauses of the MAX-XOROR instance `Ψ` satisfied by `σ`. -/
def xorVal {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (σ : V → Bool) : ℕ :=
  ∑ i : Fin m, xorOrClause σ (Ψ i)

/-- Number of clauses of the 3SAT image `Φ(Ψ)` satisfied by `σ`. -/
def xsatVal {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (σ : V → Bool) : ℕ :=
  ∑ i : Fin m, ((xsatGadgetClauses (Ψ i)).map (orClause σ)).sum

/-- `o` is the optimum of the MAX-XOROR instance `Ψ`. -/
abbrev XorOpt {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (o : ℕ) : Prop :=
  IsGreatest (Set.range (xorVal Ψ)) o

/-- `o` is the optimum of the 3SAT image `Φ(Ψ)`. -/
abbrev XsatOpt {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (o : ℕ) : Prop :=
  IsGreatest (Set.range (xsatVal Ψ)) o

private theorem neg_lit_val {V : Type*} (σ : V → Bool) (l : V × Bool) :
    litVal σ (negLit l) = !litVal σ l := by
  unfold litVal negLit
  cases σ l.1 <;> cases l.2 <;> rfl

/-- `val(Φ(Ψ), σ) = m + val(Ψ, σ)` for every assignment `σ`. -/
theorem xsatVal_eq {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (σ : V → Bool) :
    xsatVal Ψ σ = m + xorVal Ψ σ := by
  have h : ∀ i, ((xsatGadgetClauses (Ψ i)).map (orClause σ)).sum = 1 + xorOrClause σ (Ψ i) := by
    intro i
    simp only [xsatGadgetClauses, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      orClause, xorOrClause, neg_lit_val, Nat.add_zero]
    exact xsat_gadget_value _ _ _
  unfold xsatVal xorVal
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib]
  simp

theorem xorVal_le {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (σ : V → Bool) :
    xorVal Ψ σ ≤ m := by
  have h : xorVal Ψ σ ≤ ∑ _i : Fin m, 1 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    unfold xorOrClause
    cases (litVal σ (Ψ i).1 || (litVal σ (Ψ i).2.1 ^^ litVal σ (Ψ i).2.2)) <;> simp
  simpa using h

/-- `OPT(Φ(Ψ)) = m + OPT(Ψ)`. -/
theorem xsat_opt_identity {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) {o : ℕ}
    (ho : XorOpt Ψ o) : XsatOpt Ψ (m + o) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := ho.1
    exact ⟨σ, by rw [xsatVal_eq, hσ]⟩
  · rintro _ ⟨σ, rfl⟩
    have h : xorVal Ψ σ ≤ o := ho.2 ⟨σ, rfl⟩
    rw [xsatVal_eq]
    omega

/-- All `m` clauses of `Ψ` are simultaneously satisfiable if and only if all `2m` clauses of
`Φ(Ψ)` are. -/
theorem xor_sat_iff_xsat_sat {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) :
    (∃ σ : V → Bool, xorVal Ψ σ = m) ↔ ∃ σ : V → Bool, xsatVal Ψ σ = 2 * m := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, by rw [xsatVal_eq, hσ]; ring⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    rw [xsatVal_eq] at hσ
    omega

/-- If at most a fraction `3/4 + ε` of the `m` clauses of `Ψ` can be satisfied, at most a fraction
`7/8 + ε/2` of the `2m` clauses of `Φ(Ψ)` can be satisfied. -/
theorem xsat_soundness {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) {o O : ℕ} (ε : ℚ)
    (ho : XorOpt Ψ o) (hO : XsatOpt Ψ O) (h : (o : ℚ) ≤ (3 / 4 + ε) * (m : ℚ)) :
    (O : ℚ) ≤ (7 / 8 + ε / 2) * ((2 * m : ℕ) : ℚ) := by
  have hOeq : O = m + o := IsGreatest.unique hO (xsat_opt_identity Ψ ho)
  have hOq : (O : ℚ) = (m : ℚ) + (o : ℚ) := by exact_mod_cast hOeq
  rw [hOq]
  push_cast
  linarith

/-- If at least a fraction `1 - ε` of the `m` clauses of `Ψ` can be satisfied, at least a fraction
`1 - ε/2` of the `2m` clauses of `Φ(Ψ)` can be satisfied. -/
theorem xsat_completeness {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) {o O : ℕ} (ε : ℚ)
    (ho : XorOpt Ψ o) (hO : XsatOpt Ψ O) (h : (1 - ε) * (m : ℚ) ≤ (o : ℚ)) :
    (1 - ε / 2) * ((2 * m : ℕ) : ℚ) ≤ (O : ℚ) := by
  have hOeq : O = m + o := IsGreatest.unique hO (xsat_opt_identity Ψ ho)
  have hOq : (O : ℚ) = (m : ℚ) + (o : ℚ) := by exact_mod_cast hOeq
  rw [hOq]
  push_cast
  linarith

/-- The soundness `s` of MAX-XOROR becomes `(1 + s)/2`; at `s = 3/4 + ε` this is `7/8 + ε/2`. -/
theorem xsat_threshold (ε : ℚ) : (1 + (3 / 4 + ε)) / 2 = 7 / 8 + ε / 2 := by
  ring

/-- An assignment satisfying at least `ρ·OPT(Φ(Ψ))` clauses of `Φ(Ψ)` satisfies at least
`ρ(m + OPT(Ψ)) - m` clauses of `Ψ`. -/
theorem xsat_ratio {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) {o : ℕ} (ρ : ℚ)
    (σ : V → Bool) (h : ρ * ((m + o : ℕ) : ℚ) ≤ (xsatVal Ψ σ : ℚ)) :
    ρ * ((m + o : ℕ) : ℚ) - (m : ℚ) ≤ (xorVal Ψ σ : ℚ) := by
  have he : (xsatVal Ψ σ : ℚ) = (m : ℚ) + (xorVal Ψ σ : ℚ) := by
    exact_mod_cast xsatVal_eq Ψ σ
  linarith

/-- An assignment satisfying at least `ρ·2m` clauses of `Φ(Ψ)` satisfies at least `(2ρ - 1)m`
clauses of `Ψ`; when `Ψ` is satisfiable, `2m = OPT(Φ(Ψ))` and `m = OPT(Ψ)`. -/
theorem xsat_ratio_sat {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (ρ : ℚ) (σ : V → Bool)
    (h : ρ * ((2 * m : ℕ) : ℚ) ≤ (xsatVal Ψ σ : ℚ)) :
    (2 * ρ - 1) * (m : ℚ) ≤ (xorVal Ψ σ : ℚ) := by
  have he : (xsatVal Ψ σ : ℚ) = (m : ℚ) + (xorVal Ψ σ : ℚ) := by
    exact_mod_cast xsatVal_eq Ψ σ
  push_cast at h
  linarith

end PNP.XororSat
