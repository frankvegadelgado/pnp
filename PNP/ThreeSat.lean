module

public import PNP.Semantics

@[expose] public section

/-!
# The reduction from 3SAT to MAX-XOROR

A 3SAT clause `x ∨ y ∨ z` on literals `x, y, z` is replaced by the three MAX-XOROR clauses
`x ∨ (¬y ⊕ a)`, `y ∨ (a ⊕ b)`, `z ∨ (¬y ⊕ b)` with `a, b` literals of two distinct fresh variables,
each of either sign (`sa, sb` below are the signs).

* `sat_gadget_value`: the maximum number of satisfied clauses over `a, b` is `3` when
  `x ∨ y ∨ z` holds and `2` otherwise, that is `2 + [x ∨ y ∨ z]`.
* `satGadget_distinct`, `psi_distinct`: if `x` and `y`, and `y` and `z`, are on different variables,
  every clause of the image `Ψ(Φ)` is on three distinct variables, whatever the signs.
* `psiVal_le`, `psi_exists_extension`, `psi_opt_identity`: `val(Ψ(Φ), τ) ≤ 2m + val(Φ, σ)` for the
  restriction `σ` of `τ`, every `σ` extends with equality, and `OPT(Ψ(Φ)) = 2m + OPT(Φ)`.
* `sat_iff_psi_sat`: `Φ` is satisfiable if and only if all `3m` clauses of `Ψ(Φ)` are satisfied by
  some assignment.
-/

namespace PNP.ThreeSat

open PNP.Gadget PNP.Semantics

/-- The three clauses satisfy `3` when `x ∨ y ∨ z` holds and `2` otherwise, at the best choice of
`a, b`. -/
theorem sat_gadget_value : ∀ x y z sa sb : Bool,
    (∀ a b : Bool,
      (x || ((!y) ^^ (a ^^ sa))).toNat + (y || ((a ^^ sa) ^^ (b ^^ sb))).toNat +
        (z || ((!y) ^^ (b ^^ sb))).toNat ≤ (if (x || y || z) = true then 3 else 2)) ∧
    ∃ a b : Bool,
      (x || ((!y) ^^ (a ^^ sa))).toNat + (y || ((a ^^ sa) ^^ (b ^^ sb))).toNat +
        (z || ((!y) ^^ (b ^^ sb))).toNat = (if (x || y || z) = true then 3 else 2) := by
  decide

/-- The negation of a literal. -/
def negLit {V : Type*} (l : V × Bool) : V × Bool := (l.1, !l.2)

/-- The three clauses `x ∨ (¬y ⊕ a)`, `y ∨ (a ⊕ b)`, `z ∨ (¬y ⊕ b)`. -/
def satGadgetClauses {V : Type*} (x y z a b : V × Bool) : List (Clause V) :=
  [(x, negLit y, a), (y, a, b), (z, negLit y, b)]

/-- If `x ≠ y`, `y ≠ z` as variables and `a, b` are on two distinct variables different from
`x, y, z`, the three clauses are `Distinct`. -/
theorem satGadget_distinct {V : Type*} (x y z a b : V × Bool)
    (hxy : x.1 ≠ y.1) (hyz : y.1 ≠ z.1) (hab : a.1 ≠ b.1)
    (hax : a.1 ≠ x.1) (hay : a.1 ≠ y.1) (hby : b.1 ≠ y.1) (hbz : b.1 ≠ z.1) :
    ∀ cl ∈ satGadgetClauses x y z a b, Distinct cl := by
  intro cl hcl
  simp [satGadgetClauses] at hcl
  rcases hcl with rfl | rfl | rfl
  · exact ⟨hxy, hax.symm, hay.symm⟩
  · exact ⟨hay.symm, hby.symm, hab⟩
  · exact ⟨hyz.symm, hbz.symm, hby.symm⟩

/-- The three clauses of `Ψ(Φ)` that replace clause `i` of `Φ`; the fresh literals are the fresh
variables `(i, 0)` and `(i, 1)` of `Target V m`, with signs `sg i 0` and `sg i 1`. -/
def psiBlock {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool) (i : Fin m) :
    List (Clause (Target V m)) :=
  satGadgetClauses (liftLit (Φ i).1) (liftLit (Φ i).2.1) (liftLit (Φ i).2.2)
    (freshLit m i 0 (sg i 0)) (freshLit m i 1 (sg i 1))

/-- Every block of `Ψ(Φ)` has three clauses. -/
theorem psiBlock_length {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (i : Fin m) : (psiBlock Φ sg i).length = 3 := rfl

/-- If every clause of `Φ` is on three distinct variables, so is every clause of `Ψ(Φ)`, whatever
the signs of the source literals and of the fresh literals. -/
theorem psi_distinct {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (hΦ : ∀ i, Distinct (Φ i)) :
    ∀ i, ∀ cl ∈ psiBlock Φ sg i, Distinct cl := by
  intro i
  obtain ⟨hxy, -, hyz⟩ := hΦ i
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  unfold psiBlock
  exact satGadget_distinct _ _ _ _ _
    (lift_ne_lift (Φ i).1 (Φ i).2.1 hxy) (lift_ne_lift (Φ i).2.1 (Φ i).2.2 hyz)
    (fresh_ne_fresh i h01 _ _) (fresh_ne_lift i 0 _ _) (fresh_ne_lift i 0 _ _)
    (fresh_ne_lift i 1 _ _) (fresh_ne_lift i 1 _ _)

/-- A 3SAT clause is worth `1` when one of its three literals is true. -/
def orClause {V : Type*} (σ : V → Bool) (c : Clause V) : ℕ :=
  (litVal σ c.1 || litVal σ c.2.1 || litVal σ c.2.2).toNat

/-- Number of clauses of the 3SAT instance `Φ` satisfied by `σ`. -/
def satVal {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (σ : V → Bool) : ℕ :=
  ∑ i : Fin m, orClause σ (Φ i)

/-- Number of clauses of block `i` of `Ψ(Φ)` satisfied by `τ`. -/
def psiBlockVal {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) (i : Fin m) : ℕ :=
  ((psiBlock Φ sg i).map (xorOrClause τ)).sum

/-- Number of clauses of `Ψ(Φ)` satisfied by `τ`. -/
def psiVal {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) : ℕ :=
  ∑ i : Fin m, psiBlockVal Φ sg τ i

/-- `o` is the optimum of the 3SAT instance `Φ`. -/
abbrev SatOpt {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (o : ℕ) : Prop :=
  IsGreatest (Set.range (satVal Φ)) o

/-- `o` is the optimum of the MAX-XOROR instance `Ψ(Φ)`. -/
abbrev PsiOpt {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool) (o : ℕ) :
    Prop :=
  IsGreatest (Set.range (psiVal Φ sg)) o

theorem orClause_le {V : Type*} (σ : V → Bool) (c : Clause V) : orClause σ c ≤ 1 := by
  unfold orClause
  cases (litVal σ c.1 || litVal σ c.2.1 || litVal σ c.2.2) <;> simp

private theorem xor_neg_aux : ∀ a b : Bool, (a ^^ !b) = !(a ^^ b) := by decide

theorem psiBlockVal_eq {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) (i : Fin m) :
    psiBlockVal Φ sg τ i =
      (litVal (restrict τ) (Φ i).1 ||
          ((!litVal (restrict τ) (Φ i).2.1) ^^ (τ (Sum.inr (i, 0)) ^^ sg i 0))).toNat +
        (litVal (restrict τ) (Φ i).2.1 ||
          ((τ (Sum.inr (i, 0)) ^^ sg i 0) ^^ (τ (Sum.inr (i, 1)) ^^ sg i 1))).toNat +
        (litVal (restrict τ) (Φ i).2.2 ||
          ((!litVal (restrict τ) (Φ i).2.1) ^^ (τ (Sum.inr (i, 1)) ^^ sg i 1))).toNat := by
  unfold psiBlockVal psiBlock satGadgetClauses
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xorOrClause, litVal,
    liftLit, freshLit, negLit, restrict, xor_neg_aux, Nat.add_zero, Nat.add_assoc]

/-- `val(Ψ(Φ), τ) ≤ 2m + val(Φ, σ)` for the restriction `σ` of `τ`. -/
theorem psiVal_le {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) : psiVal Φ sg τ ≤ 2 * m + satVal Φ (restrict τ) := by
  have h : ∀ i, psiBlockVal Φ sg τ i ≤ 2 + orClause (restrict τ) (Φ i) := by
    intro i
    have hg := (sat_gadget_value (litVal (restrict τ) (Φ i).1)
      (litVal (restrict τ) (Φ i).2.1) (litVal (restrict τ) (Φ i).2.2)
      (sg i 0) (sg i 1)).1 (τ (Sum.inr (i, 0))) (τ (Sum.inr (i, 1)))
    rw [psiBlockVal_eq]
    unfold orClause
    split_ifs at hg with hc
    · rw [hc]
      simp only [Bool.toNat_true]
      omega
    · rw [Bool.not_eq_true] at hc
      rw [hc]
      simp only [Bool.toNat_false]
      omega
  calc psiVal Φ sg τ = ∑ i : Fin m, psiBlockVal Φ sg τ i := rfl
    _ ≤ ∑ i : Fin m, (2 + orClause (restrict τ) (Φ i)) :=
        Finset.sum_le_sum (fun i _ => h i)
    _ = 2 * m + satVal Φ (restrict τ) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, satVal]
        ring

/-- Every assignment `σ` of `Φ` extends to an assignment of `Ψ(Φ)` of value `2m + val(Φ, σ)`. -/
theorem psi_exists_extension {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (σ : V → Bool) :
    ∃ τ : Target V m → Bool, restrict τ = σ ∧ psiVal Φ sg τ = 2 * m + satVal Φ σ := by
  have key := fun x y z sa sb : Bool => (sat_gadget_value x y z sa sb).2
  choose A B hAB using key
  let F : Fin m → Fin 3 → Bool := fun i =>
    ![A (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2) (sg i 0) (sg i 1),
      B (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2) (sg i 0) (sg i 1),
      false]
  let τ : Target V m → Bool := Sum.elim σ (fun p => F p.1 p.2)
  have hr : restrict τ = σ := rfl
  have h : ∀ i, psiBlockVal Φ sg τ i = 2 + orClause σ (Φ i) := by
    intro i
    have hg := hAB (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2)
      (sg i 0) (sg i 1)
    have e0 : τ (Sum.inr (i, 0)) =
        A (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2) (sg i 0) (sg i 1) := by
      rfl
    have e1 : τ (Sum.inr (i, 1)) =
        B (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2) (sg i 0) (sg i 1) := by
      rfl
    rw [psiBlockVal_eq, hr, e0, e1]
    unfold orClause
    split_ifs at hg with hc
    · rw [hc]
      simp only [Bool.toNat_true]
      omega
    · rw [Bool.not_eq_true] at hc
      rw [hc]
      simp only [Bool.toNat_false]
      omega
  refine ⟨τ, hr, ?_⟩
  calc psiVal Φ sg τ = ∑ i : Fin m, psiBlockVal Φ sg τ i := rfl
    _ = ∑ i : Fin m, (2 + orClause σ (Φ i)) := Finset.sum_congr rfl (fun i _ => h i)
    _ = 2 * m + satVal Φ σ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, satVal]
        ring

/-- `OPT(Ψ(Φ)) = 2m + OPT(Φ)`. -/
theorem psi_opt_identity {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    {o : ℕ} (ho : SatOpt Φ o) : PsiOpt Φ sg (2 * m + o) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := ho.1
    obtain ⟨τ, -, hτ⟩ := psi_exists_extension Φ sg σ
    exact ⟨τ, by rw [hτ, hσ]⟩
  · rintro _ ⟨τ, rfl⟩
    have h1 := psiVal_le Φ sg τ
    have h2 : satVal Φ (restrict τ) ≤ o := ho.2 ⟨restrict τ, rfl⟩
    omega

theorem satVal_le {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (σ : V → Bool) :
    satVal Φ σ ≤ m := by
  have h : satVal Φ σ ≤ ∑ _i : Fin m, 1 :=
    Finset.sum_le_sum (fun i _ => orClause_le σ (Φ i))
  simpa using h

/-- `Φ` is satisfiable if and only if some assignment satisfies all `3m` clauses of `Ψ(Φ)`. -/
theorem sat_iff_psi_sat {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool) :
    (∃ σ : V → Bool, satVal Φ σ = m) ↔ ∃ τ : Target V m → Bool, psiVal Φ sg τ = 3 * m := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨τ, -, hτ⟩ := psi_exists_extension Φ sg σ
    exact ⟨τ, by rw [hτ, hσ]; ring⟩
  · rintro ⟨τ, hτ⟩
    refine ⟨restrict τ, ?_⟩
    have h1 := psiVal_le Φ sg τ
    have h2 := satVal_le Φ (restrict τ)
    omega

end PNP.ThreeSat
