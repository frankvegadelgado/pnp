module

public import PNP.Gadget

@[expose] public section

/-!
# Instances, values and optima; Lemma `lem:comp` and Proposition `prop:ratio`

A literal `(v, s)` has value `σ v ^^ s` under the assignment `σ`. A clause of MAX NAE-3SAT is
satisfied when its three literal values are not all equal. A clause `(ℓ₁, ℓ₂, ℓ₃)` of MAX-XOROR is
satisfied when `ℓ₁ ∨ (ℓ₂ ⊕ ℓ₃)` holds. `Ξ(Φ)` is the list of blocks `xiBlock Φ sg i`
(`PNP.Gadget`).

* `xiVal_le`, `exists_extension`, `opt_identity`: Lemma `lem:comp` (1), (2), (3).
* `ratio_on_image`: Proposition `prop:ratio`, for an assignment `σ` of `Φ` of ratio `ρ ≥ 0.908`.
-/

namespace PNP.Semantics

open PNP.Gadget

/-- Value of the literal `(v, s)` under `σ`. -/
def litVal {V : Type*} (σ : V → Bool) (l : V × Bool) : Bool := σ l.1 ^^ l.2

/-- A clause of MAX NAE-3SAT is worth `1` when its three literal values are not all equal. -/
def naeClause {V : Type*} (σ : V → Bool) (c : Clause V) : ℕ :=
  if litVal σ c.1 = litVal σ c.2.1 ∧ litVal σ c.2.1 = litVal σ c.2.2 then 0 else 1

/-- Number of clauses of the MAX NAE-3SAT instance `Φ` satisfied by `σ`. -/
def naeVal {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (σ : V → Bool) : ℕ :=
  ∑ i : Fin m, naeClause σ (Φ i)

/-- A clause `(ℓ₁, ℓ₂, ℓ₃)` of MAX-XOROR is worth `1` when `ℓ₁ ∨ (ℓ₂ ⊕ ℓ₃)` holds. -/
def xorOrClause {W : Type*} (τ : W → Bool) (c : Clause W) : ℕ :=
  (litVal τ c.1 || (litVal τ c.2.1 ^^ litVal τ c.2.2)).toNat

/-- Number of clauses of block `i` of `Ξ(Φ)` satisfied by `τ`. -/
def xiBlockVal {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) (i : Fin m) : ℕ :=
  ((xiBlock Φ sg i).map (xorOrClause τ)).sum

/-- Number of clauses of `Ξ(Φ)` satisfied by `τ`. -/
def xiVal {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) : ℕ :=
  ∑ i : Fin m, xiBlockVal Φ sg τ i

/-- The restriction of an assignment of `Ξ(Φ)` to the variables of `Φ`. -/
def restrict {V : Type*} {m : ℕ} (τ : Target V m → Bool) : V → Bool := fun v => τ (Sum.inl v)

/-- `o` is the optimum of the MAX NAE-3SAT instance `Φ`. -/
abbrev NaeOpt {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (o : ℕ) : Prop :=
  IsGreatest (Set.range (naeVal Φ)) o

/-- `o` is the optimum of the MAX-XOROR instance `Ξ(Φ)`. -/
abbrev XiOpt {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool) (o : ℕ) :
    Prop :=
  IsGreatest (Set.range (xiVal Φ sg)) o

theorem naeVal_le {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (σ : V → Bool) :
    naeVal Φ σ ≤ m := by
  have h : naeVal Φ σ ≤ ∑ _i : Fin m, 1 := by
    unfold naeVal
    apply Finset.sum_le_sum
    intro i _
    unfold naeClause
    split_ifs <;> omega
  simpa using h

private theorem xor_not_aux : ∀ a b : Bool, (a ^^ !b) = !(a ^^ b) := by decide

theorem xiBlockVal_eq {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) (i : Fin m) :
    xiBlockVal Φ sg τ i =
      ((τ (Sum.inr (i, 0)) ^^ sg i 0) ||
          (litVal (restrict τ) (Φ i).1 ^^ litVal (restrict τ) (Φ i).2.1)).toNat +
        ((τ (Sum.inr (i, 1)) ^^ sg i 1) ||
          (litVal (restrict τ) (Φ i).2.1 ^^ litVal (restrict τ) (Φ i).2.2)).toNat +
        ((τ (Sum.inr (i, 2)) ^^ sg i 2) ||
          (litVal (restrict τ) (Φ i).2.2 ^^ litVal (restrict τ) (Φ i).1)).toNat +
        ((!(τ (Sum.inr (i, 2)) ^^ sg i 2)) ||
          ((τ (Sum.inr (i, 0)) ^^ sg i 0) ^^ (τ (Sum.inr (i, 1)) ^^ sg i 1))).toNat := by
  unfold xiBlockVal xiBlock gadgetClauses
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xorOrClause, litVal,
    liftLit, freshLit, restrict, xor_not_aux, Nat.add_zero, Nat.add_assoc]

/-- Lemma `lem:comp` (1): `val(Ξ(Φ), τ) ≤ 3m + val(Φ, σ)` for the restriction `σ` of `τ`. -/
theorem xiVal_le {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) : xiVal Φ sg τ ≤ 3 * m + naeVal Φ (restrict τ) := by
  have h : ∀ i, xiBlockVal Φ sg τ i ≤ 3 + naeClause (restrict τ) (Φ i) := by
    intro i
    have hg := (PNP.Gadget.nae_gadget_value (litVal (restrict τ) (Φ i).1)
      (litVal (restrict τ) (Φ i).2.1) (litVal (restrict τ) (Φ i).2.2)
      (sg i 0) (sg i 1) (sg i 2)).1 (τ (Sum.inr (i, 0))) (τ (Sum.inr (i, 1)))
      (τ (Sum.inr (i, 2)))
    rw [xiBlockVal_eq]
    unfold naeClause
    split_ifs at hg ⊢ <;> omega
  calc xiVal Φ sg τ = ∑ i : Fin m, xiBlockVal Φ sg τ i := rfl
    _ ≤ ∑ i : Fin m, (3 + naeClause (restrict τ) (Φ i)) :=
        Finset.sum_le_sum (fun i _ => h i)
    _ = 3 * m + naeVal Φ (restrict τ) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, naeVal]
        ring

/-- Lemma `lem:comp` (2): every assignment `σ` of `Φ` extends to an assignment of `Ξ(Φ)` of value
`3m + val(Φ, σ)`. -/
theorem exists_extension {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (σ : V → Bool) :
    ∃ τ : Target V m → Bool, restrict τ = σ ∧ xiVal Φ sg τ = 3 * m + naeVal Φ σ := by
  have key := fun x y z sa sb sc : Bool => (PNP.Gadget.nae_gadget_value x y z sa sb sc).2
  choose A B C hABC using key
  let F : Fin m → Fin 3 → Bool := fun i =>
    ![A (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2) (sg i 0) (sg i 1) (sg i 2),
      B (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2) (sg i 0) (sg i 1) (sg i 2),
      C (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2) (sg i 0) (sg i 1) (sg i 2)]
  let τ : Target V m → Bool := Sum.elim σ (fun p => F p.1 p.2)
  have hr : restrict τ = σ := rfl
  have h : ∀ i, xiBlockVal Φ sg τ i = 3 + naeClause σ (Φ i) := by
    intro i
    have hg := hABC (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2)
      (sg i 0) (sg i 1) (sg i 2)
    have e0 : τ (Sum.inr (i, 0)) =
        A (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2)
          (sg i 0) (sg i 1) (sg i 2) := by
      first | rfl | simp [τ, F]
    have e1 : τ (Sum.inr (i, 1)) =
        B (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2)
          (sg i 0) (sg i 1) (sg i 2) := by
      first | rfl | simp [τ, F]
    have e2 : τ (Sum.inr (i, 2)) =
        C (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2)
          (sg i 0) (sg i 1) (sg i 2) := by
      first | rfl | simp [τ, F]
    rw [xiBlockVal_eq, hr, e0, e1, e2]
    unfold naeClause
    split_ifs at hg ⊢ <;> omega
  refine ⟨τ, hr, ?_⟩
  calc xiVal Φ sg τ = ∑ i : Fin m, xiBlockVal Φ sg τ i := rfl
    _ = ∑ i : Fin m, (3 + naeClause σ (Φ i)) := Finset.sum_congr rfl (fun i _ => h i)
    _ = 3 * m + naeVal Φ σ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, naeVal]
        ring

/-- Lemma `lem:comp` (3): `OPT(Ξ(Φ)) = 3m + OPT(Φ)`. -/
theorem opt_identity {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    {o : ℕ} (ho : NaeOpt Φ o) : XiOpt Φ sg (3 * m + o) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := ho.1
    obtain ⟨τ, -, hτ⟩ := exists_extension Φ sg σ
    exact ⟨τ, by rw [hτ, hσ]⟩
  · rintro _ ⟨τ, rfl⟩
    have h1 := xiVal_le Φ sg τ
    have h2 : naeVal Φ (restrict τ) ≤ o := ho.2 ⟨restrict τ, rfl⟩
    omega

/-- The optimum of a MAX NAE-3SAT instance exists. -/
theorem exists_naeOpt {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) : ∃ o, NaeOpt Φ o := by
  have hne : (Set.range (naeVal Φ)).Nonempty := ⟨naeVal Φ (fun _ => false), ⟨_, rfl⟩⟩
  have hb : BddAbove (Set.range (naeVal Φ)) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨σ, rfl⟩
    exact naeVal_le Φ σ
  exact ⟨sSup (Set.range (naeVal Φ)), Nat.sSup_mem hne hb, fun b hb' => le_csSup hb hb'⟩

/-- Proposition `prop:ratio`: an assignment `σ` of `Φ` with `val ≥ ρ·OPT`, `ρ ≥ 0.908`, extends to
an assignment of `Ξ(Φ)` of value at least `0.977·OPT(Ξ(Φ))`. -/
theorem ratio_on_image {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (ρ : ℚ) (hρ : 908 / 1000 ≤ ρ) (σ : V → Bool) (o O : ℕ) (ho : NaeOpt Φ o)
    (hO : XiOpt Φ sg O) (hσ : ρ * (o : ℚ) ≤ (naeVal Φ σ : ℚ)) :
    ∃ τ : Target V m → Bool, restrict τ = σ ∧
      (977 / 1000 : ℚ) * (O : ℚ) ≤ (xiVal Φ sg τ : ℚ) := by
  obtain ⟨τ, hr, hτ⟩ := exists_extension Φ sg σ
  have hOeq : O = 3 * m + o := IsGreatest.unique hO (opt_identity Φ sg ho)
  have hom : o ≤ m := by
    obtain ⟨σ0, hσ0⟩ := ho.1
    rw [← hσ0]
    exact naeVal_le Φ σ0
  have hx : (xiVal Φ sg τ : ℚ) = 3 * (m : ℚ) + (naeVal Φ σ : ℚ) := by exact_mod_cast hτ
  have hOq : (O : ℚ) = 3 * (m : ℚ) + (o : ℚ) := by exact_mod_cast hOeq
  have hmq : (o : ℚ) ≤ (m : ℚ) := by exact_mod_cast hom
  refine ⟨τ, hr, ?_⟩
  rw [hx, hOq]
  nlinarith [mul_nonneg (sub_nonneg.2 hρ) (Nat.cast_nonneg (α := ℚ) o)]

end PNP.Semantics
