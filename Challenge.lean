module

public import Mathlib

@[expose] public section

/-!
# Canonical standalone challenge

This file imports only Mathlib so Palomar can compile it in an isolated canonical
environment. It states, in the namespace `PNP.Public`, the gadget value of MAX NAE-3SAT into
MAX-XOROR, the distinctness of the variables of every clause of the image `Ξ(Φ)` for every choice of
literal signs, the independence of that property from the signs, and the ratio and Håstad-parameter
inequalities, the composition lemma and the ratio on the image, and the combinatorial core of the
conditional theorem. The implementation lives in `PNP/Gadget.lean`, `PNP/Semantics.lean` and `PNP/CitedResults.lean`, imported by `Solution.lean`.
-/

namespace PNP.Gadget

/-- The four clauses satisfy `3` for `x = y = z` and `4` otherwise, at the best choice of `a, b, c`. -/
theorem nae_gadget_value : ∀ x y z sa sb sc : Bool,
    (∀ a b c : Bool,
      ((a ^^ sa) || (x ^^ y)).toNat + ((b ^^ sb) || (y ^^ z)).toNat +
        ((c ^^ sc) || (z ^^ x)).toNat +
        ((!(c ^^ sc)) || ((a ^^ sa) ^^ (b ^^ sb))).toNat ≤ (if x = y ∧ y = z then 3 else 4)) ∧
    ∃ a b c : Bool,
      ((a ^^ sa) || (x ^^ y)).toNat + ((b ^^ sb) || (y ^^ z)).toNat +
        ((c ^^ sc) || (z ^^ x)).toNat +
        ((!(c ^^ sc)) || ((a ^^ sa) ^^ (b ^^ sb))).toNat = (if x = y ∧ y = z then 3 else 4) := by
  decide

/-- `(3 + ρ)/4 ≤ (3 + ρx)/(3 + x)` for `ρ ≤ 1` and `0 ≤ x ≤ 1`. -/
theorem ratio_lower (ρ x : ℚ) (hρ1 : ρ ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (3 + ρ) / 4 ≤ (3 + ρ * x) / (3 + x) := by
  have h3 : 0 < 3 + x := by linarith
  rw [le_div_iff₀ h3]
  nlinarith [mul_nonneg (sub_nonneg.mpr hρ1) (sub_nonneg.mpr hx1)]

/-- For `ρ ≥ 0.908` the ratio on the image is at least `0.977`. -/
theorem family_ratio (ρ x : ℚ) (hρ0 : 908 / 1000 ≤ ρ) (hρ1 : ρ ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (977 : ℚ) / 1000 ≤ (3 + ρ * x) / (3 + x) := by
  have h1 : (977 : ℚ) / 1000 ≤ (3 + ρ) / 4 := by linarith
  exact le_trans h1 (ratio_lower ρ x hρ1 hx0 hx1)

/-- If `n < 0.977 y`, an algorithm of ratio `r ≥ 0.977` separates value `≥ y` from value `≤ n`. -/
theorem decide_gap (r y n : ℚ) (hr : 977 / 1000 ≤ r) (hy : 0 ≤ y)
    (h : n < 977 / 1000 * y) : n < r * y :=
  lt_of_lt_of_le h (mul_le_mul_of_nonneg_right hr hy)

/-! ### Distinct variables

A MAX-XOROR clause `ℓx ∨ (ℓy ⊕ ℓz)` is a triple of literals, and it is
`Distinct` when its three literals are on three different variables. -/

abbrev Clause (V : Type*) := (V × Bool) × (V × Bool) × (V × Bool)

/-- The three literals are on three distinct variables. -/
def Distinct {V : Type*} (c : Clause V) : Prop :=
  c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1

/-- The four clauses `a ∨ (x ⊕ y)`, `b ∨ (y ⊕ z)`, `c ∨ (z ⊕ x)`, `¬c ∨ (a ⊕ b)`. -/
def gadgetClauses {V : Type*} (x y z a b c : V × Bool) : List (Clause V) :=
  [(a, x, y), (b, y, z), (c, z, x), ((c.1, !c.2), a, b)]

/-- If `x, y, z, a, b, c` are on six distinct variables, the four clauses are `Distinct`. -/
theorem gadget_distinct {V : Type*} (x y z a b c : V × Bool)
    (hxy : x.1 ≠ y.1) (hyz : y.1 ≠ z.1) (hzx : z.1 ≠ x.1)
    (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hca : c.1 ≠ a.1)
    (hax : a.1 ≠ x.1) (hay : a.1 ≠ y.1) (hby : b.1 ≠ y.1) (hbz : b.1 ≠ z.1)
    (hcz : c.1 ≠ z.1) (hcx : c.1 ≠ x.1) :
    ∀ cl ∈ gadgetClauses x y z a b c, Distinct cl := by
  intro cl hcl
  simp [gadgetClauses] at hcl
  rcases hcl with rfl | rfl | rfl | rfl
  · exact ⟨hax, hay, hxy⟩
  · exact ⟨hby, hbz, hyz⟩
  · exact ⟨hcz, hcx, hzx⟩
  · exact ⟨hca, hbc.symm, hab⟩

/-! ### The image `Ξ(Φ)`: distinct variables and free polarity

The variables of `Ξ(Φ)` are those of `Φ` together with three fresh variables `(i, 0), (i, 1), (i, 2)`
for every clause `i` of `Φ`. The fresh literals carry arbitrary signs `sg i j`, and the literals of
`Φ` carry arbitrary signs. `xi_distinct` is Proposition `prop:distinct`: if every clause of `Φ` is on
three distinct variables, so is every clause of `Ξ(Φ)`, for every choice of signs.
`distinct_polarity_free` says that being `Distinct` does not depend on the signs. -/

/-- Variables of `Ξ(Φ)`: those of `Φ` and three fresh variables per clause of `Φ`. -/
abbrev Target (V : Type*) (m : ℕ) := V ⊕ (Fin m × Fin 3)

/-- A literal of `Φ` seen as a literal of `Ξ(Φ)`. -/
def liftLit {V : Type*} {m : ℕ} (l : V × Bool) : Target V m × Bool := (Sum.inl l.1, l.2)

/-- The fresh literal `j` of block `i`, of sign `s`. -/
def freshLit {V : Type*} (m : ℕ) (i : Fin m) (j : Fin 3) (s : Bool) : Target V m × Bool :=
  (Sum.inr (i, j), s)

/-- The four clauses of `Ξ(Φ)` that replace clause `i` of `Φ`, with fresh signs `sg i`. -/
def xiBlock {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool) (i : Fin m) :
    List (Clause (Target V m)) :=
  gadgetClauses (liftLit (Φ i).1) (liftLit (Φ i).2.1) (liftLit (Φ i).2.2)
    (freshLit m i 0 (sg i 0)) (freshLit m i 1 (sg i 1)) (freshLit m i 2 (sg i 2))

/-- Every block of `Ξ(Φ)` has four clauses. -/
theorem xiBlock_length {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (i : Fin m) : (xiBlock Φ sg i).length = 4 := rfl

theorem lift_ne_lift {V : Type*} {m : ℕ} (l l' : V × Bool) (hne : l.1 ≠ l'.1) :
    (liftLit (m := m) l).1 ≠ (liftLit (m := m) l').1 := by
  intro h
  have h1 : (Sum.inl l.1 : Target V m) = Sum.inl l'.1 := h
  exact hne (Sum.inl.inj h1)

theorem fresh_ne_fresh {V : Type*} {m : ℕ} (i : Fin m) {j k : Fin 3} (hjk : j ≠ k)
    (s t : Bool) :
    (freshLit (V := V) m i j s).1 ≠ (freshLit (V := V) m i k t).1 := by
  intro h
  have h1 : (Sum.inr (i, j) : Target V m) = Sum.inr (i, k) := h
  exact hjk (congrArg Prod.snd (Sum.inr.inj h1))

theorem fresh_ne_lift {V : Type*} {m : ℕ} (i : Fin m) (j : Fin 3) (s : Bool) (l : V × Bool) :
    (freshLit (V := V) m i j s).1 ≠ (liftLit (m := m) l).1 := by
  intro h
  have h1 : (Sum.inr (i, j) : Target V m) = Sum.inl l.1 := h
  cases h1

/-- Proposition `prop:distinct`: if every clause of `Φ` is on three distinct variables, every clause
of `Ξ(Φ)` is, whatever the signs of the source literals and of the fresh literals. -/
theorem xi_distinct {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (hΦ : ∀ i, Distinct (Φ i)) :
    ∀ i, ∀ cl ∈ xiBlock Φ sg i, Distinct cl := by
  intro i
  have hd := hΦ i
  unfold Distinct at hd
  obtain ⟨hxy, hxz, hyz⟩ := hd
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  unfold xiBlock
  exact gadget_distinct _ _ _ _ _ _
    (lift_ne_lift (Φ i).1 (Φ i).2.1 hxy) (lift_ne_lift (Φ i).2.1 (Φ i).2.2 hyz)
    (lift_ne_lift (Φ i).2.2 (Φ i).1 hxz.symm)
    (fresh_ne_fresh i h01 _ _) (fresh_ne_fresh i h12 _ _) (fresh_ne_fresh i h02.symm _ _)
    (fresh_ne_lift i 0 _ _) (fresh_ne_lift i 0 _ _) (fresh_ne_lift i 1 _ _)
    (fresh_ne_lift i 1 _ _) (fresh_ne_lift i 2 _ _) (fresh_ne_lift i 2 _ _)

/-- Being on three distinct variables does not depend on the signs of the literals. -/
theorem distinct_polarity_free {V : Type*} (x y z : V) (s₁ s₂ s₃ t₁ t₂ t₃ : Bool) :
    Distinct ((x, s₁), (y, s₂), (z, s₃)) ↔ Distinct ((x, t₁), (y, t₂), (z, t₃)) := Iff.rfl

/-! ### Comparison with Håstad's `(1 - ε)` versus `(3/4 + ε)` parameters -/

/-- `n ≤ (3/4) y` with `y > 0` gives `n < 0.977 y`. -/
theorem ratio_three_quarters (n y : ℚ) (hy : 0 < y) (h : n ≤ 3 / 4 * y) :
    n < 977 / 1000 * y := by
  linarith

/-- `3/4 + ε < 0.977 (1 - ε)` exactly when `ε < 0.227 / 1.977`. -/
theorem hastad_threshold_iff (ε : ℚ) :
    3 / 4 + ε < 977 / 1000 * (1 - ε) ↔ ε < 227 / 1977 := by
  constructor <;> intro h <;> linarith

/-- For `0 < ε < 0.227 / 1.977`, an algorithm of ratio `r ≥ 0.977` separates completeness
`1 - ε` from soundness `3/4 + ε`. -/
theorem hastad_gap_decides (ε r : ℚ) (_hε0 : 0 < ε) (hε : ε < 227 / 1977)
    (hr : 977 / 1000 ≤ r) : 3 / 4 + ε < r * (1 - ε) := by
  have hy : 0 ≤ 1 - ε := by linarith
  exact decide_gap r (1 - ε) (3 / 4 + ε) hr hy ((hastad_threshold_iff ε).2 hε)

/-- The baseline value `3m` of `Ξ(Φ)` is `3/4` of its `4m` clauses. -/
theorem floor_three_quarters (m : ℕ) : ((3 * m : ℕ) : ℚ) = 3 / 4 * ((4 * m : ℕ) : ℚ) := by
  push_cast
  ring

end PNP.Gadget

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

namespace PNP.Public

theorem nae_gadget_value : ∀ x y z sa sb sc : Bool,
    (∀ a b c : Bool,
      ((a ^^ sa) || (x ^^ y)).toNat + ((b ^^ sb) || (y ^^ z)).toNat +
        ((c ^^ sc) || (z ^^ x)).toNat +
        ((!(c ^^ sc)) || ((a ^^ sa) ^^ (b ^^ sb))).toNat ≤ (if x = y ∧ y = z then 3 else 4)) ∧
    ∃ a b c : Bool,
      ((a ^^ sa) || (x ^^ y)).toNat + ((b ^^ sb) || (y ^^ z)).toNat +
        ((c ^^ sc) || (z ^^ x)).toNat +
        ((!(c ^^ sc)) || ((a ^^ sa) ^^ (b ^^ sb))).toNat = (if x = y ∧ y = z then 3 else 4) :=
  PNP.Gadget.nae_gadget_value

theorem ratio_lower (ρ x : ℚ) (hρ1 : ρ ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (3 + ρ) / 4 ≤ (3 + ρ * x) / (3 + x) :=
  PNP.Gadget.ratio_lower ρ x hρ1 hx0 hx1

theorem family_ratio (ρ x : ℚ) (hρ0 : 908 / 1000 ≤ ρ) (hρ1 : ρ ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (977 : ℚ) / 1000 ≤ (3 + ρ * x) / (3 + x) :=
  PNP.Gadget.family_ratio ρ x hρ0 hρ1 hx0 hx1

theorem decide_gap (r y n : ℚ) (hr : 977 / 1000 ≤ r) (hy : 0 ≤ y)
    (h : n < 977 / 1000 * y) : n < r * y :=
  PNP.Gadget.decide_gap r y n hr hy h


theorem gadget_distinct {V : Type*} (x y z a b c : V × Bool)
    (hxy : x.1 ≠ y.1) (hyz : y.1 ≠ z.1) (hzx : z.1 ≠ x.1)
    (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hca : c.1 ≠ a.1)
    (hax : a.1 ≠ x.1) (hay : a.1 ≠ y.1) (hby : b.1 ≠ y.1) (hbz : b.1 ≠ z.1)
    (hcz : c.1 ≠ z.1) (hcx : c.1 ≠ x.1) :
    ∀ cl ∈ PNP.Gadget.gadgetClauses x y z a b c, PNP.Gadget.Distinct cl :=
  PNP.Gadget.gadget_distinct x y z a b c hxy hyz hzx hab hbc hca hax hay hby hbz hcz hcx

theorem image_distinct {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (hΦ : ∀ i, PNP.Gadget.Distinct (Φ i)) :
    ∀ i, ∀ cl ∈ PNP.Gadget.xiBlock Φ sg i, PNP.Gadget.Distinct cl :=
  PNP.Gadget.xi_distinct Φ sg hΦ

theorem image_block_length {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (i : Fin m) :
    (PNP.Gadget.xiBlock Φ sg i).length = 4 :=
  PNP.Gadget.xiBlock_length Φ sg i

theorem polarity_free {V : Type*} (x y z : V) (s₁ s₂ s₃ t₁ t₂ t₃ : Bool) :
    PNP.Gadget.Distinct ((x, s₁), (y, s₂), (z, s₃)) ↔
      PNP.Gadget.Distinct ((x, t₁), (y, t₂), (z, t₃)) :=
  PNP.Gadget.distinct_polarity_free x y z s₁ s₂ s₃ t₁ t₂ t₃

theorem ratio_three_quarters (n y : ℚ) (hy : 0 < y) (h : n ≤ 3 / 4 * y) :
    n < 977 / 1000 * y :=
  PNP.Gadget.ratio_three_quarters n y hy h

theorem hastad_threshold_iff (ε : ℚ) :
    3 / 4 + ε < 977 / 1000 * (1 - ε) ↔ ε < 227 / 1977 :=
  PNP.Gadget.hastad_threshold_iff ε

theorem hastad_gap_decides (ε r : ℚ) (_hε0 : 0 < ε) (hε : ε < 227 / 1977)
    (hr : 977 / 1000 ≤ r) : 3 / 4 + ε < r * (1 - ε) :=
  PNP.Gadget.hastad_gap_decides ε r _hε0 hε hr

theorem floor_three_quarters (m : ℕ) :
    ((3 * m : ℕ) : ℚ) = 3 / 4 * ((4 * m : ℕ) : ℚ) :=
  PNP.Gadget.floor_three_quarters m

theorem comp_upper {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (τ : PNP.Gadget.Target V m → Bool) :
    PNP.Semantics.xiVal Φ sg τ ≤ 3 * m + PNP.Semantics.naeVal Φ (PNP.Semantics.restrict τ) :=
  PNP.Semantics.xiVal_le Φ sg τ

theorem comp_extend {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (σ : V → Bool) :
    ∃ τ : PNP.Gadget.Target V m → Bool, PNP.Semantics.restrict τ = σ ∧
      PNP.Semantics.xiVal Φ sg τ = 3 * m + PNP.Semantics.naeVal Φ σ :=
  PNP.Semantics.exists_extension Φ sg σ

theorem comp_opt {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) {o : ℕ} (ho : PNP.Semantics.NaeOpt Φ o) :
    PNP.Semantics.XiOpt Φ sg (3 * m + o) :=
  PNP.Semantics.opt_identity Φ sg ho

theorem ratio_on_image {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (ρ : ℚ) (hρ : 908 / 1000 ≤ ρ) (σ : V → Bool) (o O : ℕ)
    (ho : PNP.Semantics.NaeOpt Φ o) (hO : PNP.Semantics.XiOpt Φ sg O)
    (hσ : ρ * (o : ℚ) ≤ (PNP.Semantics.naeVal Φ σ : ℚ)) :
    ∃ τ : PNP.Gadget.Target V m → Bool, PNP.Semantics.restrict τ = σ ∧
      (977 / 1000 : ℚ) * (O : ℚ) ≤ (PNP.Semantics.xiVal Φ sg τ : ℚ) :=
  PNP.Semantics.ratio_on_image Φ sg ρ hρ σ o O ho hO hσ

theorem main_decides {Form : Type*} {Sat : Form → Prop} {y n : ℚ}
    (hgap : n < 977 / 1000 * y) (R : PNP.Cited.GapReduction Form Sat y n) {ρ : ℚ}
    (hρ : 908 / 1000 ≤ ρ) {A : ∀ m : ℕ, (Fin m → PNP.Gadget.Clause ℕ) → (ℕ → Bool)}
    (hA : PNP.Cited.NaeRatio ρ A) (f : Form) :
    ∃ τ : PNP.Gadget.Target ℕ (R.size f) → Bool,
      (Sat f ↔ (977 / 1000 : ℚ) * y * ((4 * R.size f : ℕ) : ℚ) ≤
        (PNP.Semantics.xiVal (R.inst f) (R.signs f) τ : ℚ)) :=
  PNP.Cited.main_decides hgap R hρ hA f

end PNP.Public
