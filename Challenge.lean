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
conditional theorem, the reduction from 3SAT to MAX-XOROR with its value identities, and the
reduction from MAX-XOROR to MAX-E3SAT with its value identities, its transfer of the `3/4 + ε`
soundness to `7/8 + ε/2` and its transfer of approximation ratios, and the composed reduction from
MAX NAE-3SAT to MAX-E3SAT with its value identities and its transfer of gaps and ratios. The
implementation lives in `PNP/Gadget.lean`, `PNP/Semantics.lean`, `PNP/CitedResults.lean`,
`PNP/ThreeSat.lean`, `PNP/XororSat.lean` and `PNP/NaeSat.lean`, imported by `Solution.lean`.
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
      rfl
    have e1 : τ (Sum.inr (i, 1)) =
        B (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2)
          (sg i 0) (sg i 1) (sg i 2) := by
      rfl
    have e2 : τ (Sum.inr (i, 2)) =
        C (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2)
          (sg i 0) (sg i 1) (sg i 2) := by
      rfl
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

namespace PNP.NaeSat

open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat

/-- Number of clauses of the 3SAT image of a list `L` of MAX-XOROR clauses satisfied by `τ`. -/
def listXsatVal {W : Type*} (τ : W → Bool) (L : List (Clause W)) : ℕ :=
  ((L.flatMap xsatGadgetClauses).map (orClause τ)).sum

private theorem neg_lit_val' {W : Type*} (τ : W → Bool) (l : W × Bool) :
    litVal τ (negLit l) = !litVal τ l := by
  unfold litVal negLit
  cases τ l.1 <;> cases l.2 <;> rfl

theorem pair_val {W : Type*} (τ : W → Bool) (c : Clause W) :
    ((xsatGadgetClauses c).map (orClause τ)).sum = 1 + xorOrClause τ c := by
  simp only [xsatGadgetClauses, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    orClause, xorOrClause, neg_lit_val', Nat.add_zero]
  exact xsat_gadget_value _ _ _

/-- The 3SAT image of a list `L` of MAX-XOROR clauses has value `|L| + val(L, τ)`. -/
theorem listXsatVal_eq {W : Type*} (τ : W → Bool) (L : List (Clause W)) :
    listXsatVal τ L = L.length + (L.map (xorOrClause τ)).sum := by
  induction L with
  | nil => simp [listXsatVal]
  | cons c L ih =>
    unfold listXsatVal at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, pair_val, ih]
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    ring

/-- The `8` 3SAT clauses replacing clause `i` of `Φ`. -/
def naeSatBlock {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (i : Fin m) : List (Clause (Target V m)) :=
  (xiBlock Φ sg i).flatMap xsatGadgetClauses

theorem naeSatBlock_length {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (i : Fin m) : (naeSatBlock Φ sg i).length = 8 := rfl

/-- Every clause of `Λ(Ξ(Φ))` is on three distinct variables when every clause of `Φ` is. -/
theorem naeSat_distinct {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (hΦ : ∀ i, Distinct (Φ i)) :
    ∀ i, ∀ cl ∈ naeSatBlock Φ sg i, Distinct cl := by
  intro i cl hcl
  unfold naeSatBlock at hcl
  rw [List.mem_flatMap] at hcl
  obtain ⟨c, hc, hcl⟩ := hcl
  exact xsatGadget_distinct c (xi_distinct Φ sg hΦ i c hc) cl hcl

/-- Number of clauses of `Λ(Ξ(Φ))` satisfied by `τ`. -/
def naeSatVal {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) : ℕ :=
  ∑ i : Fin m, listXsatVal τ (xiBlock Φ sg i)

/-- `o` is the optimum of the 3SAT instance `Λ(Ξ(Φ))`. -/
abbrev NaeSatOpt {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (o : ℕ) : Prop :=
  IsGreatest (Set.range (naeSatVal Φ sg)) o

/-- `val(Λ(Ξ(Φ)), τ) = 4m + val(Ξ(Φ), τ)`. -/
theorem naeSatVal_eq {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) : naeSatVal Φ sg τ = 4 * m + xiVal Φ sg τ := by
  have h : ∀ i, listXsatVal τ (xiBlock Φ sg i) = 4 + xiBlockVal Φ sg τ i := by
    intro i
    rw [listXsatVal_eq, xiBlock_length]
    rfl
  unfold naeSatVal xiVal
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- `val(Λ(Ξ(Φ)), τ) ≤ 7m + val_NAE(Φ, σ)` for the restriction `σ` of `τ`. -/
theorem naeSatVal_le {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) : naeSatVal Φ sg τ ≤ 7 * m + naeVal Φ (restrict τ) := by
  rw [naeSatVal_eq]
  have := xiVal_le Φ sg τ
  omega

/-- Every assignment `σ` of `Φ` extends to an assignment of `Λ(Ξ(Φ))` of value
`7m + val_NAE(Φ, σ)`. -/
theorem naeSat_exists_extension {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (σ : V → Bool) :
    ∃ τ : Target V m → Bool, restrict τ = σ ∧ naeSatVal Φ sg τ = 7 * m + naeVal Φ σ := by
  obtain ⟨τ, hr, hτ⟩ := exists_extension Φ sg σ
  refine ⟨τ, hr, ?_⟩
  rw [naeSatVal_eq, hτ]
  ring

/-- `OPT(Λ(Ξ(Φ))) = 7m + OPT_NAE(Φ)`. -/
theorem naeSat_opt_identity {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) {o : ℕ} (ho : NaeOpt Φ o) : NaeSatOpt Φ sg (7 * m + o) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := ho.1
    obtain ⟨τ, -, hτ⟩ := naeSat_exists_extension Φ sg σ
    exact ⟨τ, by rw [hτ, hσ]⟩
  · rintro _ ⟨τ, rfl⟩
    have h1 := naeSatVal_le Φ sg τ
    have h2 : naeVal Φ (restrict τ) ≤ o := ho.2 ⟨restrict τ, rfl⟩
    omega

/-- `OPT_NAE(Φ) ≥ c·m` gives `OPT(Λ(Ξ(Φ))) ≥ ((7 + c)/8)·8m`. -/
theorem naeSat_completeness {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) {o O : ℕ} (c : ℚ) (ho : NaeOpt Φ o) (hO : NaeSatOpt Φ sg O)
    (h : c * (m : ℚ) ≤ (o : ℚ)) :
    (7 + c) / 8 * ((8 * m : ℕ) : ℚ) ≤ (O : ℚ) := by
  have hOeq : O = 7 * m + o := IsGreatest.unique hO (naeSat_opt_identity Φ sg ho)
  have hOq : (O : ℚ) = 7 * (m : ℚ) + (o : ℚ) := by exact_mod_cast hOeq
  rw [hOq]
  push_cast
  linarith

/-- `OPT_NAE(Φ) ≤ s·m` gives `OPT(Λ(Ξ(Φ))) ≤ ((7 + s)/8)·8m`. -/
theorem naeSat_soundness {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) {o O : ℕ} (s : ℚ) (ho : NaeOpt Φ o) (hO : NaeSatOpt Φ sg O)
    (h : (o : ℚ) ≤ s * (m : ℚ)) :
    (O : ℚ) ≤ (7 + s) / 8 * ((8 * m : ℕ) : ℚ) := by
  have hOeq : O = 7 * m + o := IsGreatest.unique hO (naeSat_opt_identity Φ sg ho)
  have hOq : (O : ℚ) = 7 * (m : ℚ) + (o : ℚ) := by exact_mod_cast hOeq
  rw [hOq]
  push_cast
  linarith

/-- An assignment `τ` of `Λ(Ξ(Φ))` with value at least `ρ(7m + o)` has restriction `σ` with
`val_NAE(Φ, σ) ≥ ρ(7m + o) - 7m`. -/
theorem naeSat_ratio {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    {o : ℕ} (ρ : ℚ) (τ : Target V m → Bool)
    (h : ρ * ((7 * m + o : ℕ) : ℚ) ≤ (naeSatVal Φ sg τ : ℚ)) :
    ρ * ((7 * m + o : ℕ) : ℚ) - 7 * (m : ℚ) ≤ (naeVal Φ (restrict τ) : ℚ) := by
  have hle : (naeSatVal Φ sg τ : ℚ) ≤ 7 * (m : ℚ) + (naeVal Φ (restrict τ) : ℚ) := by
    exact_mod_cast naeSatVal_le Φ sg τ
  linarith

/-- An assignment `τ` of `Λ(Ξ(Φ))` with value at least `ρ·8m` has restriction `σ` with
`val_NAE(Φ, σ) ≥ (8ρ - 7)m`; when `Φ` is satisfiable, `8m = OPT(Λ(Ξ(Φ)))` and `m = OPT_NAE(Φ)`. -/
theorem naeSat_ratio_sat {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (ρ : ℚ) (τ : Target V m → Bool)
    (h : ρ * ((8 * m : ℕ) : ℚ) ≤ (naeSatVal Φ sg τ : ℚ)) :
    (8 * ρ - 7) * (m : ℚ) ≤ (naeVal Φ (restrict τ) : ℚ) := by
  have hle : (naeSatVal Φ sg τ : ℚ) ≤ 7 * (m : ℚ) + (naeVal Φ (restrict τ) : ℚ) := by
    exact_mod_cast naeSatVal_le Φ sg τ
  push_cast at h
  linarith

end PNP.NaeSat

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

theorem sat_gadget_value : ∀ x y z sa sb : Bool,
    (∀ a b : Bool,
      (x || ((!y) ^^ (a ^^ sa))).toNat + (y || ((a ^^ sa) ^^ (b ^^ sb))).toNat +
        (z || ((!y) ^^ (b ^^ sb))).toNat ≤ (if (x || y || z) = true then 3 else 2)) ∧
    ∃ a b : Bool,
      (x || ((!y) ^^ (a ^^ sa))).toNat + (y || ((a ^^ sa) ^^ (b ^^ sb))).toNat +
        (z || ((!y) ^^ (b ^^ sb))).toNat = (if (x || y || z) = true then 3 else 2) :=
  PNP.ThreeSat.sat_gadget_value

theorem sat_gadget_distinct {V : Type*} (x y z a b : V × Bool)
    (hxy : x.1 ≠ y.1) (hyz : y.1 ≠ z.1) (hab : a.1 ≠ b.1)
    (hax : a.1 ≠ x.1) (hay : a.1 ≠ y.1) (hby : b.1 ≠ y.1) (hbz : b.1 ≠ z.1) :
    ∀ cl ∈ PNP.ThreeSat.satGadgetClauses x y z a b, PNP.Gadget.Distinct cl :=
  PNP.ThreeSat.satGadget_distinct x y z a b hxy hyz hab hax hay hby hbz

theorem psi_distinct {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (hΦ : ∀ i, PNP.Gadget.Distinct (Φ i)) :
    ∀ i, ∀ cl ∈ PNP.ThreeSat.psiBlock Φ sg i, PNP.Gadget.Distinct cl :=
  PNP.ThreeSat.psi_distinct Φ sg hΦ

theorem psi_block_length {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (i : Fin m) :
    (PNP.ThreeSat.psiBlock Φ sg i).length = 3 :=
  PNP.ThreeSat.psiBlock_length Φ sg i

theorem psi_upper {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (τ : PNP.Gadget.Target V m → Bool) :
    PNP.ThreeSat.psiVal Φ sg τ ≤ 2 * m + PNP.ThreeSat.satVal Φ (PNP.Semantics.restrict τ) :=
  PNP.ThreeSat.psiVal_le Φ sg τ

theorem psi_extend {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (σ : V → Bool) :
    ∃ τ : PNP.Gadget.Target V m → Bool, PNP.Semantics.restrict τ = σ ∧
      PNP.ThreeSat.psiVal Φ sg τ = 2 * m + PNP.ThreeSat.satVal Φ σ :=
  PNP.ThreeSat.psi_exists_extension Φ sg σ

theorem psi_opt {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) {o : ℕ} (ho : PNP.ThreeSat.SatOpt Φ o) :
    PNP.ThreeSat.PsiOpt Φ sg (2 * m + o) :=
  PNP.ThreeSat.psi_opt_identity Φ sg ho

theorem sat_iff_psi_sat {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) :
    (∃ σ : V → Bool, PNP.ThreeSat.satVal Φ σ = m) ↔
      ∃ τ : PNP.Gadget.Target V m → Bool, PNP.ThreeSat.psiVal Φ sg τ = 3 * m :=
  PNP.ThreeSat.sat_iff_psi_sat Φ sg

theorem xsat_gadget_value : ∀ x y z : Bool,
    (x || y || z).toNat + (x || !y || !z).toNat = 1 + (x || (y ^^ z)).toNat :=
  PNP.XororSat.xsat_gadget_value

theorem xsat_block_length {V : Type*} (c : PNP.Gadget.Clause V) :
    (PNP.XororSat.xsatGadgetClauses c).length = 2 :=
  PNP.XororSat.xsatGadget_length c

theorem xsat_distinct {V : Type*} {m : ℕ} (Ψ : Fin m → PNP.Gadget.Clause V)
    (hΨ : ∀ i, PNP.Gadget.Distinct (Ψ i)) :
    ∀ i, ∀ cl ∈ PNP.XororSat.xsatGadgetClauses (Ψ i), PNP.Gadget.Distinct cl :=
  PNP.XororSat.xsat_distinct Ψ hΨ

theorem xsat_value {V : Type*} {m : ℕ} (Ψ : Fin m → PNP.Gadget.Clause V) (σ : V → Bool) :
    PNP.XororSat.xsatVal Ψ σ = m + PNP.XororSat.xorVal Ψ σ :=
  PNP.XororSat.xsatVal_eq Ψ σ

theorem xsat_opt {V : Type*} {m : ℕ} (Ψ : Fin m → PNP.Gadget.Clause V) {o : ℕ}
    (ho : PNP.XororSat.XorOpt Ψ o) : PNP.XororSat.XsatOpt Ψ (m + o) :=
  PNP.XororSat.xsat_opt_identity Ψ ho

theorem xor_sat_iff_xsat_sat {V : Type*} {m : ℕ} (Ψ : Fin m → PNP.Gadget.Clause V) :
    (∃ σ : V → Bool, PNP.XororSat.xorVal Ψ σ = m) ↔
      ∃ σ : V → Bool, PNP.XororSat.xsatVal Ψ σ = 2 * m :=
  PNP.XororSat.xor_sat_iff_xsat_sat Ψ

theorem xsat_completeness {V : Type*} {m : ℕ} (Ψ : Fin m → PNP.Gadget.Clause V) {o O : ℕ}
    (ε : ℚ) (ho : PNP.XororSat.XorOpt Ψ o) (hO : PNP.XororSat.XsatOpt Ψ O)
    (h : (1 - ε) * (m : ℚ) ≤ (o : ℚ)) :
    (1 - ε / 2) * ((2 * m : ℕ) : ℚ) ≤ (O : ℚ) :=
  PNP.XororSat.xsat_completeness Ψ ε ho hO h

theorem xsat_soundness {V : Type*} {m : ℕ} (Ψ : Fin m → PNP.Gadget.Clause V) {o O : ℕ} (ε : ℚ)
    (ho : PNP.XororSat.XorOpt Ψ o) (hO : PNP.XororSat.XsatOpt Ψ O)
    (h : (o : ℚ) ≤ (3 / 4 + ε) * (m : ℚ)) :
    (O : ℚ) ≤ (7 / 8 + ε / 2) * ((2 * m : ℕ) : ℚ) :=
  PNP.XororSat.xsat_soundness Ψ ε ho hO h

theorem xsat_threshold (ε : ℚ) : (1 + (3 / 4 + ε)) / 2 = 7 / 8 + ε / 2 :=
  PNP.XororSat.xsat_threshold ε

theorem xsat_ratio {V : Type*} {m : ℕ} (Ψ : Fin m → PNP.Gadget.Clause V) {o : ℕ} (ρ : ℚ)
    (σ : V → Bool) (h : ρ * ((m + o : ℕ) : ℚ) ≤ (PNP.XororSat.xsatVal Ψ σ : ℚ)) :
    ρ * ((m + o : ℕ) : ℚ) - (m : ℚ) ≤ (PNP.XororSat.xorVal Ψ σ : ℚ) :=
  PNP.XororSat.xsat_ratio Ψ ρ σ h

theorem xsat_ratio_sat {V : Type*} {m : ℕ} (Ψ : Fin m → PNP.Gadget.Clause V) (ρ : ℚ)
    (σ : V → Bool) (h : ρ * ((2 * m : ℕ) : ℚ) ≤ (PNP.XororSat.xsatVal Ψ σ : ℚ)) :
    (2 * ρ - 1) * (m : ℚ) ≤ (PNP.XororSat.xorVal Ψ σ : ℚ) :=
  PNP.XororSat.xsat_ratio_sat Ψ ρ σ h

theorem nae_sat_block_length {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (i : Fin m) : (PNP.NaeSat.naeSatBlock Φ sg i).length = 8 :=
  PNP.NaeSat.naeSatBlock_length Φ sg i

theorem nae_sat_distinct {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (hΦ : ∀ i, PNP.Gadget.Distinct (Φ i)) :
    ∀ i, ∀ cl ∈ PNP.NaeSat.naeSatBlock Φ sg i, PNP.Gadget.Distinct cl :=
  PNP.NaeSat.naeSat_distinct Φ sg hΦ

theorem nae_sat_value {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (τ : PNP.Gadget.Target V m → Bool) :
    PNP.NaeSat.naeSatVal Φ sg τ = 4 * m + PNP.Semantics.xiVal Φ sg τ :=
  PNP.NaeSat.naeSatVal_eq Φ sg τ

theorem nae_sat_upper {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (τ : PNP.Gadget.Target V m → Bool) :
    PNP.NaeSat.naeSatVal Φ sg τ ≤ 7 * m + PNP.Semantics.naeVal Φ (PNP.Semantics.restrict τ) :=
  PNP.NaeSat.naeSatVal_le Φ sg τ

theorem nae_sat_extend {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (σ : V → Bool) :
    ∃ τ : PNP.Gadget.Target V m → Bool, PNP.Semantics.restrict τ = σ ∧
      PNP.NaeSat.naeSatVal Φ sg τ = 7 * m + PNP.Semantics.naeVal Φ σ :=
  PNP.NaeSat.naeSat_exists_extension Φ sg σ

theorem nae_sat_opt {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) {o : ℕ} (ho : PNP.Semantics.NaeOpt Φ o) :
    PNP.NaeSat.NaeSatOpt Φ sg (7 * m + o) :=
  PNP.NaeSat.naeSat_opt_identity Φ sg ho

theorem nae_sat_completeness {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) {o O : ℕ} (c : ℚ) (ho : PNP.Semantics.NaeOpt Φ o)
    (hO : PNP.NaeSat.NaeSatOpt Φ sg O) (h : c * (m : ℚ) ≤ (o : ℚ)) :
    (7 + c) / 8 * ((8 * m : ℕ) : ℚ) ≤ (O : ℚ) :=
  PNP.NaeSat.naeSat_completeness Φ sg c ho hO h

theorem nae_sat_soundness {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) {o O : ℕ} (s : ℚ) (ho : PNP.Semantics.NaeOpt Φ o)
    (hO : PNP.NaeSat.NaeSatOpt Φ sg O) (h : (o : ℚ) ≤ s * (m : ℚ)) :
    (O : ℚ) ≤ (7 + s) / 8 * ((8 * m : ℕ) : ℚ) :=
  PNP.NaeSat.naeSat_soundness Φ sg s ho hO h

theorem nae_sat_ratio {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) {o : ℕ} (ρ : ℚ) (τ : PNP.Gadget.Target V m → Bool)
    (h : ρ * ((7 * m + o : ℕ) : ℚ) ≤ (PNP.NaeSat.naeSatVal Φ sg τ : ℚ)) :
    ρ * ((7 * m + o : ℕ) : ℚ) - 7 * (m : ℚ) ≤
      (PNP.Semantics.naeVal Φ (PNP.Semantics.restrict τ) : ℚ) :=
  PNP.NaeSat.naeSat_ratio Φ sg ρ τ h

theorem nae_sat_ratio_sat {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (ρ : ℚ) (τ : PNP.Gadget.Target V m → Bool)
    (h : ρ * ((8 * m : ℕ) : ℚ) ≤ (PNP.NaeSat.naeSatVal Φ sg τ : ℚ)) :
    (8 * ρ - 7) * (m : ℚ) ≤ (PNP.Semantics.naeVal Φ (PNP.Semantics.restrict τ) : ℚ) :=
  PNP.NaeSat.naeSat_ratio_sat Φ sg ρ τ h

end PNP.Public
