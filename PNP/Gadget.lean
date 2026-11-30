module

public import Mathlib

@[expose] public section

/-!
# The gadget from MAX NAE-3SAT to MAX-XOROR and the ratio on its image

A clause `NAE(x, y, z)` is replaced by the four MAX-XOROR clauses
`a ∨ (x ⊕ y)`, `b ∨ (y ⊕ z)`, `c ∨ (z ⊕ x)`, `¬c ∨ (a ⊕ b)` with `a, b, c` literals of three distinct fresh variables, each of either sign (`sa, sb, sc` below are the signs).
`nae_gadget_value` shows that the maximum number of satisfied clauses over `a, b, c` is `3` when
`x = y = z` and `4` otherwise, that is `3 + [NAE(x, y, z)]`.

If a polynomial-time algorithm for MAX NAE-3SAT has ratio `ρ`, the image instances, whose value is
`3m + OPT`, are approximated with ratio `(3 + ρ x)/(3 + x)`, `x = OPT/m ≤ 1`; `ratio_lower` bounds
this below by `(3 + ρ)/4`, and `family_ratio` gives `977/1000` for `ρ ≥ 908/1000`.
`decide_gap` is the comparison that separates the two cases of a gap problem.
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
