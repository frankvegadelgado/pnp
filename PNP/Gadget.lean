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

end PNP.Gadget
