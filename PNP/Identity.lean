module

public import PNP.OrXor

@[expose] public section

/-!
# The clause gadget for Max-3SAT to Max-OrXor

For truth values `x`, `y`, and `z` of one source clause and fresh auxiliary
truth values `a` and `b`, the reduction uses

* `x ∨ (¬y ⊕ a)`,
* `y ∨ (a ⊕ b)`, and
* `z ∨ (¬y ⊕ b)`.

The gadget has optimum three exactly when `x ∨ y ∨ z` is true, and optimum
two otherwise.  Thus its contribution is
`2 + 1_{x ∨ y ∨ z}`.  In particular, the resulting instance satisfies the
correct (additive) relation
`OPT_ORXOR = OPT_3SAT + 2m`; it does *not* satisfy the former identity
`3 OPT_3SAT = 3 OPT_ORXOR + 2m`.

This file records the finite truth-table lemma used by an instance-level
construction.  Such a construction must explicitly encode the source
variables and the two fresh variables for every clause; it also needs source
clauses with three distinct variables if the target's `Distinct` side
condition is required.
-/

namespace PNP.Identity

/-- Number of satisfied formulas in the two-auxiliary-variable clause gadget. -/
def gadgetScore (x y z a b : Bool) : Nat :=
  Bool.toNat (x || Bool.xor (!y) a) +
    Bool.toNat (y || Bool.xor a b) +
    Bool.toNat (z || Bool.xor (!y) b)

/-- The optimum gadget score after choosing its two fresh variables. -/
def gadgetOpt (x y z : Bool) : Nat :=
  Finset.univ.sup (fun ab : Bool × Bool => gadgetScore x y z ab.1 ab.2)

/-- Every choice of fresh variables obtains at most the gadget optimum. -/
theorem gadgetScore_le (x y z a b : Bool) :
    gadgetScore x y z a b ≤ 2 + Bool.toNat (x || y || z) := by
  decide

/-- Fresh variables can be chosen to attain the gadget optimum. -/
theorem exists_gadgetScore_eq (x y z : Bool) :
    ∃ a b, gadgetScore x y z a b = 2 + Bool.toNat (x || y || z) := by
  decide

/-- Exact local identity for the three ORXOR formulas of one source clause. -/
theorem gadgetOpt_eq (x y z : Bool) :
    gadgetOpt x y z = 2 + Bool.toNat (x || y || z) := by
  decide

end PNP.Identity

namespace PNP.TwoSat

/-!
# A local Max-2SAT to Max-OrXor gadget

For a Max-2SAT clause with literal values `x` and `y`, let `b` be fresh for
that *one* clause and use `x ∨ (y ⊕ b)` and `¬b ∨ (¬b ⊕ ¬b)`.
The latter is simply `¬b`, so the gadget has local optimum
`1 + 1_{x ∨ y}`.  Repeated occurrences are deliberately permitted here.
-/

/-- Number of satisfied formulas in the one-fresh-variable Max-2SAT gadget. -/
def gadgetScore (x y b : Bool) : Nat :=
  Bool.toNat (x || Bool.xor y b) +
    Bool.toNat ((!b) || Bool.xor (!b) (!b))

/-- The optimum gadget score after choosing the fresh variable. -/
def gadgetOpt (x y : Bool) : Nat :=
  Finset.univ.sup (fun b : Bool => gadgetScore x y b)

theorem gadgetScore_le (x y b : Bool) :
    gadgetScore x y b ≤ 1 + Bool.toNat (x || y) := by
  decide

theorem exists_gadgetScore_eq (x y : Bool) :
    ∃ b, gadgetScore x y b = 1 + Bool.toNat (x || y) := by
  decide

/-- Exact local identity for the two ORXOR formulas encoding one Max-2SAT clause. -/
theorem gadgetOpt_eq (x y : Bool) :
    gadgetOpt x y = 1 + Bool.toNat (x || y) := by
  decide

end PNP.TwoSat

namespace PNP.TwoSatDistinct

/-!
# A distinct-variable Max-2SAT to Max-OrXor gadget

For one source clause `x ∨ y`, use fresh `b`, `u`, and `v` and emit
`x ∨ (y ⊕ b)`, `¬b ∨ (u ⊕ v)`, and `¬b ∨ (u ⊕ ¬v)`.
When `b` is false, the latter two formulas are both true.  When `b` is true,
their XOR parts are complementary, so exactly one is true.
-/

def gadgetScore (x y b u v : Bool) : Nat :=
  Bool.toNat (x || Bool.xor y b) +
    Bool.toNat ((!b) || Bool.xor u v) +
    Bool.toNat ((!b) || Bool.xor u (!v))

def gadgetOpt (x y : Bool) : Nat :=
  Finset.univ.sup (fun buv : Bool × Bool × Bool =>
    gadgetScore x y buv.1 buv.2.1 buv.2.2)

theorem gadgetScore_le (x y b u v : Bool) :
    gadgetScore x y b u v ≤ 2 + Bool.toNat (x || y) := by
  decide

theorem exists_gadgetScore_eq (x y : Bool) :
    ∃ b u v, gadgetScore x y b u v = 2 + Bool.toNat (x || y) := by
  decide

/-- Exact local identity for the distinct-variable three-formula gadget. -/
theorem gadgetOpt_eq (x y : Bool) :
    gadgetOpt x y = 2 + Bool.toNat (x || y) := by
  decide

end PNP.TwoSatDistinct
