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
  cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> decide

/-- Fresh variables can be chosen to attain the gadget optimum. -/
theorem exists_gadgetScore_eq (x y z : Bool) :
    ∃ a b, gadgetScore x y z a b = 2 + Bool.toNat (x || y || z) := by
  cases x <;> cases y <;> cases z <;> decide

/-- Exact local identity for the three ORXOR formulas of one source clause. -/
theorem gadgetOpt_eq (x y z : Bool) :
    gadgetOpt x y z = 2 + Bool.toNat (x || y || z) := by
  cases x <;> cases y <;> cases z <;> decide

end PNP.Identity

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
  cases x <;> cases y <;> cases b <;> cases u <;> cases v <;> decide

theorem exists_gadgetScore_eq (x y : Bool) :
    ∃ b u v, gadgetScore x y b u v = 2 + Bool.toNat (x || y) := by
  cases x <;> cases y <;> decide

/-- Exact local identity for the distinct-variable three-formula gadget. -/
theorem gadgetOpt_eq (x y : Bool) :
    gadgetOpt x y = 2 + Bool.toNat (x || y) := by
  cases x <;> cases y <;> decide

/-- Arithmetic behind the `0.94` to `0.98` transfer on the gadget image.
If `a` is at least `47/50` of source optimum `o`, then completing each of
`m` source clauses with its two unconditional target clauses has value at
least `147/150 = 0.98` of the target optimum `o + 2m`. -/
theorem transfer_94_to_98 (m o a : Nat) (ho : o ≤ m) (ha : 47 * o ≤ 50 * a) :
    147 * (o + 2 * m) ≤ 150 * (a + 2 * m) := by
  omega

/-- Arithmetic for the reverse approximation transfer.  Suppose `o` is the
source optimum, `a` is the target value returned by a `123/125`-approximation,
and `s` is the decoded source value.  The hypotheses respectively state the
random-assignment bound for distinct two-clauses, the target approximation
guarantee for `OPT_target = o + 2m`, and the decoding loss of at most `2m`.
Then the decoded assignment is a `941/1000`-approximation for the source. -/
theorem reverse_transfer_984_to_941 (m o a s : Nat) (ho : 3 * m ≤ 4 * o)
    (ha : 123 * (o + 2 * m) ≤ 125 * a) (hdecode : a ≤ s + 2 * m) :
    941 * o ≤ 1000 * s := by
  omega

end PNP.TwoSatDistinct
