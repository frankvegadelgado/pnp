module

public import Mathlib

@[expose] public section

/-!
# MAX-NAE-3SAT to exact MAX-5SAT: full-width local-gadget bounds

The proposed route uses exact five-literal clauses.  This module formalizes
the arithmetic of a full-width local-gadget search: a clause on
`x,y,z,a,b` is false on exactly one of the 32 local assignments.  There are
eight source triples, two constant and six NAE triples, with four auxiliary
completions each.
-/

namespace PNP.NaeFive

/-- The NAE predicate on a source triple. -/
def nae (x y z : Bool) : Bool := Bool.xor x y || Bool.xor y z

/-- A desired local affine score has baseline `a` and NAE bonus `b`. -/
def affineScore (a b : Nat) (x y z : Bool) : Nat :=
  a + b * Bool.toNat (nae x y z)

theorem affineScore_constant (a b : Nat) :
    affineScore a b false false false = a := by
  simp [affineScore, nae]

theorem affineScore_nae (a b : Nat) :
    affineScore a b false false true = a + b := by
  simp [affineScore, nae]

/-- In the full-width model, `rConst` and `rNae` are the minimum numbers of
falsified target clauses among the four auxiliary completions of a constant,
respectively NAE, source triple. -/
def baseline (clauses rConst : Nat) : Nat := clauses - rConst

def bonus (rConst rNae : Nat) : Nat := rConst - rNae

/-- Every full-width gadget that distinguishes constant from NAE triples has
baseline at least seven times its bonus.  The covering hypothesis accounts for
the eight full assignments extending the two constant triples and the
twenty-four extending the six NAE triples. -/
theorem fullWidth_baseline_bound (clauses rConst rNae : Nat)
    (hgap : rNae < rConst)
    (hcover : 8 * rConst + 24 * rNae ≤ clauses) :
    7 * bonus rConst rNae ≤ baseline clauses rConst := by
  unfold bonus baseline
  omega

/-- The ordinary random-assignment ratio for exact MAX-5SAT. -/
def maxFiveRatio : ℚ := 31 / 32

/-- The numerical target used by the gadget search: the known MAX-NAE-3SAT
UGC threshold is approximately `0.9089`. -/
def naeTarget : ℚ := 9089 / 10000

/-- A ratio `31/32` can cross the target through an affine gadget only when
its baseline-to-bonus ratio is below the displayed rational bound. -/
theorem required_baseline_bound :
    3 * (maxFiveRatio - naeTarget) / (4 * (1 - maxFiveRatio)) = 14364 / 10000 := by
  norm_num [maxFiveRatio, naeTarget]

/-- In particular, the full-width lower bound seven is larger than the
required baseline-to-bonus bound. -/
theorem fullWidth_bound_too_large : (14364 / 10000 : ℚ) < 7 := by
  norm_num

/-! ### Exact MAX-7SAT candidate -/

/-- The random-assignment ratio for exact MAX-7SAT. -/
def maxSevenRatio : ℚ := 127 / 128

/-- For the same NAE target, a MAX-7SAT affine gadget may have baseline to
bonus ratio below `7.9956`. -/
theorem required_seven_baseline_bound :
    3 * (maxSevenRatio - naeTarget) / (4 * (1 - maxSevenRatio)) = 79956 / 10000 := by
  norm_num [maxSevenRatio, naeTarget]

/-- A full-width seven-literal gadget has sixteen auxiliary completions per
source triple. Its two constant blocks contain 32 assignments and its six NAE
blocks contain 96 assignments. -/
theorem fullWidthSeven_baseline_bound (clauses rConst rNae : Nat)
    (hgap : rNae < rConst)
    (hcover : 32 * rConst + 96 * rNae ≤ clauses) :
    31 * bonus rConst rNae ≤ baseline clauses rConst := by
  unfold bonus baseline
  omega

/-- The independent full-width MAX-7SAT family is still too expensive. -/
theorem fullWidthSeven_bound_too_large : (79956 / 10000 : ℚ) < 31 := by
  norm_num

end PNP.NaeFive
