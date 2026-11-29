module

public import Mathlib

@[expose] public section

/-!
# A MAX-2SAT to MAX-NAE-3SAT anchor gadget

Every source clause has two literal values `x` and `y`. A single fresh anchor
value `f`, shared by the whole instance, gives the target clause
`NAE(x, y, f)`. If `f = false` this is `x || y`; if `f = true`, complementing
every source value recovers `x || y`. The list-level theorem below is the
semantic decoding statement behind the exact OPT identity.
-/

namespace PNP.Nae

/-- `NAE(x,y,z)` is true precisely when the three Boolean values are not all
equal. -/
def nae (x y z : Bool) : Bool := Bool.xor x y || Bool.xor y z

/-- Decode a literal value after observing the shared anchor. -/
def decodeLiteral (f x : Bool) : Bool := if f then !x else x

/-- With a false anchor the target clause is exactly the source OR clause. -/
theorem nae_anchor_false (x y : Bool) : nae x y false = (x || y) := by
  cases x <;> cases y <;> decide

/-- With a true anchor, the target clause is the OR of complemented literal
values. -/
theorem nae_anchor_true (x y : Bool) : nae x y true = ((!x) || (!y)) := by
  cases x <;> cases y <;> decide

/-- Uniform form of the local decoder. -/
theorem nae_decode (f x y : Bool) :
    nae x y f = (decodeLiteral f x || decodeLiteral f y) := by
  cases f <;> cases x <;> cases y <;> decide

/-- The two literal values occurring in one MAX-2SAT clause. -/
structure Evaluation where
  x : Bool
  y : Bool

/-- Source-clause value after decoding the anchor orientation. -/
def sourceValue (f : Bool) (e : Evaluation) : Nat :=
  Bool.toNat (decodeLiteral f e.x || decodeLiteral f e.y)

/-- Value of the encoded NAE clause under the original target values. -/
def targetValue (f : Bool) (e : Evaluation) : Nat :=
  Bool.toNat (nae e.x e.y f)

/-- Exact one-clause value preservation. -/
theorem targetValue_eq_sourceValue (f : Bool) (e : Evaluation) :
    targetValue f e = sourceValue f e := by
  unfold targetValue sourceValue
  exact congrArg Bool.toNat (nae_decode f e.x e.y)

/-- Scores of a list of source clauses and their encoded NAE clauses. -/
def sourceScore (f : Bool) (es : List Evaluation) : Nat :=
  (es.map (sourceValue f)).sum

def targetScore (f : Bool) (es : List Evaluation) : Nat :=
  (es.map (targetValue f)).sum

/-- List-level decoder: a fixed target assignment and its decoded source
assignment satisfy exactly the same number of clauses. -/
theorem targetScore_eq_sourceScore (f : Bool) (es : List Evaluation) :
    targetScore f es = sourceScore f es := by
  induction es with
  | nil => simp [targetScore, sourceScore]
  | cons e es ih =>
    change targetValue f e + targetScore f es =
      sourceValue f e + sourceScore f es
    rw [targetValue_eq_sourceValue, ih]

/-- The source orientation chosen by the decoder. -/
def decode (f : Bool) (es : List Evaluation) : List Evaluation :=
  es.map fun e =>
    { x := decodeLiteral f e.x, y := decodeLiteral f e.y }

/-- Rephrasing the list theorem using an explicit decoded list. -/
theorem targetScore_eq_decodedScore (f : Bool) (es : List Evaluation) :
    targetScore f es = ((decode f es).map
      (fun (e : Evaluation) => Bool.toNat (e.x || e.y))).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change targetValue f e + targetScore f es =
      Bool.toNat (decodeLiteral f e.x || decodeLiteral f e.y) +
        ((decode f es).map (fun (e : Evaluation) => Bool.toNat (e.x || e.y))).sum
    rw [targetValue_eq_sourceValue, ih]
    rfl

/-! ### Reverse gadget: MAX-NAE-3SAT to MAX-2SAT -/

/-- The two complementary 2-clauses on a pair of literal values. -/
def pairScore (x y : Bool) : Nat :=
  Bool.toNat (x || y) + Bool.toNat ((!x) || (!y))

/-- A pair has its baseline value one, plus one exactly when its endpoints
are different. -/
theorem pairScore_eq (x y : Bool) :
    pairScore x y = 1 + Bool.toNat (Bool.xor x y) := by
  cases x <;> cases y <;> decide

/-- The six MAX-2SAT clauses produced from a NAE triple: two for each of its
three pairs. -/
def reverseScore (x y z : Bool) : Nat :=
  pairScore x y + pairScore y z + pairScore z x

/-- Exact local identity for the reverse gadget. -/
theorem reverseScore_eq (x y z : Bool) :
    reverseScore x y z = 3 + 2 * Bool.toNat (nae x y z) := by
  cases x <;> cases y <;> cases z <;> decide

/-- Literal values in one NAE source clause. -/
structure TripleEvaluation where
  x : Bool
  y : Bool
  z : Bool

def naeValue (e : TripleEvaluation) : Nat := Bool.toNat (nae e.x e.y e.z)

def reverseValue (e : TripleEvaluation) : Nat := reverseScore e.x e.y e.z

def naeScore (es : List TripleEvaluation) : Nat := (es.map naeValue).sum

def reverseScoreList (es : List TripleEvaluation) : Nat := (es.map reverseValue).sum

/-- List-level exact score relation for the reverse reduction. -/
theorem reverseScoreList_eq (es : List TripleEvaluation) :
    reverseScoreList es = 3 * es.length + 2 * naeScore es := by
  induction es with
  | nil => simp [reverseScoreList, naeScore]
  | cons e es ih =>
    change reverseValue e + reverseScoreList es =
      3 * (es.length + 1) + 2 * (naeValue e + naeScore es)
    have hlocal : reverseValue e = 3 + 2 * naeValue e :=
      reverseScore_eq e.x e.y e.z
    rw [hlocal, ih]
    omega

/-- Arithmetic threshold for the reverse approximation transfer. -/
theorem reverse_ratio_above_random (α : ℚ) (hα : 11 / 12 < α) :
    3 / 4 < 3 * α - 2 := by
  linarith

/-- The concrete `47/50 = 0.94` MAX-2SAT ratio transfers to `41/50 = 0.82`. -/
theorem reverse_ratio_94 :
    3 * (47 / 50 : ℚ) - 2 = 41 / 50 ∧ (3 / 4 : ℚ) < 41 / 50 := by
  norm_num

end PNP.Nae
