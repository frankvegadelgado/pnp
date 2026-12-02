/-
Definitions for the parts of `PNPMission.bhpz_algorithm`: compact instances, the basic
semidefinite relaxation of MAX NAE-3SAT with rational entries, and the bit encoding of a rational
matrix.

An instance `Ψ` with `m` clauses is compact when all its variables are below `3m`. A rational
matrix `X` indexed by `Fin (3m)` is feasible for `Ψ` when it is positive semidefinite, has unit
diagonal, and, for every clause, the three literal correlations `a, b, d` satisfy the four
inequalities `a + b + d ≥ -1`, `a - b - d ≥ -1`, `-a + b - d ≥ -1`, `-a - b + d ≥ -1`, that is,
they are the pairwise correlations of a distribution on the eight `±1` assignments of the clause.
The relaxed value of a clause is `(3 - a - b - d)/4`.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Instances
open PNP.Gadget PNP.Semantics
open PNPMission

namespace PNPMission.BHPZLink

/-- All variables of the instance are below `3m`. -/
def CompactInst {m : ℕ} (Ψ : Fin m → Clause ℕ) : Prop :=
  ∀ i, (Ψ i).1.1 < 3 * m ∧ (Ψ i).2.1.1 < 3 * m ∧ (Ψ i).2.2.1 < 3 * m

/-- A rational number written as the sign of its numerator, the absolute value of the numerator
and the denominator. -/
def ratBits (q : ℚ) : List Bool :=
  [decide (0 ≤ q.num)] ++ natBits q.num.natAbs ++ natBits q.den

/-- A square rational matrix written row by row. -/
def matBits {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) : List Bool :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => ratBits (X i j)

/-- The entry of `X` at natural-number indices, `0` outside the matrix. -/
def ext {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) (a b : ℕ) : ℚ :=
  if h : a < n ∧ b < n then X ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

/-- Correlation of two signed literals: negating one literal negates the correlation. -/
def litCorr {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) (x y : ℕ × Bool) : ℚ :=
  (if x.2 = y.2 then 1 else -1) * ext X x.1 y.1

/-- Relaxed value of a not-all-equal clause. -/
def clauseSdp {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) (c : Clause ℕ) : ℚ :=
  (3 - litCorr X c.1 c.2.1 - litCorr X c.2.1 c.2.2 - litCorr X c.2.2 c.1) / 4

/-- Relaxed value of an instance. -/
def sdpVal {m n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) (Ψ : Fin m → Clause ℕ) : ℚ :=
  ∑ i, clauseSdp X (Ψ i)

/-- The four local-distribution inequalities of a clause. -/
def ClauseLocal {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) (c : Clause ℕ) : Prop :=
  -1 ≤ litCorr X c.1 c.2.1 + litCorr X c.2.1 c.2.2 + litCorr X c.2.2 c.1 ∧
  -1 ≤ litCorr X c.1 c.2.1 - litCorr X c.2.1 c.2.2 - litCorr X c.2.2 c.1 ∧
  -1 ≤ -litCorr X c.1 c.2.1 + litCorr X c.2.1 c.2.2 - litCorr X c.2.2 c.1 ∧
  -1 ≤ -litCorr X c.1 c.2.1 - litCorr X c.2.1 c.2.2 + litCorr X c.2.2 c.1

/-- Feasible solutions of the basic semidefinite relaxation. -/
def Feasible {m n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) (Ψ : Fin m → Clause ℕ) : Prop :=
  (X.map (fun q : ℚ => (q : ℝ))).PosSemidef ∧ (∀ i, X i i = 1) ∧ ∀ i, ClauseLocal X (Ψ i)

end PNPMission.BHPZLink
