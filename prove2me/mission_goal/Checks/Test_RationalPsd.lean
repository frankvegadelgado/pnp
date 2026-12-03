import Theorems.Lemmas.SdpSeparation
import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.unnecessarySeqFocus false
open PNPMission.RationalPsd

private def checkCase {n : ℕ} (label : String) (A : Matrix (Fin n) (Fin n) ℚ)
    (hs : ∀ i j, A i j=A j i) (expected : Bool) : IO Unit := do
  let actual := isPsd A hs
  unless actual == expected do
    throw (IO.userError (label++": wrong PSD verdict"))
  match negativeDirection? A hs with
  | none =>
      unless actual do throw (IO.userError (label++": rejected without a witness"))
  | some v =>
      unless decide (quad A v < 0) do throw (IO.userError (label++": invalid negative vector"))
      if actual then throw (IO.userError (label++": accepted with negative vector"))
  IO.println ("PASS "++label)

private def checkSeparation {n k : ℕ} (label : String) (eps : ℚ)
    (cuts : Fin k → AffineCut n) (A : Matrix (Fin n) (Fin n) ℚ)
    (hs : ∀ i j, A i j=A j i) (expected : Bool) : IO Unit := do
  unless checkFeasible eps cuts A hs == expected do
    throw (IO.userError (label++": wrong feasibility verdict"))
  match separate eps cuts A hs with
  | .accepted _ =>
      unless expected do throw (IO.userError (label++": unexpected acceptance"))
  | .separated cut _ _ =>
      unless decide (cut.eval A < 0) do throw (IO.userError (label++": cut does not reject input"))
  IO.println ("PASS "++label)

def main : IO Unit := do
  checkCase "empty" (fun i : Fin 0 => i.elim0) (by intro i; exact i.elim0) true
  checkCase "negative diagonal" !![(-1:ℚ)] (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) false
  checkCase "zero scalar" !![(0:ℚ)] (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) true
  checkCase "positive scalar" !![(3/7:ℚ)] (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) true
  checkCase "zero pivot nonzero row" !![(0:ℚ),1;1,0] (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) false
  checkCase "zero row positive tail" !![(0:ℚ),0;0,2] (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) true
  checkCase "rank one" !![(1:ℚ),2;2,4] (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) true
  checkCase "negative Schur complement" !![(1:ℚ),2;2,1] (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) false
  checkCase "three-variable indefinite" !![(1:ℚ),(-9/10),(-9/10);(-9/10),1,(-9/10);(-9/10),(-9/10),1]
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) false
  checkCase "tiny exact negative eigenvalue" !![(1:ℚ),1;1,(1-1/100000000000000000000)]
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) false
  let noCuts : Fin 0 → AffineCut 2 := Fin.elim0
  checkSeparation "PSD-only reject" 0 noCuts !![(1:ℚ),2;2,1] (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) false
  checkSeparation "shift exactly reaches PSD boundary" 1 noCuts !![(1:ℚ),2;2,1] (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) true
  checkSeparation "shift below PSD boundary" (99999/100000) noCuts !![(1:ℚ),2;2,1] (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) false
  let diagCuts : Fin 2 → AffineCut 1 := ![⟨!![(1:ℚ)],-1⟩,⟨!![(-1:ℚ)],1⟩]
  checkSeparation "diagonal equality pass" (1/100000) diagCuts !![(1:ℚ)] (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) true
  checkSeparation "lower affine inequality fail" (1/100000) diagCuts !![(0:ℚ)] (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) false
  checkSeparation "upper affine inequality fail" (1/100000) diagCuts !![(2:ℚ)] (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) false
  IO.println "PASS: 16 exact rational oracle/separation cases"
