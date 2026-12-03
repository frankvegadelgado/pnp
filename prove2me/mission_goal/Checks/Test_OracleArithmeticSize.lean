import Theorems.Lemmas.SdpOracleArithmeticSize
import Theorems.Lemmas.RationalInverseSize

open Matrix PNPMission.RationalArithmeticBounds PNPMission.RationalPsd
open PNPMission.BHPZLink

private def bounded (q : ℚ) (B : ℕ) : Bool :=
  decide (q.num.natAbs ≤ 2^B ∧ q.den ≤ 2^B)
private def progress (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

private def detCase {n : ℕ} (label : String) (A : Matrix (Fin n) (Fin n) ℚ) (B : ℕ) : IO Unit := do
  for i in List.finRange n do
    for j in List.finRange n do
      unless bounded (A i j) B do throw (IO.userError "det fixture invalid")
  let D := matrixDen A
  unless decide (0 < D ∧ D ≤ 2^(n*n*B)) do throw (IO.userError "common denominator size failed")
  let Z := clearedMatrix A
  for i in List.finRange n do
    for j in List.finRange n do
      unless decide ((A i j).den ∣ D) do throw (IO.userError "common denominator divisibility failed")
      unless decide ((Z i j:ℚ) = (D:ℚ)*A i j) do throw (IO.userError "cleared entry identity failed")
      unless decide ((Z i j).natAbs ≤ 2^(B+n*n*B)) do throw (IO.userError "cleared entry size failed")
  let H := n*n+n*(B+n*n*B)+n*n*n*B
  unless decide (A.det = (Z.det:ℚ)/(D:ℚ)^n) do throw (IO.userError "determinant identity failed")
  unless bounded A.det H do throw (IO.userError "rational determinant size failed")
  unless decide ((ratBits A.det).length ≤ 4*H+7) do throw (IO.userError "determinant encoding bound failed")
  progress ("PASS: "++label)

private def oracleCase {n : ℕ} (label : String)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (B : ℕ) (v : Fin n → ℚ) (V : ℕ)
    (expectedNegative : Bool) (hs : ∀ i j, A i j = A j i) : IO Unit := do
  for i in List.finRange (n+1) do
    for j in List.finRange (n+1) do
      unless bounded (A i j) B do throw (IO.userError "oracle fixture invalid")
  for i in List.finRange n do
    unless bounded (v i) V do throw (IO.userError "witness fixture invalid")
    unless bounded (-(A i.succ i.succ+1)/(2*A 0 i.succ)) (2*B+2) do
      throw (IO.userError "zero pivot witness head bound failed")
    for j in List.finRange n do
      unless bounded (schur A i j) (4*B+1) do throw (IO.userError "Schur bound failed")
  unless bounded (rowDot A v) (n*(B+V+1)) &&
      bounded (-rowDot A v/A 0 0) (n*(B+V+1)+B) do
    throw (IO.userError "lifted witness head bound failed")
  unless bounded (quad (tail A) v) (n*(V+n*(B+V+1)+1)) do
    throw (IO.userError "quadratic evaluation size failed")
  let eps : ℚ := 1/100000
  let E := 17
  let U := chart A
  let S := shift U eps
  for i in List.finRange (n+1) do
    for j in List.finRange (n+1) do
      unless bounded (U i j) (2*B+2) && bounded (S i j) (2*B+2+E+1) do
        throw (IO.userError "chart or shifted matrix size failed")
  -- Actual elimination, including its recursive witness construction.
  -- The measured witness exponent W is used only to check local cut formulas.
  let ans := inspect A hs
  let neg ← match ans with
    | .positive _ => pure false
    | .negative w _ => do
      unless decide (quad A w < 0) do throw (IO.userError "negative witness invalid")
      let W := (List.finRange (n+1)).foldl (fun b i => max b (ratBits (w i)).length) 0
      let H := psdCut eps w
      let C := chartCut H
      for i in List.finRange (n+1) do
        for j in List.finRange (n+1) do
          unless bounded (H.coeff i j) (2*W) && bounded (C.coeff i j) (4*W+2) do
            throw (IO.userError "PSD cut coefficient size failed")
      unless bounded H.bias (E+(n+1)*(2*W+1)) &&
          bounded C.bias (E+2*(n+1)*(2*W+1)+1) do
        throw (IO.userError "PSD cut bias size failed")
      unless decide (H.eval A = quad (shift A eps) w ∧ C.eval A = H.eval U) do
        throw (IO.userError "cut identities failed")
      unless bounded (H.eval A) ((n+1)*((n+1)*(2*W+B+1)+1)+(E+(n+1)*(2*W+1))+1) do
        throw (IO.userError "affine evaluation bound failed")
      pure true
  unless neg == expectedNegative do throw (IO.userError "unexpected PSD answer")
  progress ("PASS: "++label)

private def inverseCase {n : ℕ} (label : String) (A : Matrix (Fin n) (Fin n) ℚ)
    (B : ℕ) (expectedSome : Bool) : IO Unit := do
  for i in List.finRange n do
    for j in List.finRange n do
      unless bounded (A i j) B do throw (IO.userError "inverse fixture invalid")
  match PNPMission.RationalGaussJordan.inverse A with
  | none =>
    unless !expectedSome do throw (IO.userError "missing inverse")
  | some K =>
    unless expectedSome do throw (IO.userError "unexpected inverse")
    unless decide (A*K=1 ∧ K*A=1) do throw (IO.userError "inverse identities failed")
    let H := n*n+n*(B+n*n*B)+n*n*n*B
    for i in List.finRange n do
      for j in List.finRange n do
        unless bounded (K i j) (2*H) do throw (IO.userError "inverse output size failed")
        unless decide ((ratBits (K i j)).length ≤ 8*H+7) do
          throw (IO.userError "inverse output encoding size failed")
  progress ("PASS: "++label)

private def minorCase (label : String) (A : Matrix (Fin 3) (Fin 3) ℚ) (B : ℕ) : IO Unit := do
  for i in List.finRange 3 do
    for j in List.finRange 3 do
      unless bounded (A i j) B do throw (IO.userError "minor fixture invalid")
  let p : Fin 2 → Fin 3 := ![0,2]
  let q : Fin 2 → Fin 3 := ![1,2]
  let x := (A.submatrix p q).det
  let y := (A.submatrix q p).det
  let H := 2*2+2*(B+2*2*B)+2*2*2*B
  unless bounded x H && bounded y H && bounded (x/y) (H+H) do
    throw (IO.userError "selected minor or ratio size failed")
  progress ("PASS: "++label)

def main : IO Unit := do
  detCase "empty determinant" (0 : Matrix (Fin 0) (Fin 0) ℚ) 0
  detCase "scalar rational determinant" (!![(-7/13)] : Matrix (Fin 1) (Fin 1) ℚ) 4
  detCase "coprime denominator determinant" (!![1/3,2/5;-7/11,13/17] : Matrix (Fin 2) (Fin 2) ℚ) 5
  detCase "singular determinant" (!![1/3,2/5;2/3,4/5] : Matrix (Fin 2) (Fin 2) ℚ) 4
  detCase "mixed magnitude determinant" (!![10^30,1/10^20;-1/7,2/11] : Matrix (Fin 2) (Fin 2) ℚ) 128
  detCase "three dimensional determinant" (!![1/2,1/3,1/5;2/7,3/11,5/13;7/17,11/19,13/23] : Matrix (Fin 3) (Fin 3) ℚ) 5
  detCase "four dimensional determinant" (!![2,1,0,0;1,2,1,0;0,1,2,1;0,0,1,2] : Matrix (Fin 4) (Fin 4) ℚ) 2
  oracleCase "positive definite oracle" (!![2,1;1,2] : Matrix (Fin 2) (Fin 2) ℚ) 2 ![1/3] 2 false (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
  oracleCase "negative first pivot" (!![-1,1/3;1/3,1] : Matrix (Fin 2) (Fin 2) ℚ) 2 ![2/3] 2 true (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
  oracleCase "zero pivot with nonzero row" (!![0,1/7;1/7,2/3] : Matrix (Fin 2) (Fin 2) ℚ) 3 ![1] 0 true (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
  oracleCase "zero row recursive negative" (!![0,0;0,-1/13] : Matrix (Fin 2) (Fin 2) ℚ) 4 ![1/2] 1 true (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
  oracleCase "positive pivot negative Schur complement" (!![1,2;2,1] : Matrix (Fin 2) (Fin 2) ℚ) 2 ![-2/3] 2 true (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
  oracleCase "recursive three dimensional witness" (!![1,0,1/3;0,1,2;1/3,2,1] : Matrix (Fin 3) (Fin 3) ℚ) 2 ![1/3,-1/5] 3 true (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
  oracleCase "zero matrix oracle" (0 : Matrix (Fin 3) (Fin 3) ℚ) 0 ![0,0] 0 false (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
  oracleCase "large and tiny oracle coefficients" (!![1/10^20,1/7;1/7,-10^30] : Matrix (Fin 2) (Fin 2) ℚ) 128 ![1/10^20] 128 true (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
  inverseCase "empty inverse output" (0 : Matrix (Fin 0) (Fin 0) ℚ) 0 true
  inverseCase "pivot swapped rational inverse" (!![0,1/3;2/5,7/11] : Matrix (Fin 2) (Fin 2) ℚ) 4 true
  inverseCase "singular inverse rejection" (!![1,2;2,4] : Matrix (Fin 2) (Fin 2) ℚ) 2 false
  inverseCase "mixed magnitude inverse output" (!![10^30,1/10^20;-1/7,2/11] : Matrix (Fin 2) (Fin 2) ℚ) 128 true
  inverseCase "three dimensional inverse output" (!![2,1,0;1,2,1;0,1,2] : Matrix (Fin 3) (Fin 3) ℚ) 2 true
  minorCase "selected nonzero minor ratio" (!![1/2,1/3,1/5;2/7,3/11,5/13;7/17,11/19,13/23] : Matrix (Fin 3) (Fin 3) ℚ) 5
  minorCase "selected zero minor ratio" (0 : Matrix (Fin 3) (Fin 3) ℚ) 0
  progress "PASS: all oracle, determinant and inverse output size tests"
