import Theorems.Lemmas.EllipsoidCutArithmeticSize

open Matrix PNPMission.RationalArithmeticBounds PNPMission.RationalSqrt PNPMission.Ellipsoid
open PNPMission.BHPZLink

private def progress (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

private def bounded (q : ℚ) (B : ℕ) : Bool := decide (q.num.natAbs ≤ 2^B ∧ q.den ≤ 2^B)

@[noinline] private def vectorData {k : ℕ} (g : Fin k → ℚ) : Vector ℚ k := Vector.ofFn g

private def arithmeticCase (label : String) (q r : ℚ) (A B : ℕ) : IO Unit := do
  unless bounded q A && bounded r B do throw (IO.userError "arithmetic fixture invalid")
  unless bounded (-q) A && bounded q⁻¹ A && bounded (q*r) (A+B) &&
      bounded (q/r) (A+B) && bounded (q+r) (A+B+1) && bounded (q-r) (A+B+1) do
    throw (IO.userError "rational arithmetic size closure failed")
  unless decide ((ratBits (q+r)).length ≤ 4*(A+B+1)+7) do throw (IO.userError "arithmetic encoding bound failed")
  progress ("PASS: "++label)

private def sqrtCase (label : String) (q eps : ℚ) (B E : ℕ) : IO Unit := do
  progress ("Checking: "++label)
  unless bounded q B && bounded eps E do throw (IO.userError "sqrt fixture invalid")
  let scale := precision q eps
  let T := q.num.toNat*q.den*scale^2
  unless bounded ((q+1)/(eps*q)) (2*B+E+1) do throw (IO.userError "sqrt precision argument bound failed")
  unless decide (scale ≤ 2^(2*B+E+2) ∧ T ≤ 2^(6*B+2*E+4) ∧
      Nat.sqrt T+1 ≤ 2^(6*B+2*E+5) ∧ q.den*scale ≤ 2^(3*B+E+2)) do
    throw (IO.userError "sqrt integer work bound failed")
  unless bounded (relativeUpperSqrt q eps) (6*B+2*E+5) do throw (IO.userError "sqrt rational size failed")
  progress ("PASS: "++label)

private def parameterCase (k : ℕ) : IO Unit := do
  unless bounded (rationalMu k) (2*k+3) && bounded (rationalMu k/16) (2*k+7) &&
      bounded (rationalGamma k) (2*k+6) && bounded ((k:ℚ)/((k:ℚ)+1)) (2*k+1) &&
      bounded (rationalAlpha k) (28*k+25) do throw (IO.userError "dimension parameter size bound failed")
  progress s!"PASS: parameter sizes dimension {k}"

private def checkCutWork {k : ℕ} (c a : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ) (A B C : ℕ) : IO Unit := do
  for i in List.finRange k do
    unless decide ((ratBits (a i)).length ≤ A ∧ (ratBits (c i)).length ≤ C) do throw (IO.userError "encoded vector input bound invalid")
    for j in List.finRange k do
      unless decide ((ratBits (L i j)).length ≤ B) do throw (IO.userError "encoded factor input bound invalid")
  let gd := vectorData (a ᵥ* L)
  let g := fun i => gd[i.val]
  let G := k*(A+B+1)
  for i in List.finRange k do
    unless bounded (g i) G do throw (IO.userError "transformed normal size failed")
  unless bounded (g ⬝ᵥ g) (k*(2*G+1)) && bounded (normUpper g) (normalNormBits k G) do
    throw (IO.userError "normalization size failed")
  let tr := PNPMission.RationalPsd.materialize (rationalStepMatrix g)
  let T := PNPMission.RationalPsd.matrixOfRows tr
  let shift := vectorData (rationalStepShift g)
  for i in List.finRange k do
    unless bounded shift[i.val] (stepShiftBits k G) do throw (IO.userError "step shift size failed")
    for j in List.finRange k do
      unless bounded (T i j) (stepMatrixBits k G) do throw (IO.userError "step matrix size failed")
  let nr := PNPMission.RationalPsd.materialize (rationalNextMatrix a L)
  let N := PNPMission.RationalPsd.matrixOfRows nr
  let nextC := vectorData (rationalNextCenter c a L)
  for i in List.finRange k do
    unless bounded nextC[i.val] (nextCenterBits k A B C) do throw (IO.userError "raw next center size failed")
    unless decide ((ratBits nextC[i.val]).length ≤ 4*nextCenterBits k A B C+7) do throw (IO.userError "raw center encoded size failed")
    for j in List.finRange k do
      unless bounded (N i j) (nextFactorBits k A B) do throw (IO.userError "raw next factor size failed")
      unless decide ((ratBits (N i j)).length ≤ 4*nextFactorBits k A B+7) do throw (IO.userError "raw factor encoded size failed")

private def cutCase {k : ℕ} (label : String) (c a : Fin k → ℚ)
    (L : Matrix (Fin k) (Fin k) ℚ) (A B C : ℕ) : IO Unit := do
  progress ("Checking: "++label)
  checkCutWork c a L A B C
  progress ("PASS: "++label)

private def maxVectorBits {k : ℕ} (v : Fin k → ℚ) : ℕ :=
  (List.finRange k).foldl (fun b i => max b (ratBits (v i)).length) 0
private def maxMatrixBits {k : ℕ} (L : Matrix (Fin k) (Fin k) ℚ) : ℕ :=
  (List.finRange k).foldl (fun b i => max b (maxVectorBits (L i))) 0

def main : IO Unit := do
  arithmeticCase "signed fractional arithmetic" (1/3) (-5/7) 8 8
  arithmeticCase "zero arithmetic" 0 0 0 0
  arithmeticCase "large mixed arithmetic" (2^100/3) (-1/10^40) 128 160
  arithmeticCase "division by zero size" (-7) 0 3 0
  arithmeticCase "coprime large denominators" (1/(2^127-1)) (1/(2^107-1)) 128 108
  let L : List ℚ := [1/3,-4/5,7/11,0,-13/17,19/23]
  for n in List.range (L.length+1) do
    unless bounded (L.take n).sum (L.length*(8+1)) do throw (IO.userError "prefix sum size bound failed")
  progress "PASS: all finite-sum prefixes"
  sqrtCase "positive square root" 2 (1/100) 2 8
  sqrtCase "tiny square root and tolerance" (1/10^50) (1/10^20) 200 80
  sqrtCase "huge square root" (10^50) (1/128) 200 8
  sqrtCase "zero radical size" 0 (1/8) 0 3
  sqrtCase "negative radical and tolerance size" (-3/7) (-1/8) 3 3
  sqrtCase "zero tolerance size" 2 0 2 0
  for k in [0,1,2,3,6] do parameterCase k
  cutCase "ordinary raw cut" (![1/3,-1/7] : Fin 2 → ℚ) ![3,4] 1 64 64 64
  cutCase "zero normal raw arithmetic" (0:Fin 2 → ℚ) 0 1 64 64 64
  cutCase "mixed scale raw cut" (![10^50,-1/10^40] : Fin 2 → ℚ) ![1/10^40,10^30]
    (!![2,1;0,1/10^20] : Matrix (Fin 2) (Fin 2) ℚ) 512 512 512
  cutCase "dense dimension three raw cut" (fun _ : Fin 3 => -1/7) ![2,-3,5]
    (!![0,1,2;1,0,3;4,5,6] : Matrix (Fin 3) (Fin 3) ℚ) 64 64 64
  cutCase "diagonal dimension six raw cut" (fun _ : Fin 6 => 1/11) (fun i : Fin 6 => (i.val+1:ℕ))
    (fun i j : Fin 6 => if i=j then i.val+1 else 0) 64 64 64
  let mut c : Fin 2 → ℚ := 0
  let mut F : Matrix (Fin 2) (Fin 2) ℚ := 1
  for t in List.range 16 do
    progress s!"Checking raw arithmetic at cut {t+1}/16"
    let a : Fin 2 → ℚ := if t%2=0 then ![3,4] else ![4,-3]
    checkCutWork c a F (maxVectorBits a) (maxMatrixBits F) (maxVectorBits c)
    let some (_,(b,N)) := precisionRoundAfterStep c a F | throw (IO.userError "adaptive cut failed")
    c := b
    F := N
  progress "PASS: sixteen raw-cut temporary arithmetic checks"
  progress "PASS: 23 rational arithmetic and normalization runtime groups."
