import Theorems.Lemmas.EllipsoidPrecisionBits

open Matrix PNPMission.Ellipsoid PNPMission.RationalMatrixMass PNPMission.RationalProjector

private def progress (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

private def stepCase {k : ℕ} (label : String) (g : Fin k → ℚ) : IO Unit := do
  progress ("Checking: "++label)
  unless decide (2 ≤ k ∧ g ≠ 0) do throw (IO.userError "invalid step fixture")
  let rowsT := PNPMission.RationalPsd.materialize (rationalStepMatrix g)
  let rowsU := PNPMission.RationalPsd.materialize (rationalStepInverse g)
  let T := PNPMission.RationalPsd.matrixOfRows rowsT
  let U := PNPMission.RationalPsd.matrixOfRows rowsU
  unless decide (T*U=1 ∧ U*T=1) do throw (IO.userError "explicit step inverse failed")
  unless decide (mMass T ≤ 8*(k:ℚ)^2 ∧ mMass U ≤ 4*(k:ℚ)^2) do
    throw (IO.userError "cut-independent magnitude bound failed")
  progress ("PASS: "++label)

private def gridCase {k : ℕ} (label : String) (K : Matrix (Fin k) (Fin k) ℚ) (B : ℕ) : IO Unit := do
  unless decide (2 ≤ k ∧ mMass K ≤ (2:ℚ)^B) do throw (IO.userError "invalid grid exponent fixture")
  unless decide ((Nat.digits 2 (precisionGrid K)).length ≤ B+6*k+11) do
    throw (IO.userError "grid binary width bound failed")
  progress ("PASS: "++label)

def main : IO Unit := do
  stepCase "two dimensional normal" (![3,4] : Fin 2 → ℚ)
  stepCase "negative normal coordinate" (![-3,4] : Fin 2 → ℚ)
  stepCase "mixed huge and tiny coordinates" (![10^30,-1/10^30] : Fin 2 → ℚ)
  stepCase "very small normal" (![1/10^50,2/10^50] : Fin 2 → ℚ)
  stepCase "fractional dimension three" (![1/3,-2/7,5/11] : Fin 3 → ℚ)
  stepCase "dimension six" (fun i : Fin 6 => (i.val+1:ℕ))
  stepCase "coordinate normal dimension twelve" (fun i : Fin 12 => if i.val=0 then 1 else 0)
  let L : Matrix (Fin 2) (Fin 2) ℚ := !![2,1;0,1/10^20]
  let a : Fin 2 → ℚ := ![3,-7]
  let some K := PNPMission.RationalGaussJordan.inverse L | throw (IO.userError "fixture inverse missing")
  let rowsRaw := PNPMission.RationalPsd.materialize (rationalNextMatrix a L)
  let raw := PNPMission.RationalPsd.matrixOfRows rowsRaw
  let some R := PNPMission.RationalGaussJordan.inverse raw | throw (IO.userError "raw next inverse missing")
  unless decide (mMass R ≤ 4*(2:ℚ)^2*mMass K) do throw (IO.userError "raw inverse bound failed")
  progress "PASS: anisotropic raw next inverse"
  let mut c : Fin 2 → ℚ := 0
  let mut F : Matrix (Fin 2) (Fin 2) ℚ := 1
  let mut oldInv : Matrix (Fin 2) (Fin 2) ℚ := 1
  for t in List.range 16 do
    progress s!"Checking bounded cut {t+1}/16"
    let a : Fin 2 → ℚ := if t%2=0 then ![3,4] else ![4,-3]
    let some (D,(b,N)) := precisionRoundAfterStep c a F | throw (IO.userError "adaptive cut failed")
    let some Q := PNPMission.RationalGaussJordan.inverse N | throw (IO.userError "rounded inverse missing")
    unless decide (mMass Q ≤ 8*(2:ℚ)^2*mMass oldInv ∧ mMass Q ≤ (8*(2:ℚ)^2)^(t+1)*2) do
      throw (IO.userError "inverse trace bound failed")
    unless decide ((Nat.digits 2 D).length ≤ 2+(3+2*2)*t+8*2+13) do
      throw (IO.userError "uniform trace grid width failed")
    for i in List.finRange 2 do
      unless decide ((Nat.digits 2 (b i).den).length ≤ 2+(3+2*2)*t+8*2+13) do
        throw (IO.userError "center denominator width failed")
    c := b
    F := N
    oldInv := Q
  progress "PASS: sixteen inverse-growth and precision-width trace checks"
  gridCase "identity inverse width" (1:Matrix (Fin 2) (Fin 2) ℚ) 2
  gridCase "inverse magnitude 2^201" ((2^200:ℚ) • (1:Matrix (Fin 2) (Fin 2) ℚ)) 201
  gridCase "tiny inverse mass" ((1/10^50:ℚ) • (1:Matrix (Fin 2) (Fin 2) ℚ)) 1
  gridCase "dense matrix grid width" (fun _ _ : Fin 6 => (1:ℚ)) 6
  progress "PASS: 13 conditioning and precision-width runtime groups."
