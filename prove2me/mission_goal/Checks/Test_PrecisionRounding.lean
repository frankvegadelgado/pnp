import Theorems.Lemmas.EllipsoidPrecision

open Matrix PNPMission.Ellipsoid PNPMission.RationalMatrixMass

private def progress (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

private def roundingCase {k : ℕ} (label : String) (c : Fin k → ℚ)
    (L : Matrix (Fin k) (Fin k) ℚ) (expected : Bool) : IO Unit := do
  progress ("Checking: "++label)
  let result := precisionRoundState c L
  unless result.isSome == expected do throw (IO.userError ("precision result: "++label))
  if let some (D,(b,N)) := result then
    let some K := PNPMission.RationalGaussJordan.inverse L | throw (IO.userError "input inverse missing")
    unless decide (0 < D ∧ D=precisionGrid K ∧
        4*(1+mMass K)*((k:ℚ)^2/D) ≤ roundTolerance k) do
      throw (IO.userError "chosen grid budget failed")
    unless decide (b=roundCenter D c ∧ N=roundGrowthQ k • PNPMission.RationalGrid.roundMatrix D L) do
      throw (IO.userError "rounded coordinates failed")
    let some J := PNPMission.RationalGaussJordan.inverse (PNPMission.RationalGrid.roundMatrix D L) |
      throw (IO.userError "rounded factor inverse missing")
    unless decide (RoundCertificate D c L J K) do throw (IO.userError "chosen grid not accepted")
    let some invN := PNPMission.RationalGaussJordan.inverse N | throw (IO.userError "output inverse missing")
    unless decide (N*invN=1 ∧ invN*N=1) do throw (IO.userError "rounded factor singular")
  progress ("PASS: "++label)

def main : IO Unit := do
  let I : Matrix (Fin 2) (Fin 2) ℚ := 1
  roundingCase "fractional center" (![1/3,-1/7] : Fin 2 → ℚ) I true
  roundingCase "huge and tiny center coordinates" (![10^50,-1/10^60] : Fin 2 → ℚ) I true
  roundingCase "factor scale 10^-40" (0:Fin 2 → ℚ) ((1/10^40:ℚ) • I) true
  roundingCase "factor scale 10^40" (0:Fin 2 → ℚ) ((10^40:ℚ) • I) true
  roundingCase "nearly singular coupled factor" (![1/3,-1/3] : Fin 2 → ℚ)
    (!![1,1;1,1+1/10^30] : Matrix (Fin 2) (Fin 2) ℚ) true
  roundingCase "row pivot factor" (0:Fin 2 → ℚ) (!![0,2;3,4] : Matrix (Fin 2) (Fin 2) ℚ) true
  roundingCase "dense dimension three" (fun _ : Fin 3 => 1/7)
    (!![0,1,2;1,0,3;4,5,6] : Matrix (Fin 3) (Fin 3) ℚ) true
  let triangular : Matrix (Fin 6) (Fin 6) ℚ := fun i j =>
    if i=j then i.val+1 else if i.val<j.val then (1:ℚ)/(j.val+1:ℕ) else 0
  roundingCase "triangular dimension six" (fun _ : Fin 6 => -1/11) triangular true
  roundingCase "zero singular input" (0:Fin 2 → ℚ) 0 false
  roundingCase "duplicate rows rejected" (0:Fin 2 → ℚ) (!![1,2;1,2] : Matrix (Fin 2) (Fin 2) ℚ) false
  roundingCase "dimension zero rejected" (0:Fin 0 → ℚ) 1 false
  roundingCase "dimension one rejected" (0:Fin 1 → ℚ) 1 false
  let a : Fin 2 → ℚ := ![3,4]
  let some (_D,(b,N)) := precisionRoundAfterStep (0:Fin 2 → ℚ) a I |
    throw (IO.userError "guaranteed central cut failed")
  let some invN := PNPMission.RationalGaussJordan.inverse N | throw (IO.userError "cut inverse missing")
  for x in ([![0,0],![-1,0],![0,-1],![-3/5,-4/5],![4/5,-3/5],![-4/5,3/5]] : List (Fin 2 → ℚ)) do
    let v := invN *ᵥ (x-b)
    unless decide (x ⬝ᵥ x ≤ 1 ∧ a ⬝ᵥ x ≤ 0 ∧ v ⬝ᵥ v ≤ 1 ∧ b+N *ᵥ v=x) do
      throw (IO.userError "adaptive cut containment sample failed")
  progress "PASS: adaptive central cut and six sample points"
  let mut center : Fin 2 → ℚ := 0
  let mut factor : Matrix (Fin 2) (Fin 2) ℚ := 1
  for r in List.range 16 do
    progress s!"Checking adaptive cut {r+1}/16"
    let a : Fin 2 → ℚ := if r%2=0 then ![3,4] else ![4,-3]
    unless decide (a ᵥ* factor ≠ 0) do throw (IO.userError "zero transformed normal")
    let some (D,(b,N)) := precisionRoundAfterStep center a factor |
      throw (IO.userError "adaptive cut failed to accept its computed grid")
    let some invN := PNPMission.RationalGaussJordan.inverse N | throw (IO.userError "adaptive next inverse missing")
    unless decide (N*invN=1 ∧ invN*N=1) do throw (IO.userError "adaptive output singular")
    for i in List.finRange 2 do
      unless decide ((b i).den ≤ D) do throw (IO.userError "center denominator exceeds grid")
    center := b
    factor := N
  progress "PASS: sixteen cuts with automatically chosen precision"
  progress "PASS: 14 guaranteed precision runtime groups."
