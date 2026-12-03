import Theorems.Lemmas.EllipsoidAutoRounding

open Matrix PNPMission.Ellipsoid PNPMission.RationalGaussJordan

private def progress (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

private def inverseCase {n : ℕ} (label : String) (A : Matrix (Fin n) (Fin n) ℚ)
    (expected : Bool) : IO Unit := do
  progress ("Checking: "++label)
  let result := inverse A
  unless result.isSome == expected do throw (IO.userError ("inverse result: "++label))
  if let some B := result then
    unless decide (A*B=1 ∧ B*A=1) do throw (IO.userError ("inverse identities: "++label))
  progress ("PASS: "++label)

private def roundCase {n : ℕ} (label : String) (D : ℕ) (c : Fin n → ℚ)
    (L : Matrix (Fin n) (Fin n) ℚ) (expected : Bool) : IO Unit := do
  let result := autoRoundState D c L
  unless result.isSome == expected do throw (IO.userError ("automatic rounding: "++label))
  if let some (b,N) := result then
    unless decide (b=roundCenter D c ∧ N=roundGrowthQ n • PNPMission.RationalGrid.roundMatrix D L) do
      throw (IO.userError ("automatic rounded output: "++label))
  progress ("PASS: "++label)

private def triangular (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := fun i j =>
  if i=j then (i.val+1:ℕ) else if i.val<j.val then (1:ℚ)/(j.val+1:ℕ) else 0

def main : IO Unit := do
  inverseCase "empty inverse" (1:Matrix (Fin 0) (Fin 0) ℚ) true
  inverseCase "one positive entry" (fun _ _ : Fin 1 => (3:ℚ)/7) true
  inverseCase "one zero entry" (0:Matrix (Fin 1) (Fin 1) ℚ) false
  inverseCase "row pivot required" (!![0,2;3,4] : Matrix (Fin 2) (Fin 2) ℚ) true
  inverseCase "negative diagonal" (!![-2,0;0,-3] : Matrix (Fin 2) (Fin 2) ℚ) true
  inverseCase "dense pivoted factor" (!![0,1,2;1,0,3;4,5,6] : Matrix (Fin 3) (Fin 3) ℚ) true
  let cyclic : Matrix (Fin 6) (Fin 6) ℚ := fun i j => if (i.val+1)%6=j.val then 1 else 0
  inverseCase "six cyclic row pivots" cyclic true
  inverseCase "upper triangular dimension 12" (triangular 12) true
  inverseCase "upper triangular dimension 24" (triangular 24) true
  inverseCase "zero factor dimension 4" (0:Matrix (Fin 4) (Fin 4) ℚ) false
  let duplicate : Matrix (Fin 4) (Fin 4) ℚ := fun i j => if i.val=3 then (if j.val=0 then 1 else 0) else (if i=j then 1 else 0)
  inverseCase "duplicate row" duplicate false
  let zeroColumn : Matrix (Fin 4) (Fin 4) ℚ := fun i j => if j.val=0 then 0 else if i=j then 1 else 0
  inverseCase "zero first column" zeroColumn false
  inverseCase "rank one factor" (fun i j : Fin 4 => ((i.val+1)*(j.val+1):ℕ)) false
  for a in ([-1,0,1] : List ℚ) do
    for b in ([-1,0,1] : List ℚ) do
      for c in ([-1,0,1] : List ℚ) do
        for d in ([-1,0,1] : List ℚ) do
          let A : Matrix (Fin 2) (Fin 2) ℚ := !![a,b;c,d]
          let result := inverse A
          unless result.isSome == decide (a*d-b*c ≠ 0) do
            throw (IO.userError "exhaustive 2x2 classification failed")
          if let some B := result then
            unless decide (A*B=1 ∧ B*A=1) do throw (IO.userError "exhaustive 2x2 inverse failed")
  progress "PASS: all 81 ternary two-dimensional matrices"
  let c : Fin 2 → ℚ := ![1/3,-1/3]
  let I : Matrix (Fin 2) (Fin 2) ℚ := 1
  roundCase "automatic identity rounding" 1000 c I true
  roundCase "automatic coarse grid rejected" 10 c I false
  roundCase "automatic singular grid rejected" 1 c ((1/5:ℚ) • I) false
  roundCase "automatic scaled factor rounding" 10000 c ((1/5:ℚ) • I) true
  let a : Fin 2 → ℚ := ![3,4]
  let some (b,N) := autoRoundAfterStep 1000000000 (0:Fin 2 → ℚ) a I |
    throw (IO.userError "automatic central-cut rounding rejected")
  let some invN := inverse N | throw (IO.userError "automatic next inverse missing")
  for x in ([![0,0],![-1,0],![0,-1],![-3/5,-4/5],![4/5,-3/5],![-4/5,3/5]] : List (Fin 2 → ℚ)) do
    let v := invN *ᵥ (x-b)
    unless decide (x ⬝ᵥ x ≤ 1 ∧ a ⬝ᵥ x ≤ 0 ∧ v ⬝ᵥ v ≤ 1 ∧ b+N *ᵥ v=x) do
      throw (IO.userError "automatic central-cut sample containment failed")
  progress "PASS: automatic central cut with six sample points"
  roundCase "automatic dimension one rejected" 1000 (0:Fin 1 → ℚ) 1 false
  roundCase "automatic zero grid rejected" 0 (0:Fin 2 → ℚ) I false
  let mut center : Fin 2 → ℚ := 0
  let mut factor : Matrix (Fin 2) (Fin 2) ℚ := 1
  for r in List.range 16 do
    progress s!"Checking rounded cut {r+1}/16"
    let a : Fin 2 → ℚ := if r%2=0 then ![3,4] else ![4,-3]
    let some (b,N) := autoRoundAfterStep 1000000000000 center a factor |
      throw (IO.userError "automatic repeated cut rejected")
    let some invN := inverse N | throw (IO.userError "repeated cut inverse missing")
    unless decide (N*invN=1 ∧ invN*N=1) do throw (IO.userError "repeated inverse invalid")
    for i in List.finRange 2 do
      unless decide ((b i).den ≤ 1000000000000) do throw (IO.userError "center grid denominator invalid")
    center := b
    factor := N
  progress "PASS: 16 consecutive automatically certified rounded cuts"
  progress "PASS: 22 automatic inverse and rounding runtime groups."
