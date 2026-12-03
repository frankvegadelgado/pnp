import Theorems.Lemmas.EllipsoidStateRounding

open Matrix PNPMission.Ellipsoid

/-- Only a two-dimensional test fixture; never used by the solver. -/
private def inverse2 (A : Matrix (Fin 2) (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  let d := A 0 0*A 1 1-A 0 1*A 1 0
  !![A 1 1/d,-A 0 1/d;-A 1 0/d,A 0 0/d]

private def fixture {k : ℕ} (label : String) (D : ℕ) (c : Fin k → ℚ)
    (L J K : Matrix (Fin k) (Fin k) ℚ) (expected : Bool) : IO Unit := do
  let result := roundState D c L J K
  unless result.isSome == expected do throw (IO.userError ("unexpected result: "++label))
  if let some (b,N) := result then
    unless decide (b=roundCenter D c ∧ N=roundGrowthQ k • PNPMission.RationalGrid.roundMatrix D L) do
      throw (IO.userError ("incorrect rounded output: "++label))
  IO.println ("PASS: "++label)

def main : IO Unit := do
  let c : Fin 2 → ℚ := ![1/3,-1/3]
  let I : Matrix (Fin 2) (Fin 2) ℚ := 1
  fixture "identity and nonzero center" 1000 c I I I true
  fixture "coarse center rejected" 10 c I I I false
  fixture "wrong right inverse rejected" 1000 c I 0 I false
  fixture "wrong left inverse rejected" 1000 c I I 0 false
  fixture "zero grid rejected" 0 (0 : Fin 2 → ℚ) I I I false
  fixture "scaled factor accepted" 10000 c ((1/5:ℚ) • I) ((5:ℚ) • I) ((5:ℚ) • I) true
  let L : Matrix (Fin 2) (Fin 2) ℚ := !![2,0;0,3]
  fixture "anisotropic factor accepted" 10 (0 : Fin 2 → ℚ) L (inverse2 L) (inverse2 L) true
  fixture "singular rounded factor rejected" 1 c ((1/5:ℚ) • I) ((5:ℚ) • I) ((5:ℚ) • I) false
  fixture "dimension one rejected" 1000 (0 : Fin 1 → ℚ) 1 1 1 false
  fixture "dimension zero rejected" 1000 (0 : Fin 0 → ℚ) 1 1 1 false
  let a : Fin 2 → ℚ := ![3,4]
  let raw := rationalNextMatrix a I
  let rounded := PNPMission.RationalGrid.roundMatrix 1000000000 raw
  let result := roundAfterStep 1000000000 (0 : Fin 2 → ℚ) a I (inverse2 rounded) (inverse2 raw)
  let some (b,N) := result | throw (IO.userError "actual central-cut transition rejected")
  let invN := inverse2 N
  unless decide (N*invN=1) do throw (IO.userError "rounded next factor not invertible")
  let points : List (Fin 2 → ℚ) := [![0,0],![-1,0],![0,-1],![-3/5,-4/5],![4/5,-3/5],![-4/5,3/5]]
  for x in points do
    unless decide (x ⬝ᵥ x ≤ 1 ∧ a ⬝ᵥ x ≤ 0) do throw (IO.userError "bad half-ball fixture")
    let v := invN *ᵥ (x-b)
    unless decide (v ⬝ᵥ v ≤ 1 ∧ b+N *ᵥ v=x) do throw (IO.userError "rounded containment failed")
  IO.println "PASS: actual central-cut transition and six containment samples"
  IO.println "PASS: 11 intermediate rounding runtime cases."
