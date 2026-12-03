import Theorems.Lemmas.SdpOutputRounding

set_option maxHeartbeats 50000

open Matrix PNP.Gadget PNPMission.BHPZLink PNPMission.BHPZLink.SdpRepair
open PNPMission.RationalPsd PNPMission.RationalGrid

private def progress (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

private def gridCases : List (ℕ×ℚ) :=
  [(1,0),(1,1/3),(1,-1/3),(3,1/3),(3,-1/3),(2,-3/2),
   (10,-7/10),(10,7/10),(9600000,1/10^50),(9600000,-1/10^50),
   (9600000,10^50),(9600000,-10^50)]

private theorem prepared_symmetric {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j,G i j=G j i) :
    ∀ i j,preparedMatrix Ψ G i j=preparedMatrix Ψ G j i := by
  intro i j
  change (1-(1/100000:ℚ))*G (canonicalIndex Ψ i) (canonicalIndex Ψ j)+
      (1/100000:ℚ)*(if canonicalIndex Ψ i=canonicalIndex Ψ j then 1 else 0) =
    (1-(1/100000:ℚ))*G (canonicalIndex Ψ j) (canonicalIndex Ψ i)+
      (1/100000:ℚ)*(if canonicalIndex Ψ j=canonicalIndex Ψ i then 1 else 0)
  rw [hs]
  by_cases h : canonicalIndex Ψ i=canonicalIndex Ψ j
  · simp [h]
  · simp [h,Ne.symm h]

private def roundingCase {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j,G i j=G j i) : IO Unit := do
  progress s!"Checking rounded matrix with {m} clauses"
  unless weakCheck Ψ G hs do throw (IO.userError "invalid rounding fixture")
  progress "Input weak feasibility passed"
  let R := roundedGram G
  have hsR : ∀ i j,R i j=R j i := chart_symmetric _
  unless weakCheck Ψ R hsR do throw (IO.userError "rounded Gram check failed")
  progress "Rounded weak feasibility passed"
  unless decide (sdpVal (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ-levelEta m ≤
      sdpVal (R.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ) do
    throw (IO.userError "rounded objective error too large")
  progress "Objective error bound passed"
  let X := preparedMatrix Ψ R
  have hsX : ∀ i j,X i j=X j i := prepared_symmetric Ψ R hsR
  progress "Checking repaired PSD"
  unless isPsd X hsX do throw (IO.userError "repaired rounded matrix is not PSD")
  for i in List.finRange m do
    unless slackLocalCheck 0 X i.val (Ψ i) do throw (IO.userError "exact local constraint failed")
  progress "Checking encoded output length"
  unless decide ((matBits X).length ≤ (3*m)^2*(4*(Nat.digits 2 (m+1)).length+171)) do
    throw (IO.userError "rounded output encoding bound exceeded")

def main : IO Unit := do
  for (D,q) in gridCases do
    progress s!"Checking grid with denominator {D}"
    let r := PNPMission.RationalGrid.round D q
    unless decide (0 ≤ q-r ∧ q-r < 1/(D:ℚ) ∧ r.den ≤ D) do
      throw (IO.userError "fixed-grid rounding error or denominator bound failed")
    if |q|≤2 then
      unless decide (r.num.natAbs ≤ 2*D+1) do throw (IO.userError "rounded numerator bound failed")
  let Ψ : Fin 1 → Clause ℕ := fun _ => ((7,false),(10^30,false),(42,false))
  let fractional : Matrix (Fin 3) (Fin 3) ℚ := !![1,1/7,0;1/7,1,0;0,0,1]
  roundingCase Ψ fractional (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [fractional])
  let σ : ℕ → Bool := fun v => decide (v=42)
  roundingCase Ψ (assignmentGram Ψ σ) (assignmentGram_symmetric Ψ σ)
  let Ψneg : Fin 1 → Clause ℕ := fun _ => ((7,false),(10^30,false),(42,true))
  let τ : ℕ → Bool := fun _ => false
  roundingCase Ψneg (assignmentGram Ψneg τ) (assignmentGram_symmetric Ψneg τ)
  let Ψtwo : Fin 2 → Clause ℕ := fun i =>
    if i.val=0 then ((7,false),(10^30,false),(42,false)) else ((7,true),(42,false),(99,true))
  roundingCase Ψtwo 1 (identity_symmetric 6)
  let empty : Fin 0 → Clause ℕ := Fin.elim0
  unless decide ((matBits (compactSdp empty)).length=0) do
    throw (IO.userError "empty compact output is not empty")
  progress "PASS: 17 fixed-grid and compact SDP output runtime cases."
