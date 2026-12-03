import Theorems.Lemmas.EllipsoidStoredEncoding

open Matrix PNPMission.Ellipsoid PNPMission.RationalMatrixMass
open PNPMission.BHPZLink

private def progress (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

private def ratCase (label : String) (q : ℚ) (A W : ℕ) : IO Unit := do
  unless decide (|q| ≤ (2:ℚ)^A ∧ (Nat.digits 2 q.den).length ≤ W) do
    throw (IO.userError "invalid scalar encoding fixture")
  unless decide ((Nat.digits 2 q.num.natAbs).length ≤ A+W ∧ (ratBits q).length ≤ 2*A+4*W+3) do
    throw (IO.userError "scalar numerator or encoding bound failed")
  progress ("PASS: "++label)

private def gammaCase (k : ℕ) : IO Unit := do
  unless decide ((roundGrowthQ k).den ≤ growthDen k ∧ growthDen k ≤ 2^(2*k+5)) do
    throw (IO.userError "growth denominator bound failed")
  progress s!"PASS: growth denominator dimension {k}"

private def stateCase {k : ℕ} (label : String) (c : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ) : IO Unit := do
  progress ("Checking: "++label)
  let some (D,(b,N)) := precisionRoundState c L | throw (IO.userError "state rounding failed")
  let A := 256
  let W := (Nat.digits 2 D).length
  let E := 2*A+4*(W+2*k+5)+3
  unless decide (stateMass b N ≤ (2:ℚ)^A) do throw (IO.userError "state fixture magnitude exceeded")
  for i in List.finRange k do
    unless decide ((b i).den ≤ D ∧ (ratBits (b i)).length ≤ E) do throw (IO.userError "center encoding bound failed")
    for j in List.finRange k do
      unless decide ((N i j).den ≤ growthDen k*D ∧ (Nat.digits 2 (N i j).den).length ≤ W+2*k+5 ∧
          (ratBits (N i j)).length ≤ E) do throw (IO.userError "factor encoding bound failed")
  unless decide ((storedStateBits b N).length ≤ (k+k^2)*E) do throw (IO.userError "whole state encoding bound failed")
  progress ("PASS: "++label)

def main : IO Unit := do
  ratCase "zero scalar" 0 0 1
  ratCase "negative fraction" (-1/3) 0 2
  ratCase "huge integer" (10^50) 200 1
  ratCase "large negative numerator" (-(2^200)/3) 201 2
  ratCase "tiny positive scalar" (1/10^50) 0 200
  ratCase "tiny negative scalar" (-1/10^50) 0 200
  for k in [2,3,6,12] do gammaCase k
  stateCase "fractional and huge center" (![1/3,-10^50] : Fin 2 → ℚ) 1
  stateCase "dense factor dimension three" (fun _ : Fin 3 => -1/7)
    (!![0,1,2;1,0,3;4,5,6] : Matrix (Fin 3) (Fin 3) ℚ)
  stateCase "diagonal factor dimension six" (fun i : Fin 6 => (i.val:ℚ)/11)
    (fun i j : Fin 6 => if i=j then (i.val+1:ℕ) else 0)
  stateCase "near singular factor encoding" (![1/3,-1/3] : Fin 2 → ℚ)
    (!![1,1;1,1+1/10^30] : Matrix (Fin 2) (Fin 2) ℚ)
  let mut c : Fin 2 → ℚ := 0
  let mut L : Matrix (Fin 2) (Fin 2) ℚ := (3:ℚ) • 1
  for t in List.range 16 do
    progress s!"Checking encoded state {t+1}/16"
    let a : Fin 2 → ℚ := if t%2=0 then ![3,4] else ![4,-3]
    let some (D,(b,N)) := precisionRoundAfterStep c a L | throw (IO.userError "adaptive cut rejected")
    let W := 2+(3+2*2)*t+8*2+13
    let A := 2+3+1+(4*2+5)*(t+1)
    let E := (16*2+22)*t+54*2+2*3+87
    unless decide (stateMass b N ≤ stateGrowth 2*stateMass c L ∧ stateMass b N ≤ (2:ℚ)^A) do
      throw (IO.userError "state magnitude trace bound failed")
    unless decide ((Nat.digits 2 D).length ≤ W) do throw (IO.userError "grid trace bound failed")
    for i in List.finRange 2 do
      unless decide ((ratBits (b i)).length ≤ E) do throw (IO.userError "trace center bits failed")
      for j in List.finRange 2 do
        unless decide ((ratBits (N i j)).length ≤ E ∧ (Nat.digits 2 (N i j).den).length ≤ W+2*2+5) do
          throw (IO.userError "trace factor bits failed")
    unless decide ((storedStateBits b N).length ≤ (2+2^2)*E) do
      throw (IO.userError "polynomial encoded-state trace bound failed")
    c := b
    L := N
  progress "PASS: sixteen polynomial stored-state encoding checks"
  progress "PASS: 15 stored-state encoding runtime groups."
