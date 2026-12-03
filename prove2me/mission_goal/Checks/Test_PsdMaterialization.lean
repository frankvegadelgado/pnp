import Theorems.Lemmas.RationalPsdReal
open Matrix PNPMission.RationalPsd
private def checkSize (n : ℕ) : IO Unit := do
  let A : Matrix (Fin n) (Fin n) ℚ := 1+(1/100000:ℚ) • (1:Matrix (Fin n) (Fin n) ℚ)
  have hs : ∀ i j,A i j=A j i := by
    intro i j
    simp [A,Matrix.one_apply,eq_comm]
  let start ← IO.monoMsNow
  unless isPsd A hs do
    throw (IO.userError "shifted identity rejected")
  let elapsed := (← IO.monoMsNow)-start
  IO.println s!"PASS shifted identity dimension {n}: {elapsed} ms"
  (← IO.getStdout).flush

def main : IO Unit := do
  checkSize 6
  checkSize 12
  checkSize 24
  IO.println "PASS: 3 PSD materialization regression cases."
