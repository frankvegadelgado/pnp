import Theorems.Lemmas.SdpOracleIntegration
import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.unnecessarySeqFocus false
open PNP.Gadget PNPMission.BHPZLink.SdpRepair

private def test {m : ℕ} (label : String) (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j, G i j=G j i)
    (expected : Bool) : IO Unit := do
  unless weakCheck Ψ G hs == expected do
    throw (IO.userError (label++": unexpected weak-feasibility verdict"))
  IO.println ("PASS "++label)

def main : IO Unit := do
  test "empty weak instance" (fun i : Fin 0 => i.elim0)
    (fun i : Fin 0 => i.elim0) (by intro i; exact i.elim0) true
  let Ψ : Fin 1 → Clause ℕ := fun _ => ((7,false),(10^30,false),(42,false))
  test "identity feasible, no objective guarantee" Ψ (1 : Matrix (Fin 3) (Fin 3) ℚ)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) true
  test "all-equal low-score feasible point" Ψ !![(1:ℚ),1,1;1,1,1;1,1,1]
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) true
  test "zero diagonal rejected" Ψ (0 : Matrix (Fin 3) (Fin 3) ℚ)
    (by intro i j; simp) false
  test "PSD with invalid local distribution rejected" Ψ !![(1:ℚ),(-1/2),(-1/2);(-1/2),1,(-1/2);(-1/2),(-1/2),1]
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) false
  let r : ℚ := -100001/300000
  test "exact local slack boundary accepted" Ψ !![(1:ℚ),r,r;r,1,r;r,r,1]
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl) true
  let s : ℚ := -100002/300000
  test "beyond local slack boundary rejected" Ψ !![(1:ℚ),s,s;s,1,s;s,s,1]
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl) false
  IO.println "PASS: 7 mission weak-feasibility cases"
