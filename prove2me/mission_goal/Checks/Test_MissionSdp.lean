import Theorems.Lemmas.SdpOptimizationBudget

set_option linter.unnecessarySeqFocus false
open PNP.Gadget PNPMission.BHPZLink.SdpRepair PNPMission.RationalPsd

private def levelTest {m : ℕ} (label : String) (Ψ : Fin m → Clause ℕ) (t : ℚ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j, G i j=G j i) (expected : Bool) : IO Unit := do
  unless checkLevel Ψ t G hs == expected do throw (IO.userError (label++": wrong level verdict"))
  match separateLevel Ψ t G hs with
  | .accepted _ => unless expected do throw (IO.userError (label++": unexpected acceptance"))
  | .separated cut _ _ =>
      unless decide (cut.eval G<0) do throw (IO.userError (label++": cut fails to exclude candidate"))
  IO.println ("PASS "++label)

private def chartTest {m : ℕ} (label : String) (Ψ : Fin m → Clause ℕ) (t : ℚ)
    (U : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (expected : Bool) : IO Unit := do
  unless checkChartLevel Ψ t U == expected do throw (IO.userError (label++": wrong chart-level verdict"))
  match separateChart (1/100000) (levelCuts Ψ (1/100000) t) U with
  | .accepted _ => unless expected do throw (IO.userError (label++": unexpected acceptance"))
  | .separated cut _ _ =>
      unless decide (cut.eval U<0) do throw (IO.userError (label++": pulled cut fails to exclude candidate"))
  IO.println ("PASS "++label)

def main : IO Unit := do
  let empty : Fin 0 → Clause ℕ := Fin.elim0
  let G0 : Matrix (Fin 0) (Fin 0) ℚ := fun i => i.elim0
  levelTest "empty level zero" empty 0 G0 (by intro i; exact i.elim0) true
  levelTest "empty positive level" empty 1 G0 (by intro i; exact i.elim0) false
  let Ψ : Fin 1 → Clause ℕ := fun _ => ((7,false),(10^30,false),(42,false))
  levelTest "identity exact objective" Ψ (3/4) 1 (identity_symmetric 3) true
  levelTest "identity above its objective" Ψ (75001/100000) 1 (identity_symmetric 3) false
  let O : Matrix (Fin 3) (Fin 3) ℚ := !![1,1,1;1,1,1;1,1,1]
  have hO : ∀ i j, O i j=O j i := by intro i j; fin_cases i <;> fin_cases j <;> rfl
  levelTest "all-equal score zero accepted" Ψ 0 O hO true
  levelTest "all-equal positive level rejected" Ψ (1/2) O hO false
  let σ : ℕ → Bool := fun v => decide (v=42)
  levelTest "integral assignment exact score" Ψ 1 (assignmentGram Ψ σ) (assignmentGram_symmetric Ψ σ) true
  levelTest "integral assignment excessive level" Ψ (100001/100000)
    (assignmentGram Ψ σ) (assignmentGram_symmetric Ψ σ) false
  let Ψneg : Fin 1 → Clause ℕ := fun _ => ((7,false),(10^30,false),(42,true))
  levelTest "negative literal objective" Ψneg 1 O hO true
  let Ψalias : Fin 1 → Clause ℕ := fun _ => ((7,false),(7,false),(42,false))
  levelTest "alias correlations exact" Ψalias (1/2) 1 (identity_symmetric 3) true
  levelTest "alias correlations above score" Ψalias (3/4) 1 (identity_symmetric 3) false
  levelTest "local-distribution violation" Ψ 0 !![(1:ℚ),(-1/2),(-1/2);(-1/2),1,(-1/2);(-1/2),(-1/2),1]
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) false
  chartTest "zero parameters give identity" Ψ (3/4) 0 true
  let U : Matrix (Fin 3) (Fin 3) ℚ := !![-30,2,0;0,100,0;0,0,-7]
  chartTest "asymmetric parameters exact level" Ψ (1/2) U true
  chartTest "asymmetric parameters excessive level" Ψ (3/4) U false
  chartTest "skew and diagonal directions ignored" Ψ (3/4) !![(-30:ℚ),3,0;-3,100,0;0,0,-7] true
  IO.println "PASS: 16 mission constraint/objective/chart cases"
