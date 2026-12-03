import Theorems.Lemmas.RationalSdpOptimizer

open Matrix PNP.Gadget PNPMission.RationalPsd PNPMission.BHPZLink PNPMission.BHPZLink.SdpRepair

private def expect (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError label)
  IO.println ("PASS "++label)

def main : IO Unit := do
  let empty : Fin 0 → Clause ℕ := Fin.elim0
  expect "empty raw optimizer passes weak check"
    (weakCheck empty (rawOptimizer empty) (by intro i; exact i.elim0))
  expect "empty repaired optimizer has zero objective"
    (decide (sdpVal (numericalSdp empty) empty = 0))
  let Ψ : Fin 1 → Clause ℕ := fun _ => ((7,false),(10^30,false),(42,false))
  let init := initialOptimization 1
  expect "initial lower witness has the claimed score"
    (checkChartLevel Ψ init.lo init.point)
  let s : OptimizationState 1 := ⟨0,1/2,1⟩
  let next := optimizationStep Ψ s
  expect "successful level search updates the lower bracket"
    (decide (next.lo=3/4 ∧ next.hi=1) && checkChartLevel Ψ next.lo next.point)
  let impossible : OptimizationState 0 := ⟨0,2,4⟩
  let rejected := optimizationStep empty impossible
  expect "failed level search updates only the upper bracket"
    (decide (rejected.lo=2 ∧ rejected.hi=3))
  let wide : OptimizationState 0 := ⟨0,-1,1⟩
  let narrowed := optimizationSteps empty 17 wide
  expect "seventeen actual decisions satisfy the width formula"
    (decide (narrowed.hi-narrowed.lo ≤ (2:ℚ)/2^17))
  let trivial := optimizationSteps empty 17 (initialOptimization 0)
  expect "empty optimization remains at the exact zero bracket"
    (decide (trivial.lo=0 ∧ trivial.hi=0))
  IO.println "PASS: 7 exact rational optimizer runtime cases."
