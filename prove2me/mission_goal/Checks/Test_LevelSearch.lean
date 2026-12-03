import Theorems.Lemmas.EllipsoidLevelSearch

open PNP.Gadget PNPMission.BHPZLink.SdpRepair

def main : IO Unit := do
  let Ψ : Fin 1 → Clause ℕ := fun _ => ((7,false),(10^30,false),(42,false))
  let s := initialEllipsoid 9 1
  unless (levelSearch Ψ (3/4) 0 s).isNone do
    throw (IO.userError "zero fuel should return none")
  unless (levelSearch Ψ (3/4) 1 s).isSome do
    throw (IO.userError "identity at its exact level should be accepted")
  unless (levelSearch Ψ (751/1000) 1 s).isNone do
    throw (IO.userError "one rejected candidate must not be accepted")
  match levelSearch Ψ (751/1000) 2 s with
  | none => throw (IO.userError "central-cut step failed to produce expected witness")
  | some U =>
    unless checkChartLevel Ψ (751/1000) U do
      throw (IO.userError "central-cut output fails exact mission check")
  let empty : Fin 0 → Clause ℕ := Fin.elim0
  unless (levelSearch empty 0 1 (initialEllipsoid 0 1)).isSome do
    throw (IO.userError "empty zero level should be accepted")
  unless (levelSearch empty 1 2 (initialEllipsoid 0 1)).isNone do
    throw (IO.userError "empty positive level has no witness")
  IO.println "PASS: 6 exact mission ellipsoid search runtime cases."
