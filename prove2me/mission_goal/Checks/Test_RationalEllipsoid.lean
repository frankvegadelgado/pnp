import Theorems.Lemmas.RationalEllipsoidStep

open Matrix PNPMission.RationalSqrt PNPMission.Ellipsoid

private def roots : List (ℚ × ℚ) :=
  [(1, 1/1000), (2, 1/1000), (3, 1/10000), (4, 1/100),
   (1/2, 1/1000), (1/3, 1/100000), (999999/1000000, 1/1000000),
   (1000001/1000000, 1/1000000), (123456789, 1/10000),
   (1/10^50, 1/1000000), (10^50, 1/1000000), (81/49, 1/10000)]

private def cutVectors : List (Fin 2 → ℚ) :=
  [![3,4], ![3/10^20,4/10^20], ![3*10^20,4*10^20], ![-3,-4]]

private def points : List (Fin 2 → ℚ) :=
  [![0,0], ![-3/5,-4/5], ![4/5,-3/5], ![-4/5,3/5], ![-1,0], ![0,-1]]

private def inverse2 (A : Matrix (Fin 2) (Fin 2) ℚ) (x : Fin 2 → ℚ) : Fin 2 → ℚ :=
  let det := A 0 0 * A 1 1 - A 0 1 * A 1 0
  ![(A 1 1 * x 0 - A 0 1 * x 1) / det,
    (A 0 0 * x 1 - A 1 0 * x 0) / det]

def main : IO Unit := do
  let mut count := 0
  for (q, eps) in roots do
    let r := relativeUpperSqrt q eps
    unless 0 < r && q < r^2 && r^2 ≤ (1+eps)^2*q do
      throw (IO.userError "rational square-root certificate failed")
    count := count + 1
  for g in cutVectors do
    let A := rationalStepMatrix g
    let det := A 0 0 * A 1 1 - A 0 1 * A 1 0
    unless 0 < det && det < 1 do
      throw (IO.userError "rational step determinant failed")
    count := count + 1
  let g : Fin 2 → ℚ := ![3,4]
  let A := rationalStepMatrix g
  let shift := rationalStepShift g
  for u in points do
    let v := inverse2 A (u-shift)
    unless g ⬝ᵥ u ≤ 0 && u ⬝ᵥ u ≤ 1 && v ⬝ᵥ v ≤ 1 && A *ᵥ v + shift = u do
      throw (IO.userError "rational step containment witness failed")
    count := count + 1
  IO.println s!"PASS: {count} exact rational square-root and ellipsoid runtime cases."
