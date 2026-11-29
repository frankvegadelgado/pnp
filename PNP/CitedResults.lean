module

public import Mathlib

@[expose] public section

/-!
# Cited result: Håstad's gap for Max-E3-SAT

The only reference used by the paper is Håstad [J. ACM 48 (2001), 798--859]: for every
`ε > 0` it is NP-hard, by a deterministic polynomial-time reduction, to distinguish
satisfiable Max-E3-SAT instances from instances with `OPT ≤ (7/8 + ε) m`.

NP-hardness is not a Lean statement, so the theorem itself is not formalized.  This module
contains only the arithmetic of the instance `ε = 1/48` used by the paper: soundness `43/48`
and the crossing `(4/3)(43/48 - 2/3) < 1/3`.
-/

namespace PNP.CitedResults

/-- The slack `ε = 1/48` taken in Håstad's theorem. -/
def hastadEps : ℚ := 1 / 48

/-- The soundness fraction `7/8 + ε = 43/48`. -/
def hastadSoundness : ℚ := 7 / 8 + hastadEps

theorem hastadSoundness_eq : hastadSoundness = 43 / 48 := by
  unfold hastadSoundness hastadEps
  norm_num

/-- The gap crossing: `(4/3)(43/48 - 2/3) = 11/36 < 1/3`. -/
theorem crossing : (4 / 3 : ℚ) * (hastadSoundness - 2 / 3) < 1 / 3 := by
  rw [hastadSoundness_eq]
  norm_num

end PNP.CitedResults
