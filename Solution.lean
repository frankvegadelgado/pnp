module

public import PNP

@[expose] public section

namespace PNP.Public

/-- Full-width exact MAX-5SAT local gadgets have baseline at least seven
times their NAE bonus. -/
theorem full_width_baseline (clauses rConst rNae : Nat)
    (hgap : rNae < rConst)
    (hcover : 8 * rConst + 24 * rNae ≤ clauses) :
    7 * PNP.NaeFive.bonus rConst rNae ≤
      PNP.NaeFive.baseline clauses rConst :=
  PNP.NaeFive.fullWidth_baseline_bound clauses rConst rNae hgap hcover

theorem full_width_seven_baseline (clauses rConst rNae : Nat)
    (hgap : rNae < rConst)
    (hcover : 32 * rConst + 96 * rNae ≤ clauses) :
    31 * PNP.NaeFive.bonus rConst rNae ≤
      PNP.NaeFive.baseline clauses rConst :=
  PNP.NaeFive.fullWidthSeven_baseline_bound clauses rConst rNae hgap hcover

end PNP.Public
