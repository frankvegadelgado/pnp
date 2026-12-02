/-
Local signature of the mission child theorem `PNPMission.bhpz_algorithm`.

IMPORTANT REPRESENTATION PRECONDITION
------------------------------------
The published BHPZ result is stated for a compact representation of a finite
MAX NAE-3SAT instance and returns a compact representation of an assignment.
This local signature instead decodes an assignment densely:

  bitsToAssignment bs v = bs.getD v false.

At the same time, `instanceBits` writes variable names with the binary codec
`natBits`.  Consequently this exact statement cannot be proved for arbitrary
natural-number variable names: a one-clause instance whose three variables
have names around `2^n` has an `O(n)`-bit encoding, but every output that gives
it positive NAE value has length at least `2^n`.

Before replacing the placeholder below by a formalization of BHPZ, the mission
must either use a sparse assignment codec, reindex variables compactly, or add
a compact-variable invariant to the theorem and to `GapHardness`.  This note
is deliberately kept beside the signature so that a `sorry` cannot be confused
with a formalization of the published algorithm.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Definitions.Def_PNPMission_Hypotheses
open PNP.Gadget PNP.Semantics
open PNPMission

theorem PNPMission.bhpz_algorithm :
    ∃ (ρ : ℚ) (A : List Bool → List Bool), 908 / 1000 ≤ ρ ∧ PolyTimeComputable A ∧
      ∀ (m : ℕ) (Φ : Fin m → Clause ℕ), (∀ i, Distinct (Φ i)) →
        ∀ o : ℕ, NaeOpt Φ o →
          ρ * (o : ℚ) ≤ (naeVal Φ (bitsToAssignment (A (instanceBits (List.ofFn Φ)))) : ℚ) := by sorry
