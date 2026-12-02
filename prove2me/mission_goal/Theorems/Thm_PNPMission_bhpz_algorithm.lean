/-
Mission child theorem `PNPMission.bhpz_algorithm`, proved in `Theorems/Lemmas/BHPZAssembly.lean`
from three parts:

* `PNPMission.compact_reindex_machine` (to be proved in Lean): renaming every variable to the
  position of its first occurrence in the list of the variables of the clauses
  (`Theorems/Lemmas/Compaction.lean`);
* `PNPMission.bhpz_sdp_solver` (cited, Grötschel–Lovász–Schrijver): the basic semidefinite
  relaxation solved to within a factor `1 - 1/10000`;
* `PNPMission.bhpz_rounding` (cited, Brakensiek–Huang–Potechin–Zwick): a deterministic rounding
  with ratio `0.9086` against the relaxed value.

Brakensiek, Huang, Potechin and Zwick give a polynomial-time algorithm for MAX NAE-3SAT with
approximation ratio about `0.9089`. Taking `ρ = 0.908` leaves room for solving the semidefinite
program to finite precision and for a deterministic rounding, so on every instance `Φ` with `m`
clauses on three distinct variables each a deterministic machine finds an assignment `σ`
satisfying at least `ρ·OPT(Φ)` clauses. The machine `A` reads
the encoding `instanceBits Φ`, runs that algorithm on the variables occurring in `Φ`, and writes
one verdict per clause: entry `i` is `true` exactly when clause `i` is not-all-equal satisfied by
`σ`. The output has `m` bits, so its length does not depend on the size of the variable names.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Definitions.Def_PNPMission_Hypotheses
import Theorems.Lemmas.BHPZAssembly
import Theorems.Lemmas.Thm_PNPMission_compact_reindex_machine
import Theorems.Lemmas.Thm_PNPMission_bhpz_sdp_solver
import Theorems.Lemmas.Thm_PNPMission_bhpz_rounding
open PNP.Gadget PNP.Semantics
open PNPMission

theorem PNPMission.bhpz_algorithm :
    ∃ (ρ : ℚ) (A : List Bool → List Bool), 908 / 1000 ≤ ρ ∧ PolyTimeComputable A ∧
      ∀ (m : ℕ) (Φ : Fin m → Clause ℕ), (∀ i, Distinct (Φ i)) →
        ∃ σ : ℕ → Bool,
          A (instanceBits (List.ofFn Φ)) = List.ofFn (fun i => decide (naeClause σ (Φ i) = 1)) ∧
          ∀ o : ℕ, NaeOpt Φ o → ρ * (o : ℚ) ≤ (naeVal Φ σ : ℚ) :=
  PNPMission.BHPZLink.bhpz_of_parts PNPMission.compact_reindex_machine
    (PNPMission.BHPZLink.compact_core_of_parts PNPMission.bhpz_sdp_solver
      PNPMission.bhpz_rounding)
