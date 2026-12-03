/-
Proof of `PNPMission.cook_levin_hardness` from two theorems that are proved on Prove2Me:

* `PvsNP.finite_work_realization`: a polynomial-time machine with a finite output alphabet can be
  replaced by one whose stack alphabets are all finite;
* `PvsNP.finite_binary_verifiers_reduce_to_sat`: every language with a polynomial-time verifier
  (in the definitions `KMedianThreshold`, with a polynomial bound on the witness) reduces in
  polynomial time to `PvsNP.SAT`.

A language in NP of this mission has a verifier of that kind: the machine of `CLConv.lean` turns
the input encoding `encodeNat |x| ++ x ++ w` into `pairBits x w` (`np_to_oai`). The reduction to
`PvsNP.SAT` is followed by the translation `cnfTrans` of `CLTrans.lean` into `SatLang`.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Definitions.Def_PvsNP
import Definitions.Def_PvsNPFrontier
import Definitions.Def_KMedianThreshold
import Theorems.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.Thm_PvsNP_finite_work_realization
import Theorems.Thm_PvsNP_finite_binary_verifiers_reduce_to_sat
import Theorems.Lemmas.CLConv
import Theorems.Lemmas.CLTrans
open PNP.Gadget PNP.Semantics
open PNPMission

namespace PNPMission.Link.CLHard

/-- A language in NP of this mission has a polynomial-time verifier in the sense of
`KMedianThreshold`, with the same polynomial bound on the witness. -/
theorem np_to_oai (L : Set (List Bool)) (hL : InNP L) :
    L ∈ OAI.MetricKMedian.Complexity.NP := by
  obtain ⟨V, p, ⟨g, hg, ⟨mg⟩⟩, hLV⟩ := hL
  obtain ⟨mc⟩ := CLConv.computable
  obtain ⟨mv⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime mc mg
  obtain ⟨M, hM⟩ := PvsNP.finite_work_realization mv
  refine ⟨g ∘ CLConv.conv, p, ⟨M, hM⟩, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨w, hw, hv⟩ := (hLV x).1 hx
    exact ⟨w, hw, (hg _).2 hv⟩
  · rintro ⟨w, hw, hv⟩
    exact (hLV x).2 ⟨w, hw, (hg _).1 hv⟩

/-- Every language in NP reduces in polynomial time to `SatLang`. -/
theorem cook_levin_hardness_proof : ∀ L : Set (List Bool), InNP L →
    ∃ f : List Bool → List Bool, PolyTimeComputable f ∧
      ∀ x : List Bool, x ∈ L ↔ f x ∈ SatLang := by
  intro L hL
  obtain ⟨f, ⟨mf⟩, hf⟩ := PvsNP.finite_binary_verifiers_reduce_to_sat L (np_to_oai L hL)
  obtain ⟨mt⟩ := CLTrans.computable
  refine ⟨CLTrans.cnfTrans ∘ f, Turing.TM2ComputableInPolyTime.comp_of_polytime mf mt, ?_⟩
  intro x
  exact (hf x).trans (CLTrans.trans_spec (f x))

end PNPMission.Link.CLHard
