module

public import PNP.Nae

@[expose] public section

/-! Compatibility entry point for the formalized reduction. -/

namespace PNP.Identity

abbrev Evaluation := PNP.Nae.Evaluation
abbrev nae := PNP.Nae.nae
abbrev decodeLiteral := PNP.Nae.decodeLiteral

theorem local_value (f x y : Bool) :
    nae x y f = (decodeLiteral f x || decodeLiteral f y) :=
  PNP.Nae.nae_decode f x y

theorem list_value (f : Bool) (es : List Evaluation) :
    PNP.Nae.targetScore f es = PNP.Nae.sourceScore f es :=
  PNP.Nae.targetScore_eq_sourceScore f es

theorem reverse_list_value (es : List PNP.Nae.TripleEvaluation) :
    PNP.Nae.reverseScoreList es = 3 * es.length + 2 * PNP.Nae.naeScore es :=
  PNP.Nae.reverseScoreList_eq es

end PNP.Identity
