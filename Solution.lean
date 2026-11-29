module

public import PNP

@[expose] public section

namespace PNP.Public

abbrev Evaluation := PNP.Nae.Evaluation
abbrev nae := PNP.Nae.nae
abbrev decodeLiteral := PNP.Nae.decodeLiteral
abbrev sourceScore := PNP.Nae.sourceScore
abbrev targetScore := PNP.Nae.targetScore

/-- The semantic list-level decoder preserves the objective exactly. -/
theorem decoded_value (f : Bool) (es : List Evaluation) :
    targetScore f es = sourceScore f es :=
  PNP.Nae.targetScore_eq_sourceScore f es

theorem reverse_value (es : List PNP.Nae.TripleEvaluation) :
    PNP.Nae.reverseScoreList es = 3 * es.length + 2 * PNP.Nae.naeScore es :=
  PNP.Nae.reverseScoreList_eq es

end PNP.Public
