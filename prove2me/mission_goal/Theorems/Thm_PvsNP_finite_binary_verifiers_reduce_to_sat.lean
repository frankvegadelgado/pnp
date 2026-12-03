-- Local signature of the Prove2Me theorem marked Proved.
-- https://prove2.me/theorems/d7156e01-5f68-46c5-8283-03385d9aa2f4
import Definitions.Def_PvsNP
import Definitions.Def_KMedianThreshold
theorem PvsNP.finite_binary_verifiers_reduce_to_sat (L : Language Bool)
    (hL : L ∈ OAI.MetricKMedian.Complexity.NP) : PvsNP.PReducible L PvsNP.SAT := by
  sorry
