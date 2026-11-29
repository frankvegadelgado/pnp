module

public import Mathlib
public import PNP.CitedResults
public import PNP.EdgeDomination
public import PNP.Violation

@[expose] public section

/-!
# The violation-preserving realization lemma and the cubic approximation

Hypotheses are of two kinds, and the statements keep them apart.

* *Results of the references*, taken as given and not proved here: the bound `5n/12 + 1/2`
  of Cames van Batenburg (hypothesis `halg`, `hMn`), the Unique Games Conjecture and the BHZ
  hardness theorem (not formalized).
* *Conditions that are not a result of any reference*: the certified floor `c ≥ 229/250`
  computed from the BHZ formula (hypothesis `hc`) and the realization `μ(G_Ψ) = λ Viol(Ψ)`
  (hypothesis `hμ`).  They are not assumed to hold; they are the conditions under which the
  implication is stated.

Combines the graph semantics of `PNP.EdgeDomination`, the violated weight of
`PNP.Violation` and the cited constants of `PNP.CitedResults`:

* the cubic ratio `25/18 + 5/(3n)` from the cited bound `5n/12 + 1/2` and `μ ≥ 3n/10`;
* the crossing `(25/18 + 1/1000)(1-c) < 1-s` for every `c ≥ 229/250`, `s ≤ 0.95398 c`;
* Lemma `lem:mmm-realization`: the size of the returned maximal matching decides the promise.
-/

namespace PNP.Realization

open PNP.CitedResults PNP.EdgeDomination PNP.Violation

/-- The cited bound `A ≤ 5n/12 + 1/2` and `μ ≥ 3n/10` give the ratio `25/18 + 5/(3n)`. -/
theorem cubic_ratio (n A m : ℚ) (hn : 0 < n) (hA : A ≤ 5 * n / 12 + 1 / 2)
    (hm : 3 * n / 10 ≤ m) : A ≤ (25 / 18 + 5 / (3 * n)) * m := by
  have hn0 : n ≠ 0 := hn.ne'
  have hid : (25 / 18 + 5 / (3 * n)) * (3 * n / 10) = 5 * n / 12 + 1 / 2 := by
    field_simp
    ring
  have hpos : 0 ≤ 25 / 18 + 5 / (3 * n) := by positivity
  calc A ≤ 5 * n / 12 + 1 / 2 := hA
    _ = (25 / 18 + 5 / (3 * n)) * (3 * n / 10) := hid.symm
    _ ≤ (25 / 18 + 5 / (3 * n)) * m := mul_le_mul_of_nonneg_left hm hpos

/-- For every fixed `η > 0` the factor is at most `25/18 + η` once `n ≥ 5/(3η)`. -/
theorem cubic_ratio_loss (η n A m : ℚ) (hη : 0 < η) (hn : 5 / (3 * η) ≤ n)
    (hA : A ≤ 5 * n / 12 + 1 / 2) (hm : 3 * n / 10 ≤ m) : A ≤ (25 / 18 + η) * m := by
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h5 : 5 ≤ n * (3 * η) := (div_le_iff₀ (by positivity)).1 hn
  have hle : 5 / (3 * n) ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hm0 : 0 ≤ m := le_trans (by positivity) hm
  calc A ≤ (25 / 18 + 5 / (3 * n)) * m := cubic_ratio n A m hnpos hA hm
    _ ≤ (25 / 18 + η) * m := mul_le_mul_of_nonneg_right (by linarith) hm0

/-- For every `c ≥ 229/250` and `s ≤ 0.95398 c` the loss `1/1000` still fits in the gap. -/
theorem crossing_of_bounds (c s : ℚ) (hc : bhzMatchingCompletenessFloor ≤ c)
    (hs : s ≤ bhzThresholdCeiling * c) :
    (cubicMMMApproxRatio + cubicMMMApproxSlack) * (1 - c) < 1 - s := by
  have hc' : (229 / 250 : ℚ) ≤ c := hc
  have hs' : s ≤ (47699 / 50000 : ℚ) * c := hs
  show ((25 / 18 : ℚ) + 1 / 1000) * (1 - c) < 1 - s
  linarith

/-- Arithmetic of Lemma `lem:mmm-realization`: with `μ = λ Viol`, an output `A` with
`μ ≤ A ≤ r μ` is below `λ(1-s)K` in the completeness case and at least `λ(1-s)K`
in the soundness case. -/
theorem decides_promise (r c s lam K opt μ A : ℚ) (hlam : 0 < lam) (hr : 0 ≤ r)
    (hK : 0 < K) (hgap : r * (1 - c) < 1 - s) (hμ : μ = lam * (K - opt))
    (hA1 : μ ≤ A) (hA2 : A ≤ r * μ) :
    (c * K ≤ opt → A < lam * (1 - s) * K) ∧
    (opt ≤ s * K → lam * (1 - s) * K ≤ A) := by
  constructor
  · intro hc
    have h1 : K - opt ≤ (1 - c) * K := by nlinarith [hc]
    have h2 : A ≤ r * (lam * ((1 - c) * K)) :=
      calc A ≤ r * μ := hA2
        _ = r * (lam * (K - opt)) := by rw [hμ]
        _ ≤ r * (lam * ((1 - c) * K)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hlam.le) hr
    exact mmm_yes_below_no_threshold r c s lam K A hlam hK hgap
      (h2.trans_eq (by ring))
  · intro hs
    have h1 : (1 - s) * K ≤ K - opt := by nlinarith [hs]
    calc lam * (1 - s) * K = lam * ((1 - s) * K) := by ring
      _ ≤ lam * (K - opt) := mul_le_mul_of_nonneg_left h1 hlam.le
      _ = μ := hμ.symm
      _ ≤ A := hA1

/-- Lemma `lem:mmm-realization` with all objects explicit: a weighted instance `Ψ`, a graph
`G` with `μ(G) = λ Viol(Ψ)`, and a maximal matching `M` of `G` with `|M| ≤ r μ(G)`.  The size
of `M` is below `λ(1-s)K` if `OPT ≥ cK` and at least `λ(1-s)K` if `OPT ≤ sK`. -/
theorem decides_promise_graph
    {X ι V : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [Fintype V] [DecidableEq V]
    (Ψ : Inst X ι) (G : SimpleGraph V) (lam r c s : ℚ)
    (hlam : 0 < lam) (hr : 0 ≤ r) (hK : 0 < Ψ.total)
    (hgap : r * (1 - c) < 1 - s)
    (hμ : (mu G : ℚ) = lam * Ψ.viol)
    {M : Finset (Sym2 V)} (hM : IsMaximalMatching G M)
    (hMr : (M.card : ℚ) ≤ r * (mu G : ℚ)) :
    (c * Ψ.total ≤ Ψ.opt → (M.card : ℚ) < lam * (1 - s) * Ψ.total) ∧
    (Ψ.opt ≤ s * Ψ.total → lam * (1 - s) * Ψ.total ≤ (M.card : ℚ)) := by
  have hμle : (mu G : ℚ) ≤ M.card := by exact_mod_cast mu_le_card G hM
  have hμ' : (mu G : ℚ) = lam * (Ψ.total - Ψ.opt) := hμ
  exact decides_promise r c s lam Ψ.total Ψ.opt (mu G : ℚ) (M.card : ℚ)
    hlam hr hK hgap hμ' hμle hMr

/-- The same with the explicit BHZ endpoints and the loss `1/1000`. -/
theorem decides_promise_bhz
    {X ι V : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [Fintype V] [DecidableEq V]
    (Ψ : Inst X ι) (G : SimpleGraph V) (lam c s : ℚ)
    (hlam : 0 < lam) (hK : 0 < Ψ.total)
    (hc : bhzMatchingCompletenessFloor ≤ c) (hs : s ≤ bhzThresholdCeiling * c)
    (hμ : (mu G : ℚ) = lam * Ψ.viol)
    {M : Finset (Sym2 V)} (hM : IsMaximalMatching G M)
    (hMr : (M.card : ℚ) ≤ (cubicMMMApproxRatio + cubicMMMApproxSlack) * (mu G : ℚ)) :
    (c * Ψ.total ≤ Ψ.opt → (M.card : ℚ) < lam * (1 - s) * Ψ.total) ∧
    (Ψ.opt ≤ s * Ψ.total → lam * (1 - s) * Ψ.total ≤ (M.card : ℚ)) :=
  decides_promise_graph Ψ G lam _ c s hlam
    (by unfold cubicMMMApproxRatio cubicMMMApproxSlack; norm_num) hK
    (crossing_of_bounds c s hc hs) hμ hM hMr

/-- A set of `A ≤ 5n/12 + 1/2` edges of a cubic graph on `n` vertices (the bound of the cited
algorithm) has size at most `(25/18 + 5/(3n)) μ(G)`. -/
theorem cubic_matching_ratio {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3 : ∀ v, G.degree v = 3) (hV : 0 < Fintype.card V)
    {M : Finset (Sym2 V)}
    (hMn : (M.card : ℚ) ≤ 5 * (Fintype.card V : ℚ) / 12 + 1 / 2) :
    (M.card : ℚ) ≤ (25 / 18 + 5 / (3 * (Fintype.card V : ℚ))) * (mu G : ℚ) := by
  have hmu : 3 * (Fintype.card V : ℚ) / 10 ≤ (mu G : ℚ) := by
    have h := three_mul_card_le_ten_mul_mu G h3
    have h' : (3 * Fintype.card V : ℚ) ≤ 10 * (mu G : ℚ) := by exact_mod_cast h
    linarith
  exact cubic_ratio _ _ _ (by exact_mod_cast hV) hMn hmu

/-- The same with a fixed loss `η > 0` once `n ≥ 5/(3η)`. -/
theorem cubic_matching_ratio_loss {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3 : ∀ v, G.degree v = 3) (η : ℚ) (hη : 0 < η)
    (hV : 5 / (3 * η) ≤ (Fintype.card V : ℚ))
    {M : Finset (Sym2 V)}
    (hMn : (M.card : ℚ) ≤ 5 * (Fintype.card V : ℚ) / 12 + 1 / 2) :
    (M.card : ℚ) ≤ (25 / 18 + η) * (mu G : ℚ) := by
  have hmu : 3 * (Fintype.card V : ℚ) / 10 ≤ (mu G : ℚ) := by
    have h := three_mul_card_le_ten_mul_mu G h3
    have h' : (3 * Fintype.card V : ℚ) ≤ 10 * (mu G : ℚ) := by exact_mod_cast h
    linarith
  exact cubic_ratio_loss η _ _ _ hη hV hMn hmu

/-- Lemma `lem:mmm-realization`, approximation step: for every fixed `η > 0`, a cubic graph
admits a maximal matching of size at most `(25/18 + η) μ(G)`.  Graphs with
`n ≥ 5/(3η)` vertices use the cited bound `5n/12 + 1/2` (hypothesis `halg`); the finitely many
smaller graphs use an exact minimum maximal matching. -/
theorem exists_approx_matching {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3 : ∀ v, G.degree v = 3) (η : ℚ) (hη : 0 < η)
    (halg : ∃ M, IsMaximalMatching G M ∧
      (M.card : ℚ) ≤ 5 * (Fintype.card V : ℚ) / 12 + 1 / 2) :
    ∃ M, IsMaximalMatching G M ∧ (M.card : ℚ) ≤ (25 / 18 + η) * (mu G : ℚ) := by
  by_cases hV : 5 / (3 * η) ≤ (Fintype.card V : ℚ)
  · obtain ⟨M, hM, hMn⟩ := halg
    exact ⟨M, hM, cubic_matching_ratio_loss G h3 η hη hV hMn⟩
  · obtain ⟨M, hM, hMc⟩ := exists_mu G
    refine ⟨M, hM, ?_⟩
    have hc : (M.card : ℚ) = (mu G : ℚ) := by exact_mod_cast hMc
    have hm0 : (0 : ℚ) ≤ (mu G : ℚ) := Nat.cast_nonneg _
    rw [hc]
    nlinarith [mul_nonneg hη.le hm0]

/-- The numerical gap of the abstract: with the cited decimals
`γ* ≈ 0.95397990` and `c ≈ 0.91654492`, `(1-s)/(1-c) > 25/18` for `s = γ* c`. -/
theorem bhz_numerical_gap :
    (25 / 18 : ℚ) < (1 - 0.95397990 * 0.91654492) / (1 - 0.91654492) := by
  rw [lt_div_iff₀ (by norm_num)]
  norm_num

/-- The choice of `ε > 0` with `γ* + ε ≤ 0.95398` from the certified upper bound
`γ* ≤ 0.9539799`. -/
theorem exists_epsilon (γ : ℚ) (hγ : γ ≤ 9539799 / 10000000) :
    ∃ ε : ℚ, 0 < ε ∧ γ + ε ≤ bhzThresholdCeiling := by
  refine ⟨1 / 100000000, by norm_num, ?_⟩
  have h : bhzThresholdCeiling = 47699 / 50000 := rfl
  rw [h]
  linarith

/-- Relaxed realization: only an upper bound `U` on `μ` in the completeness case and a lower
bound `L` in the soundness case are needed, with `r U < L`. -/
theorem decides_two_sided (r U L μ A : ℚ) (hr : 0 ≤ r) (hUL : r * U < L)
    (hA1 : μ ≤ A) (hA2 : A ≤ r * μ) :
    (μ ≤ U → A < L) ∧ (L ≤ μ → ¬ A < L) := by
  constructor
  · intro h
    exact lt_of_le_of_lt (hA2.trans (mul_le_mul_of_nonneg_left h hr)) hUL
  · intro h
    exact not_lt.2 (h.trans hA1)

/-- A realization with an additive offset `α`, `μ = α + λ Viol`, still separates the promise
when `(r - 1) α < λ ((1 - s) - r (1 - c)) K`. -/
theorem offset_separates (r c s α lam K : ℚ)
    (h : (r - 1) * α < lam * ((1 - s) - r * (1 - c)) * K) :
    r * (α + lam * (1 - c) * K) < α + lam * (1 - s) * K := by
  nlinarith [h]

/-- With the BHZ endpoints and the loss `1/1000`, every offset `α ≤ λK/50` is tolerated:
the realization may carry a baseline of at most `2%` of `λK`. -/
theorem offset_tolerance_bhz (c s α lam K : ℚ) (hlam : 0 < lam) (hK : 0 < K)
    (hc : bhzMatchingCompletenessFloor ≤ c) (hs : s ≤ bhzThresholdCeiling * c)
    (hα : α ≤ lam * K / 50) :
    (cubicMMMApproxRatio + cubicMMMApproxSlack) * (α + lam * (1 - c) * K)
      < α + lam * (1 - s) * K := by
  have hc' : (229 / 250 : ℚ) ≤ c := hc
  have hs' : s ≤ (47699 / 50000 : ℚ) * c := hs
  have hP : 0 < lam * K := mul_pos hlam hK
  have h1 : 0 ≤ lam * K * (c - 229 / 250) := mul_nonneg hP.le (by linarith)
  have h2 : 0 ≤ lam * K * ((47699 / 50000 : ℚ) * c - s) := mul_nonneg hP.le (by linarith)
  show ((25 / 18 : ℚ) + 1 / 1000) * (α + lam * (1 - c) * K) < α + lam * (1 - s) * K
  nlinarith [h1, h2, hP, hα]

end PNP.Realization
