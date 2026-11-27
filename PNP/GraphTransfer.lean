module

public import Mathlib
public import PNP.IndependentSet
public import PNP.BoundedDegree
public import PNP.GraphHorn

@[expose] public section

/-!
# Graph-level transfer for `F_H`

The repair of an assignment to an independent set, the identity `OPT(F_H) = m + α(H)`
(Theorem `thm:identity`), the decoding of Theorem `thm:reverse`, the padding lemma
`m ≥ δ α(H)` (Lemma `lem:padding`), the bounded-degree lift (Theorems `thm:bounded` and
`thm:cubic`), and the Caro--Wei bound with the padding control `q ≤ Δ(Δ+1)/2`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.GraphTransfer

open Finset SimpleGraph PNP.GraphHorn PNP.IndependentSet PNP.BoundedDegree

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The assignment whose true variables are exactly `S`. -/
def indicator (S : Finset V) : V → Bool := fun v => decide (v ∈ S)

theorem sel_indicator (S : Finset V) : sel (indicator S) = S := by
  ext v; simp [sel, indicator]

theorem internal_eq_empty {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    internal G I = ∅ := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    simp only [internal, mem_filter, mem_edgeFinset, mem_edgeSet, bothIn_mk, decide_eq_true_eq,
      Finset.notMem_empty, iff_false, not_and]
    intro hadj hu hv
    exact hI (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) (G.ne_of_adj hadj) hadj

/-- An independent set satisfies all edge clauses and exactly `|I|` unit clauses. -/
theorem val_indicator {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    val G (indicator I) = G.edgeFinset.card + I.card := by
  rw [val_eq, sel_indicator, internal_eq_empty G hI]
  simp; omega

/-- Repair: an assignment with true set `S` yields an independent set `I ⊆ S` with
`|S| ≤ |I| + e(S)`. -/
theorem exists_repair (S : Finset V) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ S.card ≤ I.card + (internal G S).card := by
  let D : Finset V := (internal G S).image fun e => e.out.1
  refine ⟨S \ D, sdiff_subset, ?_, ?_⟩
  · intro u hu v hv hne hadj
    have hu' := Finset.mem_sdiff.mp (Finset.mem_coe.mp hu)
    have hv' := Finset.mem_sdiff.mp (Finset.mem_coe.mp hv)
    have he : s(u, v) ∈ internal G S := by
      simp only [internal, mem_filter, mem_edgeFinset, mem_edgeSet, bothIn_mk,
        decide_eq_true_eq]
      exact ⟨hadj, hu'.1, hv'.1⟩
    have hmem : (s(u, v)).out.1 ∈ D := Finset.mem_image.mpr ⟨_, he, rfl⟩
    have hin : (s(u, v)).out.1 ∈ s(u, v) := Sym2.out_fst_mem _
    rcases Sym2.mem_iff.mp hin with h | h
    · exact hu'.2 (h ▸ hmem)
    · exact hv'.2 (h ▸ hmem)
  · have h1 := Finset.card_le_card_sdiff_add_card (s := S) (t := D)
    have h2 : D.card ≤ (internal G S).card := Finset.card_image_le
    omega

/-- `a` is the independence number. -/
def IsAlpha (a : ℕ) : Prop :=
  (∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = a) ∧
    ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ a

theorem exists_alpha : ∃ a, IsAlpha G a := by
  classical
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image
    (univ.powerset.filter fun I : Finset V => G.IsIndepSet (I : Set V)) Finset.card
    ⟨∅, by simp⟩
  refine ⟨I.card, ⟨I, (mem_filter.mp hI).2, rfl⟩, fun J hJ => ?_⟩
  exact hmax J (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hJ⟩)

/-- Theorem `thm:identity`: every assignment repairs to an independent set `I` with
`val ≤ |I| + m`, and `OPT(F_H) = m + α(H)`. -/
theorem repair_value (x : V → Bool) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ val G x ≤ I.card + G.edgeFinset.card := by
  obtain ⟨I, -, hI, hcard⟩ := exists_repair G (sel x)
  refine ⟨I, hI, ?_⟩
  rw [val_eq]
  have := internal_card_le G (sel x)
  omega

theorem optimum_identity {a : ℕ} (ha : IsAlpha G a) :
    (∃ x, val G x = G.edgeFinset.card + a) ∧ ∀ x, val G x ≤ G.edgeFinset.card + a := by
  refine ⟨?_, fun x => ?_⟩
  · obtain ⟨I, hI, hcard⟩ := ha.1
    exact ⟨indicator I, by rw [val_indicator G hI, hcard]⟩
  · obtain ⟨I, hI, h⟩ := repair_value G x
    have := ha.2 I hI
    omega

/-- Theorem `thm:reverse` at the graph level: an assignment of value at least
`ρ (m + α)` repairs to an independent set of size at least `α` times the decoded ratio. -/
theorem decode {a : ℕ} (ha : IsAlpha G a) (hpos : 0 < a) (x : V → Bool) (rho : ℚ)
    (hA : rho * ((G.edgeFinset.card : ℚ) + a) ≤ val G x) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      decodedRatio ((G.edgeFinset.card : ℚ) / a) rho * a ≤ I.card := by
  obtain ⟨I, hI, h⟩ := repair_value G x
  refine ⟨I, hI, ?_⟩
  have hq : decodedRatio ((G.edgeFinset.card : ℚ) / a) rho * a =
      rho * ((G.edgeFinset.card : ℚ) + a) - G.edgeFinset.card := by
    have : (a : ℚ) ≠ 0 := by positivity
    unfold decodedRatio
    field_simp
    ring
  rw [hq]
  have h' : (val G x : ℚ) ≤ I.card + G.edgeFinset.card := by exact_mod_cast h
  linarith

/-- Lemma `lem:padding`: if every vertex has degree at least `δ`, an independent set `I`
satisfies `δ |I| ≤ m`. -/
theorem padding_indep {δ : ℕ} (hδ : ∀ v, δ ≤ G.degree v) {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) : δ * I.card ≤ G.edgeFinset.card := by
  have hdisj : (I : Set V).PairwiseDisjoint fun v => G.incidenceFinset v := by
    intro v hv w hw hne
    refine Finset.disjoint_left.2 fun e he1 he2 => ?_
    have h1 := G.mem_incidenceFinset.mp he1
    have h2 := G.mem_incidenceFinset.mp he2
    exact hI hv hw hne (G.adj_of_mem_incidenceSet hne h1 h2)
  calc δ * I.card = ∑ _v ∈ I, δ := by simp [mul_comm]
    _ ≤ ∑ v ∈ I, (G.incidenceFinset v).card :=
        Finset.sum_le_sum fun v _ => by rw [card_incidenceFinset_eq_degree]; exact hδ v
    _ = (I.biUnion fun v => G.incidenceFinset v).card := (Finset.card_biUnion hdisj).symm
    _ ≤ G.edgeFinset.card := by
        apply Finset.card_le_card
        intro e he
        obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.mp he
        have := G.mem_incidenceFinset.mp hv
        simpa using this.1

theorem padding_alpha {δ a : ℕ} (hδ : ∀ v, δ ≤ G.degree v) (ha : IsAlpha G a) :
    δ * a ≤ G.edgeFinset.card := by
  obtain ⟨I, hI, hcard⟩ := ha.1
  rw [← hcard]
  exact padding_indep G hδ hI

/-- Theorem `thm:bounded` at the graph level. -/
theorem lift_graph {δ a : ℕ} (hδ : ∀ v, δ ≤ G.degree v) (ha : IsAlpha G a)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (rho : ℚ) (hrho : rho ≤ 1)
    (hfound : rho * a ≤ I.card) :
    liftRatio δ rho * ((G.edgeFinset.card : ℚ) + a) ≤ val G (indicator I) := by
  have hpad : ((δ : ℚ)) * a ≤ G.edgeFinset.card := by exact_mod_cast padding_alpha G hδ ha
  have h := lift_ratio_general (δ : ℚ) rho (G.edgeFinset.card : ℚ) a I.card
    (by positivity) hrho hpad hfound
  rw [val_indicator G hI]
  push_cast
  exact h

/-- Theorem `thm:cubic` at the graph level: a `6/7` independent set of a cubic graph lifts to
a `27/28` assignment of `F_H`. -/
theorem cubic_graph {a : ℕ} (h3 : G.IsRegularOfDegree 3) (ha : IsAlpha G a)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (hmis : 6 * a ≤ 7 * I.card) :
    27 * (G.edgeFinset.card + a) ≤ 28 * val G (indicator I) := by
  have hpad := padding_alpha (δ := 3) G (fun v => (h3 v).ge) ha
  rw [val_indicator G hI]
  exact cubic_ratio_27_28 _ _ _ hpad hmis

/-! ### Caro--Wei -/

/-- Degree of `v` inside `s`. -/
def degIn (s : Finset V) (v : V) : ℕ := (s.filter (G.Adj v)).card

theorem caro_wei_sum (s : Finset V) : ∃ I ⊆ s, G.IsIndepSet (I : Set V) ∧
    ∑ v ∈ s, (1 : ℚ) / (degIn G s v + 1) ≤ I.card := by
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, subset_refl _, by simp, by simp⟩
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image s (degIn G s) hs
    set P := s.filter fun w => w = v ∨ G.Adj v w with hP
    set t := s.filter fun w => ¬ (w = v ∨ G.Adj v w) with ht
    have hvt : v ∉ t := by simp [ht]
    have htsub : t ⊂ s := by
      refine ⟨Finset.filter_subset _ _, fun h => hvt (h hv)⟩
    obtain ⟨I', hI'sub, hI'ind, hI'sum⟩ := ih t htsub
    have hvI' : v ∉ I' := fun h => hvt (hI'sub h)
    have hPcard : P.card = degIn G s v + 1 := by
      have : P = insert v (s.filter (G.Adj v)) := by
        ext w; simp only [hP, mem_filter, mem_insert]; constructor
        · rintro ⟨hw, h | h⟩
          · exact Or.inl h
          · exact Or.inr ⟨hw, h⟩
        · rintro (rfl | ⟨hw, h⟩)
          · exact ⟨hv, Or.inl rfl⟩
          · exact ⟨hw, Or.inr h⟩
      rw [this, Finset.card_insert_of_notMem (by simp)]
      rfl
    refine ⟨insert v I', ?_, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hv
      · exact (Finset.mem_filter.mp (hI'sub hw)).1
    · rw [Finset.coe_insert, SimpleGraph.isIndepSet_iff, Set.pairwise_insert]
      refine ⟨hI'ind, fun w hw hne => ?_⟩
      have h := (Finset.mem_filter.mp (hI'sub (Finset.mem_coe.mp hw))).2
      exact ⟨fun hadj => h (Or.inr hadj), fun hadj => h (Or.inr hadj.symm)⟩
    · rw [Finset.card_insert_of_notMem hvI']
      have hsplit := Finset.sum_filter_add_sum_filter_not s (fun w => w = v ∨ G.Adj v w)
        (fun w => (1 : ℚ) / (degIn G s w + 1))
      have hPsum : ∑ w ∈ P, (1 : ℚ) / (degIn G s w + 1) ≤ 1 := by
        have hle : ∀ w ∈ P, (1 : ℚ) / (degIn G s w + 1) ≤ 1 / (degIn G s v + 1) := by
          intro w hw
          have hws := (Finset.mem_filter.mp hw).1
          have := hmin w hws
          have hpos : (0 : ℚ) < degIn G s v + 1 := by positivity
          apply one_div_le_one_div_of_le hpos
          exact_mod_cast Nat.add_le_add_right this 1
        calc ∑ w ∈ P, (1 : ℚ) / (degIn G s w + 1)
            ≤ ∑ _w ∈ P, (1 : ℚ) / (degIn G s v + 1) := Finset.sum_le_sum hle
          _ = 1 := by
            rw [Finset.sum_const, hPcard, nsmul_eq_mul]
            push_cast
            field_simp
      have htsum : ∑ w ∈ t, (1 : ℚ) / (degIn G s w + 1) ≤
          ∑ w ∈ t, (1 : ℚ) / (degIn G t w + 1) := by
        apply Finset.sum_le_sum
        intro w hw
        have hdeg : degIn G t w ≤ degIn G s w :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        have hpos : (0 : ℚ) < degIn G t w + 1 := by positivity
        apply one_div_le_one_div_of_le hpos
        exact_mod_cast Nat.add_le_add_right hdeg 1
      push_cast
      linarith
  
/-- Caro--Wei in cross-multiplied form: `n² ≤ (2m + n) α`. -/
theorem caro_wei_sq {a : ℕ} (ha : IsAlpha G a) :
    (Fintype.card V : ℚ) ^ 2 ≤ (2 * G.edgeFinset.card + Fintype.card V) * a := by
  obtain ⟨I, -, hI, hsum⟩ := caro_wei_sum G univ
  have hIa : (I.card : ℚ) ≤ a := by exact_mod_cast ha.2 I hI
  have hdeg : ∀ v, degIn G univ v = G.degree v := fun v => by
    rw [degIn, ← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree]
  simp only [hdeg] at hsum
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset V)
    (r := fun _ => (1 : ℚ)) (f := fun v => (G.degree v : ℚ) + 1)
    (g := fun v => 1 / ((G.degree v : ℚ) + 1))
    (fun v _ => by positivity) (fun v _ => by positivity)
    (fun v _ => by
      have h : ((G.degree v : ℚ) + 1) ≠ 0 := by positivity
      rw [mul_one_div_cancel h]; norm_num)
  have hdegsum : ∑ v : V, ((G.degree v : ℚ) + 1) = 2 * G.edgeFinset.card + Fintype.card V := by
    rw [Finset.sum_add_distrib]
    have := G.sum_degrees_eq_twice_card_edges
    have h2 : (∑ v : V, (G.degree v : ℚ)) = 2 * G.edgeFinset.card := by exact_mod_cast this
    simp [h2]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hCS
  rw [hdegsum] at hCS
  have hpos : (0 : ℚ) ≤ 2 * G.edgeFinset.card + Fintype.card V := by positivity
  calc (Fintype.card V : ℚ) ^ 2 ≤ _ := hCS
    _ ≤ (2 * G.edgeFinset.card + Fintype.card V) * a :=
      mul_le_mul_of_nonneg_left (hsum.trans hIa) hpos

/-- Caro--Wei for maximum degree `Δ`: `n ≤ (Δ + 1) α`. -/
theorem caro_wei_max_degree {a Δ : ℕ} (ha : IsAlpha G a) (hΔ : ∀ v, G.degree v ≤ Δ) :
    Fintype.card V ≤ (Δ + 1) * a := by
  have hsq := caro_wei_sq G ha
  have hm : 2 * G.edgeFinset.card ≤ Δ * Fintype.card V := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc ∑ v : V, G.degree v ≤ ∑ _v : V, Δ := Finset.sum_le_sum fun v _ => hΔ v
      _ = Δ * Fintype.card V := by simp [mul_comm]
  have hmq : (2 * G.edgeFinset.card : ℚ) ≤ Δ * Fintype.card V := by exact_mod_cast hm
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
  · simp [h0]
  have hnq : (0 : ℚ) < Fintype.card V := by exact_mod_cast hn
  have : (Fintype.card V : ℚ) ≤ (Δ + 1) * a := by
    by_contra hcon
    replace hcon := not_le.mp hcon
    have h1 : (Fintype.card V : ℚ) * ((Δ + 1) * a) < (Fintype.card V : ℚ) * Fintype.card V :=
      mul_lt_mul_of_pos_left hcon hnq
    have h2 : (2 * G.edgeFinset.card + Fintype.card V : ℚ) * a ≤
        (Δ + 1) * Fintype.card V * a := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith
    nlinarith
  exact_mod_cast this

/-- The padding control `2m ≤ Δ(Δ + 1) α` of equation `eq:caro-padding`. -/
theorem padding_max_degree {a Δ : ℕ} (ha : IsAlpha G a) (hΔ : ∀ v, G.degree v ≤ Δ) :
    2 * G.edgeFinset.card ≤ Δ * (Δ + 1) * a := by
  have hm : 2 * G.edgeFinset.card ≤ Δ * Fintype.card V := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc ∑ v : V, G.degree v ≤ ∑ _v : V, Δ := Finset.sum_le_sum fun v _ => hΔ v
      _ = Δ * Fintype.card V := by simp [mul_comm]
  exact caro_wei_padding_bound Δ _ _ a hm (caro_wei_max_degree G ha hΔ)

/-- Decoding for maximum degree `Δ`: a Horn ratio above `1 - 2(1 - τ)/(Δ(Δ+1) + 2)`
decodes to an independent set of size above `τ α`. -/
theorem decode_max_degree {a Δ : ℕ} (ha : IsAlpha G a) (hpos : 0 < a)
    (hΔ : ∀ v, G.degree v ≤ Δ) (x : V → Bool) (tau rho : ℚ) (htau : tau ≤ 1)
    (hrho : 1 - 2 * (1 - tau) / ((Δ : ℚ) * (Δ + 1) + 2) < rho)
    (hA : rho * ((G.edgeFinset.card : ℚ) + a) ≤ val G x) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ tau * a < I.card := by
  obtain ⟨I, hI, hdec⟩ := decode G ha hpos x rho hA
  refine ⟨I, hI, ?_⟩
  have hapos : (0 : ℚ) < a := by exact_mod_cast hpos
  have hq0 : (0 : ℚ) ≤ (G.edgeFinset.card : ℚ) / a := by positivity
  have hpad := padding_max_degree G ha hΔ
  have hq : (G.edgeFinset.card : ℚ) / a ≤ (Δ : ℚ) * (Δ + 1) / 2 := by
    rw [div_le_iff₀ hapos]
    have : (2 * G.edgeFinset.card : ℚ) ≤ Δ * (Δ + 1) * a := by exact_mod_cast hpad
    linarith
  have hgt := bounded_degree_decoded (Δ : ℚ) _ rho tau (by positivity) hq0 hq htau hrho
  calc tau * a < decodedRatio ((G.edgeFinset.card : ℚ) / a) rho * a :=
        mul_lt_mul_of_pos_right hgt hapos
    _ ≤ I.card := hdec

end PNP.GraphTransfer
