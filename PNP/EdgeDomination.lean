module

public import Mathlib

@[expose] public section

/-!
# Maximal matchings and edge domination

Graph semantics for the minimum maximal matching number `μ(G)` used in the paper:

* matchings, maximal matchings and edge-dominating sets of a simple graph;
* a matching is maximal exactly when no further edge can be added;
* `μ(G)` equals the edge domination number (a maximal matching is an edge-dominating set,
  and every edge-dominating set yields a maximal matching that is not larger);
* on a cubic graph with `n` vertices every maximal matching has at least `3n/10` edges.
-/

namespace PNP.EdgeDomination

section Defs

variable {V : Type*} (G : SimpleGraph V)

/-- Two edges share an endpoint. -/
def Meets (e f : Sym2 V) : Prop := ∃ v, v ∈ e ∧ v ∈ f

theorem Meets.symm {e f : Sym2 V} (h : Meets e f) : Meets f e := by
  obtain ⟨v, h1, h2⟩ := h
  exact ⟨v, h2, h1⟩

theorem Meets.refl (e : Sym2 V) : Meets e e := by
  induction e using Sym2.ind with
  | h a b => exact ⟨a, Sym2.mem_mk_left a b, Sym2.mem_mk_left a b⟩

/-- A set of edges of `G` no two of which share an endpoint. -/
def IsMatching (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ Meets e f

/-- Every edge of `G` shares an endpoint with an edge of `M`. -/
def Dominates (M : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ G.edgeSet, ∃ f ∈ M, Meets e f

/-- A maximal matching: a matching that dominates every edge. -/
def IsMaximalMatching (M : Finset (Sym2 V)) : Prop :=
  IsMatching G M ∧ Dominates G M

/-- An edge-dominating set: a set of edges of `G` dominating every edge of `G`. -/
def IsEdgeDominatingSet (D : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ D, e ∈ G.edgeSet) ∧ Dominates G D

/-- The minimum size of a maximal matching. -/
noncomputable def mu : ℕ :=
  sInf {k | ∃ M, IsMaximalMatching G M ∧ M.card = k}

/-- The edge domination number. -/
noncomputable def edgeDomNumber : ℕ :=
  sInf {k | ∃ D, IsEdgeDominatingSet G D ∧ D.card = k}

end Defs

section Matchings

variable {V : Type*} (G : SimpleGraph V)

/-- The dominating definition of a maximal matching agrees with the usual one: a matching to
which no further edge of `G` can be added. -/
theorem isMaximalMatching_iff [DecidableEq V] {M : Finset (Sym2 V)} :
    IsMaximalMatching G M ↔
      IsMatching G M ∧ ∀ e ∈ G.edgeSet, e ∉ M → ¬ IsMatching G (insert e M) := by
  constructor
  · rintro ⟨hm, hd⟩
    refine ⟨hm, ?_⟩
    intro e he heM hI
    obtain ⟨f, hf, hmeet⟩ := hd e he
    have hne : e ≠ f := fun h => heM (by rw [h]; exact hf)
    exact hI.2 e (Finset.mem_insert_self e M) f (Finset.mem_insert_of_mem hf) hne hmeet
  · rintro ⟨hm, hmax⟩
    refine ⟨hm, ?_⟩
    intro e he
    by_cases heM : e ∈ M
    · exact ⟨e, heM, Meets.refl e⟩
    · by_contra hno
      simp only [not_exists, not_and] at hno
      apply hmax e he heM
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.1 hx with h | h
        · rw [h]; exact he
        · exact hm.1 x h
      · intro x hx y hy hxy
        rcases Finset.mem_insert.1 hx with hx' | hx' <;>
          rcases Finset.mem_insert.1 hy with hy' | hy'
        · exact absurd (hx'.trans hy'.symm) hxy
        · rw [hx']; exact hno y hy'
        · rw [hy']; exact fun h => hno x hx' h.symm
        · exact hm.2 x hx' y hy' hxy

/-- Inside a set `S` of edges of `G` there is a matching `N ⊆ S` that dominates every edge
of `S`. -/
theorem exists_max_matching_in (S : Finset (Sym2 V)) (hS : ∀ e ∈ S, e ∈ G.edgeSet) :
    ∃ N, N ⊆ S ∧ IsMatching G N ∧ ∀ e ∈ S, ∃ n ∈ N, Meets e n := by
  classical
  obtain ⟨N, hNmem, hNmax⟩ := Finset.exists_max_image
    (S.powerset.filter (fun M => IsMatching G M)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset S,
      ⟨fun e he => by simp at he, fun e he => by simp at he⟩⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hNmem
  obtain ⟨hNS, hNm⟩ := hNmem
  refine ⟨N, hNS, hNm, ?_⟩
  intro d hd
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hdN : d ∉ N := fun h => hno d h (Meets.refl d)
  have hm : IsMatching G (insert d N) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h]; exact hS d hd
      · exact hNm.1 x h
    · intro x hx y hy hxy
      rcases Finset.mem_insert.1 hx with hx' | hx' <;>
        rcases Finset.mem_insert.1 hy with hy' | hy'
      · exact absurd (hx'.trans hy'.symm) hxy
      · rw [hx']; exact hno y hy'
      · rw [hy']; exact fun h => hno x hx' h.symm
      · exact hNm.2 x hx' y hy' hxy
  have hmem : insert d N ∈ S.powerset.filter (fun M => IsMatching G M) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.insert_subset hd hNS, hm⟩
  have hle := hNmax _ hmem
  have hcard := Finset.card_insert_of_notMem hdN
  omega

/-- Every edge-dominating set yields a maximal matching that is not larger. -/
theorem exists_maximalMatching_le [Fintype V] [DecidableEq V] (D : Finset (Sym2 V))
    (hD : IsEdgeDominatingSet G D) :
    ∃ M, IsMaximalMatching G M ∧ M.card ≤ D.card := by
  classical
  obtain ⟨M0, hM0D, hM0m, hDmeet⟩ := exists_max_matching_in G D hD.1
  obtain ⟨R, hR⟩ : ∃ R : Finset (Sym2 V),
      ∀ e, e ∈ R ↔ e ∈ G.edgeSet ∧ ∀ f ∈ M0, ¬ Meets e f :=
    ⟨Finset.univ.filter (fun e => e ∈ G.edgeSet ∧ ∀ f ∈ M0, ¬ Meets e f), by intro e; simp⟩
  obtain ⟨N, hNR, hNm, hNdom⟩ :=
    exists_max_matching_in G R (fun e he => ((hR e).1 he).1)
  have hcard : N.card ≤ (D \ M0).card := by
    have hs : ∀ n ∈ N, ∃ d, d ∈ D \ M0 ∧ Meets n d := by
      intro n hn
      have hnR := (hR n).1 (hNR hn)
      obtain ⟨d, hdD, hnd⟩ := hD.2 n hnR.1
      exact ⟨d, Finset.mem_sdiff.2 ⟨hdD, fun hdM => hnR.2 d hdM hnd⟩, hnd⟩
    let f : Sym2 V → Sym2 V := fun n => if h : n ∈ N then Classical.choose (hs n h) else n
    have hf : ∀ n (hn : n ∈ N), f n ∈ D \ M0 ∧ Meets n (f n) := by
      intro n hn
      have h : f n = Classical.choose (hs n hn) := by simp [f, hn]
      rw [h]
      exact Classical.choose_spec (hs n hn)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro n hn
      exact (hf n (by simpa using hn)).1
    · intro n1 hn1 n2 hn2 h12
      have hn1' : n1 ∈ N := by simpa using hn1
      have hn2' : n2 ∈ N := by simpa using hn2
      by_contra hne
      obtain ⟨hdmem, hm1⟩ := hf n1 hn1'
      obtain ⟨_, hm2⟩ := hf n2 hn2'
      rw [← h12] at hm2
      generalize f n1 = d at hdmem hm1 hm2
      obtain ⟨hdD, _⟩ := Finset.mem_sdiff.1 hdmem
      obtain ⟨g, hg, x, hxd, hxg⟩ := hDmeet d hdD
      obtain ⟨y1, hy1n1, hy1d⟩ := hm1
      obtain ⟨y2, hy2n2, hy2d⟩ := hm2
      have hn1R := (hR n1).1 (hNR hn1')
      have hn2R := (hR n2).1 (hNR hn2')
      have hx1 : x ≠ y1 := by
        intro h
        have hxn : x ∈ n1 := by rw [h]; exact hy1n1
        exact hn1R.2 g hg ⟨x, hxn, hxg⟩
      have hx2 : x ≠ y2 := by
        intro h
        have hxn : x ∈ n2 := by rw [h]; exact hy2n2
        exact hn2R.2 g hg ⟨x, hxn, hxg⟩
      have hd1 : d = s(x, y1) := (Sym2.mem_and_mem_iff hx1).1 ⟨hxd, hy1d⟩
      have hy2 : y2 = y1 := by
        rw [hd1, Sym2.mem_iff] at hy2d
        rcases hy2d with h | h
        · exact absurd h.symm hx2
        · exact h
      have hy1n2 : y1 ∈ n2 := by rw [← hy2]; exact hy2n2
      exact hNm.2 n1 hn1' n2 hn2' hne ⟨y1, hy1n1, hy1n2⟩
  refine ⟨M0 ∪ N, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro e he
    rcases Finset.mem_union.1 he with h | h
    · exact hD.1 e (hM0D h)
    · exact ((hR e).1 (hNR h)).1
  · intro x hx y hy hxy
    rcases Finset.mem_union.1 hx with hx' | hx' <;>
      rcases Finset.mem_union.1 hy with hy' | hy'
    · exact hM0m.2 x hx' y hy' hxy
    · exact fun h => ((hR y).1 (hNR hy')).2 x hx' h.symm
    · exact ((hR x).1 (hNR hx')).2 y hy'
    · exact hNm.2 x hx' y hy' hxy
  · intro e he
    by_cases h : ∃ f ∈ M0, Meets e f
    · obtain ⟨f, hf, hm⟩ := h
      exact ⟨f, Finset.mem_union_left _ hf, hm⟩
    · simp only [not_exists, not_and] at h
      obtain ⟨n, hn, hm⟩ := hNdom e ((hR e).2 ⟨he, h⟩)
      exact ⟨n, Finset.mem_union_right _ hn, hm⟩
  · calc (M0 ∪ N).card ≤ M0.card + N.card := Finset.card_union_le _ _
      _ ≤ M0.card + (D \ M0).card := by omega
      _ = D.card := by rw [add_comm, Finset.card_sdiff_add_card_eq_card hM0D]

/-- Every finite graph has a maximal matching. -/
theorem exists_maximalMatching [Fintype V] [DecidableEq V] :
    ∃ M, IsMaximalMatching G M := by
  classical
  have hD : IsEdgeDominatingSet G (Finset.univ.filter (fun e : Sym2 V => e ∈ G.edgeSet)) := by
    refine ⟨?_, ?_⟩
    · intro e he
      simpa using he
    · intro e he
      exact ⟨e, by simpa using he, Meets.refl e⟩
  obtain ⟨M, hM, _⟩ := exists_maximalMatching_le G _ hD
  exact ⟨M, hM⟩

/-- The size of a maximal matching is at least `μ(G)`. -/
theorem mu_le_card {M : Finset (Sym2 V)} (hM : IsMaximalMatching G M) : mu G ≤ M.card :=
  Nat.sInf_le ⟨M, hM, rfl⟩

/-- The minimum is attained. -/
theorem exists_mu [Fintype V] [DecidableEq V] :
    ∃ M, IsMaximalMatching G M ∧ M.card = mu G := by
  obtain ⟨M0, hM0⟩ := exists_maximalMatching G
  have hne : {k | ∃ M, IsMaximalMatching G M ∧ M.card = k}.Nonempty := ⟨M0.card, M0, hM0, rfl⟩
  exact Nat.sInf_mem hne

/-- A maximal matching is an edge-dominating set. -/
theorem IsMaximalMatching.isEdgeDominatingSet {M : Finset (Sym2 V)}
    (hM : IsMaximalMatching G M) : IsEdgeDominatingSet G M :=
  ⟨hM.1.1, hM.2⟩

/-- `μ(G)` equals the edge domination number. -/
theorem mu_eq_edgeDomNumber [Fintype V] [DecidableEq V] : mu G = edgeDomNumber G := by
  classical
  have hD0 : IsEdgeDominatingSet G (Finset.univ.filter (fun e : Sym2 V => e ∈ G.edgeSet)) := by
    refine ⟨?_, ?_⟩
    · intro e he
      simpa using he
    · intro e he
      exact ⟨e, by simpa using he, Meets.refl e⟩
  have hne : {k | ∃ D, IsEdgeDominatingSet G D ∧ D.card = k}.Nonempty :=
    ⟨_, _, hD0, rfl⟩
  obtain ⟨D, hD, hDc⟩ := Nat.sInf_mem hne
  obtain ⟨M, hM, hMc⟩ := exists_maximalMatching_le G D hD
  obtain ⟨M', hM', hM'c⟩ := exists_mu G
  apply le_antisymm
  · calc mu G ≤ M.card := mu_le_card G hM
      _ ≤ D.card := hMc
      _ = edgeDomNumber G := hDc
  · calc edgeDomNumber G ≤ M'.card :=
          Nat.sInf_le ⟨M', IsMaximalMatching.isEdgeDominatingSet G hM', rfl⟩
      _ = mu G := hM'c

end Matchings

section Cubic

variable {V : Type*} (G : SimpleGraph V)

/-- In a cubic graph on `n` vertices every maximal matching has at least `3n/10` edges
(in the cleared form `3 n ≤ 10 |M|`).  Connectedness is not needed. -/
theorem three_mul_card_le_ten_mul_card [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (h3 : ∀ v, G.degree v = 3) {M : Finset (Sym2 V)} (hM : IsMaximalMatching G M) :
    3 * Fintype.card V ≤ 10 * M.card := by
  classical
  -- the vertices covered by `M`
  obtain ⟨S, hcover⟩ : ∃ S : Finset V, ∀ v, v ∈ S ↔ ∃ f ∈ M, v ∈ f :=
    ⟨Finset.univ.filter (fun v => ∃ f ∈ M, v ∈ f), by intro v; simp⟩
  have hSle : S.card ≤ 2 * M.card := by
    have hsub : S ⊆ M.biUnion (fun f => Finset.univ.filter (fun v => v ∈ f)) := by
      intro v hv
      obtain ⟨f, hf, hvf⟩ := (hcover v).1 hv
      exact Finset.mem_biUnion.2 ⟨f, hf, by simpa using hvf⟩
    have hcard : ∀ f ∈ M, (Finset.univ.filter (fun v => v ∈ f)).card ≤ 2 := by
      intro f _
      induction f using Sym2.ind with
      | h a b =>
        have hsub2 : (Finset.univ.filter (fun v => v ∈ s(a, b))) ⊆ {a, b} := by
          intro v hv
          have hv' : v ∈ s(a, b) := by simpa using hv
          rcases Sym2.mem_iff.1 hv' with h | h
          · simp [h]
          · simp [h]
        exact (Finset.card_le_card hsub2).trans Finset.card_le_two
    calc S.card ≤ (M.biUnion (fun f => Finset.univ.filter (fun v => v ∈ f))).card :=
          Finset.card_le_card hsub
      _ ≤ M.card * 2 := Finset.card_biUnion_le_card_mul _ _ _ hcard
      _ = 2 * M.card := by ring
  -- every covered vertex has a covered neighbour (its partner)
  have hpartner : ∀ v ∈ S, ∃ w, G.Adj v w ∧ w ∈ S := by
    intro v hv
    obtain ⟨f, hf, hvf⟩ := (hcover v).1 hv
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hvf
    have hfe : f ∈ G.edgeSet := hM.1.1 f hf
    rw [hw, SimpleGraph.mem_edgeSet] at hfe
    refine ⟨w, hfe, (hcover w).2 ⟨f, hf, ?_⟩⟩
    rw [hw]
    exact Sym2.mem_mk_right v w
  -- an uncovered vertex has only covered neighbours
  have hT : ∀ t u, t ∉ S → G.Adj t u → u ∈ S := by
    intro t u ht htu
    by_contra hu
    obtain ⟨f, hf, v, hv1, hv2⟩ := hM.2 s(t, u) (by simpa using htu)
    rcases Sym2.mem_iff.1 hv1 with h | h
    · exact ht ((hcover t).2 ⟨f, hf, by rw [← h]; exact hv2⟩)
    · exact hu ((hcover u).2 ⟨f, hf, by rw [← h]; exact hv2⟩)
  have hleft : ∀ t ∈ Sᶜ, (S.filter (fun s => G.Adj t s)).card = 3 := by
    intro t ht
    have htS : t ∉ S := Finset.mem_compl.1 ht
    have hEq : S.filter (fun s => G.Adj t s) = G.neighborFinset t := by
      ext u
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · intro h
        exact ⟨hT t u htS h, h⟩
    rw [hEq, SimpleGraph.card_neighborFinset_eq_degree, h3]
  have hright : ∀ s ∈ S, ((Sᶜ).filter (fun t => G.Adj t s)).card ≤ 2 := by
    intro s hs
    obtain ⟨w, hsw, hwS⟩ := hpartner s hs
    have hsub : (Sᶜ).filter (fun t => G.Adj t s) ⊆ (G.neighborFinset s).erase w := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      refine ⟨?_, ht.2.symm⟩
      intro htw
      have htS : t ∉ S := Finset.mem_compl.1 ht.1
      rw [htw] at htS
      exact htS hwS
    have hle := Finset.card_le_card hsub
    have hwmem : w ∈ G.neighborFinset s := by simpa using hsw
    rw [Finset.card_erase_of_mem hwmem, SimpleGraph.card_neighborFinset_eq_degree, h3] at hle
    omega
  have hcount : ∑ t ∈ Sᶜ, (S.filter (fun s => G.Adj t s)).card
      = ∑ s ∈ S, ((Sᶜ).filter (fun t => G.Adj t s)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h1 : ∑ t ∈ Sᶜ, (S.filter (fun s => G.Adj t s)).card = 3 * (Sᶜ).card := by
    calc ∑ t ∈ Sᶜ, (S.filter (fun s => G.Adj t s)).card = ∑ t ∈ Sᶜ, 3 :=
          Finset.sum_congr rfl hleft
      _ = 3 * (Sᶜ).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ s ∈ S, ((Sᶜ).filter (fun t => G.Adj t s)).card ≤ 2 * S.card := by
    calc ∑ s ∈ S, ((Sᶜ).filter (fun t => G.Adj t s)).card ≤ ∑ s ∈ S, 2 :=
          Finset.sum_le_sum hright
      _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hTc : (Sᶜ).card = Fintype.card V - S.card := Finset.card_compl S
  have hSn : S.card ≤ Fintype.card V := Finset.card_le_univ S
  omega

/-- `3 n ≤ 10 μ(G)` for a cubic graph on `n` vertices. -/
theorem three_mul_card_le_ten_mul_mu [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (h3 : ∀ v, G.degree v = 3) : 3 * Fintype.card V ≤ 10 * mu G := by
  obtain ⟨M, hM, hMc⟩ := exists_mu G
  rw [← hMc]
  exact three_mul_card_le_ten_mul_card G h3 hM

end Cubic

end PNP.EdgeDomination
