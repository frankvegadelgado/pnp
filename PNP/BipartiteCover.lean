module

public import Mathlib

@[expose] public section

/-!
# Budgeted independent edge coverage: cut identity, averaging and Lagrangian rounding

For a finite simple graph `G` and a set `S` of vertices that is independent (no edge has
both endpoints in `S`), the number of edges with exactly one endpoint in `S` equals the sum
of the degrees of the vertices of `S`.  Maximum-weight independent sets for the weights
`μ · deg(v) - 1` (the Lagrangian weights) are used to approximate the maximum cut of an
independent set of bounded size within the factor `2`.

Proved here, for every finite simple graph:

* `cutSize_eq_degSum`: for independent `S`, `cutSize G S = degSum G S`;
* `exists_top_subset`: a `τ`-subset `T` of a set `B` maximizing a nonnegative weight
  satisfies `τ · w(B) ≤ |B| · w(T)`;
* `core_half`: the rational inequality behind the rounding;
* `lagrangian_half`: if `A` and `B` maximize `μ · degSum - card` over independent sets with
  `|A| ≤ |S*| ≤ |B|`, then `S*` has cut at most twice the cut of `A` or of a `|S*|`-subset of
  `B` of largest degree sum;
* `half_cover`: the consequence for the minimum-size formulation.

The oracle, the bracketing of the optimal size and the correctness of the algorithm are in
`PNP.Algorithm`.  Not formalized: polynomial running times, and the minimum-cut computation
of a maximum-weight independent set in a bipartite graph.
-/

set_option linter.unusedSectionVars false

namespace PNP.BipartiteCover

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A finite set of vertices is independent when no two of its vertices are adjacent. -/
def Indep (S : Finset V) : Prop :=
  ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → ¬ G.Adj u v

/-- The sum of the degrees of the vertices of `S`. -/
def degSum (S : Finset V) : ℕ := ∑ v ∈ S, G.degree v

/-- The number of edges with exactly one endpoint in `S`, each edge counted once through its
endpoint in `S`. -/
def cutSize (S : Finset V) : ℕ :=
  (Finset.univ.filter fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2).card

/-- A subset of an independent set is independent. -/
theorem Indep.subset {S T : Finset V} (h : Indep G S) (hT : T ⊆ S) : Indep G T :=
  fun ⦃_u⦄ hu ⦃_v⦄ hv => h (hT hu) (hT hv)

/-- For an independent set, the cut equals the sum of the degrees. -/
theorem cutSize_eq_degSum {S : Finset V} (hS : Indep G S) :
    cutSize G S = degSum G S := by
  classical
  have key : ∀ a : V,
      (Finset.univ.filter fun b : V => a ∈ S ∧ b ∉ S ∧ G.Adj a b).card
        = if a ∈ S then G.degree a else 0 := by
    intro a
    by_cases ha : a ∈ S
    · rw [show (if a ∈ S then G.degree a else 0) = G.degree a from by simp [ha], ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨_, _, h⟩
        exact h
      · intro h
        exact ⟨ha, fun hb => hS ha hb h, h⟩
    · rw [show (if a ∈ S then G.degree a else 0) = 0 from by simp [ha]]
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro b _ h
      exact ha h.1
  have h2 : cutSize G S
      = ∑ a : V, (Finset.univ.filter fun b : V => a ∈ S ∧ b ∉ S ∧ G.Adj a b).card := by
    unfold cutSize
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [Finset.card_filter]
  rw [h2]
  simp_rw [key]
  unfold degSum
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Averaging: a `t`-subset of `S` of largest total weight carries at least the fraction
`t / |S|` of the weight of `S`. -/
theorem exists_top_subset (d : V → ℕ) (S : Finset V) (t : ℕ) (ht : t ≤ S.card) :
    ∃ T ⊆ S, T.card = t ∧
      (∀ T' : Finset V, T' ⊆ S → T'.card = t → ∑ v ∈ T', d v ≤ ∑ v ∈ T, d v) ∧
      t * ∑ v ∈ S, d v ≤ S.card * ∑ v ∈ T, d v := by
  classical
  have hne : (S.powersetCard t).Nonempty := Finset.powersetCard_nonempty.mpr ht
  obtain ⟨T, hT, hmax⟩ :=
    Finset.exists_max_image (S.powersetCard t) (fun T => ∑ v ∈ T, d v) hne
  rw [Finset.mem_powersetCard] at hT
  obtain ⟨hTS, hTc⟩ := hT
  refine ⟨T, hTS, hTc, ?_, ?_⟩
  · intro T' hT'S hT'c
    exact hmax T' (Finset.mem_powersetCard.mpr ⟨hT'S, hT'c⟩)
  have hex : ∀ u ∈ T, ∀ v ∈ S \ T, d v ≤ d u := by
    intro u hu v hv
    by_contra hlt
    push Not at hlt
    rw [Finset.mem_sdiff] at hv
    have hvT : v ∉ T.erase u := fun h => hv.2 (Finset.mem_of_mem_erase h)
    have hmem : insert v (T.erase u) ∈ S.powersetCard t := by
      rw [Finset.mem_powersetCard]
      constructor
      · intro x hx
        rcases Finset.mem_insert.mp hx with h | h
        · rw [h]
          exact hv.1
        · exact hTS (Finset.mem_of_mem_erase h)
      · rw [Finset.card_insert_of_notMem hvT, Finset.card_erase_of_mem hu]
        have : 1 ≤ T.card := Finset.card_pos.mpr ⟨u, hu⟩
        omega
    have h1 : ∑ x ∈ insert v (T.erase u), d x ≤ ∑ x ∈ T, d x := hmax _ hmem
    rw [Finset.sum_insert hvT] at h1
    have h2 := Finset.add_sum_erase T d hu
    omega
  have hcard : (S \ T).card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hTS
  have hsum : ∑ v ∈ S \ T, d v + ∑ v ∈ T, d v = ∑ v ∈ S, d v := Finset.sum_sdiff hTS
  have hbound : T.card * ∑ v ∈ S \ T, d v ≤ (S \ T).card * ∑ v ∈ T, d v := by
    calc T.card * ∑ v ∈ S \ T, d v = ∑ _u ∈ T, ∑ v ∈ S \ T, d v := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ T, ∑ _v ∈ S \ T, d u := by
          apply Finset.sum_le_sum
          intro u hu
          apply Finset.sum_le_sum
          intro v hv
          exact hex u hu v hv
      _ = (S \ T).card * ∑ u ∈ T, d u := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.sum_const, smul_eq_mul]
  rw [hTc] at hbound
  rw [← hsum, ← hcard, hTc]
  nlinarith [hbound]

/-- The rational inequality behind the rounding.  `a ≤ t ≤ b` are the sizes of the two
Lagrangian optima `A`, `B` and of the comparison set; `cA`, `cB`, `cs`, `cp` are the cuts of
`A`, `B`, the comparison set and the best `t`-subset of `B`. -/
theorem core_half (a b t μ cs cA cB cp : ℚ) (hμ : 0 < μ) (hcA : 0 ≤ cA) (_hcp : 0 ≤ cp)
    (hat : a ≤ t) (htb : t ≤ b) (ha0 : 0 ≤ a)
    (h1 : μ * cs - t ≤ μ * cA - a) (h2 : μ * cs - t ≤ μ * cB - b)
    (hp : t * cB ≤ b * cp) :
    cs ≤ 2 * cA ∨ cs ≤ 2 * cp := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hA, hP⟩ := hcon
  have hcs : 0 < cs := by linarith
  rcases eq_or_lt_of_le hat with hEq | hlt
  · have h3 : μ * cs ≤ μ * cA := by linarith
    have h4 := le_of_mul_le_mul_left h3 hμ
    linarith
  · have ht0 : 0 < t := lt_of_le_of_lt ha0 hlt
    have hb0 : 0 < b := lt_of_lt_of_le ht0 htb
    have h3 : cs * (b - a) ≤ (b - t) * cA + (t - a) * cB := by
      have e1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 htb)
      have e2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hat)
      have e3 : μ * (cs * (b - a)) ≤ μ * ((b - t) * cA + (t - a) * cB) := by
        nlinarith [e1, e2]
      exact le_of_mul_le_mul_left e3 hμ
    have h4 : t * (cs * (b - a)) ≤ t * ((b - t) * cA) + (t - a) * (b * cp) := by
      have e1 := mul_le_mul_of_nonneg_left h3 ht0.le
      have e2 : (t - a) * (t * cB) ≤ (t - a) * (b * cp) :=
        mul_le_mul_of_nonneg_left hp (sub_nonneg.2 hat)
      nlinarith [e1, e2]
    have h6 : 2 * (t * ((b - t) * cA)) ≤ (t * (b - t)) * cs := by
      have e : 0 ≤ (t * (b - t)) * (cs - 2 * cA) :=
        mul_nonneg (mul_nonneg ht0.le (sub_nonneg.2 htb)) (sub_nonneg.2 hA.le)
      nlinarith [e]
    have h7 : 2 * ((t - a) * (b * cp)) ≤ ((t - a) * b) * cs := by
      have e : 0 ≤ ((t - a) * b) * (cs - 2 * cp) :=
        mul_nonneg (mul_nonneg (sub_nonneg.2 hat) hb0.le) (sub_nonneg.2 hP.le)
      nlinarith [e]
    have hpos : 0 < t * (t - a) := mul_pos ht0 (sub_pos.2 hlt)
    have hab : a * t ≤ a * b := mul_le_mul_of_nonneg_left htb ha0
    have h8 : cs * (t * (t - a)) ≤ 0 := by
      nlinarith [h4, h6, h7, mul_nonneg hcs.le (sub_nonneg.2 hab)]
    have h9 := mul_pos hcs hpos
    linarith

/-- Lagrangian rounding.  If `A` and `B` both maximize `μ · degSum - card` over the
independent sets and `|A| ≤ |S*| ≤ |B|`, then some independent set of size at most `|S*|`
has at least half the cut of `S*`: either `A`, or a `|S*|`-subset of `B`. -/
theorem lagrangian_half (μ : ℚ) (hμ : 0 < μ) {A B Ss : Finset V}
    (hA : Indep G A) (hB : Indep G B) (hS : Indep G Ss)
    (hAopt : ∀ S : Finset V, Indep G S →
      μ * (degSum G S : ℚ) - (S.card : ℚ) ≤ μ * (degSum G A : ℚ) - (A.card : ℚ))
    (hBopt : ∀ S : Finset V, Indep G S →
      μ * (degSum G S : ℚ) - (S.card : ℚ) ≤ μ * (degSum G B : ℚ) - (B.card : ℚ))
    (hAt : A.card ≤ Ss.card) (htB : Ss.card ≤ B.card) :
    ∃ S : Finset V, Indep G S ∧ S.card ≤ Ss.card ∧ cutSize G Ss ≤ 2 * cutSize G S ∧
      (S = A ∨ (S ⊆ B ∧ S.card = Ss.card ∧
        ∀ T' : Finset V, T' ⊆ B → T'.card = Ss.card → degSum G T' ≤ degSum G S)) := by
  obtain ⟨T, hTB, hTc, hTmax, hT3⟩ := exists_top_subset (fun v => G.degree v) B Ss.card htB
  have hTi : Indep G T := Indep.subset G hB hTB
  have hT3' : Ss.card * degSum G B ≤ B.card * degSum G T := hT3
  have hcore := core_half (A.card : ℚ) (B.card : ℚ) (Ss.card : ℚ) μ (degSum G Ss : ℚ)
    (degSum G A : ℚ) (degSum G B : ℚ) (degSum G T : ℚ) hμ (by positivity) (by positivity)
    (by exact_mod_cast hAt) (by exact_mod_cast htB) (by positivity)
    (hAopt Ss hS) (hBopt Ss hS) (by exact_mod_cast hT3')
  rcases hcore with h | h
  · refine ⟨A, hA, hAt, ?_, Or.inl rfl⟩
    rw [cutSize_eq_degSum G hS, cutSize_eq_degSum G hA]
    exact_mod_cast h
  · refine ⟨T, hTi, hTc.le, ?_, Or.inr ⟨hTB, hTc, fun T' h1 h2 => hTmax T' h1 h2⟩⟩
    rw [cutSize_eq_degSum G hS, cutSize_eq_degSum G hTi]
    exact_mod_cast h

/-- Minimum-size formulation: if an independent set of size `τ` has cut at least `k`, and
`A`, `B` are Lagrangian optima with `|A| ≤ τ ≤ |B|`, then some independent set of size at
most `τ` has `2 · cut ≥ k`. -/
theorem half_cover (μ : ℚ) (hμ : 0 < μ) {A B Ss : Finset V} (k : ℕ)
    (hA : Indep G A) (hB : Indep G B) (hS : Indep G Ss)
    (hAopt : ∀ S : Finset V, Indep G S →
      μ * (degSum G S : ℚ) - (S.card : ℚ) ≤ μ * (degSum G A : ℚ) - (A.card : ℚ))
    (hBopt : ∀ S : Finset V, Indep G S →
      μ * (degSum G S : ℚ) - (S.card : ℚ) ≤ μ * (degSum G B : ℚ) - (B.card : ℚ))
    (hAt : A.card ≤ Ss.card) (htB : Ss.card ≤ B.card) (hk : k ≤ cutSize G Ss) :
    ∃ S : Finset V, Indep G S ∧ S.card ≤ Ss.card ∧ k ≤ 2 * cutSize G S := by
  obtain ⟨S, hSi, hSc, hSk, _⟩ := lagrangian_half G μ hμ hA hB hS hAopt hBopt hAt htB
  exact ⟨S, hSi, hSc, le_trans hk hSk⟩

end PNP.BipartiteCover
