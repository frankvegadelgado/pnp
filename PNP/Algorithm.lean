module

public import Mathlib
public import PNP.BipartiteCover

@[expose] public section

/-!
# Lagrangian oracle, bracketing and correctness of the candidate enumeration

Let `wt μ S = μ · degSum S - card S`.  This module proves, for every finite simple graph:

* `tiebreak`: the integer weights `(n+1)(p deg v - q) ± 1` single out, among the maximizers of
  `wt (p/q)`, one of minimum (`-1`) or maximum (`+1`) size;
* `bracket`: if `S*` is an independent set of size `τ ≥ 1` and positive degree sum such that
  every independent set smaller than `S*` has a smaller degree sum, then there are independent
  sets `S1`, `S2` with `|S1| < τ ≤ |S2|` that both maximize `wt (p/q)` for `p = |S2| - |S1|`
  and `q = degSum S2 - degSum S1`, with `1 ≤ p ≤ n` and `1 ≤ q ≤ degSum univ`;
* `algorithm_correct`: for every `t`, the candidate sets built from a minimum-size and a
  maximum-size maximizer for each `μ = p/q` contain an independent set of size at most `t`
  whose cut is at least half the cut of every independent set of size at most `t`;
* `minsize_correct`: the consequence for the minimum-size formulation.

Not formalized: the computation of a maximum-weight independent set of a bipartite graph by a
minimum cut (Ford--Fulkerson, cited in the paper), and the polynomial running times.
-/

set_option linter.unusedSectionVars false

namespace PNP.BipartiteCover

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Lagrangian value `μ · degSum S - |S|`. -/
def wt (μ : ℚ) (S : Finset V) : ℚ := μ * (degSum G S : ℚ) - (S.card : ℚ)

/-- `S` is an independent set maximizing `wt μ` over the independent sets. -/
def IsOpt (μ : ℚ) (S : Finset V) : Prop :=
  Indep G S ∧ ∀ S' : Finset V, Indep G S' → wt G μ S' ≤ wt G μ S

/-- A maximizer of `wt μ` of minimum size. -/
def IsMinOpt (μ : ℚ) (S : Finset V) : Prop :=
  IsOpt G μ S ∧ ∀ S' : Finset V, IsOpt G μ S' → S.card ≤ S'.card

/-- A maximizer of `wt μ` of maximum size. -/
def IsMaxOpt (μ : ℚ) (S : Finset V) : Prop :=
  IsOpt G μ S ∧ ∀ S' : Finset V, IsOpt G μ S' → S'.card ≤ S.card

theorem indep_empty : Indep G (∅ : Finset V) :=
  fun ⦃u⦄ hu ⦃_v⦄ _ => absurd hu (Finset.notMem_empty u)

/-! ### The integer weights of the oracle -/

/-- `q · wt (p/q)` as an integer. -/
def W0 (p q : ℕ) (S : Finset V) : ℤ :=
  (p : ℤ) * (degSum G S : ℤ) - (q : ℤ) * (S.card : ℤ)

/-- The total weight of `S` for the vertex weights `(n+1)(p deg v - q) + σ`. -/
def lagW (p q : ℕ) (σ : ℤ) (S : Finset V) : ℤ :=
  ∑ v ∈ S, (((Fintype.card V : ℤ) + 1) * ((p : ℤ) * (G.degree v : ℤ) - (q : ℤ)) + σ)

theorem lagW_eq (p q : ℕ) (σ : ℤ) (S : Finset V) :
    lagW G p q σ S = ((Fintype.card V : ℤ) + 1) * W0 G p q S + σ * (S.card : ℤ) := by
  unfold lagW W0 degSum
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  ring

theorem wt_mul (p q : ℕ) (hq : 0 < q) (S : Finset V) :
    wt G ((p : ℚ) / q) S * q = (W0 G p q S : ℚ) := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold wt W0
  push_cast
  field_simp

/-- A maximizer of the weights `(n+1)(p deg v - q) + σ`, `σ = ±1`, maximizes `wt (p/q)`, and
has minimum size among the maximizers if `σ = -1` and maximum size if `σ = 1`. -/
theorem tiebreak (p q : ℕ) (hq : 0 < q) (σ : ℤ) (hσ : σ = -1 ∨ σ = 1) {S : Finset V}
    (hS : Indep G S)
    (hmax : ∀ S' : Finset V, Indep G S' → lagW G p q σ S' ≤ lagW G p q σ S) :
    IsOpt G ((p : ℚ) / q) S ∧
    (σ = -1 → ∀ S' : Finset V, IsOpt G ((p : ℚ) / q) S' → S.card ≤ S'.card) ∧
    (σ = 1 → ∀ S' : Finset V, IsOpt G ((p : ℚ) / q) S' → S'.card ≤ S.card) := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hcard : ∀ T : Finset V, (T.card : ℤ) ≤ (Fintype.card V : ℤ) := fun T => by
    exact_mod_cast Finset.card_le_univ T
  have key : ∀ S' : Finset V, Indep G S' → W0 G p q S' ≤ W0 G p q S := by
    intro S' hS'
    by_contra hlt
    push Not at hlt
    have h1 : W0 G p q S + 1 ≤ W0 G p q S' := hlt
    have h2 := hmax S' hS'
    rw [lagW_eq, lagW_eq] at h2
    have hN : (0 : ℤ) ≤ (Fintype.card V : ℤ) + 1 := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 hN
    have h4 := hcard S
    have h5 := hcard S'
    have h6 : (0 : ℤ) ≤ (S.card : ℤ) := by positivity
    have h7 : (0 : ℤ) ≤ (S'.card : ℤ) := by positivity
    rcases hσ with rfl | rfl <;> nlinarith
  have hopt : IsOpt G ((p : ℚ) / q) S := by
    refine ⟨hS, fun S' hS' => ?_⟩
    have h := key S' hS'
    have h' : ((W0 G p q S' : ℤ) : ℚ) ≤ ((W0 G p q S : ℤ) : ℚ) := by exact_mod_cast h
    rw [← wt_mul G p q hq S', ← wt_mul G p q hq S] at h'
    exact le_of_mul_le_mul_right h' hq'
  have hge : ∀ S' : Finset V, IsOpt G ((p : ℚ) / q) S' → W0 G p q S ≤ W0 G p q S' := by
    intro S' hS'
    have h := mul_le_mul_of_nonneg_right (hS'.2 S hS) hq'.le
    rw [wt_mul G p q hq S, wt_mul G p q hq S'] at h
    exact_mod_cast h
  refine ⟨hopt, ?_, ?_⟩
  · intro hσ1 S' hS'
    have heq : W0 G p q S' = W0 G p q S := le_antisymm (key S' hS'.1) (hge S' hS')
    have h2 := hmax S' hS'.1
    rw [lagW_eq, lagW_eq, heq, hσ1] at h2
    have h3 : (S.card : ℤ) ≤ (S'.card : ℤ) := by nlinarith
    exact_mod_cast h3
  · intro hσ1 S' hS'
    have heq : W0 G p q S' = W0 G p q S := le_antisymm (key S' hS'.1) (hge S' hS')
    have h2 := hmax S' hS'.1
    rw [lagW_eq, lagW_eq, heq, hσ1] at h2
    have h3 : (S'.card : ℤ) ≤ (S.card : ℤ) := by nlinarith
    exact_mod_cast h3

/-! ### Slopes and interpolation -/

/-- The slope of the segment from `(|S1|, degSum S1)` to `(|S2|, degSum S2)`. -/
def slope (S1 S2 : Finset V) : ℚ :=
  ((degSum G S2 : ℚ) - (degSum G S1 : ℚ)) / ((S2.card : ℚ) - (S1.card : ℚ))

/-- The value at `τ` of the line through the two points. -/
def interp (τ : ℕ) (S1 S2 : Finset V) : ℚ :=
  (degSum G S1 : ℚ) + ((τ : ℚ) - (S1.card : ℚ)) * slope G S1 S2

theorem slope_mul {S1 S2 : Finset V} (h : S1.card < S2.card) :
    slope G S1 S2 * ((S2.card : ℚ) - (S1.card : ℚ))
      = (degSum G S2 : ℚ) - (degSum G S1 : ℚ) := by
  have h' : (S1.card : ℚ) < (S2.card : ℚ) := by exact_mod_cast h
  have hne : ((S2.card : ℚ) - (S1.card : ℚ)) ≠ 0 := ne_of_gt (sub_pos.2 h')
  unfold slope
  exact div_mul_cancel₀ _ hne

theorem slope_pos {S1 S2 : Finset V} (h : S1.card < S2.card)
    (hc : degSum G S1 < degSum G S2) : 0 < slope G S1 S2 := by
  have h' : (S1.card : ℚ) < (S2.card : ℚ) := by exact_mod_cast h
  have hc' : (degSum G S1 : ℚ) < (degSum G S2 : ℚ) := by exact_mod_cast hc
  unfold slope
  exact div_pos (sub_pos.2 hc') (sub_pos.2 h')

theorem interp_eq (τ : ℕ) {S1 S2 : Finset V} (h : S1.card < S2.card) :
    interp G τ S1 S2 = (degSum G S2 : ℚ) - ((S2.card : ℚ) - τ) * slope G S1 S2 := by
  have hs := slope_mul G h
  unfold interp
  linear_combination hs

/-- If `(S1, S2)` maximizes the interpolated value at `τ` among the pairs with
`|S1| < τ ≤ |S2|` and `degSum S1 < degSum S2`, and has the smallest slope among the
maximizers, then no independent set lies strictly above the line through the two points. -/
theorem free_of_extremal {Ss S1 S2 : Finset V} (hS : Indep G Ss) (hτ : 1 ≤ Ss.card)
    (hc : 0 < degSum G Ss)
    (hP : ∀ S : Finset V, Indep G S → S.card < Ss.card → degSum G S < degSum G Ss)
    (hi1 : Indep G S1) (hi2 : Indep G S2) (hc1 : S1.card < Ss.card)
    (hc2 : Ss.card ≤ S2.card) (hcc : degSum G S1 < degSum G S2)
    (hmaxI : ∀ T1 T2 : Finset V, Indep G T1 → Indep G T2 → T1.card < Ss.card →
      Ss.card ≤ T2.card → degSum G T1 < degSum G T2 →
      interp G Ss.card T1 T2 ≤ interp G Ss.card S1 S2)
    (hminr : ∀ T1 T2 : Finset V, Indep G T1 → Indep G T2 → T1.card < Ss.card →
      Ss.card ≤ T2.card → degSum G T1 < degSum G T2 →
      interp G Ss.card T1 T2 = interp G Ss.card S1 S2 → slope G S1 S2 ≤ slope G T1 T2) :
    ∀ S : Finset V, Indep G S →
      (degSum G S : ℚ) - slope G S1 S2 * (S.card : ℚ)
        ≤ (degSum G S1 : ℚ) - slope G S1 S2 * (S1.card : ℚ) := by
  intro S hSi
  by_contra hcon
  push Not at hcon
  have hlt : S1.card < S2.card := lt_of_lt_of_le hc1 hc2
  have hr : 0 < slope G S1 S2 := slope_pos G hlt hcc
  have hsm := slope_mul G hlt
  have hτq : (S1.card : ℚ) < (Ss.card : ℚ) := by exact_mod_cast hc1
  have hτs2 : (Ss.card : ℚ) ≤ (S2.card : ℚ) := by exact_mod_cast hc2
  rcases lt_or_ge S.card Ss.card with hSlt | hSge
  · -- the set `S` is smaller than `Ss`
    have hSc : degSum G S < degSum G Ss := hP S hSi hSlt
    have hd0 : degSum G (∅ : Finset V) = 0 := by simp [degSum]
    have h0 : interp G Ss.card (∅ : Finset V) Ss ≤ interp G Ss.card S1 S2 :=
      hmaxI ∅ Ss (indep_empty G) hS (by rw [Finset.card_empty]; omega) le_rfl
        (by rw [hd0]; exact hc)
    have hτ0 : (Ss.card : ℚ) ≠ 0 := by
      have : Ss.card ≠ 0 := by omega
      exact_mod_cast this
    have hkey : (Ss.card : ℚ) * ((degSum G Ss : ℚ) / (Ss.card : ℚ)) = (degSum G Ss : ℚ) := by
      field_simp
    have hint0 : interp G Ss.card (∅ : Finset V) Ss = (degSum G Ss : ℚ) := by
      unfold interp slope
      rw [hd0, Finset.card_empty]
      simp only [Nat.cast_zero, sub_zero, zero_add]
      exact hkey
    have hI2 := interp_eq G Ss.card hlt
    have hle : interp G Ss.card S1 S2 ≤ (degSum G S2 : ℚ) := by
      rw [hI2]
      nlinarith [mul_nonneg (sub_nonneg.2 hτs2) hr.le]
    have hc2ge : (degSum G Ss : ℚ) ≤ (degSum G S2 : ℚ) := by linarith
    have hc2ge' : degSum G Ss ≤ degSum G S2 := by exact_mod_cast hc2ge
    have hSc2 : degSum G S < degSum G S2 := by omega
    have hSlt2 : S.card < S2.card := lt_of_lt_of_le hSlt hc2
    have hmx := hmaxI S S2 hSi hi2 hSlt hc2 hSc2
    have hsl : slope G S S2 < slope G S1 S2 := by
      by_contra hge
      push Not at hge
      have hpos : 0 < (S2.card : ℚ) - (S.card : ℚ) := by
        have : (S.card : ℚ) < S2.card := by exact_mod_cast hSlt2
        linarith
      have hsm2 := slope_mul G hSlt2
      nlinarith [mul_le_mul_of_nonneg_right hge hpos.le]
    have hI3 := interp_eq G Ss.card hSlt2
    have hge' : interp G Ss.card S1 S2 ≤ interp G Ss.card S S2 := by
      rw [hI3, hI2]
      nlinarith [mul_nonneg (sub_nonneg.2 hτs2) (sub_nonneg.2 hsl.le)]
    have heq : interp G Ss.card S S2 = interp G Ss.card S1 S2 := le_antisymm hmx hge'
    have := hminr S S2 hSi hi2 hSlt hc2 hSc2 heq
    linarith
  · -- the set `S` is at least as large as `Ss`
    have hSlt1 : S1.card < S.card := lt_of_lt_of_le hc1 hSge
    have hpos : (0 : ℚ) < (S.card : ℚ) - (S1.card : ℚ) := by
      have : (S1.card : ℚ) < S.card := by exact_mod_cast hSlt1
      linarith
    have hcS : degSum G S1 < degSum G S := by
      have h1 : (degSum G S1 : ℚ) < degSum G S := by
        nlinarith [mul_pos hr hpos]
      exact_mod_cast h1
    have hsl : slope G S1 S2 < slope G S1 S := by
      have hsm1 := slope_mul G hSlt1
      by_contra hge
      push Not at hge
      nlinarith [mul_le_mul_of_nonneg_right hge hpos.le]
    have hmx := hmaxI S1 S hi1 hSi hc1 hSge hcS
    have hlt' : interp G Ss.card S1 S2 < interp G Ss.card S1 S := by
      unfold interp
      have := mul_lt_mul_of_pos_left hsl (sub_pos.2 hτq)
      linarith
    linarith

/-- Bracketing of the optimal size by two Lagrangian optima. -/
theorem bracket {Ss : Finset V} (hS : Indep G Ss) (hτ : 1 ≤ Ss.card)
    (hc : 0 < degSum G Ss)
    (hP : ∀ S : Finset V, Indep G S → S.card < Ss.card → degSum G S < degSum G Ss) :
    ∃ (S1 S2 : Finset V) (p q : ℕ), Indep G S1 ∧ Indep G S2 ∧
      S1.card < Ss.card ∧ Ss.card ≤ S2.card ∧
      1 ≤ p ∧ p ≤ Fintype.card V ∧ 1 ≤ q ∧ q ≤ degSum G Finset.univ ∧
      IsOpt G ((p : ℚ) / q) S1 ∧ IsOpt G ((p : ℚ) / q) S2 := by
  classical
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Finset V × Finset V), ∀ P, P ∈ Q ↔
      (Indep G P.1 ∧ Indep G P.2 ∧ P.1.card < Ss.card ∧ Ss.card ≤ P.2.card ∧
        degSum G P.1 < degSum G P.2) :=
    ⟨Finset.univ.filter fun P => Indep G P.1 ∧ Indep G P.2 ∧ P.1.card < Ss.card ∧
        Ss.card ≤ P.2.card ∧ degSum G P.1 < degSum G P.2, by intro P; simp⟩
  have hd0 : degSum G (∅ : Finset V) = 0 := by simp [degSum]
  have h0 : ((∅ : Finset V), Ss) ∈ Q := by
    rw [hQ]
    refine ⟨indep_empty G, hS, ?_, le_rfl, ?_⟩
    · show (∅ : Finset V).card < Ss.card
      rw [Finset.card_empty]
      omega
    · show degSum G (∅ : Finset V) < degSum G Ss
      rw [hd0]
      exact hc
  obtain ⟨P1, hP1Q, hP1max⟩ :=
    Finset.exists_max_image Q (fun P => interp G Ss.card P.1 P.2) ⟨_, h0⟩
  obtain ⟨Q0, hQ0⟩ : ∃ Q0 : Finset (Finset V × Finset V), ∀ P, P ∈ Q0 ↔
      (P ∈ Q ∧ interp G Ss.card P.1 P.2 = interp G Ss.card P1.1 P1.2) :=
    ⟨Q.filter fun P => interp G Ss.card P.1 P.2 = interp G Ss.card P1.1 P1.2,
      by intro P; simp⟩
  obtain ⟨P, hPQ0, hPmin⟩ := Finset.exists_min_image Q0 (fun P => slope G P.1 P.2)
    ⟨P1, (hQ0 P1).2 ⟨hP1Q, rfl⟩⟩
  obtain ⟨hPQ, hPI⟩ := (hQ0 P).1 hPQ0
  obtain ⟨hi1, hi2, hc1, hc2, hcc⟩ := (hQ P).1 hPQ
  have hmaxI : ∀ T1 T2 : Finset V, Indep G T1 → Indep G T2 → T1.card < Ss.card →
      Ss.card ≤ T2.card → degSum G T1 < degSum G T2 →
      interp G Ss.card T1 T2 ≤ interp G Ss.card P.1 P.2 := by
    intro T1 T2 h1 h2 h3 h4 h5
    have hmem : (T1, T2) ∈ Q := (hQ (T1, T2)).2 ⟨h1, h2, h3, h4, h5⟩
    have := hP1max (T1, T2) hmem
    rw [hPI]
    exact this
  have hminr : ∀ T1 T2 : Finset V, Indep G T1 → Indep G T2 → T1.card < Ss.card →
      Ss.card ≤ T2.card → degSum G T1 < degSum G T2 →
      interp G Ss.card T1 T2 = interp G Ss.card P.1 P.2 →
      slope G P.1 P.2 ≤ slope G T1 T2 := by
    intro T1 T2 h1 h2 h3 h4 h5 heq
    have hmem : (T1, T2) ∈ Q := (hQ (T1, T2)).2 ⟨h1, h2, h3, h4, h5⟩
    have hmem0 : (T1, T2) ∈ Q0 := (hQ0 (T1, T2)).2 ⟨hmem, heq.trans hPI⟩
    exact hPmin (T1, T2) hmem0
  have hfree := free_of_extremal G hS hτ hc hP hi1 hi2 hc1 hc2 hcc hmaxI hminr
  have hlt : P.1.card < P.2.card := lt_of_lt_of_le hc1 hc2
  have hr : 0 < slope G P.1 P.2 := slope_pos G hlt hcc
  have hsm := slope_mul G hlt
  obtain ⟨p, hpdef⟩ : ∃ p : ℕ, p = P.2.card - P.1.card := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q : ℕ, q = degSum G P.2 - degSum G P.1 := ⟨_, rfl⟩
  have hp : (p : ℚ) = (P.2.card : ℚ) - P.1.card := by rw [hpdef, Nat.cast_sub hlt.le]
  have hq : (q : ℚ) = (degSum G P.2 : ℚ) - degSum G P.1 := by rw [hqdef, Nat.cast_sub hcc.le]
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  have hpn : p ≤ Fintype.card V := by
    have := Finset.card_le_univ P.2
    omega
  have hqn : q ≤ degSum G Finset.univ := by
    have : degSum G P.2 ≤ degSum G Finset.univ := by
      unfold degSum
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have hpq : (p : ℚ) / q * slope G P.1 P.2 = 1 := by
    have h1' : (degSum G P.1 : ℚ) < degSum G P.2 := by exact_mod_cast hcc
    have h2' : (P.1.card : ℚ) < P.2.card := by exact_mod_cast hlt
    have h1 : (degSum G P.2 : ℚ) - degSum G P.1 ≠ 0 := ne_of_gt (sub_pos.2 h1')
    have h2 : (P.2.card : ℚ) - P.1.card ≠ 0 := ne_of_gt (sub_pos.2 h2')
    rw [hp, hq]
    unfold slope
    field_simp
  have hμpos : (0 : ℚ) < (p : ℚ) / q :=
    div_pos (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast (show 0 < q by omega))
  have hwt : ∀ S : Finset V, wt G ((p : ℚ) / q) S
      = (p : ℚ) / q * ((degSum G S : ℚ) - slope G P.1 P.2 * (S.card : ℚ)) := by
    intro S
    unfold wt
    linear_combination (S.card : ℚ) * hpq
  have hline : (degSum G P.2 : ℚ) - slope G P.1 P.2 * (P.2.card : ℚ)
      = (degSum G P.1 : ℚ) - slope G P.1 P.2 * (P.1.card : ℚ) := by
    linarith
  refine ⟨P.1, P.2, p, q, hi1, hi2, hc1, hc2, hp1, hpn, hq1, hqn, ?_, ?_⟩
  · refine ⟨hi1, fun S hS => ?_⟩
    rw [hwt S, hwt P.1]
    exact mul_le_mul_of_nonneg_left (hfree S hS) hμpos.le
  · refine ⟨hi2, fun S hS => ?_⟩
    rw [hwt S, hwt P.2, hline]
    exact mul_le_mul_of_nonneg_left (hfree S hS) hμpos.le

/-! ### The candidate sets and the correctness of the algorithm -/

/-- The parameters `μ = p/q` with `1 ≤ p ≤ n` and `1 ≤ q ≤ degSum univ = 2m`. -/
def muSet : Set ℚ :=
  {μ | ∃ p q : ℕ, 1 ≤ p ∧ p ≤ Fintype.card V ∧ 1 ≤ q ∧ q ≤ degSum G Finset.univ ∧
    μ = (p : ℚ) / q}

/-- The candidate sets for the budget `t`, given a minimum-size maximizer `A μ` and a
maximum-size maximizer `B μ` of `wt μ` for each `μ`: the empty set, the sets `A μ` of size at
most `t`, and, for each size `j ≤ t`, a `j`-subset of `B μ` of largest degree sum. -/
def Candidates (t : ℕ) (A B : ℚ → Finset V) : Set (Finset V) :=
  {S | S = ∅} ∪ {S | ∃ μ ∈ muSet G, S = A μ ∧ (A μ).card ≤ t} ∪
    {S | ∃ μ ∈ muSet G, S ⊆ B μ ∧ S.card ≤ t ∧
      ∀ T : Finset V, T ⊆ B μ → T.card = S.card → degSum G T ≤ degSum G S}

/-- Correctness of the candidate enumeration: for every independent `Ss` with at most `t`
vertices some candidate is independent, has at most `t` vertices and at least half the cut. -/
theorem algorithm_correct (t : ℕ) (A B : ℚ → Finset V)
    (hA : ∀ μ ∈ muSet G, IsMinOpt G μ (A μ)) (hB : ∀ μ ∈ muSet G, IsMaxOpt G μ (B μ))
    {Ss : Finset V} (hS : Indep G Ss) (hSt : Ss.card ≤ t) :
    ∃ S ∈ Candidates G t A B, Indep G S ∧ S.card ≤ t ∧
      cutSize G Ss ≤ 2 * cutSize G S := by
  classical
  have hex : ∃ n, ∃ S : Finset V,
      Indep G S ∧ S.card ≤ t ∧ degSum G Ss ≤ degSum G S ∧ S.card = n :=
    ⟨Ss.card, Ss, hS, hSt, le_rfl, rfl⟩
  obtain ⟨S0, hS0i, hS0t, hS0c, hS0n⟩ := Nat.find_spec hex
  have hmin : ∀ S : Finset V, Indep G S → S.card ≤ t → degSum G Ss ≤ degSum G S →
      S0.card ≤ S.card := by
    intro S hSi hSt' hSc
    rw [hS0n]
    exact Nat.find_min' hex ⟨S, hSi, hSt', hSc, rfl⟩
  have hP : ∀ S : Finset V, Indep G S → S.card < S0.card → degSum G S < degSum G S0 := by
    intro S hSi hlt
    by_contra hge
    push Not at hge
    have := hmin S hSi (by omega) (le_trans hS0c hge)
    omega
  have hcutSs : cutSize G Ss = degSum G Ss := cutSize_eq_degSum G hS
  have hcutS0 : cutSize G S0 = degSum G S0 := cutSize_eq_degSum G hS0i
  by_cases hz : degSum G S0 = 0
  · refine ⟨∅, ?_, indep_empty G, by simp, ?_⟩
    · unfold Candidates
      refine Set.mem_union_left _ (Set.mem_union_left _ ?_)
      show (∅ : Finset V) = ∅
      rfl
    · omega
  have hcard1 : 1 ≤ S0.card := by
    by_contra h0
    have h00 : S0 = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hz
    rw [h00]
    simp [degSum]
  have hcpos : 0 < degSum G S0 := Nat.pos_of_ne_zero hz
  obtain ⟨S1, S2, p, q, hi1, hi2, hc1, hc2, hp1, hpn, hq1, hqn, ho1, ho2⟩ :=
    bracket G hS0i hcard1 hcpos hP
  have hμ : ((p : ℚ) / q) ∈ muSet G := ⟨p, q, hp1, hpn, hq1, hqn, rfl⟩
  have hAm := hA _ hμ
  have hBm := hB _ hμ
  have hAle : (A ((p : ℚ) / q)).card < S0.card := lt_of_le_of_lt (hAm.2 S1 ho1) hc1
  have hBge : S0.card ≤ (B ((p : ℚ) / q)).card := le_trans hc2 (hBm.2 S2 ho2)
  have hμpos : (0 : ℚ) < (p : ℚ) / q :=
    div_pos (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast (show 0 < q by omega))
  obtain ⟨S, hSi, hSc, hSk, hSor⟩ := lagrangian_half G ((p : ℚ) / q) hμpos hAm.1.1 hBm.1.1
    hS0i (fun S hS => hAm.1.2 S hS) (fun S hS => hBm.1.2 S hS) hAle.le hBge
  refine ⟨S, ?_, hSi, le_trans hSc hS0t, ?_⟩
  · unfold Candidates
    rcases hSor with h | ⟨hsub, hscard, hmaxd⟩
    · refine Set.mem_union_left _ (Set.mem_union_right _ ?_)
      show ∃ μ ∈ muSet G, S = A μ ∧ (A μ).card ≤ t
      exact ⟨(p : ℚ) / q, hμ, h, le_trans hAle.le hS0t⟩
    · refine Set.mem_union_right _ ?_
      show ∃ μ ∈ muSet G, S ⊆ B μ ∧ S.card ≤ t ∧
        ∀ T : Finset V, T ⊆ B μ → T.card = S.card → degSum G T ≤ degSum G S
      exact ⟨(p : ℚ) / q, hμ, hsub, le_trans hSc hS0t,
        fun T h1 h2 => hmaxd T h1 (h2.trans hscard)⟩
  · omega

/-- Minimum-size formulation: if an independent set of `τ` vertices has cut at least `k`,
then for some `t ≤ τ` a candidate for the budget `t` has at most `t` vertices and `2 · cut ≥ k`.
Hence the least such `t` is at most `τ`. -/
theorem minsize_correct (k : ℕ) (A B : ℚ → Finset V)
    (hA : ∀ μ ∈ muSet G, IsMinOpt G μ (A μ)) (hB : ∀ μ ∈ muSet G, IsMaxOpt G μ (B μ))
    {Ss : Finset V} (hS : Indep G Ss) (hk : k ≤ cutSize G Ss) :
    ∃ t ≤ Ss.card, ∃ S ∈ Candidates G t A B, S.card ≤ t ∧ k ≤ 2 * cutSize G S := by
  obtain ⟨S, hSc, _, hSt, hSk⟩ := algorithm_correct G Ss.card A B hA hB hS le_rfl
  exact ⟨Ss.card, le_rfl, S, hSc, hSt, le_trans hk hSk⟩

end PNP.BipartiteCover
