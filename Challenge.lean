module

public import Mathlib

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.Public

def hornValue (m selected internal : ℕ) : ℕ :=
  selected + (m - internal)

def decodedRatio (q rho : ℚ) : ℚ :=
  rho - q * (1 - rho)

def requiredRatio (q tau : ℚ) : ℚ :=
  1 - (1 - tau) / (q + 1)

theorem hornValue_le_padding_add_repaired (m selected internal repaired : ℕ)
    (hinternal : internal ≤ m)
    (hrepair : selected ≤ repaired + internal) :
    hornValue m selected internal ≤ m + repaired := by
  unfold hornValue
  omega

theorem decodedRatio_gt_iff (q rho tau : ℚ) (hq : 0 ≤ q) :
    tau < decodedRatio q rho ↔ requiredRatio q tau < rho := by
  unfold decodedRatio requiredRatio
  have hden : (0 : ℚ) < q + 1 := by linarith
  constructor
  · intro h
    have hreq : 1 - rho < (1 - tau) / (q + 1) := by
      rw [lt_div_iff₀ hden]
      nlinarith
    linarith
  · intro h
    have hreq : 1 - rho < (1 - tau) / (q + 1) := by
      linarith
    rw [lt_div_iff₀ hden] at hreq
    nlinarith

theorem cubic_required_eq (tau : ℚ) :
    requiredRatio 6 tau = 1 - (1 - tau) / 7 := by
  norm_num [requiredRatio]

theorem cubic_ratio_27_28 (m alpha found : ℕ)
    (hpadding : 3 * alpha ≤ m)
    (hmis : 6 * alpha ≤ 7 * found) :
    27 * (m + alpha) ≤ 28 * (m + found) := by
  omega

theorem ratio_27_28_above_horn_threshold :
    (94615981 : ℚ) / 100000000 < 27 / 28 := by
  norm_num

def liftRatio (c rho : ℚ) : ℚ :=
  (c + rho) / (c + 1)

theorem regular_lift_nat (c a b m alpha found : ℕ)
    (hab : a ≤ b)
    (hpadding : c * alpha ≤ m)
    (hmis : a * alpha ≤ b * found) :
    (b * c + a) * (m + alpha) ≤ b * (c + 1) * (m + found) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hpadding
  nlinarith [Nat.mul_le_mul_left (c + 1) hmis, Nat.zero_le (k * t)]

theorem lift_ratio_general (c rho m alpha found : ℚ)
    (hc : 0 ≤ c) (hrho : rho ≤ 1)
    (hpadding : c * alpha ≤ m) (hfound : rho * alpha ≤ found) :
    liftRatio c rho * (m + alpha) ≤ m + found := by
  unfold liftRatio
  have hden : (0 : ℚ) < c + 1 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  nlinarith [mul_le_mul_of_nonneg_left hpadding (sub_nonneg.mpr hrho),
    mul_le_mul_of_nonneg_left hfound hden.le]

theorem liftRatio_bf (d : ℚ) (hd : 0 ≤ d) :
    liftRatio d (5 / (d + 3)) = (d ^ 2 + 3 * d + 5) / ((d + 1) * (d + 3)) := by
  unfold liftRatio
  have h1 : d + 1 ≠ 0 := by linarith
  have h3 : d + 3 ≠ 0 := by linarith
  field_simp

theorem one_sub_liftRatio_bf (d : ℚ) (hd : 0 ≤ d) :
    1 - liftRatio d (5 / (d + 3)) = (d - 2) / ((d + 1) * (d + 3)) := by
  rw [liftRatio_bf d hd]
  have h1 : d + 1 ≠ 0 := by linarith
  have h3 : d + 3 ≠ 0 := by linarith
  field_simp
  ring

theorem liftRatio_cubic : liftRatio 3 (6 / 7) = 27 / 28 := by
  norm_num [liftRatio]

theorem bf_endpoint_above_horn_threshold (d : ℚ) (hd : 11 ≤ d) :
    (94615981 : ℚ) / 100000000 < liftRatio d (5 / (d + 3)) := by
  have hd0 : 0 ≤ d := by linarith
  rw [liftRatio_bf d hd0]
  have h1 : 0 < (d + 1) * (d + 3) := by positivity
  rw [div_lt_div_iff₀ (by norm_num) h1]
  nlinarith

theorem requiredRatio_mono (q q' tau : ℚ) (hq : 0 ≤ q) (hqq : q ≤ q')
    (htau : tau ≤ 1) :
    requiredRatio q tau ≤ requiredRatio q' tau := by
  unfold requiredRatio
  have h : (1 - tau) / (q' + 1) ≤ (1 - tau) / (q + 1) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  linarith

theorem bounded_degree_required_eq (D tau : ℚ) (hD : 0 ≤ D) :
    requiredRatio (D * (D + 1) / 2) tau = 1 - 2 * (1 - tau) / (D * (D + 1) + 2) := by
  unfold requiredRatio
  have h : D * (D + 1) + 2 ≠ 0 := by positivity
  field_simp

theorem bounded_degree_decoded (D q rho tau : ℚ) (hD' : 0 ≤ D) (hq : 0 ≤ q)
    (hqD : q ≤ D * (D + 1) / 2) (htau : tau ≤ 1)
    (hrho : 1 - 2 * (1 - tau) / (D * (D + 1) + 2) < rho) :
    tau < decodedRatio q rho := by
  rw [decodedRatio_gt_iff q rho tau hq]
  have := requiredRatio_mono q (D * (D + 1) / 2) tau hq hqD htau
  rw [bounded_degree_required_eq D tau hD'] at this
  linarith

theorem caro_wei_padding_bound (d n m alpha : ℕ)
    (hedges : 2 * m ≤ d * n)
    (hcaro : n ≤ (d + 1) * alpha) :
    2 * m ≤ d * (d + 1) * alpha := by
  calc
    2 * m ≤ d * n := hedges
    _ ≤ d * ((d + 1) * alpha) := Nat.mul_le_mul_left d hcaro
    _ = d * (d + 1) * alpha := by simp [Nat.mul_assoc]

theorem bf_endpoint_ge (d : ℕ) (hd : 3 ≤ d) :
    (59 : ℚ) / 63 ≤ liftRatio d (5 / (d + 3)) := by
  have hd0 : (0 : ℚ) ≤ d := by positivity
  rw [liftRatio_bf d hd0]
  have h1 : (0 : ℚ) < (d + 1) * (d + 3) := by positivity
  rw [div_le_div_iff₀ (by norm_num) h1]
  have hprod : (0 : ℚ) ≤ ((d : ℚ) - 6) * (4 * d - 23) := by
    rcases le_or_gt d 5 with h | h
    · have h' : (d : ℚ) ≤ 5 := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h' : (6 : ℚ) ≤ d := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem bf_endpoint_eq_iff (d : ℕ) (hd : 3 ≤ d) :
    liftRatio d (5 / (d + 3)) = 59 / 63 ↔ d = 6 := by
  have hd0 : (0 : ℚ) ≤ d := by positivity
  constructor
  · intro h
    rw [liftRatio_bf d hd0] at h
    have h1 : ((d : ℚ) + 1) * (d + 3) ≠ 0 := by positivity
    rw [div_eq_div_iff h1 (by norm_num)] at h
    have hprod : ((d : ℚ) - 6) * (4 * d - 23) = 0 := by nlinarith
    rcases mul_eq_zero.mp hprod with h6 | h23
    · exact_mod_cast (by linarith : (d : ℚ) = 6)
    · have : (4 * d : ℚ) = 23 := by linarith
      have h' : 4 * d = 23 := by exact_mod_cast this
      omega
  · rintro rfl
    norm_num [liftRatio]

section GraphHorn

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

def unitClause (v : V) : Finset (V × Bool) := {(v, true)}

def edgeClause : Sym2 V → Finset (V × Bool) :=
  Sym2.lift ⟨fun u v => ({(u, false), (v, false)} : Finset (V × Bool)),
    fun u v => Finset.pair_comm _ _⟩

def Sat (x : V → Bool) (c : Finset (V × Bool)) : Prop := ∃ l ∈ c, x l.1 = l.2

instance (x : V → Bool) (c : Finset (V × Bool)) : Decidable (Sat x c) :=
  inferInstanceAs (Decidable (∃ l ∈ c, x l.1 = l.2))

def bothIn (S : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => decide (u ∈ S ∧ v ∈ S), fun u v => by
    simp [and_comm]⟩

theorem bothIn_mk (S : Finset V) (u v : V) : bothIn S s(u, v) = decide (u ∈ S ∧ v ∈ S) := rfl

theorem unit_sat_iff (x : V → Bool) (v : V) : Sat x (unitClause v) ↔ x v = true := by
  simp [Sat, unitClause]

theorem edge_sat_iff (S : Finset V) (x : V → Bool) (hx : ∀ v, x v = true ↔ v ∈ S)
    (e : Sym2 V) : Sat x (edgeClause e) ↔ bothIn S e = false := by
  induction e using Sym2.ind with
  | h u v =>
    simp only [Sat, edgeClause, Sym2.lift_mk, bothIn_mk, decide_eq_false_iff_not]
    simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
    rw [← hx u, ← hx v]
    cases x u <;> cases x v <;> simp

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def sel (x : V → Bool) : Finset V := univ.filter fun v => x v = true

def val (x : V → Bool) : ℕ :=
  (univ.filter fun v => Sat x (unitClause v)).card +
    (G.edgeFinset.filter fun e => Sat x (edgeClause e)).card

def internal (S : Finset V) : Finset (Sym2 V) := G.edgeFinset.filter fun e => bothIn S e = true

theorem val_eq (x : V → Bool) :
    val G x = (sel x).card + (G.edgeFinset.card - (internal G (sel x)).card) := by
  have hx : ∀ v, x v = true ↔ v ∈ sel x := fun v => by simp [sel]
  have h1 : (univ.filter fun v => Sat x (unitClause v)) = sel x := by
    ext v; simp [unit_sat_iff, sel]
  have h2 : (G.edgeFinset.filter fun e => Sat x (edgeClause e)) =
      G.edgeFinset.filter fun e => ¬ (bothIn (sel x) e = true) := by
    apply Finset.filter_congr
    intro e _
    rw [edge_sat_iff (sel x) x hx]; simp
  have h3 := Finset.card_filter_add_card_filter_not (s := G.edgeFinset)
    (fun e => bothIn (sel x) e = true)
  unfold val internal
  rw [h1, h2]
  omega

theorem internal_card_le (S : Finset V) : (internal G S).card ≤ G.edgeFinset.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

def pos (c : Finset (V × Bool)) : ℕ := (c.filter fun l => l.2 = true).card

def neg (c : Finset (V × Bool)) : ℕ := (c.filter fun l => l.2 = false).card

def flipClause (c : Finset (V × Bool)) : Finset (V × Bool) := c.image fun l => (l.1, !l.2)

theorem unit_horn (v : V) : pos (unitClause v) ≤ 1 := by
  unfold pos
  calc _ ≤ (unitClause v).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = 1 := by simp [unitClause]

theorem edge_horn (e : Sym2 V) : pos (edgeClause e) = 0 := by
  induction e using Sym2.ind with
  | h u v => simp [pos, edgeClause]

theorem edge_card_le (e : Sym2 V) : (edgeClause e).card ≤ 2 := by
  induction e using Sym2.ind with
  | h u v => simpa [edgeClause] using Finset.card_le_two

theorem unit_card (v : V) : (unitClause v).card = 1 := by simp [unitClause]

theorem sat_flip (x : V → Bool) (c : Finset (V × Bool)) :
    Sat (fun v => !x v) (flipClause c) ↔ Sat x c := by
  unfold Sat flipClause
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hl
    exact ⟨l', hl', by simpa using h⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨(l.1, !l.2), Finset.mem_image.mpr ⟨l, hl, rfl⟩, by simpa using h⟩

theorem unit_flip_dualHorn (v : V) : neg (flipClause (unitClause v)) ≤ 1 := by
  unfold neg
  calc _ ≤ (flipClause (unitClause v)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ 1 := by simp [flipClause, unitClause]

theorem edge_flip_dualHorn (e : Sym2 V) : neg (flipClause (edgeClause e)) = 0 := by
  induction e using Sym2.ind with
  | h u v => simp [neg, flipClause, edgeClause, Finset.image_insert]

def Occurs (v : V) (c : Finset (V × Bool)) : Prop := ∃ l ∈ c, l.1 = v

instance (v : V) (c : Finset (V × Bool)) : Decidable (Occurs v c) :=
  inferInstanceAs (Decidable (∃ l ∈ c, l.1 = v))

def occurrences (v : V) : ℕ :=
  (univ.filter fun w => Occurs v (unitClause w)).card +
    (G.edgeFinset.filter fun e => Occurs v (edgeClause e)).card

theorem occurs_edge_iff (v : V) (e : Sym2 V) : Occurs v (edgeClause e) ↔ v ∈ e := by
  induction e using Sym2.ind with
  | h a b =>
    simp only [Occurs, edgeClause, Sym2.lift_mk, Sym2.mem_iff]
    simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
    tauto

theorem occurrences_eq (v : V) : occurrences G v = G.degree v + 1 := by
  have h1 : (univ.filter fun w => Occurs v (unitClause w)) = {v} := by
    ext w; simp [Occurs, unitClause, eq_comm]
  have h2 : (G.edgeFinset.filter fun e => Occurs v (edgeClause e)) = G.incidenceFinset v := by
    rw [incidenceFinset_eq_filter]
    exact Finset.filter_congr fun e _ => occurs_edge_iff v e
  unfold occurrences
  rw [h1, h2, card_incidenceFinset_eq_degree]
  simp; omega

end GraphHorn

section GraphTransfer

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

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

theorem val_indicator {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    val G (indicator I) = G.edgeFinset.card + I.card := by
  rw [val_eq, sel_indicator, internal_eq_empty G hI]
  simp; omega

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

theorem cubic_graph {a : ℕ} (h3 : G.IsRegularOfDegree 3) (ha : IsAlpha G a)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (hmis : 6 * a ≤ 7 * I.card) :
    27 * (G.edgeFinset.card + a) ≤ 28 * val G (indicator I) := by
  have hpad := padding_alpha (δ := 3) G (fun v => (h3 v).ge) ha
  rw [val_indicator G hI]
  exact cubic_ratio_27_28 _ _ _ hpad hmis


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

theorem padding_max_degree {a Δ : ℕ} (ha : IsAlpha G a) (hΔ : ∀ v, G.degree v ≤ Δ) :
    2 * G.edgeFinset.card ≤ Δ * (Δ + 1) * a := by
  have hm : 2 * G.edgeFinset.card ≤ Δ * Fintype.card V := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc ∑ v : V, G.degree v ≤ ∑ _v : V, Δ := Finset.sum_le_sum fun v _ => hΔ v
      _ = Δ * Fintype.card V := by simp [mul_comm]
  exact caro_wei_padding_bound Δ _ _ a hm (caro_wei_max_degree G ha hΔ)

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

end GraphTransfer

end PNP.Public
