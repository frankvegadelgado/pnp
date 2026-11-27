module

public import PNP

public section

namespace PNP.Public

def hornValue (m selected internal : ℕ) : ℕ :=
  PNP.IndependentSet.hornValue m selected internal

def decodedRatio (q rho : ℚ) : ℚ :=
  PNP.IndependentSet.decodedRatio q rho

def requiredRatio (q tau : ℚ) : ℚ :=
  PNP.IndependentSet.requiredRatio q tau

theorem hornValue_le_padding_add_repaired (m selected internal repaired : ℕ)
    (hinternal : internal ≤ m)
    (hrepair : selected ≤ repaired + internal) :
    hornValue m selected internal ≤ m + repaired :=
  PNP.IndependentSet.hornValue_le_padding_add_repaired
    m selected internal repaired hinternal hrepair

theorem decodedRatio_gt_iff (q rho tau : ℚ) (hq : 0 ≤ q) :
    tau < decodedRatio q rho ↔ requiredRatio q tau < rho :=
  PNP.IndependentSet.decodedRatio_gt_iff q rho tau hq

theorem cubic_required_eq (tau : ℚ) :
    requiredRatio 6 tau = 1 - (1 - tau) / 7 :=
  PNP.IndependentSet.cubic_required_eq tau

theorem cubic_ratio_27_28 (m alpha found : ℕ)
    (hpadding : 3 * alpha ≤ m)
    (hmis : 6 * alpha ≤ 7 * found) :
    27 * (m + alpha) ≤ 28 * (m + found) :=
  PNP.IndependentSet.cubic_ratio_27_28 m alpha found hpadding hmis

theorem ratio_27_28_above_horn_threshold :
    (94615981 : ℚ) / 100000000 < 27 / 28 :=
  PNP.IndependentSet.ratio_27_28_above_horn_threshold

def liftRatio (c rho : ℚ) : ℚ :=
  PNP.BoundedDegree.liftRatio c rho

theorem regular_lift_nat (c a b m alpha found : ℕ)
    (hab : a ≤ b)
    (hpadding : c * alpha ≤ m)
    (hmis : a * alpha ≤ b * found) :
    (b * c + a) * (m + alpha) ≤ b * (c + 1) * (m + found) :=
  PNP.BoundedDegree.regular_lift_nat c a b m alpha found hab hpadding hmis

theorem lift_ratio_general (c rho m alpha found : ℚ)
    (hc : 0 ≤ c) (hrho : rho ≤ 1)
    (hpadding : c * alpha ≤ m) (hfound : rho * alpha ≤ found) :
    liftRatio c rho * (m + alpha) ≤ m + found :=
  PNP.BoundedDegree.lift_ratio_general c rho m alpha found hc hrho hpadding hfound

theorem liftRatio_bf (d : ℚ) (hd : 0 ≤ d) :
    liftRatio d (5 / (d + 3)) = (d ^ 2 + 3 * d + 5) / ((d + 1) * (d + 3)) :=
  PNP.BoundedDegree.liftRatio_bf d hd

theorem one_sub_liftRatio_bf (d : ℚ) (hd : 0 ≤ d) :
    1 - liftRatio d (5 / (d + 3)) = (d - 2) / ((d + 1) * (d + 3)) :=
  PNP.BoundedDegree.one_sub_liftRatio_bf d hd

theorem liftRatio_cubic : liftRatio 3 (6 / 7) = 27 / 28 :=
  PNP.BoundedDegree.liftRatio_cubic

theorem bf_endpoint_above_horn_threshold (d : ℚ) (hd : 11 ≤ d) :
    (94615981 : ℚ) / 100000000 < liftRatio d (5 / (d + 3)) :=
  PNP.BoundedDegree.bf_endpoint_above_horn_threshold d hd

theorem requiredRatio_mono (q q' tau : ℚ) (hq : 0 ≤ q) (hqq : q ≤ q')
    (htau : tau ≤ 1) :
    requiredRatio q tau ≤ requiredRatio q' tau :=
  PNP.BoundedDegree.requiredRatio_mono q q' tau hq hqq htau

theorem bounded_degree_required_eq (D tau : ℚ) (hD : 0 ≤ D) :
    requiredRatio (D * (D + 1) / 2) tau = 1 - 2 * (1 - tau) / (D * (D + 1) + 2) :=
  PNP.BoundedDegree.bounded_degree_required_eq D tau hD

theorem bounded_degree_decoded (D q rho tau : ℚ) (hD' : 0 ≤ D) (hq : 0 ≤ q)
    (hqD : q ≤ D * (D + 1) / 2) (htau : tau ≤ 1)
    (hrho : 1 - 2 * (1 - tau) / (D * (D + 1) + 2) < rho) :
    tau < decodedRatio q rho :=
  PNP.BoundedDegree.bounded_degree_decoded D q rho tau hD' hq hqD htau hrho

theorem caro_wei_padding_bound (d n m alpha : ℕ)
    (hedges : 2 * m ≤ d * n)
    (hcaro : n ≤ (d + 1) * alpha) :
    2 * m ≤ d * (d + 1) * alpha := by
  exact PNP.IndependentSet.caro_wei_padding_bound d n m alpha hedges hcaro

theorem bf_endpoint_ge (d : ℕ) (hd : 3 ≤ d) :
    (59 : ℚ) / 63 ≤ liftRatio d (5 / (d + 3)) := by
  exact PNP.BoundedDegree.bf_endpoint_ge d hd

theorem bf_endpoint_eq_iff (d : ℕ) (hd : 3 ≤ d) :
    liftRatio d (5 / (d + 3)) = 59 / 63 ↔ d = 6 := by
  exact PNP.BoundedDegree.bf_endpoint_eq_iff d hd

section GraphSemantics

variable {V : Type*} [Fintype V] [DecidableEq V]

def unitClause (v : V) : Finset (V × Bool) := PNP.GraphHorn.unitClause v

def edgeClause : Sym2 V → Finset (V × Bool) := PNP.GraphHorn.edgeClause

def Sat (x : V → Bool) (c : Finset (V × Bool)) : Prop := PNP.GraphHorn.Sat x c

instance (x : V → Bool) (c : Finset (V × Bool)) : Decidable (Sat x c) :=
  inferInstanceAs (Decidable (PNP.GraphHorn.Sat x c))

def bothIn (S : Finset V) : Sym2 V → Bool := PNP.GraphHorn.bothIn S

def pos (c : Finset (V × Bool)) : ℕ := PNP.GraphHorn.pos c

def flipClause (c : Finset (V × Bool)) : Finset (V × Bool) := PNP.GraphHorn.flipClause c

def Occurs (v : V) (c : Finset (V × Bool)) : Prop := PNP.GraphHorn.Occurs v c

instance (v : V) (c : Finset (V × Bool)) : Decidable (Occurs v c) :=
  inferInstanceAs (Decidable (PNP.GraphHorn.Occurs v c))

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def sel (x : V → Bool) : Finset V := PNP.GraphHorn.sel x

def val (x : V → Bool) : ℕ := PNP.GraphHorn.val G x

def internal (S : Finset V) : Finset (Sym2 V) := PNP.GraphHorn.internal G S

def occurrences (v : V) : ℕ := PNP.GraphHorn.occurrences G v

def indicator (S : Finset V) : V → Bool := PNP.GraphTransfer.indicator S

def IsAlpha (a : ℕ) : Prop := PNP.GraphTransfer.IsAlpha G a

theorem val_eq (x : V → Bool) :
    val G x = (sel x).card + (G.edgeFinset.card - (internal G (sel x)).card) := by
  exact PNP.GraphHorn.val_eq G x

theorem unit_horn (v : V) : pos (unitClause v) ≤ 1 := by
  exact PNP.GraphHorn.unit_horn v

theorem edge_horn (e : Sym2 V) : pos (edgeClause e) = 0 := by
  exact PNP.GraphHorn.edge_horn e

theorem sat_flip (x : V → Bool) (c : Finset (V × Bool)) :
    Sat (fun v => !x v) (flipClause c) ↔ Sat x c := by
  exact PNP.GraphHorn.sat_flip x c

theorem occurrences_eq (v : V) : occurrences G v = G.degree v + 1 := by
  exact PNP.GraphHorn.occurrences_eq G v

theorem exists_repair (S : Finset V) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ S.card ≤ I.card + (internal G S).card := by
  exact PNP.GraphTransfer.exists_repair G S

theorem optimum_identity {a : ℕ} (ha : IsAlpha G a) :
    (∃ x, val G x = G.edgeFinset.card + a) ∧ ∀ x, val G x ≤ G.edgeFinset.card + a := by
  exact PNP.GraphTransfer.optimum_identity G ha

theorem decode {a : ℕ} (ha : IsAlpha G a) (hpos : 0 < a) (x : V → Bool) (rho : ℚ)
    (hA : rho * ((G.edgeFinset.card : ℚ) + a) ≤ val G x) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      decodedRatio ((G.edgeFinset.card : ℚ) / a) rho * a ≤ I.card := by
  exact PNP.GraphTransfer.decode G ha hpos x rho hA

theorem padding_alpha {δ a : ℕ} (hδ : ∀ v, δ ≤ G.degree v) (ha : IsAlpha G a) :
    δ * a ≤ G.edgeFinset.card := by
  exact PNP.GraphTransfer.padding_alpha G hδ ha

theorem cubic_graph {a : ℕ} (h3 : G.IsRegularOfDegree 3) (ha : IsAlpha G a)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (hmis : 6 * a ≤ 7 * I.card) :
    27 * (G.edgeFinset.card + a) ≤ 28 * val G (indicator I) := by
  exact PNP.GraphTransfer.cubic_graph G h3 ha hI hmis

theorem caro_wei_max_degree {a Δ : ℕ} (ha : IsAlpha G a) (hΔ : ∀ v, G.degree v ≤ Δ) :
    Fintype.card V ≤ (Δ + 1) * a := by
  exact PNP.GraphTransfer.caro_wei_max_degree G ha hΔ

theorem padding_max_degree {a Δ : ℕ} (ha : IsAlpha G a) (hΔ : ∀ v, G.degree v ≤ Δ) :
    2 * G.edgeFinset.card ≤ Δ * (Δ + 1) * a := by
  exact PNP.GraphTransfer.padding_max_degree G ha hΔ

theorem decode_max_degree {a Δ : ℕ} (ha : IsAlpha G a) (hpos : 0 < a)
    (hΔ : ∀ v, G.degree v ≤ Δ) (x : V → Bool) (tau rho : ℚ) (htau : tau ≤ 1)
    (hrho : 1 - 2 * (1 - tau) / ((Δ : ℚ) * (Δ + 1) + 2) < rho)
    (hA : rho * ((G.edgeFinset.card : ℚ) + a) ≤ val G x) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ tau * a < I.card := by
  exact PNP.GraphTransfer.decode_max_degree G ha hpos hΔ x tau rho htau hrho hA

end GraphSemantics

end PNP.Public
