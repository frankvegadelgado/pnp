import Mathlib

import PNP

import MissionDefs.Complexity

import MissionDefs.Instances

import MissionDefs.Hypotheses



open PNP.Gadget PNP.Semantics

open PNPMission



theorem PNPMission.nae_gadget_value : ∀ x y z sa sb sc : Bool,
    (∀ a b c : Bool,
      ((a ^^ sa) || (x ^^ y)).toNat + ((b ^^ sb) || (y ^^ z)).toNat +
        ((c ^^ sc) || (z ^^ x)).toNat +
        ((!(c ^^ sc)) || ((a ^^ sa) ^^ (b ^^ sb))).toNat ≤ (if x = y ∧ y = z then 3 else 4)) ∧
    ∃ a b c : Bool,
      ((a ^^ sa) || (x ^^ y)).toNat + ((b ^^ sb) || (y ^^ z)).toNat +
        ((c ^^ sc) || (z ^^ x)).toNat +
        ((!(c ^^ sc)) || ((a ^^ sa) ^^ (b ^^ sb))).toNat = (if x = y ∧ y = z then 3 else 4) := by sorry

theorem PNPMission.xi_distinct {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (hΦ : ∀ i, Distinct (Φ i)) :
    ∀ i, ∀ cl ∈ xiBlock Φ sg i, Distinct cl := by sorry

theorem PNPMission.distinct_polarity_free {V : Type*} (x y z : V) (s₁ s₂ s₃ t₁ t₂ t₃ : Bool) :
    Distinct ((x, s₁), (y, s₂), (z, s₃)) ↔ Distinct ((x, t₁), (y, t₂), (z, t₃)) := by sorry

theorem PNPMission.xiVal_le {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (τ : Target V m → Bool) :
    xiVal Φ sg τ ≤ 3 * m + naeVal Φ (restrict τ) := by sorry

theorem PNPMission.exists_extension {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (σ : V → Bool) :
    ∃ τ : Target V m → Bool, restrict τ = σ ∧ xiVal Φ sg τ = 3 * m + naeVal Φ σ := by sorry

theorem PNPMission.opt_identity {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) {o : ℕ} (ho : NaeOpt Φ o) : XiOpt Φ sg (3 * m + o) := by sorry

theorem PNPMission.ratio_on_image {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (ρ : ℚ) (hρ : 908 / 1000 ≤ ρ) (σ : V → Bool) (o O : ℕ)
    (ho : NaeOpt Φ o) (hO : XiOpt Φ sg O) (hσ : ρ * (o : ℚ) ≤ (naeVal Φ σ : ℚ)) :
    ∃ τ : Target V m → Bool, restrict τ = σ ∧
      (977 / 1000 : ℚ) * (O : ℚ) ≤ (xiVal Φ sg τ : ℚ) := by sorry

theorem PNPMission.hastad_gap_decides (ε r : ℚ) (_hε0 : 0 < ε) (hε : ε < 227 / 1977)
    (hr : 977 / 1000 ≤ r) : 3 / 4 + ε < r * (1 - ε) := by sorry

theorem PNPMission.bhpz_algorithm :
    ∃ (ρ : ℚ) (A : List Bool → List Bool), 908 / 1000 ≤ ρ ∧ PolyTimeComputable A ∧
      ∀ (m : ℕ) (Φ : Fin m → Clause ℕ), (∀ i, Distinct (Φ i)) →
        ∀ o : ℕ, NaeOpt Φ o →
          ρ * (o : ℚ) ≤ (naeVal Φ (bitsToAssignment (A (instanceBits (List.ofFn Φ)))) : ℚ) := by sorry

theorem PNPMission.sat_np_complete :
    InNP SatLang ∧
      ∀ L : Set (List Bool), InNP L →
        ∃ f : List Bool → List Bool, PolyTimeComputable f ∧ ∀ x : List Bool, x ∈ L ↔ f x ∈ SatLang := by sorry

theorem PNPMission.p_eq_np_of_gap_hardness (h : GapHardness) : PEqNP := by sorry