module

public import PNP

public section

namespace PNP.Public

theorem nae_gadget_value : ∀ x y z sa sb sc : Bool,
    (∀ a b c : Bool,
      ((a ^^ sa) || (x ^^ y)).toNat + ((b ^^ sb) || (y ^^ z)).toNat +
        ((c ^^ sc) || (z ^^ x)).toNat +
        ((!(c ^^ sc)) || ((a ^^ sa) ^^ (b ^^ sb))).toNat ≤ (if x = y ∧ y = z then 3 else 4)) ∧
    ∃ a b c : Bool,
      ((a ^^ sa) || (x ^^ y)).toNat + ((b ^^ sb) || (y ^^ z)).toNat +
        ((c ^^ sc) || (z ^^ x)).toNat +
        ((!(c ^^ sc)) || ((a ^^ sa) ^^ (b ^^ sb))).toNat = (if x = y ∧ y = z then 3 else 4) :=
  PNP.Gadget.nae_gadget_value

theorem ratio_lower (ρ x : ℚ) (hρ1 : ρ ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (3 + ρ) / 4 ≤ (3 + ρ * x) / (3 + x) :=
  PNP.Gadget.ratio_lower ρ x hρ1 hx0 hx1

theorem family_ratio (ρ x : ℚ) (hρ0 : 908 / 1000 ≤ ρ) (hρ1 : ρ ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (977 : ℚ) / 1000 ≤ (3 + ρ * x) / (3 + x) :=
  PNP.Gadget.family_ratio ρ x hρ0 hρ1 hx0 hx1

theorem decide_gap (r y n : ℚ) (hr : 977 / 1000 ≤ r) (hy : 0 ≤ y)
    (h : n < 977 / 1000 * y) : n < r * y :=
  PNP.Gadget.decide_gap r y n hr hy h


theorem gadget_distinct {V : Type*} (x y z a b c : V × Bool)
    (hxy : x.1 ≠ y.1) (hyz : y.1 ≠ z.1) (hzx : z.1 ≠ x.1)
    (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hca : c.1 ≠ a.1)
    (hax : a.1 ≠ x.1) (hay : a.1 ≠ y.1) (hby : b.1 ≠ y.1) (hbz : b.1 ≠ z.1)
    (hcz : c.1 ≠ z.1) (hcx : c.1 ≠ x.1) :
    ∀ cl ∈ PNP.Gadget.gadgetClauses x y z a b c, PNP.Gadget.Distinct cl :=
  PNP.Gadget.gadget_distinct x y z a b c hxy hyz hzx hab hbc hca hax hay hby hbz hcz hcx

theorem image_distinct {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (hΦ : ∀ i, PNP.Gadget.Distinct (Φ i)) :
    ∀ i, ∀ cl ∈ PNP.Gadget.xiBlock Φ sg i, PNP.Gadget.Distinct cl :=
  PNP.Gadget.xi_distinct Φ sg hΦ

theorem image_block_length {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (i : Fin m) :
    (PNP.Gadget.xiBlock Φ sg i).length = 4 :=
  PNP.Gadget.xiBlock_length Φ sg i

theorem polarity_free {V : Type*} (x y z : V) (s₁ s₂ s₃ t₁ t₂ t₃ : Bool) :
    PNP.Gadget.Distinct ((x, s₁), (y, s₂), (z, s₃)) ↔
      PNP.Gadget.Distinct ((x, t₁), (y, t₂), (z, t₃)) :=
  PNP.Gadget.distinct_polarity_free x y z s₁ s₂ s₃ t₁ t₂ t₃

theorem ratio_three_quarters (n y : ℚ) (hy : 0 < y) (h : n ≤ 3 / 4 * y) :
    n < 977 / 1000 * y :=
  PNP.Gadget.ratio_three_quarters n y hy h

theorem hastad_threshold_iff (ε : ℚ) :
    3 / 4 + ε < 977 / 1000 * (1 - ε) ↔ ε < 227 / 1977 :=
  PNP.Gadget.hastad_threshold_iff ε

theorem hastad_gap_decides (ε r : ℚ) (_hε0 : 0 < ε) (hε : ε < 227 / 1977)
    (hr : 977 / 1000 ≤ r) : 3 / 4 + ε < r * (1 - ε) :=
  PNP.Gadget.hastad_gap_decides ε r _hε0 hε hr

theorem floor_three_quarters (m : ℕ) :
    ((3 * m : ℕ) : ℚ) = 3 / 4 * ((4 * m : ℕ) : ℚ) :=
  PNP.Gadget.floor_three_quarters m

theorem comp_upper {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (τ : PNP.Gadget.Target V m → Bool) :
    PNP.Semantics.xiVal Φ sg τ ≤ 3 * m + PNP.Semantics.naeVal Φ (PNP.Semantics.restrict τ) :=
  PNP.Semantics.xiVal_le Φ sg τ

theorem comp_extend {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (σ : V → Bool) :
    ∃ τ : PNP.Gadget.Target V m → Bool, PNP.Semantics.restrict τ = σ ∧
      PNP.Semantics.xiVal Φ sg τ = 3 * m + PNP.Semantics.naeVal Φ σ :=
  PNP.Semantics.exists_extension Φ sg σ

theorem comp_opt {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) {o : ℕ} (ho : PNP.Semantics.NaeOpt Φ o) :
    PNP.Semantics.XiOpt Φ sg (3 * m + o) :=
  PNP.Semantics.opt_identity Φ sg ho

theorem ratio_on_image {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (ρ : ℚ) (hρ : 908 / 1000 ≤ ρ) (σ : V → Bool) (o O : ℕ)
    (ho : PNP.Semantics.NaeOpt Φ o) (hO : PNP.Semantics.XiOpt Φ sg O)
    (hσ : ρ * (o : ℚ) ≤ (PNP.Semantics.naeVal Φ σ : ℚ)) :
    ∃ τ : PNP.Gadget.Target V m → Bool, PNP.Semantics.restrict τ = σ ∧
      (977 / 1000 : ℚ) * (O : ℚ) ≤ (PNP.Semantics.xiVal Φ sg τ : ℚ) :=
  PNP.Semantics.ratio_on_image Φ sg ρ hρ σ o O ho hO hσ

theorem main_decides {Form : Type*} {Sat : Form → Prop} {y n : ℚ}
    (hgap : n < 977 / 1000 * y) (R : PNP.Cited.GapReduction Form Sat y n) {ρ : ℚ}
    (hρ : 908 / 1000 ≤ ρ) {A : ∀ m : ℕ, (Fin m → PNP.Gadget.Clause ℕ) → (ℕ → Bool)}
    (hA : PNP.Cited.NaeRatio ρ A) (f : Form) :
    ∃ τ : PNP.Gadget.Target ℕ (R.size f) → Bool,
      (Sat f ↔ (977 / 1000 : ℚ) * y * ((4 * R.size f : ℕ) : ℚ) ≤
        (PNP.Semantics.xiVal (R.inst f) (R.signs f) τ : ℚ)) :=
  PNP.Cited.main_decides hgap R hρ hA f

theorem sat_gadget_value : ∀ x y z sa sb : Bool,
    (∀ a b : Bool,
      (x || ((!y) ^^ (a ^^ sa))).toNat + (y || ((a ^^ sa) ^^ (b ^^ sb))).toNat +
        (z || ((!y) ^^ (b ^^ sb))).toNat ≤ (if (x || y || z) = true then 3 else 2)) ∧
    ∃ a b : Bool,
      (x || ((!y) ^^ (a ^^ sa))).toNat + (y || ((a ^^ sa) ^^ (b ^^ sb))).toNat +
        (z || ((!y) ^^ (b ^^ sb))).toNat = (if (x || y || z) = true then 3 else 2) :=
  PNP.ThreeSat.sat_gadget_value

theorem sat_gadget_distinct {V : Type*} (x y z a b : V × Bool)
    (hxy : x.1 ≠ y.1) (hyz : y.1 ≠ z.1) (hab : a.1 ≠ b.1)
    (hax : a.1 ≠ x.1) (hay : a.1 ≠ y.1) (hby : b.1 ≠ y.1) (hbz : b.1 ≠ z.1) :
    ∀ cl ∈ PNP.ThreeSat.satGadgetClauses x y z a b, PNP.Gadget.Distinct cl :=
  PNP.ThreeSat.satGadget_distinct x y z a b hxy hyz hab hax hay hby hbz

theorem psi_distinct {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (hΦ : ∀ i, PNP.Gadget.Distinct (Φ i)) :
    ∀ i, ∀ cl ∈ PNP.ThreeSat.psiBlock Φ sg i, PNP.Gadget.Distinct cl :=
  PNP.ThreeSat.psi_distinct Φ sg hΦ

theorem psi_block_length {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (i : Fin m) :
    (PNP.ThreeSat.psiBlock Φ sg i).length = 3 :=
  PNP.ThreeSat.psiBlock_length Φ sg i

theorem psi_upper {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (τ : PNP.Gadget.Target V m → Bool) :
    PNP.ThreeSat.psiVal Φ sg τ ≤ 2 * m + PNP.ThreeSat.satVal Φ (PNP.Semantics.restrict τ) :=
  PNP.ThreeSat.psiVal_le Φ sg τ

theorem psi_extend {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (σ : V → Bool) :
    ∃ τ : PNP.Gadget.Target V m → Bool, PNP.Semantics.restrict τ = σ ∧
      PNP.ThreeSat.psiVal Φ sg τ = 2 * m + PNP.ThreeSat.satVal Φ σ :=
  PNP.ThreeSat.psi_exists_extension Φ sg σ

theorem psi_opt {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) {o : ℕ} (ho : PNP.ThreeSat.SatOpt Φ o) :
    PNP.ThreeSat.PsiOpt Φ sg (2 * m + o) :=
  PNP.ThreeSat.psi_opt_identity Φ sg ho

theorem sat_iff_psi_sat {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) :
    (∃ σ : V → Bool, PNP.ThreeSat.satVal Φ σ = m) ↔
      ∃ τ : PNP.Gadget.Target V m → Bool, PNP.ThreeSat.psiVal Φ sg τ = 3 * m :=
  PNP.ThreeSat.sat_iff_psi_sat Φ sg

theorem xsat_gadget_value : ∀ x y z : Bool,
    (x || y || z).toNat + (x || !y || !z).toNat = 1 + (x || (y ^^ z)).toNat :=
  PNP.XororSat.xsat_gadget_value

theorem xsat_block_length {V : Type*} (c : PNP.Gadget.Clause V) :
    (PNP.XororSat.xsatGadgetClauses c).length = 2 :=
  PNP.XororSat.xsatGadget_length c

theorem xsat_distinct {V : Type*} {m : ℕ} (Ψ : Fin m → PNP.Gadget.Clause V)
    (hΨ : ∀ i, PNP.Gadget.Distinct (Ψ i)) :
    ∀ i, ∀ cl ∈ PNP.XororSat.xsatGadgetClauses (Ψ i), PNP.Gadget.Distinct cl :=
  PNP.XororSat.xsat_distinct Ψ hΨ

theorem xsat_value {V : Type*} {m : ℕ} (Ψ : Fin m → PNP.Gadget.Clause V) (σ : V → Bool) :
    PNP.XororSat.xsatVal Ψ σ = m + PNP.XororSat.xorVal Ψ σ :=
  PNP.XororSat.xsatVal_eq Ψ σ

theorem xsat_opt {V : Type*} {m : ℕ} (Ψ : Fin m → PNP.Gadget.Clause V) {o : ℕ}
    (ho : PNP.XororSat.XorOpt Ψ o) : PNP.XororSat.XsatOpt Ψ (m + o) :=
  PNP.XororSat.xsat_opt_identity Ψ ho

theorem xor_sat_iff_xsat_sat {V : Type*} {m : ℕ} (Ψ : Fin m → PNP.Gadget.Clause V) :
    (∃ σ : V → Bool, PNP.XororSat.xorVal Ψ σ = m) ↔
      ∃ σ : V → Bool, PNP.XororSat.xsatVal Ψ σ = 2 * m :=
  PNP.XororSat.xor_sat_iff_xsat_sat Ψ

theorem xsat_completeness {V : Type*} {m : ℕ} (Ψ : Fin m → PNP.Gadget.Clause V) {o O : ℕ}
    (ε : ℚ) (ho : PNP.XororSat.XorOpt Ψ o) (hO : PNP.XororSat.XsatOpt Ψ O)
    (h : (1 - ε) * (m : ℚ) ≤ (o : ℚ)) :
    (1 - ε / 2) * ((2 * m : ℕ) : ℚ) ≤ (O : ℚ) :=
  PNP.XororSat.xsat_completeness Ψ ε ho hO h

theorem xsat_soundness {V : Type*} {m : ℕ} (Ψ : Fin m → PNP.Gadget.Clause V) {o O : ℕ} (ε : ℚ)
    (ho : PNP.XororSat.XorOpt Ψ o) (hO : PNP.XororSat.XsatOpt Ψ O)
    (h : (o : ℚ) ≤ (3 / 4 + ε) * (m : ℚ)) :
    (O : ℚ) ≤ (7 / 8 + ε / 2) * ((2 * m : ℕ) : ℚ) :=
  PNP.XororSat.xsat_soundness Ψ ε ho hO h

theorem xsat_threshold (ε : ℚ) : (1 + (3 / 4 + ε)) / 2 = 7 / 8 + ε / 2 :=
  PNP.XororSat.xsat_threshold ε

theorem xsat_ratio {V : Type*} {m : ℕ} (Ψ : Fin m → PNP.Gadget.Clause V) {o : ℕ} (ρ : ℚ)
    (σ : V → Bool) (h : ρ * ((m + o : ℕ) : ℚ) ≤ (PNP.XororSat.xsatVal Ψ σ : ℚ)) :
    ρ * ((m + o : ℕ) : ℚ) - (m : ℚ) ≤ (PNP.XororSat.xorVal Ψ σ : ℚ) :=
  PNP.XororSat.xsat_ratio Ψ ρ σ h

theorem xsat_ratio_sat {V : Type*} {m : ℕ} (Ψ : Fin m → PNP.Gadget.Clause V) (ρ : ℚ)
    (σ : V → Bool) (h : ρ * ((2 * m : ℕ) : ℚ) ≤ (PNP.XororSat.xsatVal Ψ σ : ℚ)) :
    (2 * ρ - 1) * (m : ℚ) ≤ (PNP.XororSat.xorVal Ψ σ : ℚ) :=
  PNP.XororSat.xsat_ratio_sat Ψ ρ σ h

theorem nae_sat_block_length {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (i : Fin m) : (PNP.NaeSat.naeSatBlock Φ sg i).length = 8 :=
  PNP.NaeSat.naeSatBlock_length Φ sg i

theorem nae_sat_distinct {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (hΦ : ∀ i, PNP.Gadget.Distinct (Φ i)) :
    ∀ i, ∀ cl ∈ PNP.NaeSat.naeSatBlock Φ sg i, PNP.Gadget.Distinct cl :=
  PNP.NaeSat.naeSat_distinct Φ sg hΦ

theorem nae_sat_value {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (τ : PNP.Gadget.Target V m → Bool) :
    PNP.NaeSat.naeSatVal Φ sg τ = 4 * m + PNP.Semantics.xiVal Φ sg τ :=
  PNP.NaeSat.naeSatVal_eq Φ sg τ

theorem nae_sat_upper {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (τ : PNP.Gadget.Target V m → Bool) :
    PNP.NaeSat.naeSatVal Φ sg τ ≤ 7 * m + PNP.Semantics.naeVal Φ (PNP.Semantics.restrict τ) :=
  PNP.NaeSat.naeSatVal_le Φ sg τ

theorem nae_sat_extend {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (σ : V → Bool) :
    ∃ τ : PNP.Gadget.Target V m → Bool, PNP.Semantics.restrict τ = σ ∧
      PNP.NaeSat.naeSatVal Φ sg τ = 7 * m + PNP.Semantics.naeVal Φ σ :=
  PNP.NaeSat.naeSat_exists_extension Φ sg σ

theorem nae_sat_opt {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) {o : ℕ} (ho : PNP.Semantics.NaeOpt Φ o) :
    PNP.NaeSat.NaeSatOpt Φ sg (7 * m + o) :=
  PNP.NaeSat.naeSat_opt_identity Φ sg ho

theorem nae_sat_completeness {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) {o O : ℕ} (c : ℚ) (ho : PNP.Semantics.NaeOpt Φ o)
    (hO : PNP.NaeSat.NaeSatOpt Φ sg O) (h : c * (m : ℚ) ≤ (o : ℚ)) :
    (7 + c) / 8 * ((8 * m : ℕ) : ℚ) ≤ (O : ℚ) :=
  PNP.NaeSat.naeSat_completeness Φ sg c ho hO h

theorem nae_sat_soundness {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) {o O : ℕ} (s : ℚ) (ho : PNP.Semantics.NaeOpt Φ o)
    (hO : PNP.NaeSat.NaeSatOpt Φ sg O) (h : (o : ℚ) ≤ s * (m : ℚ)) :
    (O : ℚ) ≤ (7 + s) / 8 * ((8 * m : ℕ) : ℚ) :=
  PNP.NaeSat.naeSat_soundness Φ sg s ho hO h

theorem nae_sat_ratio {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) {o : ℕ} (ρ : ℚ) (τ : PNP.Gadget.Target V m → Bool)
    (h : ρ * ((7 * m + o : ℕ) : ℚ) ≤ (PNP.NaeSat.naeSatVal Φ sg τ : ℚ)) :
    ρ * ((7 * m + o : ℕ) : ℚ) - 7 * (m : ℚ) ≤
      (PNP.Semantics.naeVal Φ (PNP.Semantics.restrict τ) : ℚ) :=
  PNP.NaeSat.naeSat_ratio Φ sg ρ τ h

theorem nae_sat_ratio_sat {V : Type*} {m : ℕ} (Φ : Fin m → PNP.Gadget.Clause V)
    (sg : Fin m → Fin 3 → Bool) (ρ : ℚ) (τ : PNP.Gadget.Target V m → Bool)
    (h : ρ * ((8 * m : ℕ) : ℚ) ≤ (PNP.NaeSat.naeSatVal Φ sg τ : ℚ)) :
    (8 * ρ - 7) * (m : ℚ) ≤ (PNP.Semantics.naeVal Φ (PNP.Semantics.restrict τ) : ℚ) :=
  PNP.NaeSat.naeSat_ratio_sat Φ sg ρ τ h

end PNP.Public
