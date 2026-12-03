/- Magnitude bounds for centers and factors along actual adaptive rounded cuts.
This file does not bound temporary fractions inside elimination or build TM2 code. -/
import Theorems.Lemmas.EllipsoidPrecisionBits

open Matrix PNPMission.RationalMatrixMass PNPMission.RationalProjector
namespace PNPMission.Ellipsoid

theorem vMass_add_le {k : ℕ} (x y : Fin k → ℚ) : vMass (x+y) ≤ vMass x+vMass y := by
  simp only [vMass,Pi.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => abs_add_le (x i) (y i))

theorem mMass_add_le {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℚ) : mMass (A+B) ≤ mMass A+mMass B := by
  simp only [mMass,Matrix.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact Finset.sum_le_sum (fun j _ => abs_add_le (A i j) (B i j))

def stateMass {k : ℕ} (c : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ) : ℚ := 1+vMass c+mMass L

theorem stateMass_one_le {k : ℕ} (c : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ) : 1 ≤ stateMass c L := by
  unfold stateMass
  linarith [vMass_nonneg c,mMass_nonneg L]

theorem normUpper_entry_bound {k : ℕ} (hk : 2 ≤ k) (g : Fin k → ℚ) (hg : g ≠ 0) (i : Fin k) :
    |g i| ≤ normUpper g := by
  obtain ⟨hU,_,hTheta,_⟩ := normUpper_spec hk g hg
  have hRoot : Real.sqrt ((g ⬝ᵥ g:ℚ):ℝ) ≤ (normUpper g:ℝ) := (div_le_one hU).mp hTheta
  have hi : g i*g i ≤ g ⬝ᵥ g := Finset.single_le_sum
    (fun j _ => mul_self_nonneg (g j)) (Finset.mem_univ i)
  have hiR : (g i:ℝ)*(g i:ℝ) ≤ ((g ⬝ᵥ g:ℚ):ℝ) := by exact_mod_cast hi
  have hS := Real.sq_sqrt (by exact_mod_cast (dot_self_pos g hg).le : (0:ℝ) ≤ ((g ⬝ᵥ g:ℚ):ℝ))
  have hAbs : |(g i:ℝ)| ≤ (normUpper g:ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith [Real.sqrt_nonneg (((g ⬝ᵥ g):ℚ):ℝ)]
  exact_mod_cast hAbs

theorem rationalStepShift_mass {k : ℕ} (hk : 2 ≤ k) (g : Fin k → ℚ) (hg : g ≠ 0) :
    vMass (rationalStepShift g) ≤ (k:ℚ) := by
  have hU : 0 < normUpper g := by exact_mod_cast (normUpper_spec hk g hg).1
  have hkQ : (2:ℚ) ≤ k := by exact_mod_cast hk
  have hDen : 0 < ((k:ℚ)+1)*normUpper g := by positivity
  have h := vMass_entry_bound (rationalStepShift g) 1 (by
    intro i
    have hi := normUpper_entry_bound hk g hg i
    have he : rationalStepShift g i= -(g i)/(((k:ℚ)+1)*normUpper g) := by
      simp only [rationalStepShift,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he,abs_div,abs_neg,abs_of_pos hDen]
    apply (div_le_one hDen).mpr
    have hh : 0 ≤ (k:ℚ)*normUpper g := by positivity
    nlinarith)
  simpa using h

theorem rationalNextCenter_mass {k : ℕ} (hk : 2 ≤ k) (c a : Fin k → ℚ)
    (L : Matrix (Fin k) (Fin k) ℚ) (hg : a ᵥ* L ≠ 0) :
    vMass (rationalNextCenter c a L) ≤ vMass c+(k:ℚ)*mMass L := by
  have h := vMass_mulVec L (rationalStepShift (a ᵥ* L))
  have hh := mul_le_mul_of_nonneg_left (rationalStepShift_mass hk (a ᵥ* L) hg) (mMass_nonneg L)
  have ha := vMass_add_le c (L *ᵥ rationalStepShift (a ᵥ* L))
  change vMass (c+L *ᵥ rationalStepShift (a ᵥ* L)) ≤ _
  nlinarith

theorem rounded_center_mass {k : ℕ} (D : ℕ) (hD : 0 < D) (c : Fin k → ℚ) :
    vMass (roundCenter D c) ≤ vMass c+(k:ℚ) := by
  have hDq : (1:ℚ) ≤ D := by exact_mod_cast hD
  have hi : (1:ℚ)/(D:ℚ) ≤ 1 := (div_le_one (by linarith)).mpr hDq
  have hE := vMass_entry_bound (roundCenter D c-c) (1/(D:ℚ)) (by
    intro i
    exact PNPMission.RationalGrid.round_abs_error D hD (c i))
  have h := vMass_add_le c (roundCenter D c-c)
  have he : c+(roundCenter D c-c)=roundCenter D c := by abel
  rw [he] at h
  have hp := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k : (0:ℚ) ≤ k)
  nlinarith

theorem rounded_factor_mass {k : ℕ} (D : ℕ) (hD : 0 < D) (L : Matrix (Fin k) (Fin k) ℚ) :
    mMass (PNPMission.RationalGrid.roundMatrix D L) ≤ mMass L+(k:ℚ)^2 := by
  have hDq : (1:ℚ) ≤ D := by exact_mod_cast hD
  have hi : (1:ℚ)/(D:ℚ) ≤ 1 := (div_le_one (by linarith)).mpr hDq
  have hE := mMass_entry_bound (PNPMission.RationalGrid.roundMatrix D L-L) (1/(D:ℚ))
    (fun i j => PNPMission.RationalGrid.round_abs_error D hD (L i j))
  have h := mMass_add_le L (PNPMission.RationalGrid.roundMatrix D L-L)
  have he : L+(PNPMission.RationalGrid.roundMatrix D L-L)=PNPMission.RationalGrid.roundMatrix D L := by abel
  rw [he] at h
  have hp := mul_le_mul_of_nonneg_left hi (sq_nonneg (k:ℚ))
  nlinarith

theorem roundGrowthQ_upper (k : ℕ) (hk : 2 ≤ k) :
    0 ≤ roundGrowthQ k ∧ roundGrowthQ k ≤ 1+2*(k:ℚ)^2 := by
  obtain ⟨hp,hu⟩ := roundTolerance_pos_le_one k hk
  have hh := mul_le_mul_of_nonneg_left hu (by positivity : (0:ℚ) ≤ 2*(k:ℚ)^2)
  unfold roundGrowthQ
  constructor
  · positivity
  · linarith

def stateGrowth (k : ℕ) : ℚ := 1+2*(k:ℚ)+9*(k:ℚ)^2*(1+2*(k:ℚ)^2)

theorem precisionRoundAfterStep_stateMass {k : ℕ} (hk : 2 ≤ k) (c a b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) (D : ℕ) (hg : a ᵥ* L ≠ 0)
    (h : precisionRoundAfterStep c a L=some (D,(b,N))) :
    stateMass b N ≤ stateGrowth k*stateMass c L := by
  have hSome := precisionRoundState_some (rationalNextCenter c a L) b (rationalNextMatrix a L) N D h
  obtain ⟨J,K,_,_,hr⟩ := autoRoundState_some D _ b _ N hSome.2
  obtain ⟨_,hb,hN⟩ := roundState_some D _ b _ J K N hr
  have hCenter := (rounded_center_mass D hSome.1 (rationalNextCenter c a L)).trans
    (add_le_add (rationalNextCenter_mass hk c a L hg) le_rfl)
  rw [← hb] at hCenter
  have hRaw : mMass (rationalNextMatrix a L) ≤ 8*(k:ℚ)^2*mMass L :=
    (mMass_mul L (rationalStepMatrix (a ᵥ* L))).trans
      (by have hh := mul_le_mul_of_nonneg_left (rationalStepMatrix_mass hk (a ᵥ* L) hg) (mMass_nonneg L); nlinarith)
  have hRound := (rounded_factor_mass D hSome.1 (rationalNextMatrix a L)).trans
    (add_le_add hRaw le_rfl)
  obtain ⟨hG0,hG⟩ := roundGrowthQ_upper k hk
  have hFactor : mMass N ≤ (1+2*(k:ℚ)^2)*(8*(k:ℚ)^2*mMass L+(k:ℚ)^2) := by
    rw [hN,mass_smul,abs_of_nonneg hG0]
    exact mul_le_mul hG hRound (mMass_nonneg _) (by positivity)
  have hS := stateMass_one_le c L
  have hL : mMass L ≤ stateMass c L := by unfold stateMass; linarith [vMass_nonneg c]
  have hC : 1+vMass c ≤ stateMass c L := by unfold stateMass; linarith [mMass_nonneg L]
  have h1 := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg k : (0:ℚ) ≤ k)
  have h2 := mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg k : (0:ℚ) ≤ k)
  have h3 := mul_le_mul_of_nonneg_left hL (by positivity : (0:ℚ) ≤ 8*(k:ℚ)^2)
  have h4 := mul_le_mul_of_nonneg_left hS (sq_nonneg (k:ℚ))
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity : (0:ℚ) ≤ 1+2*(k:ℚ)^2)
  dsimp only [stateMass,stateGrowth] at *
  nlinarith

theorem stateGrowth_pow_bound (k : ℕ) (hk : 2 ≤ k) : stateGrowth k ≤ (2:ℚ)^(4*k+5) := by
  have hk1 : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h1 : (1:ℚ) ≤ (k:ℚ)^4 := one_le_pow₀ hk1
  have h2 : (k:ℚ) ≤ (k:ℚ)^4 := by simpa only [pow_one] using pow_le_pow_right₀ hk1 (by norm_num : 1 ≤ 4)
  have h3 : (k:ℚ)^2 ≤ (k:ℚ)^4 := pow_le_pow_right₀ hk1 (by norm_num : 2 ≤ 4)
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg k) (nat_cast_le_two_pow k) 4) (by norm_num : (0:ℚ) ≤ 32)
  calc stateGrowth k ≤ 32*(k:ℚ)^4 := by unfold stateGrowth; nlinarith
    _ ≤ 32*((2:ℚ)^k)^4 := h4
    _ = (2:ℚ)^(4*k+5) := by
      have he : (32:ℚ)=(2:ℚ)^5 := by norm_num
      rw [he,← pow_mul,← pow_add]
      congr 1
      omega

theorem stateMass_trace_pow_bound {k : ℕ} (hk : 2 ≤ k)
    (center normal : ℕ → Fin k → ℚ) (factor : ℕ → Matrix (Fin k) (Fin k) ℚ) (grid : ℕ → ℕ)
    (hNormal : ∀ t,normal t ᵥ* factor t ≠ 0)
    (hStep : ∀ t,precisionRoundAfterStep (center t) (normal t) (factor t)=
      some (grid t,(center (t+1),factor (t+1))))
    (A : ℕ) (h0 : stateMass (center 0) (factor 0) ≤ (2:ℚ)^A) :
    ∀ t,stateMass (center t) (factor t) ≤ (2:ℚ)^(A+(4*k+5)*t) := by
  intro t
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    calc stateMass (center (t+1)) (factor (t+1)) ≤ stateGrowth k*stateMass (center t) (factor t) :=
          precisionRoundAfterStep_stateMass hk _ _ _ _ _ _ (hNormal t) (hStep t)
      _ ≤ (2:ℚ)^(4*k+5)*(2:ℚ)^(A+(4*k+5)*t) :=
          mul_le_mul (stateGrowth_pow_bound k hk) ih (by linarith [stateMass_one_le (center t) (factor t)]) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; ring

end PNPMission.Ellipsoid
