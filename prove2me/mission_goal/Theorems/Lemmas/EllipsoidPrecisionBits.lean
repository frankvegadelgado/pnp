/- Polynomial binary length of the selected grid along valid rounded traces.
This bounds precision denominators, not every numerator/denominator produced
inside the SDP oracle or Gauss–Jordan elimination, and supplies no TM2 machine. -/
import Theorems.Lemmas.EllipsoidInverseGrowth

open Matrix PNPMission.RationalMatrixMass PNPMission.RationalProjector
namespace PNPMission.Ellipsoid

theorem nat_cast_le_two_pow (n : ℕ) : (n:ℚ) ≤ (2:ℚ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp : (1:ℚ) ≤ (2:ℚ)^n := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    push_cast
    nlinarith

theorem dim_square_pow_bound (k p : ℕ) :
    (2:ℚ)^p*(k:ℚ)^2 ≤ (2:ℚ)^(p+2*k) := by
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg k) (nat_cast_le_two_pow k) 2) (by positivity : (0:ℚ) ≤ (2:ℚ)^p)
  calc (2:ℚ)^p*(k:ℚ)^2 ≤ (2:ℚ)^p*((2:ℚ)^k)^2 := hh
    _ = (2:ℚ)^(p+2*k) := by rw [← pow_mul,← pow_add]; congr 1; omega

theorem precision_coefficient_pow_bound (k : ℕ) :
    128*(k:ℚ)^5*((k:ℚ)+1) ≤ (2:ℚ)^(6*k+8) := by
  have h5 := pow_le_pow_left₀ (Nat.cast_nonneg k) (nat_cast_le_two_pow k) 5
  have h1 : (k:ℚ)+1 ≤ (2:ℚ)^(k+1) := by exact_mod_cast nat_cast_le_two_pow (k+1)
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul h5 h1 (by positivity) (by positivity))
    (by norm_num : (0:ℚ) ≤ 128)
  calc 128*(k:ℚ)^5*((k:ℚ)+1) ≤ 128*(((2:ℚ)^k)^5*(2:ℚ)^(k+1)) := by nlinarith [hh]
    _ = (2:ℚ)^(6*k+8) := by
      rw [← pow_mul]
      have he : (128:ℚ)=(2:ℚ)^7 := by norm_num
      rw [he,← pow_add,← pow_add]
      congr 1
      omega

/-- A current inverse-mass exponent gives an explicit polynomial bit bound
for the denominator chosen by the executable grid selection. -/
theorem precisionGrid_digits_bound {k : ℕ} (hk : 2 ≤ k)
    (K : Matrix (Fin k) (Fin k) ℚ) (B : ℕ) (hK : mMass K ≤ (2:ℚ)^B) :
    (Nat.digits 2 (precisionGrid K)).length ≤ B+6*k+11 := by
  have hkQ : (2:ℚ) ≤ k := by exact_mod_cast hk
  have hk0 : (k:ℚ) ≠ 0 := by linarith
  have he : 4*(k:ℚ)^2*(1+mMass K)/roundTolerance k =
      (128*(k:ℚ)^5*((k:ℚ)+1))*(1+mMass K) := by
    unfold roundTolerance
    field_simp
    <;> ring
  have hA := precision_coefficient_pow_bound k
  have hM : 1+mMass K ≤ (2:ℚ)^(B+1) := by
    have hp : (1:ℚ) ≤ (2:ℚ)^B := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith
  have hmul := mul_le_mul hA hM (by linarith [mMass_nonneg K] : (0:ℚ) ≤ 1+mMass K) (by positivity)
  have hD : (precisionGrid K:ℚ) < (2:ℚ)^(B+6*k+11) := by
    calc (precisionGrid K:ℚ) < (128*(k:ℚ)^5*((k:ℚ)+1))*(1+mMass K)+2 := by
          simpa only [he] using precisionGrid_upper hk K
      _ ≤ (2:ℚ)^(6*k+8)*(2:ℚ)^(B+1)+2 := by linarith
      _ = (2:ℚ)^(B+6*k+9)+2 := by
        rw [← pow_add,show 6*k+8+(B+1)=B+6*k+9 by omega]
      _ < (2:ℚ)^(B+6*k+11) := by
        have hp : (1:ℚ) ≤ (2:ℚ)^(B+6*k+9) := one_le_pow₀ (by norm_num)
        have hpow : (2:ℚ)^(B+6*k+11)=4*(2:ℚ)^(B+6*k+9) := by
          calc (2:ℚ)^(B+6*k+11) = (2:ℚ)^((B+6*k+9)+2) := by congr 1 <;> omega
            _ = _ := by rw [pow_add]; norm_num; ring
        rw [hpow]
        nlinarith
  apply (Nat.digits_length_le_iff (by norm_num : 1<2) (precisionGrid K)).mpr
  exact_mod_cast hD

theorem inverse_geometric_pow_bound {k : ℕ} (K : Matrix (Fin k) (Fin k) ℚ)
    (B t : ℕ) (hK : mMass K ≤ (2:ℚ)^B) :
    (8*(k:ℚ)^2)^t*mMass K ≤ (2:ℚ)^(B+(3+2*k)*t) := by
  have hC : 8*(k:ℚ)^2 ≤ (2:ℚ)^(3+2*k) := by simpa only [show (2:ℚ)^3=8 by norm_num] using dim_square_pow_bound k 3
  have hp := mul_le_mul (pow_le_pow_left₀ (by positivity) hC t) hK
    (mMass_nonneg K) (by positivity)
  calc (8*(k:ℚ)^2)^t*mMass K ≤ ((2:ℚ)^(3+2*k))^t*(2:ℚ)^B := hp
    _ = (2:ℚ)^(B+(3+2*k)*t) := by rw [← pow_mul,← pow_add]; congr 1; omega

/-- Uniform precision width along the actual transition equalities of a trace.
B bounds the initial inverse mass in binary. The result is linear in t for
fixed k and polynomial jointly in B,k,t. -/
theorem precisionGrid_trace_digits {k : ℕ} (hk : 2 ≤ k)
    (center normal : ℕ → Fin k → ℚ) (factor inverse : ℕ → Matrix (Fin k) (Fin k) ℚ)
    (grid : ℕ → ℕ) (hInv : ∀ t,inverse t*factor t=1)
    (hNormal : ∀ t,normal t ᵥ* factor t ≠ 0)
    (hStep : ∀ t,precisionRoundAfterStep (center t) (normal t) (factor t)=
      some (grid t,(center (t+1),factor (t+1))))
    (B : ℕ) (h0 : mMass (inverse 0) ≤ (2:ℚ)^B) (t : ℕ) :
    (Nat.digits 2 (grid t)).length ≤ B+(3+2*k)*t+8*k+13 := by
  have ht := (precisionInverse_mass_trace hk center normal factor inverse grid hInv hNormal hStep) t
  have hpow := ht.trans (inverse_geometric_pow_bound (inverse 0) B t h0)
  obtain ⟨R,hR,hD,_⟩ := precisionRoundState_selectedInverse _ _ _ _ (grid t) (hStep t)
  have hRL := (PNPMission.RationalGaussJordan.inverse_some _ _ hR).2
  have hr := rationalNext_inverse_mass hk (normal t) (factor t) (inverse t) R (hInv t) (hNormal t) hRL
  have hb : mMass R ≤ (2:ℚ)^(B+(3+2*k)*t+2+2*k) := by
    calc mMass R ≤ 4*(k:ℚ)^2*mMass (inverse t) := hr
      _ ≤ (2:ℚ)^(2+2*k)*(2:ℚ)^(B+(3+2*k)*t) :=
        mul_le_mul (by simpa only [show (2:ℚ)^2=4 by norm_num] using dim_square_pow_bound k 2) hpow (mMass_nonneg _) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  rw [hD]
  have hh := precisionGrid_digits_bound hk R _ hb
  convert hh using 1 <;> omega

theorem mMass_identity (k : ℕ) : mMass (1:Matrix (Fin k) (Fin k) ℚ)=(k:ℚ) := by
  classical
  simp [mMass,Matrix.one_apply,apply_ite]

/-- The usual initial factor R*I with R>=1 has an inverse whose mass
is bounded by 2^k, so the preceding trace bound has polynomial initial data. -/
theorem initial_inverse_mass (k R : ℕ) (hR : 1 ≤ R) :
    mMass ((1/(R:ℚ)) • (1:Matrix (Fin k) (Fin k) ℚ)) ≤ (2:ℚ)^k := by
  have hRQ : (1:ℚ) ≤ R := by exact_mod_cast hR
  rw [mass_smul,mMass_identity,abs_of_nonneg (by positivity)]
  have hi : (1:ℚ)/(R:ℚ) ≤ 1 := (div_le_one (by linarith)).mpr hRQ
  calc (1/(R:ℚ))*(k:ℚ) ≤ 1*(k:ℚ) := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg k)
    _ ≤ (2:ℚ)^k := by simpa using nat_cast_le_two_pow k

theorem standard_initial_trace_grid_digits {k : ℕ} (hk : 2 ≤ k)
    (center normal : ℕ → Fin k → ℚ) (factor inverse : ℕ → Matrix (Fin k) (Fin k) ℚ)
    (grid : ℕ → ℕ) (hInv : ∀ t,inverse t*factor t=1)
    (hNormal : ∀ t,normal t ᵥ* factor t ≠ 0)
    (hStep : ∀ t,precisionRoundAfterStep (center t) (normal t) (factor t)=
      some (grid t,(center (t+1),factor (t+1))))
    (R : ℕ) (hR : 1 ≤ R) (hInit : inverse 0=(1/(R:ℚ)) • (1:Matrix (Fin k) (Fin k) ℚ)) (t : ℕ) :
    (Nat.digits 2 (grid t)).length ≤ (3+2*k)*t+9*k+13 := by
  have h0 : mMass (inverse 0) ≤ (2:ℚ)^k := by rw [hInit]; exact initial_inverse_mass k R hR
  have hh := precisionGrid_trace_digits hk center normal factor inverse grid hInv hNormal hStep k h0 t
  convert hh using 1 <;> omega

theorem precisionRoundState_center_den_bound {k : ℕ} (c b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) (D : ℕ) (h : precisionRoundState c L=some (D,(b,N)))
    (i : Fin k) : (b i).den ≤ D := by
  have hh := precisionRoundState_some c b L N D h
  obtain ⟨J,K,_,_,hr⟩ := autoRoundState_some D c b L N hh.2
  have hb := (roundState_some D c b L J K N hr).2.1
  rw [hb]
  exact PNPMission.RationalGrid.round_den_bound D hh.1 (c i)

theorem precisionRoundState_center_den_digits {k : ℕ} (c b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) (D W : ℕ) (h : precisionRoundState c L=some (D,(b,N)))
    (hW : (Nat.digits 2 D).length ≤ W) (i : Fin k) :
    (Nat.digits 2 (b i).den).length ≤ W := by
  have hD : D < 2^W := (Nat.digits_length_le_iff (by norm_num : 1<2) D).mp hW
  apply (Nat.digits_length_le_iff (by norm_num : 1<2) (b i).den).mpr
  exact (precisionRoundState_center_den_bound c b L N D h i).trans_lt hD

end PNPMission.Ellipsoid
