/- Cut-normal-independent bounds for the actual rational ellipsoid factor.
These magnitude estimates are not bounds on all intermediate rational encodings. -/
import Theorems.Lemmas.EllipsoidPrecision
import Theorems.Lemmas.RationalProjector

open Matrix PNPMission.RationalMatrixMass PNPMission.RationalProjector
namespace PNPMission.Ellipsoid

theorem rationalAlpha_bounds (k : ℕ) (hk : 2 ≤ k) :
    1 ≤ rationalAlpha k ∧ rationalAlpha k ≤ 2 := by
  obtain ⟨ha,hl,hu⟩ := rationalAlpha_spec k hk
  obtain ⟨hm,hm1,_⟩ := rationalMu_spec k hk
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hd : (0:ℝ) < (k:ℝ)^2-1 := by nlinarith
  have hal : (1:ℝ) ≤ (rationalAlpha k:ℝ) := by
    by_contra hn
    have hs : (rationalAlpha k:ℝ)^2 < 1 := by nlinarith
    have hp := mul_lt_mul_of_pos_right hs hd
    nlinarith
  have hau : (rationalAlpha k:ℝ) ≤ 2 := by
    by_contra hn
    have hs : (4:ℝ) < (rationalAlpha k:ℝ)^2 := by nlinarith
    have hp := mul_lt_mul_of_pos_right hs hd
    have hmu := mul_le_mul_of_nonneg_left (by linarith : 1+(rationalMu k:ℝ) ≤ 2) (sq_nonneg (k:ℝ))
    nlinarith
  exact ⟨by exact_mod_cast hal,by exact_mod_cast hau⟩

theorem rationalGamma_bounds (k : ℕ) (hk : 2 ≤ k) :
    1 ≤ rationalGamma k ∧ rationalGamma k ≤ 2 := by
  obtain ⟨hp,hu,_⟩ := rationalMu_spec k hk
  have hq : 0 < rationalMu k ∧ rationalMu k ≤ 1 := ⟨by exact_mod_cast hp,by exact_mod_cast hu⟩
  unfold rationalGamma
  constructor <;> linarith

theorem rationalBeta_bounds (k : ℕ) (hk : 2 ≤ k) :
    (1/2:ℚ) ≤ (k:ℚ)/((k:ℚ)+1) ∧ (k:ℚ)/((k:ℚ)+1) ≤ 1 := by
  have hq : (2:ℚ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℚ) < (k:ℚ)+1 := by positivity
  constructor
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_le_one hp]; linarith

theorem rationalStep_eigen_bounds (k : ℕ) (hk : 2 ≤ k) :
    (1 ≤ rationalGamma k*rationalAlpha k ∧ rationalGamma k*rationalAlpha k ≤ 4) ∧
    ((1/2:ℚ) ≤ rationalGamma k*((k:ℚ)/((k:ℚ)+1)) ∧
      rationalGamma k*((k:ℚ)/((k:ℚ)+1)) ≤ 2) := by
  obtain ⟨ha1,ha2⟩ := rationalAlpha_bounds k hk
  obtain ⟨hg1,hg2⟩ := rationalGamma_bounds k hk
  obtain ⟨hb1,hb2⟩ := rationalBeta_bounds k hk
  have hg0 : 0 ≤ rationalGamma k := by linarith
  have ha0 : 0 ≤ rationalAlpha k := by linarith
  have hb0 : 0 ≤ (k:ℚ)/((k:ℚ)+1) := by linarith
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simpa using mul_le_mul hg1 ha1 (by norm_num : (0:ℚ) ≤ 1) hg0
  · simpa only [show (2:ℚ)*2=4 by norm_num] using mul_le_mul hg2 ha2 ha0 (by norm_num : (0:ℚ) ≤ 2)
  · simpa using mul_le_mul hg1 hb1 (by norm_num : (0:ℚ) ≤ 1/2) hg0
  · simpa using mul_le_mul hg2 hb2 hb0 (by norm_num : (0:ℚ) ≤ 2)

theorem rationalStepMatrix_factor {k : ℕ} (g : Fin k → ℚ) :
    rationalStepMatrix g=factor g (rationalGamma k*rationalAlpha k)
      (rationalGamma k*((k:ℚ)/((k:ℚ)+1))) := by
  ext i j
  simp only [rationalStepMatrix,factor,projector,Matrix.smul_apply,Matrix.add_apply,
    Matrix.vecMulVec_apply,smul_eq_mul,div_eq_mul_inv]
  ring

/-- Explicit inverse used for analysis, not an assumed inverse oracle. -/
def rationalStepInverse {k : ℕ} (g : Fin k → ℚ) : Matrix (Fin k) (Fin k) ℚ :=
  factorInverse g (rationalGamma k*rationalAlpha k) (rationalGamma k*((k:ℚ)/((k:ℚ)+1)))

theorem rationalStep_inverse_spec {k : ℕ} (hk : 2 ≤ k) (g : Fin k → ℚ) (hg : g ≠ 0) :
    rationalStepMatrix g*rationalStepInverse g=1 ∧ rationalStepInverse g*rationalStepMatrix g=1 := by
  obtain ⟨ha,hb⟩ := rationalStep_eigen_bounds k hk
  have ha0 : rationalGamma k*rationalAlpha k ≠ 0 := by linarith [ha.1]
  have hb0 : rationalGamma k*((k:ℚ)/((k:ℚ)+1)) ≠ 0 := by linarith [hb.1]
  rw [rationalStepMatrix_factor]
  exact ⟨factor_mul_inverse g hg _ _ ha0 hb0,inverse_mul_factor g hg _ _ ha0 hb0⟩

theorem rationalStepMatrix_mass {k : ℕ} (hk : 2 ≤ k) (g : Fin k → ℚ) (hg : g ≠ 0) :
    mMass (rationalStepMatrix g) ≤ 8*(k:ℚ)^2 := by
  obtain ⟨ha,hb⟩ := rationalStep_eigen_bounds k hk
  rw [rationalStepMatrix_factor]
  have h := factor_mass g hg (rationalGamma k*rationalAlpha k)
    (rationalGamma k*((k:ℚ)/((k:ℚ)+1)))
  have habs : |rationalGamma k*rationalAlpha k| ≤ 4 := abs_le.mpr ⟨by linarith [ha.1],ha.2⟩
  have hdiff : |rationalGamma k*((k:ℚ)/((k:ℚ)+1))-rationalGamma k*rationalAlpha k| ≤ 4 :=
    abs_le.mpr ⟨by linarith [ha.2,hb.1],by linarith [hb.2,ha.1]⟩
  have hp := mul_le_mul_of_nonneg_left (add_le_add habs hdiff) (sq_nonneg (k:ℚ))
  nlinarith

theorem rationalStepInverse_mass {k : ℕ} (hk : 2 ≤ k) (g : Fin k → ℚ) (hg : g ≠ 0) :
    mMass (rationalStepInverse g) ≤ 4*(k:ℚ)^2 := by
  obtain ⟨ha,hb⟩ := rationalStep_eigen_bounds k hk
  let a := rationalGamma k*rationalAlpha k
  let b := rationalGamma k*((k:ℚ)/((k:ℚ)+1))
  have ha0 : 0 < a := by dsimp [a]; linarith [ha.1]
  have hb0 : 0 < b := by dsimp [b]; linarith [hb.1]
  have hai : 0 ≤ a⁻¹ := inv_nonneg.mpr ha0.le
  have hbi : 0 ≤ b⁻¹ := inv_nonneg.mpr hb0.le
  have hai1 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha.1
  have hbi2 : b⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hb0).mpr (by dsimp [b]; linarith [hb.1])
  have haa : |a⁻¹| ≤ 1 := by rw [abs_of_nonneg hai]; exact hai1
  have hbb : |b⁻¹-a⁻¹| ≤ 3 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h := factorInverse_mass g hg a b
  have hp := mul_le_mul_of_nonneg_left (add_le_add haa hbb) (sq_nonneg (k:ℚ))
  change mMass (factorInverse g a b) ≤ _
  nlinarith

theorem rationalNext_inverse_mass {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℚ)
    (L K Q : Matrix (Fin k) (Fin k) ℚ) (hKL : K*L=1)
    (hg : a ᵥ* L ≠ 0) (hQ : Q*rationalNextMatrix a L=1) :
    mMass Q ≤ 4*(k:ℚ)^2*mMass K := by
  let U := rationalStepInverse (a ᵥ* L)
  have hLK : L*K=1 := mul_eq_one_comm.mp hKL
  have hTU := (rationalStep_inverse_spec hk (a ᵥ* L) hg).1
  have hR : rationalNextMatrix a L*(U*K)=1 := by
    dsimp [rationalNextMatrix,U]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (rationalStepMatrix (a ᵥ* L)) _ _,hTU,Matrix.one_mul,hLK]
  have he : Q=U*K := by
    calc Q = Q*1 := (Matrix.mul_one Q).symm
      _ = Q*(rationalNextMatrix a L*(U*K)) := by rw [hR]
      _ = (Q*rationalNextMatrix a L)*(U*K) := (Matrix.mul_assoc _ _ _).symm
      _ = U*K := by rw [hQ,Matrix.one_mul]
  rw [he]
  exact (mMass_mul U K).trans (mul_le_mul_of_nonneg_right
    (rationalStepInverse_mass hk (a ᵥ* L) hg) (mMass_nonneg K))

end PNPMission.Ellipsoid
