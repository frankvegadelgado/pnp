/- Exact projector algebra and bounds independent of the cut normal.
These lemmas do not assert a bit bound for Gaussian elimination or a TM2 machine. -/
import Theorems.Lemmas.RationalMatrixMass

open Matrix PNPMission.RationalMatrixMass
namespace PNPMission.RationalProjector

def projector {k : ℕ} (g : Fin k → ℚ) : Matrix (Fin k) (Fin k) ℚ :=
  (g ⬝ᵥ g)⁻¹ • vecMulVec g g

theorem dot_self_pos {k : ℕ} (g : Fin k → ℚ) (hg : g ≠ 0) : 0 < g ⬝ᵥ g :=
  lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (g i)))
    (fun h => hg (dotProduct_self_eq_zero.mp h.symm))

theorem projector_mul {k : ℕ} (g : Fin k → ℚ) (hg : g ≠ 0) : projector g*projector g=projector g := by
  have hs := (dot_self_pos g hg).ne'
  have ho : vecMulVec g g*vecMulVec g g=(g ⬝ᵥ g) • vecMulVec g g := by
    rw [Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul]
  unfold projector
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,ho,smul_smul]
  congr 1
  field_simp

theorem projector_entry {k : ℕ} (g : Fin k → ℚ) (hg : g ≠ 0) (i j : Fin k) :
    |projector g i j| ≤ 1 := by
  have hs := dot_self_pos g hg
  have hi : g i*g i ≤ g ⬝ᵥ g := Finset.single_le_sum
    (fun l _ => mul_self_nonneg (g l)) (Finset.mem_univ i)
  have hj : g j*g j ≤ g ⬝ᵥ g := Finset.single_le_sum
    (fun l _ => mul_self_nonneg (g l)) (Finset.mem_univ j)
  have hp : |g i*g j| ≤ g ⬝ᵥ g := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (g i-g j),sq_nonneg (g i+g j)]
  change |(g ⬝ᵥ g)⁻¹*(g i*g j)| ≤ 1
  rw [abs_mul,abs_of_pos (inv_pos.mpr hs)]
  calc (g ⬝ᵥ g)⁻¹*|g i*g j| ≤ (g ⬝ᵥ g)⁻¹*(g ⬝ᵥ g) :=
        mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hs.le)
    _ = 1 := inv_mul_cancel₀ hs.ne'

def factor {k : ℕ} (g : Fin k → ℚ) (a b : ℚ) : Matrix (Fin k) (Fin k) ℚ :=
  a • (1:Matrix (Fin k) (Fin k) ℚ)+(b-a) • projector g

def factorInverse {k : ℕ} (g : Fin k → ℚ) (a b : ℚ) : Matrix (Fin k) (Fin k) ℚ :=
  a⁻¹ • (1:Matrix (Fin k) (Fin k) ℚ)+(b⁻¹-a⁻¹) • projector g

theorem factor_mul_inverse {k : ℕ} (g : Fin k → ℚ) (hg : g ≠ 0) (a b : ℚ)
    (ha : a ≠ 0) (hb : b ≠ 0) : factor g a b*factorInverse g a b=1 := by
  have hc : a*(b⁻¹-a⁻¹)+(b-a)*a⁻¹+(b-a)*(b⁻¹-a⁻¹)=0 := by
    field_simp
    ring
  calc factor g a b*factorInverse g a b = (a*a⁻¹) • (1:Matrix (Fin k) (Fin k) ℚ)+
      (a*(b⁻¹-a⁻¹)+(b-a)*a⁻¹+(b-a)*(b⁻¹-a⁻¹)) • projector g := by
        unfold factor factorInverse
        simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
          Matrix.one_mul,Matrix.mul_one,smul_smul,projector_mul g hg]
        module
    _ = 1 := by rw [mul_inv_cancel₀ ha,hc,one_smul,zero_smul,add_zero]

theorem inverse_mul_factor {k : ℕ} (g : Fin k → ℚ) (hg : g ≠ 0) (a b : ℚ)
    (ha : a ≠ 0) (hb : b ≠ 0) : factorInverse g a b*factor g a b=1 :=
  mul_eq_one_comm.mp (factor_mul_inverse g hg a b ha hb)

theorem factor_mass {k : ℕ} (g : Fin k → ℚ) (hg : g ≠ 0) (a b : ℚ) :
    mMass (factor g a b) ≤ (k:ℚ)^2*(|a|+|b-a|) := by
  apply mMass_entry_bound
  intro i j
  have hid : |(1:Matrix (Fin k) (Fin k) ℚ) i j| ≤ 1 := by
    by_cases h : i=j <;> simp [Matrix.one_apply,h]
  calc |factor g a b i j| ≤ |a| * |(1:Matrix (Fin k) (Fin k) ℚ) i j|+
        |b-a| * |projector g i j| := by
          simpa only [factor,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,abs_mul] using
            abs_add_le (a*(1:Matrix (Fin k) (Fin k) ℚ) i j) ((b-a)*projector g i j)
    _ ≤ |a| *1+|b-a| *1 := add_le_add
      (mul_le_mul_of_nonneg_left hid (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (projector_entry g hg i j) (abs_nonneg _))
    _ = _ := by ring

theorem factorInverse_mass {k : ℕ} (g : Fin k → ℚ) (hg : g ≠ 0) (a b : ℚ) :
    mMass (factorInverse g a b) ≤ (k:ℚ)^2*(|a⁻¹|+|b⁻¹-a⁻¹|) :=
  factor_mass g hg a⁻¹ b⁻¹

theorem mass_smul {k : ℕ} (r : ℚ) (A : Matrix (Fin k) (Fin k) ℚ) :
    mMass (r • A)=|r| *mMass A := by
  simp only [mMass,Matrix.smul_apply,smul_eq_mul,abs_mul,Finset.mul_sum]

end PNPMission.RationalProjector
