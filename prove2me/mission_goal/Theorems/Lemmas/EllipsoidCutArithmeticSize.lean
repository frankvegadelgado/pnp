/- Polynomial representation bounds for raw rational cut arithmetic, given
bounds on its input center, factor and normal. Oracle and elimination temporaries
and polynomial-time TM2 implementations are not asserted here. -/
import Theorems.Lemmas.RationalSqrtSize

open Matrix PNPMission.RationalArithmeticBounds PNPMission.RationalSqrt
namespace PNPMission.Ellipsoid

theorem rational_sum_prefix_size (L : List ℚ) (B : ℕ) (h : ∀ q ∈ L,Bound q B) (n : ℕ) :
    Bound (L.take n).sum (L.length*(B+1)) :=
  (list_sum_bound (L.take n) B (fun q hq => h q (List.mem_of_mem_take hq))).mono
    (Nat.mul_le_mul_right (B+1) (List.length_take_le' n L))

theorem dimension_bound (k : ℕ) : Bound (k:ℚ) k :=
  natCast_bound k k (by exact_mod_cast nat_cast_le_two_pow k)

theorem rationalMu_size (k : ℕ) : Bound (rationalMu k) (2*k+3) := by
  have hh := inv_bound (mul_bound (natCast_bound 8 3 (by norm_num)) (pow_bound (dimension_bound k) 2))
  change Bound (1/(8*(k:ℚ)^2)) _
  simpa only [one_div,Nat.cast_ofNat,show 3+2*k=2*k+3 by omega] using hh

theorem normTolerance_size (k : ℕ) : Bound (rationalMu k/16) (2*k+7) := by
  have hh := div_bound (rationalMu_size k) (natCast_bound 16 4 (by norm_num))
  convert hh using 1 <;> ring

theorem rationalGamma_size (k : ℕ) : Bound (rationalGamma k) (2*k+6) := by
  have hh := add_bound one_bound (div_bound (rationalMu_size k) (natCast_bound 4 2 (by norm_num)))
  change Bound (1+rationalMu k/4) _
  convert hh using 1 <;> ring

theorem rationalBeta_size (k : ℕ) : Bound ((k:ℚ)/((k:ℚ)+1)) (2*k+1) := by
  have hh := div_bound (dimension_bound k) (add_bound (dimension_bound k) one_bound)
  convert hh using 1 <;> ring

theorem rationalAlpha_size (k : ℕ) : Bound (rationalAlpha k) (28*k+25) := by
  have hk2 := pow_bound (dimension_bound k) 2
  have hq := div_bound hk2 (sub_bound hk2 one_bound)
  have hh := relativeUpperSqrt_size_bound hq (normTolerance_size k)
  change Bound (relativeUpperSqrt ((k:ℚ)^2/((k:ℚ)^2-1)) (rationalMu k/16)) _
  convert hh using 1 <;> ring

theorem dotSelf_size {k : ℕ} (g : Fin k → ℚ) (G : ℕ) (hg : ∀ i,Bound (g i) G) :
    Bound (g ⬝ᵥ g) (k*(2*G+1)) := by
  have hh := fin_sum_bound (fun i => g i*g i) (2*G) (by
    intro i
    simpa only [two_mul] using mul_bound (hg i) (hg i))
  exact hh

def normalNormBits (k G : ℕ) := 6*(k*(2*G+1))+4*k+19

theorem normUpper_size {k : ℕ} (g : Fin k → ℚ) (G : ℕ) (hg : ∀ i,Bound (g i) G) :
    Bound (normUpper g) (normalNormBits k G) := by
  have hh := relativeUpperSqrt_size_bound (dotSelf_size g G hg) (normTolerance_size k)
  change Bound (relativeUpperSqrt (g ⬝ᵥ g) (rationalMu k/16)) _
  convert hh using 1 <;> unfold normalNormBits <;> ring

def stepMatrixBits (k G : ℕ) := k*(2*G+1)+2*G+60*k+59
def stepShiftBits (k G : ℕ) := 6*(k*(2*G+1))+5*k+G+20

theorem rationalStepMatrix_size {k : ℕ} (g : Fin k → ℚ) (G : ℕ) (hg : ∀ i,Bound (g i) G) :
    ∀ i j,Bound (rationalStepMatrix g i j) (stepMatrixBits k G) := by
  intro i j
  have hd : Bound ((1:Matrix (Fin k) (Fin k) ℚ) i j) 0 := by
    by_cases h : i=j
    · simpa only [Matrix.one_apply,if_pos h] using one_bound
    · simpa only [Matrix.one_apply,if_neg h] using zero_bound
  have h1 := mul_bound (rationalAlpha_size k) hd
  have h2 := mul_bound (div_bound (sub_bound (rationalBeta_size k) (rationalAlpha_size k)) (dotSelf_size g G hg))
    (mul_bound (hg i) (hg j))
  have hh := mul_bound (rationalGamma_size k) (add_bound h1 h2)
  simp only [rationalStepMatrix,Matrix.smul_apply,Matrix.add_apply,Matrix.vecMulVec_apply,smul_eq_mul]
  convert hh using 1 <;> unfold stepMatrixBits <;> ring

theorem rationalStepShift_size {k : ℕ} (g : Fin k → ℚ) (G : ℕ) (hg : ∀ i,Bound (g i) G) :
    ∀ i,Bound (rationalStepShift g i) (stepShiftBits k G) := by
  intro i
  have hh := mul_bound (neg_bound (inv_bound (mul_bound (add_bound (dimension_bound k) one_bound)
    (normUpper_size g G hg)))) (hg i)
  simp only [rationalStepShift,Pi.smul_apply,smul_eq_mul,one_div]
  convert hh using 1 <;> unfold stepShiftBits normalNormBits <;> ring

theorem vecMul_size {k : ℕ} (a : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ) (A B : ℕ)
    (ha : ∀ i,Bound (a i) A) (hL : ∀ i j,Bound (L i j) B) :
    ∀ j,Bound ((a ᵥ* L) j) (k*(A+B+1)) := by
  intro j
  exact fin_sum_bound (fun i => a i*L i j) (A+B) (fun i => mul_bound (ha i) (hL i j))

theorem matrixMul_size {k : ℕ} (L T : Matrix (Fin k) (Fin k) ℚ) (B H : ℕ)
    (hL : ∀ i j,Bound (L i j) B) (hT : ∀ i j,Bound (T i j) H) :
    ∀ i j,Bound ((L*T) i j) (k*(B+H+1)) := by
  intro i j
  exact fin_sum_bound (fun l => L i l*T l j) (B+H) (fun l => mul_bound (hL i l) (hT l j))

theorem mulVec_size {k : ℕ} (L : Matrix (Fin k) (Fin k) ℚ) (v : Fin k → ℚ) (B H : ℕ)
    (hL : ∀ i j,Bound (L i j) B) (hv : ∀ i,Bound (v i) H) :
    ∀ i,Bound ((L *ᵥ v) i) (k*(B+H+1)) := by
  intro i
  exact fin_sum_bound (fun j => L i j*v j) (B+H) (fun j => mul_bound (hL i j) (hv j))

def nextFactorBits (k A B : ℕ) := k*(B+stepMatrixBits k (k*(A+B+1))+1)
def nextCenterBits (k A B C : ℕ) := C+k*(B+stepShiftBits k (k*(A+B+1))+1)+1

theorem rationalNextMatrix_size {k : ℕ} (a : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ)
    (A B : ℕ) (ha : ∀ i,Bound (a i) A) (hL : ∀ i j,Bound (L i j) B) :
    ∀ i j,Bound (rationalNextMatrix a L i j) (nextFactorBits k A B) :=
  matrixMul_size L (rationalStepMatrix (a ᵥ* L)) B _ hL
    (rationalStepMatrix_size (a ᵥ* L) _ (vecMul_size a L A B ha hL))

theorem rationalNextCenter_size {k : ℕ} (c a : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ)
    (A B C : ℕ) (ha : ∀ i,Bound (a i) A) (hL : ∀ i j,Bound (L i j) B)
    (hc : ∀ i,Bound (c i) C) :
    ∀ i,Bound (rationalNextCenter c a L i) (nextCenterBits k A B C) := by
  intro i
  exact add_bound (hc i) (mulVec_size L (rationalStepShift (a ᵥ* L)) B _ hL
    (rationalStepShift_size (a ᵥ* L) _ (vecMul_size a L A B ha hL)) i)

/-- Connects the temporary-value bounds to the actual mission encoding of
input values. No arithmetic-size hypothesis stronger than those lengths is used. -/
theorem rationalNext_from_encoded_inputs {k : ℕ} (c a : Fin k → ℚ)
    (L : Matrix (Fin k) (Fin k) ℚ) (A B C : ℕ)
    (ha : ∀ i,(PNPMission.BHPZLink.ratBits (a i)).length ≤ A)
    (hL : ∀ i j,(PNPMission.BHPZLink.ratBits (L i j)).length ≤ B)
    (hc : ∀ i,(PNPMission.BHPZLink.ratBits (c i)).length ≤ C) :
    (∀ i j,(PNPMission.BHPZLink.ratBits (rationalNextMatrix a L i j)).length ≤ 4*nextFactorBits k A B+7) ∧
    (∀ i,(PNPMission.BHPZLink.ratBits (rationalNextCenter c a L i)).length ≤ 4*nextCenterBits k A B C+7) := by
  constructor
  · intro i j
    exact ratBits_bound (rationalNextMatrix_size a L A B
      (fun i => bound_of_ratBits_length (ha i)) (fun i j => bound_of_ratBits_length (hL i j)) i j)
  · intro i
    exact ratBits_bound (rationalNextCenter_size c a L A B C
      (fun i => bound_of_ratBits_length (ha i)) (fun i j => bound_of_ratBits_length (hL i j))
      (fun i => bound_of_ratBits_length (hc i)) i)

end PNPMission.Ellipsoid
