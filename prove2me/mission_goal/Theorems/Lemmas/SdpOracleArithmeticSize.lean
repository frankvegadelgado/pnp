/- Representation bounds for actual oracle arithmetic. The Schur estimate is
one step only: iterating it does not establish polynomial elimination size. -/
import Theorems.Lemmas.RationalArithmeticBounds
import Theorems.Lemmas.SdpAffineChart

namespace PNPMission.RationalPsd
open RationalArithmeticBounds

theorem tail_size {n B : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hA : ∀ i j, Bound (A i j) B) : ∀ i j, Bound (tail A i j) B := by
  intro i j
  exact hA i.succ j.succ

theorem schur_product_size {n B : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hA : ∀ i j, Bound (A i j) B) (i j : Fin n) :
    Bound (A 0 i.succ*A 0 j.succ/A 0 0) (3*B) := by
  convert div_bound (mul_bound (hA 0 i.succ) (hA 0 j.succ)) (hA 0 0) using 1 <;> ring

theorem schur_size {n B : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hA : ∀ i j, Bound (A i j) B) : ∀ i j, Bound (schur A i j) (4*B+1) := by
  intro i j
  dsimp only [schur]
  convert sub_bound (hA i.succ j.succ) (schur_product_size A hA i j) using 1 <;> ring

theorem rowDot_size {n B V : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (v : Fin n → ℚ) (hA : ∀ i j, Bound (A i j) B) (hv : ∀ i, Bound (v i) V) :
    Bound (rowDot A v) (n*(B+V+1)) := by
  exact fin_sum_bound _ _ (fun j => mul_bound (hA 0 j.succ) (hv j))

theorem lifted_witness_head_size {n B V : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (v : Fin n → ℚ)
    (hA : ∀ i j, Bound (A i j) B) (hv : ∀ i, Bound (v i) V) :
    Bound (-rowDot A v/A 0 0) (n*(B+V+1)+B) := by
  exact div_bound (neg_bound (rowDot_size A v hA hv)) (hA 0 0)

theorem lifted_witness_size {n B V : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (v : Fin n → ℚ)
    (hA : ∀ i j, Bound (A i j) B) (hv : ∀ i, Bound (v i) V) :
    ∀ i : Fin (n+1), Bound ((Fin.cons (-rowDot A v/A 0 0) v : Fin (n+1) → ℚ) i) (n*(B+V+1)+B+V) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (lifted_witness_head_size A v hA hv).mono (by omega)
  · exact (hv j).mono (by omega)

theorem zero_pivot_witness_head_size {n B : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hA : ∀ i j, Bound (A i j) B) (j : Fin n) :
    Bound (-(A j.succ j.succ+1)/(2*A 0 j.succ)) (2*B+2) := by
  have htwo : Bound (2:ℚ) 1 := by norm_num [Bound]
  convert div_bound (neg_bound (add_bound (hA j.succ j.succ) one_bound))
    (mul_bound htwo (hA 0 j.succ)) using 1 <;> ring

theorem quad_size {n B V : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (v : Fin n → ℚ) (hA : ∀ i j, Bound (A i j) B) (hv : ∀ i, Bound (v i) V) :
    Bound (quad A v) (n*(V+n*(B+V+1)+1)) := by
  apply fin_sum_bound
  intro i
  exact mul_bound (hv i) (fin_sum_bound _ _ (fun j => mul_bound (hA i j) (hv j)))

theorem shift_size {n B E : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (eps : ℚ)
    (hA : ∀ i j, Bound (A i j) B) (he : Bound eps E) :
    ∀ i j, Bound (shift A eps i j) (B+E+1) := by
  intro i j
  by_cases h : i=j
  · subst j
    simpa [shift] using add_bound (hA i i) he
  · simpa [shift,Matrix.one_apply,h] using (hA i j).mono (by omega)

theorem affine_eval_size {n B C D : ℕ} (H : AffineCut n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hH : ∀ i j, Bound (H.coeff i j) C)
    (hb : Bound H.bias D) (hA : ∀ i j, Bound (A i j) B) :
    Bound (H.eval A) (n*(n*(C+B+1)+1)+D+1) := by
  exact add_bound (fin_sum_bound _ _ (fun i =>
    fin_sum_bound _ _ (fun j => mul_bound (hH i j) (hA i j)))) hb

theorem psdCut_coeff_size {n V : ℕ} (eps : ℚ) (v : Fin n → ℚ)
    (hv : ∀ i, Bound (v i) V) :
    ∀ i j, Bound ((psdCut eps v).coeff i j) (2*V) := by
  intro i j
  change Bound (v i*v j) (2*V)
  convert mul_bound (hv i) (hv j) using 1 <;> ring

theorem psdCut_bias_size {n V E : ℕ} (eps : ℚ) (v : Fin n → ℚ)
    (he : Bound eps E) (hv : ∀ i, Bound (v i) V) :
    Bound (psdCut eps v).bias (E+n*(2*V+1)) := by
  exact mul_bound he (fin_sum_bound _ _ (fun i => pow_bound (hv i) 2))

theorem zeroDiag_size {n B : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j, Bound (A i j) B) : ∀ i j, Bound (zeroDiag A i j) B := by
  intro i j
  unfold zeroDiag
  split_ifs
  · exact zero_bound.mono (by omega)
  · exact hA i j

theorem chart_size {n B : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j, Bound (A i j) B) : ∀ i j, Bound (chart A i j) (2*B+2) := by
  intro i j
  unfold chart
  split_ifs
  · exact one_bound.mono (by omega)
  · have htwo : Bound (2:ℚ) 1 := by norm_num [Bound]
    convert div_bound (add_bound (hA i j) (hA j i)) htwo using 1 <;> ring

theorem chartCut_coeff_size {n C : ℕ} (H : AffineCut n)
    (hH : ∀ i j, Bound (H.coeff i j) C) :
    ∀ i j, Bound ((chartCut H).coeff i j) (2*C+2) := by
  intro i j
  have htwo : Bound (2:ℚ) 1 := by norm_num [Bound]
  change Bound ((zeroDiag H.coeff i j+zeroDiag H.coeff j i)/2) (2*C+2)
  convert div_bound (add_bound (zeroDiag_size H.coeff hH i j)
    (zeroDiag_size H.coeff hH j i)) htwo using 1 <;> ring

theorem chartCut_bias_size {n C D : ℕ} (H : AffineCut n)
    (hH : ∀ i j, Bound (H.coeff i j) C) (hb : Bound H.bias D) :
    Bound (chartCut H).bias (D+n*(C+1)+1) := by
  exact add_bound hb (fin_sum_bound _ _ (fun i => hH i i))

/-- The actual chart pullback of a PSD witness cut. Its witness input size
remains an input to this local estimate, not a conclusion about elimination. -/
theorem chart_psdCut_size {n V E : ℕ} (eps : ℚ) (v : Fin n → ℚ)
    (he : Bound eps E) (hv : ∀ i, Bound (v i) V) :
    (∀ i j, Bound ((chartCut (psdCut eps v)).coeff i j) (4*V+2)) ∧
    Bound (chartCut (psdCut eps v)).bias (E+2*n*(2*V+1)+1) := by
  constructor
  · intro i j
    convert chartCut_coeff_size (psdCut eps v) (psdCut_coeff_size eps v hv) i j using 1 <;> ring
  · convert chartCut_bias_size (psdCut eps v) (psdCut_coeff_size eps v hv)
      (psdCut_bias_size eps v he hv) using 1 <;> ring

end PNPMission.RationalPsd
