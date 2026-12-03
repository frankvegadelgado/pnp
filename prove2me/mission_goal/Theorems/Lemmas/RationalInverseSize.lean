/- Polynomial output size for the implemented rational inverse. This uses
adjugates in proofs only; it does not bound Gauss-Jordan's internal states. -/
import Theorems.Lemmas.RationalDeterminantSize
import Theorems.Lemmas.RationalGaussJordanComplete

namespace PNPMission.RationalArithmeticBounds

theorem adjugate_entry_size {n B : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j, Bound (A i j) B) (i j : Fin n) :
    Bound (A.adjugate i j) (n*n+n*(B+n*n*B)+n*n*n*B) := by
  rw [Matrix.adjugate_apply]
  apply rational_det_size
  intro p q
  by_cases hp : p=j
  · subst p
    simp only [Matrix.updateRow_self]
    by_cases hq : q=i
    · subst q
      simpa using one_bound.mono (Nat.zero_le B)
    · simpa [Pi.single_apply,hq] using zero_bound.mono (Nat.zero_le B)
  · simpa [Matrix.updateRow_apply,hp] using hA p q

theorem matrix_inverse_entry_size {n B : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j, Bound (A i j) B) (i j : Fin n) :
    Bound (A⁻¹ i j) (2*(n*n+n*(B+n*n*B)+n*n*n*B)) := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv]
  change Bound (A.det⁻¹*A.adjugate i j) _
  convert mul_bound (inv_bound (rational_det_size A hA)) (adjugate_entry_size A hA i j) using 1 <;> ring

/-- A bound on the actual Gauss-Jordan result, conditional only on its
successful return and the original input entry sizes. -/
theorem gaussJordan_output_size {n B : ℕ} (A K : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j, Bound (A i j) B) (hK : RationalGaussJordan.inverse A=some K) :
    ∀ i j, Bound (K i j) (2*(n*n+n*(B+n*n*B)+n*n*n*B)) := by
  have he : A⁻¹=K := Matrix.inv_eq_right_inv (RationalGaussJordan.inverse_some A K hK).1
  intro i j
  rw [← he]
  exact matrix_inverse_entry_size A hA i j

theorem gaussJordan_output_encoding_size {n B : ℕ} (A K : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j, Bound (A i j) B) (hK : RationalGaussJordan.inverse A=some K) :
    ∀ i j, (PNPMission.BHPZLink.ratBits (K i j)).length ≤
      8*(n*n+n*(B+n*n*B)+n*n*n*B)+7 := by
  intro i j
  convert ratBits_bound (gaussJordan_output_size A K hA hK i j) using 1 <;> ring

end PNPMission.RationalArithmeticBounds
