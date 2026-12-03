/- Polynomial representation bounds for denominator-cleared determinants.
Determinants occur only in proof/specification; this adds no determinant call
to the executable elimination or inverse routines. -/
import Theorems.Lemmas.RationalArithmeticBounds
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

namespace PNPMission.RationalArithmeticBounds

/-- A common denominator for every entry, with no search or lcm required. -/
def matrixDen {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : ℕ :=
  ∏ i, ∏ j, (A i j).den

theorem matrixDen_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : 0 < matrixDen A := by
  unfold matrixDen
  exact Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => (A i j).den_pos))

theorem entry_den_dvd_matrixDen {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    (A i j).den ∣ matrixDen A := by
  exact (Finset.dvd_prod_of_mem (fun j => (A i j).den) (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ j, (A i j).den) (Finset.mem_univ i))

theorem matrixDen_size {n B : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j, Bound (A i j) B) : matrixDen A ≤ 2^(n*n*B) := by
  calc
    matrixDen A ≤ ∏ _i : Fin n, ∏ _j : Fin n, (2:ℕ)^B := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro i _
      exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => (hA i j).2)
    _ = ((2^B)^n)^n := by simp
    _ = _ := by rw [← pow_mul,← pow_mul]; congr 1 <;> ring

/-- Integer entries obtained by clearing the shared denominator. -/
def clearedMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (A i j).num * (matrixDen A / (A i j).den : ℕ)

theorem clearedMatrix_cast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    (clearedMatrix A).map (fun z : ℤ => (z:ℚ)) = (matrixDen A:ℚ) • A := by
  ext i j
  simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,clearedMatrix,Int.cast_mul,Int.cast_natCast]
  change ((A i j).num:ℚ) * ((matrixDen A / (A i j).den:ℕ):ℚ) = (matrixDen A:ℚ)*A i j
  rw [Nat.cast_div (entry_den_dvd_matrixDen A i j) (by exact_mod_cast (A i j).den_ne_zero)]
  rw [div_eq_mul_inv]
  have hq := Rat.num_div_den (A i j)
  calc
    ((A i j).num:ℚ) * ((matrixDen A:ℚ) * ((A i j).den:ℚ)⁻¹) =
      (matrixDen A:ℚ) * (((A i j).num:ℚ) / ((A i j).den:ℚ)) := by ring
    _ = _ := by rw [hq]

theorem clearedMatrix_entry_size {n B : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j, Bound (A i j) B) (i j : Fin n) :
    (clearedMatrix A i j).natAbs ≤ 2^(B+n*n*B) := by
  simp only [clearedMatrix,Int.natAbs_mul,Int.natAbs_natCast]
  calc
    (A i j).num.natAbs * (matrixDen A / (A i j).den) ≤
      2^B * matrixDen A := Nat.mul_le_mul (hA i j).1 (Nat.div_le_self _ _)
    _ ≤ 2^B * 2^(n*n*B) := Nat.mul_le_mul_left _ (matrixDen_size A hA)
    _ = _ := (pow_add _ _ _).symm

theorem factorial_binary_bound (n : ℕ) : n.factorial ≤ 2^(n*n) := by
  calc
    n.factorial ≤ n^n := Nat.factorial_le_pow n
    _ ≤ (2^n)^n := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self)) n
    _ = _ := (pow_mul _ _ _).symm

theorem integer_det_size {n H : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ)
    (hZ : ∀ i j, (Z i j).natAbs ≤ 2^H) :
    Z.det.natAbs ≤ 2^(n*n+n*H) := by
  have hh : |Z.det| ≤ (n.factorial:ℤ) * (2^H:ℤ)^n := by
    simpa [AbsoluteValue.abs,nsmul_eq_mul] using
      (Matrix.det_le (A := Z) (abv := (AbsoluteValue.abs : AbsoluteValue ℤ ℤ)) (x := (2^H:ℤ))
        (fun i j => by
          change |Z i j| ≤ (2:ℤ)^H
          rw [← Int.natCast_natAbs]
          exact_mod_cast hZ i j))
  have hn : Z.det.natAbs ≤ n.factorial*(2^H)^n := by
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_natAbs,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hh
  calc
    Z.det.natAbs ≤ n.factorial*(2^H)^n := hn
    _ ≤ 2^(n*n)*(2^H)^n := Nat.mul_le_mul_right _ (factorial_binary_bound n)
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1 <;> ring

/-- Determinant identity for a single shared denominator. -/
theorem det_eq_cleared_div {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    A.det = ((clearedMatrix A).det:ℚ) / (matrixDen A:ℚ)^n := by
  have he := congrArg Matrix.det (clearedMatrix_cast A)
  rw [Matrix.det_smul,Fintype.card_fin] at he
  have hm : ((clearedMatrix A).map (fun z : ℤ => (z:ℚ))).det =
      ((clearedMatrix A).det:ℚ) := by exact (Int.cast_det _).symm
  rw [hm] at he
  have hd : (matrixDen A:ℚ)^n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt (matrixDen_pos A)))
  apply (eq_div_iff hd).mpr
  simpa only [mul_comm] using he.symm

/-- Polynomial in dimension and the input entry exponent, without summing
independently reduced Leibniz terms with unrelated denominators. -/
theorem rational_det_size {n B : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j, Bound (A i j) B) :
    Bound A.det (n*n+n*(B+n*n*B)+n*n*n*B) := by
  have hz : Bound (((clearedMatrix A).det:ℤ):ℚ) (n*n+n*(B+n*n*B)) := by
    constructor
    · simpa using integer_det_size (clearedMatrix A) (clearedMatrix_entry_size A hA)
    · simpa using (Nat.one_le_two_pow : 1 ≤ 2^(n*n+n*(B+n*n*B)))
  have hd := pow_bound (natCast_bound (matrixDen A) (n*n*B) (matrixDen_size A hA)) n
  rw [det_eq_cleared_div]
  convert div_bound hz hd using 1 <;> ring

theorem submatrix_det_size {n r B : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j, Bound (A i j) B) (rows cols : Fin r → Fin n) :
    Bound (A.submatrix rows cols).det (r*r+r*(B+r*r*B)+r*r*r*B) := by
  exact rational_det_size _ (fun i j => hA (rows i) (cols j))

/-- Uniform polynomial size for ratios of minors, as needed by elimination
invariants. This theorem does not assert that a recursive state has that form. -/
theorem minor_ratio_size {n r s B : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j, Bound (A i j) B) (rows cols : Fin r → Fin n)
    (rows' cols' : Fin s → Fin n) :
    Bound ((A.submatrix rows cols).det / (A.submatrix rows' cols').det)
      ((r*r+r*(B+r*r*B)+r*r*r*B)+(s*s+s*(B+s*s*B)+s*s*s*B)) := by
  exact div_bound (submatrix_det_size A hA rows cols) (submatrix_det_size A hA rows' cols')

theorem rational_det_encoding_size {n B : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j, Bound (A i j) B) :
    (PNPMission.BHPZLink.ratBits A.det).length ≤
      4*(n*n+n*(B+n*n*B)+n*n*n*B)+7 := by
  exact ratBits_bound (rational_det_size A hA)

end PNPMission.RationalArithmeticBounds
