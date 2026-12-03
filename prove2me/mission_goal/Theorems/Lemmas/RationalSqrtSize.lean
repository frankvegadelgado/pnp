/- Polynomial size bounds for the actual integer square-root construction.
No statement here constructs a polynomial-time TM2 machine. -/
import Theorems.Lemmas.RationalArithmeticBounds
import Theorems.Lemmas.RationalSqrt

open PNPMission.RationalArithmeticBounds
namespace PNPMission.RationalSqrt

theorem precision_argument_bound {q eps : ℚ} {B E : ℕ} (hq : Bound q B) (he : Bound eps E) :
    Bound ((q+1)/(eps*q)) (2*B+E+1) := by
  have hh := div_bound (add_bound hq one_bound) (mul_bound he hq)
  convert hh using 1 <;> ring

theorem precision_size_bound {q eps : ℚ} {B E : ℕ} (hq : Bound q B) (he : Bound eps E) :
    precision q eps ≤ 2^(2*B+E+2) := by
  have hc := ceil_bound (precision_argument_bound hq he)
  have hp : (1:ℕ) ≤ 2^(2*B+E+1) := Nat.one_le_two_pow
  unfold precision
  have hh : (2:ℕ)^(2*B+E+2)=2^(2*B+E+1)*2 := by
    rw [show 2*B+E+2=(2*B+E+1)+1 by omega,pow_succ]
  rw [hh]
  omega

/-- Bounds the integer radicand, its computed numerator and denominator. -/
theorem upperSqrt_work_bounds (q : ℚ) (B scale S : ℕ) (hq : Bound q B) (hs : scale ≤ 2^S) :
    q.num.toNat*q.den*scale^2 ≤ 2^(2*B+2*S) ∧
    Nat.sqrt (q.num.toNat*q.den*scale^2)+1 ≤ 2^(2*B+2*S+1) ∧
    q.den*scale ≤ 2^(B+S) := by
  have ht : q.num.toNat ≤ q.num.natAbs := by
    have hh := Int.toNat_add_toNat_neg_eq_natAbs q.num
    omega
  have hT : q.num.toNat*q.den*scale^2 ≤ 2^(2*B+2*S) := by
    calc q.num.toNat*q.den*scale^2 ≤ (2^B*2^B)*(2^S)^2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (ht.trans hq.1) hq.2)
            (pow_le_pow_left₀ (Nat.zero_le scale) hs 2)
      _ = _ := by rw [← pow_add,← pow_mul,← pow_add]; congr 1; ring
  have hp : (1:ℕ) ≤ 2^(2*B+2*S) := Nat.one_le_two_pow
  refine ⟨hT,?_,?_⟩
  · have hh := Nat.sqrt_le_self (q.num.toNat*q.den*scale^2)
    have he : (2:ℕ)^(2*B+2*S+1)=2^(2*B+2*S)*2 := pow_succ _ _
    rw [he]
    omega
  · calc q.den*scale ≤ 2^B*2^S := Nat.mul_le_mul hq.2 hs
      _ = _ := (pow_add _ _ _).symm

theorem upperSqrt_size_bound (q : ℚ) (B scale S : ℕ) (hq : Bound q B)
    (hscale : 0 < scale) (hs : scale ≤ 2^S) : Bound (upperSqrt q scale) (2*B+2*S+1) := by
  obtain ⟨hT,hn,hd⟩ := upperSqrt_work_bounds q B scale S hq hs
  have he : upperSqrt q scale=mkRat ((Nat.sqrt (q.num.toNat*q.den*scale^2)+1:ℕ):ℤ) (q.den*scale) := by
    rw [Rat.mkRat_eq_div]
    simp only [upperSqrt,Int.cast_natCast]
  rw [he]
  apply mkRat_bound _ _ _ (Nat.mul_pos q.den_pos hscale)
  · simpa only [Int.natAbs_natCast] using hn
  · exact hd.trans (pow_le_pow_right₀ (by norm_num) (by omega))

theorem relativeUpperSqrt_work_bounds {q eps : ℚ} {B E : ℕ} (hq : Bound q B) (he : Bound eps E) :
    q.num.toNat*q.den*(precision q eps)^2 ≤ 2^(6*B+2*E+4) ∧
    Nat.sqrt (q.num.toNat*q.den*(precision q eps)^2)+1 ≤ 2^(6*B+2*E+5) ∧
    q.den*precision q eps ≤ 2^(3*B+E+2) := by
  have hh := upperSqrt_work_bounds q B (precision q eps) (2*B+E+2) hq (precision_size_bound hq he)
  have h1 : 2*B+2*(2*B+E+2)=6*B+2*E+4 := by ring
  have h2 : 2*B+2*(2*B+E+2)+1=6*B+2*E+5 := by ring
  have h3 : B+(2*B+E+2)=3*B+E+2 := by ring
  simpa only [h1,h2,h3] using hh

/-- All inputs, including zero and negative q, satisfy this representation bound.
The analytic approximation theorem has its separate positivity hypotheses. -/
theorem relativeUpperSqrt_size_bound {q eps : ℚ} {B E : ℕ} (hq : Bound q B) (he : Bound eps E) :
    Bound (relativeUpperSqrt q eps) (6*B+2*E+5) := by
  have hh := upperSqrt_size_bound q B (precision q eps) (2*B+E+2) hq
    (precision_pos q eps) (precision_size_bound hq he)
  change Bound (upperSqrt q (precision q eps)) _
  convert hh using 1 <;> ring

end PNPMission.RationalSqrt
