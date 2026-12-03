/- Size bounds for reduced rational arithmetic and finite sums.
They bound values and arithmetic operands, not a TM2 implementation. -/
import Theorems.Lemmas.EllipsoidStoredEncoding

open Matrix PNPMission.BHPZLink PNPMission.BHPZLink.SdpRepair
namespace PNPMission.RationalArithmeticBounds

def Bound (q : ℚ) (B : ℕ) : Prop := q.num.natAbs ≤ 2^B ∧ q.den ≤ 2^B

theorem Bound.mono {q : ℚ} {A B : ℕ} (h : Bound q A) (hAB : A ≤ B) : Bound q B := by
  have hp : (2:ℕ)^A ≤ 2^B := pow_le_pow_right₀ (by norm_num) hAB
  exact ⟨h.1.trans hp,h.2.trans hp⟩

theorem zero_bound : Bound 0 0 := by norm_num [Bound]
theorem one_bound : Bound 1 0 := by norm_num [Bound]

theorem natCast_bound (n B : ℕ) (h : n ≤ 2^B) : Bound (n:ℚ) B := by
  constructor
  · simpa using h
  · simpa using (Nat.one_le_two_pow : 1 ≤ 2^B)

theorem neg_bound {q : ℚ} {B : ℕ} (h : Bound q B) : Bound (-q) B := by
  simpa only [Bound,Rat.neg_num,Rat.neg_den,Int.natAbs_neg] using h

theorem inv_bound {q : ℚ} {B : ℕ} (h : Bound q B) : Bound q⁻¹ B := by
  constructor
  · rw [Rat.num_inv,Int.natAbs_mul,Int.natAbs_natCast]
    have hs : q.num.sign.natAbs ≤ 1 := by rw [Int.natAbs_sign]; split_ifs <;> omega
    exact (Nat.mul_le_mul_right q.den hs).trans (by simpa using h.2)
  · rw [Rat.den_inv]
    split_ifs
    · exact Nat.one_le_two_pow
    · exact h.1

theorem mul_bound {q r : ℚ} {A B : ℕ} (hq : Bound q A) (hr : Bound r B) : Bound (q*r) (A+B) := by
  constructor
  · calc (q*r).num.natAbs ≤ q.num.natAbs*r.num.natAbs := rat_mul_num_bound q r
      _ ≤ 2^A*2^B := Nat.mul_le_mul hq.1 hr.1
      _ = _ := (pow_add _ _ _).symm
  · calc (q*r).den ≤ q.den*r.den := rat_mul_den_bound q r
      _ ≤ 2^A*2^B := Nat.mul_le_mul hq.2 hr.2
      _ = _ := (pow_add _ _ _).symm

theorem div_bound {q r : ℚ} {A B : ℕ} (hq : Bound q A) (hr : Bound r B) : Bound (q/r) (A+B) := by
  simpa only [div_eq_mul_inv] using mul_bound hq (inv_bound hr)

theorem add_num_bound (q r : ℚ) :
    (q+r).num.natAbs ≤ q.num.natAbs*r.den+r.num.natAbs*q.den := by
  rw [Rat.num_add]
  exact (Int.natAbs_ediv_le_natAbs _ _).trans (by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using
      Int.natAbs_add_le (q.num*(r.den:ℤ)) (r.num*(q.den:ℤ)))

theorem add_den_bound (q r : ℚ) : (q+r).den ≤ q.den*r.den := by
  rw [Rat.den_add]
  exact Nat.div_le_self _ _

theorem add_bound {q r : ℚ} {A B : ℕ} (hq : Bound q A) (hr : Bound r B) : Bound (q+r) (A+B+1) := by
  have hp : (2:ℕ)^(A+B) ≤ 2^(A+B+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  constructor
  · calc (q+r).num.natAbs ≤ q.num.natAbs*r.den+r.num.natAbs*q.den := add_num_bound q r
      _ ≤ 2^A*2^B+2^B*2^A := Nat.add_le_add (Nat.mul_le_mul hq.1 hr.2) (Nat.mul_le_mul hr.1 hq.2)
      _ = _ := by rw [pow_add,pow_add,pow_succ]; ring
  · exact (add_den_bound q r).trans ((Nat.mul_le_mul hq.2 hr.2).trans (by simpa only [← pow_add] using hp))

theorem sub_bound {q r : ℚ} {A B : ℕ} (hq : Bound q A) (hr : Bound r B) : Bound (q-r) (A+B+1) := by
  simpa only [sub_eq_add_neg] using add_bound hq (neg_bound hr)

theorem pow_bound {q : ℚ} {B : ℕ} (h : Bound q B) (n : ℕ) : Bound (q^n) (n*B) := by
  induction n with
  | zero => simpa using one_bound
  | succ n ih =>
    have hh := mul_bound ih h
    simpa only [pow_succ,Nat.succ_mul] using hh

theorem list_sum_bound (L : List ℚ) (B : ℕ) (h : ∀ q ∈ L,Bound q B) : Bound L.sum (L.length*(B+1)) := by
  induction L with
  | nil => simpa using zero_bound
  | cons q L ih =>
    have hh := add_bound (h q (by simp)) (ih (by intro r hr; exact h r (by simp [hr])))
    simp only [List.sum_cons,List.length_cons]
    convert hh using 1 <;> ring

theorem fin_sum_bound {k : ℕ} (f : Fin k → ℚ) (B : ℕ) (h : ∀ i,Bound (f i) B) :
    Bound (∑ i,f i) (k*(B+1)) := by
  have hh := list_sum_bound (List.ofFn f) B (by
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact h i)
  simpa only [List.sum_ofFn,List.length_ofFn] using hh

theorem abs_le_pow {q : ℚ} {B : ℕ} (h : Bound q B) : |q| ≤ (2:ℚ)^B := by
  have hd : (1:ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hn : |q| *(q.den:ℚ) ≤ (2:ℚ)^B := by
    rw [← PNPMission.Ellipsoid.rat_num_abs_cast]
    exact_mod_cast h.1
  have hh := mul_le_mul_of_nonneg_left hd (abs_nonneg q)
  nlinarith

theorem ceil_bound {q : ℚ} {B : ℕ} (h : Bound q B) : Nat.ceil q ≤ 2^B := by
  apply Nat.ceil_le.mpr
  have hh := (le_abs_self q).trans (abs_le_pow h)
  exact_mod_cast hh

theorem digits_bound {q : ℚ} {B : ℕ} (h : Bound q B) :
    (Nat.digits 2 q.num.natAbs).length ≤ B+1 ∧ (Nat.digits 2 q.den).length ≤ B+1 := by
  have hp : (2:ℕ)^B < 2^(B+1) := by rw [pow_succ]; have hh : 1 ≤ 2^B := Nat.one_le_two_pow; omega
  constructor
  · exact (Nat.digits_length_le_iff (by norm_num) _).mpr (h.1.trans_lt hp)
  · exact (Nat.digits_length_le_iff (by norm_num) _).mpr (h.2.trans_lt hp)

theorem ratBits_bound {q : ℚ} {B : ℕ} (h : Bound q B) : (ratBits q).length ≤ 4*B+7 := by
  obtain ⟨hn,hd⟩ := digits_bound h
  rw [ratBits_length]
  omega

theorem bound_of_ratBits_length {q : ℚ} {B : ℕ} (h : (ratBits q).length ≤ B) : Bound q B := by
  rw [ratBits_length] at h
  have hn : (Nat.digits 2 q.num.natAbs).length ≤ B := by omega
  have hd : (Nat.digits 2 q.den).length ≤ B := by omega
  exact ⟨((Nat.digits_length_le_iff (by norm_num) _).mp hn).le,
    ((Nat.digits_length_le_iff (by norm_num) _).mp hd).le⟩

theorem mkRat_bound (z : ℤ) (d B : ℕ) (hd : 0 < d)
    (hn : z.natAbs ≤ 2^B) (hden : d ≤ 2^B) : Bound (mkRat z d) B := by
  constructor
  · rw [Rat.num_mkRat,if_neg (Nat.ne_of_gt hd)]
    exact (Int.natAbs_ediv_le_natAbs _ _).trans hn
  · rw [Rat.den_mkRat,if_neg (Nat.ne_of_gt hd)]
    exact (Nat.div_le_self _ _).trans hden

end PNPMission.RationalArithmeticBounds
