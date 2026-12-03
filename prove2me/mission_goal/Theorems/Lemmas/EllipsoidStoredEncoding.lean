/- Polynomial encoded size of stored centers and factors on adaptive traces.
Temporary arithmetic, the unrounded levelSearch, and TM2 machines are outside
this theorem's scope. No original mission hole is discharged by assumption. -/
import Theorems.Lemmas.EllipsoidStateMagnitude

open Matrix PNPMission.RationalMatrixMass PNPMission.RationalProjector
open PNPMission.BHPZLink PNPMission.BHPZLink.SdpRepair
namespace PNPMission.Ellipsoid

theorem rat_num_abs_cast (q : ℚ) : (q.num.natAbs:ℚ)=|q| *(q.den:ℚ) := by
  rw [Nat.cast_natAbs,Int.cast_abs,← Rat.mul_den_eq_num,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℚ) ≤ (q.den:ℚ))]

theorem rat_num_digits_of_bounds (q : ℚ) (A W : ℕ) (hA : |q| ≤ (2:ℚ)^A)
    (hW : (Nat.digits 2 q.den).length ≤ W) : (Nat.digits 2 q.num.natAbs).length ≤ A+W := by
  have hd : (q.den:ℚ) < (2:ℚ)^W := by
    exact_mod_cast (Nat.digits_length_le_iff (by norm_num : 1<2) q.den).mp hW
  have hn : (q.num.natAbs:ℚ) < (2:ℚ)^(A+W) := by
    calc (q.num.natAbs:ℚ) = |q| *(q.den:ℚ) := rat_num_abs_cast q
      _ ≤ (2:ℚ)^A*(q.den:ℚ) := mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg q.den)
      _ < (2:ℚ)^A*(2:ℚ)^W := mul_lt_mul_of_pos_left hd (by positivity)
      _ = _ := (pow_add _ _ _).symm
  apply (Nat.digits_length_le_iff (by norm_num : 1<2) q.num.natAbs).mpr
  exact_mod_cast hn

theorem ratBits_of_magnitude_den (q : ℚ) (A W : ℕ) (hA : |q| ≤ (2:ℚ)^A)
    (hW : (Nat.digits 2 q.den).length ≤ W) : (ratBits q).length ≤ 2*A+4*W+3 := by
  have hn := rat_num_digits_of_bounds q A W hA hW
  rw [ratBits_length]
  omega

def growthDen (k : ℕ) : ℕ := 16*k*(k+1)

theorem growthDen_pos (k : ℕ) (hk : 2 ≤ k) : 0 < growthDen k := by
  have hp : 0 < k := by omega
  unfold growthDen
  positivity

theorem roundGrowthQ_mkRat (k : ℕ) (hk : 2 ≤ k) :
    roundGrowthQ k=mkRat ((growthDen k+1:ℕ):ℤ) (growthDen k) := by
  have hkQ : (2:ℚ) ≤ k := by exact_mod_cast hk
  have hk0 : (k:ℚ) ≠ 0 := by linarith
  have hk1 : (k:ℚ)+1 ≠ 0 := by positivity
  rw [Rat.mkRat_eq_div]
  unfold roundGrowthQ roundTolerance growthDen
  push_cast
  field_simp
  <;> ring

theorem roundGrowthQ_den_bound (k : ℕ) (hk : 2 ≤ k) : (roundGrowthQ k).den ≤ growthDen k := by
  rw [roundGrowthQ_mkRat k hk,Rat.den_mkRat,if_neg (Nat.ne_of_gt (growthDen_pos k hk))]
  exact Nat.div_le_self _ _

theorem growthDen_pow_bound (k : ℕ) : growthDen k ≤ 2^(2*k+5) := by
  have h1 := nat_cast_le_two_pow k
  have h2 : (k:ℚ)+1 ≤ (2:ℚ)^(k+1) := by exact_mod_cast nat_cast_le_two_pow (k+1)
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
    (by norm_num : (0:ℚ) ≤ 16)
  have hq : (growthDen k:ℚ) ≤ (2:ℚ)^(2*k+5) := by
    calc (growthDen k:ℚ) = 16*(k:ℚ)*((k:ℚ)+1) := by simp [growthDen]
      _ ≤ 16*((2:ℚ)^k*(2:ℚ)^(k+1)) := by nlinarith [hm]
      _ = _ := by
        have he : (16:ℚ)=(2:ℚ)^4 := by norm_num
        rw [he,← pow_add,← pow_add]
        congr 1
        omega
  exact_mod_cast hq

theorem precisionRoundState_factor_den_bound {k : ℕ} (hk : 2 ≤ k) (c b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) (D : ℕ) (h : precisionRoundState c L=some (D,(b,N)))
    (i j : Fin k) : (N i j).den ≤ growthDen k*D := by
  have hh := precisionRoundState_some c b L N D h
  obtain ⟨J,K,_,_,hr⟩ := autoRoundState_some D c b L N hh.2
  have hN := (roundState_some D c b L J K N hr).2.2
  rw [hN]
  change (roundGrowthQ k*PNPMission.RationalGrid.round D (L i j)).den ≤ _
  exact (rat_mul_den_bound _ _).trans (Nat.mul_le_mul (roundGrowthQ_den_bound k hk)
    (PNPMission.RationalGrid.round_den_bound D hh.1 (L i j)))

theorem precisionRoundState_factor_den_digits {k : ℕ} (hk : 2 ≤ k) (c b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) (D W : ℕ) (h : precisionRoundState c L=some (D,(b,N)))
    (hW : (Nat.digits 2 D).length ≤ W) (i j : Fin k) :
    (Nat.digits 2 (N i j).den).length ≤ W+2*k+5 := by
  have hd : D < 2^W := (Nat.digits_length_le_iff (by norm_num : 1<2) D).mp hW
  apply (Nat.digits_length_le_iff (by norm_num : 1<2) (N i j).den).mpr
  calc (N i j).den ≤ growthDen k*D := precisionRoundState_factor_den_bound hk c b L N D h i j
    _ < growthDen k*2^W := Nat.mul_lt_mul_of_pos_left hd (growthDen_pos k hk)
    _ ≤ 2^(2*k+5)*2^W := Nat.mul_le_mul_right _ (growthDen_pow_bound k)
    _ = 2^(W+2*k+5) := by rw [← pow_add]; congr 1; omega

/-- Bounds both numerator and denominator contributions to the existing
mission rational encoding for every stored coordinate. -/
theorem precisionRoundState_entry_bits {k : ℕ} (hk : 2 ≤ k) (c b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) (D A W : ℕ) (h : precisionRoundState c L=some (D,(b,N)))
    (hA : stateMass b N ≤ (2:ℚ)^A) (hW : (Nat.digits 2 D).length ≤ W) :
    (∀ i,(ratBits (b i)).length ≤ 2*A+4*(W+2*k+5)+3) ∧
    (∀ i j,(ratBits (N i j)).length ≤ 2*A+4*(W+2*k+5)+3) := by
  have hc : vMass b ≤ stateMass b N := by unfold stateMass; linarith [mMass_nonneg N]
  have hN : mMass N ≤ stateMass b N := by unfold stateMass; linarith [vMass_nonneg b]
  constructor
  · intro i
    apply ratBits_of_magnitude_den (b i) A (W+2*k+5) ((entry_le_vMass b i).trans (hc.trans hA))
    exact (precisionRoundState_center_den_digits c b L N D W h hW i).trans (by omega)
  · intro i j
    exact ratBits_of_magnitude_den (N i j) A (W+2*k+5)
      ((entry_le_mMass N i j).trans (hN.trans hA)) (precisionRoundState_factor_den_digits hk c b L N D W h hW i j)

/-- Internal state serialization uses the same rational encoding as the mission.
The dimension is known from the instance; no decoder/TM2 implementation is asserted. -/
def storedStateBits {k : ℕ} (c : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ) : List Bool :=
  (List.finRange k).flatMap (fun i => ratBits (c i)) ++ matBits L

private theorem stored_flatMap_length_bound {α β : Type} (L : List α) (f : α → List β) (B : ℕ)
    (h : ∀ a ∈ L,(f a).length ≤ B) : (L.flatMap f).length ≤ L.length*B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    nlinarith

theorem storedStateBits_length_bound {k : ℕ} (c : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ)
    (E : ℕ) (hc : ∀ i,(ratBits (c i)).length ≤ E) (hL : ∀ i j,(ratBits (L i j)).length ≤ E) :
    (storedStateBits c L).length ≤ (k+k^2)*E := by
  have hv := stored_flatMap_length_bound (List.finRange k) (fun i => ratBits (c i)) E (fun i _ => hc i)
  have hrow (i : Fin k) := stored_flatMap_length_bound (List.finRange k) (fun j => ratBits (L i j)) E (fun j _ => hL i j)
  have hmat := stored_flatMap_length_bound (List.finRange k)
    (fun i => (List.finRange k).flatMap (fun j => ratBits (L i j))) (k*E) (by intro i _; simpa using hrow i)
  have hv' : ((List.finRange k).flatMap (fun i => ratBits (c i))).length ≤ k*E := by simpa using hv
  have hm' : (matBits L).length ≤ k*(k*E) := by simpa [matBits] using hmat
  simp only [storedStateBits,List.length_append]
  nlinarith

theorem storedStateBits_trace_bound {k : ℕ} (hk : 2 ≤ k)
    (center normal : ℕ → Fin k → ℚ) (factor inverse : ℕ → Matrix (Fin k) (Fin k) ℚ)
    (grid : ℕ → ℕ) (hInv : ∀ t,inverse t*factor t=1)
    (hNormal : ∀ t,normal t ᵥ* factor t ≠ 0)
    (hStep : ∀ t,precisionRoundAfterStep (center t) (normal t) (factor t)=
      some (grid t,(center (t+1),factor (t+1))))
    (A B : ℕ) (hA : stateMass (center 0) (factor 0) ≤ (2:ℚ)^A)
    (hB : mMass (inverse 0) ≤ (2:ℚ)^B) (t : ℕ) :
    (storedStateBits (center (t+1)) (factor (t+1))).length ≤
      (k+k^2)*((16*k+22)*t+2*A+4*B+48*k+85) := by
  have hMag := stateMass_trace_pow_bound hk center normal factor grid hNormal hStep A hA (t+1)
  have hGrid := precisionGrid_trace_digits hk center normal factor inverse grid hInv hNormal hStep B hB t
  have he := precisionRoundState_entry_bits hk (rationalNextCenter (center t) (normal t) (factor t))
    (center (t+1)) (rationalNextMatrix (normal t) (factor t)) (factor (t+1)) (grid t)
    (A+(4*k+5)*(t+1)) (B+(3+2*k)*t+8*k+13) (hStep t) hMag hGrid
  have hLen := storedStateBits_length_bound (center (t+1)) (factor (t+1)) _ he.1 he.2
  convert hLen using 1 <;> ring

theorem initial_stateMass_pow_bound (k R : ℕ) :
    stateMass (0:Fin k → ℚ) ((R:ℚ) • (1:Matrix (Fin k) (Fin k) ℚ)) ≤ (2:ℚ)^(k+R+1) := by
  have hm := mul_le_mul (nat_cast_le_two_pow R) (nat_cast_le_two_pow k) (Nat.cast_nonneg k) (by positivity)
  have hp : (1:ℚ) ≤ (2:ℚ)^(k+R) := one_le_pow₀ (by norm_num)
  have hMass : stateMass (0:Fin k → ℚ) ((R:ℚ) • (1:Matrix (Fin k) (Fin k) ℚ))=1+(R:ℚ)*(k:ℚ) := by
    simp [stateMass,vMass,mass_smul,mMass_identity]
  rw [hMass]
  have hprod : (R:ℚ)*(k:ℚ) ≤ (2:ℚ)^(k+R) := by
    simpa only [← pow_add,Nat.add_comm] using hm
  rw [show k+R+1=(k+R)+1 by omega,pow_succ]
  nlinarith

theorem storedStateBits_standard_trace_bound {k : ℕ} (hk : 2 ≤ k)
    (center normal : ℕ → Fin k → ℚ) (factor inverse : ℕ → Matrix (Fin k) (Fin k) ℚ)
    (grid : ℕ → ℕ) (hInv : ∀ t,inverse t*factor t=1)
    (hNormal : ∀ t,normal t ᵥ* factor t ≠ 0)
    (hStep : ∀ t,precisionRoundAfterStep (center t) (normal t) (factor t)=
      some (grid t,(center (t+1),factor (t+1))))
    (R : ℕ) (hR : 1 ≤ R) (hc0 : center 0=0)
    (hL0 : factor 0=(R:ℚ) • (1:Matrix (Fin k) (Fin k) ℚ))
    (hK0 : inverse 0=(1/(R:ℚ)) • (1:Matrix (Fin k) (Fin k) ℚ)) (t : ℕ) :
    (storedStateBits (center (t+1)) (factor (t+1))).length ≤
      (k+k^2)*((16*k+22)*t+54*k+2*R+87) := by
  have hA : stateMass (center 0) (factor 0) ≤ (2:ℚ)^(k+R+1) := by rw [hc0,hL0]; exact initial_stateMass_pow_bound k R
  have hB : mMass (inverse 0) ≤ (2:ℚ)^k := by rw [hK0]; exact initial_inverse_mass k R hR
  have hh := storedStateBits_trace_bound hk center normal factor inverse grid hInv hNormal hStep (k+R+1) k hA hB t
  convert hh using 1 <;> ring

end PNPMission.Ellipsoid
