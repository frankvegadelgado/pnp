/- Bounds for inverses of states actually returned by adaptive rounded cuts.
The trace theorem is a magnitude bound, not a claim about every rational
intermediate in elimination and not a polynomial TM2 construction. -/
import Theorems.Lemmas.EllipsoidConditioning

open Matrix PNPMission.RationalMatrixMass PNPMission.RationalProjector
namespace PNPMission.Ellipsoid

theorem precisionRoundState_selectedInverse {k : ℕ} (c b : Fin k → ℚ)
    (L N : Matrix (Fin k) (Fin k) ℚ) (D : ℕ) (h : precisionRoundState c L=some (D,(b,N))) :
    ∃ K,PNPMission.RationalGaussJordan.inverse L=some K ∧ D=precisionGrid K ∧
      autoRoundState D c L=some (b,N) := by
  unfold precisionRoundState at h
  split_ifs at h with hk
  cases hK : PNPMission.RationalGaussJordan.inverse L with
  | none => simp [hK] at h
  | some K =>
    simp only [hK] at h
    cases ha : autoRoundState (precisionGrid K) c L with
    | none => simp [ha] at h
    | some s =>
      have hp : (precisionGrid K,s)=(D,(b,N)) := by simpa only [ha,Option.some.injEq] using h
      obtain ⟨hD,hs⟩ := Prod.mk.inj hp
      subst D
      subst s
      exact ⟨K,rfl,rfl,ha⟩

/-- Grid rounding and enlargement increase inverse mass by at most two. -/
theorem precisionRoundState_inverse_mass {k : ℕ} (hk : 2 ≤ k) (c b : Fin k → ℚ)
    (L K N Q : Matrix (Fin k) (Fin k) ℚ) (D : ℕ) (hKL : K*L=1)
    (h : precisionRoundState c L=some (D,(b,N))) (hQN : Q*N=1) :
    mMass Q ≤ 2*mMass K := by
  have hIK : PNPMission.RationalGaussJordan.inverse L=some K :=
    (PNPMission.RationalGaussJordan.inverse_eq_some_iff L K).mpr ⟨mul_eq_one_comm.mp hKL,hKL⟩
  obtain ⟨R,hR,hD,ha⟩ := precisionRoundState_selectedInverse c b L N D h
  rw [hIK] at hR
  have heKR : K=R := Option.some.inj hR
  subst R
  subst D
  obtain ⟨J,S,hJ,_,hr⟩ := autoRoundState_some (precisionGrid K) c b L N ha
  let M := PNPMission.RationalGrid.roundMatrix (precisionGrid K) L
  have hJM : J*M=1 := (PNPMission.RationalGaussJordan.inverse_some M J hJ).2
  have hN := (roundState_some (precisionGrid K) c b L J S N hr).2.2
  have hDq : (0:ℚ) < precisionGrid K := by exact_mod_cast precisionGrid_pos K
  have hE : mMass (M-L) ≤ (k:ℚ)^2/(precisionGrid K:ℚ) := by
    have hh := mMass_entry_bound (M-L) (1/(precisionGrid K:ℚ))
      (fun i j => PNPMission.RationalGrid.round_abs_error (precisionGrid K) (precisionGrid_pos K) (L i j))
    simpa only [mul_one_div] using hh
  have hprod := mul_le_mul_of_nonneg_right hE (mMass_nonneg K)
  have hbudget := precisionGrid_budget hk K
  have heps := (roundTolerance_pos_le_one k hk).2
  have hd : (0:ℚ) ≤ (k:ℚ)^2/(precisionGrid K:ℚ) := by positivity
  have hsmall : mMass (M-L)*mMass K ≤ 1/2 := by nlinarith
  have hJB := inverse_perturb_mass L M K J hKL hJM hsmall
  have htol := (roundTolerance_pos_le_one k hk).1.le
  have hg1 : 1 ≤ roundGrowthQ k := by
    have hh : (0:ℚ) ≤ 2*(k:ℚ)^2*roundTolerance k := by positivity
    unfold roundGrowthQ
    linarith
  have hgpos : 0 < roundGrowthQ k := by linarith
  have hginv : |(roundGrowthQ k)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr hgpos.le)]
    exact inv_le_one_of_one_le₀ hg1
  let V := (roundGrowthQ k)⁻¹ • J
  have hVN : V*N=1 := by
    rw [hN]
    dsimp [V]
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hJM,inv_mul_cancel₀ hgpos.ne',one_smul]
  have hNV : N*V=1 := mul_eq_one_comm.mp hVN
  have hQV : Q=V := by
    calc Q = Q*1 := (Matrix.mul_one Q).symm
      _ = Q*(N*V) := by rw [hNV]
      _ = (Q*N)*V := (Matrix.mul_assoc _ _ _).symm
      _ = V := by rw [hQN,Matrix.one_mul]
  rw [hQV]
  calc mMass V = |(roundGrowthQ k)⁻¹| * mMass J := mass_smul _ _
    _ ≤ 1*mMass J := mul_le_mul_of_nonneg_right hginv (mMass_nonneg J)
    _ ≤ 2*mMass K := by simpa only [one_mul] using hJB

/-- A complete actual rounded central cut has a polynomial-in-dimension
multiplicative inverse-magnitude bound, independent of the cut's coefficients. -/
theorem precisionRoundAfterStep_inverse_mass {k : ℕ} (hk : 2 ≤ k) (c a b : Fin k → ℚ)
    (L K N Q : Matrix (Fin k) (Fin k) ℚ) (D : ℕ) (hKL : K*L=1)
    (hg : a ᵥ* L ≠ 0) (h : precisionRoundAfterStep c a L=some (D,(b,N))) (hQN : Q*N=1) :
    mMass Q ≤ 8*(k:ℚ)^2*mMass K := by
  have hL : IsUnit L := isUnit_iff_exists_inv'.mpr ⟨K,hKL⟩
  obtain ⟨R,hR⟩ := PNPMission.RationalGaussJordan.inverse_complete (rationalNextMatrix a L)
    (rationalNext_isUnit hk a L hL hg)
  have hRL := (PNPMission.RationalGaussJordan.inverse_some _ _ hR).2
  have hr := rationalNext_inverse_mass hk a L K R hKL hg hRL
  have hn := precisionRoundState_inverse_mass hk (rationalNextCenter c a L) b
    (rationalNextMatrix a L) R N Q D hRL h hQN
  linarith

/-- Every valid finite trace of the actual adaptive transition obeys this
uniform magnitude bound. Inverse identities and transition equalities are
trace invariants, not assumed growth estimates. -/
theorem precisionInverse_mass_trace {k : ℕ} (hk : 2 ≤ k)
    (center normal : ℕ → Fin k → ℚ) (factor inverse : ℕ → Matrix (Fin k) (Fin k) ℚ)
    (grid : ℕ → ℕ) (hInv : ∀ t,inverse t*factor t=1)
    (hNormal : ∀ t,normal t ᵥ* factor t ≠ 0)
    (hStep : ∀ t,precisionRoundAfterStep (center t) (normal t) (factor t)=
      some (grid t,(center (t+1),factor (t+1)))) :
    ∀ t,mMass (inverse t) ≤ (8*(k:ℚ)^2)^t*mMass (inverse 0) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    calc mMass (inverse (t+1)) ≤ 8*(k:ℚ)^2*mMass (inverse t) :=
          precisionRoundAfterStep_inverse_mass hk _ _ _ _ _ _ _ _ (hInv t) (hNormal t) (hStep t) (hInv (t+1))
      _ ≤ 8*(k:ℚ)^2*((8*(k:ℚ)^2)^t*mMass (inverse 0)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (8*(k:ℚ)^2)^(t+1)*mMass (inverse 0) := by rw [pow_succ]; ring

end PNPMission.Ellipsoid
