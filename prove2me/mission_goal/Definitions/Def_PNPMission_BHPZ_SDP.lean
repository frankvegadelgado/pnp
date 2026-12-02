import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.List.MinMax
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_BHPZ

namespace PNPMission.BHPZ

open PNP.Gadget PNP.Semantics

/-- Feasible correlation matrices for the Basic SDP relaxation.  The
positive-semidefinite condition is Mathlib's `Matrix.PosSemidef`; diagonal
entries are constrained to be one. -/
def CorrelationMatrix {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ ∀ i, X i i = 1

/-- The ±1 representation of a Boolean assignment. -/
def assignmentSign {n : ℕ} (σ : Fin n → Bool) (i : Fin n) : ℝ :=
  if σ i then -1 else 1

/-- The rank-one correlation matrix associated to an integral assignment. -/
def integralCorrelationMatrix {n : ℕ} (σ : Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec (assignmentSign σ) (star (assignmentSign σ))

theorem integralCorrelationMatrix_feasible {n : ℕ} (σ : Fin n → Bool) :
    CorrelationMatrix (integralCorrelationMatrix σ) := by
  constructor
  · exact Matrix.posSemidef_vecMulVec_self_star (assignmentSign σ)
  · intro i
    by_cases hi : σ i <;> simp [integralCorrelationMatrix, assignmentSign, hi]

/-- The ±1 value of a signed Boolean literal. -/
def literalSign {n : ℕ} (σ : Fin n → Bool) (l : Fin n × Bool) : ℝ :=
  if litVal σ l then -1 else 1

/-- Correlation of two signed literals under a vector/correlation-matrix
relaxation.  Negating exactly one literal negates the correlation. -/
def literalCorrelation {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n × Bool) : ℝ :=
  (if x.2 = y.2 then 1 else -1) * X x.1 y.1

theorem literalCorrelation_integral {n : ℕ} (σ : Fin n → Bool)
    (x y : Fin n × Bool) :
    literalCorrelation (integralCorrelationMatrix σ) x y =
      literalSign σ x * literalSign σ y := by
  rcases x with ⟨i, sx⟩
  rcases y with ⟨j, sy⟩
  by_cases hi : σ i <;> by_cases hj : σ j <;>
    cases sx <;> cases sy <;>
    simp [literalCorrelation, literalSign, integralCorrelationMatrix,
      assignmentSign, litVal, hi, hj]

/-- The Basic-SDP objective contribution of one NAE-3SAT clause.  For an
integral ±1 assignment it is exactly zero when all three literals agree and
one otherwise. -/
def naeSDPClauseValue {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (c : Clause (Fin n)) : ℝ :=
  (3 - literalCorrelation X c.1 c.2.1 - literalCorrelation X c.2.1 c.2.2 -
    literalCorrelation X c.2.2 c.1) / 4

/-- The Basic-SDP clause objective agrees with the mission's NAE clause
value at every integral (Boolean) correlation matrix. -/
theorem naeSDPClauseValue_integral {n : ℕ} (σ : Fin n → Bool)
    (c : Clause (Fin n)) :
    naeSDPClauseValue (integralCorrelationMatrix σ) c = (naeClause σ c : ℝ) := by
  rcases c with ⟨⟨i, sx⟩, ⟨j, sy⟩, ⟨k, sz⟩⟩
  simp only [naeSDPClauseValue]
  rw [literalCorrelation_integral, literalCorrelation_integral,
    literalCorrelation_integral]
  by_cases hi : σ i <;> by_cases hj : σ j <;> by_cases hk : σ k <;>
    cases sx <;> cases sy <;> cases sz <;>
    norm_num [literalSign, naeClause, litVal, hi, hj, hk]

/-- Basic-SDP objective for a finite MAX NAE-3SAT instance. -/
def naeSDPValue {m n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (Φ : Fin m → Clause (Fin n)) : ℝ :=
  ∑ i, naeSDPClauseValue X (Φ i)

/-- A maximizer of the Basic SDP objective among feasible correlation
matrices.  Existence and computable approximation of such a matrix are the
optimization component that will later require a certified rational SDP
algorithm. -/
def IsOptimalCorrelationMatrix {m n : ℕ} (Φ : Fin m → Clause (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  CorrelationMatrix X ∧ ∀ Y, CorrelationMatrix Y → naeSDPValue Y Φ ≤ naeSDPValue X Φ

/-- The analytic rounding obligation supplied by the BHPZ construction.  A
rounder is given an optimal Basic-SDP solution and produces a Boolean
assignment whose value is a `ρ` fraction of that SDP value. -/
def SDPRoundingGuarantee (ρ : ℝ)
    (R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Bool) : Prop :=
  ∀ (m n : ℕ) (Φ : Fin m → Clause (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ),
    IsOptimalCorrelationMatrix Φ X →
      ρ * naeSDPValue X Φ ≤ (naeVal Φ (R n X) : ℝ)

/-- The centered Gaussian measure with covariance `X`, supplied directly by
Mathlib.  BHPZ's rounding analyses sample from such correlated Gaussians. -/
noncomputable def gaussianRoundMeasure {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.multivariateGaussian 0 X

@[simp] theorem integral_id_gaussianRoundMeasure {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) :
    ∫ g, g ∂(gaussianRoundMeasure X) = 0 := by
  simpa [gaussianRoundMeasure] using
    (ProbabilityTheory.integral_id_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin n))) (S := X))

theorem covariance_eval_gaussianRoundMeasure {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.PosSemidef) (i j : Fin n) :
    cov[fun g ↦ g i, fun g ↦ g j; gaussianRoundMeasure X] = X i j := by
  simpa [gaussianRoundMeasure] using
    (ProbabilityTheory.covariance_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin n))) (S := X) hX i j)

/-- Standard random-hyperplane rounding of one Gaussian sample.  The BHPZ
algorithm replaces this baseline threshold by a more refined rounding rule. -/
def hyperplaneRound {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) : Fin n → Bool :=
  fun i => decide (0 ≤ g i)

/-- Mathlib's finite-expectation lemma in the direction used for
derandomization: some seed obtains at least the average score. -/
theorem exists_seed_ge_expect {α : Type*} (s : Finset α) (f : α → ℝ)
    (hs : s.Nonempty) : ∃ a ∈ s, (𝔼 x ∈ s, f x) ≤ f a :=
  exists_le_of_le_expect hs le_rfl

/-- Select a score-maximizing member of a nonempty finite seed list using
Mathlib's executable `List.argmax`. -/
theorem exists_best_seed {α β : Type*} [LinearOrder β] (seeds : List α)
    (score : α → β) (hne : seeds ≠ []) :
    ∃ seed ∈ seeds, ∀ other ∈ seeds, score other ≤ score seed := by
  cases h : seeds.argmax score with
  | none => exact (hne (List.argmax_eq_none.mp h)).elim
  | some seed =>
      refine ⟨seed, List.argmax_mem ?_, fun other hother => ?_⟩
      · simpa [h]
      · exact List.le_of_mem_argmax hother (by simpa [h])

/-- Executable best-seed selection.  The default is used only for the empty
seed list; nonempty certified seed sets use the maximizing branch. -/
def bestSeed {α β : Type*} [LinearOrder β] (default : α)
    (seeds : List α) (score : α → β) : α :=
  (seeds.argmax score).getD default

theorem bestSeed_maximizes {α β : Type*} [LinearOrder β] (default : α)
    (seeds : List α) (score : α → β) (hne : seeds ≠ []) :
    bestSeed default seeds score ∈ seeds ∧
      ∀ other ∈ seeds, score other ≤ score (bestSeed default seeds score) := by
  cases h : seeds.argmax score with
  | none => exact (hne (List.argmax_eq_none.mp h)).elim
  | some seed =>
      have hseed : seed ∈ seeds := List.argmax_mem (by simpa [h])
      have hmax : ∀ other ∈ seeds, score other ≤ score seed := fun other hother =>
        List.le_of_mem_argmax hother (by simpa [h])
      simpa [bestSeed, h] using ⟨hseed, hmax⟩

theorem naeSDPValue_integral {m n : ℕ} (σ : Fin n → Bool)
    (Φ : Fin m → Clause (Fin n)) :
    naeSDPValue (integralCorrelationMatrix σ) Φ = (naeVal Φ σ : ℝ) := by
  simp only [naeSDPValue, naeVal, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact naeSDPClauseValue_integral σ (Φ i)

theorem integral_value_le_optimal_sdp {m n : ℕ} (Φ : Fin m → Clause (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : IsOptimalCorrelationMatrix Φ X)
    (σ : Fin n → Bool) : (naeVal Φ σ : ℝ) ≤ naeSDPValue X Φ := by
  rw [← naeSDPValue_integral σ Φ]
  exact hX.2 (integralCorrelationMatrix σ) (integralCorrelationMatrix_feasible σ)

/-- Any proved SDP rounding guarantee yields the usual approximation bound
against the integral NAE optimum. -/
theorem rounding_guarantee_gives_ratio {m n : ℕ} (Φ : Fin m → Clause (Fin n))
    (ρ : ℝ) (R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Bool)
    (hρ : 0 ≤ ρ) (hR : SDPRoundingGuarantee ρ R) (o : ℕ)
    (ho : NaeOpt Φ o) (hopt : ∃ X, IsOptimalCorrelationMatrix Φ X) :
    ∃ X, IsOptimalCorrelationMatrix Φ X ∧
      ρ * (o : ℝ) ≤ (naeVal Φ (R n X) : ℝ) := by
  obtain ⟨X, hX⟩ := hopt
  obtain ⟨σ, hσ⟩ := ho.1
  refine ⟨X, hX, ?_⟩
  rw [← hσ]
  exact (mul_le_mul_of_nonneg_left (integral_value_le_optimal_sdp Φ X hX σ) hρ).trans
    (hR m n Φ X hX)

/-- The canonical compact instance with its variable indices packaged as
`Fin compactArity`, ready for the finite-dimensional SDP relaxation. -/
def compactFinInstance {m : ℕ} (Φ : Fin m → Clause ℕ) :
    Fin m → Clause (Fin (compactArity Φ)) := fun i =>
  ((⟨(compactInstance Φ i).1.1, compactInstance_left_lt_arity Φ i⟩,
      (compactInstance Φ i).1.2),
    (⟨(compactInstance Φ i).2.1.1, compactInstance_middle_lt_arity Φ i⟩,
      (compactInstance Φ i).2.1.2),
    (⟨(compactInstance Φ i).2.2.1, compactInstance_right_lt_arity Φ i⟩,
      (compactInstance Φ i).2.2.2))

theorem compactFinInstance_distinct {m : ℕ} (Φ : Fin m → Clause ℕ)
    (hΦ : ∀ i, Distinct (Φ i)) : ∀ i, Distinct (compactFinInstance Φ i) := by
  intro i
  have h := compactInstance_distinct Φ hΦ i
  constructor
  · intro e
    apply h.1
    simpa [compactFinInstance] using congrArg Fin.val e
  constructor
  · intro e
    apply h.2.1
    simpa [compactFinInstance] using congrArg Fin.val e
  · intro e
    apply h.2.2
    simpa [compactFinInstance] using congrArg Fin.val e

end PNPMission.BHPZ
