module

public import PNP.XororSat

@[expose] public section

/-!
# The composed reduction from MAX NAE-3SAT to MAX-E3SAT

The image `Ξ(Φ)` of a MAX NAE-3SAT instance `Φ` with `m` clauses is a MAX-XOROR instance with `4m`
clauses; replacing each of its clauses `x ∨ (y ⊕ z)` by `x ∨ y ∨ z` and `x ∨ ¬y ∨ ¬z` gives the
3SAT instance `Λ(Ξ(Φ))` with `8m` clauses.

* `listXsatVal_eq`: for a list `L` of MAX-XOROR clauses, the number of satisfied clauses of its
  3SAT image is `|L| + val(L, τ)`.
* `naeSatBlock_length`, `naeSat_distinct`: every block has `8` clauses, each on three distinct
  variables when the clauses of `Φ` are.
* `naeSatVal_eq`, `naeSatVal_le`, `naeSat_exists_extension`, `naeSat_opt_identity`:
  `val(Λ(Ξ(Φ)), τ) = 4m + val(Ξ(Φ), τ) ≤ 7m + val_NAE(Φ, σ)` for the restriction `σ` of `τ`,
  every `σ` extends with equality, and `OPT(Λ(Ξ(Φ))) = 7m + OPT_NAE(Φ)`.
* `naeSat_completeness`, `naeSat_soundness`: `OPT_NAE(Φ) ≥ c·m` gives
  `OPT(Λ(Ξ(Φ))) ≥ ((7 + c)/8)·8m`, and `OPT_NAE(Φ) ≤ s·m` gives `OPT(Λ(Ξ(Φ))) ≤ ((7 + s)/8)·8m`.
* `naeSat_ratio`, `naeSat_ratio_sat`: an assignment `τ` satisfying at least `ρ·OPT(Λ(Ξ(Φ)))` clauses
  has restriction `σ` with `val_NAE(Φ, σ) ≥ ρ(7m + OPT_NAE(Φ)) - 7m`, which is `(8ρ - 7)m` when
  `Φ` is satisfiable.
-/

namespace PNP.NaeSat

open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat

/-- Number of clauses of the 3SAT image of a list `L` of MAX-XOROR clauses satisfied by `τ`. -/
def listXsatVal {W : Type*} (τ : W → Bool) (L : List (Clause W)) : ℕ :=
  ((L.flatMap xsatGadgetClauses).map (orClause τ)).sum

private theorem neg_lit_val' {W : Type*} (τ : W → Bool) (l : W × Bool) :
    litVal τ (negLit l) = !litVal τ l := by
  unfold litVal negLit
  cases τ l.1 <;> cases l.2 <;> rfl

theorem pair_val {W : Type*} (τ : W → Bool) (c : Clause W) :
    ((xsatGadgetClauses c).map (orClause τ)).sum = 1 + xorOrClause τ c := by
  simp only [xsatGadgetClauses, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    orClause, xorOrClause, neg_lit_val', Nat.add_zero]
  exact xsat_gadget_value _ _ _

/-- The 3SAT image of a list `L` of MAX-XOROR clauses has value `|L| + val(L, τ)`. -/
theorem listXsatVal_eq {W : Type*} (τ : W → Bool) (L : List (Clause W)) :
    listXsatVal τ L = L.length + (L.map (xorOrClause τ)).sum := by
  induction L with
  | nil => simp [listXsatVal]
  | cons c L ih =>
    unfold listXsatVal at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, pair_val, ih]
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    ring

/-- The `8` 3SAT clauses replacing clause `i` of `Φ`. -/
def naeSatBlock {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (i : Fin m) : List (Clause (Target V m)) :=
  (xiBlock Φ sg i).flatMap xsatGadgetClauses

theorem naeSatBlock_length {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (i : Fin m) : (naeSatBlock Φ sg i).length = 8 := rfl

/-- Every clause of `Λ(Ξ(Φ))` is on three distinct variables when every clause of `Φ` is. -/
theorem naeSat_distinct {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (hΦ : ∀ i, Distinct (Φ i)) :
    ∀ i, ∀ cl ∈ naeSatBlock Φ sg i, Distinct cl := by
  intro i cl hcl
  unfold naeSatBlock at hcl
  rw [List.mem_flatMap] at hcl
  obtain ⟨c, hc, hcl⟩ := hcl
  exact xsatGadget_distinct c (xi_distinct Φ sg hΦ i c hc) cl hcl

/-- Number of clauses of `Λ(Ξ(Φ))` satisfied by `τ`. -/
def naeSatVal {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) : ℕ :=
  ∑ i : Fin m, listXsatVal τ (xiBlock Φ sg i)

/-- `o` is the optimum of the 3SAT instance `Λ(Ξ(Φ))`. -/
abbrev NaeSatOpt {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (o : ℕ) : Prop :=
  IsGreatest (Set.range (naeSatVal Φ sg)) o

/-- `val(Λ(Ξ(Φ)), τ) = 4m + val(Ξ(Φ), τ)`. -/
theorem naeSatVal_eq {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) : naeSatVal Φ sg τ = 4 * m + xiVal Φ sg τ := by
  have h : ∀ i, listXsatVal τ (xiBlock Φ sg i) = 4 + xiBlockVal Φ sg τ i := by
    intro i
    rw [listXsatVal_eq, xiBlock_length]
    rfl
  unfold naeSatVal xiVal
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- `val(Λ(Ξ(Φ)), τ) ≤ 7m + val_NAE(Φ, σ)` for the restriction `σ` of `τ`. -/
theorem naeSatVal_le {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) : naeSatVal Φ sg τ ≤ 7 * m + naeVal Φ (restrict τ) := by
  rw [naeSatVal_eq]
  have := xiVal_le Φ sg τ
  omega

/-- Every assignment `σ` of `Φ` extends to an assignment of `Λ(Ξ(Φ))` of value
`7m + val_NAE(Φ, σ)`. -/
theorem naeSat_exists_extension {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (σ : V → Bool) :
    ∃ τ : Target V m → Bool, restrict τ = σ ∧ naeSatVal Φ sg τ = 7 * m + naeVal Φ σ := by
  obtain ⟨τ, hr, hτ⟩ := exists_extension Φ sg σ
  refine ⟨τ, hr, ?_⟩
  rw [naeSatVal_eq, hτ]
  ring

/-- `OPT(Λ(Ξ(Φ))) = 7m + OPT_NAE(Φ)`. -/
theorem naeSat_opt_identity {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) {o : ℕ} (ho : NaeOpt Φ o) : NaeSatOpt Φ sg (7 * m + o) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := ho.1
    obtain ⟨τ, -, hτ⟩ := naeSat_exists_extension Φ sg σ
    exact ⟨τ, by rw [hτ, hσ]⟩
  · rintro _ ⟨τ, rfl⟩
    have h1 := naeSatVal_le Φ sg τ
    have h2 : naeVal Φ (restrict τ) ≤ o := ho.2 ⟨restrict τ, rfl⟩
    omega

/-- `OPT_NAE(Φ) ≥ c·m` gives `OPT(Λ(Ξ(Φ))) ≥ ((7 + c)/8)·8m`. -/
theorem naeSat_completeness {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) {o O : ℕ} (c : ℚ) (ho : NaeOpt Φ o) (hO : NaeSatOpt Φ sg O)
    (h : c * (m : ℚ) ≤ (o : ℚ)) :
    (7 + c) / 8 * ((8 * m : ℕ) : ℚ) ≤ (O : ℚ) := by
  have hOeq : O = 7 * m + o := IsGreatest.unique hO (naeSat_opt_identity Φ sg ho)
  have hOq : (O : ℚ) = 7 * (m : ℚ) + (o : ℚ) := by exact_mod_cast hOeq
  rw [hOq]
  push_cast
  linarith

/-- `OPT_NAE(Φ) ≤ s·m` gives `OPT(Λ(Ξ(Φ))) ≤ ((7 + s)/8)·8m`. -/
theorem naeSat_soundness {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) {o O : ℕ} (s : ℚ) (ho : NaeOpt Φ o) (hO : NaeSatOpt Φ sg O)
    (h : (o : ℚ) ≤ s * (m : ℚ)) :
    (O : ℚ) ≤ (7 + s) / 8 * ((8 * m : ℕ) : ℚ) := by
  have hOeq : O = 7 * m + o := IsGreatest.unique hO (naeSat_opt_identity Φ sg ho)
  have hOq : (O : ℚ) = 7 * (m : ℚ) + (o : ℚ) := by exact_mod_cast hOeq
  rw [hOq]
  push_cast
  linarith

/-- An assignment `τ` of `Λ(Ξ(Φ))` with value at least `ρ(7m + o)` has restriction `σ` with
`val_NAE(Φ, σ) ≥ ρ(7m + o) - 7m`. -/
theorem naeSat_ratio {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    {o : ℕ} (ρ : ℚ) (τ : Target V m → Bool)
    (h : ρ * ((7 * m + o : ℕ) : ℚ) ≤ (naeSatVal Φ sg τ : ℚ)) :
    ρ * ((7 * m + o : ℕ) : ℚ) - 7 * (m : ℚ) ≤ (naeVal Φ (restrict τ) : ℚ) := by
  have hle : (naeSatVal Φ sg τ : ℚ) ≤ 7 * (m : ℚ) + (naeVal Φ (restrict τ) : ℚ) := by
    exact_mod_cast naeSatVal_le Φ sg τ
  linarith

/-- An assignment `τ` of `Λ(Ξ(Φ))` with value at least `ρ·8m` has restriction `σ` with
`val_NAE(Φ, σ) ≥ (8ρ - 7)m`; when `Φ` is satisfiable, `8m = OPT(Λ(Ξ(Φ)))` and `m = OPT_NAE(Φ)`. -/
theorem naeSat_ratio_sat {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (ρ : ℚ) (τ : Target V m → Bool)
    (h : ρ * ((8 * m : ℕ) : ℚ) ≤ (naeSatVal Φ sg τ : ℚ)) :
    (8 * ρ - 7) * (m : ℚ) ≤ (naeVal Φ (restrict τ) : ℚ) := by
  have hle : (naeSatVal Φ sg τ : ℚ) ≤ 7 * (m : ℚ) + (naeVal Φ (restrict τ) : ℚ) := by
    exact_mod_cast naeSatVal_le Φ sg τ
  push_cast at h
  linarith

end PNP.NaeSat
