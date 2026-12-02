/-
Polynomial-time machines used to link `PNPMission.bhpz_algorithm` to its parts. Everything here
is proved in Lean.

* `Pairing.pairing_closed`: a machine for `f` gives a machine for `x ↦ pairBits x (f x)`.
* `NaeFst.computable`, `NaeFst.nfrun_spec`: a transducer turns three literal values per clause
  into one not-all-equal verdict per clause.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Theorems.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
open PNP.Gadget PNP.Semantics
open PNPMission

namespace PNPMission.Link

/-- A polynomial-time function can be computed alongside a copy of its input. -/
def PairingClosed : Prop :=
  ∀ f : List Bool → List Bool, PolyTimeComputable f →
    PolyTimeComputable (fun x => pairBits x (f x))

namespace Helpers

/-- The binary digits of a number, each written as `true, d`. -/
def digitPairs (ds : List ℕ) : List Bool := ds.flatMap (fun d => [true, decide (d = 1)])

theorem digitPairs_cons (d : ℕ) (ds : List ℕ) :
    digitPairs (d :: ds) = true :: decide (d = 1) :: digitPairs ds := by
  simp [digitPairs]

theorem natBits_append (n : ℕ) (t : List Bool) :
    natBits n ++ t = digitPairs (Nat.digits 2 n) ++ false :: t := by
  simp [natBits, digitPairs]

theorem litBits_append (l : ℕ × Bool) (t : List Bool) :
    litBits l ++ t = true :: (natBits l.1 ++ l.2 :: t) := by
  simp [litBits]

theorem inst_cons_append (l₁ l₂ l₃ : ℕ × Bool) (rest : List (Clause ℕ)) (t : List Bool) :
    instanceBits ((l₁, l₂, l₃) :: rest) ++ t =
      litBits l₁ ++ (litBits l₂ ++ (litBits l₃ ++ false :: (instanceBits rest ++ t))) := by
  simp [instanceBits, formulaBits, clauseBits]

end Helpers

end PNPMission.Link

namespace PNPMission.Link.Pairing

/-! ### Computing `pairBits x (f x)` from a machine for `f`

Given a machine `M` for `f`, the machine `pairTM M` has the stacks of `M` and three extra stacks of
bits: the input `inp`, a temporary stack `tmp` and a saved copy `sav` of the input. It moves the
input through `tmp` onto the input stack of `M` and onto `sav` (phases `A`, `B`), runs a copy of
`M` in which `halt` is replaced by a jump to phase `post` (`tr`), and then writes the separator and
the pairs `true, b` of the saved input on top of the output of `M` (phases `post`, `C`, `D`).
`pairing_closed` proves `PairingClosed`. -/

open Turing

/-- The extra stacks. -/
inductive XK
  | inp | tmp | sav
  deriving DecidableEq

instance : Fintype XK :=
  Fintype.ofList [XK.inp, XK.tmp, XK.sav] (fun x => by cases x <;> simp)

/-- The extra labels. -/
inductive PL
  | A | B | post | C | D
  deriving DecidableEq

instance : Fintype PL :=
  Fintype.ofList [PL.A, PL.B, PL.post, PL.C, PL.D] (fun x => by cases x <;> simp)

section Construction

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin

variable (M : FinTM2) (ia : M.Γ M.k₀ ≃ Bool) (oa : M.Γ M.k₁ ≃ Bool)

/-- Stack alphabets: those of `M`, and bits on the extra stacks. -/
abbrev Γp : M.K ⊕ XK → Type := fun k => @Sum.rec M.K XK (fun _ => Type) M.Γ (fun _ => Bool) k

/-- Labels: those of `M` and the extra phases. -/
abbrev Λp : Type := M.Λ ⊕ PL

/-- Internal state: that of `M` and one optional bit. -/
abbrev Varp : Type := M.σ × Option Bool

/-- Configurations of `pairTM M`. -/
abbrev CfgP : Type := TM2.Cfg (Γp M) (Λp M) (Varp M)

/-- The statements of `M` acting on the stacks `inl k`, with `halt` replaced by a jump to `post`. -/
def tr : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (Γp M) (Λp M) (Varp M)
  | .push k f q => .push (.inl k) (fun s => f s.1) (tr q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (tr q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (tr q)
  | .load a q => .load (fun s => (a s.1, s.2)) (tr q)
  | .branch p q₁ q₂ => .branch (fun s => p s.1) (tr q₁) (tr q₂)
  | .goto l => .goto (fun s => .inl (l s.1))
  | .halt => .goto (fun _ => .inr .post)

/-- The program of `pairTM M`. -/
def prog : Λp M → TM2.Stmt (Γp M) (Λp M) (Varp M)
  | .inl l => tr M (M.m l)
  | .inr .A =>
    .pop (.inr .inp) (fun s o => (s.1, o)) <|
      .branch (fun s => s.2.isSome)
        (.push (.inr .tmp) (fun s => s.2.getD false) <| .goto (fun _ => .inr .A))
        (.goto (fun _ => .inr .B))
  | .inr .B =>
    .pop (.inr .tmp) (fun s o => (s.1, o)) <|
      .branch (fun s => s.2.isSome)
        (.push (.inl M.k₀) (fun s => ia.invFun (s.2.getD false)) <|
          .push (.inr .sav) (fun s => s.2.getD false) <| .goto (fun _ => .inr .B))
        (.goto (fun _ => .inl M.main))
  | .inr .post => .push (.inl M.k₁) (fun _ => oa.invFun false) <| .goto (fun _ => .inr .C)
  | .inr .C =>
    .pop (.inr .sav) (fun s o => (s.1, o)) <|
      .branch (fun s => s.2.isSome)
        (.push (.inr .tmp) (fun s => s.2.getD false) <| .goto (fun _ => .inr .C))
        (.goto (fun _ => .inr .D))
  | .inr .D =>
    .pop (.inr .tmp) (fun s o => (s.1, o)) <|
      .branch (fun s => s.2.isSome)
        (.push (.inl M.k₁) (fun s => oa.invFun (s.2.getD false)) <|
          .push (.inl M.k₁) (fun _ => oa.invFun true) <| .goto (fun _ => .inr .D))
        (.load (fun _ => (M.initialState, none)) .halt)

/-- The machine computing `x ↦ pairBits x (f x)`. -/
abbrev pairTM : FinTM2 where
  K := M.K ⊕ XK
  k₀ := .inr .inp
  k₁ := .inl M.k₁
  Γ := Γp M
  Λ := Λp M
  main := .inr .A
  σ := Varp M
  initialState := (M.initialState, none)
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := prog M ia oa

/-- One step of `pairTM M`. -/
abbrev advance : Option (CfgP M) → Option (CfgP M) := fun s => s.bind (pairTM M ia oa).step

/-- The stacks of `pairTM M` from stacks of `M` and the extra stacks. -/
def lift (S : ∀ k, List (M.Γ k)) (E : XK → List Bool) : ∀ k, List (Γp M k) :=
  fun k => @Sum.rec M.K XK (fun k => List (Γp M k)) S E k

theorem lift_inl (S : ∀ k, List (M.Γ k)) (E : XK → List Bool) (k : M.K) :
    lift M S E (Sum.inl k) = S k := rfl

theorem lift_inr (S : ∀ k, List (M.Γ k)) (E : XK → List Bool) (j : XK) :
    lift M S E (Sum.inr j) = E j := rfl

theorem lift_update (S : ∀ k, List (M.Γ k)) (E : XK → List Bool) (k : M.K) (x : List (M.Γ k)) :
    Function.update (lift M S E) (Sum.inl k) x = lift M (Function.update S k x) E := by
  funext k'
  rcases k' with k' | j
  · by_cases h : k' = k
    · subst h
      simp only [lift_inl, Function.update_self]
    · rw [Function.update_of_ne (fun e => h (Sum.inl_injective e)), lift_inl, lift_inl,
        Function.update_of_ne h]
  · rw [Function.update_of_ne Sum.inr_ne_inl]
    rfl

theorem lift_update_inr (S : ∀ k, List (M.Γ k)) (E : XK → List Bool) (j : XK) (x : List Bool) :
    Function.update (lift M S E) (Sum.inr j) x = lift M S (Function.update E j x) := by
  funext k'
  rcases k' with k' | j'
  · rw [Function.update_of_ne Sum.inl_ne_inr]
    rfl
  · by_cases h : j' = j
    · subst h
      simp only [lift_inr, Function.update_self]
    · rw [Function.update_of_ne (fun e => h (Sum.inr_injective e)), lift_inr, lift_inr,
        Function.update_of_ne h]

/-- The extra stacks. -/
def extS (a b c : List Bool) : XK → List Bool
  | .inp => a
  | .tmp => b
  | .sav => c

/-- A configuration of `pairTM M`. -/
def cfgp (l : Option (Λp M)) (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k))
    (E : XK → List Bool) : CfgP M :=
  ⟨l, (v, o), lift M S E⟩

theorem cfgp_ext {l : Option (Λp M)} {v : M.σ} {o : Option Bool} {t : ∀ k, List (Γp M k)}
    {S : ∀ k, List (M.Γ k)} {E : XK → List Bool} (h : t = lift M S E) :
    (⟨l, (v, o), t⟩ : CfgP M) = cfgp M l v o S E := by
  subst h
  rfl

/-- The label of `pairTM M` for a label of `M`; a halted `M` continues at `post`. -/
def liftL (l : Option M.Λ) : Option (Λp M) := some (l.elim (Sum.inr PL.post) Sum.inl)

/-- A configuration of `M` seen in `pairTM M`. -/
def liftC (c : TM2.Cfg M.Γ M.Λ M.σ) (E : XK → List Bool) (o : Option Bool) : CfgP M :=
  ⟨liftL M c.l, (c.var, o), lift M c.stk E⟩

/-! #### Simulation of `M` -/

theorem tr_stepAux (q : TM2.Stmt M.Γ M.Λ M.σ) :
    ∀ (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (E : XK → List Bool),
      TM2.stepAux (tr M q) (v, o) (lift M S E) =
        ⟨liftL M (TM2.stepAux q v S).l, ((TM2.stepAux q v S).var, o),
          lift M (TM2.stepAux q v S).stk E⟩ := by
  induction q with
  | push k f q ih =>
    intro v o S E
    show TM2.stepAux (tr M q) (v, o) (Function.update (lift M S E) (Sum.inl k) (f v :: S k)) = _
    rw [lift_update]
    exact ih v o _ E
  | peek k f q ih =>
    intro v o S E
    exact ih (f v (S k).head?) o S E
  | pop k f q ih =>
    intro v o S E
    show TM2.stepAux (tr M q) (f v (S k).head?, o)
      (Function.update (lift M S E) (Sum.inl k) (S k).tail) = _
    rw [lift_update]
    exact ih _ o _ E
  | load a q ih =>
    intro v o S E
    exact ih (a v) o S E
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v o S E
    show cond (p v) (TM2.stepAux (tr M q₁) (v, o) (lift M S E))
        (TM2.stepAux (tr M q₂) (v, o) (lift M S E)) =
      ⟨liftL M (cond (p v) (TM2.stepAux q₁ v S) (TM2.stepAux q₂ v S)).l,
        ((cond (p v) (TM2.stepAux q₁ v S) (TM2.stepAux q₂ v S)).var, o),
        lift M (cond (p v) (TM2.stepAux q₁ v S) (TM2.stepAux q₂ v S)).stk E⟩
    cases p v with
    | false => exact ih₂ v o S E
    | true => exact ih₁ v o S E
  | goto l =>
    intro v o S E
    rfl
  | halt =>
    intro v o S E
    rfl

theorem step_lift (l : M.Λ) (v : M.σ) (S : ∀ k, List (M.Γ k)) (E : XK → List Bool)
    (o : Option Bool) :
    (pairTM M ia oa).step (liftC M ⟨some l, v, S⟩ E o) =
      some (liftC M (TM2.stepAux (M.m l) v S) E o) := by
  show some (TM2.stepAux (tr M (M.m l)) (v, o) (lift M S E)) = _
  rw [tr_stepAux]
  rfl

theorem iter_none {α : Type*} (f : α → Option α) (n : ℕ) : (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem sim_iter (E : XK → List Bool) (o : Option Bool) (n : ℕ) :
    ∀ (c h : TM2.Cfg M.Γ M.Λ M.σ), h.l = none → (flip bind M.step)^[n] (some c) = some h →
      (advance M ia oa)^[n] (some (liftC M c E o)) = some (liftC M h E o) := by
  induction n with
  | zero =>
    intro c h _ e
    injection e with e
    subst e
    rfl
  | succ n ih =>
    intro c h hh e
    rcases c with ⟨_ | l, v, S⟩
    · exfalso
      rw [Function.iterate_succ_apply] at e
      change (flip bind M.step)^[n] none = some h at e
      rw [iter_none] at e
      cases e
    · rw [Function.iterate_succ_apply] at e ⊢
      change (flip bind M.step)^[n] (some (TM2.stepAux (M.m l) v S)) = some h at e
      change (advance M ia oa)^[n] ((pairTM M ia oa).step (liftC M ⟨some l, v, S⟩ E o)) = _
      rw [step_lift]
      exact ih _ h hh e

/-! #### The extra phases -/

theorem A_cons (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (b : Bool)
    (xs T Sv : List Bool) :
    advance M ia oa (some (cfgp M (some (Sum.inr PL.A)) v o S (extS (b :: xs) T Sv))) =
      some (cfgp M (some (Sum.inr PL.A)) v (some b) S (extS xs (b :: T) Sv)) := by
  apply congrArg some
  apply cfgp_ext
  funext k
  rcases k with k | j
  · rfl
  · cases j <;> rfl

theorem A_nil (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (T Sv : List Bool) :
    advance M ia oa (some (cfgp M (some (Sum.inr PL.A)) v o S (extS [] T Sv))) =
      some (cfgp M (some (Sum.inr PL.B)) v none S (extS [] T Sv)) := by
  apply congrArg some
  apply cfgp_ext
  funext k
  rcases k with k | j
  · rfl
  · cases j <;> rfl

theorem A_run (S : ∀ k, List (M.Γ k)) (Sv : List Bool) (xs : List Bool) :
    ∀ (v : M.σ) (o : Option Bool) (T : List Bool),
      (advance M ia oa)^[xs.length + 1] (some (cfgp M (some (Sum.inr PL.A)) v o S (extS xs T Sv))) =
        some (cfgp M (some (Sum.inr PL.B)) v none S (extS [] (xs.reverse ++ T) Sv)) := by
  induction xs with
  | nil => intro v o T; exact A_nil M ia oa v o S T Sv
  | cons b xs ih =>
    intro v o T
    rw [List.length_cons, Function.iterate_succ_apply, A_cons, ih]
    simp

theorem B_cons (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (b : Bool) (T Sv : List Bool) :
    advance M ia oa (some (cfgp M (some (Sum.inr PL.B)) v o S (extS [] (b :: T) Sv))) =
      some (cfgp M (some (Sum.inr PL.B)) v (some b)
        (Function.update S M.k₀ (ia.invFun b :: S M.k₀)) (extS [] T (b :: Sv))) := by
  apply congrArg some
  apply cfgp_ext
  rw [lift_update_inr, lift_update, lift_update_inr]
  exact congrArg₂ (lift M) rfl (by funext j; cases j <;> rfl)

theorem B_nil (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (Sv : List Bool) :
    advance M ia oa (some (cfgp M (some (Sum.inr PL.B)) v o S (extS [] [] Sv))) =
      some (cfgp M (some (Sum.inl M.main)) v none S (extS [] [] Sv)) := by
  apply congrArg some
  apply cfgp_ext
  funext k
  rcases k with k | j
  · rfl
  · cases j <;> rfl

theorem B_run (T : List Bool) :
    ∀ (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (Sv : List Bool),
      (advance M ia oa)^[T.length + 1] (some (cfgp M (some (Sum.inr PL.B)) v o S (extS [] T Sv))) =
        some (cfgp M (some (Sum.inl M.main)) v none
          (Function.update S M.k₀ (T.reverse.map ia.invFun ++ S M.k₀)) (extS [] [] (T.reverse ++ Sv))) := by
  induction T with
  | nil =>
    intro v o S Sv
    simp only [List.reverse_nil, List.map_nil, List.nil_append, Function.update_eq_self]
    exact B_nil M ia oa v o S Sv
  | cons b T ih =>
    intro v o S Sv
    rw [List.length_cons, Function.iterate_succ_apply, B_cons, ih]
    simp [Function.update_idem]

theorem post_step (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (E : XK → List Bool) :
    (advance M ia oa)^[1] (some (cfgp M (some (Sum.inr PL.post)) v o S E)) =
      some (cfgp M (some (Sum.inr PL.C)) v o (Function.update S M.k₁ (oa.invFun false :: S M.k₁)) E) := by
  apply congrArg some
  apply cfgp_ext
  exact (lift_update M S E M.k₁ _).trans rfl

theorem C_cons (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (b : Bool) (T Sv : List Bool) :
    advance M ia oa (some (cfgp M (some (Sum.inr PL.C)) v o S (extS [] T (b :: Sv)))) =
      some (cfgp M (some (Sum.inr PL.C)) v (some b) S (extS [] (b :: T) Sv)) := by
  apply congrArg some
  apply cfgp_ext
  funext k
  rcases k with k | j
  · rfl
  · cases j <;> rfl

theorem C_nil (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (T : List Bool) :
    advance M ia oa (some (cfgp M (some (Sum.inr PL.C)) v o S (extS [] T []))) =
      some (cfgp M (some (Sum.inr PL.D)) v none S (extS [] T [])) := by
  apply congrArg some
  apply cfgp_ext
  funext k
  rcases k with k | j
  · rfl
  · cases j <;> rfl

theorem C_run (S : ∀ k, List (M.Γ k)) (Sv : List Bool) :
    ∀ (v : M.σ) (o : Option Bool) (T : List Bool),
      (advance M ia oa)^[Sv.length + 1] (some (cfgp M (some (Sum.inr PL.C)) v o S (extS [] T Sv))) =
        some (cfgp M (some (Sum.inr PL.D)) v none S (extS [] (Sv.reverse ++ T) [])) := by
  induction Sv with
  | nil => intro v o T; exact C_nil M ia oa v o S T
  | cons b Sv ih =>
    intro v o T
    rw [List.length_cons, Function.iterate_succ_apply, C_cons, ih]
    simp

theorem D_cons (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) (b : Bool) (T : List Bool) :
    advance M ia oa (some (cfgp M (some (Sum.inr PL.D)) v o S (extS [] (b :: T) []))) =
      some (cfgp M (some (Sum.inr PL.D)) v (some b)
        (Function.update S M.k₁ (oa.invFun true :: oa.invFun b :: S M.k₁)) (extS [] T [])) := by
  apply congrArg some
  apply cfgp_ext
  rw [lift_update_inr, lift_update, lift_update]
  exact congrArg₂ (lift M) (by simp [lift_inl, lift_inr, extS, Function.update_idem])
    (by funext j; cases j <;> rfl)

theorem D_nil (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    advance M ia oa (some (cfgp M (some (Sum.inr PL.D)) v o S (extS [] [] []))) =
      some (cfgp M none M.initialState none S (extS [] [] [])) := by
  apply congrArg some
  apply cfgp_ext
  funext k
  rcases k with k | j
  · rfl
  · cases j <;> rfl

theorem D_run (T : List Bool) :
    ∀ (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)),
      (advance M ia oa)^[T.length + 1] (some (cfgp M (some (Sum.inr PL.D)) v o S (extS [] T []))) =
        some (cfgp M none M.initialState none
          (Function.update S M.k₁
            ((T.reverse.flatMap (fun b => [true, b])).map oa.invFun ++ S M.k₁))
          (extS [] [] [])) := by
  induction T with
  | nil =>
    intro v o S
    simp only [List.reverse_nil, List.flatMap_nil, List.map_nil, List.nil_append,
      Function.update_eq_self]
    exact D_nil M ia oa v o S
  | cons b T ih =>
    intro v o S
    rw [List.length_cons, Function.iterate_succ_apply, D_cons, ih]
    simp [Function.update_idem]

/-! #### Initial and final configurations -/

theorem init_stk (L : List (M.Γ M.k₀)) :
    Function.update (fun _ => []) M.k₀ L = (initList M L).stk := by
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp [initList]
  · simp [initList, h]

theorem halt_stk (L : List (M.Γ M.k₁)) :
    (haltList M L).stk = Function.update (fun _ => []) M.k₁ L := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp [haltList]
  · simp [haltList, h]

theorem init_eq (x : List Bool) :
    initList (pairTM M ia oa) x =
      cfgp M (some (Sum.inr PL.A)) M.initialState none (fun _ => []) (extS x [] []) := by
  apply cfgp_ext
  funext k
  rcases k with k | j
  · rfl
  · cases j <;> rfl

theorem halt_eq (L : List (M.Γ M.k₁)) :
    haltList (pairTM M ia oa) L =
      cfgp M none M.initialState none (Function.update (fun _ => []) M.k₁ L) (extS [] [] []) := by
  apply cfgp_ext
  funext k
  rcases k with k | j
  · by_cases hk : k = M.k₁
    · subst hk
      simp [lift_inl]
    · simp [lift_inl, hk]
  · cases j <;> rfl

theorem iter_trans {α : Type*} {f : α → α} {a b : ℕ} {x y z : α} (h₁ : f^[a] x = y)
    (h₂ : f^[b] y = z) : f^[b + a] x = z := by
  rw [Function.iterate_add_apply, h₁, h₂]

end Construction

/-- A polynomial-time function can be computed alongside a copy of its input. -/
theorem pairing_closed : PNPMission.Link.PairingClosed := by
  intro f hf
  obtain ⟨⟨⟨M, ia, oa⟩, p, hout⟩⟩ := hf
  refine ⟨{ tm := pairTM M ia oa, inputAlphabet := Equiv.refl Bool, outputAlphabet := oa,
            time := p + 4 * Polynomial.X + 5, outputsFun := ?_ }⟩
  intro x
  obtain ⟨⟨s, hs⟩, hsle⟩ := hout x
  have hs' : (flip bind M.step)^[s] (some (initList M (x.map ia.invFun))) =
      some (haltList M ((f x).map oa.invFun)) := hs
  have hle : s ≤ p.eval x.length := hsle
  have hA := A_run M ia oa (fun _ => []) [] x M.initialState none []
  simp only [List.append_nil] at hA
  have hB := B_run M ia oa x.reverse M.initialState none (fun _ => []) []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hB
  have hM : (advance M ia oa)^[s] (some (cfgp M (some (Sum.inl M.main)) M.initialState none
      (Function.update (fun _ => []) M.k₀ (x.map ia.invFun)) (extS [] [] x))) =
      some (cfgp M (some (Sum.inr PL.post)) M.initialState none
        (Function.update (fun _ => []) M.k₁ ((f x).map oa.invFun)) (extS [] [] x)) := by
    rw [init_stk, ← halt_stk]
    exact sim_iter M ia oa (extS [] [] x) none s (initList M (x.map ia.invFun))
      (haltList M ((f x).map oa.invFun)) rfl hs'
  have hP := post_step M ia oa M.initialState none
    (Function.update (fun _ => []) M.k₁ ((f x).map oa.invFun)) (extS [] [] x)
  have hC := C_run M ia oa (Function.update (Function.update (fun _ => []) M.k₁
    ((f x).map oa.invFun)) M.k₁ (oa.invFun false :: Function.update (fun _ => []) M.k₁
      ((f x).map oa.invFun) M.k₁)) x M.initialState none []
  simp only [List.append_nil] at hC
  have hD := D_run M ia oa x.reverse M.initialState none (Function.update (Function.update
    (fun _ => []) M.k₁ ((f x).map oa.invFun)) M.k₁ (oa.invFun false :: Function.update
      (fun _ => []) M.k₁ ((f x).map oa.invFun) M.k₁))
  simp only [List.length_reverse, List.reverse_reverse] at hD
  have hall := iter_trans (iter_trans (iter_trans (iter_trans (iter_trans hA hB) hM) hP) hC) hD
  have hS : Function.update (Function.update (Function.update (fun _ => []) M.k₁
      ((f x).map oa.invFun)) M.k₁ (oa.invFun false :: Function.update (fun _ => []) M.k₁
        ((f x).map oa.invFun) M.k₁)) M.k₁
      ((x.flatMap (fun b => [true, b])).map oa.invFun ++ Function.update (Function.update
        (fun _ => []) M.k₁ ((f x).map oa.invFun)) M.k₁ (oa.invFun false ::
          Function.update (fun _ => []) M.k₁ ((f x).map oa.invFun) M.k₁) M.k₁) =
      Function.update (fun _ => []) M.k₁ ((pairBits x (f x)).map oa.invFun) := by
    simp [Function.update_idem, pairBits]
  refine ⟨⟨(x.length + 1) + ((x.length + 1) + (1 + (s + ((x.length + 1) + (x.length + 1))))),
    ?_⟩, ?_⟩
  · change (advance M ia oa)^[_] (some (initList (pairTM M ia oa) (x.map id))) =
      some (haltList (pairTM M ia oa) ((pairBits x (f x)).map oa.invFun))
    rw [List.map_id, init_eq, halt_eq]
    exact hall.trans (congrArg some
      (congrArg (fun S => cfgp M none M.initialState none S (extS [] [] [])) hS))
  · simp [bitStringEncoding]
    omega

end PNPMission.Link.Pairing

namespace PNPMission.Link.NaeFst

/-! ### Per-clause verdicts from literal values

A finite-state transducer reads the literal values three at a time and writes, for each group,
whether the three values are not all equal. The two-stack machine is the one used for the
extraction, run on this transducer. -/

/-- States: position in the current group of three and the values read so far. -/
abbrev NSt := Fin 3 × Bool × Bool

/-- One step of the transducer. -/
def nδ (s : NSt) (b : Bool) : NSt × Option Bool :=
  if s.1 = 0 then ((1, b, false), none)
  else if s.1 = 1 then ((2, s.2.1, b), none)
  else ((0, false, false), some (!(s.2.1 == s.2.2 && s.2.2 == b)))

/-- Start of a group. -/
def nStart : NSt := (0, false, false)

/-- The optional outputs of the transducer on a string. -/
def fouts : NSt → List Bool → List (Option Bool)
  | _, [] => []
  | q, b :: s => (nδ q b).2 :: fouts (nδ q b).1 s

/-- The final state of the transducer on a string. -/
def fstate : NSt → List Bool → NSt
  | q, [] => q
  | q, b :: s => fstate (nδ q b).1 s

theorem fouts_length (q : NSt) (s : List Bool) : (fouts q s).length = s.length := by
  induction s generalizing q with
  | nil => rfl
  | cons b s ih => simp [fouts, ih]

/-- The verdicts. -/
def nfrun (s : List Bool) : List Bool := (fouts nStart s).filterMap id

theorem nfrun_triple (a b c : Bool) (t : List Bool) :
    nfrun (a :: b :: c :: t) = (!(a == b && b == c)) :: nfrun t := rfl

/-- The verdict of every group of three values. -/
theorem nfrun_spec {α : Type*} (L : List α) (fa fb fc : α → Bool) :
    nfrun (L.flatMap (fun x => [fa x, fb x, fc x])) =
      L.map (fun x => !(fa x == fb x && fb x == fc x)) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons, List.map_cons, ← ih]
    exact nfrun_triple _ _ _ _

section Machine
open Turing

/-- Labels of the verdict machine. -/
inductive Lbl
  | scan | flush
  deriving DecidableEq

instance : Fintype Lbl :=
  Fintype.ofList [Lbl.scan, Lbl.flush] (fun x => by cases x <;> simp)

/-- Stack alphabets: bits on the main stack, optional bits on the auxiliary stack. -/
abbrev ΓX : Bool → Type := fun k => @Bool.rec (fun _ => Type) Bool (Option Bool) k

private abbrev Var := NSt × Option Bool × Option (Option Bool)

private def program : Lbl → TM2.Stmt ΓX Lbl Var
  | .scan =>
    .pop false (fun s o => (s.1, o, s.2.2)) <|
      .branch (fun s => s.2.1.isSome)
        (.push true (fun s => (nδ s.1 (s.2.1.getD false)).2) <|
          .load (fun s => ((nδ s.1 (s.2.1.getD false)).1, s.2.1, s.2.2)) <|
            .goto (fun _ => .scan))
        (.goto (fun _ => .flush))
  | .flush =>
    .pop true (fun s o => (s.1, s.2.1, o)) <|
      .branch (fun s => s.2.2.isSome)
        (.branch (fun s => (s.2.2.getD none).isSome)
          (.push false (fun s => (s.2.2.getD none).getD false) <| .goto (fun _ => .flush))
          (.goto (fun _ => .flush)))
        (.load (fun _ => (nStart, none, none)) .halt)

private abbrev machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ := ΓX
  Λ := Lbl
  main := Lbl.scan
  σ := Var
  initialState := (nStart, none, none)
  m := program

private def cfg (label : Option Lbl) (state : Var) (input : List Bool)
    (aux : List (Option Bool)) : machine.Cfg :=
  ⟨label, state, fun k => @Bool.rec (fun k => List (ΓX k)) input aux k⟩

private abbrev advance : Option machine.Cfg → Option machine.Cfg :=
  fun s => s.bind machine.step

private theorem cfg_eq {l : Option Lbl} {s : Var} {t : ∀ k, List (machine.Γ k)}
    {xs : List Bool} {ys : List (Option Bool)} (hx : t false = xs) (hy : t true = ys) :
    (⟨l, s, t⟩ : machine.Cfg) = cfg l s xs ys := by
  unfold cfg
  congr 1
  funext k
  cases k <;> assumption

private theorem scan_cons (v : Var) (b : Bool) (xs : List Bool) (acc : List (Option Bool)) :
    advance (some (cfg (some Lbl.scan) v (b :: xs) acc)) =
      some (cfg (some Lbl.scan) ((nδ v.1 b).1, some b, v.2.2) xs ((nδ v.1 b).2 :: acc)) := by
  apply congrArg some
  apply cfg_eq <;> rfl

private theorem scan_nil (v : Var) (acc : List (Option Bool)) :
    advance (some (cfg (some Lbl.scan) v [] acc)) =
      some (cfg (some Lbl.flush) (v.1, none, v.2.2) [] acc) := by
  apply congrArg some
  apply cfg_eq <;> rfl

private theorem flush_none (v : Var) (out : List Bool) (acc : List (Option Bool)) :
    advance (some (cfg (some Lbl.flush) v out (none :: acc))) =
      some (cfg (some Lbl.flush) (v.1, v.2.1, some none) out acc) := by
  apply congrArg some
  apply cfg_eq <;> rfl

private theorem flush_some (v : Var) (c : Bool) (out : List Bool) (acc : List (Option Bool)) :
    advance (some (cfg (some Lbl.flush) v out (some c :: acc))) =
      some (cfg (some Lbl.flush) (v.1, v.2.1, some (some c)) (c :: out) acc) := by
  apply congrArg some
  apply cfg_eq <;> rfl

private theorem flush_end (v : Var) (out : List Bool) :
    advance (some (cfg (some Lbl.flush) v out [])) =
      some (cfg none (nStart, none, none) out []) := by
  apply congrArg some
  apply cfg_eq <;> rfl

private theorem scan_run (xs : List Bool) (acc : List (Option Bool)) (v : Var) :
    advance^[xs.length + 1] (some (cfg (some Lbl.scan) v xs acc)) =
      some (cfg (some Lbl.flush) (fstate v.1 xs, none, v.2.2) [] ((fouts v.1 xs).reverse ++ acc)) := by
  induction xs generalizing v acc with
  | nil => exact scan_nil v acc
  | cons b xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, scan_cons, ih]
    simp [fouts, fstate]

private theorem flush_run (acc : List (Option Bool)) (out : List Bool) (v : Var) :
    advance^[acc.length + 1] (some (cfg (some Lbl.flush) v out acc)) =
      some (cfg none (nStart, none, none) ((acc.filterMap id).reverse ++ out) []) := by
  induction acc generalizing out v with
  | nil => exact flush_end v out
  | cons o acc ih =>
    cases o with
    | none =>
      rw [List.length_cons, Function.iterate_succ_apply, flush_none, ih]
      rfl
    | some c =>
      rw [List.length_cons, Function.iterate_succ_apply, flush_some, ih]
      simp

/-- The verdict machine runs in at most `2|s| + 2` steps. -/
theorem computable : PolyTimeComputable nfrun := by
  refine ⟨{ tm := machine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := Polynomial.X + Polynomial.X + 2, outputsFun := ?_ }⟩
  intro xs
  let k := xs.length + 1
  refine ⟨⟨k + k, ?_⟩, ?_⟩
  · have first : advance^[xs.length + 1] (some (cfg (some Lbl.scan) (nStart, none, none) xs [])) =
        some (cfg (some Lbl.flush) (fstate nStart xs, none, none) []
          ((fouts nStart xs).reverse ++ [])) :=
      scan_run xs [] (nStart, none, none)
    rw [List.append_nil] at first
    have last := flush_run (fouts nStart xs).reverse [] (fstate nStart xs, none, none)
    simp only [List.length_reverse, fouts_length, List.append_nil, List.filterMap_reverse,
      List.reverse_reverse] at last
    have hi : initList machine xs = cfg (some Lbl.scan) (nStart, none, none) xs [] := by
      apply cfg_eq <;> rfl
    have ho : haltList machine (nfrun xs) = cfg none (nStart, none, none) (nfrun xs) [] := by
      apply cfg_eq <;> rfl
    change advance^[k + k] (some (initList machine (xs.map id))) =
      some (haltList machine ((nfrun xs).map id))
    rw [List.map_id, List.map_id, hi, ho, Function.iterate_add_apply, first, last]
    rfl
  · simp [k, bitStringEncoding]
    omega

end Machine

end PNPMission.Link.NaeFst
