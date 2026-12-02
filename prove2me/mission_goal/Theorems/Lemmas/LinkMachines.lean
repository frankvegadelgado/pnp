/-
Polynomial-time machines used to link `PNPMission.bhpz_algorithm` to its parts. Everything here
is proved in Lean.

* `Pairing.pairing_closed`: a machine for `f` gives a machine for `x ↦ pairBits x (f x)`.
* `Lookup.computable`, `Lookup.spec`: a machine reads `pairBits x bits` and writes the values of
  the literals of the instance `x` under the dense assignment `bitsToAssignment bits`.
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

/-- `g` writes the values of the three literals of every clause. -/
def LitValueSpec (g : List Bool → List Bool) : Prop :=
  ∀ (m : ℕ) (Φ : Fin m → Clause ℕ) (bits : List Bool),
    g (pairBits (instanceBits (List.ofFn Φ)) bits) =
      (List.ofFn Φ).flatMap (fun cl => [litVal (bitsToAssignment bits) cl.1,
        litVal (bitsToAssignment bits) cl.2.1, litVal (bitsToAssignment bits) cl.2.2])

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

namespace PNPMission.Link.Lookup

/-! ### Values of the literals of an encoded instance under an encoded assignment

The machine reads `pairBits x bits`. It first moves `x` to its own stack and keeps `bits` on the
input stack. For each literal `(v, s)` of `x` it copies `bits` to a work stack `W` and, for every
binary digit `d` of `v` (least significant first), keeps the elements of `W` at the positions of
parity `d` (`selp`), so that the first element of `W` becomes the bit `v` of `bits`
(`selp_spec`). It then writes this bit xor `s`. `proc` and `procSteps` describe the output and the
running time on every input; `spec` proves `LitValueSpec` and `computable` the polynomial
running time. -/

open Turing PNP.Gadget PNP.Semantics
open PNPMission.Link.Helpers (digitPairs digitPairs_cons litBits_append natBits_append)
open PNPMission.Link.Pairing (iter_trans)

/-! #### Selecting positions of one parity -/

/-- The elements at positions `i` with `p xor (i odd) = d`. -/
def selp : Bool → Bool → List Bool → List Bool
  | _, _, [] => []
  | p, d, b :: L => if p = d then b :: selp (!p) d L else selp (!p) d L

theorem selp_len (p d : Bool) (W : List Bool) : (selp p d W).length ≤ W.length := by
  induction W generalizing p with
  | nil => simp [selp]
  | cons b L ih =>
    have h1 := ih (!p)
    show (if p = d then b :: selp (!p) d L else selp (!p) d L).length ≤ (b :: L).length
    split
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

theorem selp_spec : ∀ W : List Bool,
    (∀ p k, (selp p p W).getD k false = W.getD (2 * k) false) ∧
      (∀ p k, (selp p (!p) W).getD k false = W.getD (2 * k + 1) false)
  | [] => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | b :: L =>
    have ih := selp_spec L
    ⟨fun p k => by
      cases k with
      | zero => simp [selp]
      | succ k =>
        have h1 : selp p p (b :: L) = b :: selp (!p) p L := by simp [selp]
        have h2 := ih.2 (!p) k
        rw [Bool.not_not] at h2
        rw [h1, List.getD_cons_succ, h2, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
          List.getD_cons_succ],
     fun p k => by
      have h1 : selp p (!p) (b :: L) = selp (!p) (!p) L := by cases p <;> simp [selp]
      rw [h1, ih.1 (!p) k, List.getD_cons_succ]⟩

theorem selp_ff (W : List Bool) (k : ℕ) :
    (selp false false W).getD k false = W.getD (2 * k) false := (selp_spec W).1 false k

theorem selp_ft (W : List Bool) (k : ℕ) :
    (selp false true W).getD k false = W.getD (1 + 2 * k) false := by
  rw [Nat.add_comm]
  exact (selp_spec W).2 false k

theorem head_getD (W : List Bool) : W.head?.getD false = W.getD 0 false := by
  cases W <;> rfl

/-! #### One literal -/

/-- The value read for one literal and the rest of the encoding. -/
def num : List Bool → List Bool → Bool × List Bool
  | true :: d :: X, W => num X (selp false d W)
  | [true], W => num [] (selp false false W)
  | X, W => ((W.head?.getD false) ^^ (X.tail.head?.getD false), X.tail.tail)

/-- The number of steps for one literal. -/
def numSteps : List Bool → List Bool → ℕ
  | true :: d :: X, W =>
    numSteps X (selp false d W) + ((selp false d W).length + 1) + (W.length + 1) + 1 + 1
  | [true], W =>
    numSteps [] (selp false false W) + ((selp false false W).length + 1) + (W.length + 1) + 1 + 1
  | _, W => W.tail.length + 1 + 1 + 1 + 1

theorem num_rest_le : ∀ X W : List Bool, (num X W).2.length ≤ X.length
  | true :: d :: X, W => by
    have := num_rest_le X (selp false d W)
    show (num X (selp false d W)).2.length ≤ _
    simp only [List.length_cons]
    omega
  | [true], W => by
    have := num_rest_le [] (selp false false W)
    show (num [] (selp false false W)).2.length ≤ _
    simp only [List.length_cons] at this ⊢
    omega
  | false :: X, W => by
    show X.tail.length ≤ (false :: X).length
    simp only [List.length_tail, List.length_cons]
    omega
  | [], W => by
    show ([] : List Bool).length ≤ _
    simp

theorem num_digits (ds : List ℕ) (hds : ∀ d ∈ ds, d < 2) (s : Bool) (rest : List Bool) :
    ∀ W : List Bool,
      num (digitPairs ds ++ false :: s :: rest) W = (W.getD (Nat.ofDigits 2 ds) false ^^ s, rest) := by
  induction ds with
  | nil =>
    intro W
    show (W.head?.getD false ^^ s, rest) = _
    rw [Nat.ofDigits_nil, head_getD]
  | cons d ds ih =>
    intro W
    rw [digitPairs_cons]
    show num (digitPairs ds ++ false :: s :: rest) (selp false (decide (d = 1)) W) = _
    rw [ih (fun x hx => hds x (by simp [hx])), Nat.ofDigits_cons]
    have hd : d < 2 := hds d (by simp)
    have key : (selp false (decide (d = 1)) W).getD (Nat.ofDigits 2 ds) false =
        W.getD (d + 2 * Nat.ofDigits 2 ds) false := by
      rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
      · simpa using selp_ff W (Nat.ofDigits 2 ds)
      · simpa using selp_ft W (Nat.ofDigits 2 ds)
    rw [key]

/-! #### The whole encoding -/

/-- The values written for the encoding `X` with assignment bits `L`. -/
def proc (L : List Bool) : List Bool → List Bool
  | [] => []
  | false :: X => proc L X
  | true :: X => (num X L).1 :: proc L (num X L).2
termination_by X => X.length
decreasing_by
  all_goals simp_wf
  all_goals first | omega | exact num_rest_le _ _

/-- The number of steps of the main loop. -/
def procSteps (L : List Bool) : List Bool → ℕ
  | [] => 1
  | false :: X => procSteps L X + 1
  | true :: X => procSteps L (num X L).2 + numSteps X L + (L.length + 1) + (L.length + 1) +
      (L.length + 1) + 1
termination_by X => X.length
decreasing_by
  all_goals simp_wf
  all_goals first | omega | exact num_rest_le _ _

theorem proc_nil (L : List Bool) : proc L [] = [] := by rw [proc]
theorem proc_false (L X : List Bool) : proc L (false :: X) = proc L X := by rw [proc]
theorem proc_true (L X : List Bool) :
    proc L (true :: X) = (num X L).1 :: proc L (num X L).2 := by rw [proc]
theorem procSteps_nil (L : List Bool) : procSteps L [] = 1 := by rw [procSteps]
theorem procSteps_false (L X : List Bool) : procSteps L (false :: X) = procSteps L X + 1 := by
  rw [procSteps]
theorem procSteps_true (L X : List Bool) :
    procSteps L (true :: X) = procSteps L (num X L).2 + numSteps X L + (L.length + 1) +
      (L.length + 1) + (L.length + 1) + 1 := by
  rw [procSteps]

theorem proc_lit (L : List Bool) (l : ℕ × Bool) (t : List Bool) :
    proc L (litBits l ++ t) = (L.getD l.1 false ^^ l.2) :: proc L t := by
  rw [litBits_append, proc_true, natBits_append,
    num_digits (Nat.digits 2 l.1) (fun d hd => Nat.digits_lt_base (by norm_num) hd)]
  simp only [Nat.ofDigits_digits]

theorem proc_inst (L : List Bool) (Ls : List (Clause ℕ)) :
    proc L (instanceBits Ls) = Ls.flatMap (fun cl => [L.getD cl.1.1 false ^^ cl.1.2,
      L.getD cl.2.1.1 false ^^ cl.2.1.2, L.getD cl.2.2.1 false ^^ cl.2.2.2]) := by
  induction Ls with
  | nil => exact proc_nil L
  | cons cl cs ih =>
    rcases cl with ⟨l₁, l₂, l₃⟩
    have e := PNPMission.Link.Helpers.inst_cons_append l₁ l₂ l₃ cs []
    rw [List.append_nil, List.append_nil] at e
    rw [e, proc_lit, proc_lit, proc_lit, proc_false, ih]
    rfl

/-- Separating the paired input from the assignment bits. -/
def split : List Bool → List Bool → List Bool × List Bool
  | true :: b :: I, acc => split I (b :: acc)
  | [true], acc => (false :: acc, [])
  | false :: I, acc => (acc, I)
  | [], acc => (acc, [])

/-- The number of steps of the separation. -/
def splitSteps : List Bool → ℕ
  | true :: _ :: I => splitSteps I + 1 + 1
  | [true] => 3
  | _ => 1

theorem split_pairs (x R acc : List Bool) :
    split (x.flatMap (fun b => [true, b]) ++ false :: R) acc = (x.reverse ++ acc, R) := by
  induction x generalizing acc with
  | nil => rfl
  | cons b x ih =>
    show split (x.flatMap (fun b => [true, b]) ++ false :: R) (b :: acc) = _
    rw [ih]
    simp

theorem splitSteps_le : ∀ I : List Bool, splitSteps I ≤ 2 * I.length + 1
  | true :: _ :: I => by
    have := splitSteps_le I
    show splitSteps I + 1 + 1 ≤ _
    simp only [List.length_cons]
    omega
  | [true] => by decide
  | false :: I => by show 1 ≤ _; omega
  | [] => by decide

theorem split_len : ∀ I acc : List Bool,
    (split I acc).1.length ≤ I.length + acc.length ∧ (split I acc).2.length ≤ I.length
  | true :: b :: I, acc => by
    have := split_len I (b :: acc)
    show (split I (b :: acc)).1.length ≤ _ ∧ (split I (b :: acc)).2.length ≤ _
    simp only [List.length_cons] at this ⊢
    omega
  | [true], acc => by
    show (false :: acc).length ≤ _ ∧ ([] : List Bool).length ≤ _
    simp
  | false :: I, acc => by
    show acc.length ≤ _ ∧ I.length ≤ _
    simp only [List.length_cons]
    omega
  | [], acc => by
    show acc.length ≤ _ ∧ ([] : List Bool).length ≤ _
    simp

/-- The map computed by the machine. -/
def g (inp : List Bool) : List Bool := proc (split inp []).2 (split inp []).1.reverse

/-- On encoded inputs the machine writes the values of the literals. -/
theorem spec : PNPMission.Link.LitValueSpec g := by
  intro m Φ bits
  have e : pairBits (instanceBits (List.ofFn Φ)) bits =
      (instanceBits (List.ofFn Φ)).flatMap (fun b => [true, b]) ++ false :: bits := by
    simp [pairBits]
  unfold g
  simp only [e, split_pairs, List.append_nil, List.reverse_reverse]
  rw [proc_inst]
  rfl

/-! #### Lengths and step bounds -/

theorem proc_len (L : List Bool) (n : ℕ) : ∀ X : List Bool, X.length ≤ n →
    (proc L X).length ≤ X.length := by
  induction n with
  | zero =>
    intro X hX
    rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0), proc_nil]
  | succ n ih =>
    intro X hX
    rcases X with _ | ⟨_ | _, X⟩
    · rw [proc_nil]
    · rw [proc_false]
      have := ih X (by simp at hX; omega)
      simp only [List.length_cons]
      omega
    · rw [proc_true]
      have h1 := num_rest_le X L
      have := ih (num X L).2 (by simp at hX; omega)
      simp only [List.length_cons]
      omega

theorem numSteps_bound (L : ℕ) : ∀ X W : List Bool, W.length ≤ L →
    numSteps X W + (2 * L + 6) * (num X W).2.length ≤ (2 * L + 6) * (X.length + 1)
  | true :: d :: X, W, hW => by
    have hs : (selp false d W).length ≤ L := le_trans (selp_len false d W) hW
    have ih := numSteps_bound L X (selp false d W) hs
    show numSteps X (selp false d W) + ((selp false d W).length + 1) + (W.length + 1) + 1 + 1 +
      (2 * L + 6) * (num X (selp false d W)).2.length ≤ _
    simp only [List.length_cons]
    nlinarith
  | [true], W, hW => by
    have hs : (selp false false W).length ≤ L := le_trans (selp_len false false W) hW
    have ih := numSteps_bound L [] (selp false false W) hs
    show numSteps [] (selp false false W) + ((selp false false W).length + 1) + (W.length + 1) +
      1 + 1 + (2 * L + 6) * (num [] (selp false false W)).2.length ≤ _
    simp only [List.length_cons, List.length_nil] at ih ⊢
    nlinarith
  | false :: X, W, hW => by
    show W.tail.length + 1 + 1 + 1 + 1 + (2 * L + 6) * X.tail.length ≤ _
    have h1 : W.tail.length ≤ L := le_trans (by simp) hW
    have h2 : X.tail.length ≤ X.length := by simp
    have h3 := Nat.mul_le_mul_left (2 * L + 6) h2
    simp only [List.length_cons]
    nlinarith
  | [], W, hW => by
    show W.tail.length + 1 + 1 + 1 + 1 + (2 * L + 6) * ([] : List Bool).tail.length ≤ _
    have h1 : W.tail.length ≤ L := le_trans (by simp) hW
    simp only [List.tail_nil, List.length_nil]
    nlinarith

theorem procSteps_bound (L : List Bool) (n : ℕ) : ∀ X : List Bool, X.length ≤ n →
    procSteps L X ≤ (5 * L.length + 10) * (X.length + 1) := by
  induction n with
  | zero =>
    intro X hX
    rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0), procSteps_nil]
    nlinarith
  | succ n ih =>
    intro X hX
    rcases X with _ | ⟨_ | _, X⟩
    · rw [procSteps_nil]
      nlinarith
    · rw [procSteps_false]
      have := ih X (by simp at hX; omega)
      simp only [List.length_cons]
      nlinarith
    · rw [procSteps_true]
      have hr := num_rest_le X L
      have h1 := numSteps_bound L.length X L le_rfl
      have h2 := ih (num X L).2 (by simp at hX; omega)
      have h3 := Nat.mul_le_mul_left (3 * L.length + 4) hr
      simp only [List.length_cons]
      nlinarith

/-! #### The machine -/

/-- Stacks. -/
inductive SK
  | I | X1 | X | W | T | U | O | R
  deriving DecidableEq

instance : Fintype SK :=
  Fintype.ofList [SK.I, SK.X1, SK.X, SK.W, SK.T, SK.U, SK.O, SK.R] (fun x => by cases x <;> simp)

/-- Labels. -/
inductive Lbl
  | P0 | P0b | P1 | P2 | C1 | C2 | C3 | N | ND | F | G | E | S | CL | F1 | F2 | Fz
  deriving DecidableEq

instance : Fintype Lbl :=
  Fintype.ofList [Lbl.P0, Lbl.P0b, Lbl.P1, Lbl.P2, Lbl.C1, Lbl.C2, Lbl.C3, Lbl.N, Lbl.ND, Lbl.F,
    Lbl.G, Lbl.E, Lbl.S, Lbl.CL, Lbl.F1, Lbl.F2, Lbl.Fz] (fun x => by cases x <;> simp)

/-- All stacks hold bits. -/
abbrev ΓL : SK → Type := fun _ => Bool

/-- Internal state: the last bit popped, a parity and a stored bit. -/
abbrev Var := Option Bool × Bool × Bool

/-- Move all of stack `s` onto stack `t`. -/
def mv (s t : SK) (self next : Lbl) : TM2.Stmt ΓL Lbl Var :=
  .pop s (fun v o => (o, v.2)) <|
    .branch (fun v => v.1.isSome)
      (.push t (fun v => v.1.getD false) <| .goto (fun _ => self))
      (.goto (fun _ => next))

/-- Empty stack `s`. -/
def clr (s : SK) (self next : Lbl) : TM2.Stmt ΓL Lbl Var :=
  .pop s (fun v o => (o, v.2)) <|
    .branch (fun v => v.1.isSome) (.goto (fun _ => self)) (.goto (fun _ => next))

/-- The program. -/
def program : Lbl → TM2.Stmt ΓL Lbl Var
  | .P0 => .pop SK.I (fun v o => (o, v.2)) <| .goto (fun v => bif v.1.getD false then .P0b else .P1)
  | .P0b => .pop SK.I (fun v o => (o, v.2)) <| .push SK.X1 (fun v => v.1.getD false) <|
      .goto (fun _ => .P0)
  | .P1 => mv SK.X1 SK.X .P1 .P2
  | .P2 => .pop SK.X (fun v o => (o, v.2)) <| .goto (fun v => match v.1 with
      | some true => .C1
      | some false => .P2
      | none => .F1)
  | .C1 => .pop SK.I (fun v o => (o, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.push SK.T (fun v => v.1.getD false) <| .push SK.U (fun v => v.1.getD false) <|
          .goto (fun _ => .C1))
        (.goto (fun _ => .C2))
  | .C2 => mv SK.T SK.I .C2 .C3
  | .C3 => mv SK.U SK.W .C3 .N
  | .N => .pop SK.X (fun v o => (o, v.2)) <| .goto (fun v => bif v.1.getD false then .ND else .E)
  | .ND => .pop SK.X (fun _ o => (o, false, o.getD false)) <| .goto (fun _ => .F)
  | .F => .pop SK.W (fun v o => (o, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.branch (fun v => v.2.1 == v.2.2)
          (.push SK.T (fun v => v.1.getD false) <| .load (fun v => (v.1, !v.2.1, v.2.2)) <|
            .goto (fun _ => .F))
          (.load (fun v => (v.1, !v.2.1, v.2.2)) <| .goto (fun _ => .F)))
        (.goto (fun _ => .G))
  | .G => mv SK.T SK.W .G .N
  | .E => .pop SK.W (fun v o => (o, v.2.1, o.getD false)) <| .goto (fun _ => .S)
  | .S => .pop SK.X (fun v o => (o, v.2.1, v.2.2 ^^ o.getD false)) <|
      .push SK.O (fun v => v.2.2) <| .goto (fun _ => .CL)
  | .CL => clr SK.W .CL .P2
  | .F1 => clr SK.I .F1 .F2
  | .F2 => mv SK.O SK.R .F2 .Fz
  | .Fz => .load (fun _ => (none, false, false)) .halt

/-- The machine. -/
abbrev machine : FinTM2 where
  K := SK
  k₀ := SK.I
  k₁ := SK.R
  Γ := ΓL
  Λ := Lbl
  main := Lbl.P0
  σ := Var
  initialState := (none, false, false)
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := program

/-- Configurations. -/
abbrev CfgL : Type := TM2.Cfg ΓL Lbl Var

/-- One step. -/
abbrev advance : Option CfgL → Option CfgL := fun s => s.bind machine.step

/-- The stacks from eight lists. -/
def stk (I X1 X W T U O R : List Bool) : ∀ k, List (ΓL k)
  | .I => I | .X1 => X1 | .X => X | .W => W | .T => T | .U => U | .O => O | .R => R

/-- A configuration. -/
def cfg (l : Option Lbl) (v : Var) (I X1 X W T U O R : List Bool) : CfgL :=
  ⟨l, v, stk I X1 X W T U O R⟩

theorem cfg_eq {l : Option Lbl} {v : Var} {t : ∀ k, List (ΓL k)} {I X1 X W T U O R : List Bool}
    (h : t = stk I X1 X W T U O R) : (⟨l, v, t⟩ : CfgL) = cfg l v I X1 X W T U O R := by
  subst h
  rfl

theorem iter_step {α : Type*} {f : α → α} {x y z : α} {n : ℕ} (h₁ : f x = y) (h₂ : f^[n] y = z) :
    f^[n + 1] x = z := by
  rw [Function.iterate_succ_apply, h₁, h₂]

/-! #### Single steps -/

section Steps
variable (I X1 X W T U O R : List Bool) (v : Var) (b : Bool)

theorem P0_true : advance (some (cfg (some .P0) v (true :: I) X1 X W T U O R)) =
    some (cfg (some .P0b) (some true, v.2) I X1 X W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P0_false : advance (some (cfg (some .P0) v (false :: I) X1 X W T U O R)) =
    some (cfg (some .P1) (some false, v.2) I X1 X W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P0_nil : advance (some (cfg (some .P0) v [] X1 X W T U O R)) =
    some (cfg (some .P1) (none, v.2) [] X1 X W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P0b_cons : advance (some (cfg (some .P0b) v (b :: I) X1 X W T U O R)) =
    some (cfg (some .P0) (some b, v.2) I (b :: X1) X W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P0b_nil : advance (some (cfg (some .P0b) v [] X1 X W T U O R)) =
    some (cfg (some .P0) (none, v.2) [] (false :: X1) X W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P1_cons : advance (some (cfg (some .P1) v I (b :: X1) X W T U O R)) =
    some (cfg (some .P1) (some b, v.2) I X1 (b :: X) W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P1_nil : advance (some (cfg (some .P1) v I [] X W T U O R)) =
    some (cfg (some .P2) (none, v.2) I [] X W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P2_true : advance (some (cfg (some .P2) v I X1 (true :: X) W T U O R)) =
    some (cfg (some .C1) (some true, v.2) I X1 X W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P2_false : advance (some (cfg (some .P2) v I X1 (false :: X) W T U O R)) =
    some (cfg (some .P2) (some false, v.2) I X1 X W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P2_nil : advance (some (cfg (some .P2) v I X1 [] W T U O R)) =
    some (cfg (some .F1) (none, v.2) I X1 [] W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem C1_cons : advance (some (cfg (some .C1) v (b :: I) X1 X W T U O R)) =
    some (cfg (some .C1) (some b, v.2) I X1 X W (b :: T) (b :: U) O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem C1_nil : advance (some (cfg (some .C1) v [] X1 X W T U O R)) =
    some (cfg (some .C2) (none, v.2) [] X1 X W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem C2_cons : advance (some (cfg (some .C2) v I X1 X W (b :: T) U O R)) =
    some (cfg (some .C2) (some b, v.2) (b :: I) X1 X W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem C2_nil : advance (some (cfg (some .C2) v I X1 X W [] U O R)) =
    some (cfg (some .C3) (none, v.2) I X1 X W [] U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem C3_cons : advance (some (cfg (some .C3) v I X1 X W T (b :: U) O R)) =
    some (cfg (some .C3) (some b, v.2) I X1 X (b :: W) T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem C3_nil : advance (some (cfg (some .C3) v I X1 X W T [] O R)) =
    some (cfg (some .N) (none, v.2) I X1 X W T [] O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem N_true : advance (some (cfg (some .N) v I X1 (true :: X) W T U O R)) =
    some (cfg (some .ND) (some true, v.2) I X1 X W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem N_false : advance (some (cfg (some .N) v I X1 (false :: X) W T U O R)) =
    some (cfg (some .E) (some false, v.2) I X1 X W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem N_nil : advance (some (cfg (some .N) v I X1 [] W T U O R)) =
    some (cfg (some .E) (none, v.2) I X1 [] W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem ND_cons : advance (some (cfg (some .ND) v I X1 (b :: X) W T U O R)) =
    some (cfg (some .F) (some b, false, b) I X1 X W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem ND_nil : advance (some (cfg (some .ND) v I X1 [] W T U O R)) =
    some (cfg (some .F) (none, false, false) I X1 [] W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F_nil : advance (some (cfg (some .F) v I X1 X [] T U O R)) =
    some (cfg (some .G) (none, v.2) I X1 X [] T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F_step (o : Option Bool) (p d : Bool) :
    advance (some (cfg (some .F) (o, p, d) I X1 X (b :: W) T U O R)) =
      some (cfg (some .F) (some b, !p, d) I X1 X W (if p = d then b :: T else T) U O R) := by
  cases p <;> cases d <;>
    (apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl)
theorem G_cons : advance (some (cfg (some .G) v I X1 X W (b :: T) U O R)) =
    some (cfg (some .G) (some b, v.2) I X1 X (b :: W) T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem G_nil : advance (some (cfg (some .G) v I X1 X W [] U O R)) =
    some (cfg (some .N) (none, v.2) I X1 X W [] U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem E_step : advance (some (cfg (some .E) v I X1 X W T U O R)) =
    some (cfg (some .S) (W.head?, v.2.1, W.head?.getD false) I X1 X W.tail T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem S_step : advance (some (cfg (some .S) v I X1 X W T U O R)) =
    some (cfg (some .CL) (X.head?, v.2.1, v.2.2 ^^ X.head?.getD false) I X1 X.tail W T U
      ((v.2.2 ^^ X.head?.getD false) :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem CL_cons : advance (some (cfg (some .CL) v I X1 X (b :: W) T U O R)) =
    some (cfg (some .CL) (some b, v.2) I X1 X W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem CL_nil : advance (some (cfg (some .CL) v I X1 X [] T U O R)) =
    some (cfg (some .P2) (none, v.2) I X1 X [] T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F1_cons : advance (some (cfg (some .F1) v (b :: I) X1 X W T U O R)) =
    some (cfg (some .F1) (some b, v.2) I X1 X W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F1_nil : advance (some (cfg (some .F1) v [] X1 X W T U O R)) =
    some (cfg (some .F2) (none, v.2) [] X1 X W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F2_cons : advance (some (cfg (some .F2) v I X1 X W T U (b :: O) R)) =
    some (cfg (some .F2) (some b, v.2) I X1 X W T U O (b :: R)) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F2_nil : advance (some (cfg (some .F2) v I X1 X W T U [] R)) =
    some (cfg (some .Fz) (none, v.2) I X1 X W T U [] R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Fz_step : advance (some (cfg (some .Fz) v I X1 X W T U O R)) =
    some (cfg none (none, false, false) I X1 X W T U O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl

end Steps

/-! #### Loops -/

theorem P1_run (I X W T U O R : List Bool) : ∀ (X1 X' : List Bool) (v : Var),
    advance^[X1.length + 1] (some (cfg (some .P1) v I X1 X' W T U O R)) =
      some (cfg (some .P2) (none, v.2) I [] (X1.reverse ++ X') W T U O R)
  | [], X', v => iter_step (P1_nil I X' W T U O R v) rfl
  | b :: X1, X', v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (P1_cons I X1 X' W T U O R v b) (P1_run I X W T U O R X1 (b :: X') (some b, v.2))

theorem C1_run (X1 X W O R : List Bool) : ∀ (I T U : List Bool) (v : Var),
    advance^[I.length + 1] (some (cfg (some .C1) v I X1 X W T U O R)) =
      some (cfg (some .C2) (none, v.2) [] X1 X W (I.reverse ++ T) (I.reverse ++ U) O R)
  | [], T, U, v => iter_step (C1_nil X1 X W T U O R v) rfl
  | b :: I, T, U, v => by
    rw [List.reverse_cons, List.append_assoc, List.append_assoc]
    exact iter_step (C1_cons I X1 X W T U O R v b) (C1_run X1 X W O R I (b :: T) (b :: U) (some b, v.2))

theorem C2_run (X1 X W U O R : List Bool) : ∀ (T I : List Bool) (v : Var),
    advance^[T.length + 1] (some (cfg (some .C2) v I X1 X W T U O R)) =
      some (cfg (some .C3) (none, v.2) (T.reverse ++ I) X1 X W [] U O R)
  | [], I, v => iter_step (C2_nil I X1 X W U O R v) rfl
  | b :: T, I, v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (C2_cons I X1 X W T U O R v b) (C2_run X1 X W U O R T (b :: I) (some b, v.2))

theorem C3_run (I X1 X T O R : List Bool) : ∀ (U W : List Bool) (v : Var),
    advance^[U.length + 1] (some (cfg (some .C3) v I X1 X W T U O R)) =
      some (cfg (some .N) (none, v.2) I X1 X (U.reverse ++ W) T [] O R)
  | [], W, v => iter_step (C3_nil I X1 X W T O R v) rfl
  | b :: U, W, v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (C3_cons I X1 X W T U O R v b) (C3_run I X1 X T O R U (b :: W) (some b, v.2))

theorem G_run (I X1 X U O R : List Bool) : ∀ (T W : List Bool) (v : Var),
    advance^[T.length + 1] (some (cfg (some .G) v I X1 X W T U O R)) =
      some (cfg (some .N) (none, v.2) I X1 X (T.reverse ++ W) [] U O R)
  | [], W, v => iter_step (G_nil I X1 X W U O R v) rfl
  | b :: T, W, v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (G_cons I X1 X W T U O R v b) (G_run I X1 X U O R T (b :: W) (some b, v.2))

theorem CL_run (I X1 X T U O R : List Bool) : ∀ (W : List Bool) (v : Var),
    advance^[W.length + 1] (some (cfg (some .CL) v I X1 X W T U O R)) =
      some (cfg (some .P2) (none, v.2) I X1 X [] T U O R)
  | [], v => iter_step (CL_nil I X1 X T U O R v) rfl
  | b :: W, v => iter_step (CL_cons I X1 X W T U O R v b) (CL_run I X1 X T U O R W (some b, v.2))

theorem F1_run (X1 X W T U O R : List Bool) : ∀ (I : List Bool) (v : Var),
    advance^[I.length + 1] (some (cfg (some .F1) v I X1 X W T U O R)) =
      some (cfg (some .F2) (none, v.2) [] X1 X W T U O R)
  | [], v => iter_step (F1_nil X1 X W T U O R v) rfl
  | b :: I, v => iter_step (F1_cons I X1 X W T U O R v b) (F1_run X1 X W T U O R I (some b, v.2))

theorem F2_run (I X1 X W T U : List Bool) : ∀ (O R : List Bool) (v : Var),
    advance^[O.length + 1] (some (cfg (some .F2) v I X1 X W T U O R)) =
      some (cfg (some .Fz) (none, v.2) I X1 X W T U [] (O.reverse ++ R))
  | [], R, v => iter_step (F2_nil I X1 X W T U R v) rfl
  | b :: O, R, v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (F2_cons I X1 X W T U O R v b) (F2_run I X1 X W T U O (b :: R) (some b, v.2))

theorem F_run (I X1 X U O R : List Bool) : ∀ (W T : List Bool) (p d : Bool) (o : Option Bool),
    ∃ v', advance^[W.length + 1] (some (cfg (some .F) (o, p, d) I X1 X W T U O R)) =
      some (cfg (some .G) v' I X1 X [] ((selp p d W).reverse ++ T) U O R)
  | [], T, p, d, o => ⟨_, iter_step (F_nil I X1 X T U O R (o, p, d)) rfl⟩
  | b :: W, T, p, d, o => by
    obtain ⟨v', h⟩ := F_run I X1 X U O R W (if p = d then b :: T else T) (!p) d (some b)
    refine ⟨v', ?_⟩
    have e : (selp p d (b :: W)).reverse ++ T =
        (selp (!p) d W).reverse ++ (if p = d then b :: T else T) := by
      by_cases hpd : p = d <;> simp [selp, hpd]
    rw [e]
    exact iter_step (F_step I X1 X W T U O R b o p d) h

theorem split_run (X W T U O R : List Bool) : ∀ (I acc : List Bool) (v : Var),
    ∃ v', advance^[splitSteps I] (some (cfg (some .P0) v I acc X W T U O R)) =
      some (cfg (some .P1) v' (split I acc).2 (split I acc).1 X W T U O R)
  | true :: b :: I, acc, v => by
    obtain ⟨v', h⟩ := split_run X W T U O R I (b :: acc) (some b, v.2)
    exact ⟨v', iter_step (P0_true (b :: I) acc X W T U O R v)
      (iter_step (P0b_cons I acc X W T U O R (some true, v.2) b) h)⟩
  | [true], acc, v => ⟨_, iter_step (P0_true [] acc X W T U O R v)
      (iter_step (P0b_nil acc X W T U O R (some true, v.2))
        (iter_step (P0_nil (false :: acc) X W T U O R (none, v.2)) rfl))⟩
  | false :: I, acc, v => ⟨_, iter_step (P0_false I acc X W T U O R v) rfl⟩
  | [], acc, v => ⟨_, iter_step (P0_nil acc X W T U O R v) rfl⟩

theorem num_run (I O : List Bool) : ∀ (X W : List Bool) (v : Var),
    ∃ v', advance^[numSteps X W] (some (cfg (some .N) v I [] X W [] [] O [])) =
      some (cfg (some .P2) v' I [] (num X W).2 [] [] [] ((num X W).1 :: O) [])
  | true :: d :: X, W, v => by
    obtain ⟨vF, hF⟩ := F_run I [] X [] O [] W [] false d (some d)
    simp only [List.append_nil] at hF
    have hG := G_run I [] X [] O [] ((selp false d W).reverse ++ []) [] vF
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hG
    obtain ⟨vR, hR⟩ := num_run I O X (selp false d W) (none, vF.2)
    exact ⟨vR, iter_step (N_true I [] (d :: X) W [] [] O [] v)
      (iter_step (ND_cons I [] X W [] [] O [] (some true, v.2) d)
        (iter_trans hF (iter_trans hG hR)))⟩
  | [true], W, v => by
    obtain ⟨vF, hF⟩ := F_run I [] [] [] O [] W [] false false none
    simp only [List.append_nil] at hF
    have hG := G_run I [] [] [] O [] ((selp false false W).reverse ++ []) [] vF
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hG
    obtain ⟨vR, hR⟩ := num_run I O [] (selp false false W) (none, vF.2)
    exact ⟨vR, iter_step (N_true I [] [] W [] [] O [] v)
      (iter_step (ND_nil I [] W [] [] O [] (some true, v.2))
        (iter_trans hF (iter_trans hG hR)))⟩
  | false :: X, W, v =>
    ⟨_, iter_step (N_false I [] X W [] [] O [] v)
      (iter_step (E_step I [] X W [] [] O [] (some false, v.2))
        (iter_step (S_step I [] X W.tail [] [] O [] _)
          (CL_run I [] X.tail [] [] _ [] W.tail _)))⟩
  | [], W, v =>
    ⟨_, iter_step (N_nil I [] W [] [] O [] v)
      (iter_step (E_step I [] [] W [] [] O [] (none, v.2))
        (iter_step (S_step I [] [] W.tail [] [] O [] _)
          (CL_run I [] [] [] [] _ [] W.tail _)))⟩

theorem proc_run (L : List Bool) (n : ℕ) : ∀ (X O : List Bool) (v : Var), X.length ≤ n →
    ∃ v', advance^[procSteps L X] (some (cfg (some .P2) v L [] X [] [] [] O [])) =
      some (cfg (some .F1) v' L [] [] [] [] [] ((proc L X).reverse ++ O) []) := by
  induction n with
  | zero =>
    intro X O v hX
    rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0), procSteps_nil, proc_nil]
    exact ⟨_, iter_step (P2_nil L [] [] [] [] O [] v) rfl⟩
  | succ n ih =>
    intro X O v hX
    rcases X with _ | ⟨_ | _, X⟩
    · rw [procSteps_nil, proc_nil]
      exact ⟨_, iter_step (P2_nil L [] [] [] [] O [] v) rfl⟩
    · rw [procSteps_false, proc_false]
      obtain ⟨v', h⟩ := ih X O (some false, v.2) (by simp at hX; omega)
      exact ⟨v', iter_step (P2_false L [] X [] [] [] O [] v) h⟩
    · rw [procSteps_true, proc_true, List.reverse_cons, List.append_assoc]
      have hC1 := C1_run [] X [] O [] L [] [] (some true, v.2)
      simp only [List.append_nil] at hC1
      have hC2 := C2_run [] X [] L.reverse O [] L.reverse [] (none, v.2)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hC2
      have hC3 := C3_run L [] X [] O [] L.reverse [] (none, v.2)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hC3
      obtain ⟨vN, hN⟩ := num_run L O X L (none, v.2)
      obtain ⟨vR, hR⟩ := ih (num X L).2 ((num X L).1 :: O) vN
        (le_trans (num_rest_le X L) (by simp at hX; omega))
      exact ⟨vR, iter_step (P2_true L [] X [] [] [] O [] v)
        (iter_trans hC1 (iter_trans hC2 (iter_trans hC3 (iter_trans hN hR))))⟩

/-- The machine computes `g` in polynomial time. -/
theorem computable : PolyTimeComputable g := by
  refine ⟨{ tm := machine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := 5 * Polynomial.X ^ 2 + 20 * Polynomial.X + 15, outputsFun := ?_ }⟩
  intro inp
  have e1 := split_run [] [] [] [] [] [] inp [] (none, false, false)
  have h1 := e1.choose_spec
  have h2 := P1_run (split inp []).2 [] [] [] [] [] [] (split inp []).1 [] e1.choose
  simp only [List.append_nil] at h2
  have e3 := proc_run (split inp []).2 (split inp []).1.reverse.length
    (split inp []).1.reverse [] (none, e1.choose.2) le_rfl
  simp only [List.append_nil] at e3
  have h3 := e3.choose_spec
  have h4 := F1_run [] [] [] [] [] (g inp).reverse [] (split inp []).2 e3.choose
  have h5 := F2_run [] [] [] [] [] [] (g inp).reverse [] (none, e3.choose.2)
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h5
  have h6 : advance^[0 + 1] (some (cfg (some .Fz) (none, e3.choose.2) [] [] [] [] [] [] [] (g inp))) =
      some (cfg none (none, false, false) [] [] [] [] [] [] [] (g inp)) :=
    iter_step (Fz_step [] [] [] [] [] [] [] (g inp) (none, e3.choose.2)) rfl
  have hall := iter_trans (iter_trans (iter_trans (iter_trans (iter_trans h1 h2) h3) h4) h5) h6
  have hi : initList machine inp = cfg (some .P0) (none, false, false) inp [] [] [] [] [] [] [] := by
    apply cfg_eq; funext k; cases k <;> rfl
  have ho : haltList machine (g inp) = cfg none (none, false, false) [] [] [] [] [] [] [] (g inp) := by
    apply cfg_eq; funext k; cases k <;> rfl
  have hb : 0 + 1 + ((g inp).length + 1 + ((split inp []).2.length + 1 +
      (procSteps (split inp []).2 (split inp []).1.reverse +
        ((split inp []).1.length + 1 + splitSteps inp)))) ≤
      5 * inp.length ^ 2 + 20 * inp.length + 15 := by
    have hs := splitSteps_le inp
    have hl := split_len inp []
    simp only [List.length_nil, Nat.add_zero] at hl
    obtain ⟨hl1, hl2⟩ := hl
    have hp := procSteps_bound (split inp []).2 (split inp []).1.reverse.length
      (split inp []).1.reverse le_rfl
    rw [List.length_reverse] at hp
    have hg := proc_len (split inp []).2 (split inp []).1.reverse.length
      (split inp []).1.reverse le_rfl
    rw [List.length_reverse] at hg
    have hm := Nat.mul_le_mul (by omega : 5 * (split inp []).2.length + 10 ≤ 5 * inp.length + 10)
      (by omega : (split inp []).1.length + 1 ≤ inp.length + 1)
    unfold g
    nlinarith
  refine ⟨⟨0 + 1 + ((g inp).length + 1 + ((split inp []).2.length + 1 +
      (procSteps (split inp []).2 (split inp []).1.reverse +
        ((split inp []).1.length + 1 + splitSteps inp)))), ?_⟩, ?_⟩
  · change advance^[_] (some (initList machine (inp.map id))) =
      some (haltList machine ((g inp).map id))
    rw [List.map_id, List.map_id, hi, ho]
    exact hall
  · refine le_trans hb (le_of_eq ?_)
    simp [bitStringEncoding]

end PNPMission.Link.Lookup
