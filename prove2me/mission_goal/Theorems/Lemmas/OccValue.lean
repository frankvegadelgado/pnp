/-
The occurrence-value machine used by `PNPMission.bhpz_algorithm`. Everything here is proved in Lean.

The machine reads `pairBits x bits`, where `x` encodes an instance and `bits` lists one value per
literal occurrence, in clause order. For every literal of `x` it skips the variable, reads the
sign `s`, takes the next value `b` of `bits` and writes `b xor s`. When `bits` lists the values
`σ v` of the variables `v` of the occurrences, the output is the list of the values of the
literals under `σ` (`spec`). `computable` proves the polynomial running time.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Theorems.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.Lemmas.LinkMachines
open PNP.Gadget PNP.Semantics
open PNPMission

namespace PNPMission.Link.OccValue

open Turing
open PNPMission.Link.Helpers (digitPairs digitPairs_cons litBits_append natBits_append
  inst_cons_append)
open PNPMission.Link.Pairing (iter_trans)

/-! #### One literal -/

/-- Skips the variable of a literal and reads its sign. -/
def skipLit : List Bool → Bool × List Bool
  | true :: _ :: X => skipLit X
  | [true] => (false, [])
  | false :: s :: X => (s, X)
  | [false] => (false, [])
  | [] => (false, [])

/-- The number of steps to skip a variable and read the sign. -/
def skipSteps : List Bool → ℕ
  | true :: _ :: X => skipSteps X + 1 + 1
  | [true] => 4
  | false :: _ :: _ => 2
  | [false] => 2
  | [] => 2

theorem skipLit_len : ∀ X : List Bool, (skipLit X).2.length ≤ X.length
  | true :: d :: X => by
    have := skipLit_len X
    show (skipLit X).2.length ≤ (true :: d :: X).length
    simp only [List.length_cons]
    omega
  | [true] => by
    show ([] : List Bool).length ≤ [true].length
    simp
  | false :: s :: X => by
    show X.length ≤ (false :: s :: X).length
    simp only [List.length_cons]
    omega
  | [false] => by
    show ([] : List Bool).length ≤ [false].length
    simp
  | [] => by
    show ([] : List Bool).length ≤ ([] : List Bool).length
    simp

theorem skipSteps_bound : ∀ X : List Bool,
    skipSteps X + 6 * (skipLit X).2.length ≤ 6 * X.length + 4
  | true :: d :: X => by
    have := skipSteps_bound X
    show skipSteps X + 1 + 1 + 6 * (skipLit X).2.length ≤ 6 * (true :: d :: X).length + 4
    simp only [List.length_cons]
    omega
  | [true] => by
    show 4 + 6 * ([] : List Bool).length ≤ 6 * [true].length + 4
    simp
  | false :: s :: X => by
    show 2 + 6 * X.length ≤ 6 * (false :: s :: X).length + 4
    simp only [List.length_cons]
    omega
  | [false] => by
    show 2 + 6 * ([] : List Bool).length ≤ 6 * [false].length + 4
    simp
  | [] => by
    show 2 + 6 * ([] : List Bool).length ≤ 6 * ([] : List Bool).length + 4
    simp

theorem skipLit_natBits (v : ℕ) (s : Bool) (t : List Bool) :
    skipLit (natBits v ++ s :: t) = (s, t) := by
  rw [natBits_append]
  generalize Nat.digits 2 v = ds
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [digitPairs_cons]
    show skipLit (digitPairs ds ++ false :: s :: t) = (s, t)
    exact ih

/-! #### The whole encoding -/

/-- The values written for the encoding `X` with occurrence values `L`. -/
def vproc : List Bool → List Bool → List Bool
  | [], _ => []
  | false :: X, L => vproc X L
  | true :: X, L => (L.head?.getD false ^^ (skipLit X).1) :: vproc (skipLit X).2 L.tail
termination_by X _ => X.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | exact skipLit_len _

/-- The number of steps of the main loop. -/
def vSteps : List Bool → List Bool → ℕ
  | [], _ => 1
  | false :: X, L => vSteps X L + 1
  | true :: X, L => vSteps (skipLit X).2 L.tail + 1 + skipSteps X + 1
termination_by X _ => X.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | exact skipLit_len _

theorem vproc_nil (L : List Bool) : vproc [] L = [] := by rw [vproc]
theorem vproc_false (X L : List Bool) : vproc (false :: X) L = vproc X L := by rw [vproc]
theorem vproc_true (X L : List Bool) :
    vproc (true :: X) L = (L.head?.getD false ^^ (skipLit X).1) :: vproc (skipLit X).2 L.tail := by
  rw [vproc]
theorem vSteps_nil (L : List Bool) : vSteps [] L = 1 := by rw [vSteps]
theorem vSteps_false (X L : List Bool) : vSteps (false :: X) L = vSteps X L + 1 := by
  rw [vSteps]
theorem vSteps_true (X L : List Bool) :
    vSteps (true :: X) L = vSteps (skipLit X).2 L.tail + 1 + skipSteps X + 1 := by
  rw [vSteps]

theorem vproc_lit (l : ℕ × Bool) (t : List Bool) (b : Bool) (L : List Bool) :
    vproc (litBits l ++ t) (b :: L) = (b ^^ l.2) :: vproc t L := by
  rw [litBits_append, vproc_true, skipLit_natBits]
  all_goals rfl

theorem vproc_inst (σ : ℕ → Bool) (Ls : List (Clause ℕ)) :
    vproc (instanceBits Ls)
        (((Ls.flatMap (fun c : Clause ℕ => [c.1, c.2.1, c.2.2])).map Prod.fst).map σ) =
      Ls.flatMap (fun cl => [litVal σ cl.1, litVal σ cl.2.1, litVal σ cl.2.2]) := by
  induction Ls with
  | nil =>
    show vproc [] _ = []
    exact vproc_nil _
  | cons cl cs ih =>
    rcases cl with ⟨l₁, l₂, l₃⟩
    have e := inst_cons_append l₁ l₂ l₃ cs []
    rw [List.append_nil, List.append_nil] at e
    have hb : ((((l₁, l₂, l₃) :: cs).flatMap
          (fun c : Clause ℕ => [c.1, c.2.1, c.2.2])).map Prod.fst).map σ =
        σ l₁.1 :: σ l₂.1 :: σ l₃.1 ::
          ((cs.flatMap (fun c : Clause ℕ => [c.1, c.2.1, c.2.2])).map Prod.fst).map σ := rfl
    rw [e, hb, vproc_lit, vproc_lit, vproc_lit, vproc_false, ih]
    all_goals rfl

theorem vproc_len (n : ℕ) : ∀ X L : List Bool, X.length ≤ n → (vproc X L).length ≤ X.length := by
  induction n with
  | zero =>
    intro X L hX
    rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0), vproc_nil]
  | succ n ih =>
    intro X L hX
    rcases X with _ | ⟨_ | _, X⟩
    · rw [vproc_nil]
    · rw [vproc_false]
      have := ih X L (by simp at hX; omega)
      simp only [List.length_cons]
      omega
    · rw [vproc_true]
      have h1 := skipLit_len X
      have := ih (skipLit X).2 L.tail (by simp at hX; omega)
      simp only [List.length_cons]
      omega

theorem vSteps_bound (n : ℕ) : ∀ X L : List Bool, X.length ≤ n → vSteps X L ≤ 6 * X.length + 1 := by
  induction n with
  | zero =>
    intro X L hX
    rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0), vSteps_nil]
    simp
  | succ n ih =>
    intro X L hX
    rcases X with _ | ⟨_ | _, X⟩
    · rw [vSteps_nil]
      simp
    · rw [vSteps_false]
      have := ih X L (by simp at hX; omega)
      simp only [List.length_cons]
      omega
    · rw [vSteps_true]
      have h1 := skipLit_len X
      have h2 := skipSteps_bound X
      have := ih (skipLit X).2 L.tail (by simp at hX; omega)
      simp only [List.length_cons]
      omega

/-! #### Separating the input -/

/-- Separating the paired input from the occurrence values. -/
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
def occValues (inp : List Bool) : List Bool := vproc (split inp []).1.reverse (split inp []).2

theorem occValues_pair (x bits : List Bool) : occValues (pairBits x bits) = vproc x bits := by
  have e : pairBits x bits = x.flatMap (fun b => [true, b]) ++ false :: bits := by
    simp [pairBits]
  unfold occValues
  simp only [e, split_pairs, List.append_nil, List.reverse_reverse]

/-- On an encoded instance with the values of `σ` at its occurrences, the machine writes the
values of the literals under `σ`. -/
theorem spec {m : ℕ} (Ψ : Fin m → Clause ℕ) (σ : ℕ → Bool) :
    occValues (pairBits (instanceBits (List.ofFn Ψ))
        ((((List.ofFn Ψ).flatMap (fun c : Clause ℕ => [c.1, c.2.1, c.2.2])).map Prod.fst).map σ)) =
      (List.ofFn Ψ).flatMap (fun cl => [litVal σ cl.1, litVal σ cl.2.1, litVal σ cl.2.2]) := by
  rw [occValues_pair, vproc_inst]

/-! #### The machine -/

/-- Stacks. -/
inductive SK
  | I | X1 | X | O | R
  deriving DecidableEq

instance : Fintype SK :=
  Fintype.ofList [SK.I, SK.X1, SK.X, SK.O, SK.R] (fun x => by cases x <;> simp)

/-- Labels. -/
inductive Lbl
  | P0 | P0b | P1 | P2 | K | K2 | Sg | Bt | F1 | F2 | Fz
  deriving DecidableEq

instance : Fintype Lbl :=
  Fintype.ofList [Lbl.P0, Lbl.P0b, Lbl.P1, Lbl.P2, Lbl.K, Lbl.K2, Lbl.Sg, Lbl.Bt, Lbl.F1, Lbl.F2,
    Lbl.Fz] (fun x => by cases x <;> simp)

/-- All stacks hold bits. -/
abbrev ΓL : SK → Type := fun _ => Bool

/-- Internal state: the last bit popped and the sign read. -/
abbrev Var := Option Bool × Bool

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
      | some true => .K
      | some false => .P2
      | none => .F1)
  | .K => .pop SK.X (fun v o => (o, v.2)) <| .goto (fun v => match v.1 with
      | some true => .K2
      | _ => .Sg)
  | .K2 => .pop SK.X (fun v o => (o, v.2)) <| .goto (fun _ => .K)
  | .Sg => .pop SK.X (fun _ o => (o, o.getD false)) <| .goto (fun _ => .Bt)
  | .Bt => .pop SK.I (fun v o => (o, v.2)) <| .push SK.O (fun v => v.1.getD false ^^ v.2) <|
      .goto (fun _ => .P2)
  | .F1 => clr SK.I .F1 .F2
  | .F2 => mv SK.O SK.R .F2 .Fz
  | .Fz => .load (fun _ => (none, false)) .halt

/-- The machine. -/
abbrev machine : FinTM2 where
  K := SK
  k₀ := SK.I
  k₁ := SK.R
  Γ := ΓL
  Λ := Lbl
  main := Lbl.P0
  σ := Var
  initialState := (none, false)
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := program

/-- Configurations. -/
abbrev CfgL : Type := TM2.Cfg ΓL Lbl Var

/-- One step. -/
abbrev advance : Option CfgL → Option CfgL := fun s => s.bind machine.step

/-- The stacks from five lists. -/
def stk (I X1 X O R : List Bool) : ∀ k, List (ΓL k)
  | .I => I | .X1 => X1 | .X => X | .O => O | .R => R

/-- A configuration. -/
def cfg (l : Option Lbl) (v : Var) (I X1 X O R : List Bool) : CfgL :=
  ⟨l, v, stk I X1 X O R⟩

theorem cfg_eq {l : Option Lbl} {v : Var} {t : ∀ k, List (ΓL k)} {I X1 X O R : List Bool}
    (h : t = stk I X1 X O R) : (⟨l, v, t⟩ : CfgL) = cfg l v I X1 X O R := by
  subst h
  rfl

theorem iter_step {α : Type*} {f : α → α} {x y z : α} {n : ℕ} (h₁ : f x = y) (h₂ : f^[n] y = z) :
    f^[n + 1] x = z := by
  rw [Function.iterate_succ_apply, h₁, h₂]

/-! #### Single steps -/

section Steps
variable (I X1 X O R : List Bool) (v : Var) (b : Bool)

theorem P0_true : advance (some (cfg (some .P0) v (true :: I) X1 X O R)) =
    some (cfg (some .P0b) (some true, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P0_false : advance (some (cfg (some .P0) v (false :: I) X1 X O R)) =
    some (cfg (some .P1) (some false, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P0_nil : advance (some (cfg (some .P0) v [] X1 X O R)) =
    some (cfg (some .P1) (none, v.2) [] X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P0b_cons : advance (some (cfg (some .P0b) v (b :: I) X1 X O R)) =
    some (cfg (some .P0) (some b, v.2) I (b :: X1) X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P0b_nil : advance (some (cfg (some .P0b) v [] X1 X O R)) =
    some (cfg (some .P0) (none, v.2) [] (false :: X1) X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P1_cons : advance (some (cfg (some .P1) v I (b :: X1) X O R)) =
    some (cfg (some .P1) (some b, v.2) I X1 (b :: X) O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P1_nil : advance (some (cfg (some .P1) v I [] X O R)) =
    some (cfg (some .P2) (none, v.2) I [] X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P2_true : advance (some (cfg (some .P2) v I X1 (true :: X) O R)) =
    some (cfg (some .K) (some true, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P2_false : advance (some (cfg (some .P2) v I X1 (false :: X) O R)) =
    some (cfg (some .P2) (some false, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P2_nil : advance (some (cfg (some .P2) v I X1 [] O R)) =
    some (cfg (some .F1) (none, v.2) I X1 [] O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K_true : advance (some (cfg (some .K) v I X1 (true :: X) O R)) =
    some (cfg (some .K2) (some true, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K_false : advance (some (cfg (some .K) v I X1 (false :: X) O R)) =
    some (cfg (some .Sg) (some false, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K_nil : advance (some (cfg (some .K) v I X1 [] O R)) =
    some (cfg (some .Sg) (none, v.2) I X1 [] O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K2_cons : advance (some (cfg (some .K2) v I X1 (b :: X) O R)) =
    some (cfg (some .K) (some b, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K2_nil : advance (some (cfg (some .K2) v I X1 [] O R)) =
    some (cfg (some .K) (none, v.2) I X1 [] O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Sg_cons : advance (some (cfg (some .Sg) v I X1 (b :: X) O R)) =
    some (cfg (some .Bt) (some b, b) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Sg_nil : advance (some (cfg (some .Sg) v I X1 [] O R)) =
    some (cfg (some .Bt) (none, false) I X1 [] O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Bt_cons : advance (some (cfg (some .Bt) v (b :: I) X1 X O R)) =
    some (cfg (some .P2) (some b, v.2) I X1 X ((b ^^ v.2) :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Bt_nil : advance (some (cfg (some .Bt) v [] X1 X O R)) =
    some (cfg (some .P2) (none, v.2) [] X1 X ((false ^^ v.2) :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F1_cons : advance (some (cfg (some .F1) v (b :: I) X1 X O R)) =
    some (cfg (some .F1) (some b, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F1_nil : advance (some (cfg (some .F1) v [] X1 X O R)) =
    some (cfg (some .F2) (none, v.2) [] X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F2_cons : advance (some (cfg (some .F2) v I X1 X (b :: O) R)) =
    some (cfg (some .F2) (some b, v.2) I X1 X O (b :: R)) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F2_nil : advance (some (cfg (some .F2) v I X1 X [] R)) =
    some (cfg (some .Fz) (none, v.2) I X1 X [] R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Fz_step : advance (some (cfg (some .Fz) v I X1 X O R)) =
    some (cfg none (none, false) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl

end Steps

/-! #### Runs -/

theorem P1_run (I O R : List Bool) : ∀ (X1 X' : List Bool) (v : Var),
    advance^[X1.length + 1] (some (cfg (some .P1) v I X1 X' O R)) =
      some (cfg (some .P2) (none, v.2) I [] (X1.reverse ++ X') O R)
  | [], X', v => iter_step (P1_nil I X' O R v) rfl
  | b :: X1, X', v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (P1_cons I X1 X' O R v b) (P1_run I O R X1 (b :: X') (some b, v.2))

theorem F1_run (X1 X O R : List Bool) : ∀ (I : List Bool) (v : Var),
    advance^[I.length + 1] (some (cfg (some .F1) v I X1 X O R)) =
      some (cfg (some .F2) (none, v.2) [] X1 X O R)
  | [], v => iter_step (F1_nil X1 X O R v) rfl
  | b :: I, v => iter_step (F1_cons I X1 X O R v b) (F1_run X1 X O R I (some b, v.2))

theorem F2_run (I X1 X : List Bool) : ∀ (O R : List Bool) (v : Var),
    advance^[O.length + 1] (some (cfg (some .F2) v I X1 X O R)) =
      some (cfg (some .Fz) (none, v.2) I X1 X [] (O.reverse ++ R))
  | [], R, v => iter_step (F2_nil I X1 X R v) rfl
  | b :: O, R, v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (F2_cons I X1 X O R v b) (F2_run I X1 X O (b :: R) (some b, v.2))

theorem split_run (X O R : List Bool) : ∀ (I acc : List Bool) (v : Var),
    ∃ v', advance^[splitSteps I] (some (cfg (some .P0) v I acc X O R)) =
      some (cfg (some .P1) v' (split I acc).2 (split I acc).1 X O R)
  | true :: b :: I, acc, v => by
    obtain ⟨v', h⟩ := split_run X O R I (b :: acc) (some b, v.2)
    exact ⟨v', iter_step (P0_true (b :: I) acc X O R v)
      (iter_step (P0b_cons I acc X O R (some true, v.2) b) h)⟩
  | [true], acc, v => ⟨_, iter_step (P0_true [] acc X O R v)
      (iter_step (P0b_nil acc X O R (some true, v.2))
        (iter_step (P0_nil (false :: acc) X O R (none, v.2)) rfl))⟩
  | false :: I, acc, v => ⟨_, iter_step (P0_false I acc X O R v) rfl⟩
  | [], acc, v => ⟨_, iter_step (P0_nil acc X O R v) rfl⟩

theorem skip_run (I O : List Bool) : ∀ (X : List Bool) (v : Var),
    ∃ o', advance^[skipSteps X] (some (cfg (some .K) v I [] X O [])) =
      some (cfg (some .Bt) (o', (skipLit X).1) I [] (skipLit X).2 O [])
  | true :: d :: X, v => by
    obtain ⟨o', h⟩ := skip_run I O X (some d, v.2)
    exact ⟨o', iter_step (K_true I [] (d :: X) O [] v)
      (iter_step (K2_cons I [] X O [] (some true, v.2) d) h)⟩
  | [true], v => ⟨_, iter_step (K_true I [] [] O [] v)
      (iter_step (K2_nil I [] O [] (some true, v.2))
        (iter_step (K_nil I [] O [] (none, v.2))
          (iter_step (Sg_nil I [] O [] (none, v.2)) rfl)))⟩
  | false :: s :: X, v => ⟨_, iter_step (K_false I [] (s :: X) O [] v)
      (iter_step (Sg_cons I [] X O [] (some false, v.2) s) rfl)⟩
  | [false], v => ⟨_, iter_step (K_false I [] [] O [] v)
      (iter_step (Sg_nil I [] O [] (some false, v.2)) rfl)⟩
  | [], v => ⟨_, iter_step (K_nil I [] O [] v)
      (iter_step (Sg_nil I [] O [] (none, v.2)) rfl)⟩

theorem vrun (n : ℕ) : ∀ (X L O : List Bool) (v : Var), X.length ≤ n →
    ∃ (v' : Var) (L' : List Bool), L'.length ≤ L.length ∧
      advance^[vSteps X L] (some (cfg (some .P2) v L [] X O [])) =
        some (cfg (some .F1) v' L' [] [] ((vproc X L).reverse ++ O) []) := by
  induction n with
  | zero =>
    intro X L O v hX
    rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0), vSteps_nil, vproc_nil]
    exact ⟨_, L, le_rfl, iter_step (P2_nil L [] O [] v) rfl⟩
  | succ n ih =>
    intro X L O v hX
    rcases X with _ | ⟨_ | _, X⟩
    · rw [vSteps_nil, vproc_nil]
      exact ⟨_, L, le_rfl, iter_step (P2_nil L [] O [] v) rfl⟩
    · rw [vSteps_false, vproc_false]
      obtain ⟨v', L', hL, h⟩ := ih X L O (some false, v.2) (by simp at hX; omega)
      exact ⟨v', L', hL, iter_step (P2_false L [] X O [] v) h⟩
    · rw [vSteps_true, vproc_true, List.reverse_cons, List.append_assoc]
      have hX' : (skipLit X).2.length ≤ n := le_trans (skipLit_len X) (by simp at hX; omega)
      obtain ⟨o', hK⟩ := skip_run L O X (some true, v.2)
      cases L with
      | nil =>
        obtain ⟨v', L', hL, hR⟩ :=
          ih (skipLit X).2 [] ((false ^^ (skipLit X).1) :: O) (none, (skipLit X).1) hX'
        exact ⟨v', L', hL, iter_step (P2_true [] [] X O [] v)
          (iter_trans hK (iter_step (Bt_nil [] (skipLit X).2 O [] (o', (skipLit X).1)) hR))⟩
      | cons b L0 =>
        obtain ⟨v', L', hL, hR⟩ :=
          ih (skipLit X).2 L0 ((b ^^ (skipLit X).1) :: O) (some b, (skipLit X).1) hX'
        exact ⟨v', L', le_trans hL (Nat.le_succ _), iter_step (P2_true (b :: L0) [] X O [] v)
          (iter_trans hK (iter_step (Bt_cons L0 [] (skipLit X).2 O [] (o', (skipLit X).1) b) hR))⟩

/-- The run of the machine on `inp`, with a step count bounded by `5n² + 20n + 15`. -/
theorem run_all (inp : List Bool) :
    ∃ N : ℕ, N ≤ 5 * inp.length ^ 2 + 20 * inp.length + 15 ∧
      advance^[N] (some (cfg (some .P0) (none, false) inp [] [] [] [])) =
        some (cfg none (none, false) [] [] [] [] (occValues inp)) := by
  obtain ⟨v1, h1⟩ := split_run [] [] [] inp [] (none, false)
  have h2 := P1_run (split inp []).2 [] [] (split inp []).1 [] v1
  simp only [List.append_nil] at h2
  obtain ⟨v3, L', hL, h3⟩ := vrun (split inp []).1.reverse.length (split inp []).1.reverse
    (split inp []).2 [] (none, v1.2) le_rfl
  simp only [List.append_nil] at h3
  have h4 := F1_run [] [] (occValues inp).reverse [] L' v3
  have h5 := F2_run [] [] [] (occValues inp).reverse [] (none, v3.2)
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h5
  have h6 : advance^[0 + 1] (some (cfg (some .Fz) (none, v3.2) [] [] [] [] (occValues inp))) =
      some (cfg none (none, false) [] [] [] [] (occValues inp)) :=
    iter_step (Fz_step [] [] [] [] (occValues inp) (none, v3.2)) rfl
  have hall := iter_trans (iter_trans (iter_trans (iter_trans (iter_trans h1 h2) h3) h4) h5) h6
  have hb : 0 + 1 + ((occValues inp).length + 1 + (L'.length + 1 +
      (vSteps (split inp []).1.reverse (split inp []).2 +
        ((split inp []).1.length + 1 + splitSteps inp)))) ≤
      5 * inp.length ^ 2 + 20 * inp.length + 15 := by
    have hs := splitSteps_le inp
    have hl := split_len inp []
    simp only [List.length_nil, Nat.add_zero] at hl
    obtain ⟨hl1, hl2⟩ := hl
    have hv := vSteps_bound (split inp []).1.reverse.length (split inp []).1.reverse
      (split inp []).2 le_rfl
    rw [List.length_reverse] at hv
    have hp := vproc_len (split inp []).1.reverse.length (split inp []).1.reverse
      (split inp []).2 le_rfl
    rw [List.length_reverse] at hp
    have hO : (occValues inp).length ≤ inp.length := le_trans hp hl1
    have hlin : 0 + 1 + ((occValues inp).length + 1 + (L'.length + 1 +
        (vSteps (split inp []).1.reverse (split inp []).2 +
          ((split inp []).1.length + 1 + splitSteps inp)))) ≤ 20 * inp.length + 15 := by
      omega
    have hsq : 20 * inp.length + 15 ≤ 5 * inp.length ^ 2 + 20 * inp.length + 15 := by
      have h := Nat.le_add_left (20 * inp.length + 15) (5 * inp.length ^ 2)
      rw [← Nat.add_assoc] at h
      exact h
    exact hlin.trans hsq
  exact ⟨_, hb, hall⟩

/-- The machine computes `occValues` in polynomial time. -/
theorem computable : PolyTimeComputable occValues := by
  refine ⟨{ tm := machine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := 5 * Polynomial.X ^ 2 + 20 * Polynomial.X + 15, outputsFun := ?_ }⟩
  intro inp
  have e := run_all inp
  have hi : initList machine inp = cfg (some .P0) (none, false) inp [] [] [] [] := by
    apply cfg_eq; funext k; cases k <;> rfl
  have ho : haltList machine (occValues inp) =
      cfg none (none, false) [] [] [] [] (occValues inp) := by
    apply cfg_eq; funext k; cases k <;> rfl
  refine ⟨⟨e.choose, ?_⟩, ?_⟩
  · change advance^[_] (some (initList machine (inp.map id))) =
      some (haltList machine ((occValues inp).map id))
    rw [List.map_id, List.map_id, hi, ho]
    exact e.choose_spec.2
  · refine le_trans e.choose_spec.1 (le_of_eq ?_)
    simp [bitStringEncoding]

end PNPMission.Link.OccValue
