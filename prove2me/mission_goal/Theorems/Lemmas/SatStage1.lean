/-
The first stage of the verifier of `PNPMission.sat_in_np`. Everything here is proved in Lean.

The machine reads `pairBits x w`. While separating `x` from `w` it runs the automaton of
`SatDfa.lean` on `x` (`splitQ`). It then reads the literals of `x` in order; for every literal
`(v, s)` it writes `natBits v` followed by the next value `b` of `w`, and records whether the
current clause contains a literal with `b xor s = true`. At the end it writes the records when
the automaton accepts and every clause has such a literal, and the records `[(0, false), (0, true)]`
(`badBits`) otherwise (`stage1`). `computable` proves the polynomial running time.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Theorems.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.Lemmas.LinkMachines
import Theorems.Lemmas.OccValue
import Theorems.Lemmas.SatDfa
open PNP.Gadget PNP.Semantics
open PNPMission

namespace PNPMission.Link.SatStage1

open Turing
open PNPMission.Link.Dfa (St dfaStep)
open PNPMission.Link.Pairing (iter_trans)
open PNPMission.Link.OccValue (split splitSteps split_pairs splitSteps_le split_len)

/-! #### One literal -/

/-- Copies the variable of a literal (with its terminator) and reads its sign. -/
def cpLit : List Bool → List Bool × Bool × List Bool
  | true :: d :: X => (true :: d :: (cpLit X).1, (cpLit X).2.1, (cpLit X).2.2)
  | [true] => ([true, false, false], false, [])
  | false :: s :: X => ([false], s, X)
  | [false] => ([false], false, [])
  | [] => ([false], false, [])

/-- The number of steps to copy a variable and read the sign. -/
def cpSteps : List Bool → ℕ
  | true :: _ :: X => cpSteps X + 1 + 1
  | [true] => 4
  | false :: _ :: _ => 2
  | [false] => 2
  | [] => 2

theorem cpLit_len : ∀ X : List Bool, (cpLit X).2.2.length ≤ X.length
  | true :: d :: X => by
    have := cpLit_len X
    show (cpLit X).2.2.length ≤ (true :: d :: X).length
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

theorem cpLit_out_len : ∀ X : List Bool,
    (cpLit X).1.length + 3 * (cpLit X).2.2.length ≤ 3 * X.length + 3
  | true :: d :: X => by
    have := cpLit_out_len X
    show (true :: d :: (cpLit X).1).length + 3 * (cpLit X).2.2.length ≤
      3 * (true :: d :: X).length + 3
    simp only [List.length_cons]
    omega
  | [true] => by
    show ([true, false, false] : List Bool).length + 3 * ([] : List Bool).length ≤
      3 * [true].length + 3
    simp
  | false :: s :: X => by
    show ([false] : List Bool).length + 3 * X.length ≤ 3 * (false :: s :: X).length + 3
    simp only [List.length_cons, List.length_nil]
    omega
  | [false] => by
    show ([false] : List Bool).length + 3 * ([] : List Bool).length ≤ 3 * [false].length + 3
    simp
  | [] => by
    show ([false] : List Bool).length + 3 * ([] : List Bool).length ≤
      3 * ([] : List Bool).length + 3
    simp

theorem cpSteps_bound : ∀ X : List Bool,
    cpSteps X + 6 * (cpLit X).2.2.length ≤ 6 * X.length + 4
  | true :: d :: X => by
    have := cpSteps_bound X
    show cpSteps X + 1 + 1 + 6 * (cpLit X).2.2.length ≤ 6 * (true :: d :: X).length + 4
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

/-! #### The whole formula -/

/-- The records written for the encoding `X` with occurrence values `L`, current-clause flag `c`
and all-clauses flag `k`, and the final all-clauses flag. -/
def mproc : List Bool → List Bool → Bool → Bool → List Bool × Bool
  | [], _, _, k => ([], k)
  | false :: X, L, c, k => mproc X L false (k && c)
  | true :: X, L, c, k =>
    ((cpLit X).1 ++ L.head?.getD false ::
        (mproc (cpLit X).2.2 L.tail (c || (L.head?.getD false ^^ (cpLit X).2.1)) k).1,
      (mproc (cpLit X).2.2 L.tail (c || (L.head?.getD false ^^ (cpLit X).2.1)) k).2)
termination_by X _ _ _ => X.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | exact cpLit_len _

/-- The number of steps of the main loop. -/
def mSteps : List Bool → ℕ
  | [] => 1
  | false :: X => mSteps X + 1
  | true :: X => mSteps (cpLit X).2.2 + 1 + cpSteps X + 1
termination_by X => X.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | exact cpLit_len _

theorem mproc_nil (L : List Bool) (c k : Bool) : mproc [] L c k = ([], k) := by rw [mproc]
theorem mproc_false (X L : List Bool) (c k : Bool) :
    mproc (false :: X) L c k = mproc X L false (k && c) := by rw [mproc]
theorem mproc_true (X L : List Bool) (c k : Bool) :
    mproc (true :: X) L c k =
      ((cpLit X).1 ++ L.head?.getD false ::
          (mproc (cpLit X).2.2 L.tail (c || (L.head?.getD false ^^ (cpLit X).2.1)) k).1,
        (mproc (cpLit X).2.2 L.tail (c || (L.head?.getD false ^^ (cpLit X).2.1)) k).2) := by
  rw [mproc]
theorem mproc_true_fst (X L : List Bool) (c k : Bool) :
    (mproc (true :: X) L c k).1 =
      (cpLit X).1 ++ L.head?.getD false ::
        (mproc (cpLit X).2.2 L.tail (c || (L.head?.getD false ^^ (cpLit X).2.1)) k).1 := by
  simp only [mproc_true]
theorem mproc_true_snd (X L : List Bool) (c k : Bool) :
    (mproc (true :: X) L c k).2 =
      (mproc (cpLit X).2.2 L.tail (c || (L.head?.getD false ^^ (cpLit X).2.1)) k).2 := by
  simp only [mproc_true]
theorem mSteps_nil : mSteps [] = 1 := by rw [mSteps]
theorem mSteps_false (X : List Bool) : mSteps (false :: X) = mSteps X + 1 := by rw [mSteps]
theorem mSteps_true (X : List Bool) :
    mSteps (true :: X) = mSteps (cpLit X).2.2 + 1 + cpSteps X + 1 := by rw [mSteps]

theorem mSteps_bound (n : ℕ) : ∀ X : List Bool, X.length ≤ n → mSteps X ≤ 6 * X.length + 1 := by
  induction n with
  | zero =>
    intro X hX
    rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0), mSteps_nil]
    simp
  | succ n ih =>
    intro X hX
    rcases X with _ | ⟨_ | _, X⟩
    · rw [mSteps_nil]
      simp
    · rw [mSteps_false]
      have := ih X (by simp at hX; omega)
      simp only [List.length_cons]
      omega
    · rw [mSteps_true]
      have h1 := cpLit_len X
      have h2 := cpSteps_bound X
      have := ih (cpLit X).2.2 (by simp at hX; omega)
      simp only [List.length_cons]
      omega

theorem mproc_len (n : ℕ) : ∀ (X L : List Bool) (c k : Bool), X.length ≤ n →
    (mproc X L c k).1.length ≤ 5 * X.length := by
  induction n with
  | zero =>
    intro X L c k hX
    rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0), mproc_nil]
    simp
  | succ n ih =>
    intro X L c k hX
    rcases X with _ | ⟨_ | _, X⟩
    · rw [mproc_nil]
      simp
    · rw [mproc_false]
      have := ih X L false (k && c) (by simp at hX; omega)
      simp only [List.length_cons]
      omega
    · rw [mproc_true_fst]
      have h1 := cpLit_len X
      have h2 := cpLit_out_len X
      have := ih (cpLit X).2.2 L.tail (c || (L.head?.getD false ^^ (cpLit X).2.1)) k
        (by simp at hX; omega)
      simp only [List.length_append, List.length_cons]
      omega

/-! #### The automaton during the separation -/

/-- The automaton state after the separation phase. -/
def splitQ : List Bool → St → St
  | true :: b :: I, q => splitQ I (dfaStep q b)
  | [true], q => dfaStep q false
  | _, q => q

/-- The records `[(0, false), (0, true)]`, written when the input is rejected. -/
def badBits : List Bool := [false, false, false, true]

/-- The map computed by the machine. -/
def stage1 (z : List Bool) : List Bool :=
  bif decide (splitQ z St.A = St.A) && (mproc (split z []).1.reverse (split z []).2 false true).2
  then (mproc (split z []).1.reverse (split z []).2 false true).1 else badBits

/-! #### The machine -/

/-- Stacks. -/
inductive SK
  | I | X1 | X | O | R
  deriving DecidableEq

instance : Fintype SK :=
  Fintype.ofList [SK.I, SK.X1, SK.X, SK.O, SK.R] (fun x => by cases x <;> simp)

/-- Labels. -/
inductive Lbl
  | P0 | P0b | P1 | P2 | K | K2 | Sg | Bt | E | F1 | F2 | G1 | G2 | B | Fz
  deriving DecidableEq

instance : Fintype Lbl :=
  Fintype.ofList [Lbl.P0, Lbl.P0b, Lbl.P1, Lbl.P2, Lbl.K, Lbl.K2, Lbl.Sg, Lbl.Bt, Lbl.E, Lbl.F1,
    Lbl.F2, Lbl.G1, Lbl.G2, Lbl.B, Lbl.Fz] (fun x => by cases x <;> simp)

/-- All stacks hold bits. -/
abbrev ΓL : SK → Type := fun _ => Bool

/-- Internal state: the last bit popped, the sign read, the automaton state, the current-clause
flag and the all-clauses flag. -/
abbrev Var := Option Bool × Bool × St × Bool × Bool

/-- The initial internal state. -/
def initV : Var := (none, false, St.A, false, true)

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
  | .P0b => .pop SK.I (fun v o => (o, v.2.1, dfaStep v.2.2.1 (o.getD false), v.2.2.2)) <|
      .push SK.X1 (fun v => v.1.getD false) <| .goto (fun _ => .P0)
  | .P1 => mv SK.X1 SK.X .P1 .P2
  | .P2 => .pop SK.X (fun v o => (o, v.2)) <|
      .branch (fun v => v.1 == some true) (.goto (fun _ => .K))
        (.branch (fun v => v.1 == some false)
          (.load (fun v => (v.1, v.2.1, v.2.2.1, false, v.2.2.2.2 && v.2.2.2.1)) <|
            .goto (fun _ => .P2))
          (.goto (fun _ => .E)))
  | .K => .pop SK.X (fun v o => (o, v.2)) <|
      .branch (fun v => v.1 == some true)
        (.push SK.O (fun _ => true) <| .goto (fun _ => .K2))
        (.push SK.O (fun _ => false) <| .goto (fun _ => .Sg))
  | .K2 => .pop SK.X (fun v o => (o, v.2)) <| .push SK.O (fun v => v.1.getD false) <|
      .goto (fun _ => .K)
  | .Sg => .pop SK.X (fun v o => (o, o.getD false, v.2.2)) <| .goto (fun _ => .Bt)
  | .Bt => .pop SK.I (fun v o => (o, v.2.1, v.2.2.1, v.2.2.2.1 || ((o.getD false) ^^ v.2.1),
        v.2.2.2.2)) <|
      .push SK.O (fun v => v.1.getD false) <| .goto (fun _ => .P2)
  | .E => .goto (fun v => bif decide (v.2.2.1 = St.A) && v.2.2.2.2 then .F1 else .G1)
  | .F1 => clr SK.I .F1 .F2
  | .F2 => mv SK.O SK.R .F2 .Fz
  | .G1 => clr SK.I .G1 .G2
  | .G2 => clr SK.O .G2 .B
  | .B => .push SK.R (fun _ => true) <| .push SK.R (fun _ => false) <|
      .push SK.R (fun _ => false) <| .push SK.R (fun _ => false) <| .goto (fun _ => .Fz)
  | .Fz => .load (fun _ => initV) .halt

/-- The machine. -/
abbrev machine : FinTM2 where
  K := SK
  k₀ := SK.I
  k₁ := SK.R
  Γ := ΓL
  Λ := Lbl
  main := Lbl.P0
  σ := Var
  initialState := initV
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

theorem one_step {x y : Option CfgL} (h : advance x = y) : advance^[1] x = y := h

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
    some (cfg (some .P0) (some b, v.2.1, dfaStep v.2.2.1 b, v.2.2.2) I (b :: X1) X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P0b_nil : advance (some (cfg (some .P0b) v [] X1 X O R)) =
    some (cfg (some .P0) (none, v.2.1, dfaStep v.2.2.1 false, v.2.2.2) [] (false :: X1) X O R) := by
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
    some (cfg (some .P2) (some false, v.2.1, v.2.2.1, false, v.2.2.2.2 && v.2.2.2.1)
      I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem P2_nil : advance (some (cfg (some .P2) v I X1 [] O R)) =
    some (cfg (some .E) (none, v.2) I X1 [] O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K_true : advance (some (cfg (some .K) v I X1 (true :: X) O R)) =
    some (cfg (some .K2) (some true, v.2) I X1 X (true :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K_false : advance (some (cfg (some .K) v I X1 (false :: X) O R)) =
    some (cfg (some .Sg) (some false, v.2) I X1 X (false :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K_nil : advance (some (cfg (some .K) v I X1 [] O R)) =
    some (cfg (some .Sg) (none, v.2) I X1 [] (false :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K2_cons : advance (some (cfg (some .K2) v I X1 (b :: X) O R)) =
    some (cfg (some .K) (some b, v.2) I X1 X (b :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem K2_nil : advance (some (cfg (some .K2) v I X1 [] O R)) =
    some (cfg (some .K) (none, v.2) I X1 [] (false :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Sg_cons : advance (some (cfg (some .Sg) v I X1 (b :: X) O R)) =
    some (cfg (some .Bt) (some b, b, v.2.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Sg_nil : advance (some (cfg (some .Sg) v I X1 [] O R)) =
    some (cfg (some .Bt) (none, false, v.2.2) I X1 [] O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Bt_cons : advance (some (cfg (some .Bt) v (b :: I) X1 X O R)) =
    some (cfg (some .P2) (some b, v.2.1, v.2.2.1, v.2.2.2.1 || (b ^^ v.2.1), v.2.2.2.2)
      I X1 X (b :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Bt_nil : advance (some (cfg (some .Bt) v [] X1 X O R)) =
    some (cfg (some .P2) (none, v.2.1, v.2.2.1, v.2.2.2.1 || (false ^^ v.2.1), v.2.2.2.2)
      [] X1 X (false :: O) R) := by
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
theorem G1_cons : advance (some (cfg (some .G1) v (b :: I) X1 X O R)) =
    some (cfg (some .G1) (some b, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem G1_nil : advance (some (cfg (some .G1) v [] X1 X O R)) =
    some (cfg (some .G2) (none, v.2) [] X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem G2_cons : advance (some (cfg (some .G2) v I X1 X (b :: O) R)) =
    some (cfg (some .G2) (some b, v.2) I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem G2_nil : advance (some (cfg (some .G2) v I X1 X [] R)) =
    some (cfg (some .B) (none, v.2) I X1 X [] R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem B_step : advance (some (cfg (some .B) v I X1 X O R)) =
    some (cfg (some .Fz) v I X1 X O (false :: false :: false :: true :: R)) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Fz_step : advance (some (cfg (some .Fz) v I X1 X O R)) =
    some (cfg none initV I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl

end Steps

theorem E_go (o : Option Bool) (s : Bool) (q : St) (c k : Bool) (I X1 X O R : List Bool) :
    advance (some (cfg (some .E) (o, s, q, c, k) I X1 X O R)) =
      some (cfg (some (bif decide (q = St.A) && k then Lbl.F1 else Lbl.G1)) (o, s, q, c, k)
        I X1 X O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl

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

theorem G1_run (X1 X O R : List Bool) : ∀ (I : List Bool) (v : Var),
    advance^[I.length + 1] (some (cfg (some .G1) v I X1 X O R)) =
      some (cfg (some .G2) (none, v.2) [] X1 X O R)
  | [], v => iter_step (G1_nil X1 X O R v) rfl
  | b :: I, v => iter_step (G1_cons I X1 X O R v b) (G1_run X1 X O R I (some b, v.2))

theorem G2_run (I X1 X R : List Bool) : ∀ (O : List Bool) (v : Var),
    advance^[O.length + 1] (some (cfg (some .G2) v I X1 X O R)) =
      some (cfg (some .B) (none, v.2) I X1 X [] R)
  | [], v => iter_step (G2_nil I X1 X R v) rfl
  | b :: O, v => iter_step (G2_cons I X1 X O R v b) (G2_run I X1 X R O (some b, v.2))

theorem split_run (X O R : List Bool) : ∀ (I acc : List Bool) (v : Var),
    ∃ o', advance^[splitSteps I] (some (cfg (some .P0) v I acc X O R)) =
      some (cfg (some .P1) (o', v.2.1, splitQ I v.2.2.1, v.2.2.2) (split I acc).2 (split I acc).1
        X O R)
  | true :: b :: I, acc, v => by
    obtain ⟨o', h⟩ := split_run X O R I (b :: acc) (some b, v.2.1, dfaStep v.2.2.1 b, v.2.2.2)
    exact ⟨o', iter_step (P0_true (b :: I) acc X O R v)
      (iter_step (P0b_cons I acc X O R (some true, v.2) b) h)⟩
  | [true], acc, v => ⟨_, iter_step (P0_true [] acc X O R v)
      (iter_step (P0b_nil acc X O R (some true, v.2))
        (iter_step (P0_nil (false :: acc) X O R (none, v.2.1, dfaStep v.2.2.1 false, v.2.2.2))
          rfl))⟩
  | false :: I, acc, v => ⟨_, iter_step (P0_false I acc X O R v) rfl⟩
  | [], acc, v => ⟨_, iter_step (P0_nil acc X O R v) rfl⟩

theorem cp_run (I : List Bool) : ∀ (X O : List Bool) (v : Var),
    ∃ o', advance^[cpSteps X] (some (cfg (some .K) v I [] X O [])) =
      some (cfg (some .Bt) (o', (cpLit X).2.1, v.2.2) I [] (cpLit X).2.2
        ((cpLit X).1.reverse ++ O) [])
  | true :: d :: X, O, v => by
    obtain ⟨o', h⟩ := cp_run I X (d :: true :: O) (some d, v.2)
    refine ⟨o', ?_⟩
    have e : (cpLit (true :: d :: X)).1.reverse ++ O = (cpLit X).1.reverse ++ d :: true :: O := by
      show (true :: d :: (cpLit X).1).reverse ++ O = _
      simp [List.reverse_cons, List.append_assoc]
    rw [e]
    exact iter_step (K_true I [] (d :: X) O [] v)
      (iter_step (K2_cons I [] X (true :: O) [] (some true, v.2) d) h)
  | [true], O, v => ⟨_, iter_step (K_true I [] [] O [] v)
      (iter_step (K2_nil I [] (true :: O) [] (some true, v.2))
        (iter_step (K_nil I [] (false :: true :: O) [] (none, v.2))
          (iter_step (Sg_nil I [] (false :: false :: true :: O) [] (none, v.2)) rfl)))⟩
  | false :: s :: X, O, v => ⟨_, iter_step (K_false I [] (s :: X) O [] v)
      (iter_step (Sg_cons I [] X (false :: O) [] (some false, v.2) s) rfl)⟩
  | [false], O, v => ⟨_, iter_step (K_false I [] [] O [] v)
      (iter_step (Sg_nil I [] (false :: O) [] (some false, v.2)) rfl)⟩
  | [], O, v => ⟨_, iter_step (K_nil I [] O [] v)
      (iter_step (Sg_nil I [] (false :: O) [] (none, v.2)) rfl)⟩

theorem mrun (n : ℕ) : ∀ (X L O : List Bool) (o : Option Bool) (s : Bool) (q : St) (c k : Bool),
    X.length ≤ n →
    ∃ (o' : Option Bool) (s' c' : Bool) (L' : List Bool), L'.length ≤ L.length ∧
      advance^[mSteps X] (some (cfg (some .P2) (o, s, q, c, k) L [] X O [])) =
        some (cfg (some .E) (o', s', q, c', (mproc X L c k).2) L' [] []
          ((mproc X L c k).1.reverse ++ O) []) := by
  induction n with
  | zero =>
    intro X L O o s q c k hX
    rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0), mSteps_nil, mproc_nil]
    exact ⟨none, s, c, L, le_rfl, iter_step (P2_nil L [] O [] (o, s, q, c, k)) rfl⟩
  | succ n ih =>
    intro X L O o s q c k hX
    rcases X with _ | ⟨_ | _, X⟩
    · rw [mSteps_nil, mproc_nil]
      exact ⟨none, s, c, L, le_rfl, iter_step (P2_nil L [] O [] (o, s, q, c, k)) rfl⟩
    · rw [mSteps_false, mproc_false]
      obtain ⟨o', s', c', L', hL, h⟩ :=
        ih X L O (some false) s q false (k && c) (by simp at hX; omega)
      exact ⟨o', s', c', L', hL, iter_step (P2_false L [] X O [] (o, s, q, c, k)) h⟩
    · rw [mSteps_true, mproc_true_fst, mproc_true_snd]
      simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
      have hX' : (cpLit X).2.2.length ≤ n := le_trans (cpLit_len X) (by simp at hX; omega)
      obtain ⟨o1, hK⟩ := cp_run L X O (some true, s, q, c, k)
      cases L with
      | nil =>
        obtain ⟨o', s', c', L', hL, hR⟩ :=
          ih (cpLit X).2.2 [] (false :: ((cpLit X).1.reverse ++ O)) none (cpLit X).2.1 q
            (c || (false ^^ (cpLit X).2.1)) k hX'
        exact ⟨o', s', c', L', hL, iter_step (P2_true [] [] X O [] (o, s, q, c, k))
          (iter_trans hK (iter_step (Bt_nil [] (cpLit X).2.2 ((cpLit X).1.reverse ++ O) []
            (o1, (cpLit X).2.1, q, c, k)) hR))⟩
      | cons b L0 =>
        obtain ⟨o', s', c', L', hL, hR⟩ :=
          ih (cpLit X).2.2 L0 (b :: ((cpLit X).1.reverse ++ O)) (some b) (cpLit X).2.1 q
            (c || (b ^^ (cpLit X).2.1)) k hX'
        exact ⟨o', s', c', L', le_trans hL (Nat.le_succ _),
          iter_step (P2_true (b :: L0) [] X O [] (o, s, q, c, k))
            (iter_trans hK (iter_step (Bt_cons L0 [] (cpLit X).2.2 ((cpLit X).1.reverse ++ O) []
              (o1, (cpLit X).2.1, q, c, k) b) hR))⟩

theorem bound_sq (n : ℕ) : 20 * n + 15 ≤ 5 * n ^ 2 + 20 * n + 15 := by
  have h := Nat.le_add_left (20 * n + 15) (5 * n ^ 2)
  rw [← Nat.add_assoc] at h
  exact h

/-- The run of the machine on `z`, with a step count bounded by `5n² + 20n + 15`. -/
theorem run_all (z : List Bool) :
    ∃ N : ℕ, N ≤ 5 * z.length ^ 2 + 20 * z.length + 15 ∧
      advance^[N] (some (cfg (some .P0) initV z [] [] [] [])) =
        some (cfg none initV [] [] [] [] (stage1 z)) := by
  obtain ⟨v1, h1⟩ := split_run [] [] [] z [] initV
  have h2 := P1_run (split z []).2 [] [] (split z []).1 []
    (v1, initV.2.1, splitQ z initV.2.2.1, initV.2.2.2)
  simp only [List.append_nil] at h2
  obtain ⟨o3, s3, c3, L', hL, h3⟩ := mrun (split z []).1.reverse.length (split z []).1.reverse
    (split z []).2 [] none false (splitQ z St.A) false true le_rfl
  simp only [List.append_nil] at h3
  have hE := E_go o3 s3 (splitQ z St.A) c3
    (mproc (split z []).1.reverse (split z []).2 false true).2 L' [] []
    (mproc (split z []).1.reverse (split z []).2 false true).1.reverse []
  have hs := splitSteps_le z
  have hl := split_len z []
  simp only [List.length_nil, Nat.add_zero] at hl
  obtain ⟨hl1, hl2⟩ := hl
  have hm := mSteps_bound (split z []).1.reverse.length (split z []).1.reverse le_rfl
  rw [List.length_reverse] at hm
  have hp := mproc_len (split z []).1.reverse.length (split z []).1.reverse (split z []).2
    false true le_rfl
  rw [List.length_reverse] at hp
  cases hb : (decide (splitQ z St.A = St.A) &&
      (mproc (split z []).1.reverse (split z []).2 false true).2) with
  | true =>
    rw [hb] at hE
    have hst : stage1 z = (mproc (split z []).1.reverse (split z []).2 false true).1 := by
      simp only [stage1, hb, cond_true]
    have h4 := F1_run [] [] (mproc (split z []).1.reverse (split z []).2 false true).1.reverse []
      L' (o3, s3, splitQ z St.A, c3, (mproc (split z []).1.reverse (split z []).2 false true).2)
    have h5 := F2_run [] [] [] (mproc (split z []).1.reverse (split z []).2 false true).1.reverse
      [] (none, s3, splitQ z St.A, c3, (mproc (split z []).1.reverse (split z []).2 false true).2)
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h5
    have h6 := one_step (Fz_step [] [] [] [] (mproc (split z []).1.reverse (split z []).2
      false true).1 (none, s3, splitQ z St.A, c3,
        (mproc (split z []).1.reverse (split z []).2 false true).2))
    have hall := iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans h1 h2) h3)
      (one_step hE)) h4) h5) h6
    rw [hst]
    refine ⟨_, le_trans ?_ (bound_sq z.length), hall⟩
    omega
  | false =>
    rw [hb] at hE
    have hst : stage1 z = badBits := by
      simp only [stage1, hb, cond_false]
    have h4 := G1_run [] [] (mproc (split z []).1.reverse (split z []).2 false true).1.reverse []
      L' (o3, s3, splitQ z St.A, c3, (mproc (split z []).1.reverse (split z []).2 false true).2)
    have h5 := G2_run [] [] [] []
      (mproc (split z []).1.reverse (split z []).2 false true).1.reverse
      (none, s3, splitQ z St.A, c3, (mproc (split z []).1.reverse (split z []).2 false true).2)
    simp only [List.length_reverse] at h5
    have h6 := one_step (B_step [] [] [] [] [] (none, s3, splitQ z St.A, c3,
      (mproc (split z []).1.reverse (split z []).2 false true).2))
    have h7 := one_step (Fz_step [] [] [] [] [false, false, false, true] (none, s3,
      splitQ z St.A, c3, (mproc (split z []).1.reverse (split z []).2 false true).2))
    have hall := iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans
      (iter_trans h1 h2) h3) (one_step hE)) h4) h5) h6) h7
    rw [hst]
    refine ⟨_, le_trans ?_ (bound_sq z.length), hall⟩
    omega

/-- The machine computes `stage1` in polynomial time. -/
theorem computable : PolyTimeComputable stage1 := by
  refine ⟨{ tm := machine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := 5 * Polynomial.X ^ 2 + 20 * Polynomial.X + 15, outputsFun := ?_ }⟩
  intro z
  have e := run_all z
  have hi : initList machine z = cfg (some .P0) initV z [] [] [] [] := by
    apply cfg_eq; funext k; cases k <;> rfl
  have ho : haltList machine (stage1 z) = cfg none initV [] [] [] [] (stage1 z) := by
    apply cfg_eq; funext k; cases k <;> rfl
  refine ⟨⟨e.choose, ?_⟩, ?_⟩
  · change advance^[_] (some (initList machine (z.map id))) =
      some (haltList machine ((stage1 z).map id))
    rw [List.map_id, List.map_id, hi, ho]
    exact e.choose_spec.2
  · refine le_trans e.choose_spec.1 (le_of_eq ?_)
    simp [bitStringEncoding]

end PNPMission.Link.SatStage1
