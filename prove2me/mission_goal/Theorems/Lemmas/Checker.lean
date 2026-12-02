/-
The consistency checker of `PNPMission.sat_in_np`. Everything here is proved in Lean.

The machine reads the encoding `encRaw rs` of a list of records `(ds, b)` (a name `ds`, a list of
bits, and a value `b`). For every record `(ds0, b0)` it copies the name `ds0` to a stack `C`
(keeping `b0` in its state), then compares `ds0` bit by bit with the name of every later record,
moving the later records to a stack `T`. A later record with the name `ds0` and a value different
from `b0` sets the flag `bad`. Then the later records are moved back and the next record is read.
At the end the machine writes `!bad` (`chkF`). `chk_spec`: the output is `true` exactly when the
records are consistent; `computable`: the running time is at most `2n² + 3n + 2`.
-/
import Mathlib
import Definitions.Def_PNPMission_Complexity
import Theorems.Lemmas.LinkMachines
import Theorems.Lemmas.SatDefs
open PNPMission

namespace PNPMission.Link.Checker

open Turing
open PNPMission.Link.Pairing (iter_trans)
open PNPMission.Link.Sat (encName encRaw ConsistentRaw)

/-! #### The function computed -/

/-- Equality of two names, as a bit. -/
def eqF : List Bool → List Bool → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | d0 :: a, d :: c => (d0 == d) && eqF a c

/-- The record `r` has the name `ds0` and a value different from `b0`. -/
def pr (ds0 : List Bool) (b0 : Bool) (r : List Bool × Bool) : Bool :=
  eqF ds0 r.1 && (r.2 != b0)

/-- Some record has a later record with the same name and another value. -/
def badF : List (List Bool × Bool) → Bool
  | [] => false
  | r0 :: rs => rs.any (pr r0.1 r0.2) || badF rs

/-- The map computed by the machine. -/
def chkF (rs : List (List Bool × Bool)) : Bool := !badF rs

theorem eqF_iff : ∀ a c : List Bool, eqF a c = true ↔ a = c
  | [], [] => by simp [eqF]
  | [], _ :: _ => by simp [eqF]
  | _ :: _, [] => by simp [eqF]
  | d0 :: a, d :: c => by simp [eqF, eqF_iff a c]

theorem consistent_cons (r0 : List Bool × Bool) (rs : List (List Bool × Bool)) :
    ConsistentRaw (r0 :: rs) ↔ (∀ r ∈ rs, r0.1 = r.1 → r0.2 = r.2) ∧ ConsistentRaw rs := by
  constructor
  · intro h
    exact ⟨fun r hr he => h r0 List.mem_cons_self r (List.mem_cons_of_mem _ hr) he,
      fun r hr r' hr' he => h r (List.mem_cons_of_mem _ hr) r' (List.mem_cons_of_mem _ hr') he⟩
  · rintro ⟨h1, h2⟩ r hr r' hr' he
    rcases List.mem_cons.1 hr with h | h <;> rcases List.mem_cons.1 hr' with h' | h'
    · rw [h, h']
    · rw [h] at he ⊢
      exact h1 r' h' he
    · rw [h'] at he ⊢
      exact (h1 r h he.symm).symm
    · exact h2 r h r' h' he

theorem pr_false (r0 r : List Bool × Bool) :
    ¬ (pr r0.1 r0.2 r = true) ↔ (r0.1 = r.1 → r0.2 = r.2) := by
  unfold pr
  rw [Bool.and_eq_true, eqF_iff, bne_iff_ne]
  constructor
  · intro h he
    by_contra hne
    exact h ⟨he, fun h2 => hne h2.symm⟩
  · rintro h ⟨he, hne⟩
    exact hne (h he).symm

theorem badF_false_iff : ∀ rs : List (List Bool × Bool), badF rs = false ↔ ConsistentRaw rs
  | [] => by
    constructor
    · intro _
      unfold ConsistentRaw
      intro r hr
      simp at hr
    · intro _
      rfl
  | r0 :: rs => by
    rw [consistent_cons, ← badF_false_iff rs]
    show (rs.any (pr r0.1 r0.2) || badF rs) = false ↔ _
    rw [Bool.or_eq_false_iff, List.any_eq_false]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun r hr => (pr_false r0 r).1 (h1 r hr), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun r hr => (pr_false r0 r).2 (h1 r hr), h2⟩

/-- The output is `true` exactly when the records are consistent. -/
theorem chk_spec (rs : List (List Bool × Bool)) : chkF rs = true ↔ ConsistentRaw rs := by
  rw [← badF_false_iff]
  unfold chkF
  cases badF rs <;> decide

/-! #### Lengths -/

theorem encName_len : ∀ ds : List Bool, (encName ds).length = 2 * ds.length + 1
  | [] => rfl
  | d :: ds => by
    show (encName ds).length + 1 + 1 = 2 * (ds.length + 1) + 1
    have := encName_len ds
    omega

theorem encRaw_cons_len (r : List Bool × Bool) (rs : List (List Bool × Bool)) :
    (encRaw (r :: rs)).length = 2 * r.1.length + 2 + (encRaw rs).length := by
  show (encName r.1 ++ r.2 :: encRaw rs).length = _
  rw [List.length_append, List.length_cons, encName_len]
  omega

theorem two_len_le : ∀ rs : List (List Bool × Bool), 2 * rs.length ≤ (encRaw rs).length
  | [] => by simp [encRaw]
  | r :: rs => by
    have := two_len_le rs
    rw [encRaw_cons_len, List.length_cons]
    omega

/-! #### The machine -/

/-- Stacks: input, current name, scratch, passed records, output. -/
inductive SK
  | I | C | D | T | R
  deriving DecidableEq

instance : Fintype SK :=
  Fintype.ofList [SK.I, SK.C, SK.D, SK.T, SK.R] (fun x => by cases x <;> simp)

/-- Labels. -/
inductive Lbl
  | A | AD | AV | MV | L1 | L2 | L3 | L4 | L5 | L7 | SC | SR | SR2 | SRv | ES | CL | OUT
  deriving DecidableEq

instance : Fintype Lbl :=
  Fintype.ofList [Lbl.A, Lbl.AD, Lbl.AV, Lbl.MV, Lbl.L1, Lbl.L2, Lbl.L3, Lbl.L4, Lbl.L5, Lbl.L7,
    Lbl.SC, Lbl.SR, Lbl.SR2, Lbl.SRv, Lbl.ES, Lbl.CL, Lbl.OUT] (fun x => by cases x <;> simp)

/-- All stacks hold bits. -/
abbrev ΓL : SK → Type := fun _ => Bool

/-- Internal state: the last bit popped, a saved bit, the value `b0` of the current record, the
equality flag and the flag `bad`. -/
abbrev Var := Option Bool × Bool × Bool × Bool × Bool

/-- The initial internal state. -/
def initV : Var := (none, false, false, true, false)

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
  | .A => .pop SK.I (fun v o => (o, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.push SK.D (fun v => v.1.getD false) <|
          .goto (fun v => bif v.1.getD false then .AD else .AV))
        (.goto (fun _ => .OUT))
  | .AD => .pop SK.I (fun v o => (o, v.2)) <| .push SK.D (fun v => v.1.getD false) <|
      .goto (fun _ => .A)
  | .AV => .pop SK.I (fun v o => (o, v.2.1, o.getD false, v.2.2.2)) <| .goto (fun _ => .MV)
  | .MV => .pop SK.D (fun v o => (o, v.2.1, v.2.2.1, true, v.2.2.2.2)) <|
      .branch (fun v => v.1.isSome)
        (.push SK.C (fun v => v.1.getD false) <| .goto (fun _ => .MV))
        (.goto (fun _ => .L1))
  | .L1 => .pop SK.I (fun v o => (o, o.getD false, v.2.2)) <|
      .branch (fun v => v.1.isSome)
        (.push SK.T (fun v => v.1.getD false) <| .goto (fun _ => .L2))
        (.goto (fun _ => .ES))
  | .L2 => .pop SK.C (fun v o => (o, v.2)) <| .push SK.D (fun v => v.1.getD false) <|
      .goto (fun v => bif v.1.getD false then (bif v.2.1 then .L3 else .L7)
        else (bif v.2.1 then .SR else .L5))
  | .L3 => .pop SK.I (fun v o => (o, o.getD false, v.2.2)) <|
      .push SK.T (fun v => v.1.getD false) <| .goto (fun _ => .L4)
  | .L4 => .pop SK.C (fun v o => (o, v.2.1, v.2.2.1, v.2.2.2.1 && (o.getD false == v.2.1),
        v.2.2.2.2)) <|
      .push SK.D (fun v => v.1.getD false) <| .goto (fun _ => .L1)
  | .L5 => .pop SK.I (fun v o => (o, v.2.1, v.2.2.1, v.2.2.2.1,
        v.2.2.2.2 || (v.2.2.2.1 && (o.getD false != v.2.2.1)))) <|
      .push SK.T (fun v => v.1.getD false) <| .goto (fun _ => .MV)
  | .L7 => .pop SK.I (fun v o => (o, v.2)) <| .push SK.T (fun v => v.1.getD false) <|
      .goto (fun _ => .SC)
  | .SC => mv SK.C SK.D .SC .MV
  | .SR => .pop SK.I (fun v o => (o, v.2)) <| .push SK.T (fun v => v.1.getD false) <|
      .goto (fun _ => .SR2)
  | .SR2 => .pop SK.I (fun v o => (o, v.2)) <| .push SK.T (fun v => v.1.getD false) <|
      .goto (fun v => bif v.1.getD false then .SR else .SRv)
  | .SRv => .pop SK.I (fun v o => (o, v.2)) <| .push SK.T (fun v => v.1.getD false) <|
      .goto (fun _ => .MV)
  | .ES => mv SK.T SK.I .ES .CL
  | .CL => clr SK.C .CL .A
  | .OUT => .push SK.R (fun v => !v.2.2.2.2) <| .load (fun _ => initV) .halt

/-- The machine. -/
abbrev machine : FinTM2 where
  K := SK
  k₀ := SK.I
  k₁ := SK.R
  Γ := ΓL
  Λ := Lbl
  main := Lbl.A
  σ := Var
  initialState := initV
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := program

/-- Configurations. -/
abbrev CfgL : Type := TM2.Cfg ΓL Lbl Var

/-- One step. -/
abbrev advance : Option CfgL → Option CfgL := fun s => s.bind machine.step

/-- The stacks from five lists. -/
def stk (I C D T R : List Bool) : ∀ k, List (ΓL k)
  | .I => I | .C => C | .D => D | .T => T | .R => R

/-- A configuration. -/
def cfg (l : Option Lbl) (v : Var) (I C D T R : List Bool) : CfgL :=
  ⟨l, v, stk I C D T R⟩

theorem cfg_eq {l : Option Lbl} {v : Var} {t : ∀ k, List (ΓL k)} {I C D T R : List Bool}
    (h : t = stk I C D T R) : (⟨l, v, t⟩ : CfgL) = cfg l v I C D T R := by
  subst h
  rfl

theorem iter_step {α : Type*} {f : α → α} {x y z : α} {n : ℕ} (h₁ : f x = y) (h₂ : f^[n] y = z) :
    f^[n + 1] x = z := by
  rw [Function.iterate_succ_apply, h₁, h₂]

/-! #### Single steps -/

theorem A_true (I C D T R : List Bool) (v : Var) :
    advance (some (cfg (some .A) v (true :: I) C D T R)) =
      some (cfg (some .AD) (some true, v.2) I C (true :: D) T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem A_false (I C D T R : List Bool) (v : Var) :
    advance (some (cfg (some .A) v (false :: I) C D T R)) =
      some (cfg (some .AV) (some false, v.2) I C (false :: D) T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem A_nil (C D T R : List Bool) (v : Var) :
    advance (some (cfg (some .A) v [] C D T R)) =
      some (cfg (some .OUT) (none, v.2) [] C D T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem AD_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .AD) v (b :: I) C D T R)) =
      some (cfg (some .A) (some b, v.2) I C (b :: D) T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem AV_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .AV) v (b :: I) C D T R)) =
      some (cfg (some .MV) (some b, v.2.1, b, v.2.2.2) I C D T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem MV_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .MV) v I C (b :: D) T R)) =
      some (cfg (some .MV) (some b, v.2.1, v.2.2.1, true, v.2.2.2.2) I (b :: C) D T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem MV_nil (I C T R : List Bool) (v : Var) :
    advance (some (cfg (some .MV) v I C [] T R)) =
      some (cfg (some .L1) (none, v.2.1, v.2.2.1, true, v.2.2.2.2) I C [] T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L1_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .L1) v (b :: I) C D T R)) =
      some (cfg (some .L2) (some b, b, v.2.2) I C D (b :: T) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L1_nil (C D T R : List Bool) (v : Var) :
    advance (some (cfg (some .L1) v [] C D T R)) =
      some (cfg (some .ES) (none, false, v.2.2) [] C D T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L2_tt (I C D T R : List Bool) (o : Option Bool) (w : Bool × Bool × Bool) :
    advance (some (cfg (some .L2) (o, true, w) I (true :: C) D T R)) =
      some (cfg (some .L3) (some true, true, w) I C (true :: D) T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L2_tf (I C D T R : List Bool) (o : Option Bool) (w : Bool × Bool × Bool) :
    advance (some (cfg (some .L2) (o, false, w) I (true :: C) D T R)) =
      some (cfg (some .L7) (some true, false, w) I C (true :: D) T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L2_ft (I C D T R : List Bool) (o : Option Bool) (w : Bool × Bool × Bool) :
    advance (some (cfg (some .L2) (o, true, w) I (false :: C) D T R)) =
      some (cfg (some .SR) (some false, true, w) I C (false :: D) T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L2_ff (I C D T R : List Bool) (o : Option Bool) (w : Bool × Bool × Bool) :
    advance (some (cfg (some .L2) (o, false, w) I (false :: C) D T R)) =
      some (cfg (some .L5) (some false, false, w) I C (false :: D) T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L3_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .L3) v (b :: I) C D T R)) =
      some (cfg (some .L4) (some b, b, v.2.2) I C D (b :: T) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L4_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .L4) v I (b :: C) D T R)) =
      some (cfg (some .L1) (some b, v.2.1, v.2.2.1, v.2.2.2.1 && (b == v.2.1), v.2.2.2.2)
        I C (b :: D) T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L5_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .L5) v (b :: I) C D T R)) =
      some (cfg (some .MV) (some b, v.2.1, v.2.2.1, v.2.2.2.1,
        v.2.2.2.2 || (v.2.2.2.1 && (b != v.2.2.1))) I C D (b :: T) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem L7_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .L7) v (b :: I) C D T R)) =
      some (cfg (some .SC) (some b, v.2) I C D (b :: T) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem SC_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .SC) v I (b :: C) D T R)) =
      some (cfg (some .SC) (some b, v.2) I C (b :: D) T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem SC_nil (I D T R : List Bool) (v : Var) :
    advance (some (cfg (some .SC) v I [] D T R)) =
      some (cfg (some .MV) (none, v.2) I [] D T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem SR_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .SR) v (b :: I) C D T R)) =
      some (cfg (some .SR2) (some b, v.2) I C D (b :: T) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem SR2_true (I C D T R : List Bool) (v : Var) :
    advance (some (cfg (some .SR2) v (true :: I) C D T R)) =
      some (cfg (some .SR) (some true, v.2) I C D (true :: T) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem SR2_false (I C D T R : List Bool) (v : Var) :
    advance (some (cfg (some .SR2) v (false :: I) C D T R)) =
      some (cfg (some .SRv) (some false, v.2) I C D (false :: T) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem SRv_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .SRv) v (b :: I) C D T R)) =
      some (cfg (some .MV) (some b, v.2) I C D (b :: T) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem ES_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .ES) v I C D (b :: T) R)) =
      some (cfg (some .ES) (some b, v.2) (b :: I) C D T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem ES_nil (I C D R : List Bool) (v : Var) :
    advance (some (cfg (some .ES) v I C D [] R)) =
      some (cfg (some .CL) (none, v.2) I C D [] R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem CL_cons (I C D T R : List Bool) (v : Var) (b : Bool) :
    advance (some (cfg (some .CL) v I (b :: C) D T R)) =
      some (cfg (some .CL) (some b, v.2) I C D T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem CL_nil (I D T R : List Bool) (v : Var) :
    advance (some (cfg (some .CL) v I [] D T R)) =
      some (cfg (some .A) (none, v.2) I [] D T R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem OUT_step (I C D T R : List Bool) (v : Var) :
    advance (some (cfg (some .OUT) v I C D T R)) =
      some (cfg none initV I C D T ((!v.2.2.2.2) :: R)) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl

/-! #### Moving and clearing stacks -/

theorem MV_run (I T R : List Bool) : ∀ (D C : List Bool) (v : Var),
    advance^[D.length + 1] (some (cfg (some .MV) v I C D T R)) =
      some (cfg (some .L1) (none, v.2.1, v.2.2.1, true, v.2.2.2.2) I (D.reverse ++ C) [] T R)
  | [], C, v => iter_step (MV_nil I C T R v) rfl
  | b :: D, C, v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (MV_cons I C D T R v b)
      (MV_run I T R D (b :: C) (some b, v.2.1, v.2.2.1, true, v.2.2.2.2))

theorem SC_run (I T R : List Bool) : ∀ (C D : List Bool) (v : Var),
    advance^[C.length + 1] (some (cfg (some .SC) v I C D T R)) =
      some (cfg (some .MV) (none, v.2) I [] (C.reverse ++ D) T R)
  | [], D, v => iter_step (SC_nil I D T R v) rfl
  | b :: C, D, v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (SC_cons I C D T R v b) (SC_run I T R C (b :: D) (some b, v.2))

theorem ES_run (C D R : List Bool) : ∀ (T I : List Bool) (v : Var),
    advance^[T.length + 1] (some (cfg (some .ES) v I C D T R)) =
      some (cfg (some .CL) (none, v.2) (T.reverse ++ I) C D [] R)
  | [], I, v => iter_step (ES_nil I C D R v) rfl
  | b :: T, I, v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (ES_cons I C D T R v b) (ES_run C D R T (b :: I) (some b, v.2))

theorem CL_run (I D T R : List Bool) : ∀ (C : List Bool) (v : Var),
    advance^[C.length + 1] (some (cfg (some .CL) v I C D T R)) =
      some (cfg (some .A) (none, v.2) I [] D T R)
  | [], v => iter_step (CL_nil I D T R v) rfl
  | b :: C, v => iter_step (CL_cons I C D T R v b) (CL_run I D T R C (some b, v.2))

/-! #### Reading a record -/

theorem read_run (b : Bool) (rest C T R : List Bool) : ∀ (ds D : List Bool) (v : Var),
    ∃ n, n ≤ 2 * ds.length + 2 ∧
      advance^[n] (some (cfg (some .A) v (encName ds ++ b :: rest) C D T R)) =
        some (cfg (some .MV) (some b, v.2.1, b, v.2.2.2) rest C ((encName ds).reverse ++ D) T R)
  | [], D, v => ⟨0 + 1 + 1, by simp, iter_step (A_false (b :: rest) C D T R v)
      (iter_step (AV_cons rest C (false :: D) T R (some false, v.2) b) rfl)⟩
  | d :: ds, D, v => by
    obtain ⟨n, hn, h⟩ := read_run b rest C T R ds (d :: true :: D) (some d, v.2)
    rw [show (encName (d :: ds)).reverse ++ D = (encName ds).reverse ++ d :: true :: D by
      simp [encName, List.reverse_cons, List.append_assoc]]
    exact ⟨n + 1 + 1, by simp only [List.length_cons]; all_goals omega,
      iter_step (A_true (d :: (encName ds ++ b :: rest)) C D T R v)
        (iter_step (AD_cons (encName ds ++ b :: rest) C (true :: D) T R (some true, v.2) d) h)⟩

/-! #### Comparing two names -/

theorem skip_run (b : Bool) (rest C D R : List Bool) : ∀ (c : List Bool) (d : Bool)
    (T : List Bool) (v : Var),
    ∃ n, n ≤ 2 * c.length + 3 ∧
      advance^[n] (some (cfg (some .SR) v (d :: (encName c ++ b :: rest)) C D T R)) =
        some (cfg (some .MV) (some b, v.2) rest C D ((d :: (encName c ++ [b])).reverse ++ T) R)
  | [], d, T, v => ⟨0 + 1 + 1 + 1, by simp, iter_step (SR_cons (false :: b :: rest) C D T R v d)
      (iter_step (SR2_false (b :: rest) C D (d :: T) R (some d, v.2))
        (iter_step (SRv_cons rest C D (false :: d :: T) R (some false, v.2) b) rfl))⟩
  | d' :: c, d, T, v => by
    obtain ⟨n, hn, h⟩ := skip_run b rest C D R c d' (true :: d :: T) (some true, v.2)
    rw [show (d :: (encName (d' :: c) ++ [b])).reverse ++ T =
        (d' :: (encName c ++ [b])).reverse ++ true :: d :: T by
      simp [encName, List.reverse_cons, List.append_assoc]]
    exact ⟨n + 1 + 1, by simp only [List.length_cons]; all_goals omega,
      iter_step (SR_cons (true :: d' :: (encName c ++ b :: rest)) C D T R v d)
        (iter_step (SR2_true (d' :: (encName c ++ b :: rest)) C D (d :: T) R (some d, v.2)) h)⟩

theorem fl_cc (bad e x q y : Bool) :
    (bad || ((e && (x && q)) && y)) = (bad || (((e && x) && q) && y)) := by
  cases bad <;> cases e <;> cases x <;> cases q <;> cases y <;> rfl

theorem fl_scan (bad x y z : Bool) :
    (bad || ((x && y) || z)) = ((bad || ((true && x) && y)) || z) := by
  cases bad <;> cases x <;> cases y <;> cases z <;> rfl

/-- Comparison of the name in `C` with the name of the next record of the input. -/
theorem cmp_run (b0 b : Bool) (rest R : List Bool) : ∀ (a c D T : List Bool) (o : Option Bool)
    (s e bad : Bool),
    ∃ n, n ≤ 2 * a.length + 2 * c.length + 5 ∧ ∃ (o' : Option Bool) (s' e' : Bool),
      advance^[n] (some (cfg (some .L1) (o, s, b0, e, bad) (encName c ++ b :: rest) (encName a)
        D T R)) =
        some (cfg (some .MV) (o', s', b0, e', bad || ((e && eqF a c) && (b != b0))) rest []
          ((encName a).reverse ++ D) ((encName c ++ [b]).reverse ++ T) R)
  | [], [], D, T, o, s, e, bad => by
    rw [show (bad || ((e && eqF [] []) && (b != b0))) = (bad || (e && (b != b0))) by
      cases bad <;> cases e <;> rfl]
    exact ⟨0 + 1 + 1 + 1, by simp, _, _, _,
      iter_step (L1_cons (b :: rest) [false] D T R (o, s, b0, e, bad) false)
        (iter_step (L2_ff (b :: rest) [] D (false :: T) R (some false) (b0, e, bad))
          (iter_step (L5_cons rest [] (false :: D) (false :: T) R (some false, false, b0, e, bad) b)
            rfl))⟩
  | d0 :: a, d :: c, D, T, o, s, e, bad => by
    obtain ⟨n, hn, o', s', e', h⟩ :=
      cmp_run b0 b rest R a c (d0 :: true :: D) (d :: true :: T) (some d0) d (e && (d0 == d)) bad
    rw [show (bad || ((e && eqF (d0 :: a) (d :: c)) && (b != b0))) =
        (bad || (((e && (d0 == d)) && eqF a c) && (b != b0))) from
      fl_cc bad e (d0 == d) (eqF a c) (b != b0)]
    rw [show (encName (d0 :: a)).reverse ++ D = (encName a).reverse ++ d0 :: true :: D by
      simp [encName, List.reverse_cons, List.append_assoc]]
    rw [show (encName (d :: c) ++ [b]).reverse ++ T = (encName c ++ [b]).reverse ++ d :: true :: T by
      simp [encName, List.reverse_cons, List.append_assoc]]
    exact ⟨n + 1 + 1 + 1 + 1, by simp only [List.length_cons]; all_goals omega, o', s', e',
      iter_step (L1_cons (d :: (encName c ++ b :: rest)) (encName (d0 :: a)) D T R
          (o, s, b0, e, bad) true)
        (iter_step (L2_tt (d :: (encName c ++ b :: rest)) (d0 :: encName a) D (true :: T) R
            (some true) (b0, e, bad))
          (iter_step (L3_cons (encName c ++ b :: rest) (d0 :: encName a) (true :: D) (true :: T) R
              (some true, true, b0, e, bad) d)
            (iter_step (L4_cons (encName c ++ b :: rest) (encName a) (true :: D) (d :: true :: T) R
              (some d, d, b0, e, bad) d0) h)))⟩
  | d0 :: a, [], D, T, o, s, e, bad => by
    rw [show (bad || ((e && eqF (d0 :: a) []) && (b != b0))) = bad by
      cases bad <;> cases e <;> rfl]
    rw [show (encName (d0 :: a)).reverse ++ D = (d0 :: encName a).reverse ++ true :: D by
      simp [encName, List.reverse_cons, List.append_assoc]]
    refine ⟨_, ?_, _, _, _,
      iter_step (L1_cons (b :: rest) (encName (d0 :: a)) D T R (o, s, b0, e, bad) false)
        (iter_step (L2_tf (b :: rest) (d0 :: encName a) D (false :: T) R (some false) (b0, e, bad))
          (iter_step (L7_cons rest (d0 :: encName a) (true :: D) (false :: T) R
              (some true, false, b0, e, bad) b)
            (SC_run rest (b :: false :: T) R (d0 :: encName a) (true :: D)
              (some b, false, b0, e, bad))))⟩
    simp only [List.length_cons, List.length_nil, encName_len]
    all_goals omega
  | [], d :: c, D, T, o, s, e, bad => by
    obtain ⟨n, hn, h⟩ := skip_run b rest [] (false :: D) R c d (true :: T) (some false, true, b0, e, bad)
    rw [show (bad || ((e && eqF [] (d :: c)) && (b != b0))) = bad by
      cases bad <;> cases e <;> rfl]
    rw [show (encName (d :: c) ++ [b]).reverse ++ T = (d :: (encName c ++ [b])).reverse ++ true :: T by
      simp [encName, List.reverse_cons, List.append_assoc]]
    exact ⟨n + 1 + 1, by simp only [List.length_cons, List.length_nil]; all_goals omega, _, _, _,
      iter_step (L1_cons (d :: (encName c ++ b :: rest)) [false] D T R (o, s, b0, e, bad) true)
        (iter_step (L2_ft (d :: (encName c ++ b :: rest)) [] D (true :: T) R (some true)
          (b0, e, bad)) h)⟩

/-! #### Scanning the later records and the outer loop -/

/-- Comparison of the record `(ds0, b0)` with all later records. -/
theorem scan_run (ds0 : List Bool) (b0 : Bool) (R : List Bool) :
    ∀ (rs : List (List Bool × Bool)) (T : List Bool) (o : Option Bool) (s bad : Bool),
    ∃ n, n ≤ (4 * ds0.length + 6) * rs.length + (encRaw rs).length + 1 ∧
      ∃ (o' : Option Bool) (s' e' : Bool),
        advance^[n] (some (cfg (some .L1) (o, s, b0, true, bad) (encRaw rs) (encName ds0) [] T R)) =
          some (cfg (some .ES) (o', s', b0, e', bad || rs.any (pr ds0 b0)) [] (encName ds0) []
            ((encRaw rs).reverse ++ T) R)
  | [], T, o, s, bad => by
    rw [show (bad || List.any [] (pr ds0 b0)) = bad by cases bad <;> rfl]
    exact ⟨0 + 1, by simp [encRaw], _, _, _, iter_step (L1_nil (encName ds0) [] T R (o, s, b0, true, bad))
      rfl⟩
  | r :: rs, T, o, s, bad => by
    obtain ⟨n1, hn1, o1, s1, e1, h1⟩ := cmp_run b0 r.2 (encRaw rs) R ds0 r.1 [] T o s true bad
    simp only [List.append_nil] at h1
    have h2 := MV_run (encRaw rs) ((encName r.1 ++ [r.2]).reverse ++ T) R (encName ds0).reverse []
      (o1, s1, b0, e1, bad || ((true && eqF ds0 r.1) && (r.2 != b0)))
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2
    obtain ⟨n3, hn3, o3, s3, e3, h3⟩ := scan_run ds0 b0 R rs ((encName r.1 ++ [r.2]).reverse ++ T)
      none s1 (bad || ((true && eqF ds0 r.1) && (r.2 != b0)))
    rw [show (bad || (r :: rs).any (pr ds0 b0)) =
        ((bad || ((true && eqF ds0 r.1) && (r.2 != b0))) || rs.any (pr ds0 b0)) from
      fl_scan bad (eqF ds0 r.1) (r.2 != b0) (rs.any (pr ds0 b0))]
    rw [show (encRaw (r :: rs)).reverse ++ T =
        (encRaw rs).reverse ++ ((encName r.1 ++ [r.2]).reverse ++ T) by
      simp [encRaw, List.reverse_append, List.append_assoc]]
    refine ⟨_, ?_, o3, s3, e3, iter_trans (iter_trans h1 h2) h3⟩
    simp only [List.length_cons, encName_len, encRaw_cons_len]
    all_goals nlinarith [hn1, hn3]

/-- The outer loop over all records. -/
theorem outer_run : ∀ (rs : List (List Bool × Bool)) (o : Option Bool) (s b0 e bad : Bool),
    ∃ n, n ≤ 2 * (encRaw rs).length ^ 2 + 3 * (encRaw rs).length + 2 ∧
      advance^[n] (some (cfg (some .A) (o, s, b0, e, bad) (encRaw rs) [] [] [] [])) =
        some (cfg none initV [] [] [] [] [!(bad || badF rs)])
  | [], o, s, b0, e, bad => by
    rw [show (bad || badF []) = bad by cases bad <;> rfl]
    exact ⟨0 + 1 + 1, by simp [encRaw], iter_step (A_nil [] [] [] [] (o, s, b0, e, bad))
      (iter_step (OUT_step [] [] [] [] [] (none, s, b0, e, bad)) rfl)⟩
  | r :: rs, o, s, b0, e, bad => by
    obtain ⟨n1, hn1, h1⟩ := read_run r.2 (encRaw rs) [] [] [] r.1 [] (o, s, b0, e, bad)
    simp only [List.append_nil] at h1
    have h2 := MV_run (encRaw rs) [] [] (encName r.1).reverse [] (some r.2, s, r.2, e, bad)
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2
    obtain ⟨n3, hn3, o3, s3, e3, h3⟩ := scan_run r.1 r.2 [] rs [] none s bad
    simp only [List.append_nil] at h3
    have h4 := ES_run (encName r.1) [] [] (encRaw rs).reverse []
      (o3, s3, r.2, e3, bad || rs.any (pr r.1 r.2))
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h4
    have h5 := CL_run (encRaw rs) [] [] [] (encName r.1)
      (none, s3, r.2, e3, bad || rs.any (pr r.1 r.2))
    obtain ⟨n6, hn6, h6⟩ := outer_run rs none s3 r.2 e3 (bad || rs.any (pr r.1 r.2))
    rw [show (bad || badF (r :: rs)) = ((bad || rs.any (pr r.1 r.2)) || badF rs) by
      cases bad <;> rfl]
    refine ⟨_, ?_, iter_trans (iter_trans (iter_trans (iter_trans (iter_trans h1 h2) h3) h4) h5) h6⟩
    have hk := two_len_le rs
    have hp : r.1.length * (2 * rs.length) ≤ r.1.length * (encRaw rs).length :=
      Nat.mul_le_mul_left _ hk
    have hq : 0 ≤ r.1.length * (encRaw rs).length := Nat.zero_le _
    have hq2 : 0 ≤ r.1.length * r.1.length := Nat.zero_le _
    simp only [encName_len, encRaw_cons_len]
    all_goals nlinarith [hn1, hn3, hn6, hk, hp, hq, hq2]

/-- The run of the machine on `encRaw rs`, with a step count bounded by `2n² + 3n + 2`. -/
theorem run_all (rs : List (List Bool × Bool)) :
    ∃ N : ℕ, N ≤ 2 * (encRaw rs).length ^ 2 + 3 * (encRaw rs).length + 2 ∧
      advance^[N] (some (cfg (some .A) initV (encRaw rs) [] [] [] [])) =
        some (cfg none initV [] [] [] [] [chkF rs]) :=
  outer_run rs none false false true false

/-- The machine computes `chkF` in polynomial time. -/
theorem computable : Nonempty (TM2ComputableInPolyTime encRaw boolEncoding chkF) := by
  refine ⟨{ tm := machine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := 2 * Polynomial.X ^ 2 + 3 * Polynomial.X + 2, outputsFun := ?_ }⟩
  intro rs
  have e := run_all rs
  have hi : initList machine (encRaw rs) = cfg (some .A) initV (encRaw rs) [] [] [] [] := by
    apply cfg_eq; funext k; cases k <;> rfl
  have ho : haltList machine [chkF rs] = cfg none initV [] [] [] [] [chkF rs] := by
    apply cfg_eq; funext k; cases k <;> rfl
  refine ⟨⟨e.choose, ?_⟩, ?_⟩
  · change advance^[_] (some (initList machine ((encRaw rs).map id))) =
      some (haltList machine ([chkF rs].map id))
    rw [List.map_id, List.map_id, hi, ho]
    exact e.choose_spec.2
  · refine le_trans e.choose_spec.1 (le_of_eq ?_)
    simp

end PNPMission.Link.Checker
