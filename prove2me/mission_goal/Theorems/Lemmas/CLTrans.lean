/-
Part of `PNPMission.cook_levin_hardness`, proved in Lean: a polynomial-time two-stack machine
that rewrites the CNF encoding of the published definitions `PvsNP` into the encoding
`formulaBits` of this mission.

In the encoding of `PvsNP` every symbol is a pair of bits: a literal `(s, i)` is `0 s`, then
`0 b` for every binary digit `b` of `i`, then `1 0`; a clause ends with `1 1`. A finite automaton
reads the pairs, writes the encoding `litBits (i, !s)` of each literal and `false` at the end of
each clause, and checks that the input encodes a formula. The machine writes the translation when
the check succeeds and the encoding `[false]` of the unsatisfiable formula `[[]]` otherwise
(`cnfTrans`). `trans_spec`: the input is in `PvsNP.SAT` exactly when the output is in `SatLang`.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Definitions.Def_PvsNP
import Theorems.Lemmas.SatDfa
open PNP.Gadget PNP.Semantics
open PNPMission

namespace PNPMission.Link.CLTrans

open Turing

/-! #### The translation automaton -/

/-- States: `A` between clauses, `B` inside a clause after a literal, `X0`/`X1` after the first
bit of a pair at a boundary, `L ok s` inside a literal of sign `s` (`ok`: the digits read so far
are empty or end with `1`), `L0`/`L1` after the first bit of a pair inside a literal. -/
inductive TS
  | A | B | X0 | X1 | L (ok s : Bool) | L0 (ok s : Bool) | L1 (ok s : Bool) | Dead
  deriving DecidableEq, Fintype

/-- One step: the next state and at most two output bits. -/
def tstep : TS → Bool → TS × Option Bool × Option Bool
  | .A, false => (.X0, none, none)
  | .A, true => (.X1, none, none)
  | .B, false => (.X0, none, none)
  | .B, true => (.X1, none, none)
  | .X0, s => (.L true s, some true, none)
  | .X1, true => (.A, some false, none)
  | .X1, false => (.Dead, none, none)
  | .L ok s, false => (.L0 ok s, none, none)
  | .L ok s, true => (.L1 ok s, none, none)
  | .L0 _ s, b => (.L b s, some true, some b)
  | .L1 true s, false => (.B, some false, some (!s))
  | .L1 false _, false => (.Dead, none, none)
  | .L1 _ _, true => (.Dead, none, none)
  | .Dead, _ => (.Dead, none, none)

/-- The final state of a run. -/
def tfin : TS → List Bool → TS
  | q, [] => q
  | q, b :: w => tfin (tstep q b).1 w

/-- The outputs of a run, two options per input bit. -/
def temit : TS → List Bool → List (Option Bool)
  | _, [] => []
  | q, b :: w => (tstep q b).2.1 :: (tstep q b).2.2 :: temit (tstep q b).1 w

/-- The output bits of a run. -/
def tout (q : TS) (w : List Bool) : List Bool := (temit q w).filterMap id

/-- The map computed by the machine. -/
def cnfTrans (w : List Bool) : List Bool :=
  bif decide (tfin TS.A w = TS.A) then tout TS.A w else [false]

theorem tfin_append : ∀ (u v : List Bool) (q : TS), tfin q (u ++ v) = tfin (tfin q u) v
  | [], _, _ => rfl
  | b :: u, v, q => tfin_append u v (tstep q b).1

theorem temit_append : ∀ (u v : List Bool) (q : TS),
    temit q (u ++ v) = temit q u ++ temit (tfin q u) v
  | [], _, _ => rfl
  | b :: u, v, q => by
    show (tstep q b).2.1 :: (tstep q b).2.2 :: temit (tstep q b).1 (u ++ v) = _
    rw [temit_append u v (tstep q b).1]
    rfl

theorem tout_append (u v : List Bool) (q : TS) :
    tout q (u ++ v) = tout q u ++ tout (tfin q u) v := by
  unfold tout
  rw [temit_append, List.filterMap_append]

theorem temit_len : ∀ (w : List Bool) (q : TS), (temit q w).length = 2 * w.length
  | [], _ => rfl
  | b :: w, q => by
    show (temit (tstep q b).1 w).length + 1 + 1 = 2 * (w.length + 1)
    have := temit_len w (tstep q b).1
    omega

/-! #### Encoded literals, clauses and formulas -/

/-- A digit `b` of `PvsNP`: `false, b`. -/
def pr2 (b : Bool) : List Bool := [false, b]

/-- A digit `b` of this mission: `true, b`. -/
def pt2 (b : Bool) : List Bool := [true, b]

/-- The digits read so far are empty and `ok`, or end with `1`. -/
def okAfter : Bool → List Bool → Bool
  | ok, [] => ok
  | _, b :: D => okAfter b D

theorem data_fin (s : Bool) : ∀ (D : List Bool) (ok : Bool),
    tfin (TS.L ok s) (D.flatMap pr2) = TS.L (okAfter ok D) s
  | [], _ => rfl
  | b :: D, _ => data_fin s D b

theorem data_out (s : Bool) : ∀ (D : List Bool) (ok : Bool),
    tout (TS.L ok s) (D.flatMap pr2) = D.flatMap pt2
  | [], _ => rfl
  | b :: D, _ => by
    show true :: b :: tout (TS.L b s) (D.flatMap pr2) = true :: b :: D.flatMap pt2
    rw [data_out s D b]

theorem map_cond (l : List Bool) :
    (l.map (fun b => cond b (1 : ℕ) 0)).map (fun d => decide (d = 1)) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show decide ((cond b (1 : ℕ) 0) = 1) ::
      (l.map (fun b => cond b (1 : ℕ) 0)).map (fun d => decide (d = 1)) = b :: l
    rw [ih]
    cases b <;> rfl

theorem bits_eq (n : ℕ) : Nat.bits n = (Nat.digits 2 n).map (fun d => decide (d = 1)) := by
  rw [Nat.digits_two_eq_bits, map_cond]

theorem okAfter_map : ∀ (ds : List ℕ) (ok : Bool),
    okAfter ok (ds.map (fun d => decide (d = 1))) = Dfa.lastOk ok ds
  | [], _ => rfl
  | d :: ds, _ => okAfter_map ds (decide (d = 1))

theorem okAfter_bits (n : ℕ) : okAfter true (Nat.bits n) = true := by
  rw [bits_eq, okAfter_map]
  exact Dfa.lastOk_digits n true (Or.inr rfl)

theorem exists_bits (D : List Bool) (h : okAfter true D = true) : ∃ i, Nat.bits i = D := by
  have h2 : Dfa.lastOk true (D.map (fun b => cond b (1 : ℕ) 0)) = true := by
    rw [← okAfter_map, map_cond]
    exact h
  have hlt : ∀ d ∈ D.map (fun b => cond b (1 : ℕ) 0), d < 2 := by
    intro d hd
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hd
    cases b <;> decide
  refine ⟨Nat.ofDigits 2 (D.map (fun b => cond b (1 : ℕ) 0)), ?_⟩
  rw [bits_eq, Dfa.digits_of_lastOk hlt h2, map_cond]

theorem flat_pt2 (n : ℕ) :
    (Nat.bits n).flatMap pt2 = (Nat.digits 2 n).flatMap (fun d => [true, decide (d = 1)]) := by
  rw [bits_eq]
  generalize Nat.digits 2 n = ds
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    show pt2 (decide (d = 1)) ++ (ds.map (fun d => decide (d = 1))).flatMap pt2 =
      [true, decide (d = 1)] ++ ds.flatMap (fun d => [true, decide (d = 1)])
    rw [ih]
    rfl

theorem litBits_eq (n : ℕ) (s : Bool) :
    litBits (n, s) = true :: ((Nat.bits n).flatMap pt2 ++ [false, s]) := by
  rw [flat_pt2]
  simp only [litBits, natBits, List.append_assoc, List.singleton_append, List.cons_append,
    List.nil_append]

/-- The translation of a literal of `PvsNP`: `(s, i)` is true when `σ i = s`. -/
def trl (l : PvsNP.Literal) : ℕ × Bool := (l.2, !l.1)

/-- The translation of a formula of `PvsNP`. -/
def trF (F : PvsNP.CNF) : List (List (ℕ × Bool)) := F.map (fun c => c.map trl)

theorem encLit_eq (l : PvsNP.Literal) :
    PvsNP.encodeLiteral l = false :: l.1 :: ((Nat.bits l.2).flatMap pr2 ++ [true, false]) := rfl

theorem encLit_eq' (s : Bool) (i : ℕ) :
    PvsNP.encodeLiteral (s, i) = false :: s :: ((Nat.bits i).flatMap pr2 ++ [true, false]) := rfl

theorem encodeClause_eq (c : PvsNP.Clause) :
    PvsNP.encodeClause c = c.flatMap PvsNP.encodeLiteral ++ [true, true] := rfl

theorem lit_run (q : TS) (hq : q = TS.A ∨ q = TS.B) (l : PvsNP.Literal) :
    tfin q (PvsNP.encodeLiteral l) = TS.B ∧ tout q (PvsNP.encodeLiteral l) = litBits (trl l) := by
  have e1 : tfin q (PvsNP.encodeLiteral l) =
      tfin (TS.L true l.1) ((Nat.bits l.2).flatMap pr2 ++ [true, false]) := by
    rw [encLit_eq]
    rcases hq with rfl | rfl <;> rfl
  have e2 : tout q (PvsNP.encodeLiteral l) =
      true :: tout (TS.L true l.1) ((Nat.bits l.2).flatMap pr2 ++ [true, false]) := by
    rw [encLit_eq]
    rcases hq with rfl | rfl <;> rfl
  rw [e1, e2, tfin_append, tout_append, data_fin, data_out, okAfter_bits]
  refine ⟨rfl, ?_⟩
  show true :: ((Nat.bits l.2).flatMap pt2 ++ [false, !l.1]) = litBits (l.2, !l.1)
  rw [litBits_eq]

theorem lits_run : ∀ (ls : PvsNP.Clause) (q : TS), (q = TS.A ∨ q = TS.B) →
    (tfin q (ls.flatMap PvsNP.encodeLiteral) = TS.A ∨
        tfin q (ls.flatMap PvsNP.encodeLiteral) = TS.B) ∧
      tout q (ls.flatMap PvsNP.encodeLiteral) = (ls.map trl).flatMap litBits
  | [], _, hq => ⟨hq, rfl⟩
  | l :: ls, q, hq => by
    obtain ⟨h1, h2⟩ := lit_run q hq l
    obtain ⟨h3, h4⟩ := lits_run ls TS.B (Or.inr rfl)
    refine ⟨?_, ?_⟩
    · rw [List.flatMap_cons, tfin_append, h1]
      exact h3
    · rw [List.flatMap_cons, tout_append, h2, h1, h4]
      all_goals rfl

theorem clause_run (c : PvsNP.Clause) (q : TS) (hq : q = TS.A ∨ q = TS.B) :
    tfin q (PvsNP.encodeClause c) = TS.A ∧
      tout q (PvsNP.encodeClause c) = clauseBits (c.map trl) := by
  obtain ⟨h1, h2⟩ := lits_run c q hq
  have e3 : ∀ q' : TS, (q' = TS.A ∨ q' = TS.B) →
      tfin q' [true, true] = TS.A ∧ tout q' [true, true] = [false] := by
    intro q' hq'
    rcases hq' with rfl | rfl <;> exact ⟨rfl, rfl⟩
  obtain ⟨h5, h6⟩ := e3 _ h1
  rw [encodeClause_eq, tfin_append, tout_append, h2, h6]
  exact ⟨h5, rfl⟩

theorem formula_run : ∀ F : PvsNP.CNF,
    tfin TS.A (PvsNP.encodeCNF F) = TS.A ∧ tout TS.A (PvsNP.encodeCNF F) = formulaBits (trF F)
  | [] => ⟨rfl, rfl⟩
  | c :: F => by
    obtain ⟨h1, h2⟩ := clause_run c TS.A (Or.inl rfl)
    obtain ⟨h3, h4⟩ := formula_run F
    have e : PvsNP.encodeCNF (c :: F) = PvsNP.encodeClause c ++ PvsNP.encodeCNF F := rfl
    rw [e, tfin_append, tout_append, h1, h2, h3, h4]
    exact ⟨rfl, (Dfa.formulaBits_cons _ _).symm⟩

/-! #### Every accepted string encodes a formula -/

/-- Strings read from state `A`: encoded formulas. -/
abbrev TLA (w : List Bool) : Prop := ∃ F : PvsNP.CNF, w = PvsNP.encodeCNF F

/-- Strings read from state `B`: the rest of a clause, then a formula. -/
abbrev TLB (w : List Bool) : Prop :=
  ∃ (ls : PvsNP.Clause) (F : PvsNP.CNF), w = PvsNP.encodeClause ls ++ PvsNP.encodeCNF F

/-- Strings read inside a literal: digits, the end of the literal, then a `TLB` string. -/
abbrev TLL (ok : Bool) (w : List Bool) : Prop :=
  ∃ (D r : List Bool), w = D.flatMap pr2 ++ true :: false :: r ∧ okAfter ok D = true ∧ TLB r

/-- The strings accepted from each state. -/
def TL : TS → List Bool → Prop
  | .A, w => TLA w
  | .B, w => TLB w
  | .X0, w => ∃ (s : Bool) (r : List Bool), w = s :: r ∧ TLL true r
  | .X1, w => ∃ F : PvsNP.CNF, w = true :: PvsNP.encodeCNF F
  | .L ok _, w => TLL ok w
  | .L0 _ _, w => ∃ (b : Bool) (r : List Bool), w = b :: r ∧ TLL b r
  | .L1 ok _, w => ok = true ∧ ∃ r, w = false :: r ∧ TLB r
  | .Dead, _ => False

theorem lit_join (s : Bool) (D r : List Bool) (hD : okAfter true D = true) (hr : TLB r) :
    TLB (false :: s :: (D.flatMap pr2 ++ true :: false :: r)) := by
  obtain ⟨i, hi⟩ := exists_bits D hD
  obtain ⟨ls, F, rfl⟩ := hr
  refine ⟨(s, i) :: ls, F, ?_⟩
  rw [encodeClause_eq, encodeClause_eq, List.flatMap_cons, encLit_eq', hi]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem lang_of_run : ∀ (w : List Bool) (q : TS), tfin q w = TS.A → TL q w
  | [], q, h => by
    have hq : q = TS.A := h
    subst hq
    show TLA []
    exact ⟨[], rfl⟩
  | b :: w, q, h => by
    have ih := lang_of_run w (tstep q b).1 h
    rcases q with _ | _ | _ | _ | ⟨ok, s⟩ | ⟨ok, s⟩ | ⟨ok, s⟩ | _ <;> cases b
    · -- A, false
      obtain ⟨s, r, rfl, D, r', rfl, hD, hr⟩ := (ih : ∃ (s : Bool) (r : List Bool),
        w = s :: r ∧ TLL true r)
      obtain ⟨ls, F, hF⟩ := lit_join s D r' hD hr
      show TLA _
      exact ⟨ls :: F, hF⟩
    · -- A, true
      obtain ⟨F, rfl⟩ := (ih : ∃ F : PvsNP.CNF, w = true :: PvsNP.encodeCNF F)
      show TLA _
      exact ⟨[] :: F, rfl⟩
    · -- B, false
      obtain ⟨s, r, rfl, D, r', rfl, hD, hr⟩ := (ih : ∃ (s : Bool) (r : List Bool),
        w = s :: r ∧ TLL true r)
      show TLB _
      exact lit_join s D r' hD hr
    · -- B, true
      obtain ⟨F, rfl⟩ := (ih : ∃ F : PvsNP.CNF, w = true :: PvsNP.encodeCNF F)
      show TLB _
      exact ⟨[], F, rfl⟩
    · -- X0, false
      show ∃ (s : Bool) (r : List Bool), false :: w = s :: r ∧ TLL true r
      exact ⟨false, w, rfl, ih⟩
    · -- X0, true
      show ∃ (s : Bool) (r : List Bool), true :: w = s :: r ∧ TLL true r
      exact ⟨true, w, rfl, ih⟩
    · -- X1, false
      exact (ih : False).elim
    · -- X1, true
      obtain ⟨F, rfl⟩ := (ih : TLA w)
      show ∃ F' : PvsNP.CNF, true :: PvsNP.encodeCNF F = true :: PvsNP.encodeCNF F'
      exact ⟨F, rfl⟩
    · -- L, false
      obtain ⟨b, r, rfl, D, r', rfl, hD, hr⟩ := (ih : ∃ (b : Bool) (r : List Bool),
        w = b :: r ∧ TLL b r)
      show TLL ok _
      exact ⟨b :: D, r', rfl, hD, hr⟩
    · -- L, true
      obtain ⟨hok, r, rfl, hr⟩ := (ih : ok = true ∧ ∃ r, w = false :: r ∧ TLB r)
      show TLL ok _
      exact ⟨[], r, rfl, hok, hr⟩
    · -- L0, false
      show ∃ (b : Bool) (r : List Bool), false :: w = b :: r ∧ TLL b r
      exact ⟨false, w, rfl, ih⟩
    · -- L0, true
      show ∃ (b : Bool) (r : List Bool), true :: w = b :: r ∧ TLL b r
      exact ⟨true, w, rfl, ih⟩
    · -- L1, false
      cases ok
      · exact (ih : False).elim
      · show true = true ∧ ∃ r, false :: w = false :: r ∧ TLB r
        exact ⟨rfl, w, rfl, ih⟩
    · -- L1, true
      exact (ih : False).elim
    · -- Dead, false
      exact (ih : False).elim
    · -- Dead, true
      exact (ih : False).elim

/-! #### Correctness -/

theorem lit_eq (τ : ℕ → Bool) (l : PvsNP.Literal) : litVal τ (trl l) = PvsNP.evalLiteral τ l := by
  obtain ⟨s, i⟩ := l
  cases s <;> simp [litVal, trl, PvsNP.evalLiteral]

theorem tr_sat (F : PvsNP.CNF) : PvsNP.Satisfiable F ↔ SatCNF (trF F) := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨τ, ?_⟩
    intro c hc
    unfold trF at hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    rw [PvsNP.evalCNF, List.all_eq_true] at hτ
    have h0 := hτ c0 hc0
    rw [PvsNP.evalClause, List.any_eq_true] at h0
    obtain ⟨l, hl, hv⟩ := h0
    exact ⟨trl l, List.mem_map_of_mem hl, by rw [lit_eq]; exact hv⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    rw [PvsNP.evalCNF, List.all_eq_true]
    intro c hc
    rw [PvsNP.evalClause, List.any_eq_true]
    have hm : c.map trl ∈ trF F := List.mem_map_of_mem (f := fun c => c.map trl) hc
    obtain ⟨l', hl', hv⟩ := hσ (c.map trl) hm
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    exact ⟨l, hl, by rw [← lit_eq]; exact hv⟩

/-- The input is in `PvsNP.SAT` exactly when its translation is in `SatLang`. -/
theorem trans_spec (w : List Bool) : w ∈ PvsNP.SAT ↔ cnfTrans w ∈ SatLang := by
  constructor
  · rintro ⟨F, rfl, hsat⟩
    obtain ⟨h1, h2⟩ := formula_run F
    refine ⟨trF F, ?_, (tr_sat F).1 hsat⟩
    show (bif decide (tfin TS.A (PvsNP.encodeCNF F) = TS.A) then tout TS.A (PvsNP.encodeCNF F)
      else [false]) = formulaBits (trF F)
    rw [h1, h2]
    all_goals rfl
  · rintro ⟨φ, hφ, hsat⟩
    by_cases h : tfin TS.A w = TS.A
    · obtain ⟨F, rfl⟩ := (lang_of_run w TS.A h : TLA w)
      obtain ⟨_, h2⟩ := formula_run F
      have ht : cnfTrans (PvsNP.encodeCNF F) = formulaBits (trF F) := by
        show (bif decide (tfin TS.A (PvsNP.encodeCNF F) = TS.A) then tout TS.A (PvsNP.encodeCNF F)
          else [false]) = formulaBits (trF F)
        rw [h, h2]
        all_goals rfl
      rw [ht] at hφ
      have he := Dfa.formulaBits_inj _ _ hφ
      refine ⟨F, rfl, (tr_sat F).2 ?_⟩
      rw [he]
      exact hsat
    · have ht : cnfTrans w = [false] := by
        show (bif decide (tfin TS.A w = TS.A) then tout TS.A w else [false]) = [false]
        rw [decide_eq_false h]
        all_goals rfl
      rw [ht] at hφ
      have h0 : ([false] : List Bool) = formulaBits [[]] := rfl
      rw [h0] at hφ
      have he := Dfa.formulaBits_inj _ _ hφ
      subst he
      obtain ⟨σ, hσ⟩ := hsat
      obtain ⟨l, hl, _⟩ := hσ [] (by simp)
      simp at hl

/-! #### The machine -/

/-- Stacks: input, outputs (two options per input bit), output. -/
inductive SK
  | I | X | O
  deriving DecidableEq

instance : Fintype SK :=
  Fintype.ofList [SK.I, SK.X, SK.O] (fun x => by cases x <;> simp)

/-- Labels. -/
inductive Lb
  | scan | flush | clear
  deriving DecidableEq

instance : Fintype Lb :=
  Fintype.ofList [Lb.scan, Lb.flush, Lb.clear] (fun x => by cases x <;> simp)

/-- Stack alphabets. -/
abbrev ΓT : SK → Type
  | .X => Option Bool
  | _ => Bool

/-- Internal state: the automaton state and the last symbol popped. -/
abbrev Var := TS × Option (Option Bool)

/-- The initial internal state. -/
def initV : Var := (TS.A, none)

/-- The program. -/
def program : Lb → TM2.Stmt ΓT Lb Var
  | .scan => .pop SK.I (fun v o => (v.1, o.map some)) <|
      .branch (fun v => v.2.isSome)
        (.push SK.X (fun v => (tstep v.1 ((v.2.getD none).getD false)).2.1) <|
          .push SK.X (fun v => (tstep v.1 ((v.2.getD none).getD false)).2.2) <|
          .load (fun v => ((tstep v.1 ((v.2.getD none).getD false)).1, v.2)) <|
          .goto (fun _ => .scan))
        (.goto (fun v => bif decide (v.1 = TS.A) then .flush else .clear))
  | .flush => .pop SK.X (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.branch (fun v => (v.2.getD none).isSome)
          (.push SK.O (fun v => (v.2.getD none).getD false) <| .goto (fun _ => .flush))
          (.goto (fun _ => .flush)))
        (.load (fun _ => initV) .halt)
  | .clear => .pop SK.X (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome) (.goto (fun _ => .clear))
        (.push SK.O (fun _ => false) <| .load (fun _ => initV) .halt)

/-- The machine. -/
abbrev machine : FinTM2 where
  K := SK
  k₀ := SK.I
  k₁ := SK.O
  Γ := ΓT
  Λ := Lb
  main := Lb.scan
  σ := Var
  initialState := initV
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := program

/-- Configurations. -/
abbrev CfgL : Type := TM2.Cfg ΓT Lb Var

/-- One step. -/
abbrev advance : Option CfgL → Option CfgL := fun s => s.bind machine.step

/-- The stacks. -/
def stk (I : List Bool) (X : List (Option Bool)) (O : List Bool) : ∀ k, List (ΓT k)
  | .I => I | .X => X | .O => O

/-- A configuration. -/
def cfg (l : Option Lb) (v : Var) (I : List Bool) (X : List (Option Bool)) (O : List Bool) :
    CfgL :=
  ⟨l, v, stk I X O⟩

theorem cfg_eq {l : Option Lb} {v : Var} {t : ∀ k, List (ΓT k)} {I : List Bool}
    {X : List (Option Bool)} {O : List Bool}
    (h : t = stk I X O) : (⟨l, v, t⟩ : CfgL) = cfg l v I X O := by
  subst h
  rfl

theorem iter_step {α : Type*} {f : α → α} {x y z : α} {n : ℕ} (h₁ : f x = y) (h₂ : f^[n] y = z) :
    f^[n + 1] x = z := by
  rw [Function.iterate_succ_apply, h₁, h₂]

theorem iter_trans {α : Type*} {f : α → α} {a b : ℕ} {x y z : α} (h₁ : f^[a] x = y)
    (h₂ : f^[b] y = z) : f^[b + a] x = z := by
  rw [Function.iterate_add_apply, h₁, h₂]

theorem scan_cons (q : TS) (o : Option (Option Bool)) (b : Bool) (I : List Bool)
    (X : List (Option Bool)) (O : List Bool) :
    advance (some (cfg (some .scan) (q, o) (b :: I) X O)) =
      some (cfg (some .scan) ((tstep q b).1, some (some b)) I
        ((tstep q b).2.2 :: (tstep q b).2.1 :: X) O) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem scan_nil (q : TS) (o : Option (Option Bool)) (X : List (Option Bool)) (O : List Bool) :
    advance (some (cfg (some .scan) (q, o) [] X O)) =
      some (cfg (some (bif decide (q = TS.A) then Lb.flush else Lb.clear)) (q, none) [] X O) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem flush_some (v : Var) (b : Bool) (X : List (Option Bool)) (O : List Bool) :
    advance (some (cfg (some .flush) v [] (some b :: X) O)) =
      some (cfg (some .flush) (v.1, some (some b)) [] X (b :: O)) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem flush_none (v : Var) (X : List (Option Bool)) (O : List Bool) :
    advance (some (cfg (some .flush) v [] (none :: X) O)) =
      some (cfg (some .flush) (v.1, some none) [] X O) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem flush_nil (v : Var) (O : List Bool) :
    advance (some (cfg (some .flush) v [] [] O)) = some (cfg none initV [] [] O) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem clear_cons (v : Var) (x : Option Bool) (X : List (Option Bool)) (O : List Bool) :
    advance (some (cfg (some .clear) v [] (x :: X) O)) =
      some (cfg (some .clear) (v.1, some x) [] X O) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem clear_nil (v : Var) (O : List Bool) :
    advance (some (cfg (some .clear) v [] [] O)) = some (cfg none initV [] [] (false :: O)) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl

theorem scan_run (O : List Bool) : ∀ (w : List Bool) (q : TS) (o : Option (Option Bool))
    (X : List (Option Bool)),
    advance^[w.length + 1] (some (cfg (some .scan) (q, o) w X O)) =
      some (cfg (some (bif decide (tfin q w = TS.A) then Lb.flush else Lb.clear)) (tfin q w, none)
        [] ((temit q w).reverse ++ X) O)
  | [], q, o, X => iter_step (scan_nil q o X O) rfl
  | b :: w, q, o, X => by
    rw [show (temit q (b :: w)).reverse ++ X =
        (temit (tstep q b).1 w).reverse ++ ((tstep q b).2.2 :: (tstep q b).2.1 :: X) by
      show ((tstep q b).2.1 :: (tstep q b).2.2 :: temit (tstep q b).1 w).reverse ++ X = _
      simp [List.reverse_cons, List.append_assoc]]
    exact iter_step (scan_cons q o b w X O)
      (scan_run O w (tstep q b).1 (some (some b)) ((tstep q b).2.2 :: (tstep q b).2.1 :: X))

theorem flush_run : ∀ (X : List (Option Bool)) (v : Var) (O : List Bool),
    advance^[X.length + 1] (some (cfg (some .flush) v [] X O)) =
      some (cfg none initV [] [] ((X.filterMap id).reverse ++ O))
  | [], v, O => iter_step (flush_nil v O) rfl
  | none :: X, v, O => iter_step (flush_none v X O) (flush_run X (v.1, some none) O)
  | some b :: X, v, O => by
    rw [show ((some b :: X).filterMap id).reverse ++ O = (X.filterMap id).reverse ++ (b :: O) by
      simp]
    exact iter_step (flush_some v b X O) (flush_run X (v.1, some (some b)) (b :: O))

theorem clear_run : ∀ (X : List (Option Bool)) (v : Var) (O : List Bool),
    advance^[X.length + 1] (some (cfg (some .clear) v [] X O)) =
      some (cfg none initV [] [] (false :: O))
  | [], v, O => iter_step (clear_nil v O) rfl
  | x :: X, v, O => iter_step (clear_cons v x X O) (clear_run X (v.1, some x) O)

/-- The run of the machine on `w`, with `3|w| + 2` steps. -/
theorem run_all (w : List Bool) :
    advance^[(2 * w.length + 1) + (w.length + 1)] (some (cfg (some .scan) initV w [] [])) =
      some (cfg none initV [] [] (cnfTrans w)) := by
  have h1 := scan_run [] w TS.A none []
  simp only [List.append_nil] at h1
  cases hb : decide (tfin TS.A w = TS.A) with
  | true =>
    rw [hb] at h1
    have h2 := flush_run (temit TS.A w).reverse (tfin TS.A w, none) []
    rw [List.length_reverse, temit_len, List.filterMap_reverse, List.reverse_reverse,
      List.append_nil] at h2
    have hc : cnfTrans w = tout TS.A w := by
      show (bif decide (tfin TS.A w = TS.A) then tout TS.A w else [false]) = _
      rw [hb]
      all_goals rfl
    rw [hc]
    exact iter_trans h1 h2
  | false =>
    rw [hb] at h1
    have h2 := clear_run (temit TS.A w).reverse (tfin TS.A w, none) []
    rw [List.length_reverse, temit_len] at h2
    have hc : cnfTrans w = [false] := by
      show (bif decide (tfin TS.A w = TS.A) then tout TS.A w else [false]) = _
      rw [hb]
      all_goals rfl
    rw [hc]
    exact iter_trans h1 h2

/-- The machine computes `cnfTrans` in polynomial time. -/
theorem computable : PolyTimeComputable cnfTrans := by
  refine ⟨{ tm := machine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := 3 * Polynomial.X + 2, outputsFun := ?_ }⟩
  intro w
  have hi : initList machine w = cfg (some .scan) initV w [] [] := by
    apply cfg_eq; funext k; cases k <;> rfl
  have ho : haltList machine (cnfTrans w) = cfg none initV [] [] (cnfTrans w) := by
    apply cfg_eq; funext k; cases k <;> rfl
  refine ⟨⟨(2 * w.length + 1) + (w.length + 1), ?_⟩, ?_⟩
  · change advance^[_] (some (initList machine (w.map id))) =
      some (haltList machine ((cnfTrans w).map id))
    rw [List.map_id, List.map_id, hi, ho]
    exact run_all w
  · simp [bitStringEncoding]
    all_goals omega

end PNPMission.Link.CLTrans
