import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Definitions.Def_PvsNP
import Definitions.Def_PvsNPFrontier
import Definitions.Def_KMedianThreshold
import Theorems.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.Thm_PvsNP_finite_work_realization
import Theorems.Thm_PvsNP_finite_binary_verifiers_reduce_to_sat

/-
Proof of `PNPMission.cook_levin_hardness` from the proved platform theorems
`PvsNP.finite_work_realization` and `PvsNP.finite_binary_verifiers_reduce_to_sat`. The two
machines that link the definitions (`CLConv`, `CLTrans`) and the assembly (`CLHard`) are inlined
from `prove2me/mission_goal/Theorems/Lemmas/`, with the formula automaton `SatDfa` they use.
-/

/-! ## Inlined from `Theorems/Lemmas/SatDfa.lean` -/

section

/-
The finite automaton recognizing the encodings of CNF formulas, used by `PNPMission.sat_in_np`.
Everything here is proved in Lean.
-/
open PNP.Gadget PNP.Semantics
open PNPMission

namespace PNPMission.Link.Dfa

/-! ### Well-formed formula encodings

The image of `formulaBits` is recognized by a finite automaton (`accepts_iff`), and
`formulaBits` is injective (`formulaBits_inj`). -/

/-- States of the automaton for the image of `formulaBits`. -/
inductive St
  | A | B | N0 | D | Nb | SG | Dead
  deriving DecidableEq

instance : Fintype St :=
  Fintype.ofList [St.A, St.B, St.N0, St.D, St.Nb, St.SG, St.Dead] (fun x => by cases x <;> simp)

/-- Transition function: `A` is between clauses, `B` is inside a clause after a literal, `N0`
and `Nb` read a variable number (after a digit `1`, resp. `0`), `D` expects a digit, `SG` expects
a sign. -/
def dfaStep : St → Bool → St
  | .A, true => .N0
  | .A, false => .A
  | .B, true => .N0
  | .B, false => .A
  | .N0, true => .D
  | .N0, false => .SG
  | .D, true => .N0
  | .D, false => .Nb
  | .Nb, true => .D
  | .Nb, false => .Dead
  | .SG, _ => .B
  | .Dead, _ => .Dead

/-- Run of the automaton. -/
def dfaRun : St → List Bool → St
  | q, [] => q
  | q, b :: s => dfaRun (dfaStep q b) s

theorem run_cons (q : St) (b : Bool) (s : List Bool) :
    dfaRun q (b :: s) = dfaRun (dfaStep q b) s := rfl

theorem dfaStep_SG (b : Bool) : dfaStep St.SG b = St.B := by
  cases b <;> rfl

/-! #### Encodings of digit lists -/

/-- The binary digits of a number, each written as `true, d`. -/
def digitPairs (ds : List ℕ) : List Bool := ds.flatMap (fun d => [true, decide (d = 1)])

theorem digitPairs_nil : digitPairs [] = [] := rfl

theorem digitPairs_cons (d : ℕ) (ds : List ℕ) :
    digitPairs (d :: ds) = true :: decide (d = 1) :: digitPairs ds := by
  simp [digitPairs]

/-- `lastOk b ds`: the last digit of `ds` is `1`, or `ds = []` and `b = true`. -/
def lastOk : Bool → List ℕ → Bool
  | b, [] => b
  | _, d :: r => lastOk (decide (d = 1)) r

theorem lastOk_digits (n : ℕ) :
    ∀ b : Bool, (n ≠ 0 ∨ b = true) → lastOk b (Nat.digits 2 n) = true := by
  induction' n using Nat.strong_induction_on with n ih
  intro b hb
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    rcases hb with hb | hb
    · exact absurd rfl hb
    · rw [Nat.digits_zero]
      exact hb
  · rw [Nat.digits_def' (by norm_num : 1 < 2) h]
    show lastOk (decide (n % 2 = 1)) (Nat.digits 2 (n / 2)) = true
    apply ih (n / 2) (by omega)
    by_cases h2 : n / 2 = 0
    · right
      simp only [decide_eq_true_eq]
      omega
    · left
      exact h2

theorem lastOk_getLast (ds : List ℕ) :
    ∀ (b : Bool) (hne : ds ≠ []), lastOk b ds = true → ds.getLast hne = 1 := by
  induction ds with
  | nil => intro b hne; exact absurd rfl hne
  | cons d r ih =>
    intro b _ h
    cases r with
    | nil => exact of_decide_eq_true h
    | cons e r' =>
      rw [List.getLast_cons_cons]
      exact ih (decide (d = 1)) (List.cons_ne_nil e r') h

theorem digits_of_lastOk {ds : List ℕ} (hds : ∀ d ∈ ds, d < 2) (h : lastOk true ds = true) :
    Nat.digits 2 (Nat.ofDigits 2 ds) = ds :=
  Nat.digits_ofDigits 2 (by norm_num) ds hds
    (fun hne => by rw [lastOk_getLast ds true hne h]; norm_num)

/-! #### Splitting the encodings -/

theorem natBits_append (n : ℕ) (t : List Bool) :
    natBits n ++ t = digitPairs (Nat.digits 2 n) ++ false :: t := by
  simp [natBits, digitPairs]

theorem litBits_append (l : ℕ × Bool) (t : List Bool) :
    litBits l ++ t = true :: (natBits l.1 ++ l.2 :: t) := by
  simp [litBits]

theorem clauseBits_append (c : List (ℕ × Bool)) (t : List Bool) :
    clauseBits c ++ t = c.flatMap litBits ++ false :: t := by
  simp [clauseBits]

theorem formulaBits_nil : formulaBits [] = [] := rfl

theorem formulaBits_cons (c : List (ℕ × Bool)) (φ : List (List (ℕ × Bool))) :
    formulaBits (c :: φ) = clauseBits c ++ formulaBits φ := by
  simp [formulaBits]

theorem lit_of_nat {ds : List ℕ} (hds : ∀ d ∈ ds, d < 2) (hlast : lastOk true ds = true)
    (sb : Bool) (rest : List Bool) :
    true :: (digitPairs ds ++ false :: sb :: rest) = litBits (Nat.ofDigits 2 ds, sb) ++ rest := by
  simp only [litBits_append]
  rw [natBits_append, digits_of_lastOk hds hlast]

/-! #### Every encoded formula is accepted -/

theorem run_pairs (ds : List ℕ) :
    ∀ (q : St) (t : List Bool), (q = St.N0 ∨ q = St.Nb) →
      lastOk (decide (q = St.N0)) ds = true → dfaRun q (digitPairs ds ++ t) = dfaRun St.N0 t := by
  induction ds with
  | nil =>
    intro q t _ h
    have hq0 : q = St.N0 := of_decide_eq_true h
    subst hq0
    rfl
  | cons d ds ih =>
    intro q t hq h
    have h' : lastOk (decide (d = 1)) ds = true := h
    have hstep : dfaRun q (digitPairs (d :: ds) ++ t) =
        dfaRun (dfaStep St.D (decide (d = 1))) (digitPairs ds ++ t) := by
      rw [digitPairs_cons, List.cons_append, List.cons_append, run_cons, run_cons]
      rcases hq with rfl | rfl <;> rfl
    rw [hstep]
    cases hd : decide (d = 1) with
    | false =>
      rw [hd] at h'
      exact ih St.Nb t (Or.inr rfl) (by simpa using h')
    | true =>
      rw [hd] at h'
      exact ih St.N0 t (Or.inl rfl) (by simpa using h')

theorem run_natBits (n : ℕ) (t : List Bool) :
    dfaRun St.N0 (natBits n ++ t) = dfaRun St.SG t := by
  have h := run_pairs (Nat.digits 2 n) St.N0 (false :: t) (Or.inl rfl)
    (by simpa using lastOk_digits n true (Or.inr rfl))
  rw [natBits_append]
  exact h.trans rfl

theorem run_lit (l : ℕ × Bool) (t : List Bool) (q : St) (hq : q = St.A ∨ q = St.B) :
    dfaRun q (litBits l ++ t) = dfaRun St.B t := by
  have hq' : dfaStep q true = St.N0 := by
    rcases hq with rfl | rfl <;> rfl
  rw [litBits_append, run_cons, hq', run_natBits, run_cons, dfaStep_SG]

theorem run_lits (ls : List (ℕ × Bool)) :
    ∀ (q : St) (t : List Bool), (q = St.A ∨ q = St.B) →
      ∃ q', (q' = St.A ∨ q' = St.B) ∧ dfaRun q (ls.flatMap litBits ++ t) = dfaRun q' t := by
  induction ls with
  | nil => intro q t hq; exact ⟨q, hq, rfl⟩
  | cons l ls ih =>
    intro q t hq
    obtain ⟨q', hq', h⟩ := ih St.B t (Or.inr rfl)
    refine ⟨q', hq', ?_⟩
    rw [List.flatMap_cons, List.append_assoc, run_lit l _ q hq, h]

theorem run_clause (c : List (ℕ × Bool)) (t : List Bool) (q : St) (hq : q = St.A ∨ q = St.B) :
    dfaRun q (clauseBits c ++ t) = dfaRun St.A t := by
  obtain ⟨q', hq', h⟩ := run_lits c q (false :: t) hq
  rw [clauseBits_append, h, run_cons]
  rcases hq' with rfl | rfl <;> rfl

theorem run_formula (φ : List (List (ℕ × Bool))) (t : List Bool) :
    dfaRun St.A (formulaBits φ ++ t) = dfaRun St.A t := by
  induction φ with
  | nil => rfl
  | cons c φ ih => rw [formulaBits_cons, List.append_assoc, run_clause c _ St.A (Or.inl rfl), ih]

theorem run_formulaBits (φ : List (List (ℕ × Bool))) : dfaRun St.A (formulaBits φ) = St.A := by
  have h := run_formula φ []
  rwa [List.append_nil] at h

/-! #### Every accepted string is an encoded formula -/

/-- Strings read from state `A`: encoded formulas. -/
abbrev LA (s : List Bool) : Prop := ∃ φ : List (List (ℕ × Bool)), s = formulaBits φ

/-- Strings read from state `B`: the rest of a clause, then a formula. -/
abbrev LB (s : List Bool) : Prop :=
  ∃ (ls : List (ℕ × Bool)) (φ : List (List (ℕ × Bool))),
    s = ls.flatMap litBits ++ false :: formulaBits φ

/-- Strings read from state `SG`: a sign, the rest of a clause, then a formula. -/
abbrev LSG (s : List Bool) : Prop :=
  ∃ (b : Bool) (ls : List (ℕ × Bool)) (φ : List (List (ℕ × Bool))),
    s = b :: (ls.flatMap litBits ++ false :: formulaBits φ)

/-- Strings read while reading a variable number, with `lastOk b` on the remaining digits. -/
abbrev NatLang (b : Bool) (s : List Bool) : Prop :=
  ∃ ds : List ℕ, (∀ d ∈ ds, d < 2) ∧ lastOk b ds = true ∧
    ∃ (sb : Bool) (ls : List (ℕ × Bool)) (φ : List (List (ℕ × Bool))),
      s = digitPairs ds ++ false :: sb :: (ls.flatMap litBits ++ false :: formulaBits φ)

/-- Strings read from state `D`: a digit, then the rest of the number. -/
abbrev LD (s : List Bool) : Prop := ∃ (d : Bool) (r : List Bool), s = d :: r ∧ NatLang d r

/-- The strings accepted from each state. -/
def StLang : St → List Bool → Prop
  | .A, s => LA s
  | .B, s => LB s
  | .SG, s => LSG s
  | .N0, s => NatLang true s
  | .Nb, s => NatLang false s
  | .D, s => LD s
  | .Dead, _ => False

theorem natLang_step (b d : Bool) {ds : List ℕ} (hds : ∀ x ∈ ds, x < 2)
    (hlast : lastOk d ds = true) (sb : Bool) (ls : List (ℕ × Bool))
    (φ : List (List (ℕ × Bool))) :
    NatLang b (true :: d :: (digitPairs ds ++ false :: sb ::
      (ls.flatMap litBits ++ false :: formulaBits φ))) := by
  cases d with
  | false =>
    refine ⟨0 :: ds, ?_, ?_, sb, ls, φ, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · norm_num
      · exact hds x hx'
    · simpa [lastOk] using hlast
    · simp [digitPairs_cons]
  | true =>
    refine ⟨1 :: ds, ?_, ?_, sb, ls, φ, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · norm_num
      · exact hds x hx'
    · simpa [lastOk] using hlast
    · simp [digitPairs_cons]

theorem lang_of_run (s : List Bool) : ∀ q : St, dfaRun q s = St.A → StLang q s := by
  induction s with
  | nil =>
    intro q h
    have hq : q = St.A := h
    subst hq
    show LA []
    exact ⟨[], rfl⟩
  | cons b s ih =>
    intro q h
    have h' := ih (dfaStep q b) h
    cases q <;> cases b
    · -- A, false
      obtain ⟨φ, rfl⟩ := (h' : LA s)
      show LA _
      exact ⟨[] :: φ, (formulaBits_cons [] φ).symm⟩
    · -- A, true
      obtain ⟨ds, hds, hlast, sb, ls, φ, rfl⟩ := (h' : NatLang true s)
      show LA _
      refine ⟨((Nat.ofDigits 2 ds, sb) :: ls) :: φ, ?_⟩
      rw [lit_of_nat hds hlast, formulaBits_cons, clauseBits_append, List.flatMap_cons,
        List.append_assoc]
    · -- B, false
      obtain ⟨φ, rfl⟩ := (h' : LA s)
      show LB _
      exact ⟨[], φ, rfl⟩
    · -- B, true
      obtain ⟨ds, hds, hlast, sb, ls, φ, rfl⟩ := (h' : NatLang true s)
      show LB _
      refine ⟨(Nat.ofDigits 2 ds, sb) :: ls, φ, ?_⟩
      rw [lit_of_nat hds hlast, List.flatMap_cons, List.append_assoc]
    · -- N0, false
      obtain ⟨sb, ls, φ, rfl⟩ := (h' : LSG s)
      show NatLang true _
      exact ⟨[], by simp, rfl, sb, ls, φ, rfl⟩
    · -- N0, true
      obtain ⟨d, r, rfl, ds, hds, hlast, sb, ls, φ, rfl⟩ := (h' : LD s)
      show NatLang true _
      exact natLang_step true d hds hlast sb ls φ
    · -- D, false
      show LD _
      exact ⟨false, s, rfl, h'⟩
    · -- D, true
      show LD _
      exact ⟨true, s, rfl, h'⟩
    · -- Nb, false
      exact (h' : False).elim
    · -- Nb, true
      obtain ⟨d, r, rfl, ds, hds, hlast, sb, ls, φ, rfl⟩ := (h' : LD s)
      show NatLang false _
      exact natLang_step false d hds hlast sb ls φ
    · -- SG, false
      obtain ⟨ls, φ, rfl⟩ := (h' : LB s)
      show LSG _
      exact ⟨false, ls, φ, rfl⟩
    · -- SG, true
      obtain ⟨ls, φ, rfl⟩ := (h' : LB s)
      show LSG _
      exact ⟨true, ls, φ, rfl⟩
    · -- Dead, false
      exact (h' : False).elim
    · -- Dead, true
      exact (h' : False).elim

/-- The automaton accepts exactly the encodings of CNF formulas. -/
theorem accepts_iff (s : List Bool) : dfaRun St.A s = St.A ↔ ∃ φ, s = formulaBits φ := by
  constructor
  · intro h
    exact (lang_of_run s St.A h : LA s)
  · rintro ⟨φ, rfl⟩
    exact run_formulaBits φ

/-! #### The encoding is injective -/

theorem pairs_inj : ∀ (ds ds' : List ℕ), (∀ d ∈ ds, d < 2) → (∀ d ∈ ds', d < 2) →
    ∀ (t t' : List Bool), digitPairs ds ++ false :: t = digitPairs ds' ++ false :: t' →
      ds = ds' ∧ t = t'
  | [], [], _, _, t, t', h => ⟨rfl, by simpa [digitPairs_nil] using h⟩
  | [], d' :: ds', _, _, t, t', h => by simp [digitPairs_nil, digitPairs_cons] at h
  | d :: ds, [], _, _, t, t', h => by simp [digitPairs_nil, digitPairs_cons] at h
  | d :: ds, d' :: ds', hds, hds', t, t', h => by
    rw [digitPairs_cons, digitPairs_cons] at h
    simp only [List.cons_append] at h
    obtain ⟨h1, h2⟩ := List.cons.inj (List.cons.inj h).2
    have hd := hds d (by simp)
    have hd' := hds' d' (by simp)
    have e : d = d' := by
      by_cases a : d = 1 <;> by_cases a' : d' = 1 <;> simp [a, a'] at h1 <;> omega
    obtain ⟨e2, e3⟩ := pairs_inj ds ds' (fun x hx => hds x (by simp [hx]))
      (fun x hx => hds' x (by simp [hx])) t t' h2
    exact ⟨by rw [e, e2], e3⟩

theorem nat_prefix {n n' : ℕ} {t t' : List Bool} (h : natBits n ++ t = natBits n' ++ t') :
    n = n' ∧ t = t' := by
  rw [natBits_append, natBits_append] at h
  obtain ⟨hd, ht⟩ := pairs_inj (Nat.digits 2 n) (Nat.digits 2 n')
    (fun d hd => Nat.digits_lt_base (by norm_num) hd)
    (fun d hd => Nat.digits_lt_base (by norm_num) hd) t t' h
  refine ⟨?_, ht⟩
  have h2 := congrArg (Nat.ofDigits (2 : ℕ)) hd
  rwa [Nat.ofDigits_digits, Nat.ofDigits_digits] at h2

theorem lit_prefix {l l' : ℕ × Bool} {t t' : List Bool} (h : litBits l ++ t = litBits l' ++ t') :
    l = l' ∧ t = t' := by
  rw [litBits_append, litBits_append] at h
  obtain ⟨h1, h2⟩ := nat_prefix (List.cons.inj h).2
  obtain ⟨h3, h4⟩ := List.cons.inj h2
  exact ⟨Prod.ext h1 h3, h4⟩

theorem lits_prefix : ∀ (ls ls' : List (ℕ × Bool)) (t t' : List Bool),
    ls.flatMap litBits ++ false :: t = ls'.flatMap litBits ++ false :: t' → ls = ls' ∧ t = t'
  | [], [], t, t', h => ⟨rfl, by simpa using h⟩
  | [], l' :: ls', t, t', h => by simp [litBits_append] at h
  | l :: ls, [], t, t', h => by simp [litBits_append] at h
  | l :: ls, l' :: ls', t, t', h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨hl, hr⟩ := lit_prefix h
    obtain ⟨hls, ht⟩ := lits_prefix ls ls' t t' hr
    exact ⟨by rw [hl, hls], ht⟩

theorem clause_prefix {c c' : List (ℕ × Bool)} {t t' : List Bool}
    (h : clauseBits c ++ t = clauseBits c' ++ t') : c = c' ∧ t = t' := by
  rw [clauseBits_append, clauseBits_append] at h
  exact lits_prefix c c' t t' h

theorem formulaBits_inj : ∀ (φ φ' : List (List (ℕ × Bool))), formulaBits φ = formulaBits φ' → φ = φ'
  | [], [], _ => rfl
  | [], c' :: φ', h => by
    rw [formulaBits_nil, formulaBits_cons, clauseBits_append] at h
    simp at h
  | c :: φ, [], h => by
    rw [formulaBits_nil, formulaBits_cons, clauseBits_append] at h
    simp at h
  | c :: φ, c' :: φ', h => by
    rw [formulaBits_cons, formulaBits_cons] at h
    obtain ⟨hc, hr⟩ := clause_prefix h
    rw [hc, formulaBits_inj φ φ' hr]

theorem dfaRun_append (a b : List Bool) : ∀ q : St, dfaRun q (a ++ b) = dfaRun (dfaRun q a) b := by
  induction a with
  | nil => intro q; rfl
  | cons x a ih => intro q; exact ih (dfaStep q x)

end PNPMission.Link.Dfa

end

/-! ## Inlined from `Theorems/Lemmas/CLTrans.lean` -/

section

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

end

/-! ## Inlined from `Theorems/Lemmas/CLConv.lean` -/

section

/-
Part of `PNPMission.cook_levin_hardness`, proved in Lean: a polynomial-time machine that reads a
pair `(x, w)` in the encoding of the published definitions `KMedianThreshold`
(`encodeNat |x| ++ x ++ w`, where `encodeNat n` is `|bits n|` ones, a zero and the binary digits of
`n`, least significant first) and writes `pairBits x w`.

The machine counts the ones, moves the binary digits of `n = |x|` to a stack, computes `n` in unary
by Horner's rule (doubling a unary counter for each digit, most significant first), then reads
`|x|` bits of the input, writing `true, b` for each, then `false`, then the rest `w`
(`computable`). The running time is at most `6N + 7` on an input of length `N`.
-/
open PNP.Gadget PNP.Semantics
open PNPMission

namespace PNPMission.Link.CLConv

open Turing

/-! #### Horner's rule on binary digits -/

/-- Horner's rule from the most significant digit: the value of `a` followed by the digits `L`. -/
def hrn : ℕ → List Bool → ℕ
  | a, [] => a
  | a, c :: L => hrn (2 * a + c.toNat) L

/-- The value of a list of binary digits, least significant first. -/
def bval : List Bool → ℕ
  | [] => 0
  | c :: L => c.toNat + 2 * bval L

theorem hrn_snoc : ∀ (L : List Bool) (a : ℕ) (c : Bool), hrn a (L ++ [c]) = 2 * hrn a L + c.toNat
  | [], _, _ => rfl
  | d :: L, a, c => hrn_snoc L (2 * a + d.toNat) c

theorem hrn_rev : ∀ (L : List Bool) (a : ℕ), hrn a L.reverse = 2 ^ L.length * a + bval L
  | [], a => by simp [hrn, bval]
  | c :: L, a => by
    rw [List.reverse_cons, hrn_snoc, hrn_rev L a]
    simp only [bval, List.length_cons, pow_succ]
    ring

theorem bval_eq : ∀ l : List Bool, bval l = Nat.ofDigits 2 (l.map (fun b => cond b (1 : ℕ) 0))
  | [] => rfl
  | c :: l => by
    rw [List.map_cons, Nat.ofDigits_cons, ← bval_eq l]
    cases c <;> simp [bval]

theorem bval_bits (n : ℕ) : bval (Nat.bits n) = n := by
  rw [bval_eq, ← Nat.digits_two_eq_bits, Nat.ofDigits_digits]

/-- A bit `b` of `x` in `pairBits`: `true, b`. -/
def pt2 (b : Bool) : List Bool := [true, b]

theorem flat_len : ∀ x : List Bool, (x.flatMap pt2).length = 2 * x.length
  | [] => rfl
  | b :: x => by
    rw [List.flatMap_cons, List.length_append, flat_len x]
    show 2 + 2 * x.length = 2 * (x.length + 1)
    omega

/-! #### The machine -/

/-- Stacks: input, unary counter, digits, unary value, scratch, reversed output, output. -/
inductive SK
  | I | K | B | N | T | O | R
  deriving DecidableEq

instance : Fintype SK :=
  Fintype.ofList [SK.I, SK.K, SK.B, SK.N, SK.T, SK.O, SK.R] (fun x => by cases x <;> simp)

/-- Labels. -/
inductive Lbl
  | U | Bt | H | D | M | Xs | W | F
  deriving DecidableEq

instance : Fintype Lbl :=
  Fintype.ofList [Lbl.U, Lbl.Bt, Lbl.H, Lbl.D, Lbl.M, Lbl.Xs, Lbl.W, Lbl.F]
    (fun x => by cases x <;> simp)

/-- All stacks hold bits. -/
abbrev ΓL : SK → Type := fun _ => Bool

/-- Internal state: the last bit popped and the current digit. -/
abbrev Var := Option Bool × Bool

/-- The initial internal state. -/
def initV : Var := (none, false)

/-- The program. -/
def program : Lbl → TM2.Stmt ΓL Lbl Var
  | .U => .pop SK.I (fun v o => (o, v.2)) <|
      .branch (fun v => v.1 == some true)
        (.push SK.K (fun _ => true) <| .goto (fun _ => .U))
        (.goto (fun _ => .Bt))
  | .Bt => .pop SK.K (fun v o => (o, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.pop SK.I (fun v o => (o, v.2)) <| .push SK.B (fun v => v.1.getD false) <|
          .goto (fun _ => .Bt))
        (.goto (fun _ => .H))
  | .H => .pop SK.B (fun _ o => (o, o.getD false)) <|
      .branch (fun v => v.1.isSome) (.goto (fun _ => .D)) (.goto (fun _ => .Xs))
  | .D => .pop SK.N (fun v o => (o, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.push SK.T (fun _ => true) <| .push SK.T (fun _ => true) <| .goto (fun _ => .D))
        (.goto (fun _ => .M))
  | .M => .pop SK.T (fun v o => (o, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.push SK.N (fun _ => true) <| .goto (fun _ => .M))
        (.branch (fun v => v.2) (.push SK.N (fun _ => true) <| .goto (fun _ => .H))
          (.goto (fun _ => .H)))
  | .Xs => .pop SK.N (fun v o => (o, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.pop SK.I (fun v o => (o, v.2)) <| .push SK.O (fun _ => true) <|
          .push SK.O (fun v => v.1.getD false) <| .goto (fun _ => .Xs))
        (.push SK.O (fun _ => false) <| .goto (fun _ => .W))
  | .W => .pop SK.I (fun v o => (o, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.push SK.O (fun v => v.1.getD false) <| .goto (fun _ => .W))
        (.goto (fun _ => .F))
  | .F => .pop SK.O (fun v o => (o, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.push SK.R (fun v => v.1.getD false) <| .goto (fun _ => .F))
        (.load (fun _ => initV) .halt)

/-- The machine. -/
abbrev machine : FinTM2 where
  K := SK
  k₀ := SK.I
  k₁ := SK.R
  Γ := ΓL
  Λ := Lbl
  main := Lbl.U
  σ := Var
  initialState := initV
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := program

/-- Configurations. -/
abbrev CfgL : Type := TM2.Cfg ΓL Lbl Var

/-- One step. -/
abbrev advance : Option CfgL → Option CfgL := fun s => s.bind machine.step

/-- The stacks from seven lists. -/
def stk (I K B N T O R : List Bool) : ∀ k, List (ΓL k)
  | .I => I | .K => K | .B => B | .N => N | .T => T | .O => O | .R => R

/-- A configuration. -/
def cfg (l : Option Lbl) (v : Var) (I K B N T O R : List Bool) : CfgL :=
  ⟨l, v, stk I K B N T O R⟩

theorem cfg_eq {l : Option Lbl} {v : Var} {t : ∀ k, List (ΓL k)} {I K B N T O R : List Bool}
    (h : t = stk I K B N T O R) : (⟨l, v, t⟩ : CfgL) = cfg l v I K B N T O R := by
  subst h
  rfl

theorem iter_step {α : Type*} {f : α → α} {x y z : α} {n : ℕ} (h₁ : f x = y) (h₂ : f^[n] y = z) :
    f^[n + 1] x = z := by
  rw [Function.iterate_succ_apply, h₁, h₂]

theorem iter_trans {α : Type*} {f : α → α} {a b : ℕ} {x y z : α} (h₁ : f^[a] x = y)
    (h₂ : f^[b] y = z) : f^[b + a] x = z := by
  rw [Function.iterate_add_apply, h₁, h₂]

/-! #### Single steps -/

section Steps
variable (I K B N T O R : List Bool) (v : Var) (c : Bool)

theorem U_true : advance (some (cfg (some .U) v (true :: I) K B N T O R)) =
    some (cfg (some .U) (some true, v.2) I (true :: K) B N T O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem U_false : advance (some (cfg (some .U) v (false :: I) K B N T O R)) =
    some (cfg (some .Bt) (some false, v.2) I K B N T O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Bt_cons : advance (some (cfg (some .Bt) v (c :: I) (true :: K) B N T O R)) =
    some (cfg (some .Bt) (some c, v.2) I K (c :: B) N T O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Bt_nil : advance (some (cfg (some .Bt) v I [] B N T O R)) =
    some (cfg (some .H) (none, v.2) I [] B N T O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem H_cons : advance (some (cfg (some .H) v I K (c :: B) N T O R)) =
    some (cfg (some .D) (some c, c) I K B N T O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem H_nil : advance (some (cfg (some .H) v I K [] N T O R)) =
    some (cfg (some .Xs) (none, false) I K [] N T O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem D_cons : advance (some (cfg (some .D) v I K B (true :: N) T O R)) =
    some (cfg (some .D) (some true, v.2) I K B N (true :: true :: T) O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem D_nil : advance (some (cfg (some .D) v I K B [] T O R)) =
    some (cfg (some .M) (none, v.2) I K B [] T O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem M_cons : advance (some (cfg (some .M) v I K B N (true :: T) O R)) =
    some (cfg (some .M) (some true, v.2) I K B (true :: N) T O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem M_nil_true (o : Option Bool) :
    advance (some (cfg (some .M) (o, true) I K B N [] O R)) =
      some (cfg (some .H) (none, true) I K B (true :: N) [] O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem M_nil_false (o : Option Bool) :
    advance (some (cfg (some .M) (o, false) I K B N [] O R)) =
      some (cfg (some .H) (none, false) I K B N [] O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Xs_cons : advance (some (cfg (some .Xs) v (c :: I) K B (true :: N) T O R)) =
    some (cfg (some .Xs) (some c, v.2) I K B N T (c :: true :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem Xs_nil : advance (some (cfg (some .Xs) v I K B [] T O R)) =
    some (cfg (some .W) (none, v.2) I K B [] T (false :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem W_cons : advance (some (cfg (some .W) v (c :: I) K B N T O R)) =
    some (cfg (some .W) (some c, v.2) I K B N T (c :: O) R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem W_nil : advance (some (cfg (some .W) v [] K B N T O R)) =
    some (cfg (some .F) (none, v.2) [] K B N T O R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F_cons : advance (some (cfg (some .F) v I K B N T (c :: O) R)) =
    some (cfg (some .F) (some c, v.2) I K B N T O (c :: R)) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl
theorem F_nil : advance (some (cfg (some .F) v I K B N T [] R)) =
    some (cfg none initV I K B N T [] R) := by
  apply congrArg some; apply cfg_eq; funext k; cases k <;> rfl

end Steps

/-! #### Runs -/

theorem U_run (B N T O R : List Bool) : ∀ (k j : ℕ) (rest : List Bool) (v : Var),
    advance^[k + 1] (some (cfg (some .U) v (List.replicate k true ++ false :: rest)
      (List.replicate j true) B N T O R)) =
      some (cfg (some .Bt) (some false, v.2) rest (List.replicate (k + j) true) B N T O R)
  | 0, j, rest, v => by
    rw [show (0 : ℕ) + j = j by omega]
    exact iter_step (U_false rest (List.replicate j true) B N T O R v) rfl
  | k + 1, j, rest, v => by
    rw [show k + 1 + j = k + (j + 1) by omega]
    exact iter_step (U_true (List.replicate k true ++ false :: rest) (List.replicate j true)
      B N T O R v) (U_run B N T O R k (j + 1) rest (some true, v.2))

theorem Bt_run (N T O R : List Bool) : ∀ (bs rest B : List Bool) (v : Var),
    advance^[bs.length + 1] (some (cfg (some .Bt) v (bs ++ rest) (List.replicate bs.length true)
      B N T O R)) =
      some (cfg (some .H) (none, v.2) rest [] (bs.reverse ++ B) N T O R)
  | [], rest, B, v => iter_step (Bt_nil rest B N T O R v) rfl
  | c :: bs, rest, B, v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (Bt_cons (bs ++ rest) (List.replicate bs.length true) B N T O R v c)
      (Bt_run N T O R bs rest (c :: B) (some c, v.2))

theorem D_run (I K B O R : List Bool) : ∀ (a t : ℕ) (v : Var),
    advance^[a + 1] (some (cfg (some .D) v I K B (List.replicate a true)
      (List.replicate t true) O R)) =
      some (cfg (some .M) (none, v.2) I K B [] (List.replicate (2 * a + t) true) O R)
  | 0, t, v => by
    rw [show 2 * 0 + t = t by omega]
    exact iter_step (D_nil I K B (List.replicate t true) O R v) rfl
  | a + 1, t, v => by
    rw [show 2 * (a + 1) + t = 2 * a + (t + 1 + 1) by omega]
    exact iter_step (D_cons I K B (List.replicate a true) (List.replicate t true) O R v)
      (D_run I K B O R a (t + 1 + 1) (some true, v.2))

theorem M_run (I K B O R : List Bool) : ∀ (t n : ℕ) (o : Option Bool) (c : Bool),
    advance^[t + 1] (some (cfg (some .M) (o, c) I K B (List.replicate n true)
      (List.replicate t true) O R)) =
      some (cfg (some .H) (none, c) I K B (List.replicate (t + n + c.toNat) true) [] O R)
  | 0, n, o, c => by
    cases c
    · rw [show 0 + n + false.toNat = n by simp]
      exact iter_step (M_nil_false I K B (List.replicate n true) O R o) rfl
    · rw [show 0 + n + true.toNat = n + 1 by simp]
      exact iter_step (M_nil_true I K B (List.replicate n true) O R o) rfl
  | t + 1, n, o, c => by
    rw [show t + 1 + n + c.toNat = t + (n + 1) + c.toNat by omega]
    exact iter_step (M_cons I K B (List.replicate n true) (List.replicate t true) O R (o, c))
      (M_run I K B O R t (n + 1) (some true) c)

theorem H_run (I K O R : List Bool) : ∀ (L : List Bool) (a : ℕ) (v : Var),
    ∃ m, m + 3 * a ≤ 3 * hrn a L + 3 * L.length + 1 ∧
      advance^[m] (some (cfg (some .H) v I K L (List.replicate a true) [] O R)) =
        some (cfg (some .Xs) (none, false) I K [] (List.replicate (hrn a L) true) [] O R)
  | [], a, v => ⟨0 + 1, by show 0 + 1 + 3 * a ≤ 3 * a + 3 * 0 + 1; omega, iter_step (H_nil I K (List.replicate a true) [] O R v) rfl⟩
  | c :: L, a, v => by
    obtain ⟨m, hm, h⟩ := H_run I K O R L (2 * a + c.toNat) (none, c)
    have h1 := H_cons I K L (List.replicate a true) [] O R v c
    have h2 := D_run I K L O R a 0 (some c, c)
    have h3 := M_run I K L O R (2 * a + 0) 0 none c
    rw [show 2 * a + 0 + 0 + c.toNat = 2 * a + c.toNat by omega] at h3
    refine ⟨_, ?_, iter_trans (iter_trans (iter_step h1 h2) h3) h⟩
    show _ ≤ 3 * hrn (2 * a + c.toNat) L + 3 * (L.length + 1) + 1
    omega

theorem Xs_run (K B T R : List Bool) : ∀ (xs rest O : List Bool) (v : Var),
    advance^[xs.length + 1] (some (cfg (some .Xs) v (xs ++ rest) K B
      (List.replicate xs.length true) T O R)) =
      some (cfg (some .W) (none, v.2) rest K B [] T (false :: ((xs.flatMap pt2).reverse ++ O)) R)
  | [], rest, O, v => iter_step (Xs_nil rest K B T O R v) rfl
  | c :: xs, rest, O, v => by
    rw [show ((c :: xs).flatMap pt2).reverse ++ O = (xs.flatMap pt2).reverse ++ (c :: true :: O) by
      simp [pt2]]
    exact iter_step (Xs_cons (xs ++ rest) K B (List.replicate xs.length true) T O R v c)
      (Xs_run K B T R xs rest (c :: true :: O) (some c, v.2))

theorem W_run (K B N T R : List Bool) : ∀ (ws O : List Bool) (v : Var),
    advance^[ws.length + 1] (some (cfg (some .W) v ws K B N T O R)) =
      some (cfg (some .F) (none, v.2) [] K B N T (ws.reverse ++ O) R)
  | [], O, v => iter_step (W_nil K B N T O R v) rfl
  | c :: ws, O, v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (W_cons ws K B N T O R v c) (W_run K B N T R ws (c :: O) (some c, v.2))

theorem F_run (I K B N T : List Bool) : ∀ (O R : List Bool) (v : Var),
    advance^[O.length + 1] (some (cfg (some .F) v I K B N T O R)) =
      some (cfg none initV I K B N T [] (O.reverse ++ R))
  | [], R, v => iter_step (F_nil I K B N T R v) rfl
  | c :: O, R, v => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_step (F_cons I K B N T O R v c) (F_run I K B N T O (c :: R) (some c, v.2))

/-! #### The whole run -/

/-- The input encoding of the pair `(x, w)`. -/
abbrev encP : List Bool × List Bool → List Bool := OAI.MetricKMedian.Complexity.encodePair

/-- The map computed by the machine. -/
def conv (a : List Bool × List Bool) : List Bool := pairBits a.1 a.2

theorem encP_eq (a : List Bool × List Bool) :
    encP a = List.replicate (Nat.bits a.1.length).length true ++
      false :: (Nat.bits a.1.length ++ (a.1 ++ a.2)) := by
  simp only [encP, OAI.MetricKMedian.Complexity.encodePair, OAI.MetricKMedian.encodeNat,
    List.append_assoc, List.singleton_append, List.cons_append]

theorem out_eq (x w : List Bool) :
    (w.reverse ++ false :: (x.flatMap pt2).reverse).reverse ++ [] = pairBits x w := by
  simp [pairBits, pt2]

theorem run_all (a : List Bool × List Bool) :
    ∃ N : ℕ, N ≤ 6 * (encP a).length + 7 ∧
      advance^[N] (some (cfg (some .U) initV (encP a) [] [] [] [] [] [])) =
        some (cfg none initV [] [] [] [] [] [] (conv a)) := by
  rw [encP_eq]
  have h1 := U_run [] [] [] [] [] (Nat.bits a.1.length).length 0
    (Nat.bits a.1.length ++ (a.1 ++ a.2)) initV
  rw [Nat.add_zero] at h1
  have h2 := Bt_run [] [] [] [] (Nat.bits a.1.length) (a.1 ++ a.2) [] (some false, initV.2)
  rw [List.append_nil] at h2
  obtain ⟨m, hm, h3⟩ := H_run (a.1 ++ a.2) [] [] [] (Nat.bits a.1.length).reverse 0
    (none, initV.2)
  have hv : hrn 0 (Nat.bits a.1.length).reverse = a.1.length := by
    rw [hrn_rev, bval_bits]
    simp
  rw [hv] at h3 hm
  have h4 := Xs_run [] [] [] [] a.1 a.2 [] (none, false)
  rw [List.append_nil] at h4
  have h5 := W_run [] [] [] [] [] a.2 (false :: (a.1.flatMap pt2).reverse) (none, false)
  have h6 := F_run [] [] [] [] [] (a.2.reverse ++ false :: (a.1.flatMap pt2).reverse) []
    (none, false)
  rw [out_eq] at h6
  refine ⟨_, ?_, iter_trans (iter_trans (iter_trans (iter_trans (iter_trans h1 h2) h3) h4) h5) h6⟩
  simp only [List.length_append, List.length_cons, List.length_reverse, List.length_replicate,
    flat_len] at hm ⊢
  omega

/-- The machine computes `pairBits x w` from the encoding of `(x, w)` in polynomial time. -/
theorem computable :
    Nonempty (TM2ComputableInPolyTime OAI.MetricKMedian.Complexity.encodePair
      bitStringEncoding conv) := by
  refine ⟨{ tm := machine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := 6 * Polynomial.X + 7, outputsFun := ?_ }⟩
  intro a
  have e := run_all a
  have hi : initList machine (encP a) = cfg (some .U) initV (encP a) [] [] [] [] [] [] := by
    apply cfg_eq; funext k; cases k <;> rfl
  have ho : haltList machine (conv a) = cfg none initV [] [] [] [] [] [] (conv a) := by
    apply cfg_eq; funext k; cases k <;> rfl
  refine ⟨⟨e.choose, ?_⟩, ?_⟩
  · change advance^[_] (some (initList machine ((encP a).map id))) =
      some (haltList machine ((conv a).map id))
    rw [List.map_id, List.map_id, hi, ho]
    exact e.choose_spec.2
  · refine le_trans e.choose_spec.1 (le_of_eq ?_)
    simp

end PNPMission.Link.CLConv

end

/-! ## Inlined from `Theorems/Lemmas/CLHard.lean` -/

section

/-
Proof of `PNPMission.cook_levin_hardness` from two theorems that are proved on Prove2Me:

* `PvsNP.finite_work_realization`: a polynomial-time machine with a finite output alphabet can be
  replaced by one whose stack alphabets are all finite;
* `PvsNP.finite_binary_verifiers_reduce_to_sat`: every language with a polynomial-time verifier
  (in the definitions `KMedianThreshold`, with a polynomial bound on the witness) reduces in
  polynomial time to `PvsNP.SAT`.

A language in NP of this mission has a verifier of that kind: the machine of `CLConv.lean` turns
the input encoding `encodeNat |x| ++ x ++ w` into `pairBits x w` (`np_to_oai`). The reduction to
`PvsNP.SAT` is followed by the translation `cnfTrans` of `CLTrans.lean` into `SatLang`.
-/
open PNP.Gadget PNP.Semantics
open PNPMission

namespace PNPMission.Link.CLHard

/-- A language in NP of this mission has a polynomial-time verifier in the sense of
`KMedianThreshold`, with the same polynomial bound on the witness. -/
theorem np_to_oai (L : Set (List Bool)) (hL : InNP L) :
    L ∈ OAI.MetricKMedian.Complexity.NP := by
  obtain ⟨V, p, ⟨g, hg, ⟨mg⟩⟩, hLV⟩ := hL
  obtain ⟨mc⟩ := CLConv.computable
  obtain ⟨mv⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime mc mg
  obtain ⟨M, hM⟩ := PvsNP.finite_work_realization mv
  refine ⟨g ∘ CLConv.conv, p, ⟨M, hM⟩, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨w, hw, hv⟩ := (hLV x).1 hx
    exact ⟨w, hw, (hg _).2 hv⟩
  · rintro ⟨w, hw, hv⟩
    exact (hLV x).2 ⟨w, hw, (hg _).1 hv⟩

/-- Every language in NP reduces in polynomial time to `SatLang`. -/
theorem cook_levin_hardness_proof : ∀ L : Set (List Bool), InNP L →
    ∃ f : List Bool → List Bool, PolyTimeComputable f ∧
      ∀ x : List Bool, x ∈ L ↔ f x ∈ SatLang := by
  intro L hL
  obtain ⟨f, ⟨mf⟩, hf⟩ := PvsNP.finite_binary_verifiers_reduce_to_sat L (np_to_oai L hL)
  obtain ⟨mt⟩ := CLTrans.computable
  refine ⟨CLTrans.cnfTrans ∘ f, Turing.TM2ComputableInPolyTime.comp_of_polytime mf mt, ?_⟩
  intro x
  exact (hf x).trans (CLTrans.trans_spec (f x))

end PNPMission.Link.CLHard

end

open PNP.Gadget PNP.Semantics
open PNPMission

theorem solution :
    ∀ L : Set (List Bool), InNP L →
      ∃ f : List Bool → List Bool, PolyTimeComputable f ∧ ∀ x : List Bool, x ∈ L ↔ f x ∈ SatLang :=
  PNPMission.Link.CLHard.cook_levin_hardness_proof
