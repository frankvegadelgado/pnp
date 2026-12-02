/-
The finite automaton recognizing the encodings of CNF formulas, used by `PNPMission.sat_in_np`.
Everything here is proved in Lean.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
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
