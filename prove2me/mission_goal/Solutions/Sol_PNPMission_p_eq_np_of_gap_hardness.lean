import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Definitions.Def_PNPMission_Hypotheses
import Theorems.Thm_PNPMission_encoded_image_threshold
import Theorems.Thm_PNPMission_sat_np_complete
import Theorems.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
open PNP.Gadget PNP.Semantics
open PNPMission


namespace PNPMission.PairProjection
open Turing

/-- Read the data bit of each complete marker/data pair. -/
def dataBits : List Bool → List Bool
  | _ :: b :: xs => b :: dataBits xs
  | _ => []

private def program : Bool → TM2.Stmt (fun _ : Bool => Bool) Bool (Option Bool)
  | false =>
    .pop false (fun s _ => s) <| .pop false (fun _ b => b) <|
      .branch Option.isSome
        (.push true (fun s => s.getD false) (.goto (fun _ => false)))
        (.goto (fun _ => true))
  | true =>
    .pop true (fun _ b => b) <|
      .branch Option.isSome
        (.push false (fun s => s.getD false) (.goto (fun _ => true)))
        .halt

private abbrev machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ := fun _ => Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m := program

private def cfg (label state : Option Bool) (input aux : List Bool) : machine.Cfg :=
  ⟨label, state, fun (k : Bool) => cond k aux input⟩

private abbrev advance : Option machine.Cfg → Option machine.Cfg :=
  fun s => s.bind machine.step

private theorem cfg_eq {l s : Option Bool} {t : ∀ k, List (machine.Γ k)}
    {xs ys : List Bool} (hx : t false = xs) (hy : t true = ys) :
    (⟨l, s, t⟩ : machine.Cfg) = cfg l s xs ys := by
  unfold cfg
  congr 1
  funext k
  cases k <;> assumption

private theorem scan_pair (a b : Bool) (xs acc : List Bool) (s : Option Bool) :
    advance (some (cfg (some false) s (a :: b :: xs) acc)) =
      some (cfg (some false) (some b) xs (b :: acc)) := by
  apply congrArg some
  apply cfg_eq <;> rfl

private theorem scan_end (xs acc : List Bool) (s : Option Bool) (h : xs.length ≤ 1) :
    advance (some (cfg (some false) s xs acc)) = some (cfg (some true) none [] acc) := by
  cases xs with
  | nil => apply congrArg some; apply cfg_eq <;> rfl
  | cons a xs =>
    cases xs with
    | nil => apply congrArg some; apply cfg_eq <;> rfl
    | cons b xs => simp at h

private theorem flush_cons (b : Bool) (xs acc : List Bool) (s : Option Bool) :
    advance (some (cfg (some true) s xs (b :: acc))) =
      some (cfg (some true) (some b) (b :: xs) acc) := by
  apply congrArg some
  apply cfg_eq <;> rfl

private theorem flush_nil (xs : List Bool) (s : Option Bool) :
    advance (some (cfg (some true) s xs [])) = some (cfg none none xs []) := by
  apply congrArg some
  apply cfg_eq <;> rfl

private theorem flush_run (acc xs : List Bool) (s : Option Bool) :
    advance^[acc.length + 1] (some (cfg (some true) s xs acc)) =
      some (cfg none none (acc.reverse ++ xs) []) := by
  induction acc generalizing xs s with
  | nil => simpa using flush_nil xs s
  | cons b acc ih =>
    rw [List.length_cons, Function.iterate_succ_apply, flush_cons, ih]
    simp

private theorem scan_run (xs acc : List Bool) (s : Option Bool) :
    advance^[(dataBits xs).length + 1] (some (cfg (some false) s xs acc)) =
      some (cfg (some true) none [] ((dataBits xs).reverse ++ acc)) := by
  match xs with
  | [] => simpa [dataBits] using scan_end [] acc s (by decide)
  | [a] => simpa [dataBits] using scan_end [a] acc s (by simp)
  | a :: b :: tail =>
    simp only [dataBits, List.length_cons]
    rw [Function.iterate_succ_apply, scan_pair, scan_run tail]
    simp

private theorem dataBits_length (xs : List Bool) : 2 * (dataBits xs).length ≤ xs.length := by
  match xs with
  | [] | [_] => simp [dataBits]
  | _ :: _ :: tail =>
    have := dataBits_length tail
    simp only [dataBits, List.length_cons]
    omega

/-- The two stacks scan the paired input and restore the selected bits in their original order. -/
theorem computable : PolyTimeComputable dataBits := by
  refine ⟨{ tm := machine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := Polynomial.X + 2, outputsFun := ?_ }⟩
  intro xs
  let k := (dataBits xs).length + 1
  refine ⟨⟨k + k, ?_⟩, ?_⟩
  · have first := scan_run xs [] none
    have last := flush_run (dataBits xs).reverse [] none
    simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at first last
    have run : advance^[k + k] (some (cfg (some false) none xs [])) =
        some (cfg none none (dataBits xs) []) := by
      rw [Function.iterate_add_apply, first, last]
    have hi : initList machine xs = cfg (some false) none xs [] := by
      apply cfg_eq <;> rfl
    have ho : haltList machine (dataBits xs) = cfg none none (dataBits xs) [] := by
      apply cfg_eq <;> rfl
    change advance^[k + k] (some (initList machine (xs.map id))) =
      some (haltList machine ((dataBits xs).map id))
    rw [List.map_id, List.map_id, hi, ho]
    exact run
  · simp [k, bitStringEncoding]
    have := dataBits_length xs
    omega

private theorem dataBits_paired (x : List Bool) : dataBits (pairBits x []) = x := by
  induction x with
  | nil => rfl
  | cons b xs ih => exact congrArg (List.cons b) ih

theorem inNP_of_preimage
    (preimage : ∀ (D : Set (List Bool)) (f : List Bool → List Bool),
      InP D → PolyTimeComputable f → InP (f ⁻¹' D))
    (L : Set (List Bool)) (h : InP L) : InNP L := by
  refine ⟨dataBits ⁻¹' L, 0, preimage L dataBits h computable, ?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨[], by simp, by simpa [Set.mem_preimage, dataBits_paired] using hx⟩
  · rintro ⟨w, hw, hwx⟩
    have hempty : w = [] := List.length_eq_zero_iff.mp (by simpa using hw)
    subst w
    simpa [Set.mem_preimage, dataBits_paired] using hwx

end PNPMission.PairProjection

namespace PNPMission.FormulaRepair

/-! ### Well-formed formula encodings

The image of `formulaBits` is recognized by a finite automaton. A two-stack machine runs the
automaton while copying its input to the auxiliary stack. It returns the input when the automaton
accepts and the encoding `[false]` of the unsatisfiable formula `[[]]` otherwise. Composed with a
reduction to `SatLang`, this gives a reduction whose output encodes a CNF formula on every input. -/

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

/-- The output of the repair step. -/
def repair (s : List Bool) : List Bool :=
  if dfaRun St.A s = St.A then s else [false]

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

/-! #### Correctness of the repair step -/

theorem repair_spec (s : List Bool) :
    ∃ φ, repair s = formulaBits φ ∧ (s ∈ SatLang ↔ SatCNF φ) := by
  unfold repair
  by_cases h : dfaRun St.A s = St.A
  · obtain ⟨φ, hφ⟩ := (accepts_iff s).1 h
    refine ⟨φ, by rw [if_pos h, hφ], ?_⟩
    constructor
    · rintro ⟨φ', hφ', hsat⟩
      rw [hφ] at hφ'
      rwa [formulaBits_inj φ φ' hφ']
    · intro hsat
      exact ⟨φ, hφ, hsat⟩
  · refine ⟨[[]], by rw [if_neg h]; rfl, ?_⟩
    constructor
    · rintro ⟨φ', hφ', _⟩
      exact absurd ((accepts_iff s).2 ⟨φ', hφ'⟩) h
    · rintro ⟨σ, hσ⟩
      obtain ⟨l, hl, _⟩ := hσ [] (by simp)
      simp at hl

/-! #### The repair machine -/

section Machine
open Turing

/-- Labels of the repair machine. -/
inductive Lbl
  | scan | flush | clear
  deriving DecidableEq

instance : Fintype Lbl :=
  Fintype.ofList [Lbl.scan, Lbl.flush, Lbl.clear] (fun x => by cases x <;> simp)

private def program : Lbl → TM2.Stmt (fun _ : Bool => Bool) Lbl (St × Option Bool)
  | .scan =>
    .pop false (fun s o => (s.1, o)) <|
      .branch (fun s => s.2.isSome)
        (.push true (fun s => s.2.getD false) <|
          .load (fun s => (dfaStep s.1 (s.2.getD false), s.2)) <| .goto (fun _ => .scan))
        (.goto (fun s => if s.1 = St.A then .flush else .clear))
  | .flush =>
    .pop true (fun s o => (s.1, o)) <|
      .branch (fun s => s.2.isSome)
        (.push false (fun s => s.2.getD false) <| .goto (fun _ => .flush))
        (.load (fun _ => (St.A, none)) .halt)
  | .clear =>
    .pop true (fun s o => (s.1, o)) <|
      .branch (fun s => s.2.isSome)
        (.goto (fun _ => .clear))
        (.push false (fun _ => false) <| .load (fun _ => (St.A, none)) .halt)

private abbrev machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ := fun _ => Bool
  Λ := Lbl
  main := Lbl.scan
  σ := St × Option Bool
  initialState := (St.A, none)
  m := program

private def cfg (label : Option Lbl) (state : St × Option Bool) (input aux : List Bool) :
    machine.Cfg :=
  ⟨label, state, fun (k : Bool) => cond k aux input⟩

private abbrev advance : Option machine.Cfg → Option machine.Cfg :=
  fun s => s.bind machine.step

private theorem cfg_eq {l : Option Lbl} {s : St × Option Bool} {t : ∀ k, List (machine.Γ k)}
    {xs ys : List Bool} (hx : t false = xs) (hy : t true = ys) :
    (⟨l, s, t⟩ : machine.Cfg) = cfg l s xs ys := by
  unfold cfg
  congr 1
  funext k
  cases k <;> assumption

private theorem scan_cons (q : St) (o : Option Bool) (b : Bool) (xs acc : List Bool) :
    advance (some (cfg (some Lbl.scan) (q, o) (b :: xs) acc)) =
      some (cfg (some Lbl.scan) (dfaStep q b, some b) xs (b :: acc)) := by
  apply congrArg some
  apply cfg_eq <;> rfl

private theorem scan_end (q : St) (o : Option Bool) (acc : List Bool) :
    advance (some (cfg (some Lbl.scan) (q, o) [] acc)) =
      some (cfg (some (if q = St.A then Lbl.flush else Lbl.clear)) (q, none) [] acc) := by
  apply congrArg some
  apply cfg_eq <;> rfl

private theorem flush_cons (v : St × Option Bool) (b : Bool) (xs acc : List Bool) :
    advance (some (cfg (some Lbl.flush) v xs (b :: acc))) =
      some (cfg (some Lbl.flush) (v.1, some b) (b :: xs) acc) := by
  apply congrArg some
  apply cfg_eq <;> rfl

private theorem flush_nil (v : St × Option Bool) (xs : List Bool) :
    advance (some (cfg (some Lbl.flush) v xs [])) = some (cfg none (St.A, none) xs []) := by
  apply congrArg some
  apply cfg_eq <;> rfl

private theorem clear_cons (v : St × Option Bool) (b : Bool) (xs acc : List Bool) :
    advance (some (cfg (some Lbl.clear) v xs (b :: acc))) =
      some (cfg (some Lbl.clear) (v.1, some b) xs acc) := by
  apply congrArg some
  apply cfg_eq <;> rfl

private theorem clear_nil (v : St × Option Bool) (xs : List Bool) :
    advance (some (cfg (some Lbl.clear) v xs [])) =
      some (cfg none (St.A, none) (false :: xs) []) := by
  apply congrArg some
  apply cfg_eq <;> rfl

private theorem scan_run (xs acc : List Bool) (q : St) (o : Option Bool) :
    advance^[xs.length + 1] (some (cfg (some Lbl.scan) (q, o) xs acc)) =
      some (cfg (some (if dfaRun q xs = St.A then Lbl.flush else Lbl.clear)) (dfaRun q xs, none)
        [] (xs.reverse ++ acc)) := by
  induction xs generalizing q o acc with
  | nil => exact scan_end q o acc
  | cons b xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, scan_cons, ih, run_cons,
      List.reverse_cons, List.append_assoc]
    rfl

private theorem flush_run (acc xs : List Bool) (v : St × Option Bool) :
    advance^[acc.length + 1] (some (cfg (some Lbl.flush) v xs acc)) =
      some (cfg none (St.A, none) (acc.reverse ++ xs) []) := by
  induction acc generalizing xs v with
  | nil => simpa using flush_nil v xs
  | cons b acc ih =>
    rw [List.length_cons, Function.iterate_succ_apply, flush_cons, ih]
    simp

private theorem clear_run (acc xs : List Bool) (v : St × Option Bool) :
    advance^[acc.length + 1] (some (cfg (some Lbl.clear) v xs acc)) =
      some (cfg none (St.A, none) (false :: xs) []) := by
  induction acc generalizing v with
  | nil => simpa using clear_nil v xs
  | cons b acc ih =>
    rw [List.length_cons, Function.iterate_succ_apply, clear_cons, ih]

/-- The repair step runs in at most `2|s| + 2` steps of a two-stack machine. -/
theorem computable : PolyTimeComputable repair := by
  refine ⟨{ tm := machine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := Polynomial.X + Polynomial.X + 2, outputsFun := ?_ }⟩
  intro xs
  let k := xs.length + 1
  refine ⟨⟨k + k, ?_⟩, ?_⟩
  · have first := scan_run xs [] St.A none
    simp only [List.append_nil] at first
    have hi : initList machine xs = cfg (some Lbl.scan) (St.A, none) xs [] := by
      apply cfg_eq <;> rfl
    have ho : haltList machine (repair xs) = cfg none (St.A, none) (repair xs) [] := by
      apply cfg_eq <;> rfl
    change advance^[k + k] (some (initList machine (xs.map id))) =
      some (haltList machine ((repair xs).map id))
    rw [List.map_id, List.map_id, hi, ho, Function.iterate_add_apply, first]
    by_cases h : dfaRun St.A xs = St.A
    · have last := flush_run xs.reverse [] (dfaRun St.A xs, none)
      simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at last
      rw [if_pos h, last, repair, if_pos h]
    · have last := clear_run xs.reverse [] (dfaRun St.A xs, none)
      simp only [List.length_reverse] at last
      rw [if_neg h, last, repair, if_neg h]
  · simp [k, bitStringEncoding]
    omega

end Machine

/-- A reduction to `SatLang` followed by the repair step outputs a well-formed CNF encoding on
every input, satisfiable exactly for members of the original language. -/
theorem cookLevin_wellFormed (L : Set (List Bool)) (hL : InNP L) :
    ∃ f : List Bool → List Bool, PolyTimeComputable f ∧
      ∀ x, ∃ φ, f x = formulaBits φ ∧ (x ∈ L ↔ SatCNF φ) := by
  obtain ⟨g, ⟨mg⟩, hg⟩ := PNPMission.sat_np_complete.2 L hL
  obtain ⟨mr⟩ := computable
  refine ⟨repair ∘ g, Turing.TM2ComputableInPolyTime.comp_of_polytime mg mr, ?_⟩
  intro x
  obtain ⟨φ, h1, h2⟩ := repair_spec (g x)
  exact ⟨φ, h1, (hg x).trans h2⟩

end PNPMission.FormulaRepair

private theorem inP_preimage (D : Set (List Bool)) (f : List Bool → List Bool)
    (hD : InP D) (hf : PolyTimeComputable f) : InP (f ⁻¹' D) := by
  obtain ⟨g, hg, ⟨mg⟩⟩ := hD
  obtain ⟨mf⟩ := hf
  exact ⟨g ∘ f, fun x => hg (f x),
    Turing.TM2ComputableInPolyTime.comp_of_polytime mf mg⟩

namespace PNPMission.ImageTest

/-! ### The encoded image test from the approximation algorithm

On an encoded image `Ξ(Φ)` the test recovers the encoding of `Φ`, runs the approximation algorithm
of `bhpz_algorithm` on it, and compares the number of clauses of `Φ` satisfied by the returned
assignment with a fixed multiple of `m`. The extended assignment of `Ξ(Φ)` then has value
`v = 3m + val(Φ, σ)`, which lies between `0.977·OPT(Ξ(Φ))` and `OPT(Ξ(Φ))`.

`encodedImage_assembly` proves `encoded_image_threshold` from `bhpz_algorithm` and three
polynomial-time constructions, stated as the explicit premises `ExtractSpec`, `PairingClosed` and
`NaeThresholdTest`. -/

open PNP.Gadget PNP.Semantics

/-- `E` maps the encoding of `Ξ(Φ)` to the encoding of `Φ`. -/
def ExtractSpec (E : List Bool → List Bool) : Prop :=
  ∀ (m : ℕ) (Φ : Fin m → Clause ℕ) (sg : Fin m → Fin 3 → Bool),
    E (instanceBits (xiList Φ sg)) = instanceBits (List.ofFn Φ)

/-- A polynomial-time function can be computed alongside a copy of its input. -/
def PairingClosed : Prop :=
  ∀ f : List Bool → List Bool, PolyTimeComputable f →
    PolyTimeComputable (fun x => pairBits x (f x))

/-- For every rational `c`, comparing the number of satisfied clauses of an encoded MAX NAE-3SAT
instance under an encoded assignment with `c·m` is decidable in polynomial time. -/
def NaeThresholdTest : Prop :=
  ∀ c : ℚ, ∃ D : Set (List Bool), InP D ∧
    ∀ (m : ℕ) (Φ : Fin m → Clause ℕ) (bits : List Bool),
      pairBits (instanceBits (List.ofFn Φ)) bits ∈ D ↔
        c * (m : ℚ) ≤ (naeVal Φ (bitsToAssignment bits) : ℚ)

theorem naeVal_le {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (σ : V → Bool) :
    naeVal Φ σ ≤ m := by
  have h : naeVal Φ σ ≤ ∑ _i : Fin m, 1 := by
    unfold naeVal
    apply Finset.sum_le_sum
    intro i _
    unfold naeClause
    split_ifs <;> omega
  simpa using h

theorem nae_gadget_value : ∀ x y z sa sb sc : Bool,
    (∀ a b c : Bool,
      ((a ^^ sa) || (x ^^ y)).toNat + ((b ^^ sb) || (y ^^ z)).toNat +
        ((c ^^ sc) || (z ^^ x)).toNat +
        ((!(c ^^ sc)) || ((a ^^ sa) ^^ (b ^^ sb))).toNat ≤ (if x = y ∧ y = z then 3 else 4)) ∧
    ∃ a b c : Bool,
      ((a ^^ sa) || (x ^^ y)).toNat + ((b ^^ sb) || (y ^^ z)).toNat +
        ((c ^^ sc) || (z ^^ x)).toNat +
        ((!(c ^^ sc)) || ((a ^^ sa) ^^ (b ^^ sb))).toNat = (if x = y ∧ y = z then 3 else 4) := by
  decide

private theorem xor_not_aux : ∀ a b : Bool, (a ^^ !b) = !(a ^^ b) := by decide

theorem xiBlockVal_eq {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) (i : Fin m) :
    xiBlockVal Φ sg τ i =
      ((τ (Sum.inr (i, 0)) ^^ sg i 0) ||
          (litVal (restrict τ) (Φ i).1 ^^ litVal (restrict τ) (Φ i).2.1)).toNat +
        ((τ (Sum.inr (i, 1)) ^^ sg i 1) ||
          (litVal (restrict τ) (Φ i).2.1 ^^ litVal (restrict τ) (Φ i).2.2)).toNat +
        ((τ (Sum.inr (i, 2)) ^^ sg i 2) ||
          (litVal (restrict τ) (Φ i).2.2 ^^ litVal (restrict τ) (Φ i).1)).toNat +
        ((!(τ (Sum.inr (i, 2)) ^^ sg i 2)) ||
          ((τ (Sum.inr (i, 0)) ^^ sg i 0) ^^ (τ (Sum.inr (i, 1)) ^^ sg i 1))).toNat := by
  unfold xiBlockVal xiBlock gadgetClauses
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xorOrClause, litVal,
    liftLit, freshLit, restrict, xor_not_aux, Nat.add_zero, Nat.add_assoc]

theorem xiVal_le {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) : xiVal Φ sg τ ≤ 3 * m + naeVal Φ (restrict τ) := by
  have h : ∀ i, xiBlockVal Φ sg τ i ≤ 3 + naeClause (restrict τ) (Φ i) := by
    intro i
    have hg := (nae_gadget_value (litVal (restrict τ) (Φ i).1)
      (litVal (restrict τ) (Φ i).2.1) (litVal (restrict τ) (Φ i).2.2)
      (sg i 0) (sg i 1) (sg i 2)).1 (τ (Sum.inr (i, 0))) (τ (Sum.inr (i, 1)))
      (τ (Sum.inr (i, 2)))
    rw [xiBlockVal_eq]
    unfold naeClause
    split_ifs at hg ⊢ <;> omega
  calc xiVal Φ sg τ = ∑ i : Fin m, xiBlockVal Φ sg τ i := rfl
    _ ≤ ∑ i : Fin m, (3 + naeClause (restrict τ) (Φ i)) :=
        Finset.sum_le_sum (fun i _ => h i)
    _ = 3 * m + naeVal Φ (restrict τ) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, naeVal]
        ring

theorem exists_extension {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (σ : V → Bool) :
    ∃ τ : Target V m → Bool, restrict τ = σ ∧ xiVal Φ sg τ = 3 * m + naeVal Φ σ := by
  have key := fun x y z sa sb sc : Bool => (nae_gadget_value x y z sa sb sc).2
  choose A B C hABC using key
  let F : Fin m → Fin 3 → Bool := fun i =>
    ![A (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2) (sg i 0) (sg i 1) (sg i 2),
      B (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2) (sg i 0) (sg i 1) (sg i 2),
      C (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2) (sg i 0) (sg i 1) (sg i 2)]
  let τ : Target V m → Bool := Sum.elim σ (fun p => F p.1 p.2)
  have hr : restrict τ = σ := rfl
  have h : ∀ i, xiBlockVal Φ sg τ i = 3 + naeClause σ (Φ i) := by
    intro i
    have hg := hABC (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2)
      (sg i 0) (sg i 1) (sg i 2)
    have e0 : τ (Sum.inr (i, 0)) =
        A (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2)
          (sg i 0) (sg i 1) (sg i 2) := by
      rfl
    have e1 : τ (Sum.inr (i, 1)) =
        B (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2)
          (sg i 0) (sg i 1) (sg i 2) := by
      rfl
    have e2 : τ (Sum.inr (i, 2)) =
        C (litVal σ (Φ i).1) (litVal σ (Φ i).2.1) (litVal σ (Φ i).2.2)
          (sg i 0) (sg i 1) (sg i 2) := by
      rfl
    rw [xiBlockVal_eq, hr, e0, e1, e2]
    unfold naeClause
    split_ifs at hg ⊢ <;> omega
  refine ⟨τ, hr, ?_⟩
  calc xiVal Φ sg τ = ∑ i : Fin m, xiBlockVal Φ sg τ i := rfl
    _ = ∑ i : Fin m, (3 + naeClause σ (Φ i)) := Finset.sum_congr rfl (fun i _ => h i)
    _ = 3 * m + naeVal Φ σ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, naeVal]
        ring

theorem opt_identity {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    {o : ℕ} (ho : NaeOpt Φ o) : XiOpt Φ sg (3 * m + o) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := ho.1
    obtain ⟨τ, -, hτ⟩ := exists_extension Φ sg σ
    exact ⟨τ, by rw [hτ, hσ]⟩
  · rintro _ ⟨τ, rfl⟩
    have h1 := xiVal_le Φ sg τ
    have h2 : naeVal Φ (restrict τ) ≤ o := ho.2 ⟨restrict τ, rfl⟩
    omega

theorem exists_naeOpt {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) : ∃ o, NaeOpt Φ o := by
  have hne : (Set.range (naeVal Φ)).Nonempty := ⟨naeVal Φ (fun _ => false), ⟨_, rfl⟩⟩
  have hb : BddAbove (Set.range (naeVal Φ)) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨σ, rfl⟩
    exact naeVal_le Φ σ
  exact ⟨sSup (Set.range (naeVal Φ)), Nat.sSup_mem hne hb, fun b hb' => le_csSup hb hb'⟩

/-- `encoded_image_threshold` from `bhpz_algorithm` and the three polynomial-time constructions. -/
theorem encodedImage_assembly
    (bhpz : ∃ (ρ : ℚ) (A : List Bool → List Bool), 908 / 1000 ≤ ρ ∧ PolyTimeComputable A ∧
      ∀ (m : ℕ) (Φ : Fin m → Clause ℕ), (∀ i, Distinct (Φ i)) →
        ∀ o : ℕ, NaeOpt Φ o →
          ρ * (o : ℚ) ≤ (naeVal Φ (bitsToAssignment (A (instanceBits (List.ofFn Φ)))) : ℚ))
    {E : List Bool → List Bool} (hEc : PolyTimeComputable E) (hE : ExtractSpec E)
    (pair : PairingClosed) (test : NaeThresholdTest)
    (preimage : ∀ (D : Set (List Bool)) (f : List Bool → List Bool),
      InP D → PolyTimeComputable f → InP (f ⁻¹' D)) :
    ∀ y : ℚ, 0 < y → y ≤ 1 →
      ∃ D : Set (List Bool), InP D ∧
        ∀ (m : ℕ) (Φ : Fin m → Clause ℕ) (sg : Fin m → Fin 3 → Bool),
          0 < m → (∀ i, Distinct (Φ i)) →
          ∃ (O v : ℕ), XiOpt Φ sg O ∧
            (977 / 1000 : ℚ) * (O : ℚ) ≤ (v : ℚ) ∧ v ≤ O ∧
            (instanceBits (xiList Φ sg) ∈ D ↔
              (977 / 1000 : ℚ) * y * ((4 * m : ℕ) : ℚ) ≤ (v : ℚ)) := by
  intro y _ _
  obtain ⟨ρ, A, hρ, hA, hguar⟩ := bhpz
  obtain ⟨Dev, hDev, hspec⟩ := test (3908 / 1000 * y - 3)
  obtain ⟨mE⟩ := hEc
  obtain ⟨mP⟩ := pair A hA
  let F : List Bool → List Bool := (fun z => pairBits z (A z)) ∘ E
  have hF : PolyTimeComputable F := Turing.TM2ComputableInPolyTime.comp_of_polytime mE mP
  refine ⟨F ⁻¹' Dev, preimage Dev F hDev hF, ?_⟩
  intro m Φ sg _ hd
  obtain ⟨o, ho⟩ := exists_naeOpt Φ
  have hO := opt_identity Φ sg ho
  have hσ := hguar m Φ hd o ho
  have hvo : naeVal Φ (bitsToAssignment (A (instanceBits (List.ofFn Φ)))) ≤ o :=
    ho.2 ⟨_, rfl⟩
  have hom : o ≤ m := by
    obtain ⟨σ0, hσ0⟩ := ho.1
    rw [← hσ0]
    exact naeVal_le Φ σ0
  have homq : (o : ℚ) ≤ (m : ℚ) := by exact_mod_cast hom
  have h908 : (908 / 1000 : ℚ) * (o : ℚ) ≤ ρ * (o : ℚ) :=
    mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg o)
  refine ⟨3 * m + o, 3 * m + naeVal Φ (bitsToAssignment (A (instanceBits (List.ofFn Φ)))),
    hO, ?_, by omega, ?_⟩
  · push_cast
    linarith
  · have hFx : F (instanceBits (xiList Φ sg)) =
        pairBits (instanceBits (List.ofFn Φ)) (A (instanceBits (List.ofFn Φ))) := by
      show pairBits (E (instanceBits (xiList Φ sg))) (A (E (instanceBits (xiList Φ sg)))) = _
      rw [hE]
    have e1 : (3908 / 1000 * y - 3) * (m : ℚ) = 977 / 1000 * y * (4 * (m : ℚ)) - 3 * (m : ℚ) := by
      ring
    rw [Set.mem_preimage, hFx, hspec]
    push_cast
    constructor <;> intro h <;> linarith [e1]

end PNPMission.ImageTest

namespace PNPMission.Extract

/-! ### Recovering `Φ` from the encoding of `Ξ(Φ)`

A finite-state transducer reads the encoding of `Ξ(Φ)` block by block. In block `i`, clause
`a ∨ (x ⊕ y)` gives the literals `x, y` and clause `b ∨ (y ⊕ z)` gives `z`; the other literals and
clauses are skipped. A variable `v` of `Φ` is named `2v` in `Ξ(Φ)`; in the least-significant-first
encoding, halving drops the leading digit pair `true, false` when `v > 0`. A two-stack machine runs
the transducer, storing its optional outputs on the second stack, and then writes them back in
order. `extract_spec` proves `ExtractSpec extract` and `computable` proves it runs in
`2|s| + 2` steps. -/

open PNP.Gadget PNP.Semantics
open PNPMission.FormulaRepair (digitPairs digitPairs_cons litBits_append natBits_append
  clauseBits_append)

/-- Position inside a literal: marker, first bit of the number, dropped digit, number, digit,
sign. -/
inductive LP
  | M | F | Dr | N | Dg | S
  deriving DecidableEq

instance : Fintype LP :=
  Fintype.ofList [LP.M, LP.F, LP.Dr, LP.N, LP.Dg, LP.S] (fun x => by cases x <;> simp)

/-- States: literal `j` of clause `k` of a block (with its output flag) at a position, or the end
of clause `k`. -/
abbrev XSt := (Fin 4 × Fin 3 × Bool × LP) ⊕ Fin 4

/-- Literals written to the output: `x, y` of clause `0` and `z` of clause `1`. -/
def emitAt (k : Fin 4) (j : Fin 3) : Bool :=
  (decide (k = 0) && decide (j ≠ 0)) || (decide (k = 1) && decide (j = 2))

/-- The state after literal `j` of clause `k`. -/
def nextLit (k : Fin 4) (j : Fin 3) : XSt :=
  if j = 2 then Sum.inr k else Sum.inl (k, j + 1, emitAt k (j + 1), LP.M)

/-- One step of the transducer: the next state and an optional output bit. -/
def xδ : XSt → Bool → XSt × Option Bool
  | .inl (k, j, e, .M), b => (.inl (k, j, e, .F), cond e (some b) none)
  | .inl (k, j, e, .F), b =>
    cond e (cond b (.inl (k, j, e, .Dr), none) (.inl (k, j, e, .S), some false))
      (cond b (.inl (k, j, e, .Dg), none) (.inl (k, j, e, .S), none))
  | .inl (k, j, e, .Dr), _ => (.inl (k, j, e, .N), none)
  | .inl (k, j, e, .N), b => (cond b (.inl (k, j, e, .Dg)) (.inl (k, j, e, .S)), cond e (some b) none)
  | .inl (k, j, e, .Dg), b => (.inl (k, j, e, .N), cond e (some b) none)
  | .inl (k, j, e, .S), b => (nextLit k j, cond e (some b) none)
  | .inr k, b => (.inl (k + 1, 0, emitAt (k + 1) 0, .M), cond (decide (k = 1)) (some b) none)

/-- Start of a block. -/
def startSt : XSt := Sum.inl (0, 0, false, LP.M)

/-- The optional outputs of the transducer on a string. -/
def fouts : XSt → List Bool → List (Option Bool)
  | _, [] => []
  | q, b :: s => (xδ q b).2 :: fouts (xδ q b).1 s

/-- The final state of the transducer on a string. -/
def fstate : XSt → List Bool → XSt
  | q, [] => q
  | q, b :: s => fstate (xδ q b).1 s

/-- The output of the transducer. -/
def frun (q : XSt) (s : List Bool) : List Bool := (fouts q s).filterMap id

/-- The extraction map. -/
def extract (s : List Bool) : List Bool := frun startSt s

theorem frun_nil (q : XSt) : frun q [] = [] := rfl

theorem frun_cons (q : XSt) (b : Bool) (s : List Bool) :
    frun q (b :: s) = (xδ q b).2.toList ++ frun (xδ q b).1 s := by
  show ((xδ q b).2 :: fouts (xδ q b).1 s).filterMap id = _
  cases (xδ q b).2 <;> rfl

theorem fouts_length (q : XSt) (s : List Bool) : (fouts q s).length = s.length := by
  induction s generalizing q with
  | nil => rfl
  | cons b s ih => simp [fouts, ih]

/-! #### Literals -/

theorem F_skip (k : Fin 4) (j : Fin 3) (x : List Bool) :
    frun (Sum.inl (k, j, false, LP.F)) x = frun (Sum.inl (k, j, false, LP.N)) x := by
  cases x with
  | nil => rfl
  | cons b x => cases b <;> rfl

theorem numN (k : Fin 4) (j : Fin 3) (e : Bool) (ds : List ℕ) (t : List Bool) :
    frun (Sum.inl (k, j, e, LP.N)) (digitPairs ds ++ false :: t) =
      cond e (digitPairs ds ++ [false]) [] ++ frun (Sum.inl (k, j, e, LP.S)) t := by
  induction ds with
  | nil => cases e <;> rfl
  | cons d ds ih =>
    rw [digitPairs_cons]
    simp only [List.cons_append]
    rw [frun_cons, frun_cons]
    show (cond e (some true) none).toList ++ ((cond e (some (decide (d = 1))) none).toList ++
      frun (Sum.inl (k, j, e, LP.N)) (digitPairs ds ++ false :: t)) = _
    rw [ih]
    cases e <;> simp

theorem litSkip (k : Fin 4) (j : Fin 3) (l : ℕ × Bool) (t : List Bool) :
    frun (Sum.inl (k, j, false, LP.M)) (litBits l ++ t) = frun (nextLit k j) t := by
  rw [litBits_append, frun_cons, natBits_append]
  show [] ++ frun (Sum.inl (k, j, false, LP.F)) (digitPairs (Nat.digits 2 l.1) ++ false :: l.2 :: t) = _
  rw [List.nil_append, F_skip, numN, frun_cons]
  rfl

theorem litEmit (k : Fin 4) (j : Fin 3) (v : ℕ) (s : Bool) (t : List Bool) :
    frun (Sum.inl (k, j, true, LP.M)) (litBits (2 * v, s) ++ t) =
      litBits (v, s) ++ frun (nextLit k j) t := by
  rcases Nat.eq_zero_or_pos v with hv | hv
  · have h2 : natBits (2 * v) = [false] := by subst hv; simp [natBits]
    have h1 : natBits v = [false] := by subst hv; simp [natBits]
    simp only [litBits_append]
    rw [h2, h1]
    rfl
  · have hd : Nat.digits 2 (2 * v) = 0 :: Nat.digits 2 v := by
      rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega : 0 < 2 * v), Nat.mul_mod_right,
        Nat.mul_div_cancel_left v (by norm_num : 0 < 2)]
    simp only [litBits_append]
    rw [natBits_append, natBits_append, hd, digitPairs_cons]
    simp only [List.cons_append]
    rw [frun_cons, frun_cons, frun_cons]
    show [true] ++ ([] ++ ([] ++
      frun (Sum.inl (k, j, true, LP.N)) (digitPairs (Nat.digits 2 v) ++ false :: s :: t))) = _
    rw [numN, frun_cons]
    show [true] ++ ([] ++ ([] ++ ((digitPairs (Nat.digits 2 v) ++ [false]) ++
      ([s] ++ frun (nextLit k j) t)))) = _
    simp

/-! #### Clause ends and transitions between literals -/

theorem n00 : nextLit 0 0 = Sum.inl (0, 1, true, LP.M) := by decide
theorem n01 : nextLit 0 1 = Sum.inl (0, 2, true, LP.M) := by decide
theorem n02 : nextLit 0 2 = Sum.inr 0 := by decide
theorem n10 : nextLit 1 0 = Sum.inl (1, 1, false, LP.M) := by decide
theorem n11 : nextLit 1 1 = Sum.inl (1, 2, true, LP.M) := by decide
theorem n12 : nextLit 1 2 = Sum.inr 1 := by decide
theorem n20 : nextLit 2 0 = Sum.inl (2, 1, false, LP.M) := by decide
theorem n21 : nextLit 2 1 = Sum.inl (2, 2, false, LP.M) := by decide
theorem n22 : nextLit 2 2 = Sum.inr 2 := by decide
theorem n30 : nextLit 3 0 = Sum.inl (3, 1, false, LP.M) := by decide
theorem n31 : nextLit 3 1 = Sum.inl (3, 2, false, LP.M) := by decide
theorem n32 : nextLit 3 2 = Sum.inr 3 := by decide

theorem cend0 (b : Bool) (R : List Bool) :
    frun (Sum.inr 0) (b :: R) = frun (Sum.inl (1, 0, false, LP.M)) R := rfl
theorem cend1 (b : Bool) (R : List Bool) :
    frun (Sum.inr 1) (b :: R) = b :: frun (Sum.inl (2, 0, false, LP.M)) R := rfl
theorem cend2 (b : Bool) (R : List Bool) :
    frun (Sum.inr 2) (b :: R) = frun (Sum.inl (3, 0, false, LP.M)) R := rfl
theorem cend3 (b : Bool) (R : List Bool) :
    frun (Sum.inr 3) (b :: R) = frun (Sum.inl (0, 0, false, LP.M)) R := rfl

/-! #### Blocks -/

theorem inst_cons_append (l₁ l₂ l₃ : ℕ × Bool) (rest : List (Clause ℕ)) (t : List Bool) :
    instanceBits ((l₁, l₂, l₃) :: rest) ++ t =
      litBits l₁ ++ (litBits l₂ ++ (litBits l₃ ++ false :: (instanceBits rest ++ t))) := by
  simp [instanceBits, formulaBits, clauseBits]

theorem inst_nil_append (t : List Bool) : instanceBits [] ++ t = t := rfl

theorem instanceBits_append (xs ys : List (Clause ℕ)) :
    instanceBits (xs ++ ys) = instanceBits xs ++ instanceBits ys := by
  simp [instanceBits, formulaBits]

theorem instanceBits_cons (c : Clause ℕ) (cs : List (Clause ℕ)) :
    instanceBits (c :: cs) = clauseBits [c.1, c.2.1, c.2.2] ++ instanceBits cs := by
  simp [instanceBits, formulaBits]

theorem block (a b c c' : ℕ × Bool) (xv yv zv : ℕ) (xs ys zs : Bool) (t : List Bool) :
    frun startSt (instanceBits [(a, (2 * xv, xs), (2 * yv, ys)), (b, (2 * yv, ys), (2 * zv, zs)),
      (c, (2 * zv, zs), (2 * xv, xs)), (c', a, b)] ++ t) =
      clauseBits [(xv, xs), (yv, ys), (zv, zs)] ++ frun startSt t := by
  rw [inst_cons_append, inst_cons_append, inst_cons_append, inst_cons_append, inst_nil_append]
  unfold startSt
  rw [litSkip, n00, litEmit, n01, litEmit, n02, cend0,
    litSkip, n10, litSkip, n11, litEmit, n12, cend1,
    litSkip, n20, litSkip, n21, litSkip, n22, cend2,
    litSkip, n30, litSkip, n31, litSkip, n32, cend3]
  simp [clauseBits_append]

theorem frun_blocks {m : ℕ} (Φ : Fin m → Clause ℕ) (sg : Fin m → Fin 3 → Bool)
    (L : List (Fin m)) (t : List Bool) :
    frun startSt (instanceBits ((L.flatMap (xiBlock Φ sg)).map renameClause) ++ t) =
      instanceBits (L.map Φ) ++ frun startSt t := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have hb : ∀ R, frun startSt (instanceBits ((xiBlock Φ sg i).map renameClause) ++ R) =
        clauseBits [(Φ i).1, (Φ i).2.1, (Φ i).2.2] ++ frun startSt R := fun R =>
      block (tgtVar (Sum.inr (i, 0) : Target ℕ m), sg i 0)
        (tgtVar (Sum.inr (i, 1) : Target ℕ m), sg i 1)
        (tgtVar (Sum.inr (i, 2) : Target ℕ m), sg i 2)
        (tgtVar (Sum.inr (i, 2) : Target ℕ m), !sg i 2)
        (Φ i).1.1 (Φ i).2.1.1 (Φ i).2.2.1 (Φ i).1.2 (Φ i).2.1.2 (Φ i).2.2.2 R
    rw [List.flatMap_cons, List.map_append, instanceBits_append, List.append_assoc, hb, ih,
      List.map_cons, instanceBits_cons, List.append_assoc]

/-- The transducer maps the encoding of `Ξ(Φ)` to the encoding of `Φ`. -/
theorem extract_spec : PNPMission.ImageTest.ExtractSpec extract := by
  intro m Φ sg
  have h := frun_blocks Φ sg (List.finRange m) []
  rw [List.append_nil, frun_nil, List.append_nil] at h
  rw [List.ofFn_eq_map]
  exact h

/-! #### The extraction machine -/

section Machine
open Turing

/-- Labels of the extraction machine. -/
inductive Lbl
  | scan | flush
  deriving DecidableEq

instance : Fintype Lbl :=
  Fintype.ofList [Lbl.scan, Lbl.flush] (fun x => by cases x <;> simp)

/-- Stack alphabets: bits on the main stack, optional bits on the auxiliary stack. -/
abbrev ΓX : Bool → Type := fun k => @Bool.rec (fun _ => Type) Bool (Option Bool) k

private abbrev Var := XSt × Option Bool × Option (Option Bool)

private def program : Lbl → TM2.Stmt ΓX Lbl Var
  | .scan =>
    .pop false (fun s o => (s.1, o, s.2.2)) <|
      .branch (fun s => s.2.1.isSome)
        (.push true (fun s => (xδ s.1 (s.2.1.getD false)).2) <|
          .load (fun s => ((xδ s.1 (s.2.1.getD false)).1, s.2.1, s.2.2)) <|
            .goto (fun _ => .scan))
        (.goto (fun _ => .flush))
  | .flush =>
    .pop true (fun s o => (s.1, s.2.1, o)) <|
      .branch (fun s => s.2.2.isSome)
        (.branch (fun s => (s.2.2.getD none).isSome)
          (.push false (fun s => (s.2.2.getD none).getD false) <| .goto (fun _ => .flush))
          (.goto (fun _ => .flush)))
        (.load (fun _ => (startSt, none, none)) .halt)

private abbrev machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ := ΓX
  Λ := Lbl
  main := Lbl.scan
  σ := Var
  initialState := (startSt, none, none)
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
      some (cfg (some Lbl.scan) ((xδ v.1 b).1, some b, v.2.2) xs ((xδ v.1 b).2 :: acc)) := by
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
      some (cfg none (startSt, none, none) out []) := by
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
      some (cfg none (startSt, none, none) ((acc.filterMap id).reverse ++ out) []) := by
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

/-- The extraction machine runs in at most `2|s| + 2` steps. -/
theorem computable : PolyTimeComputable extract := by
  refine ⟨{ tm := machine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := Polynomial.X + Polynomial.X + 2, outputsFun := ?_ }⟩
  intro xs
  let k := xs.length + 1
  refine ⟨⟨k + k, ?_⟩, ?_⟩
  · have first : advance^[xs.length + 1] (some (cfg (some Lbl.scan) (startSt, none, none) xs [])) =
        some (cfg (some Lbl.flush) (fstate startSt xs, none, none) []
          ((fouts startSt xs).reverse ++ [])) :=
      scan_run xs [] (startSt, none, none)
    rw [List.append_nil] at first
    have last := flush_run (fouts startSt xs).reverse [] (fstate startSt xs, none, none)
    simp only [List.length_reverse, fouts_length, List.append_nil, List.filterMap_reverse,
      List.reverse_reverse] at last
    have hi : initList machine xs = cfg (some Lbl.scan) (startSt, none, none) xs [] := by
      apply cfg_eq <;> rfl
    have ho : haltList machine (extract xs) = cfg none (startSt, none, none) (extract xs) [] := by
      apply cfg_eq <;> rfl
    change advance^[k + k] (some (initList machine (xs.map id))) =
      some (haltList machine ((extract xs).map id))
    rw [List.map_id, List.map_id, hi, ho, Function.iterate_add_apply, first, last]
    rfl
  · simp [k, bitStringEncoding]
    omega

end Machine

end PNPMission.Extract

namespace PNPMission.Pairing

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
  exact congrArg₂ (lift M) (by simp [lift_inl, Function.update_idem])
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
  · simp [initList, h, Function.update_of_ne h]

theorem halt_stk (L : List (M.Γ M.k₁)) :
    (haltList M L).stk = Function.update (fun _ => []) M.k₁ L := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp [haltList]
  · simp [haltList, h, Function.update_of_ne h]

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
      simp [haltList, lift_inl]
    · simp [haltList, lift_inl, hk, Function.update_of_ne hk]
  · cases j <;> rfl

theorem iter_trans {α : Type*} {f : α → α} {a b : ℕ} {x y z : α} (h₁ : f^[a] x = y)
    (h₂ : f^[b] y = z) : f^[b + a] x = z := by
  rw [Function.iterate_add_apply, h₁, h₂]

end Construction

/-- A polynomial-time function can be computed alongside a copy of its input. -/
theorem pairing_closed : PNPMission.ImageTest.PairingClosed := by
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

end PNPMission.Pairing

/-- The gap reduction and its bit-string test decide each Cook–Levin output. -/
theorem PNPMission.gapHardness_assembly
    (score : ∀ y : ℚ, 0 < y → y ≤ 1 →
      ∃ D : Set (List Bool), InP D ∧
        ∀ (m : ℕ) (Φ : Fin m → Clause ℕ) (sg : Fin m → Fin 3 → Bool),
          0 < m → (∀ i, Distinct (Φ i)) →
          ∃ (O v : ℕ), XiOpt Φ sg O ∧
            (977 / 1000 : ℚ) * (O : ℚ) ≤ (v : ℚ) ∧ v ≤ O ∧
            (instanceBits (xiList Φ sg) ∈ D ↔
              (977 / 1000 : ℚ) * y * ((4 * m : ℕ) : ℚ) ≤ (v : ℚ)))
    (cook : ∀ L : Set (List Bool), InNP L →
      ∃ f : List Bool → List Bool, PolyTimeComputable f ∧
        ∀ x, ∃ φ, f x = formulaBits φ ∧ (x ∈ L ↔ SatCNF φ))
    (preimage : ∀ (D : Set (List Bool)) (f : List Bool → List Bool),
      InP D → PolyTimeComputable f → InP (f ⁻¹' D))
    (includeP : ∀ L : Set (List Bool), InP L → InNP L)
    (h : GapHardness) : PEqNP := by
  obtain ⟨y, n, hn, hny, hy, hgap, red, hred, hspec⟩ := h
  obtain ⟨D, hD, htest⟩ := score y (lt_of_le_of_lt hn hny) hy
  have correct (φ : List (List (ℕ × Bool))) :
      red (formulaBits φ) ∈ D ↔ SatCNF φ := by
    obtain ⟨m, Φ, sg, hm, hd, hcode, hyes, hno⟩ := hspec φ
    obtain ⟨O, v, hO, hlower, hupper, hmem⟩ := htest m Φ sg hm hd
    rw [hcode, hmem]
    let size : ℚ := ((4 * m : ℕ) : ℚ)
    have hpos : 0 < size := Nat.cast_pos.mpr (by omega)
    change (977 / 1000 : ℚ) * y * size ≤ (v : ℚ) ↔ SatCNF φ
    constructor
    · intro hpass
      by_contra hunsat
      have hs : (O : ℚ) ≤ n * size := hno hunsat O hO
      have hv : (v : ℚ) ≤ O := by exact_mod_cast hupper
      exact (not_lt_of_ge hpass) (hv.trans_lt (hs.trans_lt
        (mul_lt_mul_of_pos_right hgap hpos)))
    · intro hsat
      have hc : y * size ≤ (O : ℚ) := hyes hsat O hO
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hc (by norm_num)).trans hlower
  intro L
  refine ⟨?_, includeP L⟩
  intro hL
  obtain ⟨f, hf, hform⟩ := cook L hL
  have heq : L = f ⁻¹' (red ⁻¹' D) := by
    ext x
    obtain ⟨φ, hfx, hx⟩ := hform x
    change x ∈ L ↔ red (f x) ∈ D
    rw [hfx]
    exact hx.trans (correct φ).symm
  rw [heq]
  exact preimage _ f (preimage D red hD hred) hf

/-- Mission reduction using the open child theorems `encoded_image_threshold` and
`sat_np_complete`. -/
theorem solution (h : GapHardness) : PEqNP :=
  PNPMission.gapHardness_assembly
    PNPMission.encoded_image_threshold
    PNPMission.FormulaRepair.cookLevin_wellFormed
    inP_preimage
    (PNPMission.PairProjection.inNP_of_preimage inP_preimage) h
