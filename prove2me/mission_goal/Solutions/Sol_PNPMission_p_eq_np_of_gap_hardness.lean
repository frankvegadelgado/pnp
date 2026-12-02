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
