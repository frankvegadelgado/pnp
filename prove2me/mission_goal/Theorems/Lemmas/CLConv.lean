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
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Definitions.Def_KMedianThreshold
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
    List.append_assoc, List.cons_append, List.nil_append]

theorem out_eq (x w : List Bool) :
    (w.reverse ++ false :: (x.flatMap pt2).reverse).reverse ++ [] = pairBits x w := by
  simp [pairBits]
  all_goals rfl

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
