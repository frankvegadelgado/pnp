/-
Proof of `PNPMission.sat_in_np` from the first stage (`SatStage1.lean`) and the consistency
checker (`Thm_PNPMission_consistency_checker.lean`).

The output of the first stage is always the encoding `encRaw` of a list of records with names
(`stage1_wf`, `gRaw`), so the first stage also computes `gRaw` (`retarget`). The verifier accepts
`pairBits x w` when the checker accepts `gRaw (pairBits x w)`. A record `(v, b)` is the record
`(bitsOf v, b)` with a name (`rawOf`, `recsBits_rawOf`).
* On `x = formulaBits φ`, the first stage writes the records `(v, b)` of the literal occurrences
  of `φ`, `b` being the next value of `w` (`mproc_formula`, `semF`), and checks that every clause
  has a literal `(v, s)` with `b xor s = true`.
* Completeness: for an assignment `σ` satisfying `φ`, the witness `w` lists `σ v` at every
  occurrence; the records `(v, σ v)` are consistent (`semF_sigma`, `consistent_map`).
* Soundness: consistent records define an assignment (`sigOf_spec`) that satisfies every clause
  (`semF_sound`); a rejected input gives the inconsistent records `badBits`.
-/
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Theorems.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.Lemmas.OccValue
import Theorems.Lemmas.SatDfa
import Theorems.Lemmas.SatDefs
import Theorems.Lemmas.SatStage1
open PNP.Gadget PNP.Semantics
open PNPMission

namespace PNPMission.Link.SatProof

open PNPMission.Link.Sat (recsBits Consistent recsBits_append encName encRaw ConsistentRaw)
open PNPMission.Link.Dfa (St dfaStep dfaRun)
open PNPMission.Link.SatStage1 (cpLit mproc mproc_nil mproc_false mproc_true mproc_true_fst
  cpLit_len splitQ badBits stage1)
open PNPMission.Link.OccValue (split split_pairs)

/-! #### Reading literals and formulas -/

theorem natBits_eq (v : ℕ) : natBits v = Dfa.digitPairs (Nat.digits 2 v) ++ [false] := rfl

theorem cpLit_pairs (s : Bool) (t : List Bool) : ∀ ds : List ℕ,
    cpLit (Dfa.digitPairs ds ++ false :: s :: t) = (Dfa.digitPairs ds ++ [false], s, t)
  | [] => rfl
  | d :: ds => by
    rw [Dfa.digitPairs_cons]
    show (true :: decide (d = 1) :: (cpLit (Dfa.digitPairs ds ++ false :: s :: t)).1,
        (cpLit (Dfa.digitPairs ds ++ false :: s :: t)).2.1,
        (cpLit (Dfa.digitPairs ds ++ false :: s :: t)).2.2) =
      ((true :: decide (d = 1) :: Dfa.digitPairs ds) ++ [false], s, t)
    simp only [cpLit_pairs s t ds, List.cons_append]

theorem cpLit_natBits (v : ℕ) (s : Bool) (t : List Bool) :
    cpLit (natBits v ++ s :: t) = (natBits v, s, t) := by
  rw [natBits_eq, List.append_assoc]
  exact cpLit_pairs s t _

theorem mproc_lit (l : ℕ × Bool) (T L : List Bool) (c k : Bool) :
    mproc (litBits l ++ T) L c k =
      (natBits l.1 ++ L.head?.getD false ::
          (mproc T L.tail (c || (L.head?.getD false ^^ l.2)) k).1,
        (mproc T L.tail (c || (L.head?.getD false ^^ l.2)) k).2) := by
  simp only [Dfa.litBits_append, mproc_true, cpLit_natBits]

/-- The records of a clause, the remaining values and the clause flag. -/
def semC : List (ℕ × Bool) → List Bool → Bool → List (ℕ × Bool) × List Bool × Bool
  | [], L, c => ([], L, c)
  | l :: ls, L, c =>
    ((l.1, L.head?.getD false) :: (semC ls L.tail (c || (L.head?.getD false ^^ l.2))).1,
      (semC ls L.tail (c || (L.head?.getD false ^^ l.2))).2.1,
      (semC ls L.tail (c || (L.head?.getD false ^^ l.2))).2.2)

/-- The records of a formula and the all-clauses flag. -/
def semF : List (List (ℕ × Bool)) → List Bool → Bool → List (ℕ × Bool) × Bool
  | [], _, k => ([], k)
  | cl :: φ, L, k =>
    ((semC cl L false).1 ++ (semF φ (semC cl L false).2.1 (k && (semC cl L false).2.2)).1,
      (semF φ (semC cl L false).2.1 (k && (semC cl L false).2.2)).2)

theorem mproc_clause : ∀ (cl : List (ℕ × Bool)) (T L : List Bool) (c k : Bool),
    mproc (cl.flatMap litBits ++ false :: T) L c k =
      (recsBits (semC cl L c).1 ++ (mproc T (semC cl L c).2.1 false (k && (semC cl L c).2.2)).1,
        (mproc T (semC cl L c).2.1 false (k && (semC cl L c).2.2)).2)
  | [], T, L, c, k => by
    show mproc (false :: T) L c k = _
    rw [mproc_false]
    simp only [semC, recsBits, List.nil_append, Prod.mk.eta]
  | l :: ls, T, L, c, k => by
    rw [List.flatMap_cons, List.append_assoc, mproc_lit,
      mproc_clause ls T L.tail (c || (L.head?.getD false ^^ l.2)) k]
    refine Prod.ext ?_ ?_ <;> simp only [semC, recsBits, List.append_assoc, List.cons_append]

theorem mproc_formula : ∀ (φ : List (List (ℕ × Bool))) (L : List Bool) (k : Bool),
    mproc (formulaBits φ) L false k = (recsBits (semF φ L k).1, (semF φ L k).2)
  | [], L, k => by
    show mproc [] L false k = _
    simp only [mproc_nil, semF, recsBits]
  | cl :: φ, L, k => by
    rw [Dfa.formulaBits_cons, Dfa.clauseBits_append, mproc_clause, mproc_formula φ]
    refine Prod.ext ?_ ?_ <;> simp only [semF, recsBits_append]

/-! #### Completeness -/

theorem semC_sigma (σ : ℕ → Bool) (L : List Bool) : ∀ (cl : List (ℕ × Bool)) (c : Bool),
    semC cl (cl.map (fun l => σ l.1) ++ L) c =
      (cl.map (fun l => (l.1, σ l.1)), L, c || cl.any (fun l => litVal σ l))
  | [], c => by
    simp only [semC, List.map_nil, List.nil_append, List.any_nil, Bool.or_false]
  | l :: ls, c => by
    have ih := semC_sigma σ L ls (c || (σ l.1 ^^ l.2))
    show ((l.1, σ l.1) :: (semC ls (ls.map (fun l => σ l.1) ++ L) (c || (σ l.1 ^^ l.2))).1,
        (semC ls (ls.map (fun l => σ l.1) ++ L) (c || (σ l.1 ^^ l.2))).2.1,
        (semC ls (ls.map (fun l => σ l.1) ++ L) (c || (σ l.1 ^^ l.2))).2.2) = _
    rw [ih]
    simp only [List.map_cons, List.any_cons, litVal, Bool.or_assoc]

theorem semF_sigma (σ : ℕ → Bool) : ∀ (φ : List (List (ℕ × Bool))) (L : List Bool) (k : Bool),
    semF φ ((φ.flatten).map (fun l => σ l.1) ++ L) k =
      ((φ.flatten).map (fun l => (l.1, σ l.1)),
        k && φ.all (fun cl => cl.any (fun l => litVal σ l)))
  | [], L, k => by
    simp only [semF, List.flatten_nil, List.map_nil, List.all_nil, Bool.and_true]
  | cl :: φ, L, k => by
    have e : ((cl :: φ).flatten).map (fun l => σ l.1) ++ L =
        cl.map (fun l => σ l.1) ++ ((φ.flatten).map (fun l => σ l.1) ++ L) := by
      simp only [List.flatten_cons, List.map_append, List.append_assoc]
    rw [e]
    simp only [semF, semC_sigma, semF_sigma σ φ, List.flatten_cons, List.map_append, List.all_cons,
      Bool.false_or, Bool.and_assoc]

theorem consistent_map (σ : ℕ → Bool) (φ : List (List (ℕ × Bool))) :
    Consistent ((φ.flatten).map (fun l => (l.1, σ l.1))) := by
  intro r hr r' hr' h
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hr
  obtain ⟨l', -, rfl⟩ := List.mem_map.1 hr'
  simp only at h ⊢
  rw [h]

theorem lits_len : ∀ cl : List (ℕ × Bool), cl.length ≤ (cl.flatMap litBits).length
  | [] => by simp
  | l :: ls => by
    have ih := lits_len ls
    have h1 : 1 ≤ (litBits l).length := by
      simp only [litBits, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem flatten_len_le : ∀ φ : List (List (ℕ × Bool)), (φ.flatten).length ≤ (formulaBits φ).length
  | [] => by simp [formulaBits]
  | cl :: φ => by
    have ih := flatten_len_le φ
    have hc := lits_len cl
    rw [Dfa.formulaBits_cons, Dfa.clauseBits_append, List.flatten_cons]
    simp only [List.length_append, List.length_cons]
    omega

/-! #### Soundness -/

theorem semC_sound : ∀ (cl : List (ℕ × Bool)) (L : List Bool) (c : Bool),
    (semC cl L c).2.2 = true →
      c = true ∨ ∃ l ∈ cl, ∃ b, (l.1, b) ∈ (semC cl L c).1 ∧ (b ^^ l.2) = true
  | [], L, c, h => Or.inl h
  | l :: ls, L, c, h => by
    have h' : (semC ls L.tail (c || (L.head?.getD false ^^ l.2))).2.2 = true := h
    rcases semC_sound ls L.tail _ h' with hc | ⟨l', hl', b, hb, hv⟩
    · rw [Bool.or_eq_true] at hc
      rcases hc with hc | hv
      · exact Or.inl hc
      · exact Or.inr ⟨l, List.mem_cons_self, L.head?.getD false, List.mem_cons_self, hv⟩
    · exact Or.inr ⟨l', List.mem_cons_of_mem _ hl', b, List.mem_cons_of_mem _ hb, hv⟩

theorem semF_k : ∀ (φ : List (List (ℕ × Bool))) (L : List Bool) (k : Bool),
    (semF φ L k).2 = true → k = true
  | [], L, k, h => h
  | cl :: φ, L, k, h => by
    have h' : (semF φ (semC cl L false).2.1 (k && (semC cl L false).2.2)).2 = true := h
    have hk := semF_k φ _ _ h'
    rw [Bool.and_eq_true] at hk
    exact hk.1

theorem semF_sound : ∀ (φ : List (List (ℕ × Bool))) (L : List Bool) (k : Bool),
    (semF φ L k).2 = true →
      ∀ cl ∈ φ, ∃ l ∈ cl, ∃ b, (l.1, b) ∈ (semF φ L k).1 ∧ (b ^^ l.2) = true
  | [], L, k, _, cl, hcl => by simp at hcl
  | cl :: φ, L, k, h, cl', hcl' => by
    have h' : (semF φ (semC cl L false).2.1 (k && (semC cl L false).2.2)).2 = true := h
    have hk := semF_k φ _ _ h'
    rw [Bool.and_eq_true] at hk
    rcases List.mem_cons.mp hcl' with heq | hmem
    · rw [heq]
      rcases semC_sound cl L false hk.2 with hf | ⟨l, hl, b, hb, hv⟩
      · exact absurd hf Bool.false_ne_true
      · exact ⟨l, hl, b, List.mem_append_left _ hb, hv⟩
    · obtain ⟨l, hl, b, hb, hv⟩ := semF_sound φ _ _ h' cl' hmem
      exact ⟨l, hl, b, List.mem_append_right _ hb, hv⟩

/-- The assignment read from records: the value of the first record of each variable. -/
def sigOf (rs : List (ℕ × Bool)) (v : ℕ) : Bool :=
  ((rs.find? (fun r => decide (r.1 = v))).map Prod.snd).getD false

theorem sigOf_spec (rs : List (ℕ × Bool)) (hc : Consistent rs) :
    ∀ r ∈ rs, sigOf rs r.1 = r.2 := by
  intro r hr
  unfold sigOf
  cases hf : rs.find? (fun r' => decide (r'.1 = r.1)) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf r hr
    simp at this
  | some r0 =>
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    have := hc r0 hm r hr hp
    simpa using this

/-! #### The verifier -/

theorem split_pair (x w : List Bool) :
    (split (pairBits x w) []).1.reverse = x ∧ (split (pairBits x w) []).2 = w := by
  have e : pairBits x w = x.flatMap (fun b => [true, b]) ++ false :: w := by
    simp [pairBits]
  rw [e, split_pairs]
  simp

theorem dfa_split : ∀ (I acc : List Bool) (q : St),
    dfaRun q (split I acc).1.reverse = splitQ I (dfaRun q acc.reverse)
  | true :: b :: I, acc, q => by
    show dfaRun q (split I (b :: acc)).1.reverse = splitQ I (dfaStep (dfaRun q acc.reverse) b)
    rw [dfa_split I (b :: acc) q, List.reverse_cons, Dfa.dfaRun_append]
    rfl
  | [true], acc, q => by
    show dfaRun q (false :: acc).reverse = dfaStep (dfaRun q acc.reverse) false
    rw [List.reverse_cons, Dfa.dfaRun_append]
    rfl
  | false :: I, acc, q => rfl
  | [], acc, q => rfl

theorem stage1_pair (x w : List Bool) :
    stage1 (pairBits x w) =
      bif decide (dfaRun St.A x = St.A) && (mproc x w false true).2
      then (mproc x w false true).1 else badBits := by
  have h := dfa_split (pairBits x w) [] St.A
  have hq : splitQ (pairBits x w) St.A = dfaRun St.A x :=
    h.symm.trans (congrArg (dfaRun St.A) (split_pair x w).1)
  have h1 := (split_pair x w).1
  have h2 := (split_pair x w).2
  simp only [stage1, hq, h1, h2]

theorem badBits_eq : badBits = recsBits [(0, false), (0, true)] := by
  simp [badBits, recsBits, natBits]

theorem badBits_inconsistent : ¬ Consistent [(0, false), (0, true)] := by
  intro h
  have := h (0, false) (by simp) (0, true) (by simp) rfl
  simp at this

/-! #### Records with names -/

theorem cpLit_wf : ∀ X : List Bool, ∃ ds, (cpLit X).1 = encName ds
  | true :: d :: X => by
    obtain ⟨ds, h⟩ := cpLit_wf X
    exact ⟨d :: ds, by show true :: d :: (cpLit X).1 = true :: d :: encName ds; rw [h]⟩
  | [true] => ⟨[false], rfl⟩
  | false :: _ :: _ => ⟨[], rfl⟩
  | [false] => ⟨[], rfl⟩
  | [] => ⟨[], rfl⟩

theorem mproc_wf (n : ℕ) : ∀ (X L : List Bool) (c k : Bool), X.length ≤ n →
    ∃ rs, encRaw rs = (mproc X L c k).1 := by
  induction n with
  | zero =>
    intro X L c k hX
    rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0), mproc_nil]
    exact ⟨[], rfl⟩
  | succ n ih =>
    intro X L c k hX
    rcases X with _ | ⟨_ | _, X⟩
    · rw [mproc_nil]
      exact ⟨[], rfl⟩
    · rw [mproc_false]
      exact ih X L false (k && c) (by simp at hX; omega)
    · rw [mproc_true_fst]
      obtain ⟨ds, hds⟩ := cpLit_wf X
      obtain ⟨rs, hrs⟩ := ih (cpLit X).2.2 L.tail (c || (L.head?.getD false ^^ (cpLit X).2.1)) k
        (le_trans (cpLit_len X) (by simp at hX; omega))
      refine ⟨(ds, L.head?.getD false) :: rs, ?_⟩
      show encName ds ++ L.head?.getD false :: encRaw rs = _
      rw [hds, hrs]

theorem cond_wf (b : Bool) (x : List Bool) (hx : ∃ rs, encRaw rs = x) :
    ∃ rs, encRaw rs = (bif b then x else badBits) := by
  cases b
  · exact ⟨[([], false), ([], true)], rfl⟩
  · exact hx

/-- The output of the first stage encodes a list of records with names. -/
theorem stage1_wf (z : List Bool) : ∃ rs, encRaw rs = stage1 z :=
  cond_wf _ _ (mproc_wf _ (split z []).1.reverse (split z []).2 false true le_rfl)

/-- The records with names written by the first stage. -/
noncomputable def gRaw (z : List Bool) : List (List Bool × Bool) := (stage1_wf z).choose

theorem gRaw_spec (z : List Bool) : encRaw (gRaw z) = stage1 z := (stage1_wf z).choose_spec

/-- A machine computing `f` computes every `g` with `encRaw (g x) = f x`. -/
theorem retarget {g : List Bool → List (List Bool × Bool)} {f : List Bool → List Bool}
    (hfg : ∀ x, encRaw (g x) = f x)
    (m : Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding f) :
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding encRaw g) :=
  ⟨{ tm := m.tm, inputAlphabet := m.inputAlphabet, outputAlphabet := m.outputAlphabet,
     time := m.time,
     outputsFun := fun a => by
       rw [hfg a]
       exact m.outputsFun a }⟩

/-- The bits of a variable. -/
def bitsOf (v : ℕ) : List Bool := (Nat.digits 2 v).map (fun d => decide (d = 1))

/-- Records with variables as records with names. -/
def rawOf (rs : List (ℕ × Bool)) : List (List Bool × Bool) :=
  rs.map (fun r => (bitsOf r.1, r.2))

theorem pairs_encName : ∀ ds : List ℕ,
    Dfa.digitPairs ds ++ [false] = encName (ds.map (fun d => decide (d = 1)))
  | [] => rfl
  | d :: ds => by
    rw [Dfa.digitPairs_cons]
    show true :: decide (d = 1) :: (Dfa.digitPairs ds ++ [false]) =
      true :: decide (d = 1) :: encName (ds.map (fun d => decide (d = 1)))
    rw [pairs_encName ds]

theorem natBits_encName (v : ℕ) : natBits v = encName (bitsOf v) :=
  (natBits_eq v).trans (pairs_encName _)

theorem recsBits_rawOf : ∀ rs : List (ℕ × Bool), recsBits rs = encRaw (rawOf rs)
  | [] => rfl
  | r :: rs => by
    show natBits r.1 ++ r.2 :: recsBits rs = encName (bitsOf r.1) ++ r.2 :: encRaw (rawOf rs)
    rw [natBits_encName, recsBits_rawOf rs]

theorem encName_prefix : ∀ (ds ds' t t' : List Bool), encName ds ++ t = encName ds' ++ t' →
    ds = ds' ∧ t = t'
  | [], [], t, t', h => by
    have h' : false :: t = false :: t' := h
    exact ⟨rfl, (List.cons.inj h').2⟩
  | [], d' :: ds', t, t', h => by
    have h' : false :: t = true :: d' :: (encName ds' ++ t') := h
    exact absurd (List.cons.inj h').1 (by decide)
  | d :: ds, [], t, t', h => by
    have h' : true :: d :: (encName ds ++ t) = false :: t' := h
    exact absurd (List.cons.inj h').1 (by decide)
  | d :: ds, d' :: ds', t, t', h => by
    have h' : true :: d :: (encName ds ++ t) = true :: d' :: (encName ds' ++ t') := h
    obtain ⟨-, h2⟩ := List.cons.inj h'
    obtain ⟨hd, h3⟩ := List.cons.inj h2
    obtain ⟨hds, ht⟩ := encName_prefix ds ds' t t' h3
    exact ⟨by rw [hd, hds], ht⟩

theorem encName_ne (t : List Bool) (ds : List Bool) : encName ds ++ t ≠ [] := by
  cases ds <;> simp [encName]

theorem encRaw_inj : ∀ a b : List (List Bool × Bool), encRaw a = encRaw b → a = b
  | [], [], _ => rfl
  | [], r :: b, h => absurd h.symm (encName_ne (r.2 :: encRaw b) r.1)
  | r :: a, [], h => absurd h (encName_ne (r.2 :: encRaw a) r.1)
  | r :: a, r' :: b, h => by
    obtain ⟨h1, h2⟩ := encName_prefix r.1 r'.1 (r.2 :: encRaw a) (r'.2 :: encRaw b) h
    obtain ⟨h3, h4⟩ := List.cons.inj h2
    have hr : r = r' := Prod.ext h1 h3
    rw [hr, encRaw_inj a b h4]

theorem bitsOf_inj {v v' : ℕ} (h : bitsOf v = bitsOf v') : v = v' := by
  have h2 : natBits v ++ [] = natBits v' ++ [] := by
    rw [natBits_encName, natBits_encName, h]
  exact (Dfa.nat_prefix h2).1

theorem rawOf_consistent (rs : List (ℕ × Bool)) (h : Consistent rs) :
    ConsistentRaw (rawOf rs) := by
  intro x hx y hy he
  unfold rawOf at hx hy
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hy
  exact h r hr r' hr' (bitsOf_inj he)

theorem consistent_of_rawOf (rs : List (ℕ × Bool)) (h : ConsistentRaw (rawOf rs)) :
    Consistent rs := by
  intro r hr r' hr' he
  have := h (bitsOf r.1, r.2) (List.mem_map_of_mem (f := fun r : ℕ × Bool => (bitsOf r.1, r.2)) hr)
    (bitsOf r'.1, r'.2) (List.mem_map_of_mem (f := fun r : ℕ × Bool => (bitsOf r.1, r.2)) hr')
    (show bitsOf r.1 = bitsOf r'.1 by rw [he])
  exact this

/-- The records written when the input is rejected. -/
def badRaw : List (List Bool × Bool) := [([], false), ([], true)]

theorem badRaw_inconsistent : ¬ ConsistentRaw badRaw := by
  intro h
  have := h ([], false) (by simp [badRaw]) ([], true) (by simp [badRaw]) rfl
  simp at this

/-- `SAT ∈ NP` from the consistency checker. -/
theorem sat_in_np_of_parts
    (hchk : ∃ chk : List (List Bool × Bool) → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encRaw boolEncoding chk) ∧
        ∀ rs : List (List Bool × Bool), chk rs = true ↔ ConsistentRaw rs) :
    InNP SatLang := by
  obtain ⟨chk, ⟨mc⟩, hc⟩ := hchk
  obtain ⟨ms⟩ := SatStage1.computable
  obtain ⟨mg⟩ := retarget gRaw_spec ms
  refine ⟨{z | chk (gRaw z) = true}, Polynomial.X,
    ⟨chk ∘ gRaw, fun z => Iff.rfl, Turing.TM2ComputableInPolyTime.comp_of_polytime mg mc⟩, ?_⟩
  intro x
  simp only [Polynomial.eval_X, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨φ, rfl, σ, hσ⟩
    refine ⟨(φ.flatten).map (fun l => σ l.1), ?_, ?_⟩
    · rw [List.length_map]
      exact flatten_len_le φ
    · have hall : (φ.all (fun cl => cl.any (fun l => litVal σ l))) = true := by
        simp only [List.all_eq_true, List.any_eq_true]
        intro cl hcl
        exact hσ cl hcl
      have hst : stage1 (pairBits (formulaBits φ) ((φ.flatten).map (fun l => σ l.1))) =
          encRaw (rawOf ((φ.flatten).map (fun l => (l.1, σ l.1)))) := by
        rw [stage1_pair, mproc_formula]
        have hs := semF_sigma σ φ [] true
        rw [List.append_nil] at hs
        rw [hs, Dfa.run_formulaBits, hall, ← recsBits_rawOf]
        all_goals rfl
      have hg : gRaw (pairBits (formulaBits φ) ((φ.flatten).map (fun l => σ l.1))) =
          rawOf ((φ.flatten).map (fun l => (l.1, σ l.1))) :=
        encRaw_inj _ _ ((gRaw_spec _).trans hst)
      rw [hg]
      exact (hc _).2 (rawOf_consistent _ (consistent_map σ φ))
  · rintro ⟨w, -, hw⟩
    cases hb : (decide (dfaRun St.A x = St.A) && (mproc x w false true).2) with
    | false =>
      exfalso
      have hst : stage1 (pairBits x w) = encRaw badRaw := by
        rw [stage1_pair, hb]
        all_goals rfl
      have hg : gRaw (pairBits x w) = badRaw := encRaw_inj _ _ ((gRaw_spec _).trans hst)
      rw [hg] at hw
      exact badRaw_inconsistent ((hc _).1 hw)
    | true =>
      have hb2 := hb
      rw [Bool.and_eq_true, decide_eq_true_eq] at hb2
      obtain ⟨φ, rfl⟩ := (Dfa.accepts_iff x).1 hb2.1
      have hst : stage1 (pairBits (formulaBits φ) w) = encRaw (rawOf (semF φ w true).1) := by
        rw [stage1_pair, hb, mproc_formula, ← recsBits_rawOf]
        all_goals rfl
      have hg : gRaw (pairBits (formulaBits φ) w) = rawOf (semF φ w true).1 :=
        encRaw_inj _ _ ((gRaw_spec _).trans hst)
      rw [hg] at hw
      have hcons : Consistent (semF φ w true).1 := consistent_of_rawOf _ ((hc _).1 hw)
      rw [mproc_formula] at hb2
      refine ⟨φ, rfl, sigOf (semF φ w true).1, ?_⟩
      intro cl hcl
      obtain ⟨l, hl, b, hmem, hv⟩ := semF_sound φ w true hb2.2 cl hcl
      refine ⟨l, hl, ?_⟩
      show (sigOf (semF φ w true).1 l.1 ^^ l.2) = true
      have hs := sigOf_spec _ hcons (l.1, b) hmem
      simp only at hs
      rw [hs]
      exact hv

end PNPMission.Link.SatProof
