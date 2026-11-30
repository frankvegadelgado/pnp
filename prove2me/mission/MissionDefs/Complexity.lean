import Mathlib

namespace PNPMission

open Computability

/-- Encoding of bit strings over the alphabet `Bool` (the identity encoding). -/
def bitStringEncoding : FinEncoding (List Bool) where
  Γ := Bool
  encode := id
  decode := some
  decode_encode := fun _ => rfl
  ΓFin := inferInstanceAs (Fintype Bool)

/-- Encoding of a single bit as a one-symbol string. -/
def boolEncoding : FinEncoding Bool where
  Γ := Bool
  encode := fun b => [b]
  decode := fun l => l.head?
  decode_encode := fun _ => rfl
  ΓFin := inferInstanceAs (Fintype Bool)

/-- A function on bit strings is computable in polynomial time by a multi-stack Turing machine
(Mathlib's `Turing.TM2ComputableInPolyTime`, with the identity encoding on bit strings). -/
def PolyTimeComputable (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding f)

/-- A language `L` of bit strings is in `P`: its characteristic function is computable in
polynomial time. -/
def InP (L : Set (List Bool)) : Prop :=
  ∃ f : List Bool → Bool, (∀ x, f x = true ↔ x ∈ L) ∧
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding f)

/-- Pairing of an input `x` with a witness `w` as one bit string: every bit `b` of `x` is written
as `true, b`, then comes the separator `false`, then `w`. -/
def pairBits (x w : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false] ++ w

/-- A language `L` is in `NP`: there are a verifier language `V ∈ P` and a polynomial `p` such that
`x ∈ L` exactly when some witness `w` of length at most `p(|x|)` has `pairBits x w ∈ V`. -/
def InNP (L : Set (List Bool)) : Prop :=
  ∃ (V : Set (List Bool)) (p : Polynomial ℕ), InP V ∧
    ∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ pairBits x w ∈ V

/-- `P = NP`, as an equality of classes of languages of bit strings. -/
def PEqNP : Prop := ∀ L : Set (List Bool), InNP L ↔ InP L

end PNPMission
