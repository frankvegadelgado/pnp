module

public import PNP

public section

namespace PNP.Public

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

abbrev Clause (V : Type*) := PNP.OrXor.Clause V

def Distinct (c : Clause V) : Prop := PNP.OrXor.Distinct c

def orOpt (φ : List (Clause V)) : ℕ := PNP.OrXor.orOpt φ

def oxOpt (ψ : List (Clause W)) : ℕ := PNP.OrXor.oxOpt ψ

def Identity (φ : List (Clause V)) (ψ : List (Clause W)) : Prop := PNP.OrXor.Identity φ ψ

def Yes (φ : List (Clause V)) : Prop := PNP.OrXor.Yes φ

def No (φ : List (Clause V)) : Prop := PNP.OrXor.No φ

def rep3 (φ : List (Clause V)) : List (Clause V) := PNP.OrXor.rep3 φ

theorem three_mul_le_oxOpt (ψ : List (Clause W)) (h : ∀ c ∈ ψ, Distinct c) :
    3 * ψ.length ≤ 4 * oxOpt ψ :=
  PNP.OrXor.three_mul_le_oxOpt ψ h

theorem decide_promise (φ : List (Clause V)) (ψ : List (Clause W))
    (hid : Identity (rep3 φ) ψ) (hψ : ∀ c ∈ ψ, Distinct c) :
    (Yes φ → (rep3 φ).length ≤ 3 * ψ.length) ∧ (No φ → ¬ (rep3 φ).length ≤ 3 * ψ.length) :=
  PNP.OrXor.decide_promise φ ψ hid hψ

end PNP.Public
