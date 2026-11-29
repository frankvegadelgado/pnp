module

public import PNP

public section

namespace PNP.Public

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Indep (S : Finset V) : Prop := PNP.BipartiteCover.Indep G S

def degSum (S : Finset V) : ℕ := PNP.BipartiteCover.degSum G S

def cutSize (S : Finset V) : ℕ := PNP.BipartiteCover.cutSize G S

theorem cutSize_eq_degSum {S : Finset V} (hS : Indep G S) :
    cutSize G S = degSum G S :=
  PNP.BipartiteCover.cutSize_eq_degSum G hS

theorem lagrangian_half (μ : ℚ) (hμ : 0 < μ) {A B Ss : Finset V}
    (hA : Indep G A) (hB : Indep G B) (hS : Indep G Ss)
    (hAopt : ∀ S : Finset V, Indep G S →
      μ * (degSum G S : ℚ) - (S.card : ℚ) ≤ μ * (degSum G A : ℚ) - (A.card : ℚ))
    (hBopt : ∀ S : Finset V, Indep G S →
      μ * (degSum G S : ℚ) - (S.card : ℚ) ≤ μ * (degSum G B : ℚ) - (B.card : ℚ))
    (hAt : A.card ≤ Ss.card) (htB : Ss.card ≤ B.card) :
    ∃ S : Finset V, Indep G S ∧ S.card ≤ Ss.card ∧ cutSize G Ss ≤ 2 * cutSize G S ∧
      (S = A ∨ (S ⊆ B ∧ S.card = Ss.card ∧
        ∀ T' : Finset V, T' ⊆ B → T'.card = Ss.card → degSum G T' ≤ degSum G S)) :=
  PNP.BipartiteCover.lagrangian_half G μ hμ hA hB hS hAopt hBopt hAt htB

end PNP.Public
