module

public import Capacity
public import Leaf
public import ProjectiveDegrees
public import SmoothFactors

@[expose] public section

noncomputable section
namespace FibAffine.System
open FibEdges FibHilbert

variable {D I J E : Type}

abbrev Slot (I : Type) := Form I ℕ ⊕ (Form I ℕ × Form I ℕ)

structure Layout [Fintype I] (G : System D I J E) (w : List Pivot.Lettre) (p : ℕ) where
  code : I → ℕ
  lab : labels w code
  L : List (Form I ℕ)
  P : Pairs I ℕ
  fresh : (inventory P L).Nodup
  degrees : (scoreFactors code P L).Perm (bezoutProduct w p)
  count : P.length + L.length = Fintype.card I * (p+4)
  row : I ⊕ E → Slot I
  single : ∀ i a, (i,a) ∈ L → ∃ u, G.SingleAt u i ∧ row u = .inl (i,a)
  double : ∀ i a j b, ((i,a),(j,b)) ∈ P → ∃ u, G.PairAt u i j ∧ row u = .inr ((i,a),(j,b))
  total : ∀ u, (∃ x ∈ L, row u = .inl x) ∨ ∃ x ∈ P, row u = .inr x

end FibAffine.System
