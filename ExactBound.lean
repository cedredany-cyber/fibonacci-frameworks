module

public import Endpoint

@[expose] public section

noncomputable section
namespace FibAffine.System
open FibEdges FibHilbert

variable {D I J E : Type} [Fintype I] [Fintype D] [Fintype E] [DecidableEq I]
  {G : System D I J E} {w : List Pivot.Lettre} {p : ℕ}

def fibNumber (w : List Pivot.Lettre) := 2^(w.length+3)*Pivot.fib (w.length+3)

/-- Finitely many labelled affinely pinned regular solutions at one metric.
    The inputs are incidence data, dimensions and properties of each solution.
    No projective degree, genericity or matrix certificate is assumed. -/
theorem Layout.upper_bound (r : G.Layout w p) (dim : Fintype.card D = p+3)
    (count : Fintype.card E = Fintype.card I * Fintype.card D)
    {N : Type} [Fintype N] {x : N → I → R D} (hi : Function.Injective x)
    (h : ∀ i, G.Pinned (x i)) (hs : ∀ i, G.Solves (x i)) :
    Fintype.card N ≤ fibNumber w := by
  obtain ⟨H,_,hr,⟨c⟩⟩ := r.specialize dim (aff_valid (0 : X D I))
  exact G.ceiling hi h hs count (fun _ => hr _) c

theorem Layout.exhaustive (r : G.Layout w p) (dim : Fintype.card D = p+3)
    (count : Fintype.card E = Fintype.card I * Fintype.card D)
    {N : Type} [Fintype N] (size : Fintype.card N = fibNumber w)
    {x : N → I → R D} (hi : Function.Injective x)
    (h : ∀ i, G.Pinned (x i)) (hs : ∀ i, G.Solves (x i))
    {y : Proj D I} (hy : Valid y) (hz : G.projective y = 0) :
    ∃ r, ∀ i, t (y i) ≠ 0 ∧ ∀ j, y i j = t (y i)*embed (root (x r)) i j := by
  let e := (Fintype.equivFinOfCardEq size).symm
  obtain ⟨H,hh,hr,⟨c⟩⟩ := r.specialize dim hy
  obtain ⟨u,hu⟩ := G.complete (hi.comp e.injective) (fun j => h (e j))
    (fun j => hs (e j)) count (fun _ => hr _) hy hz hh c
  exact ⟨e u,hu⟩

theorem Layout.attained (r : G.Layout w p) (dim : Fintype.card D = p+3)
    (count : Fintype.card E = Fintype.card I * Fintype.card D)
    {x : FibTree.Branch w.length → I → R D} (hi : Function.Injective x)
    (h : ∀ i, G.Pinned (x i)) (hs : ∀ i, G.Solves (x i)) :
    Fintype.card (FibTree.Branch w.length) = fibNumber w ∧
    (∀ (N : Type) [Fintype N] (z : N → I → R D), Function.Injective z →
       (∀ i, G.Pinned (z i)) → (∀ i, G.Solves (z i)) → Fintype.card N ≤ fibNumber w) ∧
    ∀ y, Valid y → G.projective y = 0 → ∃ r, ∀ i, t (y i) ≠ 0 ∧
      ∀ j, y i j = t (y i)*embed (root (x r)) i j := by
  have eq : Fintype.card (FibTree.Branch w.length) = fibNumber w :=
    (FibTree.card_degree w p).trans (product_fibonacci w p)
  exact ⟨eq,fun _ _ _ a b c => r.upper_bound dim count a b c,
    fun _ hy hz => r.exhaustive dim count eq hi h hs hy hz⟩
end FibAffine.System
