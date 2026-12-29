module

public import CanonicalCoordinates
public import ExactBound

@[expose] public section

noncomputable section
namespace FibAffine.Canonical

variable {K N : Type} [Fintype K] [Fintype N]
variable (w : List Pivot.Lettre) (p : ℕ)

structure Family (y : Vt w p → R K) (z : N → Vt w p → R K) : Prop where
  fixed : ∀ n (i : A w p), z n i.val = y i.val
  same : ∀ n i j, adj w p i j → FibLift.len (z n i) (z n j) = FibLift.len (y i) (y j)
  rig : ∀ n, FibAffine.Rigid (adj w p) (z n)
  ai : AffineIndependent ℝ (fixedPos w p y)
  inj : Function.Injective z

omit [Fintype N] in
theorem Family.inj_free {y : Vt w p → R K} {z : N → Vt w p → R K} (f : Family w p y z) :
    Function.Injective (fun n => freePos w p (z n)) := by
  intro i j h
  exact f.inj (free_separates w p (fun a => (f.fixed i a).trans (f.fixed j a).symm) h)

theorem upper_bound (dim : Fintype.card K = 3+p)
    {y : Vt w p → R K} {z : N → Vt w p → R K} (f : Family w p y z) :
    Fintype.card N ≤ System.fibNumber w := by
  have work (n) := transfer w p dim y (z n) (f.same n) (f.fixed n) (f.rig n) f.ai
  exact (system_layout w p y).upper_bound (dim.trans (Nat.add_comm _ _)) (edge_count w p dim)
    (f.inj_free w p) (fun n => (work n).1) (fun n => (work n).2)

theorem exhaustive (dim : Fintype.card K = 3+p)
    {y : Vt w p → R K} {z : N → Vt w p → R K} (f : Family w p y z)
    (count : Fintype.card N = System.fibNumber w)
    {x : Proj K (I w)} (hx : Valid x) (hz : (system w p y).projective x = 0) :
    ∃ n, ∀ i, t (x i) ≠ 0 ∧
      ∀ j, x i j = t (x i) * embed (System.root (freePos w p (z n))) i j := by
  have work (n) := transfer w p dim y (z n) (f.same n) (f.fixed n) (f.rig n) f.ai
  exact (system_layout w p y).exhaustive (dim.trans (Nat.add_comm _ _)) (edge_count w p dim)
    count (f.inj_free w p) (fun n => (work n).1) (fun n => (work n).2) hx hz

end FibAffine.Canonical

namespace FibAffine.Canonical
open FibEdges

theorem anchor_star_member (n : ℕ) (xs : List ℕ) (es : Edges) (i j : ℕ) :
    (i,j) ∈ star n xs es ↔ (i = n ∧ j ∈ xs) ∨ (i,j) ∈ es := by
  induction xs with
  | nil => simp [FibEdges.star]
  | cons x xs ih =>
    simp only [FibEdges.star,List.mem_cons,Prod.mk.injEq,ih]
    tauto

theorem anchor_pair (w : List Pivot.Lettre) (p i j : ℕ) (h : j < i)
    (hi : i < nbase w + p) (ib : ¬ (3 ≤ i ∧ i < nbase w)) : (i,j) ∈ full w p := by
  unfold full
  induction p with
  | zero =>
    rw [join,FibEdges.G.graph]
    apply List.mem_append_right
    simp [triangle];omega
  | succ p ih =>
    rw [join,anchor_star_member,List.mem_range]
    by_cases e : i = nbase w+p
    · exact Or.inl ⟨e,by omega⟩
    · exact Or.inr (ih (by omega))

theorem clique (w : List Pivot.Lettre) (p : ℕ) (i j : A w p) (h : i ≠ j) :
    adj w p i.val j.val := by
  have he : i.val.val ≠ j.val.val := fun e => h (Subtype.ext (Fin.ext e))
  unfold adj key
  rcases lt_or_gt_of_ne he with hlt | hgt
  · rw [max_eq_right hlt.le,min_eq_left hlt.le]
    exact anchor_pair w p _ _ hlt j.val.isLt j.property
  · rw [max_eq_left hgt.le,min_eq_right hgt.le]
    exact anchor_pair w p _ _ hgt i.val.isLt i.property

end FibAffine.Canonical
