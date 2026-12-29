module

public import CanonicalBound
public import Normalize
public import Stress
public import FullRank

@[expose] public section

noncomputable section
namespace FibAffine.Canonical
open FibEdges
variable (w : List Pivot.Lettre) (p : ℕ)

abbrev Ed (w : List Pivot.Lettre) (p : ℕ) := {e // e ∈ full w p}

theorem fit (e : Ed w p) : e.val.1 < nbase w+p ∧ e.val.2 < nbase w+p :=
  (full_join_simple (fibonacci w).1 p).1 _ e.property

def bars (e : Ed w p) : Vt w p × Vt w p :=
  (⟨e.val.1,(fit w p e).1⟩,⟨e.val.2,(fit w p e).2⟩)

theorem bar_ends (e) : adj w p (bars w p e).1 (bars w p e).2 := by
  have he := (full_join_simple (fibonacci w).1 p).2.2 _ e.property
  change key e.val.1 e.val.2 ∈ full w p
  rw [key,max_eq_left he.le,min_eq_right he.le,Prod.mk.eta]
  exact e.property

theorem bar_covers (i j) (h : adj w p i j) :
    ∃ e, bars w p e = (i,j) ∨ bars w p e = (j,i) := by
  refine ⟨⟨key i.val j.val,h⟩,?_⟩
  rcases le_total i.val j.val with l|l
  · right
    apply Prod.ext <;> apply Fin.ext <;> simp [bars,key,max_eq_right l,min_eq_left l]
  · left
    apply Prod.ext <;> apply Fin.ext <;> simp [bars,key,max_eq_left l,min_eq_right l]

theorem square {K : Type} [Fintype K] (dim : Fintype.card K = 3+p) :
    2 * Fintype.card (Ed w p) + Fintype.card K * (Fintype.card K + 1) =
      2 * (Fintype.card K * Fintype.card (Vt w p)) := by
  have nc : Fintype.card (Ed w p) = (full w p).length := by
    calc
      _ = (full w p).toFinset.card :=
        by
          rw [←Fintype.card_coe]
          apply Fintype.card_congr
          exact Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm)
      _ = _ := List.toFinset_card_of_nodup (full_join_simple (fibonacci w).1 p).2.1
  rw [nc,dim,Fintype.card_fin]
  exact maxwell w p

variable {K N : Type} [Fintype K] [DecidableEq K]
def Regular (x : Vt w p → R K) := Function.Surjective (FibAffine.deriv (bars w p) x)

omit [DecidableEq K] in
theorem independent {x : Vt w p → R K} (hr : Regular w p x) :
    AffineIndependent ℝ (fixedPos w p x) :=
  clique_independent hr (Subtype.val : A w p → Vt w p) Subtype.val_injective
    (fun i j h => bar_covers w p _ _ (clique w p i j h))

omit [DecidableEq K] in
theorem reg_of_rigid (dim : Fintype.card K = 3+p)
    {x : Vt w p → R K} (h : FibAffine.Rigid (adj w p) x) :
    Regular w p x := full_rank (bar_covers w p) h (square w p dim)

structure OrbitFamily (x : N → Vt w p → R K) : Prop where
  rig : ∀ i, FibAffine.Rigid (adj w p) (x i)
  sep : ∀ i j, FibLift.Proper (x i) (x j) → i=j
  inj : ∀ i, Function.Injective (x i)
  same : ∀ i j a b, adj w p a b →
    FibLift.len (x i a) (x i b) = FibLift.len (x j a) (x j b)

theorem fix_all (dim : Fintype.card K = 3+p) {x : N → Vt w p → R K}
    (h : OrbitFamily w p x) (u : N) :
    ∃ z, Family w p (x u) z ∧ ∀ i : N, FibLift.Proper (x i) (z i) := by
  let : Nonempty (A w p) := ⟨origin w p⟩
  have same (i : N) (a b : A w p) :
      FibLift.len (x i a) (x i b) = FibLift.len (x u a) (x u b) := by
    by_cases he : a=b
    · simp [he,FibLift.len]
    · exact h.same i u _ _ (clique w p a b he)
  choose z hz he hr hp using fun i => FibLift.normalize (x i)
    (Subtype.val : A w p → Vt w p) (fixedPos w p (x u))
    ((anchors w p).trans dim.symm) (same i) (h.rig i)
  refine ⟨z,⟨hz,fun i a b hab => (he i a b).trans (h.same i u a b hab),hr,
    independent w p (reg_of_rigid w p dim (h.rig u)),?_⟩,hp⟩
  intro i j e
  exact h.sep i j ((hp i).same_image (e.symm ▸ hp j))

theorem sharp_upper [Fintype N] (dim : Fintype.card K = 3+p)
    {x : N → Vt w p → R K} (h : OrbitFamily w p x) :
    Fintype.card N ≤ System.fibNumber w := by
  by_cases hn : Nonempty N
  · obtain ⟨u⟩ := hn
    obtain ⟨_,f,_⟩ := fix_all w p dim h u
    exact upper_bound w p dim f
  · let := not_nonempty_iff.mp hn
    simp

theorem rigidity_saturation (dim : Fintype.card K = 3+p)
    {x : FibTree.Branch w.length → Vt w p → R K} (h : OrbitFamily w p x) :
    ∀ u, ∃ z, Family w p (x u) z ∧ (∀ i, FibLift.Proper (x i) (z i)) ∧
    ∀ y, Valid y → (system w p (x u)).projective y = 0 →
      ∃ n, ∀ i, t (y i) ≠ 0 ∧
        ∀ j, y i j = t (y i) * embed (System.root (freePos w p (z n))) i j := by
  intro u
  obtain ⟨z,hf,hp⟩ := fix_all w p dim h u
  have eq : Fintype.card (FibTree.Branch w.length) = System.fibNumber w :=
    (FibTree.card_degree w p).trans (product_fibonacci w p)
  exact ⟨z,hf,hp,fun _ hy hz => exhaustive w p dim hf eq hy hz⟩
end FibAffine.Canonical
