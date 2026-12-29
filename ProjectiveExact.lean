module

public import Attainment

@[expose] public section

noncomputable section
namespace FibAffine.Canonical
open FibTree
variable (w : List Pivot.Lettre) (p : ℕ)

def Nroots (w : List Pivot.Lettre) (p : ℕ) :=
  let n := Fintype.card (Vt w p)
  let d := Fintype.card (Axes p)
  2^(n-d) * Pivot.fib (n-d)

theorem formula : Nroots w p = System.fibNumber w := by
  simp only [Nroots,dimension,Fintype.card_fin,FibEdges.base_vertices,System.fibNumber]
  rw [show 6+w.length+p-(3+p) = w.length+3 by omega]

theorem card_real : Fintype.card (Branch w.length) = Nroots w p := by
  rw [formula]
  exact (card_degree w p).trans (FibEdges.product_fibonacci w p)

/-- The points appearing on the list are all valid, real, simple,
    affine and separated in projective space. The pinned representatives
    are direct images of pairwise incongruent injective real frameworks.
    Every projective zero, without any regularity hypothesis, is on the list. -/
def Exhausts (x : Branch w.length → Place w p) :=
  ∀ u, ∃ z : Branch w.length → Place w p,
    let G := system w p (x u)
    let roots := fun i => System.root (freePos w p (z i))
    Family w p (x u) z ∧
    (∀ i, FibLift.Proper (x i) (z i) ∧ Function.Injective (z i)) ∧
    (∀ i, Valid (embed (roots i)) ∧ G.projective (embed (roots i)) = 0 ∧
      (fderiv ℂ G.affine (roots i)).IsInvertible) ∧
    (∀ i j, i ≠ j → Distinct (embed (roots i)) (embed (roots j))) ∧
    (∀ y, Valid y → G.projective y = 0 → ∃ n, ∀ i, t (y i) ≠ 0 ∧
       ∀ j, y i j = t (y i)*embed (roots n) i j)

theorem projective_exact {q : Data w p} {x : Branch w.length → Place w p}
    (h : RealSet w p q x) : Exhausts w p x := by
  intro u
  obtain ⟨z,f,hp,all⟩ := rigidity_saturation w p (dimension p) (h.orbits w p) u
  refine ⟨z,f,fun i => ⟨hp i,(hp i).inj (h.injective i)⟩,?_,?_,all⟩
  · intro i
    obtain ⟨k,s⟩ := transfer w p (dimension p) (x u) (z i) (f.same i)
      (f.fixed i) (f.rig i) f.ai
    refine ⟨aff_valid _,?_,(system w p (x u)).nonsingular k (edge_count w p (dimension p))⟩
    rw [System.chart]
    exact (system w p (x u)).affine_zero s
  · intro i j hn
    exact aff_dist (fun e => hn (f.inj_free w p (System.inj_root e)))

/-- Deleting an arbitrary row releases a velocity that changes precisely
    this bar to first order. Values are half squared-distance derivatives. -/
theorem remove_any {y : Place w p} (hr : Regular w p y) (e : Ed w p) :
    ∃ v, deriv (bars w p) y v e = 1 ∧ ∀ l, l ≠ e → deriv (bars w p) y v l = 0 := by
  obtain ⟨v,hv⟩ := hr (Pi.single e 1)
  exact ⟨v,by rw [hv,Pi.single_eq_same],fun l h => by rw [hv,Pi.single_eq_of_ne h]⟩

def Supported (q : Data w p) :=
  (∀ e, 0 < q e) ∧ ∃ x : Branch w.length → Place w p, RealSet w p q x ∧ Exhausts w p x

theorem support {q : Data w p} (h : Attains w p q) : Supported w p q := by
  refine ⟨positive_metric w p h,?_⟩
  obtain ⟨x,hx⟩ := h
  exact ⟨x,hx,projective_exact w p hx⟩

theorem global_upper {N : Type} [Fintype N] {x : N → Place w p} {q : Data w p}
    (h : RealSet w p q x) : Fintype.card N ≤ Nroots w p := by
  rw [formula]
  exact bound w p h

theorem saturating_open : IsOpen {q : Data w p | Supported w p q} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro q ⟨_,x,hx,_⟩
  exact (open_metric w p (q:=q) ⟨x,hx⟩).mono fun _ h => support w p h

theorem integer_saturation :
    ∃ l : Ed w p → ℕ, Function.Injective l ∧ (∀ e, 0 < l e) ∧
      Supported w p (fun e => (l e:ℝ)^2) := by
  obtain ⟨l,h₁,h₂,h₃⟩ := integer_lengths w p
  exact ⟨l,h₁,h₂,support w p h₃⟩

theorem open_lengths :
    IsOpen {l : Data w p | (∀ e, 0 < l e) ∧ Supported w p (fun e => l e ^ 2)} := by
  have pos : IsOpen {l : Data w p | ∀ e, 0 < l e} := by
    refine isOpen_iff_mem_nhds.mpr fun l hl => ?_
    exact Filter.eventually_all.mpr fun e =>
      (continuous_apply e).continuousAt.eventually (lt_mem_nhds (hl e))
  have c : Continuous (fun l : Data w p => fun e => l e ^ 2) :=
    continuous_pi fun e => (continuous_apply e).pow 2
  exact pos.inter ((saturating_open w p).preimage c)
end FibAffine.Canonical
