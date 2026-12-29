module

public import Transmission

@[expose] public section

noncomputable section
namespace Split3.Gauge
open FibReal Filter FibTree
open scoped Topology ContDiff
variable {I E : Type} [DecidableEq E] {G : E → I × I} {ad : E} {A B C D T : I}

structure Pack (n : ℕ) (G : E → I × I) (A B C D T : I) (p : Branch n → X I) : Prop where
  rig : ∀ i, Rigid G (p i) A
  piv : ∀ i, Split3.Pivot (ray A B (p i)) (ray A C (p i)) (ray A D (p i)) (ray A T (p i))
  state : ∀ i, Align (ray A B (p i)) (ray A C (p i)) ↔ FibTree.aligned i.val = true
  inject : ∀ i, Function.Injective (p i)
  shared : ∀ i j e, FibReal.sq (edge G e (p i)) = FibReal.sq (edge G e (p j))
  separate : Function.Injective (fun i => signature (p i))

omit [DecidableEq E] in
theorem Pack.flip {n} {p : Branch n → X I} (s : Pack n G A B C D T p) :
    Pack n G A B C T D p :=
  ⟨s.rig,fun i => (s.piv i).swap,s.state,s.inject,s.shared,s.separate⟩

def tariff (G : E → I × I) (ad : E) (A B C D : I) (p : X I) (h : ℝ) :
    E ⊕ Fin 3 → ℝ
  | .inl e => if e = ad then h^2 else FibReal.sq (edge G e p)
  | .inr i =>
      if i = 0 then FibReal.sq (ray A B p) - h^2
      else if i = 1 then FibReal.sq (ray A C p) - h^2
      else FibReal.sq (ray A D p) + h^2

theorem tariff_eq {n} {p : Branch n → X I} (s : Pack n G A B C D T p)
    (inc : Incidence G ad A B C D T) (i j : Branch n) (h : ℝ) (e : E ⊕ Fin 3) :
    tariff G ad A B C D (p i) h e = tariff G ad A B C D (p j) h e := by
  have eq {a b : I} {f : E} (hf : Touch G f a b) :
      FibReal.sq (ray a b (p i)) = FibReal.sq (ray a b (p j)) := by
    rw [←hf.sq,←hf.sq,s.shared i j f]
  obtain ⟨_,_,u⟩ := inc.ab
  obtain ⟨_,_,v⟩ := inc.ac
  cases e with
  | inl f => simp only [tariff,s.shared i j f]
  | inr l => simp only [tariff,eq u,eq v,eq inc.release]

def place (A : I) (z : ℝ → X I) (c : Chart) (h a : ℝ) :=
  extend (z (h*a)) A (h • sol (c.w (h*a)) (c.t (h*a)) a)

variable [Fintype I] [Fintype E] {p : X I} {z : ℝ → X I} {c : Chart}
    {h a : ℝ} {tag : Bool}
    {count : Fintype.card E+6=3*Fintype.card I}
    {inc : Incidence G ad A B C D T} {rig : Rigid G p A}
    {piv : Split3.Pivot (ray A B p) (ray A C p) (ray A D p) (ray A T p)}

omit [DecidableEq E] [Fintype I] [Fintype E] in
theorem new_ray (p : X I) (y : V) (b : I) :
    ray none (some b) (extend p A y) = ray A b p - y := by
  simp [ray,extend,sub_sub]

omit [DecidableEq E] [Fintype I] [Fintype E] in
theorem parent_ray (p : X I) (y : V) :
    ray none (some A) (extend p A y) = 0-y := by rw [new_ray]; simp [ray]

theorem state_step (rel : (mkParent count inc rig piv).Rel c z)
    (hc : c.Child tag h a) :
    let q := place A z c h a
    Split3.Pivot (ray none (some A) q) (ray none (some D) q)
      (ray none (some B) q) (ray none (some C) q) ∧
    (Align (ray none (some A) q) (ray none (some D) q) ↔ tag = true) := by
  obtain ⟨_,_,_,hu,hv,hw,_⟩ := rel
  obtain ⟨_,_,_,_,_,_,hp,hs⟩ := hc
  dsimp only [mkParent] at hu hv hw
  simp only [place,parent_ray,new_ray,hu,hv,hw,Function.comp_apply] at hp hs ⊢
  exact ⟨hp,hs⟩

set_option maxHeartbeats 800000 in
theorem lengths_step (rel : (mkParent count inc rig piv).Rel c z)
    (hs : Simple (mkParent count inc rig piv).F (h*a) (z (h*a)))
    (hc : c.Child tag h a) (e : E ⊕ Fin 3) :
    FibReal.sq (edge (nextG G ad A B C D) e (place A z c h a)) = tariff G ad A B C D p h e := by
  obtain ⟨e0,_,_,hu,hv,hw,_⟩ := rel
  obtain ⟨_,_,_,⟨hy,_,_,hd⟩,hb,hc',_,_⟩ := hc
  dsimp only [mkParent] at hu hv hw e0
  simp only [hu,hv,hw,Chart.W,Function.comp_apply,e0] at hy hd hb hc'
  cases e with
  | inl f =>
    by_cases fe : f = ad
    · subst f
      have ha : Touch (nextG G ad A B C D) (.inl ad) none (some A) := Or.inl (by simp [nextG])
      rw [ha.sq,place,parent_ray,tariff,ite_eq_left rfl]
      unfold FibReal.sq
      rw [sub_dot,zero_dot,dot_sub,dot_zero,zero_sub,zero_sub,neg_neg]
      simpa only [hw,Function.comp_apply] using hy
    · have eq := congrFun (congrArg Prod.fst hs.1) f
      change FibReal.sq (edge G f (z (h*a))) -
        (FibReal.sq (edge G f p) + if f = ad then 2*(h*a) else 0) = 0 at eq
      rw [ite_eq_right fe,add_zero] at eq
      simp only [edge,place,nextG,ite_eq_right fe,extend,tariff]
      exact sub_eq_zero.mp eq
  | inr l =>
    by_cases d : l = 0
    · have he : Touch (nextG G ad A B C D) (.inr l) none (some B) := Or.inl (by simp [nextG,d])
      rw [he.sq,place,new_ray,tariff,ite_eq_left d]
      simpa only [FibReal.sq,hw,Function.comp_apply] using hb
    by_cases f : l = 1
    · have he : Touch (nextG G ad A B C D) (.inr l) none (some C) := Or.inl (by simp [nextG,f])
      rw [he.sq,place,new_ray,tariff,ite_eq_right d,ite_eq_left f]
      simpa only [FibReal.sq,hw,Function.comp_apply] using hc'
    · have he : Touch (nextG G ad A B C D) (.inr l) none (some D) := Or.inl (by simp [nextG,d,f])
      rw [he.sq,place,new_ray,tariff,ite_eq_right d,ite_eq_right f]
      simpa only [FibReal.sq,hw,Function.comp_apply] using hd
end Split3.Gauge
