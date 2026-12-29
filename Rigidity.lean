module

public import GaugeBars

@[expose] public section

noncomputable section
namespace Split3.Gauge
open FibReal Filter
open scoped Topology ContDiff

variable {I E : Type} {G : E → I × I} {ad : E} {A B C D T i j : I} {p q v : X I}
variable {y u : V}

theorem recenter (w : X (Option I)) (a : V)
    (hv : (fun i => w (some i) - w (some A)) - around q A a = 0)
    (hy : (w none - w (some A)) - cross a y = 0) :
    ∀ i, ray none i w = cross a (ray none i (extend q A y)) := by
  intro i
  cases i with
  | none => ext <;> simp [ray,cross]
  | some i =>
    have e : w (some i) - w (some A) = cross a (ray A i q) := congrFun (sub_eq_zero.mp hv) i
    have d := sub_eq_zero.mp hy
    change w (some i) - w none = cross a (q i - (q A+y))
    rw [show q i - (q A+y) = ray A i q-y by unfold ray;abel,
      ←cross_diff,←e,←d,sub_sub_sub_cancel_right]

variable [Fintype I] [Fintype E] [DecidableEq E]

theorem rigid_next {k : ℝ} (hs : Simple (system G p A B D ad) k q)
    (nd : ¬ Align (ray A B q) (ray A C q))
    (kill : ∀ v u, Lin G ad A B C D q y v u → torque p A B D v = 0 → v = 0 ∧ u = 0) :
    Rigid (nextG G ad A B C D) (extend q A y) none := by
  intro w hw
  obtain ⟨a,ha⟩ := gauge_rotation hs nd (fun i => w (some i) - w (some A))
  have l := lin_of_flex A B C D ad q y w hw
  obtain ⟨hv,hy⟩ := kill _ _ (l.adjust a) ha
  exact ⟨a,recenter w a hv hy⟩

set_option maxHeartbeats 1500000 in
theorem rigid_child (count : Fintype.card E + 6 = 3 * Fintype.card I)
    (inc : Incidence G ad A B C D T) (rig : Rigid G p A)
    (piv : Pivot (ray A B p) (ray A C p) (ray A D p) (ray A T p))
    {c : Chart} {z : ℝ → X I} (rel : (mkParent count inc rig piv).Rel c z) :
    ∀ᶠ k in 𝓝 (0:ℝ), ∀ h a tag, h ≠ 0 → k = h*a →
      c.Child tag h a → c.Regular h a →
      Rigid (nextG G ad A B C D)
        (extend (z (h*a)) A (h • sol (c.w (h*a)) (c.t (h*a)) a)) none := by
  have tang := Parent.tangent rel
  obtain ⟨_,_,simp,hu,hv,hw,ht⟩ := rel
  change c.u = ray A B ∘ z at hu
  change c.v = ray A C ∘ z at hv
  change c.w = ray A D ∘ z at hw
  change c.t = ray A T ∘ z at ht
  filter_upwards [tang,simp] with k tg hs
  intro h a tag hn eq ch reg
  subst k
  have zero := tg h a hn rfl reg
  have nd := ch.2.1.cross_ne
  rw [hu,hv] at nd
  refine rigid_next (p:=p) (k:=h*a) hs nd ?_
  intro v u l tor
  let dx := h⁻¹ • u
  have du : h • dx = u := smul_inv_smul₀ hn _
  have ly := l
  rw [←du] at ly
  have m := ly.motion inc
  have sy := l.system (k:=h*a) inc tor
  have hz : v = 0 ∧ dx = 0 := by
    apply zero v dx
    · simp only [mkParent,hu,hv,hw,ht,Function.comp_apply,ray_deriv]
      simpa only [hw,ht,Function.comp_apply] using m
    · simp only [mkParent,hw,Function.comp_apply,ray_deriv]
      exact sy
  exact ⟨hz.1,by rw [←du,hz.2,smul_zero]⟩

end Split3.Gauge
