module

public import GaugeRotation

@[expose] public section

noncomputable section
namespace Split3.Gauge
open FibReal Filter
open scoped Topology ContDiff

variable {I E : Type} {G : E → I × I} {ad : E} {A B C D T i j : I} {p q v : X I}
variable {y u : V}

structure Lin (G : E → I × I) (ad : E) (A B C D : I) (q : X I) (y : V) (v : X I) (u : V) :
    Prop where
  center : v A = 0
  old : ∀ e, e ≠ ad → dot (edge G e q) (edge G e v) = 0
  ay : dot y u = 0
  by' : Rod (ray A B q) y (ray A B v) u
  cy : Rod (ray A C q) y (ray A C v) u
  dy : Rod (ray A D q) y (ray A D v) u

theorem Rod_swap (x y X Y : V) (h : Rod x y X Y) : Rod y x Y X := by
  simp only [Rod,sub_dot,dot_sub] at h ⊢
  linear_combination h

theorem Lin.adjust (l : Lin G ad A B C D q y v u) (a : V) :
    Lin G ad A B C D q y (v-around q A a) (u-cross a y) := by
  have rad (i : I) :
      ray A i (v-around q A a) = ray A i v - cross a (ray A i q) := by
    have e : around q A a A = 0 := by ext <;> simp [around,ray,cross]
    simp only [ray,Pi.sub_apply,e,sub_zero]
    rw [around]
    unfold ray;abel
  refine ⟨?_,?_,Oct.rot_ax a l.ay,?_,?_,?_⟩
  · ext <;> simp [l.center,around,cross,ray]
  · intro e he
    have dif : edge G e (v-around q A a) = edge G e v - edge G e (around q A a) := by
      simp only [edge,Pi.sub_apply];abel
    rw [dif,edge_rot]
    exact Oct.rot_ax a (l.old e he)
  · rw [rad];exact Oct.rot_bar a l.by'
  · rw [rad];exact Oct.rot_bar a l.cy
  · rw [rad];exact Oct.rot_bar a l.dy

theorem Lin.motion {h : ℝ} {x dx : V} (inc : Incidence G ad A B C D T)
    (l : Lin G ad A B C D q (h • x) v (h • dx)) :
    Motion (ray A B q) (ray A C q) (ray A D q) (ray A T q) x
           (ray A B v) (ray A C v) (ray A D v) (ray A T v) dx h := by
  have fixed {i j : I} (h : Fixed G ad i j) : Rod (q i) (q j) (v i) (v j) := by
    obtain ⟨e,he,ht⟩ := h
    have old := l.old e he
    rcases ht with ht|ht
    · simpa [Rod,edge,ht] using old
    · apply Rod_swap;simpa [Rod,edge,ht] using old
  have rad {i : I} (h : Fixed G ad A i) : dot (ray A i q) (ray A i v) = 0 :=
    Rod_swap _ _ _ _ (fixed h)
  have both {i j : I} (h : Fixed G ad i j) :
      Rod (ray A i q) (ray A j q) (ray A i v) (ray A j v) := by
    rw [Rod,ray_sub,ray_sub]
    exact fixed h
  exact ⟨rad inc.ab,rad inc.ac,rad inc.at',both inc.bd,both inc.cd,both inc.bt,both inc.ct,
    l.ay,l.by',l.cy,l.dy⟩

variable [DecidableEq E]

theorem lin_of_flex (A B C D : I) (ad : E) (q : X I) (y : V) (w : X (Option I))
    (hw : ∀ e, dot (edge (nextG G ad A B C D) e (extend q A y))
      (edge (nextG G ad A B C D) e w) = 0) :
    Lin G ad A B C D q y (fun i => w (some i) - w (some A)) (w none - w (some A)) := by
  have bar {i : I} {e : E ⊕ Fin 3} (he : nextG G ad A B C D e = (none,some i)) :
      Rod (ray A i q) y (w (some i)-w (some A)) (w none - w (some A)) := by
    have o := hw e
    simp only [edge,he,extend] at o
    have s := Rod_swap _ _ _ _ (show Rod (q A+y) (q i) (w none) (w (some i)) from o)
    rw [Rod,sub_sub_sub_cancel_right]
    rw [show ray A i q - y = q i - (q A+y) by unfold ray;abel]
    exact s
  refine ⟨sub_self _,?_,?_,?_,?_,?_⟩
  · intro e he
    simpa [edge,nextG,he,extend] using hw (.inl e)
  · simpa [edge,nextG,extend] using hw (.inl ad)
  · simpa only [ray,sub_self,sub_zero] using bar (i:=B) (e:=.inr 0) rfl
  · simpa only [ray,sub_self,sub_zero] using bar (i:=C) (e:=.inr 1) rfl
  · simpa only [ray,sub_self,sub_zero] using bar (i:=D) (e:=.inr 2) rfl

variable [Fintype I] [Fintype E]

theorem Lin.system {k : ℝ} (inc : Incidence G ad A B C D T)
    (l : Lin G ad A B C D q y v u) (tor : torque p A B D v = 0) :
    fderiv ℝ (system G p A B D ad) (k,q) (dot (ray A D q) (ray A D v),v) = 0 := by
  rw [derivative]
  refine Prod.ext (funext fun e => ?_) (Prod.ext l.center tor)
  change 2*dot (edge G e q) (edge G e v) -
    (if e=ad then 2*dot (ray A D q) (ray A D v) else 0) = 0
  by_cases he : e = ad
  · subst e
    rw [ite_eq_left rfl]
    rcases inc.release with hh|hh
    · simp [edge,hh,ray,sub_dot,dot_sub]
      ring
    · simp [edge,hh,ray]
  · rw [l.old e he,ite_eq_right he,mul_zero,sub_zero]

omit [Fintype I] [Fintype E] [DecidableEq E] in
theorem ray_deriv (A B : I) (q v : X I) : fderiv ℝ (ray A B) q v = ray A B v := by
  let L : X I →L[ℝ] V := (ContinuousLinearMap.proj B : X I →L[ℝ] V) - (ContinuousLinearMap.proj A : X I →L[ℝ] V)
  change fderiv ℝ L q v = L v
  rw [L.hasFDerivAt.fderiv]

end Split3.Gauge
