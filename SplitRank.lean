module

public import SplitState

@[expose] public section

namespace Split3

variable {u v w t x y U Vv W T X : V} {h a d r : ℝ}

/-- The linear equations for an infinitesimal motion of an edge between
    points p,q with velocities P,Q. -/
def Rod (p q P Q : V) : Prop := dot (p-q) (P-Q) = 0

/-- All bars in the split subconfiguration, with A fixed and y = h x,
    dy = h X. The other velocity variables U,Vv,W,T are relative to A.
    d(AD²) is not constrained. -/
structure Motion (u v w t x U Vv W T X : V) (h : ℝ) : Prop where
  au : dot u U = 0
  av : dot v Vv = 0
  atp : dot t T = 0
  uw : Rod u w U W
  vw : Rod v w Vv W
  ut : Rod u t U T
  vt : Rod v t Vv T
  ax : dot (h • x) (h • X) = 0
  ux : Rod u (h • x) U (h • X)
  vx : Rod v (h • x) Vv (h • X)
  wx : Rod w (h • x) W (h • X)

theorem motion_reduced (m : Motion u v w t x U Vv W T X h)
    (hh : h ≠ 0) (hr : dot w W = h*r) :
    dot x X = 0 ∧ dot x U + dot X u = 0 ∧ dot x Vv + dot X v = 0 ∧
    dot x W + dot X w = r ∧ dot w U + dot W u = h*r ∧
    dot w Vv + dot W v = h*r ∧ dot t U + dot T u = 0 ∧ dot t Vv + dot T v = 0 := by
  obtain ⟨hu,hv,ht,uw,vw,ut,vt,hx,ux,vx,wx⟩ := m
  rw [smul_dot,dot_smul] at hx
  have x0 := (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hh)).resolve_left hh
  simp only [Rod,sub_dot,dot_sub,smul_dot,dot_smul,hu,hv,ht,hr,x0,
    symmDot u X,symmDot v X,symmDot w X,symmDot u W,symmDot v W,
    symmDot u T,symmDot v T] at uw vw ut vt ux vx wx
  refine ⟨x0,?_,?_,?_,?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ hh; linarith only [ux]
  · apply mul_left_cancel₀ hh; linarith only [vx]
  · apply mul_left_cancel₀ hh; linarith only [wx]
  · linarith only [uw]
  · linarith only [vw]
  · linarith only [ut]
  · linarith only [vt]

/-- At the second factor the residual w − a x is the projection onto t. -/
theorem on_second (g : Data u v w t h a) (hw : dot w w = d + 2*h*a)
    (hb : Bars u v w (h • x) h d) (hs : a^2 = alt w t) :
    dot x t = 0 ∧ w = a • x + (dot w t / dot t t) • t := by
  have he := ((g.bars_iff hw).mp hb).1
  have he' : x = sol w t a := smul_right_injective V g.height he
  have hp : (a*dot w t) • x =
      dot w t • w + (a^2 - dot w w) • t := by
    rw [he']
    exact smul_inv_smul₀ (mul_ne_zero g.branch g.c) _
  have hx : dot x t = 0 := by
    have q := congrArg (fun z => dot z t) hp
    rw [smul_dot,add_dot,smul_dot,smul_dot,hs] at q
    apply mul_left_cancel₀ (mul_ne_zero g.branch g.c)
    rw [mul_zero,q]
    linear_combination -(alt_identity w t g.tt_ne)
  refine ⟨hx,?_⟩
  have q : dot w t * (dot w t / dot t t) = dot w w - a^2 := by
    rw [hs];unfold alt
    have ht := g.tt_ne
    field_simp
    ring
  apply smul_right_injective V g.c
  change dot w t • w = dot w t • (a • x + _)
  rw [smul_add,smul_smul,mul_comm (dot w t) a,hp,smul_smul,q]
  module

private theorem perp_deriv (g : Data u v w t h a) (hxu : dot x u = h)
    (hxv : dot x v = h) (hxt : dot x t = 0) {z : ℝ} (hw : w = a • x + z • t)
    (m : Motion u v w t x U Vv W T X h) (hr : dot w W = h*r) :
    dot x W - z * dot x T = r * dot x x := by
  obtain ⟨hx,xu,xv,_,wu,wv,tu,tv⟩ := motion_reduced m g.height hr
  let R := W - r • x - a • X - z • T
  have ru : dot R u = 0 := by
    simp only [R,sub_dot,smul_dot,hxu]
    rw [hw,add_dot,smul_dot,smul_dot] at wu
    linear_combination wu - a*xu - z*tu
  have rv : dot R v = 0 := by
    simp only [R,sub_dot,smul_dot,hxv]
    rw [hw,add_dot,smul_dot,smul_dot] at wv
    linear_combination wv - a*xv - z*tv
  obtain ⟨l,hl⟩ := (align_iff_scalar (show t ≠ 0 by intro he;exact g.c (by rw [he,dot_zero]))).mp
    (normal_line g.cross_ne g.tu g.tv ru rv)
  have he : dot x R = 0 := by rw [hl,dot_smul,hxt,mul_zero]
  simp only [R,dot_sub,dot_smul,hx] at he
  linarith

/-- Scalar consequences of an arbitrary infinitesimal motion. The first is
    (a-h)r=0. The second is the derivative of (a²-W+c²/E)E divided by two. -/
theorem derivative_of_closure (g : Data u v w t h a) (hw : dot w w = d + 2*h*a)
    (hb : Bars u v w (h • x) h d) (m : Motion u v w t x U Vv W T X h)
    (hr : dot w W = h*r) :
    (a^2 = dot w w ∧ (a-h)*r = 0) ∨
    (a^2 = alt w t ∧ (a-h)*r + (dot w t/dot t t)*(dot t W + dot w T) = 0) := by
  obtain ⟨hx,xu,xv,xw⟩ := (bars_reduced g.height hw).mp hb
  obtain ⟨dx,_,_,dw,_⟩ := motion_reduced m g.height hr
  rcases ((g.bars_iff hw).mp hb).2 with he | he
  · left
    refine ⟨he,?_⟩
    have hw' : w = a • x := by
      by_contra hn
      apply normSq_ne (sub_ne_zero.mpr hn)
      simp only [sub_dot,dot_sub,smul_dot,dot_smul,symmDot w x,xw,hx,← he]
      ring
    rw [hw',smul_dot] at hr
    rw [hw',dot_smul,symmDot X x,dx] at dw
    linear_combination hr - a*dw
  · right
    refine ⟨he,?_⟩
    obtain ⟨xt,hw'⟩ := on_second g hw hb he
    have hz := perp_deriv g xu xv xt hw' m hr
    rw [hx] at hz
    let z := dot w t / dot t t
    have h1 : dot w T = a*dot x T := by rw [hw',add_dot,smul_dot,smul_dot,m.atp];ring
    have h2 : a*dot x W + z*dot t W = h*r := by
      rw [←hr]
      exact (congrArg (fun q => dot q W) hw' |>.trans
        (by simp only [add_dot,smul_dot,z])).symm
    rw [h1]
    change (a-h)*r + z * _ = 0
    change dot x W - z * dot x T = r * 1 at hz
    linear_combination h2 - a*hz

/-- If the released old motion has w and t velocities given by its
    one-parameter chart, the explicit simple-factor conditions force the
    released bar to be infinitesimally stationary. Once the old frame
    velocities vanish, the split velocity is forced to vanish as well. -/
theorem rank_transfer (g : Data u v w t h a) (hw : dot w w = d + 2*h*a)
    (hb : Bars u v w (h • x) h d) (m : Motion u v w t x U Vv W T X h)
    (hr : dot w W = h*r) {dw dt : V}
    (hwv : W = r • dw) (htv : T = r • dt)
    (h₁ : a ≠ h)
    (h₂ : a^2 = alt w t → (a-h) + (dot w t/dot t t)*(dot t dw + dot w dt) ≠ 0)
    (parent : dot w W = 0 → U = 0 ∧ Vv = 0 ∧ W = 0 ∧ T = 0) :
    r = 0 ∧ U = 0 ∧ Vv = 0 ∧ W = 0 ∧ T = 0 ∧ X = 0 := by
  have hz : r = 0 := by
    rcases derivative_of_closure g hw hb m hr with ⟨_,h1⟩|⟨hs,h2⟩
    · exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr h₁)
    · rw [hwv,htv,dot_smul,dot_smul] at h2
      have hh : ((a-h)+(dot w t/dot t t)*(dot t dw+dot w dt))*r = 0 := by
        linear_combination h2
      exact (mul_eq_zero.mp hh).resolve_left (h₂ hs)
  obtain ⟨hu,hv,hw0,ht⟩ := parent (by rw [hr,hz,mul_zero])
  obtain ⟨_,xu,xv,xw,_⟩ := motion_reduced m g.height hr
  refine ⟨hz,hu,hv,hw0,ht,g.rank ?_ ?_ ?_⟩
  · simpa only [hu,dot_zero,zero_add] using xu
  · simpa only [hv,dot_zero,zero_add] using xv
  · simpa only [hw0,dot_zero,zero_add,hz] using xw

end Split3
