module

public import Triad

@[expose] public section

/- No asymptotic estimate on S(k) is needed. A shifted alignment kills
   the 2-by-2 Gram determinant of the shifted rays. This excludes both
   the zero parameter and the second factor above a nonaligned parent. -/
noncomputable section
namespace Split3.Gauge
open FibReal Filter
open scoped Topology ContDiff

def obstruction (u v : V) (h : ℝ) :=
  (dot u u - h^2)*(dot v v - h^2) - (dot u v - h^2)^2

variable {u v w x : V} {h a d : ℝ}

theorem obstruction_zero (hh : h ≠ 0) (hw : dot w w = d + 2*h*a)
    (hb : Bars u v w (h • x) h d) (ha : Align (u-h • x) (v-h • x)) :
    obstruction u v h = 0 := by
  obtain ⟨hx,xu,xv,_⟩ := (bars_reduced hh hw).mp hb
  have he : dot (u-h • x) (v-h • x) = dot u v - h^2 := by
    simp only [sub_dot,dot_sub,smul_dot,dot_smul,symmDot u x,xu,xv,hx]
    ring
  have hdet := Triad.wedge (u-h • x) (v-h • x) (u-h • x) (v-h • x)
  rw [show cross _ _ = 0 from ha,zero_dot,hb.2.1,hb.2.2.1,he,
    symmDot (v-h • x) (u-h • x),he] at hdet
  exact (by rw [obstruction,pow_two (dot u v - h^2)];exact hdet.symm)

theorem obstruction_zero_parameter (hh : h ≠ 0) (hw : dot w w = d + 2*h*a)
    (hb : Bars u v w (h • x) h d) (wu : dot w u = h*a) (wv : dot w v = h*a)
    (wn : w ≠ 0) (ha : a = 0) : obstruction u v h = 0 := by
  subst a
  obtain ⟨hx,xu,xv,xw⟩ := (bars_reduced hh hw).mp hb
  have xn : x ≠ 0 := by intro e;rw [e,zero_dot] at hx; exact zero_ne_one hx
  have nd : ¬ Align x w := by
    intro hal
    obtain ⟨l,hl⟩ := (align_iff_scalar xn).mp hal
    rw [hl,dot_smul,hx,mul_one] at xw
    exact wn (by rw [hl,xw,zero_smul])
  apply obstruction_zero hh hw hb
  apply normal_line nd <;>
    simp only [sub_dot,smul_dot,symmDot u x,symmDot v x,symmDot u w,symmDot v w,
      hx,xu,xv,xw,wu,wv] <;> ring

def discr (c : Chart) (p : ℝ × ℝ) := obstruction (c.u p.1) (c.v p.1) p.2

theorem obs_near (c : Chart) :
    ∀ᶠ p in 𝓝 ((0:ℝ),(0:ℝ)), discr c p = 0 → c.aligned := by
  by_cases b : c.aligned
  · exact Eventually.of_forall fun _ _ => b
  have nz : discr c (0,0) ≠ 0 := by
    have e : discr c (0,0) = dot (cross (c.u 0) (c.v 0)) (cross (c.u 0) (c.v 0)) := by
      simp only [discr,obstruction,Triad.wedge,symmDot (c.v 0) (c.u 0)]
      ring
    rw [e]
    exact normSq_ne b
  have cont : ContinuousAt (discr c) (0,0) := by
    unfold ContinuousAt
    have sqh : ContinuousAt (fun p : ℝ × ℝ => p.2^2) (0,0) := continuousAt_snd.pow 2
    exact ((((cdot c.cu.continuousAt c.cu.continuousAt).tendsto.comp (continuous_fst.tendsto ((0:ℝ),(0:ℝ)))).sub sqh).mul
      (((cdot c.cv.continuousAt c.cv.continuousAt).tendsto.comp (continuous_fst.tendsto ((0:ℝ),(0:ℝ)))).sub sqh)).sub
      ((((cdot c.cu.continuousAt c.cv.continuousAt).tendsto.comp (continuous_fst.tendsto ((0:ℝ),(0:ℝ)))).sub sqh).pow 2)
  exact (cont.eventually_ne nz).mono fun _ he h => (he h).elim
end Split3.Gauge

namespace Split3.Gauge
open FibReal Filter
open scoped Topology ContDiff

theorem no_pole (c : Chart) :
    ∀ᶠ p in 𝓝 ((0:ℝ),(0:ℝ)), ∀ (a : ℝ) (y : V), p.2 ≠ 0 → p.1 = p.2*a →
      Bars (c.u p.1) (c.v p.1) (c.w p.1) y p.2 (c.W 0) →
      a ≠ 0 ∧ y = p.2 • sol (c.w p.1) (c.t p.1) a ∧
        (a^2 = c.W p.1 ∨ (c.aligned ∧ a^2 = c.S p.1)) := by
  have fst := continuous_fst.tendsto ((0:ℝ),(0:ℝ))
  filter_upwards [obs_near c,fst.eventually c.lengths,
    fst.eventually ((dot_cd c.cw c.ct).continuousAt.eventually_ne c.init.trans)]
      with p ob hl hc
  intro a y hh ka bar
  obtain ⟨wu,wv,tu,tv,uu,vv,ww⟩ := hl
  have hw : dot (c.w p.1) (c.w p.1) = c.W 0 + 2*p.2*a := by
    rw [ww,mul_assoc,←ka];rfl
  let x := p.2⁻¹ • y
  have hx : p.2 • x = y := smul_inv_smul₀ hh _
  have hb := bar
  rw [←hx] at hb
  have nr : dot (c.u p.1) (c.u p.1) ≠ dot (c.v p.1) (c.v p.1) := by
    rw [uu,vv];exact c.init.radii
  have an : a ≠ 0 := by
    intro ha
    have wn : c.w p.1 ≠ 0 := by intro e; exact hc (by rw [e,zero_dot])
    have al := ob (obstruction_zero_parameter hh hw hb (wu.trans ka) (wv.trans ka) wn ha)
    have k0 : p.1 = 0 := by rw [ka,ha,mul_zero]
    have al' : Align (c.u p.1) (c.v p.1) := by rw [k0];exact al
    obtain ⟨_,xu,xv,_⟩ := (bars_reduced hh hw).mp hb
    exact common_projection (w:=x) (by rw [symmDot _ x,xu,symmDot _ x,xv])
      (by rw [symmDot _ x,xu];exact hh)
      (by intro eq;exact nr (by rw [eq])) al'
  have data : Data (c.u p.1) (c.v p.1) (c.w p.1) (c.t p.1) p.2 a :=
    ⟨wu.trans ka,wv.trans ka,tu,tv,hc,nr,hh,an⟩
  obtain ⟨hy,hal⟩ := (data.bars_iff hw).mp bar
  refine ⟨an,hy,?_⟩
  rcases hal with h|h
  · exact Or.inl h
  · exact Or.inr ⟨ob (obstruction_zero hh hw hb ((second_branch data hw hb).mpr h)),h⟩

end Split3.Gauge
