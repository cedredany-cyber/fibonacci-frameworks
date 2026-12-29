module

public import SplitClosure

@[expose] public section

namespace Split3

variable {u v w t x y : V} {h a d : ℝ}

structure Pivot (r s p q : V) : Prop where
  axial : dot r s ≠ 0
  trans : dot p q ≠ 0
  radii : dot r r ≠ dot s s
  pair : dot p p ≠ dot q q
  rp : dot r p = 0
  rq : dot r q = 0
  sp : dot s p = 0
  sq : dot s q = 0
  alt : Align r s ↔ ¬ Align p q

theorem Pivot.nonzero (g : Pivot u v w t) : u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ t ≠ 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro he
  · exact g.axial (by rw [he,zero_dot])
  · exact g.axial (by rw [he,dot_zero])
  · exact g.trans (by rw [he,zero_dot])
  · exact g.trans (by rw [he,dot_zero])

theorem Pivot.swap (g : Pivot u v w t) : Pivot u v t w := by
  have he : Align t w ↔ Align w t := by
    have hc : cross t w = (-1 : ℝ) • cross w t := by
      ext <;> simp [cross] <;> ring
    simp [Align,hc]
  exact ⟨g.axial,by rw [symmDot];exact g.trans, g.radii,g.pair.symm,
      g.rq,g.rp,g.sq,g.sp, by rw [he,g.alt]⟩

theorem expanded (g : Data u v w t h a) (hw : dot w w = d + 2*h*a)
    (hb : Bars u v w (h • x) h d) :
    dot (0-h • x) (w-h • x) = h^2-h*a ∧
    dot (u-h • x) (v-h • x) = dot u v-h^2 ∧
    dot (0-h • x) (u-h • x) = 0 ∧ dot (0-h • x) (v-h • x) = 0 ∧
    dot (w-h • x) (u-h • x) = 0 ∧ dot (w-h • x) (v-h • x) = 0 := by
  obtain ⟨hx,xu,xv,xw⟩ := (bars_reduced g.height hw).mp hb
  simp only [sub_dot, dot_sub, smul_dot, dot_smul, zero_dot, symmDot u x,
    symmDot w x,g.hu,g.hv,xu,xv,xw,hx]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem first_branch (hh : h ≠ 0) (hx : dot x x = 1) (xw : dot x w = a) :
    Align (0-h • x) (w-h • x) ↔ a^2 = dot w w := by
  have xn : x ≠ 0 := by intro he; rw [he,zero_dot] at hx; exact zero_ne_one hx
  have hn : (0 : V) - h • x ≠ 0 := by simp [hh,xn]
  constructor
  · intro hp
    obtain ⟨k,hk⟩ := (align_iff_scalar hn).mp hp
    have hc : w = (h-k*h) • x := by
      calc
        _ = k • ((0 : V) - h • x) + h • x := by rw [← hk]; abel
        _ = _ := by module
    rw [hc,dot_smul,hx,mul_one] at xw
    rw [hc,smul_dot,dot_smul,hx,xw]
    ring
  · intro he
    have hw : w = a • x := by
      by_contra hn
      apply normSq_ne (sub_ne_zero.mpr hn)
      simp only [sub_dot,dot_sub,smul_dot,dot_smul,symmDot w x, xw,hx,← he]
      ring
    apply (align_iff_scalar hn).mpr
    refine ⟨1-a/h, ?_⟩
    rw [hw,sub_smul,one_smul,smul_sub,smul_zero,smul_smul,div_mul_cancel₀ _ hh]
    module

theorem second_branch (g : Data u v w t h a) (hw : dot w w = d + 2*h*a)
    (hb : Bars u v w (h • x) h d) :
    Align (u-h • x) (v-h • x) ↔ a^2 = alt w t := by
  obtain ⟨hx,_,_,xw⟩ := (bars_reduced g.height hw).mp hb
  have altW := first_branch g.height hx xw
  obtain ⟨_,_,p,r,s,q⟩ := expanded g hw hb
  have hw_imp : a^2 = dot w w → ¬ Align (u-h • x) (v-h • x) := by
    intro he
    have xt : dot x t ≠ 0 := by
      intro ht
      have hw' : w = a • x := by
        by_contra hn
        apply normSq_ne (sub_ne_zero.mpr hn)
        simp only [sub_dot,dot_sub,smul_dot,dot_smul,symmDot w x,xw,hx,← he]
        ring
      exact g.c (by rw [hw',smul_dot,ht,mul_zero])
    apply common_projection (w:=t)
    · rw [sub_dot,sub_dot,symmDot u t,symmDot v t,g.tu,g.tv]
    · rw [sub_dot,symmDot u t,g.tu,smul_dot,zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero g.height xt)
    · intro heq
      exact g.radii (by rw [sub_left_inj.mp heq])
  constructor
  · intro hp
    exact ((g.bars_iff hw).mp hb).2.resolve_left (fun he => hw_imp he hp)
  · intro he
    apply normal_line (u:=0-h • x) (v:=w-h • x)
    · exact fun hz => g.different ((altW.mp hz).symm.trans he)
    · rw [symmDot];exact p
    · rw [symmDot];exact s
    · rw [symmDot];exact r
    · rw [symmDot];exact q

/-- At every admissible nonzero root, including both signs, all hypotheses
    on the new pivot hold. The three scalar exclusions are explicit. -/
theorem propagate (g : Data u v w t h a) (hw : dot w w = d + 2*h*a)
    (hb : Bars u v w (h • x) h d) (hd : d ≠ 0)
    (hna : h ≠ a) (huv : dot u v ≠ h^2) :
    Pivot (0-h • x) (w-h • x) (u-h • x) (v-h • x) ∧
    (Align (0-h • x) (w-h • x) ↔ a^2 = dot w w) ∧
    (Align (u-h • x) (v-h • x) ↔ a^2 = alt w t) := by
  obtain ⟨hx,_,_,xw⟩ := (bars_reduced g.height hw).mp hb
  have fa := first_branch g.height hx xw
  have fb := second_branch g hw hb
  obtain ⟨rs,pq,rp,rq,sp,sq⟩ := expanded g hw hb
  have he := ((g.bars_iff hw).mp hb).2
  obtain ⟨h0,h1,h2,h3⟩ := hb
  refine ⟨⟨?_,?_,?_,?_,rp,rq,sp,sq,?_⟩,fa,fb⟩
  · rw [rs,pow_two,← mul_sub]
    exact mul_ne_zero g.height (sub_ne_zero.mpr hna)
  · rw [pq]
    exact sub_ne_zero.mpr huv
  · rw [h3]; simp only [sub_dot,dot_sub,zero_dot,dot_zero,h0]
    intro hf
    apply hd; linarith
  · rw [h1,h2]
    exact fun hf => g.radii (sub_left_inj.mp hf)
  · rw [fa,fb]
    exact ⟨fun hm hs => g.different (hm.symm.trans hs), fun hs => he.resolve_right hs⟩

end Split3
