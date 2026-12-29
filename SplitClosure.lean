module

public import SplitGeometry

@[expose] public section

namespace Split3

variable {u v w t x y : V} {h a d e : ℝ}

/-- The values W and S in the manuscript are dot w w and alt w t. -/
noncomputable def alt (w t : V) : ℝ := dot w w - dot w t ^ 2 / dot t t
noncomputable def sol (w t : V) (a : ℝ) : V :=
  (a * dot w t)⁻¹ • (dot w t • w + (a^2 - dot w w) • t)

theorem alt_identity (w t : V) (ht : dot t t ≠ 0) :
    dot t t * (dot w w - alt w t) = dot w t ^ 2 := by
  unfold alt
  field_simp
  ring

theorem Data.tt_ne (g : Data u v w t h a) : dot t t ≠ 0 := by
  apply normSq_ne
  intro he
  exact g.c (by rw [he,dot_zero])

theorem Data.different (g : Data u v w t h a) : dot w w ≠ alt w t := by
  intro he
  have hm := alt_identity w t g.tt_ne
  rw [← he, sub_self,mul_zero] at hm
  exact g.c (sq_eq_zero_iff.mp hm.symm)

theorem Data.solve (g : Data u v w t h a) :
    dot (sol w t a) u = h ∧ dot (sol w t a) v = h ∧ dot (sol w t a) w = a := by
  have ha := g.branch
  have hc := g.c
  unfold sol
  refine ⟨?_,?_,?_⟩ <;>
    simp only [smul_dot,add_dot,g.hu,g.hv,g.tu,g.tv,symmDot t w] <;> field_simp <;> ring

theorem factor_all (w t : V) (a : ℝ) (ha : a ≠ 0) (hc : dot w t ≠ 0)
    (ht : dot t t ≠ 0) :
    (a*dot w t)^2 * (dot (sol w t a) (sol w t a) - 1) =
    dot t t * (a^2 - dot w w) * (a^2 - alt w t) := by
  let z := dot w t • w + (a^2 - dot w w) • t
  have hz : (a*dot w t) • sol w t a = z := by
    exact smul_inv_smul₀ (mul_ne_zero ha hc) z
  have hh : (a*dot w t)^2 * dot (sol w t a) (sol w t a) = dot z z := by
    rw [← hz,smul_dot,dot_smul]
    ring
  rw [mul_sub,hh]
  dsimp only [z]
  simp only [add_dot,dot_add,smul_dot,dot_smul,symmDot t w]
  linear_combination -(a^2-dot w w)*(alt_identity w t ht)

theorem Data.unit_iff (g : Data u v w t h a) :
    dot (sol w t a) (sol w t a) = 1 ↔ a^2 = dot w w ∨ a^2 = alt w t := by
  have hf := factor_all w t a g.branch g.c g.tt_ne
  have hn := pow_ne_zero 2 (mul_ne_zero g.branch g.c)
  constructor
  · intro hm
    rw [hm,sub_self,mul_zero] at hf
    rcases mul_eq_zero.mp hf.symm with h1|h2
    · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left g.tt_ne))
    · exact Or.inr (sub_eq_zero.mp h2)
  · intro hm
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ hn
    rw [mul_zero]
    rw [hf]
    rcases hm with he|he <;> rw [he] <;> ring

/-- All four new bars, based at the old pivot taken at zero, using d = d₀². -/
def Bars (u v w y : V) (h d : ℝ) : Prop :=
  dot y y = h^2 ∧ dot (u-y) (u-y) = dot u u - h^2 ∧
  dot (v-y) (v-y) = dot v v - h^2 ∧ dot (w-y) (w-y) = d + h^2

theorem bars_reduced (hh : h ≠ 0) (hw : dot w w = d + 2*h*a) :
    Bars u v w (h • x) h d ↔
    dot x x = 1 ∧ dot x u = h ∧ dot x v = h ∧ dot x w = a := by
  unfold Bars
  simp only [sub_dot, dot_sub, smul_dot, dot_smul, symmDot u x, symmDot v x,
    symmDot w x, hw]
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    refine ⟨?_,?_,?_,?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 2 hh)
      linear_combination h0
    · apply mul_left_cancel₀ (mul_ne_zero (show (2:ℝ) ≠ 0 by norm_num) hh)
      linear_combination h0-h1
    · apply mul_left_cancel₀ (mul_ne_zero (show (2:ℝ) ≠ 0 by norm_num) hh)
      linear_combination h0-h2
    · apply mul_left_cancel₀ (mul_ne_zero (show (2:ℝ) ≠ 0 by norm_num) hh)
      linear_combination h0-h3
  · rintro ⟨h0,h1,h2,h3⟩
    rw [h0,h1,h2,h3]
    refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem Data.bars_iff (g : Data u v w t h a) (hw : dot w w = d + 2*h*a) :
    Bars u v w y h d ↔
    y = h • sol w t a ∧ (a^2 = dot w w ∨ a^2 = alt w t) := by
  obtain ⟨hsu,hsv,hsw⟩ := g.solve
  constructor
  · intro hb
    let x := h⁻¹ • y
    have hy : h • x = y := smul_inv_smul₀ g.height y
    rw [← hy] at hb
    obtain ⟨hn,xu,xv,xw⟩ := (bars_reduced g.height hw).mp hb
    have he := g.uniqueness (xu.trans hsu.symm) (xv.trans hsv.symm) (xw.trans hsw.symm)
    exact ⟨by rw [←hy,he],g.unit_iff.mp (by rw [← he]; exact hn)⟩
  · rintro ⟨rfl,hb⟩
    exact (bars_reduced g.height hw).mpr ⟨g.unit_iff.mpr hb, hsu,hsv,hsw⟩

end Split3
