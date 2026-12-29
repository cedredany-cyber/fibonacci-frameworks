module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/- Three-dimensional geometry of one split, at a fixed real value of the parameter.
   Squared lengths are expressed directly in Cartesian coordinates. -/
namespace Split3

abbrev V := ℝ × ℝ × ℝ

def dot (u v : V) : ℝ := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2
def cross (u v : V) : V :=
  (u.2.1*v.2.2-u.2.2*v.2.1, u.2.2*v.1-u.1*v.2.2, u.1*v.2.1-u.2.1*v.1)
def Align (u v : V) : Prop := cross u v = 0

variable {u v w t x y : V} {h a d e : ℝ}

theorem symmDot (u v : V) : dot u v = dot v u := by unfold dot; ring
@[simp] theorem dot_zero (x : V) : dot x 0 = 0 := by simp [dot]
@[simp] theorem zero_dot (x : V) : dot 0 x = 0 := by rw [symmDot,dot_zero]
theorem dot_add (x y z : V) : dot x (y+z) = dot x y + dot x z := by simp [dot];ring
theorem add_dot (x y z : V) : dot (x+y) z = dot x z + dot y z := by simp [dot];ring
theorem dot_sub (x y z : V) : dot x (y-z) = dot x y - dot x z := by simp [dot];ring
theorem sub_dot (x y z : V) : dot (x-y) z = dot x z - dot y z := by simp [dot];ring
theorem dot_smul (x y : V) (r : ℝ) : dot x (r • y) = r * dot x y := by simp [dot];ring
theorem smul_dot (x y : V) (r : ℝ) : dot (r • x) y = r * dot x y := by simp [dot];ring

theorem normSq_ne (hu : u ≠ 0) : dot u u ≠ 0 := by
  intro hn
  unfold dot at hn
  apply hu
  ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> apply sq_eq_zero_iff.mp <;>
    nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]

theorem triple (u v w : V) :
    cross w (cross u v) = dot w v • u - dot w u • v := by
  ext <;> simp [cross,dot] <;> ring

theorem Align.project (hp : Align u v) (w : V) :
    dot w v • u = dot w u • v := by
  apply sub_eq_zero.mp
  rw [← triple,show cross u v = 0 from hp]
  ext <;> simp [cross]

theorem align_iff_scalar (hu : u ≠ 0) : Align u v ↔ ∃ z : ℝ, v = z • u := by
  constructor
  · intro hp
    refine ⟨(dot u u)⁻¹ * dot u v, ?_⟩
    rw [mul_smul, hp.project u, inv_smul_smul₀ (normSq_ne hu)]
  · rintro ⟨z,rfl⟩
    unfold Align
    ext <;> simp [cross] <;> ring

theorem common_projection (he : dot u w = dot v w) (hn : dot u w ≠ 0)
    (huv : u ≠ v) : ¬ Align u v := by
  intro hp
  have hp' := hp.project w
  rw [symmDot w u,symmDot w v, ← he] at hp'
  exact huv (smul_right_injective V hn hp')

theorem normal_line (huv : ¬ Align u v) (hxu : dot x u = 0)
    (hxv : dot x v = 0) (hyu : dot y u = 0) (hyv : dot y v = 0) : Align x y := by
  have nz : cross u v ≠ 0 := huv
  have hx : Align (cross u v) x := by
    have hm : cross x (cross u v) = 0 := by rw [triple, hxu, hxv];simp
    have swap : cross (cross u v) x = (-1 : ℝ) • cross x (cross u v) := by
      ext <;> simp [cross] <;> ring
    unfold Align
    rw [swap,hm,smul_zero]
  have hy : Align (cross u v) y := by
    have hm : cross y (cross u v) = 0 := by rw [triple, hyu, hyv];simp
    have swap : cross (cross u v) y = (-1 : ℝ) • cross y (cross u v) := by
      ext <;> simp [cross] <;> ring
    unfold Align
    rw [swap,hm,smul_zero]
  obtain ⟨l,rfl⟩ := (align_iff_scalar nz).mp hx
  obtain ⟨m,rfl⟩ := (align_iff_scalar nz).mp hy
  generalize cross u v = z
  unfold Align
  ext <;> simp [cross] <;> ring

/-- Conditions after releasing AD, measured from A. The parameter a is α. -/
structure Data (u v w t : V) (h a : ℝ) : Prop where
  hu : dot w u = h*a
  hv : dot w v = h*a
  tu : dot t u = 0
  tv : dot t v = 0
  c : dot w t ≠ 0
  radii : dot u u ≠ dot v v
  height : h ≠ 0
  branch : a ≠ 0

theorem Data.cross_ne (g : Data u v w t h a) : ¬ Align u v := by
  apply common_projection (w:=w)
  · rw [symmDot u w,symmDot v w,g.hu,g.hv]
  · rw [symmDot u w,g.hu]; exact mul_ne_zero g.height g.branch
  · intro hsame; exact g.radii (by rw [hsame])

theorem Data.rank (g : Data u v w t h a) (hu : dot x u = 0)
    (hv : dot x v = 0) (hw : dot x w = 0) : x = 0 := by
  have he := (normal_line g.cross_ne hu hv g.tu g.tv).project w
  rw [symmDot w x,hw,zero_smul] at he
  exact (smul_eq_zero.mp he).resolve_left g.c

theorem Data.uniqueness (g : Data u v w t h a)
    (hu : dot x u = dot y u) (hv : dot x v = dot y v) (hw : dot x w = dot y w) :
    x = y := by
  apply sub_eq_zero.mp
  apply g.rank <;> simp only [sub_dot,hu,hv,hw,sub_self]

end Split3
