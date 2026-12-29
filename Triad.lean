module

public import GaugeSystem

@[expose] public section

noncomputable section
namespace Split3.Gauge

structure Triad where
  e : V
  f : V
  ee : dot e e = 1
  ff : dot f f = 1
  ef : dot e f = 0

namespace Triad
variable (t : Triad)
def g := cross t.e t.f
def R : V →ₗ[ℝ] V where
  toFun := fun x => (dot t.e x,dot t.f x,dot t.g x)
  map_add' := by intro x y;ext <;> simp [dot_add]
  map_smul' := by intro r x;ext <;> simp [dot_smul]
def back (x : V) := x.1 • t.e + x.2.1 • t.f + x.2.2 • t.g

theorem wedge (a b x y : V) :
    dot (cross a b) (cross x y) = dot a x*dot b y - dot a y*dot b x := by
  simp [dot,cross];ring

theorem ge : dot t.g t.e = 0 := by simp [g,dot,cross];ring

theorem gf : dot t.g t.f = 0 := by rw [symmDot];exact Oct.rot_zero t.e t.f

theorem gg : dot t.g t.g = 1 := by
  rw [g,wedge,t.ee,t.ff,t.ef];ring

theorem fe : dot t.f t.e = 0 := by rw [symmDot,t.ef]

theorem right (x : V) : t.R (t.back x) = x := by
  ext <;> simp [R,back,dot_add,dot_smul,t.ee,t.ff,t.ef,t.fe,t.ge,t.gf,t.gg,
    symmDot t.e t.g,symmDot t.f t.g]

theorem inj : Function.Injective t.R :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=t.R) rfl).mpr
    (fun x => ⟨t.back x,t.right x⟩)

theorem left (x : V) : t.back (t.R x) = x :=
  t.inj (t.right _)

theorem scalar (x y : V) : dot (t.R x) (t.R y) = dot x y := by
  have he := congrArg (fun z => dot z y) (t.left x)
  simp only [back,add_dot,smul_dot] at he
  exact he

theorem fg : cross t.f t.g = t.e := by
  rw [g,triple,t.ff,t.fe,one_smul,zero_smul,sub_zero]

theorem eg : cross t.e t.g = -t.f := by
  rw [g,triple,t.ef,t.ee,zero_smul,one_smul,zero_sub]

theorem direct (x y : V) : cross (t.R x) (t.R y) = t.R (cross x y) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change dot t.f x*dot t.g y - dot t.g x*dot t.f y = dot t.e (cross x y)
    rw [← t.fg,wedge]
    ring
  · change dot t.g x*dot t.e y - dot t.e x*dot t.g y = dot t.f (cross x y)
    have h := wedge t.e t.g x y
    rw [t.eg,show -t.f = (0:V)-t.f by simp,sub_dot,zero_dot] at h
    linear_combination h
  · change dot t.e x*dot t.f y - dot t.f x*dot t.e y = dot t.g (cross x y)
    rw [g,wedge];ring

theorem aligned (x y : V) : Align (t.R x) (t.R y) ↔ Align x y := by
  unfold Align
  rw [t.direct,← map_zero t.R,t.inj.eq_iff,map_zero]

end Triad
end Split3.Gauge

namespace Split3.Gauge.Triad

def mag (x : V) := Real.sqrt (dot x x)
theorem mag_pos {x : V} (hx : x ≠ 0) : 0 < mag x :=
  Real.sqrt_pos.mpr (FibReal.dot_pos hx)

theorem mag_sq {x : V} (hx : x ≠ 0) : mag x * mag x = dot x x :=
  Real.mul_self_sqrt (FibReal.dot_pos hx).le

theorem unit {x : V} (hx : x ≠ 0) :
    dot ((mag x)⁻¹ • x) ((mag x)⁻¹ • x) = 1 := by
  rw [smul_dot,dot_smul,←mag_sq hx]
  have hn := (mag_pos hx).ne'
  field_simp

def make {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (ort : dot x y = 0) : Triad :=
  ⟨_,_,unit hx,unit hy,by rw [smul_dot,dot_smul,ort,mul_zero,mul_zero]⟩

theorem frame {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (ort : dot x y = 0) :
    (make hx hy ort).R x = (mag x,0,0) ∧ (make hx hy ort).R y = (0,mag y,0) := by
  let t := make hx hy ort
  have he : x = mag x • t.e := (smul_inv_smul₀ (mag_pos hx).ne' x).symm
  have hf : y = mag y • t.f := (smul_inv_smul₀ (mag_pos hy).ne' y).symm
  have re : t.R t.e = (1,0,0) := by ext <;> simp [R,t.ee,t.fe,t.ge]
  have rf : t.R t.f = (0,1,0) := by ext <;> simp [R,t.ff,t.ef,t.gf]
  change t.R x = _ ∧ t.R y = _
  constructor
  · rw [congrArg t.R he,map_smul,re]
    ext <;> simp
  · rw [congrArg t.R hf,map_smul,rf]
    ext <;> simp

end Split3.Gauge.Triad
