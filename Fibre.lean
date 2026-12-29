module

public import Parent

@[expose] public section

noncomputable section
namespace FibReal
open Filter Set Split3
open scoped Topology ContDiff
variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every solution of the released linearised equations lies on the actual
    tangent to the implicit curve. -/
theorem fibre {F : ℝ × X → Y} {z : ℝ → X} {k r : ℝ} {v : X}
    (hs : Simple F k (z k)) (hz : DifferentiableAt ℝ z k)
    (he : ∀ᶠ l in 𝓝 k, F (l,z l) = 0)
    (hv : fderiv ℝ F (k,z k) (r,v) = 0) : v = fderiv ℝ z k r := by
  let L := fderiv ℝ F (k,z k)
  have hc : HasFDerivAt (fun l => F (l,z l))
      (L.comp ((ContinuousLinearMap.id ℝ ℝ).prod (fderiv ℝ z k))) k :=
    (hs.2.1.differentiableAt one_ne_zero).hasFDerivAt.comp k
      ((hasFDerivAt_id k).prodMk hz.hasFDerivAt)
  have eq := hc.fderiv.symm.trans (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
    (show (fun l => F (l,z l)) =ᶠ[𝓝 k] (fun _ => 0) from he))
  rw [fderiv_const_apply] at eq
  have ha : L (r,fderiv ℝ z k r) = 0 := DFunLike.congr_fun eq r
  have hi := hs.2.2
  rw [fiber_deriv hs.2.1] at hi
  apply sub_eq_zero.mp
  apply hi.injective
  rw [map_zero]
  change L (0, v - fderiv ℝ z k r) = 0
  rw [show ((0:ℝ),v - fderiv ℝ z k r) = (r,v) - (r,fderiv ℝ z k r) by
    ext <;> simp, map_sub,ha,sub_zero]
  exact hv

theorem on_ray {f : X → V} {z : ℝ → X} {k r : ℝ} {v : X}
    (df : DifferentiableAt ℝ f (z k)) (dz : DifferentiableAt ℝ z k)
    (hv : v = fderiv ℝ z k r) :
    fderiv ℝ f (z k) v = r • Chart.slope (f ∘ z) k := by
  rw [Chart.slope,fderiv_comp k df dz,← map_smul, smul_eq_mul, mul_one, hv]
  rfl

namespace Parent
variable {p : Parent X Y} {c : Chart} {z : ℝ → X}

/-- At fixed nonzero h represent the extra velocity by h • dX.
    d(AD²)/2 is the *actual* released radial velocity. -/
def Zero (p : Parent X Y) (c : Chart) (z : ℝ → X) (h a : ℝ) : Prop :=
  let k := h*a
  let x := sol (c.w k) (c.t k) a
  ∀ (v : X) (dX : V),
    let U := fderiv ℝ p.u (z k) v
    let Vv := fderiv ℝ p.v (z k) v
    let W := fderiv ℝ p.w (z k) v
    let T := fderiv ℝ p.t (z k) v
    Motion (c.u k) (c.v k) (c.w k) (c.t k) x U Vv W T dX h →
    fderiv ℝ p.F (k,z k) (dot (c.w k) W,v) = 0 →
    v = 0 ∧ dX = 0

theorem tangent (rel : p.Rel c z) :
    ∀ᶠ k in 𝓝 (0:ℝ), ∀ h a, h ≠ 0 → k = h*a → c.Regular h a → p.Zero c z h a := by
  obtain ⟨e,hz,hs,hu,hv,hw,ht⟩ := rel
  have d {f : X → V} (hf : ContDiffAt ℝ 1 f p.x) :
      ∀ᶠ k in 𝓝 (0:ℝ), DifferentiableAt ℝ f (z k) := by
    rw [←e] at hf
    exact (hz.continuousAt.eventually (hf.eventually (by simp))).mono fun _ q =>
      q.differentiableAt one_ne_zero
  filter_upwards [hz.eventually (by simp),hs,hs.eventually_nhds,d p.U,d p.Vv,d p.W,d p.T]
    with k hk sk ek du dv dw dt
  intro h a hn ka reg
  subst k
  intro v dX U Vv W T M H
  let k := h*a
  let s := dot (c.w k) (fderiv ℝ p.w (z k) v)
  have dz := hk.differentiableAt one_ne_zero
  have vv : v = fderiv ℝ z k s := fibre sk dz (ek.mono fun _ q => q.1) H
  have rr : h * (s/h) = s := mul_div_cancel₀ _ hn
  have hh := reg (s/h) _ _ _ _ _ M rr.symm
    (by rw [rr,hu]; exact on_ray du dz vv)
    (by rw [rr,hv]; exact on_ray dv dz vv)
    (by rw [rr,hw]; exact on_ray dw dz vv)
    (by rw [rr,ht]; exact on_ray dt dz vv)
  refine ⟨?_,hh.2.2.2.2.2⟩
  have ss : s = 0 := by rw [←rr,hh.1,mul_zero]
  rw [vv,ss,map_zero]
end Parent
end FibReal
