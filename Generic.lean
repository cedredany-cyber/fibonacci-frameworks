module

public import OpenRank
public import Pencil

@[expose] public section

noncomputable section
namespace FibAffine
open Filter Matrix
open scoped Topology ContDiff
variable {W E D : Type} [Fintype W] [Fintype E] [Fintype D]

theorem open_rank_set (G : E → W × W) :
    IsOpen {y : W → R D | Function.Surjective (deriv G y)} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  obtain ⟨L,hL⟩ := (deriv G x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hx)
  let J : (E → ℝ) →L[ℝ] (W → R D) := (1/2:ℝ) • L.toContinuousLinearMap
  let F := fun y : W → R D => (fderiv ℝ (metric G) y).comp J
  have hc : ContinuousAt F x :=
    ((smooth_metric G).contDiffAt.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  have hi : (F x).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ (E→ℝ),?_⟩
    ext v e
    have h : deriv G x (L v) = v := DFunLike.congr_fun hL v
    rw [show F x = _ from rfl,ContinuousLinearMap.comp_apply,metric_deriv]
    change v e = ((2:ℝ) • deriv G x ((1/2:ℝ) • L v)) e
    rw [map_smul,h,smul_smul]
    norm_num
  have ht := hc.eventually hi.eventually_nhds
  filter_upwards [ht] with y hy
  intro u
  obtain ⟨v,hv⟩ := hy.surjective u
  change fderiv ℝ (metric G) y (J v) = u at hv
  rw [metric_deriv] at hv
  exact ⟨(2:ℝ) • J v,by rw [map_smul];exact hv⟩

omit [Fintype W] [Fintype E] in
theorem affine_deriv (G : E → W × W) (x y v : W → R D) (s : ℝ) :
    deriv G (y+s • x) v = deriv G y v + s • deriv G x v := by
  funext e
  have e1 : (y+s • x) (G e).1 - (y+s • x) (G e).2 =
      (y (G e).1-y (G e).2) + s • (x (G e).1-x (G e).2) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_sub];abel
  simp only [deriv,LinearMap.coe_mk,AddHom.coe_mk,e1,FibLift.dp_add,FibLift.dp_scale]
  rfl

omit [Fintype W] in
theorem line_rank (G : E → W × W) (x : W → R D) (sur : Function.Surjective (deriv G x))
    (y : W → R D) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), Function.Surjective (deriv G (y+s • (x-y))) := by
  classical
  obtain ⟨L,hL⟩ := (deriv G x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let m := fun z : W → R D => LinearMap.toMatrix' ((deriv G z).comp L)
  let M : Matrix E E (Polynomial ℝ) := Matrix.of fun i j =>
    Polynomial.C (m y i j) + Polynomial.X * Polynomial.C (m (x-y) i j)
  have he (s : ℝ) : (Polynomial.evalRingHom s).mapMatrix M = m (y+s • (x-y)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,M,of_apply,m,
      LinearMap.toMatrix'_apply,LinearMap.comp_apply,affine_deriv]
    simp
    exact mul_comm _ _
  have hm : M.det ≠ 0 := by
    intro hz
    have hd := congrArg (Polynomial.evalRingHom 1) hz
    rw [RingHom.map_det,he,one_smul,add_sub_cancel,map_zero] at hd
    change (LinearMap.toMatrix' ((deriv G x).comp L)).det = 0 at hd
    rw [hL,LinearMap.toMatrix'_id,Matrix.det_one] at hd
    exact one_ne_zero hd
  filter_upwards [(Polynomial.eventually_cofinite_not_isRoot hm).filter_mono
    (nhdsNE_le_cofinite (0 : ℝ))] with s hs
  have hs' : Function.Surjective (m (y+s • (x-y))).mulVec := by
    rw [Matrix.mulVec_surjective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero,←he,←RingHom.map_det]
    exact hs
  intro u
  obtain ⟨v,hv⟩ := hs' u
  exact ⟨L v,by simpa only [m,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply] using hv⟩

theorem generic_rank (G : E → W × W) (x : W → R D) (sur : Function.Surjective (deriv G x)) :
    Dense {y : W → R D | Function.Surjective (deriv G y)} ∧
    IsOpen {y : W → R D | Function.Surjective (deriv G y)} := by
  refine ⟨fun y => ?_,open_rank_set G⟩
  have hc : Tendsto (fun s : ℝ => y+s • (x-y)) (𝓝[≠] (0:ℝ)) (𝓝 y) := by
    have h : ContinuousAt (fun s : ℝ => y+s • (x-y)) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  exact mem_closure_of_tendsto hc (line_rank G x sur y)

end FibAffine
