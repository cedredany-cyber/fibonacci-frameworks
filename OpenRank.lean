module

public import RankDef
public import Persistence

@[expose] public section

noncomputable section
namespace FibAffine
open Filter FibReal
open FibLift (dp len dp_add add_dp dp_scale scale_dp dp_swap)
open scoped Topology ContDiff

variable {W E D : Type} [Fintype W] [Fintype E] [Fintype D]

def metric (G : E → W × W) (x : W → R D) : E → ℝ :=
  fun e => len (x (G e).1) (x (G e).2)

theorem smooth_metric (G : E → W × W) :
    ContDiff ℝ 1 (metric G : (W → R D) → E → ℝ) := by
  apply contDiff_pi.mpr
  intro e
  have sm : ContDiff ℝ 1 (fun x : W → R D => x (G e).1 - x (G e).2) :=
    (contDiff_apply ℝ (fun _ : W => R D) _).sub (contDiff_apply ℝ (fun _ : W => R D) _)
  exact ContDiff.sum fun d _ =>
    ((contDiff_pi.mp sm) d).mul ((contDiff_pi.mp sm) d)

theorem metric_deriv (G : E → W × W) (x v : W → R D) :
    fderiv ℝ (metric G) x v = (2:ℝ) • deriv G x v := by
  have l : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hc : HasFDerivAt (metric G) (fderiv ℝ (metric G) x) (x+(0:ℝ) • v) := by
    simpa using ((smooth_metric G).differentiable one_ne_zero x).hasFDerivAt
  have h := hc.comp_hasDerivAt 0 l
  funext e
  let L : (E → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj e
  have dh : HasDerivAt (fun t : ℝ => metric G (x+t • v) e) (fderiv ℝ (metric G) x v e) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 h
  let a := x (G e).1 - x (G e).2
  let b := v (G e).1 - v (G e).2
  have poly : (fun t : ℝ => metric G (x+t • v) e) =
      fun t : ℝ => dp a a + (t*(2*dp a b) + t^2 * dp b b) := by
    funext t
    have line : (x+t • v) (G e).1 - (x+t • v) (G e).2 = a+t • b := by
      simp only [a,b,Pi.add_apply,Pi.smul_apply,smul_sub];abel
    rw [metric,len,line]
    simp only [dp_add,add_dp,dp_scale,scale_dp,dp_swap b a]
    ring
  rw [poly] at dh
  have dd := (((hasDerivAt_id' (0:ℝ)).mul_const (2*dp a b)).fun_add
    (((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const (dp b b))).const_add (dp a a)
  have eq := dh.unique dd
  norm_num at eq
  exact eq

set_option maxHeartbeats 1500000 in
theorem open_rank (G : E → W × W) (x : W → R D)
    (sur : Function.Surjective (deriv G x)) :
    ∃ b : (E → ℝ) → W → R D, b (metric G x) = x ∧ ContDiffAt ℝ 1 b (metric G x) ∧
      ∀ᶠ q in 𝓝 (metric G x), metric G (b q) = q ∧ Function.Surjective (deriv G (b q)) := by
  obtain ⟨L,hL⟩ := (deriv G x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let J : (E → ℝ) →L[ℝ] (W → R D) := (1/2:ℝ) • L.toContinuousLinearMap
  let F : (E → ℝ) × (E → ℝ) → (E → ℝ) := fun p => metric G (x+J p.2) - p.1
  have cd : ContDiff ℝ 1 F :=
    ((smooth_metric G).comp (contDiff_const.add (J.contDiff.comp contDiff_snd))).sub contDiff_fst
  have df (q u v : E → ℝ) :
      fderiv ℝ (fun t => F (q,t)) u v = (2:ℝ) • deriv G (x+J u) (J v) := by
    have d := ((smooth_metric G).differentiable one_ne_zero (x+J u)).hasFDerivAt
    have e := (d.comp u (J.hasFDerivAt.const_add x)).sub_const q
    change fderiv ℝ (fun t => (metric G ∘ fun r => x + J r) t - q) u v = _
    rw [e.fderiv,ContinuousLinearMap.comp_apply,metric_deriv]
  have hs : Simple F (metric G x) 0 := by
    refine ⟨by simp [F],cd.contDiffAt,ContinuousLinearEquiv.refl ℝ (E→ℝ),?_⟩
    ext v e
    have h : deriv G x (L v) = v := DFunLike.congr_fun hL v
    rw [df,map_zero,add_zero]
    change v e = ((2:ℝ) • deriv G x ((1/2:ℝ) • L v)) e
    rw [map_smul,h,smul_smul]
    norm_num
  obtain ⟨b,hb,hc,he,_⟩ := single hs
  refine ⟨fun q => x+J (b q),by simp [hb],
    contDiffAt_const.add (J.contDiff.contDiffAt.comp _ hc),?_⟩
  filter_upwards [he] with q h
  refine ⟨sub_eq_zero.mp h.1,?_⟩
  intro u
  obtain ⟨v,hv⟩ := h.2.2.surjective u
  rw [df] at hv
  exact ⟨(2:ℝ) • J v,by rw [map_smul];exact hv⟩

end FibAffine
