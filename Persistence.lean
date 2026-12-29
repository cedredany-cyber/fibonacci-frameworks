module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/- Simultaneous continuation at an arbitrary finite collection of simple zeros.
   An open side-condition is allowed: slice inequalities or vertex separation. -/
noncomputable section
namespace FibReal
open Filter Set
open scoped Topology ContDiff
variable {T X Y : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def Simple (F : T × X → Y) (t : T) (x : X) : Prop :=
  F (t,x) = 0 ∧ ContDiffAt ℝ 1 F (t,x) ∧
  (fderiv ℝ (fun y => F (t,y)) x).IsInvertible

omit [CompleteSpace T] [CompleteSpace X] [CompleteSpace Y] in
theorem fiber_deriv {F : T × X → Y} {t : T} {x : X}
    (h : ContDiffAt ℝ 1 F (t,x)) :
    fderiv ℝ (fun y => F (t,y)) x =
      (fderiv ℝ F (t,x)).comp (.inr ℝ T X) := by
  have ha : HasFDerivAt (fun y : X => (t,y)) (.inr ℝ T X) x := by
    exact (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  exact ((h.differentiableAt one_ne_zero).hasFDerivAt.comp x ha).fderiv

theorem single {F : T × X → Y} {t : T} {x : X} (h : Simple F t x) :
    ∃ b : T → X, b t = x ∧ ContDiffAt ℝ 1 b t ∧
      (∀ᶠ u in 𝓝 t, Simple F u (b u)) ∧
      ∀ᶠ p in 𝓝 (t,x), F p = 0 ↔ b p.1 = p.2 := by
  obtain ⟨hz,hd,hi⟩ := h
  rw [fiber_deriv hd] at hi
  let b := hd.implicitFunction one_ne_zero hi
  have hb : b t = x := hd.implicitFunction_apply_self one_ne_zero hi
  have hc : ContDiffAt ℝ 1 b t := hd.contDiffAt_implicitFunction one_ne_zero hi
  have hp : Tendsto (fun u => (u,b u)) (𝓝 t) (𝓝 (t,x)) := by
    simpa [hb] using (continuousAt_id.prodMk_nhds hc.continuousAt :
      Tendsto (fun u => (u,b u)) (𝓝 t) (𝓝 (t,b t)))
  have ht : ContinuousAt (fun p => (fderiv ℝ F p).comp (.inr ℝ T X)) (t,x) :=
    (hd.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  refine ⟨b,hb,hc,?_,?_⟩
  · have eq : ∀ᶠ u in 𝓝 t, F (u,b u) = F (t,x) :=
      hd.eventually_apply_implicitFunction one_ne_zero hi
    filter_upwards [eq, hp.eventually (hd.eventually (by simp)),
      hp.eventually (ht.eventually hi.eventually_nhds)] with u he hdu hiu
    exact ⟨he.trans hz,hdu,(fiber_deriv hdu).symm ▸ hiu⟩
  · rw [← hz]
    exact hd.eventually_apply_eq_iff_implicitFunction one_ne_zero hi

omit [NormedSpace ℝ T] [CompleteSpace T] [NormedSpace ℝ X] [CompleteSpace X] in
theorem separate {I : Type*} [Finite I] {t : T} {b : I → T → X}
    (hi : Function.Injective (fun i => b i t))
    (hc : ∀ i, ContinuousAt (b i) t) :
    ∀ᶠ u in 𝓝 t, Function.Injective (fun i => b i u) := by
  have h : ∀ᶠ u in 𝓝 t, ∀ i j, i ≠ j → b i u ≠ b j u := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have hh : b i t - b j t ≠ 0 := sub_ne_zero.mpr (fun e => h (hi e))
    filter_upwards [((hc i).sub (hc j)).eventually_ne hh] with u hu
    exact fun _ => sub_ne_zero.mp hu
  filter_upwards [h] with u hu
  intro i j he
  exact by_contra fun hn => hu i j hn he

theorem simultaneous {I : Type*} [Finite I] {t : T} {x : I → X}
    {F : T × X → Y} {U : Set X} (ho : IsOpen U)
    (hi : Function.Injective x) (h : ∀ i, Simple F t (x i)) (hx : ∀ i, x i ∈ U) :
    ∃ b : I → T → X, (∀ i, b i t = x i) ∧ (∀ i, ContDiffAt ℝ 1 (b i) t) ∧
    ∀ᶠ u in 𝓝 t, Function.Injective (fun i => b i u) ∧
      ∀ i, Simple F u (b i u) ∧ b i u ∈ U := by
  choose b hb hc hs _ using fun i => single (h i)
  have he : Function.Injective (fun i => b i t) := by simpa [hb] using hi
  refine ⟨b,hb,hc,?_⟩
  have hu : ∀ᶠ u in 𝓝 t, ∀ i, b i u ∈ U :=
    eventually_all.mpr fun i => (hc i).continuousAt.eventually
      (ho.eventually_mem (show b i t ∈ U by rw [hb]; exact hx i))
  filter_upwards [separate he (fun i => (hc i).continuousAt), eventually_all.mpr hs,hu]
    with u h₁ h₂ h₃
  exact ⟨h₁, fun i => ⟨h₂ i, h₃ i⟩⟩
end FibReal
