module

public import AffineModel

@[expose] public section

noncomputable section
namespace FibAffine.System
open Finset
open scoped ContDiff
variable {D I J E : Type} [Fintype D]
variable (G : System D I J E)

theorem shift (x v : X D I) (i : I ⊕ J) (z : ℂ) :
    G.value (x + z • v) i = G.value x i + z • delta v i := by
  cases i with
  | inl i => rfl
  | inr i => simp [value,delta]

theorem dot_rate (x y u v : C D) :
    HasDerivAt (fun z : ℂ => dot (x + z • u) (y + z • v))
      (dot u y + dot x v) 0 := by
  have hc (a b : C D) (i : D) : HasDerivAt (fun z : ℂ => (a + z • b) i) (b i) 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).mul_const (b i)).const_add (a i))
  have hh := HasDerivAt.fun_sum (u:=univ) (fun i _ => (hc x u i).fun_mul (hc y v i))
  simpa [dot,sum_add_distrib] using hh

omit [Fintype D] in
theorem scalar_rate (x v : C D × ℂ) :
    HasDerivAt (fun z : ℂ => (x + z • v).2) v.2 0 := by
  simpa using (((hasDerivAt_id' (0:ℂ)).mul_const v.2).const_add x.2)
theorem quad_rate (x v : C D × ℂ) :
    HasDerivAt (fun z : ℂ => quad (x + z • v)) (dquad x v) 0 := by
  have h := (scalar_rate x v).fun_sub (dot_rate x.1 x.1 v.1 v.1)
  rw [dot_swap v.1,←two_mul] at h
  exact h
theorem pair_rate (x y u v : C D × ℂ) (s : ℝ) :
    HasDerivAt (fun z : ℂ => pair (x + z • u) (y + z • v) s) (dpair x y u v) 0 := by
  exact (((scalar_rate x u).fun_add (scalar_rate y v)).fun_sub
    ((dot_rate x.1 y.1 u.1 v.1).const_mul 2)).sub_const (s:ℂ)
theorem rate (x v : X D I) (b : I ⊕ E) :
    HasDerivAt (fun z : ℂ => G.affine (x + z • v) b) (G.lin x v b) 0 := by
  cases b with
  | inl i => exact quad_rate _ _
  | inr e =>
    simp only [affine,lin,shift]
    exact pair_rate _ _ _ _ _

variable [Fintype I] [Fintype E]
theorem smooth (x : X D I) : ContDiffAt ℂ 1 G.affine x := by
  have hi (i : I) := (contDiff_apply ℂ (fun _ : I => C D × ℂ) i : ContDiff ℂ 1 _).contDiffAt (x:=x)
  have hj (j : I ⊕ J) : ContDiffAt ℂ 1 (fun y => G.value y j) x := by
    cases j with
    | inl i => exact hi i
    | inr j => exact contDiffAt_const
  have hd {f g : X D I → C D} (hf : ContDiffAt ℂ 1 f x) (hg : ContDiffAt ℂ 1 g x) :
      ContDiffAt ℂ 1 (fun y => dot (f y) (g y)) x :=
    ContDiffAt.sum fun d _ => (contDiffAt_pi.mp hf d).mul (contDiffAt_pi.mp hg d)
  apply contDiffAt_pi.mpr
  intro b
  cases b with
  | inl i => exact (hi i).snd.sub (hd (hi i).fst (hi i).fst)
  | inr e =>
    have u := hi (G.l e)
    have v := hj (G.r e)
    exact ((u.snd.add v.snd).sub (contDiffAt_const.mul (hd u.fst v.fst))).sub contDiffAt_const

theorem derivative (x v : X D I) : fderiv ℂ G.affine x v = G.lin x v := by
  let g := fun z : ℂ => x + z • v
  have hg : HasDerivAt g v 0 := by
    simpa [g] using (((hasDerivAt_id' (0:ℂ)).smul_const v).const_add x)
  have h : HasFDerivAt G.affine (fderiv ℂ G.affine x) (g 0) := by
    rw [show g 0 = x by simp [g]]
    exact ((G.smooth x).differentiableAt one_ne_zero).hasFDerivAt
  have d := h.comp_hasDerivAt (0:ℂ) hg
  funext b
  let pr : Y I E →L[ℂ] ℂ := ContinuousLinearMap.proj b
  exact (pr.hasFDerivAt.comp_hasDerivAt 0 d).unique (G.rate x v b)

theorem nonsingular {x : I → R D} (h : G.Pinned x)
    (count : Fintype.card E = Fintype.card I * Fintype.card D) :
    (fderiv ℂ G.affine (root x)).IsInvertible := by
  let L := fderiv ℂ G.affine (root x)
  have hi : Function.Injective L.toLinearMap := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro v hv
    exact G.lin_inj h v ((G.derivative _ _).symm.trans hv)
  have hf : Module.finrank ℂ (X D I) = Module.finrank ℂ (Y I E) := by
    simp [X,Y,C,Module.finrank_pi_fintype,Module.finrank_prod,Module.finrank_self,count]
    ring
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap) hf).mp hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem simple {x : I → R D} (h : G.Pinned x) (hs : G.Solves x)
    (count : Fintype.card E = Fintype.card I * Fintype.card D)
    {F : ℂ × X D I → Y I E} (start : ∀ x, F (0,x) = G.affine x)
    (reg : ContDiffAt ℂ 1 F (0,root x)) :
    FibComplex.Simple F 0 (root x) := by
  refine ⟨(start _).trans (G.affine_zero hs),reg,?_⟩
  rw [show (fun y => F (0,y)) = G.affine from funext start]
  exact G.nonsingular h count

end FibAffine.System
