module

public import ProjectiveDegrees

@[expose] public section

noncomputable section
namespace FibAffine
open FibPencil
open scoped ContDiff
variable {D I E : Type} [Fintype I] [Fintype D]
theorem smooth_coord (i : I) (j : Coord D) (x : X D I) :
    ContDiffAt ℂ 1 (fun z => embed z i j) x := by
  have hi (i : I) := (contDiff_apply ℂ (fun _ : I => C D × ℂ) i : ContDiff ℂ 1 _).contDiffAt (x:=x)
  cases j with
  | none => exact contDiffAt_const
  | some j =>
    cases j with
    | none => exact (hi i).snd
    | some j => exact contDiffAt_pi.mp (hi i).fst j

theorem smooth_form {i : I} {f : Proj D I → ℂ} (h : f ∈ forms D i) (x : X D I) :
    ContDiffAt ℂ 1 (fun z => f (embed z)) x := by
  refine Submodule.span_induction (p:=fun f _ => ContDiffAt ℂ 1 (fun z => f (embed z)) x)
    ?_ ?_ ?_ ?_ h
  · rintro _ ⟨j,rfl⟩
    exact smooth_coord i j x
  · exact contDiffAt_const
  · intro _ _ _ _ a b
    exact a.add b
  · intro _ _ _ a
    exact contDiffAt_const.smul a

theorem smooth_product {i j : I} {f : Proj D I → ℂ} (h : f ∈ forms D i * forms D j)
    (x : X D I) : ContDiffAt ℂ 1 (fun z => f (embed z)) x := by
  exact Submodule.mul_induction_on (C:=fun f => ContDiffAt ℂ 1 (fun z => f (embed z)) x)
    h (fun _ hf _ hg => (smooth_form hf x).mul (smooth_form hg x)) (fun _ _ a b => a.add b)

variable [Fintype E]
theorem smooth_end {H : Proj D I → Y I E}
    (h : ∀ u, (∃ i : I, (fun z => H z u) ∈ forms D i) ∨
      ∃ i j : I, (fun z => H z u) ∈ forms D i * forms D j) (x : X D I) :
    ContDiffAt ℂ 1 (fun z => H (embed z)) x := by
  apply contDiffAt_pi.mpr
  intro u
  rcases h u with ⟨_,h⟩ | ⟨_,_,h⟩
  · exact smooth_form h x
  · exact smooth_product h x

theorem smooth_factors {H : Proj D I → Y I E}
    (h : ∀ u, (∃ i f, f ∈ forms D i ∧ ∀ z, H z u = f z) ∨
      ∃ i f j g, f ∈ forms D i ∧ g ∈ forms D j ∧ ∀ z, H z u = f z * g z) (x : X D I) :
    ContDiffAt ℂ 1 (fun z => H (embed z)) x := by
  apply smooth_end
  intro u
  rcases h u with ⟨i,f,hf,he⟩ | ⟨i,f,j,g,hf,hg,he⟩
  · exact Or.inl ⟨i,(funext he : (fun z => H z u) = f).symm ▸ hf⟩
  · have eq : (fun z => H z u) = f*g := funext he
    exact Or.inr ⟨i,j,eq.symm ▸ Submodule.mul_mem_mul hf hg⟩
end FibAffine
