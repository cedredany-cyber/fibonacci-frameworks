module

public import Projective
public import Correction

@[expose] public section

noncomputable section
namespace FibAffine
open FibPencil
open scoped Pointwise
variable {D I J E : Type}

abbrev forms (D : Type) (i : I) := block (id : Proj D I → Proj D I) i
def linearCoord (i : I) (j : Coord D) (y : Proj D I) := y i j
theorem in_block (i : I) (j : Coord D) : linearCoord i j ∈ forms D i :=
  Submodule.subset_span ⟨j,rfl⟩

variable [Fintype D]
theorem linear_dot (i : I) (a : C D) :
    (fun z : Proj D I => dot (xyz (z i)) a) ∈ forms D i := by
  have he : (fun z : Proj D I => dot (xyz (z i)) a) =
      ∑ d, a d • (linearCoord i (some (some d))) := by
    funext z
    simp [dot,xyz,linearCoord,Finset.sum_apply,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ (fun d _ => Submodule.smul_mem _ _ (in_block i _))

theorem bilinear_dot (i j : I) : (fun z : Proj D I => dot (xyz (z i)) (xyz (z j))) ∈
    forms D i * forms D j := by
  have he : (fun z : Proj D I => dot (xyz (z i)) (xyz (z j))) =
      ∑ d, (linearCoord i (some (some d))) * (linearCoord j (some (some d))) := by
    funext z
    simp [dot,xyz,linearCoord,Finset.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ (fun _ _ => Submodule.mul_mem_mul (in_block i _) (in_block j _))

namespace System
variable (G : System D I J E)
def SingleAt (u : I ⊕ E) (i : I) := ∃ e j, u = .inr e ∧ G.r e = .inr j ∧ G.l e = i
def PairAt (u : I ⊕ E) (i j : I) :=
  (u = .inl i ∧ i = j) ∨ ∃ e, u = .inr e ∧ G.l e = i ∧ G.r e = .inl j

omit [Fintype D] in
theorem classify (u : I ⊕ E) : (∃ i, G.SingleAt u i) ∨ ∃ i j, G.PairAt u i j := by
  cases u with
  | inl i => exact Or.inr ⟨i,i,Or.inl ⟨rfl,rfl⟩⟩
  | inr e =>
    cases h : G.r e with
    | inl j => exact Or.inr ⟨G.l e,j,Or.inr ⟨e,rfl,rfl,h⟩⟩
    | inr j => exact Or.inl ⟨G.l e,e,j,rfl,h,rfl⟩

theorem single_degree {u : I ⊕ E} {i : I} (hu : G.SingleAt u i) :
    (fun z => G.projective z u) ∈ forms D i := by
  obtain ⟨e,j,rfl,h,rfl⟩ := hu
  let a := homogenize (shell (G.a j))
  let i := G.l e
  have he : (fun z => G.projective z (.inr e)) =
      t a • (linearCoord i (some none)) + q a • (linearCoord i none)
        - (2:ℂ) • (fun z : Proj D I => dot (xyz (z i)) (xyz a))
        - (G.s e * t a) • (linearCoord i none) := by
    funext z
    simp only [projective,h,vertex,Sum.elim_inr,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    unfold linearCoord
    change q (z i)*t a+q a*t (z i)-2*dot (xyz (z i)) (xyz a)-G.s e*t (z i)*t a =
      t a*q (z i)+q a*t (z i)-2*dot (xyz (z i)) (xyz a)-G.s e*t a*t (z i)
    ring
  rw [he]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (in_block i _)) (Submodule.smul_mem _ _ (in_block i _)))
    (Submodule.smul_mem _ _ (linear_dot i (xyz a)))) (Submodule.smul_mem _ _ (in_block i _))

theorem pair_degree {u : I ⊕ E} {i j : I} (hu : G.PairAt u i j) :
    (fun z => G.projective z u) ∈ forms D i * forms D j := by
  rcases hu with ⟨rfl,rfl⟩|⟨e,rfl,rfl,h⟩
  · exact Submodule.sub_mem _
      (Submodule.mul_mem_mul (in_block i (some none)) (in_block i none)) (bilinear_dot i i)
  · let i := G.l e
    have he : (fun z => G.projective z (.inr e)) =
        linearCoord i (some none) * linearCoord j none +
        linearCoord i none * linearCoord j (some none)
        - (2:ℂ) • (fun z : Proj D I => dot (xyz (z i)) (xyz (z j)))
        - (G.s e:ℂ) • (linearCoord i none * linearCoord j none) := by
      funext z
      simp only [projective,h,vertex,Sum.elim_inl,Pi.sub_apply,Pi.add_apply,
        Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
      unfold linearCoord q t i
      ring
    rw [he]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.mul_mem_mul (in_block i _) (in_block j _))
      (Submodule.mul_mem_mul (in_block i _) (in_block j _)))
      (Submodule.smul_mem _ _ (bilinear_dot i j)))
      (Submodule.smul_mem _ _ (Submodule.mul_mem_mul (in_block i _) (in_block j _)))

variable {H : Proj D I → Y I E}
def Z (H : Proj D I → Y I E) (s : ℂ) (z : Proj D I) := G.pencil H s z = 0

theorem residual {s : ℂ} {z : Proj D I} (hz : G.Z H s z) (u : I ⊕ E) :
    H z u = (1-s) * (H z u - G.projective z u) := by
  have he := congrFun hz u
  change (1-s)*G.projective z u + s*H z u = 0 at he
  linear_combination he

theorem single_remainder {u : I ⊕ E} {i : I} {f : Proj D I → ℂ}
    (hu : G.SingleAt u i) (hf : f ∈ forms D i) (he : ∀ z, H z u = f z) :
    ∃ a ∈ forms D i, ∀ s z, G.Z H s z → f z = (1-s)*a z := by
  refine ⟨_,Submodule.sub_mem _ hf (G.single_degree hu),?_⟩
  intro s z h
  simp only [Pi.sub_apply,←he]
  exact G.residual h u

theorem double_remainder {u : I ⊕ E} {i j : I} {f g : Proj D I → ℂ}
    (hu : G.PairAt u i j) (hf : f ∈ forms D i) (hg : g ∈ forms D j)
    (he : ∀ z, H z u = f z * g z) :
    ∃ a ∈ forms D i * forms D j, ∀ s z, G.Z H s z → f z * g z = (1-s)*a z := by
  refine ⟨_,Submodule.sub_mem _ (Submodule.mul_mem_mul hf hg) (G.pair_degree hu),?_⟩
  intro s z h
  simp only [Pi.sub_apply,Pi.mul_apply,←he]
  exact G.residual h u

variable [Fintype I] [DecidableEq I]

theorem vanish_single (d : ℕ) (L : List (FibHilbert.Form I (Proj D I → ℂ)))
    (h : ∀ i f, (i,f) ∈ L → f ∈ forms D i ∧ ∃ u, G.SingleAt u i ∧ ∀ z, H z u = f z) :
    FibHilbert.Vanish (forms D) (degrees I d)
      (rem (id : Proj D I → Proj D I) d (G.Z H)) L := by
  apply single_vanish
  intro i f hf
  obtain ⟨hl,u,hu,he⟩ := h i f hf
  exact G.single_remainder hu hl he

theorem vanish_double (d : ℕ) (P : FibHilbert.Pairs I (Proj D I → ℂ))
    (h : ∀ i f j g, ((i,f),(j,g)) ∈ P → f ∈ forms D i ∧ g ∈ forms D j ∧
        ∃ u, G.PairAt u i j ∧ ∀ z, H z u = f z*g z) :
    FibHilbert.Double (forms D) (degrees I d)
      (rem (id : Proj D I → Proj D I) d (G.Z H)) P := by
  apply double_vanish
  intro i f j g hf
  obtain ⟨hl,hr,u,hu,he⟩ := h i f j g hf
  exact G.double_remainder hu hl hr he

end System
end FibAffine
