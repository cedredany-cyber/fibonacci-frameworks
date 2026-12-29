module

public import Proper
public import AnchorKernel
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

noncomputable section
namespace FibLift
open Matrix
variable {D J W : Type} [Fintype D] [DecidableEq D]

def Proper (x z : W → V D) : Prop :=
  ∃ (M : Matrix D D ℝ) (b : V D), M.det = 1 ∧
    (∀ v w, dp (M *ᵥ v) (M *ᵥ w) = dp v w) ∧ ∀ i, M *ᵥ x i + b = z i

variable {x y z : W → V D}

theorem Proper.refl (x : W → V D) : Proper x x :=
  ⟨1,0,Matrix.det_one, by simp, by simp⟩

theorem Proper.trans (h : Proper x y) (k : Proper y z) : Proper x z := by
  obtain ⟨M,b,hm,hi,he⟩ := h
  obtain ⟨N,c,hn,hj,hf⟩ := k
  refine ⟨N * M, N *ᵥ b + c, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul, hn, hm, mul_one]
  · intro v w
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hj, hi]
  · intro i
    rw [← Matrix.mulVec_mulVec, ← add_assoc, ← Matrix.mulVec_add, he, hf]

theorem Proper.symm (h : Proper x y) : Proper y x := by
  obtain ⟨M,b,hm,hi,he⟩ := h
  have hu : IsUnit M.det := hm.symm ▸ isUnit_one
  refine ⟨M⁻¹, -(M⁻¹ *ᵥ b), ?_, ?_, ?_⟩
  · simp [Matrix.det_nonsing_inv,hm]
  · intro v w
    rw [← hi, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M hu, Matrix.one_mulVec, Matrix.one_mulVec]
  · intro i
    rw [← he, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu,
      Matrix.one_mulVec, add_assoc, add_neg_cancel, add_zero]

theorem Proper.lengths (h : Proper x z) (i j : W) : len (z i) (z j) = len (x i) (x j) := by
  obtain ⟨M,b,_,hi,he⟩ := h
  rw [← he,← he,len,len,add_sub_add_right_eq_sub, ← Matrix.mulVec_sub, hi]

theorem Proper.inj (h : Proper x z) (hi : Function.Injective x) : Function.Injective z := by
  obtain ⟨M,b,_,_,he⟩ := h.symm
  intro i j e
  exact hi (by rw [← he i, ← he j, e])

theorem Proper.same_image (h : Proper x z) (k : Proper y z) : Proper x y := h.trans k.symm

theorem Proper.rigid (h : Proper x z) {edge : W → W → Prop} (hr : FibAffine.Rigid edge x) :
    FibAffine.Rigid edge z := by
  obtain ⟨M,b,hm,hi,he⟩ := h
  have hu : IsUnit M.det := hm.symm ▸ isUnit_one
  have inv₁ (u : V D) : M⁻¹ *ᵥ M *ᵥ u = u := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul M hu,Matrix.one_mulVec]
  have inv₂ (u : V D) : M *ᵥ M⁻¹ *ᵥ u = u := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M hu,Matrix.one_mulVec]
  have pull (u v : V D) : dp (M *ᵥ u) v = dp u (M⁻¹ *ᵥ v) := by
    rw [← hi u (M⁻¹ *ᵥ v), inv₂]
  intro w hw
  let v : W → V D := fun i => M⁻¹ *ᵥ w i
  have hv (i j) (hij : edge i j) : dp (x i - x j) (v i - v j) = 0 := by
    have hh := hw i j hij
    rw [← he i, ← he j, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub, pull,
        Matrix.mulVec_sub] at hh
    exact hh
  obtain ⟨T,c,ht,hvT⟩ := hr v hv
  let U := M.mulVecLin.comp (T.comp M⁻¹.mulVecLin)
  have hU (v : V D) : U v = M *ᵥ T (M⁻¹ *ᵥ v) := rfl
  refine ⟨U, M *ᵥ c - U b, ?_, ?_⟩
  · intro i j
    rw [hU,hU,pull,pull,ht]
  · intro i
    have hh := congrArg M.mulVec (hvT i)
    unfold v at hh
    rw [inv₂,Matrix.mulVec_add] at hh
    rw [hh, ← he i, map_add, hU (M *ᵥ x i),inv₁, add_assoc]
    rw [add_comm (U b),sub_add_cancel]

variable [Fintype J] [Nonempty J]

theorem normalize (x : W → V D) (a : J → W) (y : J → V D)
    (hc : Fintype.card J = Fintype.card D)
    (he : ∀ i j, len (x (a i)) (x (a j)) = len (y i) (y j))
    {edge : W → W → Prop} (h : FibAffine.Rigid edge x) :
    ∃ z : W → V D, (∀ j, z (a j) = y j) ∧
      (∀ i j, len (z i) (z j) = len (x i) (x j)) ∧ FibAffine.Rigid edge z ∧ Proper x z := by
  obtain ⟨M,b,hm,hi,ha⟩ := proper_anchors (fun j => x (a j)) y hc he
  let z : W → V D := fun i => M *ᵥ x i + b
  have hp : Proper x z := ⟨M,b,hm,hi,fun _ => rfl⟩
  exact ⟨z,ha,hp.lengths,hp.rigid h,hp⟩

end FibLift
