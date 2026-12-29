module

public import WordSpan
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

noncomputable section
namespace FibPencil
open Polynomial
variable {κ H ι Ω : Type} [Fintype κ]

def generalRows (ℓ : H → ((κ → ℂ) →ₗ[ℂ] ℂ)) :=
  ∀ S : Finset H, S.card = Fintype.card κ →
    Submodule.span ℂ (ℓ '' (S : Set H)) = ⊤

theorem eval_block (emb : Ω → ι → κ → ℂ) (i : ι) :
    ∃ E : ((κ → ℂ) →ₗ[ℂ] ℂ) →ₗ[ℂ] (Ω → ℂ),
      (∀ r z, E r z = r (emb z i)) ∧ LinearMap.range E = block emb i := by
  let E : ((κ → ℂ) →ₗ[ℂ] ℂ) →ₗ[ℂ] (Ω → ℂ) :=
    { toFun := fun r z => r (emb z i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let projections : κ → ((κ → ℂ) →ₗ[ℂ] ℂ) := fun j => LinearMap.proj j
  have hp : Submodule.span ℂ (Set.range projections) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    have hh : ∃ j, z j ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    obtain ⟨j,hj⟩ := hh
    exact ⟨projections j,⟨j,rfl⟩,hj⟩
  refine ⟨E, fun _ _ => rfl, ?_⟩
  rw [LinearMap.range_eq_map, ← hp, Submodule.map_span, ← Set.range_comp]
  rfl

def vandRow (t : H → ℂ) (h : H) : (κ → ℂ) →ₗ[ℂ] ℂ where
  toFun x := ∑ j : κ, x j * (t h) ^ (Fintype.equivFin κ j).val
  map_add' := by intros; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intros
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

def rowPoly (x : κ → ℂ) : Polynomial ℂ :=
  ∑ j : κ, C (x j) * X ^ (Fintype.equivFin κ j).val

theorem row_eval (x : κ → ℂ) (t : H → ℂ) (h : H) :
    (rowPoly x).eval (t h) = vandRow t h x := by
  simp [rowPoly, eval_finsetSum, vandRow]

theorem row_coeff (x : κ → ℂ) (j : κ) :
    (rowPoly x).coeff (Fintype.equivFin κ j).val = x j := by
  classical
  rw [rowPoly,finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro k _ h
    have ne : (Fintype.equivFin κ j).val ≠ (Fintype.equivFin κ k).val :=
      fun he => h ((Fintype.equivFin κ).injective (Fin.ext he)).symm
    rw [coeff_C_mul_X_pow,ite_eq_right ne]
  · simp

variable [Nonempty κ]

theorem row_degree (x : κ → ℂ) : (rowPoly x).natDegree < Fintype.card κ := by
  have hn := Fintype.card_pos (α := κ)
  have bd : (rowPoly x).natDegree ≤ Fintype.card κ - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply le_trans (natDegree_C_mul_le _ _)
    rw [natDegree_X_pow]
    have := (Fintype.equivFin κ i).isLt
    omega
  omega

theorem separates_rows (t : H → ℂ) (ht : Function.Injective t)
    (S : Finset H) (hS : S.card = Fintype.card κ) (x : κ → ℂ) (hx : x ≠ 0) :
    ∃ i ∈ S, vandRow t i x ≠ 0 := by
  by_contra! h
  have hf : Function.Injective (fun i : S => t i.val) := ht.comp Subtype.val_injective
  have hz : rowPoly x = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hf
    · intro i
      rw [row_eval]
      exact h i i.property
    · rw [Fintype.card_coe,hS]
      exact row_degree x
  apply hx
  funext j
  rw [← row_coeff x j, hz]
  rfl

theorem vandermonde_rows (t : H → ℂ) (ht : Function.Injective t) :
    generalRows (κ := κ) (vandRow t) := by
  intro S hS
  apply Submodule.span_eq_top_of_ne_zero
  intro z hz
  obtain ⟨i,hi,hu⟩ := separates_rows t ht S hS z hz
  exact ⟨_,⟨i,hi,rfl⟩,hu⟩


omit [Nonempty κ] [Fintype κ] in
theorem change_of_basis (z w : κ → ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    ∃ G : (κ → ℂ) ≃ₗ[ℂ] (κ → ℂ), G z = w := by
  let e := LinearEquiv.toSpanNonzeroSingleton ℂ (κ → ℂ) z hz
  let f := LinearEquiv.toSpanNonzeroSingleton ℂ (κ → ℂ) w hw
  obtain ⟨G,hG⟩ := Submodule.exists_linearEquiv_restrict_eq (e.symm.trans f)
  refine ⟨G, ?_⟩
  have hh := hG (e 1)
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at hh
  simpa only [e,f,LinearEquiv.toSpanNonzeroSingleton_one] using hh.symm

theorem force_rows (t : H → ℂ) (ht : Function.Injective t)
    (T : Finset H) (hT : T.card < Fintype.card κ) (z : κ → ℂ) (hz : z ≠ 0) :
    ∃ ℓ : H → ((κ → ℂ) →ₗ[ℂ] ℂ), generalRows ℓ ∧ ∀ i ∈ T, ℓ i z = 0 := by
  let V : (κ → ℂ) →ₗ[ℂ] (↥T → ℂ) := LinearMap.pi fun i => vandRow t i.val
  have hker : LinearMap.ker V ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa only [Module.finrank_pi, Fintype.card_coe] using hT
  obtain ⟨w, hw, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  obtain ⟨G,hG⟩ := change_of_basis z w hz hne
  let ℓ (i : H) := (vandRow t i).comp G.toLinearMap
  refine ⟨ℓ, ?_, ?_⟩
  · intro S hS
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    have hg : G x ≠ 0 := fun he => hx (G.injective (he.trans (map_zero G).symm))
    obtain ⟨i,hi,hu⟩ := separates_rows t ht S hS (G x) hg
    exact ⟨ℓ i,⟨i,hi,rfl⟩,hu⟩
  · intro i hi
    change vandRow t i (G z) = 0
    rw [hG]
    exact congrFun (LinearMap.mem_ker.mp hw) (⟨i,hi⟩ : T)

end FibPencil
