module

public import Leaf
public import GeneralPosition

@[expose] public section

noncomputable section
namespace FibPencil
variable {ι κ Ω : Type} [Fintype κ]

theorem row_generators (emb : Ω → ι → κ → ℂ)
    (ℓ : ι → ℕ → ((κ → ℂ) →ₗ[ℂ] ℂ))
    (h : ∀ i, generalRows (ℓ i)) :
    FibHilbert.Generators (block emb) (fun i a x => ℓ i a (emb x i)) (Fintype.card κ) := by
  constructor
  · intro i a
    obtain ⟨E,he,hr⟩ := eval_block emb i
    rw [←hr]
    exact ⟨ℓ i a,funext (he _)⟩
  · intro i T ht
    obtain ⟨E,he,hr⟩ := eval_block emb i
    rw [←hr,LinearMap.range_eq_map,← h i T ht,Submodule.map_span,Set.image_image]
    have eq : (fun a => E (ℓ i a)) = (fun a x => ℓ i a (emb x i)) := by
      funext a x; exact he _ _
    rw [eq]

variable [Nonempty κ]

theorem forced_generators (emb : Ω → ι → κ → ℂ) (z : Ω) (hz : ∀ i, emb z i ≠ 0)
    (T : ι → Finset ℕ) (ht : ∀ i, (T i).card < Fintype.card κ) :
    ∃ ℓ : ι → ℕ → ((κ → ℂ) →ₗ[ℂ] ℂ),
      FibHilbert.Generators (block emb) (fun i a x => ℓ i a (emb x i)) (Fintype.card κ) ∧
      ∀ i, ∀ a ∈ T i, ℓ i a (emb z i) = 0 := by
  choose ℓ h₁ h₂ using fun i =>
    force_rows (fun j : ℕ => (j:ℂ)) Nat.cast_injective (T i) (ht i) (emb z i) (hz i)
  exact ⟨ℓ,row_generators emb ℓ h₁,h₂⟩

end FibPencil

namespace FibPencil
open FibHilbert

variable {ι κ Ω : Type} [Fintype κ] [Nonempty κ] [DecidableEq ι]

theorem forced_list (emb : Ω → ι → κ → ℂ) (z : Ω) (hz : ∀ i, emb z i ≠ 0)
    (M : List (Form ι ℕ)) (hm : ∀ i, (M.map Prod.fst).count i < Fintype.card κ) :
    ∃ ℓ : ι → ℕ → ((κ → ℂ) →ₗ[ℂ] ℂ),
      Generators (FibPencil.block emb) (fun i a x => ℓ i a (emb x i)) (Fintype.card κ) ∧
      ∀ i a, (i,a) ∈ M → ℓ i a (emb z i) = 0 := by
  let T (i : ι) := ((M.filter (fun x => x.1 == i)).map Prod.snd).toFinset
  have ht (i : ι) : (T i).card < Fintype.card κ := by
    refine lt_of_le_of_lt (List.toFinset_card_le _) ?_
    have h := hm i
    rw [List.count_eq_length_filter,List.filter_map,List.length_map] at h
    rw [List.length_map]
    exact h
  obtain ⟨ℓ,gen,he⟩ := forced_generators emb z hz T ht
  refine ⟨ℓ,gen,fun i a ha => he i a ?_⟩
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨(i,a),List.mem_filter.mpr ⟨ha,by simp⟩,rfl⟩)

end FibPencil
