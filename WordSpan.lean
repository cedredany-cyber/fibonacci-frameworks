module

public import Pencil
public import Mathlib.Algebra.Algebra.Operations

@[expose] public section

noncomputable section
namespace FibPencil
open scoped Pointwise

variable {ι κ Ω : Type} [Fintype ι] {D : ℕ}

def U (b : ι) : Submodule ℂ ((ι → κ → ℂ) → ℂ) :=
  Submodule.span ℂ (Set.range (fun j : κ => fun p : ι → κ → ℂ => p b j))

def wordEval (m : Words ι κ D) (p : ι → κ → ℂ) : ℂ := ∏ b, ∏ u, p b (m b u)

def degrees (ι : Type) [Fintype ι] (D : ℕ) : Multiset ι :=
  ∑ b : ι, Multiset.replicate D b

def block (embed : Ω → ι → κ → ℂ) (b : ι) : Submodule ℂ (Ω → ℂ) :=
  Submodule.span ℂ (Set.range (fun j : κ => fun p : Ω => embed p b j))

theorem prod_degrees {M : Type} [CommMonoid M] (f : ι → M) (d : ℕ) :
    ((degrees ι d).map f).prod = ∏ b, (f b)^d := by
  classical
  have aux (s : Finset ι) :
      ((∑ b ∈ s, Multiset.replicate d b).map f).prod = ∏ b ∈ s, (f b)^d := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, Multiset.map_add, Multiset.prod_add,
        Multiset.map_replicate, Multiset.prod_replicate, ih]
  exact aux Finset.univ

theorem prod_pow_range {M : Type} [CommMonoid M] (f : ι → κ → M) (d : ℕ) :
    (∏ b, (Set.range (f b))^d) =
      Set.range (fun m : Words ι κ d => ∏ b, ∏ u, f b (m b u)) := by
  ext z
  rw [Set.mem_fintype_prod]
  constructor
  · rintro ⟨g, hg, rfl⟩
    choose h hm he using fun b => Set.mem_pow_iff_prod.mp (hg b)
    choose m mm using fun b u => (hm b u : ∃ j, f b j = h b u)
    exact ⟨m, by simp only [mm,he]⟩
  · rintro ⟨m,rfl⟩
    refine ⟨fun b => ∏ u, f b (m b u), ?_, rfl⟩
    intro b
    exact Set.mem_pow_iff_prod.mpr ⟨fun u => f b (m b u), fun u => ⟨m b u,rfl⟩, rfl⟩

theorem block_span (embed : Ω → ι → κ → ℂ) (d : ℕ) :
    ((degrees ι d).map (block embed)).prod =
      Submodule.span ℂ (Set.range (fun m : Words ι κ d => fun p => wordEval m (embed p))) := by
  let f (b : ι) (j : κ) (p : Ω) := embed p b j
  rw [prod_degrees]
  change (∏ b, (Submodule.span ℂ (Set.range (f b)))^d) = _
  simp only [Submodule.span_pow]
  rw [Submodule.prod_span, prod_pow_range f d]
  congr 2
  funext m p
  simp only [Finset.prod_apply, f, wordEval]

theorem word_span :
    ((degrees ι D).map (U (κ := κ))).prod =
      Submodule.span ℂ (Set.range (wordEval (ι := ι) (κ := κ) (D := D))) :=
  block_span (id : (ι → κ → ℂ) → ι → κ → ℂ) D

variable [Fintype κ] [DecidableEq ι] {N : ℕ}

theorem block_surjective (embed : Ω → ι → κ → ℂ) (x : Fin N → Ω)
    (hn : ∀ i b, ∃ r, embed (x i) b r ≠ 0)
    (hd : ∀ i j, i ≠ j → ∃ b r s, embed (x i) b r * embed (x j) b s ≠
      embed (x j) b r * embed (x i) b s)
    (hD : N ≤ D) :
    Function.Surjective (fun a : ↥(((degrees ι D).map (block embed)).prod) =>
      fun i : Fin N => a.val (x i)) := by
  intro y
  obtain ⟨c, hc⟩ := FibInterp.surjective (fun i => embed (x i)) hn hd hD y
  let v (m : Words ι κ D) := fun p => wordEval m (embed p)
  have hm : (∑ m, c m • v m) ∈ ((degrees ι D).map (block embed)).prod := by
    rw [block_span]
    refine Submodule.sum_mem _ (fun m _ => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m,rfl⟩)
  refine ⟨⟨_,hm⟩, ?_⟩
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact congrFun hc i

end FibPencil
