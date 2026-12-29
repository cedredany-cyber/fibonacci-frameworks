module

public import Interpolation
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import ComplexPersistence

@[expose] public section

/-!
Finite interpolation obstruction for a multiprojective pencil.
The matrix M may be of arbitrary polynomial degree in the parameter.
The matrix hypothesis is checked at the single specialization s = 1.
-/
noncomputable section
namespace FibPencil
open Filter Matrix Polynomial
open scoped Topology

variable {J ι κ : Type} [Fintype J] [DecidableEq J]
variable [Fintype ι] [Fintype κ] [DecidableEq ι] {N D B : ℕ}

def atParam (M : Matrix J J (Polynomial ℂ)) (s : ℂ) : Matrix J J ℂ :=
  (Polynomial.evalRingHom s).mapMatrix M

theorem regular (M : Matrix J J (Polynomial ℂ)) (h : (atParam M 1).det ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Surjective (atParam M s).mulVec := by
  have hm : M.det ≠ 0 := by
    intro he
    apply h
    rw [atParam, ← RingHom.map_det, he, map_zero]
  have hg := (Polynomial.eventually_cofinite_not_isRoot hm).filter_mono
    (nhdsNE_le_cofinite (0 : ℂ))
  filter_upwards [hg] with s hs
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, atParam, ← RingHom.map_det]
  exact hs

omit [DecidableEq J] in
theorem support_bound (A : Matrix (Fin N) J ℂ) (hs : Function.Surjective A.mulVec)
    (S : Finset J) (hS : ∀ j ∉ S, ∀ i, A i j = 0) : N ≤ S.card := by
  classical
  let R : Matrix (Fin N) (↥S) ℂ := A.submatrix id Subtype.val
  have hR : Function.Surjective R.mulVecLin := by
    intro w
    obtain ⟨v, rfl⟩ := hs w
    refine ⟨fun j => v j.val, ?_⟩
    funext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_apply, dotProduct, row_apply, R,
      submatrix_apply, id_eq]
    rw [← Finset.sum_subtype S (p := fun j => j ∈ S) (fun _ => Iff.rfl)
      (fun j => A i j * v j)]
    exact Finset.sum_subset (Finset.subset_univ S)
      (fun j _ hj => by rw [hS j hj i, zero_mul])
  simpa only [Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_surjective hR

abbrev Words (ι κ : Type) (D : ℕ) := ι → Fin D → κ

def evMat (x : Fin N → ι → κ → ℂ) : Matrix (Fin N) (Words ι κ D) ℂ :=
  Matrix.of fun i m => ∏ b, ∏ u, x i b (m b u)

theorem ev_mul (x : Fin N → ι → κ → ℂ) (v : Words ι κ D → ℂ) :
    (evMat x).mulVec v = FibInterp.eval x v := by
  funext i
  simp only [evMat, Matrix.mulVec_apply, dotProduct, row_apply, of_apply, FibInterp.eval]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem ev_entry (x : Fin N → ι → κ → ℂ) (A : Matrix (Words ι κ D) (Words ι κ D) ℂ)
    (i : Fin N) (j : Words ι κ D) :
    (evMat (D:=D) x * A) i j = FibInterp.eval x (A.col j) i := by
  rw [← ev_mul]
  rfl

theorem bound (x : Fin N → ι → κ → ℂ)
    (hn : ∀ i b, ∃ r, x i b r ≠ 0)
    (hd : ∀ i j, i ≠ j → ∃ b r s, x i b r * x j b s ≠ x j b r * x i b s)
    (hD : N ≤ D)
    (A : Matrix (Words ι κ D) (Words ι κ D) ℂ) (ha : Function.Surjective A.mulVec)
    (S : Finset (Words ι κ D)) (hz : ∀ j ∉ S, ∀ i, FibInterp.eval x (A.col j) i = 0) :
    N ≤ S.card := by
  classical
  apply support_bound (evMat (D:=D) x * A) _ S
  · intro j hj i
    rw [ev_entry]
    exact hz j hj i
  · intro w
    obtain ⟨v, hv⟩ := FibInterp.surjective x hn hd hD w
    obtain ⟨c, hc⟩ := ha v
    exact ⟨c, by rw [← Matrix.mulVec_mulVec, hc, ev_mul, hv]⟩

variable [DecidableEq κ]

theorem obstruction (M : Matrix (Words ι κ D) (Words ι κ D) (Polynomial ℂ))
    (h : (atParam M 1).det ≠ 0) (hD : B + 1 ≤ D) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ (x : Fin (B+1) → ι → κ → ℂ),
      (∀ i b, ∃ r, x i b r ≠ 0) →
      (∀ i j, i ≠ j → ∃ b r t, x i b r * x j b t ≠ x j b r * x i b t) →
      ∀ S : Finset (Words ι κ D), S.card ≤ B →
        ¬ (∀ j ∉ S, ∀ i, FibInterp.eval x ((atParam M s).col j) i = 0) := by
  filter_upwards [regular M h] with s hs
  intro x hn hd S hc hz
  have h₁ := bound x hn hd hD _ hs S hz
  omega



variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- The extra point need not be simple. It must remain a zero along this pencil. -/
theorem persistent_extra {U : Set X} (ho : IsOpen U)
    (F : ℂ × X → Y) (x : Fin B → X) (hi : Function.Injective x)
    (hx : ∀ i, x i ∈ U) (hs : ∀ i, FibComplex.Simple F 0 (x i))
    (y : X) (hy : y ∈ U) (he : y ∉ Set.range x) (hfix : ∀ s, F (s,y) = 0) :
    ∀ᶠ s in 𝓝 (0 : ℂ), ∃ z : Fin (B+1) → X, Function.Injective z ∧
      ∀ i, z i ∈ U ∧ F (s,z i) = 0 := by
  have hx' (i : Fin B) : x i ∈ U \ {y} :=
    ⟨hx i, fun e => he ⟨i, Set.mem_singleton_iff.mp e⟩⟩
  obtain ⟨b, _, _, hb⟩ := FibComplex.simultaneous (ho.sdiff isClosed_singleton) hi hs hx'
  filter_upwards [hb] with s h
  let bs : Fin B → X := fun i => b i s
  have hbs : y ∉ Set.range bs := by
    rintro ⟨i, hiy⟩
    exact (h.2 i).2.2 (Set.mem_singleton_iff.mpr hiy)
  refine ⟨Fin.cons y bs, Fin.cons_injective_iff.mpr ⟨hbs,h.1⟩, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨hy,hfix s⟩
  | succ i => exact ⟨(h.2 i).2.1,(h.2 i).1.1⟩

def evAt (p : ι → κ → ℂ) (c : Words ι κ D → ℂ) : ℂ :=
  ∑ m, c m * ∏ b, ∏ u, p b (m b u)

/-- A tailored pencil through y excludes y as an extra zero, without
    assuming simplicity or even isolation of y. Only B marked roots are
    assumed simple. The evaluation condition is required exclusively
    for actual zeros in the chosen open chart U. -/
theorem exclude_extra {U : Set X} (ho : IsOpen U)
    (embed : X → ι → κ → ℂ)
    (hn : ∀ z ∈ U, ∀ b, ∃ r, embed z b r ≠ 0)
    (hd : ∀ z ∈ U, ∀ z' ∈ U, z ≠ z' →
      ∃ b r t, embed z b r * embed z' b t ≠ embed z' b r * embed z b t)
    (F : ℂ × X → Y) (x : Fin B → X) (hi : Function.Injective x)
    (hx : ∀ i, x i ∈ U) (hs : ∀ i, FibComplex.Simple F 0 (x i))
    (y : X) (hy : y ∈ U) (hfix : ∀ s, F (s,y) = 0)
    (M : Matrix (Words ι κ D) (Words ι κ D) (Polynomial ℂ))
    (h : (atParam M 1).det ≠ 0) (hD : B + 1 ≤ D)
    (S : Finset (Words ι κ D)) (hc : S.card ≤ B)
    (hz : ∀ s, ∀ z ∈ U, F (s,z) = 0 → ∀ j ∉ S, evAt (embed z) ((atParam M s).col j) = 0) :
    y ∈ Set.range x := by
  by_contra he
  have hp := (persistent_extra ho F x hi hx hs y hy he hfix).filter_mono
    (show 𝓝[≠] (0 : ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨s, h₁, z, hin, good⟩ := ((obstruction M h hD).and hp).exists
  apply h₁ (fun i => embed (z i)) (fun i => hn _ (good i).1)
    (fun i k hik => hd _ (good i).1 _ (good k).1 (fun e => hik (hin e))) S hc
  intro j hj i
  exact hz s _ (good i).1 (good i).2 j hj

end FibPencil
