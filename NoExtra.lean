module

public import Correction

@[expose] public section

noncomputable section
namespace FibPencil
open Filter
open scoped Topology

variable {ι κ X Y : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- A cover for the single tailored pencil through a proposed extra zero
    suffices. The candidate itself may be singular or non-isolated. -/
theorem no_extra {B D : ℕ} {U : Set X} (ho : IsOpen U)
    (emb : X → ι → κ → ℂ)
    (hn : ∀ z ∈ U, ∀ b, ∃ r, emb z b r ≠ 0)
    (hd : ∀ z ∈ U, ∀ z' ∈ U, z ≠ z' →
      ∃ b r t, emb z b r * emb z' b t ≠ emb z' b r * emb z b t)
    (F : ℂ × X → Y) (x : Fin B → X) (hi : Function.Injective x)
    (hx : ∀ i, x i ∈ U) (hs : ∀ i, FibComplex.Simple F 0 (x i))
    (y : X) (hy : y ∈ U) (hfix : ∀ s, F (s,y) = 0)
    (cover : FibHilbert.Covers (block emb) (degrees ι D)
      (rem emb D (fun s z => z ∈ U ∧ F (s,z) = 0)) B) (hD : B+1 ≤ D) :
    y ∈ Set.range x := by
  by_contra he
  have hp := (persistent_extra ho F x hi hx hs y hy he hfix).filter_mono
    (show 𝓝[≠] (0 : ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨s,h,z,hin,good⟩ :=
    ((cover_obstruction emb D _ cover hD).and hp).exists
  exact h z good (fun i => hn _ (good i).1)
    (fun i j hij => hd _ (good i).1 _ (good j).1 (fun e => hij (hin e)))

end FibPencil
