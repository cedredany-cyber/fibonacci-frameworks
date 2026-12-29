module

public import Bound
public import Correction
public import PencilControl
public import Score

@[expose] public section

noncomputable section
namespace FibPencil
open Filter FibHilbert
open scoped Topology
variable {ι κ Ω : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem enough (D : ℕ) (i : ι) : D ≤ (degrees ι D).count i := by
  have sub : Multiset.replicate D i ≤ degrees ι D := by
    unfold degrees
    exact Finset.single_le_sum (f:=fun i => Multiset.replicate D i)
      (fun x _ => Multiset.zero_le _) (Finset.mem_univ _)
  simpa only [Multiset.count_replicate_self] using Multiset.le_iff_count.mp sub i

structure SplitData (emb : Ω → ι → κ → ℂ) (Z : ℂ → Ω → Prop) (B : ℕ) where
  singles : List (Form ι (Ω → ℂ))
  doubles : Pairs ι (Ω → ℂ)
  accept : List ι → Bool
  position : general (FibPencil.block emb) accept doubles singles
  size : score accept doubles singles = B
  one : ∀ i f, (i,f) ∈ singles → ∃ a ∈ FibPencil.block emb i, ∀ s z, Z s z → f z = (1-s)*a z
  two : ∀ i f j g, ((i,f),(j,g)) ∈ doubles →
    ∃ a ∈ FibPencil.block emb i * FibPencil.block emb j, ∀ s z, Z s z → f z * g z = (1-s)*a z

theorem no_surplus {emb : Ω → ι → κ → ℂ} {Z : ℂ → Ω → Prop} {B : ℕ}
    (c : SplitData emb Z B) :
    ∀ᶠ s in 𝓝[≠] (0:ℂ), ∀ x : Fin (B+1) → Ω, (∀ i, Z s (x i)) →
      (∀ i b, ∃ r, emb (x i) b r ≠ 0) →
      (∀ i j, i ≠ j → ∃ b r t, emb (x i) b r * emb (x j) b t ≠
        emb (x j) b r * emb (x i) b t) → False := by
  let D := c.doubles.length+B+1
  have h := FibHilbert.split c.position
    (single_vanish emb D Z c.singles c.one) (double_vanish emb D Z c.doubles c.two)
    (fun i => lt_of_lt_of_le (show c.doubles.length < D by unfold D;omega) (enough D i))
  rw [c.size] at h
  exact cover_obstruction emb D Z h (by unfold D; omega)
end FibPencil

namespace FibAffine.System
open Filter FibPencil
open scoped ContDiff Topology
variable {D I J E : Type} [Fintype I] [Fintype D] [Fintype E] [DecidableEq I]
variable {B : ℕ} (G : System D I J E)

abbrev PencilData (H : Proj D I → Y I E) (B : ℕ) :=
  SplitData (id : Proj D I → Proj D I) (fun s z => G.pencil H s z = 0) B

theorem complete {x : Fin B → I → R D} (hi : Function.Injective x)
    (h : ∀ i, G.Pinned (x i)) (hs : ∀ i, G.Solves (x i))
    (count : Fintype.card E = Fintype.card I * Fintype.card D)
    {H : Proj D I → Y I E} (reg : ∀ i, ContDiffAt ℂ 1 (fun z => H (embed z)) (root (x i)))
    {y : Proj D I} (hy : Valid y) (hz : G.projective y = 0) (hh : H y = 0)
    (c : G.PencilData H B) :
    ∃ r, ∀ i, t (y i) ≠ 0 ∧ ∀ j, y i j = t (y i)*embed (root (x r)) i j := by
  by_contra hn
  have hd (i : Fin B) : Distinct y (embed (root (x i))) := by
    by_contra h'
    exact hn ⟨i,aff_scale h' hy⟩
  have hmore := (G.pencil_more hi h hs count reg hy hz hh hd).filter_mono
    (show 𝓝[≠] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨s,hno,z,hnz,hsep,hsol⟩ := ((no_surplus c).and hmore).exists
  exact hno z hsol hnz hsep

theorem ceiling {N : Type} [Fintype N] {x : N → I → R D} (hi : Function.Injective x)
    (h : ∀ i, G.Pinned (x i)) (hs : ∀ i, G.Solves (x i))
    (count : Fintype.card E = Fintype.card I * Fintype.card D)
    {H : Proj D I → Y I E} (reg : ∀ i, ContDiffAt ℂ 1 (fun z => H (embed z)) (root (x i)))
    (c : G.PencilData H B) : Fintype.card N ≤ B := by
  by_contra! hmany
  let f : Fin (B+1) ↪ N := (Fin.castLEEmb hmany).trans (Fintype.equivFin N).symm.toEmbedding
  have hx : Function.Injective (fun i => root (x i)) := inj_root.comp hi
  obtain ⟨b,_,_,he⟩ := FibComplex.simultaneous isOpen_univ hx
    (fun i => G.pencil_simple (h i) (hs i) count (reg i)) (fun _ => Set.mem_univ _)
  have he' := he.filter_mono (show 𝓝[≠] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨s,hno,hin,hsol⟩ := ((no_surplus c).and he').exists
  exact hno (fun i => embed (b (f i) s)) (fun i => (hsol (f i)).1.1) (fun _ => aff_valid _)
    (fun _ _ hij => aff_dist (fun e => hij (f.injective (hin e))))
end FibAffine.System
