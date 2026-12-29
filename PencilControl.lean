module

public import Projective
public import Pencil

@[expose] public section

noncomputable section
namespace FibAffine
open Filter FibPencil
open scoped ContDiff Topology
variable {D I J E : Type} [Fintype I] [Fintype D]
variable {B m : ℕ}

omit [Fintype I] [Fintype D] in
theorem continuous_coord (i : I) (j : Coord D) :
    Continuous (fun x : X D I => embed x i j) := by
  cases j with
  | none => exact continuous_const
  | some j =>
    cases j with
    | none => exact (continuous_apply i).snd
    | some j => exact (continuous_apply j).comp (continuous_apply i).fst

def More (B : ℕ) (Z : Proj D I → Prop) :=
  ∃ x : Fin (B+1) → Proj D I, (∀ i, Valid (x i)) ∧
    (∀ i j, i ≠ j → Distinct (x i) (x j)) ∧ ∀ i, Z (x i)

omit [Fintype I] [Fintype D] in
theorem one_more {x : Fin B → X D I} {y : Proj D I} {Z : Proj D I → Prop}
    (hi : Function.Injective x) (hy : Valid y)
    (hd : ∀ i, Distinct y (embed (x i))) (hz : Z y) (hx : ∀ i, Z (embed (x i))) :
    More B Z := by
  refine ⟨Fin.cons y (fun i => embed (x i)),?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hy
    | succ i => exact aff_valid (x i)
  · intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact False.elim (h rfl)
    · exact hd _
    · exact flip (hd _)
    · apply aff_dist
      exact fun he => h (congrArg Fin.succ (hi he))
  · intro i
    cases i using Fin.cases with
    | zero => exact hz
    | succ i => exact hx i

namespace System
variable (G : System D I J E)
variable [Fintype E]
theorem pencil_more {x : Fin B → I → R D} (hi : Function.Injective x)
    (h : ∀ i, G.Pinned (x i)) (hs : ∀ i, G.Solves (x i))
    (count : Fintype.card E = Fintype.card I * Fintype.card D)
    {H : Proj D I → Y I E} (reg : ∀ i, ContDiffAt ℂ 1 (fun z => H (embed z)) (root (x i)))
    {y : Proj D I} (hy : Valid y) (hz : G.projective y = 0) (hh : H y = 0)
    (hd : ∀ i, Distinct y (embed (root (x i)))) :
    ∀ᶠ s in 𝓝 (0:ℂ), More B (fun z => G.pencil H s z = 0) := by
  have hx : Function.Injective (fun i => root (x i)) := inj_root.comp hi
  obtain ⟨b,hb,hc,he⟩ := FibComplex.simultaneous isOpen_univ hx
    (fun i => G.pencil_simple (h i) (hs i) count (reg i)) (fun _ => Set.mem_univ _)
  have he' : ∀ᶠ s in 𝓝 (0:ℂ), ∀ i, Distinct y (embed (b i s)) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨k,j,l,hneq⟩ := hd i
    have hu (j : Coord D) : ContinuousAt (fun s => embed (b i s) k j) 0 :=
      (continuous_coord k j).continuousAt.comp (hc i).continuousAt
    have hm : y k j * embed (b i 0) k l - embed (b i 0) k j * y k l ≠ 0 := by
      rw [hb]
      exact sub_ne_zero.mpr hneq
    filter_upwards [((continuousAt_const.mul (hu l)).sub
      ((hu j).mul continuousAt_const)).eventually_ne hm] with s hst
    exact ⟨k,j,l,sub_ne_zero.mp hst⟩
  filter_upwards [he,he'] with s h0 h1
  refine one_more h0.1 hy h1 ?_ (fun i => (h0.2 i).1.1)
  simp [pencil,hz,hh]

variable [DecidableEq I] [DecidableEq D]
abbrev W (D I : Type) (m : ℕ) := Words I (Coord D) m

structure Control (H : Proj D I → Y I E) (B m : ℕ) where
  M : Matrix (W D I m) (W D I m) (Polynomial ℂ)
  S : Finset (W D I m)
  det : (atParam M 1).det ≠ 0
  depth : B+1 ≤ m
  size : S.card ≤ B
  vanish : ∀ s z, Valid z → G.pencil H s z = 0 → ∀ j ∉ S, evAt z ((atParam M s).col j) = 0

theorem saturation {x : Fin B → I → R D} (hi : Function.Injective x)
    (h : ∀ i, G.Pinned (x i)) (hs : ∀ i, G.Solves (x i))
    (count : Fintype.card E = Fintype.card I * Fintype.card D)
    {H : Proj D I → Y I E} (reg : ∀ i, ContDiffAt ℂ 1 (fun z => H (embed z)) (root (x i)))
    {y : Proj D I} (hy : Valid y) (hz : G.projective y = 0) (hh : H y = 0)
    (c : G.Control H B m) :
    ∃ r, ∀ i, t (y i) ≠ 0 ∧ ∀ j, y i j = t (y i)*embed (root (x r)) i j := by
  by_contra hn
  have hd (i : Fin B) : Distinct y (embed (root (x i))) := by
    by_contra h'
    exact hn ⟨i,aff_scale h' hy⟩
  have hmore := (G.pencil_more hi h hs count reg hy hz hh hd).filter_mono
    (show 𝓝[≠] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨s,hno,z,hnz,hsep,hsol⟩ := ((obstruction c.M c.det c.depth).and hmore).exists
  apply hno z hnz hsep c.S c.size
  intro j hj i
  exact c.vanish s _ (hnz i) (hsol i) j hj
theorem upper {N : Type} [Fintype N] {x : N → I → R D} (hi : Function.Injective x)
    (h : ∀ i, G.Pinned (x i)) (hs : ∀ i, G.Solves (x i))
    (count : Fintype.card E = Fintype.card I * Fintype.card D)
    {H : Proj D I → Y I E} (reg : ∀ i, ContDiffAt ℂ 1 (fun z => H (embed z)) (root (x i)))
    (c : G.Control H B m) : Fintype.card N ≤ B := by
  by_contra! hmany
  let f : Fin (B+1) ↪ N := (Fin.castLEEmb hmany).trans (Fintype.equivFin N).symm.toEmbedding
  have hx : Function.Injective (fun i => root (x i)) := inj_root.comp hi
  obtain ⟨b,_,_,he⟩ := FibComplex.simultaneous isOpen_univ hx
    (fun i => G.pencil_simple (h i) (hs i) count (reg i)) (fun _ => Set.mem_univ _)
  have he' := he.filter_mono (show 𝓝[≠] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨s,hno,hin,hsol⟩ := ((obstruction c.M c.det c.depth).and he').exists
  apply hno (fun i => embed (b (f i) s)) (fun _ => aff_valid _)
    (fun _ _ hij => aff_dist (fun e => hij (f.injective (hin e)))) c.S c.size
  intro j hj i
  exact c.vanish s _ (aff_valid _) (hsol (f i)).1.1 j hj
end System
end FibAffine
