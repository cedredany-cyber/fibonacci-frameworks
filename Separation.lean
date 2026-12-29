module

public import Normalize
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

noncomputable section
namespace FibLift
open Matrix Filter
open scoped Topology
variable {D W : Type} [Fintype D] [DecidableEq D]

theorem orth_entry {M : Matrix D D ℝ} (h : ∀ x y, dp (M *ᵥ x) (M *ᵥ y) = dp x y)
    (i j : D) : M i j ∈ Set.Icc (-1:ℝ) 1 := by
  let e : V D := Pi.single j 1
  have he : dp e e = 1 := by
    change e ⬝ᵥ Pi.single j (1:ℝ) = 1
    rw [dotProduct_single]; simp [e]
  have hi : (M *ᵥ e) i = M i j := by
    change (fun j => M i j) ⬝ᵥ Pi.single j (1:ℝ) = M i j
    rw [dotProduct_single,mul_one]
  have hs : (M *ᵥ e) i * (M *ᵥ e) i ≤ dp (M *ᵥ e) (M *ᵥ e) :=
    Finset.single_le_sum (f:=fun a => (M *ᵥ e) a * (M *ᵥ e) a)
      (fun a _ => mul_self_nonneg _) (Finset.mem_univ _)
  rw [h,he,hi] at hs
  constructor <;> nlinarith

theorem closed_all {B I : Type} [TopologicalSpace B] (f : B → I → Prop)
    (h : ∀ i, IsClosed {z | f z i}) : IsClosed {z | ∀ i, f z i} := by
  have e : {z | ∀ i, f z i} = ⋂ i, {z | f z i} := by ext x; simp
  rw [e];exact isClosed_iInter h

abbrev Cube (D : Type) := D → D → Set.Icc (-1:ℝ) 1

def readM (a : Cube D) := Matrix.of fun i j => (a i j).val

theorem proper_closed (w : W) :
    IsClosed {z : (W → V D) × (W → V D) | Proper z.1 z.2} := by
  let X := (W → V D) × (W → V D)
  let m := fun q : X × Cube D => readM q.2
  let b := fun q : X × Cube D => q.1.2 w - m q *ᵥ q.1.1 w
  let S : Set (X × Cube D) := {q | (m q).det = 1 ∧
    (∀ x y, dp (m q *ᵥ x) (m q *ᵥ y) = dp x y) ∧
    ∀ i, m q *ᵥ q.1.1 i + b q = q.1.2 i}
  have cm : Continuous m :=
    continuous_matrix fun i j => continuous_subtype_val.comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
  have cx (i) : Continuous (fun q : X × Cube D => q.1.1 i) :=
    (continuous_apply i).comp continuous_fst.fst
  have cy (i) : Continuous (fun q : X × Cube D => q.1.2 i) :=
    (continuous_apply i).comp continuous_fst.snd
  have cb : Continuous b := (cy w).sub (cm.matrix_mulVec (cx w))
  have cs : IsClosed S := by
    refine (isClosed_eq cm.matrix_det continuous_const).inter
      (IsClosed.inter (closed_all _ fun x => closed_all _ fun y => ?_) (closed_all _ fun i => ?_))
    · apply isClosed_eq _ continuous_const
      unfold dp
      exact continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp (cm.matrix_mulVec continuous_const)).mul
          ((continuous_apply i).comp (cm.matrix_mulVec continuous_const))
    · exact isClosed_eq ((cm.matrix_mulVec (cx i)).add cb) (cy i)
  have he : {z : X | Proper z.1 z.2} = Prod.fst '' S := by
    ext z
    constructor
    · rintro ⟨M,a,hd,ho,hh⟩
      let u : Cube D := fun i j => ⟨M i j,orth_entry ho i j⟩
      refine ⟨(z,u),⟨hd,ho,?_⟩,rfl⟩
      intro i
      change M *ᵥ z.1 i + (z.2 w - M *ᵥ z.1 w) = z.2 i
      rw [←hh w,add_sub_cancel_left,hh]
    · rintro ⟨q,hq,rfl⟩
      exact ⟨m q,b q,hq⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S cs

theorem separated {I T : Type} [Finite I] [TopologicalSpace T] (w : W)
    (b : I → T → W → V D) {t : T} (h : ∀ i, ContinuousAt (b i) t)
    (hi : ∀ i j, Proper (b i t) (b j t) → i=j) :
    ∀ᶠ u in 𝓝 t, ∀ i j, Proper (b i u) (b j u) → i=j := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases e : i=j
  · exact Eventually.of_forall fun _ _ => e
  have n : (b i t,b j t) ∈ {z : (W → V D) × (W → V D) | Proper z.1 z.2}ᶜ :=
    fun k => e (hi i j k)
  filter_upwards [((h i).prodMk_nhds (h j)).eventually
    ((proper_closed w).isOpen_compl.eventually_mem n)] with u hu
  exact fun hp => (hu hp).elim
end FibLift
