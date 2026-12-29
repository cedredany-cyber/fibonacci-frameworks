module

public import Pencil

@[expose] public section

noncomputable section
namespace FibPencil
open Filter Matrix Polynomial
open scoped Topology
variable {J Ω : Type} [Fintype J]

/- A common coefficient vector must work for all parameters and all zeros. -/
def correction (f : J → Ω → ℂ) (Z : ℂ → Ω → Prop) : Submodule ℂ (Ω → ℂ) where
  carrier := {g | ∃ a : J → ℂ, ∀ s z, Z s z → g z = (1-s) * ∑ j, a j * f j z}
  zero_mem' := ⟨0,fun _ _ _ => by simp⟩
  add_mem' := by
    rintro g h ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b, fun s z hz => ?_⟩
    simp only [Pi.add_apply,ha s z hz,hb s z hz,add_mul,Finset.sum_add_distrib,mul_add]
  smul_mem' := by
    rintro c g ⟨a,ha⟩
    refine ⟨c • a, fun s z hz => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,ha s z hz,mul_assoc,← Finset.mul_sum]
    ring

variable [DecidableEq J]

def pencil (a : J → J → ℂ) : Matrix J J (Polynomial ℂ) :=
  1 - Matrix.of (fun i j => (1-X)*C (a j i))

theorem pencil_at (a : J → J → ℂ) (s : ℂ) :
    atParam (pencil a) s =
    (1 : Matrix J J ℂ) - (1-s) • Matrix.of (fun i j => a j i) := by
  ext i j
  simp [pencil,atParam,Matrix.one_apply,apply_ite]

theorem pencil_col (a : J → J → ℂ) (s : ℂ) (v w : J → ℂ) :
    ∑ i, ((atParam (pencil a) s).mulVec v) i * w i =
    ∑ j, v j * (w j - (1-s) * ∑ i, a j i * w i) := by
  rw [pencil_at,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec]
  generalize 1-s = t
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_sub,Finset.sum_sub_distrib,
    Matrix.mulVec_apply,dotProduct,row_apply,of_apply,Finset.mul_sum,Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq J] in
theorem list_bound {N : ℕ} (x : Fin N → Ω) (L : List (Ω → ℂ))
    (sur : ∀ w : Fin N → ℂ, ∃ g ∈ Submodule.span ℂ {z | z ∈ L}, ∀ i, g (x i) = w i) :
    N ≤ L.length := by
  classical
  let S : Finset (Ω → ℂ) := L.toFinset
  let U := Submodule.span ℂ (↑S : Set (Ω → ℂ))
  let T : U →ₗ[ℂ] (Fin N → ℂ) := {
    toFun := fun g i => g.val (x i)
    map_add' := by intro g h; rfl
    map_smul' := by intro c g; rfl }
  have ht : Function.Surjective T := by
    intro w
    obtain ⟨g,hg,h⟩ := sur w
    have eq : (↑S : Set (Ω → ℂ)) = {z | z ∈ L} := by ext; simp [S]
    rw [←eq] at hg
    exact ⟨⟨g,hg⟩,funext h⟩
  have hb : N ≤ Module.finrank ℂ U := by
    simpa only [Module.finrank_pi,Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_surjective ht
  have hu : Module.finrank ℂ U ≤ S.card := by
    simpa using finrank_span_le_card (R:=ℂ) (↑S : Set (Ω → ℂ))
  exact hb.trans (hu.trans L.toFinset_card_le)

theorem reduction (f : J → Ω → ℂ) (Z : ℂ → Ω → Prop) (L : List (Ω → ℂ))
    (span : Submodule.span ℂ (Set.range f) ≤
      correction f Z ⊔ Submodule.span ℂ {z | z ∈ L}) :
    ∀ᶠ s in 𝓝[≠] (0:ℂ), ∀ (N : ℕ) (x : Fin N → Ω), (∀ i, Z s (x i)) →
      Function.Surjective (fun a : J → ℂ => fun i => ∑ j, a j * f j (x i)) → N ≤ L.length := by
  have decomp (j : J) : ∃ a : J → ℂ, ∃ g ∈ Submodule.span ℂ {z | z ∈ L},
      ∀ s z, Z s z → g z = f j z - (1-s) * ∑ i, a i * f i z := by
    obtain ⟨c,⟨a,ha⟩,g,hg,he⟩ := Submodule.mem_sup.mp
      (span (Submodule.subset_span (Set.mem_range_self j)))
    refine ⟨a,g,hg,fun s z hz => ?_⟩
    rw [←ha s z hz,←he,Pi.add_apply,add_sub_cancel_left]
  choose a g hg eq using decomp
  have det : (atParam (pencil a) 1).det ≠ 0 := by simp [pencil_at]
  filter_upwards [regular (pencil a) det] with s hs
  intro N x hx sur
  apply list_bound x L
  intro w
  obtain ⟨b,hb⟩ := sur w
  obtain ⟨v,hv⟩ := hs b
  refine ⟨∑ j, v j • g j, Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hg j)),?_⟩
  intro i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eq _ s _ (hx i)]
  have he := pencil_col a s v (fun j => f j (x i))
  rw [hv] at he
  exact he.symm.trans (congrFun hb i)

end FibPencil
