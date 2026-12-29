module

public import PinLift

@[expose] public section

noncomputable section
namespace FibLift
open Finset
variable {P I J : Type} [Fintype P]
theorem dual_free [Fintype J] [DecidableEq J] {z u : J → A Three P} (h : Dual z u) :
    LinearIndependent ℝ (fun j => flatten P (z j)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg j
  have hh : (∑ i, g i • z i) = 0 := by
    apply (flatten P).injective
    simp only [map_sum,map_smul,map_zero]
    exact hg
  have he := congrArg (fun y => ap y (u j)) hh
  simp [ap_sum,ap_scale,h _ _] at he
  exact he

theorem affine_zero [Fintype J] [DecidableEq J] {z u : J → A Three P} (h : Dual z u) :
    AffineIndependent ℝ (fun j : Option J => flatten P (j.elim 0 z)) := by
  apply (affineIndependent_iff_linearIndependent_vsub ℝ _ none).mpr
  let f (i : {j : Option J // j ≠ none}) := i.val.get (Option.isSome_iff_ne_none.mpr i.property)
  have he (i : {j : Option J // j ≠ none}) : some (f i) = i.val := by simp [f]
  have hi : Function.Injective f := by
    intro i j e
    apply Subtype.ext
    rw [←he i,←he j,e]
  have hh := (dual_free h).comp f hi
  convert hh using 1
  funext i
  change flatten P (i.val.elim 0 z) - flatten P 0 = flatten P (z (f i))
  rw [←he i,map_zero,sub_zero]
  rfl

variable [DecidableEq P]
def anchor (a : Three → I) : Option (Three ⊕ P) → Vert I P := Option.map (pins a)
theorem lift_affine {t L : ℝ} (H : Sphere t L) (a : Three → I) (x : I → V Three)
    (ht : Tri (x ∘ a)) (hp : Plus (x ∘ a)) :
    AffineIndependent ℝ (fun j => coords (full (pos t L x : I ⊕ P → A Three P) (anchor a j))) := by
  obtain ⟨f,o,h⟩ := triangular (x ∘ a) ht hp
  have hh := affine_zero (dual_ok (P:=P) H a x f o h)
  convert hh using 1
  funext j
  cases j <;>rfl

theorem lift_pinned {t L : ℝ} (H : Sphere t L) (a : Three → I) (x : I → V Three)
    (ht : Tri (x ∘ a)) (hp : Plus (x ∘ a))
    {F E : Type} (G : FibAffine.System (D P) F (Option (Three ⊕ P)) E)
    {e : I → I → Prop} (f : F ⊕ Option (Three ⊕ P) ≃ Vert I P)
    (hf : ∀ i, f (.inr i) = anchor a i) (hc : G.Covers (graph e) f)
    (ha : ∀ i, G.a i = coords (full (pos t L x) (anchor a i)))
    (hr : velocity (graph e) (full (pos t L x : I ⊕ P → A Three P))) :
    G.Pinned (fun i => coords (full (pos t L x) (f (.inl i)))) := by
  have hi := lift_affine (P:=P) H a x ht hp
  rw [show (fun j => coords (full (pos t L x : I ⊕ P → A Three P) (anchor a j))) = G.a
        from (funext ha).symm] at hi
  refine pinned_of_velocity G f hc ?_ hr hi ?_ none
  · intro j
    cases j with
    | inl i => rfl
    | inr i => rw [hf]; exact (ha i).symm
  · simp [D,Three,Fintype.card_sum]; omega
end FibLift
