module

public import ProjectiveExact

@[expose] public section

noncomputable section
namespace FibAffine.Canonical
open FibTree
variable (w : List Pivot.Lettre) (p : ℕ)

abbrev Solution (q : Data w p) :=
  {x : Place w p // Regular w p x ∧ Function.Injective x ∧ metric (bars w p) x = q}

def motionSetoid (q : Data w p) : Setoid (Solution w p q) where
  r x y := FibLift.Proper x.val y.val
  iseqv := ⟨fun x => FibLift.Proper.refl x.val,fun h => h.symm,fun h k => h.trans k⟩

abbrev Classes (q : Data w p) := Quotient (motionSetoid w p q)

theorem sample_bound (q : Data w p) {T : Type} [Fintype T]
    {f : T → Classes w p q} (hf : Function.Injective f) : Fintype.card T ≤ Nroots w p := by
  let x (i : T) : Place w p := (f i).out.val
  have h : RealSet w p q x := by
    refine ⟨fun i => (f i).out.property.1,fun i => (f i).out.property.2.1,?_,
      fun i => (f i).out.property.2.2⟩
    intro i j e
    apply hf
    exact (Quotient.out_eq (f i)).symm.trans
      ((Quotient.sound (s:=motionSetoid w p q) e).trans (Quotient.out_eq (f j)))
  exact global_upper w p h

theorem finite_classes (q : Data w p) : Finite (Classes w p q) := by
  by_contra hn
  have : Infinite (Classes w p q) := not_finite_iff_infinite.mp hn
  let f := Infinite.natEmbedding (Classes w p q)
  have he := sample_bound w p q (f.injective.comp (Fin.val_injective (n:=Nroots w p + 1)))
  rw [Fintype.card_fin] at he
  omega

theorem quotient_upper (q : Data w p) : Nat.card (Classes w p q) ≤ Nroots w p := by
  have : Finite (Classes w p q) := finite_classes w p q
  let := Fintype.ofFinite (Classes w p q)
  rw [Nat.card_eq_fintype_card]
  exact sample_bound w p q Function.injective_id

theorem quotient_equal {q : Data w p} (h : Attains w p q) :
    Nat.card (Classes w p q) = Nroots w p := by
  apply le_antisymm (quotient_upper w p q)
  obtain ⟨x,hx⟩ := h
  let f : Branch w.length → Solution w p q := fun i =>
    ⟨x i, hx.regular i, hx.injective i, hx.common i⟩
  let g : Branch w.length → Classes w p q := fun i => Quotient.mk (motionSetoid w p q) (f i)
  have hi : Function.Injective g := fun i j e => hx.separated i j (Quotient.exact e)
  have : Finite (Classes w p q) := finite_classes w p q
  rw [←card_real w p,←Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective g hi

def Exact (q : Data w p) := Supported w p q ∧ Nat.card (Classes w p q) = Nroots w p

theorem exact_iff (q : Data w p) : Exact w p q ↔ Supported w p q := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  obtain ⟨_,x,hx,_⟩ := h
  exact quotient_equal w p ⟨x,hx⟩

def exactLengths := {l : Data w p | (∀ e, 0 < l e) ∧ Exact w p (fun e => l e ^ 2)}

theorem exact_open : IsOpen (exactLengths w p) := by
  simpa only [exactLengths,exact_iff] using open_lengths w p

theorem exact_integer : ∃ l : Ed w p → ℕ, Function.Injective l ∧
    (fun e => (l e:ℝ)) ∈ exactLengths w p := by
  obtain ⟨l,hi,hp,h⟩ := integer_saturation w p
  exact ⟨l,hi,fun e => Nat.cast_pos.mpr (hp e),(exact_iff w p _).mpr h⟩

/-- Literal maximum, not merely a supremum. -/
theorem greatest : IsGreatest
    {m : ℕ | ∃ l : Data w p, (∀ e, 0 < l e) ∧
      Nat.card (Classes w p (fun e => l e ^ 2)) = m} (Nroots w p) := by
  obtain ⟨l,_,hl⟩ := exact_integer w p
  refine ⟨⟨fun e => (l e:ℝ),hl.1,hl.2.2⟩,?_⟩
  rintro _ ⟨l,_,rfl⟩
  exact quotient_upper w p _
end FibAffine.Canonical
