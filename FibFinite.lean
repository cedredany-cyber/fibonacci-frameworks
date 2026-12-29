module

public import Mathlib.Data.Fintype.Card
public import UpperAudit

@[expose] public section

namespace FibTree

abbrev Branch (n : Nat) := {x : Path // valid n x}

instance branchFinite (n : Nat) : Fintype (Branch n) :=
  Fintype.ofFinset (p := {x | valid n x}) (nodes n).toFinset
    (by intro x; simpa using mem_nodes n x)

theorem card (n : Nat) : Fintype.card (Branch n) = (nodes n).length := by
  calc
    _ = (nodes n).toFinset.card :=
      Fintype.card_ofFinset (p := {x | valid n x}) _
        (by intro x; simpa using mem_nodes n x)
    _ = _ := List.toFinset_card_of_nodup (distinct n)

theorem card_degree (w : List Pivot.Lettre) (p : Nat) :
    Fintype.card (Branch w.length) = FibEdges.literalCoefficient w p := by
  rw [card,exact_count w p,FibEdges.literal_eq]

def seedEquiv : (Bool × Bool × Bool × Bool) ≃ Branch 0 where
  toFun := fun t => ⟨Path.seed t.1 t.2.1 t.2.2.1 t.2.2.2, by simp [valid]⟩
  invFun := fun x => match x.val with
    | .seed a b c d => (a,b,c,d)
    | _ => (false,false,false,false)
  left_inv := by intro x; rfl
  right_inv := by
    rintro ⟨x,hx⟩
    cases x with
    | seed => rfl
    | W => simp [valid] at hx
    | S => simp [valid] at hx

/-- Definitionally the child type in the geometric construction when
    A is the chart's alignment predicate. -/
abbrev Offspring (n : Nat) (A : Branch n → Prop) :=
  {q : Branch n × Bool // q.2 = true ∨ A q.1} × Bool

variable {n : Nat} {A : Branch n → Prop}
    (ht : ∀ i, A i ↔ aligned i.val = true)

def child (j : Offspring n A) : Branch (n+1) :=
  let i := j.1.val.1
  if h : j.1.val.2 = true then
    ⟨Path.W i.val j.2,by simpa [valid] using i.property⟩
  else
    ⟨Path.S i.val j.2,by
      rw [valid]
      exact ⟨i.property,(ht i).mp (j.1.property.resolve_left h)⟩⟩

theorem child_aligned (j : Offspring n A) :
    aligned (child ht j).val = j.1.val.2 := by
  unfold child
  dsimp only
  split
  · simp [aligned, *]
  · simp [aligned, *]

theorem child_inj : Function.Injective (child ht) := by
  rintro ⟨⟨⟨i,t⟩,hi⟩,s⟩ ⟨⟨⟨k,u⟩,hk⟩,v⟩ h
  have x := congrArg Subtype.val h
  cases t <;> cases u <;> simp [child] at x
  · obtain ⟨e,rfl⟩ := x
    have := Subtype.ext e
    subst k
    rfl
  · obtain ⟨e,rfl⟩ := x
    have := Subtype.ext e
    subst k
    rfl

theorem child_onto : Function.Surjective (child ht) := by
  rintro ⟨x,hx⟩
  cases x with
  | seed => simp [valid] at hx
  | W x b =>
    rw [valid] at hx
    exact ⟨(⟨(⟨x,hx⟩,true),Or.inl rfl⟩,b),rfl⟩
  | S x b =>
    rw [valid] at hx
    let i : Branch n := ⟨x,hx.1⟩
    exact ⟨(⟨(i,false),Or.inr ((ht i).mpr hx.2)⟩,b),rfl⟩

noncomputable def nextEquiv : Offspring n A ≃ Branch (n+1) :=
  Equiv.ofBijective (child ht) ⟨child_inj ht,child_onto ht⟩

end FibTree
