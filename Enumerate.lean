module

public import Family

@[expose] public section

namespace FibEdges

/-- All assignments of precisely one endpoint to each edge, in edge order. -/
def choices : Edges → List (List Nat)
 | [] => [[]]
 | (a,b)::es => (choices es).map (List.cons a) ++ (choices es).map (List.cons b)

/-- A list assigns one incident endpoint to each edge. -/
def picks : Edges → List Nat → Prop
 | [], [] => True
 | (a,b)::es, x::xs => (x = a ∨ x = b) ∧ picks es xs
 | _,_ => False

theorem mem_choices (es : Edges) (xs : List Nat) :
    xs ∈ choices es ↔ picks es xs := by
  induction es generalizing xs with
  | nil => cases xs <;> simp [choices, picks]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    cases xs with
    | nil => simp [choices, picks]
    | cons x xs =>
      simp [choices,picks,ih]
      constructor
      · rintro (⟨h,h'⟩|⟨h,h'⟩)
        · exact ⟨Or.inl h'.symm,h⟩
        · exact ⟨Or.inr h'.symm,h⟩
      · rintro ⟨rfl|rfl,h⟩
        · exact Or.inl ⟨h,rfl⟩
        · exact Or.inr ⟨h,rfl⟩

theorem no_duplicate (es : Edges) (h : ∀ e ∈ es, e.2 < e.1) :
    (choices es).Nodup := by
  induction es with
  | nil => simp [choices]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have hab : b < a := h (a,b) (by simp)
    have h' := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    have no_dup (v : Nat) : ((choices es).map (List.cons v)).Nodup :=
      List.Pairwise.map (List.cons v)
        (by intro x y heq hf; exact heq (List.cons.inj hf).2) h'
    rw [choices, List.nodup_append]
    refine ⟨no_dup a,no_dup b,?_⟩
    intro x hx y hy he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    have := (List.cons.inj he).1
    omega

def accepts (n : Nat) (q : Cap) (xs : List Nat) : Bool :=
  (List.range n).all (fun i => (xs.count i : Int) == q i)

theorem accepts_iff (n : Nat) (q : Cap) (xs : List Nat) :
    accepts n q xs = true ↔ ∀ i < n, (xs.count i : Int) = q i := by
  simp [accepts,List.all_eq_true]

theorem accepts_cons (n : Nat) (q : Cap) (v : Nat) :
    accepts n q ∘ List.cons v = accepts n (dec q v) := by
  funext xs
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply,accepts_iff,accepts_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  by_cases hi : i = v
  · subst i
    simp [dec]
    omega
  · simp [dec,hi,Ne.symm hi]

theorem accepts_nil (n : Nat) (q : Cap) :
    empty n q = if accepts n q [] then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [empty, ih]
    have h : accepts (n+1) q [] = (accepts n q [] && decide (q n = 0)) := by
      apply Bool.eq_iff_iff.mpr
      simp [accepts,List.range_succ]
      omega
    rw [h]
    by_cases hz : q n = 0 <;> simp [hz]

theorem count_exact (n : Nat) (es : Edges) (q : Cap) :
    (choices es).countP (accepts n q) = ways n es q := by
  induction es generalizing q with
  | nil => simp [choices,ways,List.countP_cons,accepts_nil]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    rw [choices,List.countP_append,List.countP_map,List.countP_map,
        accepts_cons,accepts_cons,ih,ih,ways]

theorem negative {n i : Nat} (hi : i < n) (es : Edges) (q : Cap) (hq : q i < 0) :
    ways n es q = 0 := by
  rw [← count_exact,List.countP_eq_length_filter]
  have h : (choices es).filter (accepts n q) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro xs _ ha
    have := (accepts_iff _ _ _).mp ha i hi
    omega
  rw [h]; rfl

end FibEdges
