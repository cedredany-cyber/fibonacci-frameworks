module

public import Graphs

@[expose] public section

/-!
The endpoint coefficient for the joint graph. The product of degree factors
contains one factor 2 per free vertex and one linear choice per outer edge.
Only combinatorics is asserted. Geometry and the degree theorem are separate.
-/
namespace FibEdges

def nbase (w : List Pivot.Lettre) := (build w).a+1

def full (w : List Pivot.Lettre) (p : Nat) :=
  join (nbase w) (build w).graph p

def outer (w : List Pivot.Lettre) (p : Nat) :=
  (full w p).filter (outside (nbase w))

def assignments (w : List Pivot.Lettre) (p : Nat) :=
  (choices (outer w p)).filter (accepts (nbase w+p) (target (nbase w) p))

def coefficient (w : List Pivot.Lettre) (p : Nat) :=
  2 ^ (mobile (nbase w)).length * (assignments w p).length

theorem assignment_iff (w : List Pivot.Lettre) (p : Nat) (xs : List Nat) :
    xs ∈ assignments w p ↔
      picks (outer w p) xs ∧
      ∀ i < nbase w+p, xs.count i = if 3 ≤ i ∧ i < nbase w then 3+p else 0 := by
  rw [assignments,List.mem_filter,mem_choices,accepts_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  unfold target
  split <;> omega

theorem once (w : List Pivot.Lettre) (p : Nat) : (assignments w p).Nodup :=
  List.Pairwise.filter _ (no_duplicate _ (join_clean (fibonacci w).1 p).2)

theorem enumeration (w : List Pivot.Lettre) (p : Nat) :
    (assignments w p).length = Pivot.fib (w.length+3) := by
  rw [assignments,← List.countP_eq_length_filter,count_exact]
  exact (joined_count (fibonacci w).1 p).trans (congrArg Prod.fst (fibonacci w).2.2)

theorem mobile_length (n : Nat) : (mobile n).length = n-3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (List.range n).filter (free (n+1)) = mobile n := by
      unfold mobile
      -- Equality on the old indices, proved by structural induction.
      have aux (l : List Nat) (hl : Low n l) :
          l.filter (free (n+1)) = l.filter (free n) := by
        induction l with
        | nil => rfl
        | cons a xs step =>
          obtain ⟨ha,hx⟩ := low_cons.mp hl
          simp [List.filter_cons,free,ha,Nat.lt_succ_of_lt ha]
          rw [step hx]
      exact aux _ (fun _ hx => List.mem_range.mp hx)
    rw [mobile,List.range_succ,List.filter_append,h,List.length_append,ih]
    by_cases hn : 3 ≤ n <;> simp [free,hn] <;> omega

theorem base_vertices (w : List Pivot.Lettre) :
    nbase w = 6 + w.length := by
  unfold nbase
  rw [(fibonacci w).2.1]
  omega

/-- No hypothesis on a recurrence or on the word. p = d-3 poles. -/
theorem all_words (w : List Pivot.Lettre) (p : Nat) :
    coefficient w p = 2^(w.length+3) * Pivot.fib (w.length+3) := by
  rw [coefficient,enumeration,mobile_length,base_vertices,
    show 6+w.length-3=w.length+3 by omega]

theorem in_dimension (w : List Pivot.Lettre) (d : Nat) (hd : 3 ≤ d) :
    let N := nbase w+(d-3)
    coefficient w (d-3) = 2^(N-d)*Pivot.fib (N-d) ∧
    2*(full w (d-3)).length + d*(d+1) = 2*(d*N) := by
  dsimp only
  constructor
  · rw [all_words,base_vertices,show 6+w.length+(d-3)-d=w.length+3 by omega]
  · have h := maxwell w (d-3)
    dsimp only at h
    rw [show 3+(d-3)=d by omega] at h
    exact h

end FibEdges
