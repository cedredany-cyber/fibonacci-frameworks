module

public import Poles

@[expose] public section

namespace FibEdges

/-- Renumbering of the vertices of the paper. -/
def label : Nat → Nat
 | 0 => 5
 | 1 => 0
 | 2 => 1
 | 5 => 2
 | i => i

def inverse : Nat → Nat
 | 0 => 1
 | 1 => 2
 | 2 => 5
 | 5 => 0
 | i => i

theorem renumber (i : Nat) :
    inverse (label i) = i ∧ label (inverse i) = i ∧ (6 ≤ i → label i = i) := by
  rcases i with _|_|_|_|_|_|i <;> simp [label,inverse]

def key (i j : Nat) := (max i j,min i j)

theorem start_tuple :
    [start.a,start.b,start.c,start.d,start.e] = [0,1,4,2,3].map label ∧
    [1,2,5].map label = [0,1,2] := by decide

/-- Exhaustive finite statement about the original labels 0,...,5. -/
theorem octahedron :
    ∀ i j : Fin 6, i < j →
      (key (label i.val) (label j.val) ∈ start.graph ↔
       ¬((i.val = 0 ∧ j.val = 5) ∨ (i.val = 1 ∧ j.val = 4) ∨
         (i.val = 2 ∧ j.val = 3))) := by
  decide +kernel

def G.lost (g : G) : Pivot.Lettre → Nat
 | .D => g.d
 | .E => g.e

theorem Valid.pivot_edges {g : G} (h : Valid g) (i : Nat) :
    (g.a,i) ∈ g.graph ↔ i = g.b ∨ i = g.c ∨ i = g.d ∨ i = g.e := by
  have ha := h.fixed
  simp [G.graph,G.edges,star,triangle,fresh h.fit]
  omega

/-- One step is literal deletion and insertion on the *full* edge list. -/
theorem Valid.split_edges {g : G} (h : Valid g) (l : Pivot.Lettre) :
    let x := g.lost l
    let y := g.step l
    (g.a,x) ∈ g.graph ∧ y.a = g.a+1 ∧ y.b = g.a ∧ y.c = x ∧
        y.d = g.b ∧ y.e = g.c ∧
    y.graph = star (g.a+1) [g.a,x,g.b,g.c] (g.graph.erase (g.a,x)) := by
  have hd := h.diff
  simp [List.nodup_cons] at hd
  have hbd : g.b ≠ g.d := by omega
  have hcd : g.c ≠ g.d := by omega
  have hbe : g.b ≠ g.e := by omega
  have hce : g.c ≠ g.e := by omega
  have hde : g.d ≠ g.e := by omega
  cases l with
  | D => simp [G.step,G.lost,G.first,G.graph,G.edges,star,hbd,hcd]
  | E => simp [G.step,G.lost,G.swap,G.first,G.graph,G.edges,star,hbe,hce,hde]

theorem Valid.complete {g : G} (h : Valid g) :
    Fits (g.a+1) g.graph ∧ g.graph.Nodup ∧ (∀ e ∈ g.graph, e.2 < e.1) := by
  have hf := h.fixed
  have tri : Fits (g.a+1) triangle ∧ triangle.Nodup ∧
      (∀ e ∈ triangle, e.2 < e.1 ∧ e.1 < 3) := by
    simp [triangle,Fits,List.nodup_cons]
    omega
  unfold G.graph
  refine ⟨?_,?_,?_⟩
  · intro e he
    rcases List.mem_append.mp he with hi|hi
    · exact h.clean.2.2 _ hi
    · exact tri.1 _ hi
  · apply List.nodup_append.mpr
    refine ⟨h.clean.1,tri.2.1,?_⟩
    intro f he y hy het
    have := (h.clean.2.1 f he).1
    have := (tri.2.2 y hy).2
    subst y
    omega
  · intro e he
    rcases List.mem_append.mp he with hi|hi
    · exact (h.clean.2.1 e hi).2
    · exact (tri.2.2 e hi).1

theorem full_join_simple {g : G} (h : Valid g) (p : Nat) :
    let es := join (g.a+1) g.graph p
    Fits (g.a+1+p) es ∧ es.Nodup ∧ (∀ e ∈ es, e.2 < e.1) := by
  induction p with
  | zero => exact h.complete
  | succ p ih =>
    have hl : Low (g.a+1+p) (List.range (g.a+1+p)) :=
      fun _ hx => List.mem_range.mp hx
    exact ⟨star_fits ih.1 hl,star_simple List.nodup_range ih.1 ih.2.1,
      star_decreasing hl ih.2.2⟩

theorem star_length (m : Nat) (vs : List Nat) (es : Edges) :
    (star m vs es).length = es.length + vs.length := by
  induction vs with
  | nil => rfl
  | cons _ _ ih => simp [star,ih,Nat.add_assoc]

theorem full_count_step (g : G) (l : Pivot.Lettre) :
    (g.step l).graph.length = g.graph.length+3 := by
  cases l <;> simp [G.graph,G.edges,G.step,G.swap,G.first,star_length] <;> omega

theorem full_length (w : List Pivot.Lettre) :
    (build w).graph.length + 6 = 3*((build w).a+1) := by
  have general (v : List Pivot.Lettre) (g : G) :
      (v.foldl G.step g).graph.length = g.graph.length + 3*v.length := by
    induction v generalizing g with
    | nil => simp
    | cons l v ih => rw [List.foldl_cons,ih,full_count_step,List.length_cons]; omega
  have hn := (fibonacci w).2.1
  have h := general w start
  change (build w).graph.length = 12 + 3*w.length at h
  omega

theorem maxwell (w : List Pivot.Lettre) (p : Nat) :
    let g := build w
    let n := g.a+1+p
    let d := 3+p
    2*(join (g.a+1) g.graph p).length + d*(d+1) = 2*(d*n) := by
  dsimp only
  induction p with
  | zero =>
    rw [join]
    have := full_length w
    omega
  | succ p ih =>
    rw [join,star_length,List.length_range]
    rw [← Nat.add_assoc 3 p 1, ← Nat.add_assoc ((build w).a+1) p 1]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at ih ⊢
    omega

end FibEdges
