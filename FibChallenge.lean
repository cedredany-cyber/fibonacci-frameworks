module

public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.UniformSpace.Real

/-!
# Exact counts for Fibonacci frameworks

A word of length m specifies m successive edge splits starting from the octahedral graph.
In dimension d we then join a clique of d − 3 new vertices to the entire graph. We ask how
many regular, injective, labelled real placements can share **one** vector of bar lengths,
up to orientation-preserving Euclidean motions. Each word gives a separate graph.

The statement includes the size of the graph, finiteness of every fibre modulo motions,
the exact maximum, openness of its full positive length locus, and attainment with distinct
positive integer lengths. Minimal rigidity and complex projective exhaustion are outside
this statement.
-/

@[expose] public section

namespace Pivot

/-- Fibonacci numbers with initial values 0 and 1. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => fib (k + 1) + fib k

/-- The selected neighbour of the pivot, either its d-slot or its e-slot. -/
inductive Lettre where
  | D | E

end Pivot

namespace FibEdges

/-- A list of undirected edges, written with the larger label first. -/
abbrev Edges := List (Nat × Nat)

/-- Prepend all the edges from n to the listed neighbours. -/
def star (n : Nat) : List Nat → Edges → Edges
 | [], es => es
 | v::vs, es => (n,v)::star n vs es

/-- A split state. Vertex a is the pivot, b, c, d, e are its four neighbours, and
`core` omits both the pivot edges and the fixed triangle on labels 0, 1, 2. -/
structure G where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  core : Edges

/-- Initial octahedron. The opposite pairs in this labelling are (5,2), (0,4), (1,3). -/
def start : G := ⟨5,0,4,1,3,[(4,3),(3,0),(3,2),(4,1),(4,2)]⟩

/-- Exchange the two candidate neighbours before splitting. -/
def G.swap (g : G) : G := {g with d := g.e, e := g.d}

/-- Remove a–d, retain a–b, a–c and a–e, and make the new pivot adjacent to a, d, b, c. -/
def G.first (g : G) : G :=
  ⟨g.a+1,g.a,g.d,g.b,g.c,star g.a [g.b,g.c,g.e] g.core⟩

/-- Apply the split selected by one letter. -/
def G.step (g : G) (l : Pivot.Lettre) : G :=
  match l with
  | .D => g.first
  | .E => g.swap.first

/-- All current edges except the fixed triangle. -/
def G.edges (g : G) : Edges := star g.a [g.b,g.c,g.d,g.e] g.core

/-- The three edges omitted from the core throughout the construction. -/
def triangle : Edges := [(1,0),(2,0),(2,1)]

/-- Restore the fixed triangle to obtain the complete edge list of the split graph. -/
def G.graph (g : G) : Edges := g.edges ++ triangle

/-- Read the word from left to right. -/
def build (w : List Pivot.Lettre) := w.foldl G.step start

/-- Add p vertices, joining each to all preceding vertices, including earlier additions. -/
def join (n : Nat) (es : Edges) : Nat → Edges
 | 0 => es
 | p+1 => star (n+p) (List.range (n+p)) (join n es p)

/-- Number of vertices after the splits and before the join. -/
def nbase (w : List Pivot.Lettre) := (build w).a+1

/-- All edges after both operations. -/
def full (w : List Pivot.Lettre) (p : Nat) :=
  join (nbase w) (build w).graph p

end FibEdges

noncomputable section

namespace FibLift
open Matrix

/-- Coordinate vectors with real entries. -/
abbrev V (K : Type) := K → ℝ

/-- Euclidean inner product. -/
def dp {K : Type} [Fintype K] (x y : V K) : ℝ := ∑ i, x i * y i

/-- Squared Euclidean distance. -/
def len {K : Type} [Fintype K] (x y : V K) := dp (x-y) (x-y)

/-- Three initial coordinate indices. -/
abbrev Three := Fin 3

/-- Three initial axes, one further axis, and axes indexed by P. -/
abbrev D (P : Type) := Three ⊕ (Fin 1 ⊕ P)

/-- The same translation and orthogonal matrix of determinant +1 carry each labelled
vertex to its counterpart. There is no permutation of the vertices. -/
def Proper {D W : Type} [Fintype D] [DecidableEq D] (x z : W → V D) : Prop :=
  ∃ (M : Matrix D D ℝ) (b : V D), M.det = 1 ∧
    (∀ v w, dp (M *ᵥ v) (M *ᵥ w) = dp v w) ∧ ∀ i, M *ᵥ x i + b = z i

end FibLift

namespace FibAffine

/-- The real coordinate space on the given axes. -/
abbrev R (D : Type) := D → ℝ

/-- Squared distances in the order of the edge indices. -/
def metric {W E D : Type} [Fintype D] (G : E → W × W) (x : W → R D) : E → ℝ :=
  fun e => FibLift.len (x (G e).1) (x (G e).2)

namespace Canonical
open FibEdges

/-- All vertex labels, including the p joined vertices. -/
abbrev Vt (w : List Pivot.Lettre) (p : ℕ) := Fin (nbase w+p)

/-- Edge indices are the actual pairs in the graph. -/
abbrev Ed (w : List Pivot.Lettre) (p : ℕ) := {e // e ∈ full w p}

-- In the proof development the coordinate indices and the graph join live in
-- separate modules. Use a separate matcher for this noncomputable block too,
-- so Lean does not reuse the compiled matcher for FibEdges.join here.
section
set_option bootstrap.genMatcherCode false

/-- Coordinate indices in dimension 3 + p. -/
def Axes : ℕ → Type
  | 0 => FibLift.Three
  | r+1 => FibLift.D (Fin r)

instance axesFin : (p : ℕ) → Fintype (Axes p)
  | 0 => inferInstanceAs (Fintype FibLift.Three)
  | r+1 => inferInstanceAs (Fintype (FibLift.D (Fin r)))

instance axesDec : (p : ℕ) → DecidableEq (Axes p)
  | 0 => inferInstanceAs (DecidableEq FibLift.Three)
  | r+1 => inferInstanceAs (DecidableEq (FibLift.D (Fin r)))

end

/-- A labelled real placement of every vertex. -/
abbrev Place (w : List Pivot.Lettre) (p : ℕ) := Vt w p → R (Axes p)

/-- Real data indexed by all edges, used for either lengths or squared lengths. -/
abbrev Data (w : List Pivot.Lettre) (p : ℕ) := Ed w p → ℝ

/-- The proposed count for the actual numbers of vertices and coordinate axes. -/
def Nroots (w : List Pivot.Lettre) (p : ℕ) :=
  let n := Fintype.card (Vt w p)
  let d := Fintype.card (Axes p)
  2^(n-d) * Pivot.fib (n-d)

/-- Regular injective placements for the common squared lengths q. Regularity means
surjectivity of half the differential of the squared-distance map, on all velocities. -/
abbrev regularFibre (w : List Pivot.Lettre) (p : ℕ)
    (G : Ed w p → Vt w p × Vt w p) (q : Data w p) :=
  {x : Place w p //
    Function.Surjective (fun (v : Place w p) (e : Ed w p) =>
      FibLift.dp (x (G e).1 - x (G e).2) (v (G e).1 - v (G e).2)) ∧
    Function.Injective x ∧ metric G x = q}

/-- Quotient of the regular fibre by proper motions. A mirror image is counted
separately whenever it cannot be superposed by such a motion. -/
abbrev realOrbits (w : List Pivot.Lettre) (p : ℕ)
    (G : Ed w p → Vt w p × Vt w p) (q : Data w p) :=
  Quot (fun x y : regularFibre w p G q => FibLift.Proper x.val y.val)

/-- All positive real length vectors attaining the proposed count. The topology
on this set's ambient space is the usual finite product topology. -/
def bestLengths (w : List Pivot.Lettre) (p : ℕ) (G : Ed w p → Vt w p × Vt w p) :=
  {l : Data w p | (∀ e, 0 < l e) ∧
    Nat.card (realOrbits w p G (fun e => l e ^ 2)) = Nroots w p}

/-- For each word and d ≥ 3 the graph has N vertices and dN − d(d+1)/2 edges.
The endpoint table G is forced pointwise by the edge labels. For each fixed vector
of squared lengths the orbit set is finite. Over positive lengths its maximum size
is 2^(N−d) times Fibonacci(N−d). The entire maximizing locus is open and nonempty,
and contains an assignment of pairwise distinct positive integer bar lengths. -/
theorem fibonacci_count (w : List Pivot.Lettre) (d : ℕ) (hd : 3 ≤ d) :
    let k := d-3
    let N := 6 + w.length + k
    Fintype.card (Vt w k) = N ∧ Fintype.card (Axes k) = d ∧
    2 * Fintype.card (Ed w k) + d*(d+1) = 2*(d*N) ∧
    (full w k).Nodup ∧ (∀ e : Ed w k, e.val.2 < e.val.1) ∧
    ∃ G : Ed w k → Vt w k × Vt w k,
      (∀ e, ((G e).1.val, (G e).2.val) = e.val) ∧
      (∀ q, Finite (realOrbits w k G q)) ∧
      IsGreatest {m : ℕ | ∃ l : Data w k, (∀ e, 0 < l e) ∧
        Nat.card (realOrbits w k G (fun e => l e ^ 2)) = m} (2^(N-d)*Pivot.fib (N-d)) ∧
      IsOpen (bestLengths w k G) ∧ (bestLengths w k G).Nonempty ∧
      ∃ l : Ed w k → ℕ, Function.Injective l ∧
        (∀ e, 0 < l e) ∧ (fun e => (l e:ℝ)) ∈ bestLengths w k G := by
  sorry

end Canonical
end FibAffine
