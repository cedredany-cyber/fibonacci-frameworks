module

public import Referee

/-!
# Exact counts for Fibonacci frameworks

The endpoint table is the literal bar map in the development. The displayed half-Jacobian
is the function underlying its linear rigidity map. Unfolding the motion setoid identifies
the quotient below definitionally with the one in `FibAffine.Canonical.paper`.
-/

@[expose] public section

noncomputable section
namespace FibAffine
namespace Canonical
open FibEdges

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
  obtain ⟨vn, dim, edges, _, fin, mx, op, ne, ints, _⟩ := paper w d hd
  have simple := (FibEdges.full_join_simple (FibEdges.fibonacci w).1 (d-3)).2
  exact ⟨vn, dim, edges, simple.1, fun e => simple.2 _ e.property, bars w (d-3),
    fun _ => rfl, fin, mx, op, ne, ints⟩

end Canonical
end FibAffine
