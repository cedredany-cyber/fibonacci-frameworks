module

public import Classes
public import Generic

@[expose] public section

/-  Daniel Kanaan, Fibonacci family, private proof.
    Parameter p is the number of joined vertices, so d = 3+p.
    The main result has no mathematical premise on the split word or p.
    See also the dimension-indexed statement at the end of the file. -/
noncomputable section
namespace FibAffine.Canonical
open FibTree

variable (w : List Pivot.Lettre) (p : ℕ)

def Minimal :=
  let U := {x : Place w p | Regular w p x}
  Dense U ∧ IsOpen U ∧
  ∀ y ∈ U, FibAffine.Rigid (adj w p) y ∧
    ∀ e : Ed w p, ∃ v, deriv (bars w p) y v e = 1 ∧
      ∀ l, l ≠ e → deriv (bars w p) y v l = 0

theorem minimal : Minimal w p := by
  obtain ⟨q,x,hx⟩ := realize w p
  let i := Split3.Gauge.firstBranch w.length
  obtain ⟨hd,ho⟩ := generic_rank (bars w p) (x i) (hx.regular i)
  exact ⟨hd,ho,fun _ hy => ⟨(rigid_iff w p (dimension p)).mpr hy,remove_any w p hy⟩⟩

/-- Theorem 1 of the private paper. Exact lengths also include real,
    simple, affine, injective representatives of all projective roots. -/
theorem theorem_one :
    let N := 6 + w.length + p
    let d := 3+p
    Fintype.card (Vt w p) = N ∧ Fintype.card (Axes p) = d ∧
    2 * Fintype.card (Ed w p) + d*(d+1) = 2*(d*N) ∧
    Minimal w p ∧
    (∀ q, Finite (Classes w p q)) ∧
    IsGreatest {m : ℕ | ∃ l : Data w p, (∀ e, 0 < l e) ∧
       Nat.card (Classes w p (fun e => l e ^ 2)) = m} (2^(N-d)*Pivot.fib (N-d)) ∧
    IsOpen (exactLengths w p) ∧ (exactLengths w p).Nonempty ∧
    (∀ l ∈ exactLengths w p, Nat.card (Classes w p (fun e => l e ^ 2)) =
       2^(N-d)*Pivot.fib (N-d) ∧
       ∃ x : Branch w.length → Place w p, RealSet w p (fun e => l e ^ 2) x ∧ Exhausts w p x) ∧
    (∃ l : Ed w p → ℕ, Function.Injective l ∧
       (∀ e, 0 < l e) ∧ (fun e => (l e:ℝ)) ∈ exactLengths w p) := by
  have vn : Fintype.card (Vt w p) = 6+w.length+p := by
    rw [Fintype.card_fin,FibEdges.base_vertices]
  have mc := square w p (dimension p)
  rw [dimension,vn] at mc
  have eq : Nroots w p = 2^(6+w.length+p-(3+p))*Pivot.fib (6+w.length+p-(3+p)) := by
    rw [Nroots,vn,dimension]
  obtain ⟨l,hl,h⟩ := exact_integer w p
  refine ⟨vn,dimension p,mc,minimal w p,finite_classes w p,
    eq ▸ greatest w p,exact_open w p,⟨_,h⟩,?_,l,hl,?_,h⟩
  · intro a ha
    exact ⟨ha.2.2.trans eq,ha.2.1.2⟩
  · intro e
    exact Nat.cast_pos (α:=ℝ) |>.mp (h.1 e)

/-- Same value with dimension and order as in the statement of the paper. -/
theorem all_dimensions (d : ℕ) (hd : 3 ≤ d) :
    let p := d-3
    let N := 6+w.length+p
    Fintype.card (Axes p) = d ∧ Minimal w p ∧
    IsGreatest {m : ℕ | ∃ l : Data w p, (∀ e, 0 < l e) ∧
       Nat.card (Classes w p (fun e => l e ^ 2)) = m} (2^(N-d)*Pivot.fib (N-d)) ∧
    IsOpen (exactLengths w p) ∧
    ∃ l : Ed w p → ℕ, Function.Injective l ∧ (∀ e, 0 < l e) ∧
      (fun e => (l e:ℝ)) ∈ exactLengths w p := by
  obtain ⟨_,hm,_,mi,_,g,o,_,_,l⟩ := theorem_one w (d-3)
  dsimp only at hm g ⊢
  rw [show 3+(d-3)=d by omega] at hm g
  exact ⟨hm,mi,g,o,l⟩
end FibAffine.Canonical
