module

public import TheoremOne

@[expose] public section

/- Daniel Kanaan, December 2026. Referee version.
   No choice of coordinates or of witnesses is part of the metric input.
   The locus is specified only by the class count and positivity. -/
noncomputable section
namespace FibAffine.Canonical
open FibTree

variable (w : List Pivot.Lettre) (p : ℕ)

/-- Cardinal equality gives actual witnesses even when presented only
    with the quotient count. In particular no exhaustion hypothesis is needed. -/
theorem witnesses_of_card (q : Data w p)
    (h : Nat.card (Classes w p q) = Nroots w p) : Attains w p q := by
  classical
  let : Finite (Classes w p q) := finite_classes w p q
  let := Fintype.ofFinite (Classes w p q)
  have hc : Fintype.card (Branch w.length) = Fintype.card (Classes w p q) := by
    rw [card_real, ← Nat.card_eq_fintype_card, h]
  let e := Fintype.equivOfCardEq hc
  refine ⟨fun i => (e i).out.val, fun i => (e i).out.property.1,
    fun i => (e i).out.property.2.1, ?_, fun i => (e i).out.property.2.2⟩
  intro i j hij
  apply e.injective
  exact (Quotient.out_eq (e i)).symm.trans
    ((Quotient.sound (s := motionSetoid w p q) hij).trans (Quotient.out_eq (e j)))

def Maximizers := {l : Data w p | (∀ e, 0 < l e) ∧
  Nat.card (Classes w p (fun e => l e ^ 2)) = Nroots w p}

theorem full_locus : Maximizers w p = exactLengths w p := by
  ext l
  exact ⟨fun h => ⟨h.1, support w p (witnesses_of_card w p _ h.2), h.2⟩,
    fun h => ⟨h.1,h.2.2⟩⟩

/-- All representatives can be pinned to any given compatible real frame.
    Compatibility uses squared distances on just the anchor clique. -/
theorem arbitrary_frame {q : Data w p} {x : Branch w.length → Place w p}
    (h : RealSet w p q x) (u : Branch w.length) (a : A w p → R (Axes p))
    (ha : ∀ i j : A w p, FibLift.len (x u i.val) (x u j.val) = FibLift.len (a i) (a j)) :
    ∃ z : Branch w.length → Place w p, (∀ i (j : A w p), z i j.val = a j) ∧
      RealSet w p q z ∧ Exhausts w p z := by
  let : Nonempty (A w p) := ⟨origin w p⟩
  have t := h.orbits w p
  have same (i : Branch w.length) (b c : A w p) :
      FibLift.len (x i b.val) (x i c.val) = FibLift.len (a b) (a c) := by
    by_cases e : b = c
    · simp [e,FibLift.len]
    · exact (t.same i u _ _ (clique w p b c e)).trans (ha b c)
  choose z hz he hr hp using fun i => FibLift.normalize (x i)
    (Subtype.val : A w p → Vt w p) a ((anchors w p).trans (dimension p).symm) (same i) (t.rig i)
  have H : RealSet w p q z := by
    refine ⟨fun i => reg_of_rigid w p (dimension p) (hr i),fun i => (hp i).inj (h.injective i),?_,?_⟩
    · intro i j e
      exact h.separated i j (((hp i).trans e).trans (hp j).symm)
    · intro i
      funext e
      exact (he i (bars w p e).1 (bars w p e).2).trans (congrFun (h.common i) e)
  exact ⟨z,hz,H,projective_exact w p H⟩

/-- Main theorem in dimension d. The nonempty open set is the entire
    maximizing locus, with projective exhaustion in any compatible frame. -/
theorem paper (d : ℕ) (hd : 3 ≤ d) :
    let k := d-3
    let N := 6 + w.length + k
    Fintype.card (Vt w k) = N ∧ Fintype.card (Axes k) = d ∧
    2 * Fintype.card (Ed w k) + d*(d+1) = 2*(d*N) ∧
    Minimal w k ∧ (∀ q, Finite (Classes w k q)) ∧
    IsGreatest {m : ℕ | ∃ l : Data w k, (∀ e, 0 < l e) ∧
      Nat.card (Classes w k (fun e => l e ^ 2)) = m} (2^(N-d)*Pivot.fib (N-d)) ∧
    IsOpen (Maximizers w k) ∧ (Maximizers w k).Nonempty ∧
    (∃ l : Ed w k → ℕ, Function.Injective l ∧
      (∀ e, 0 < l e) ∧ (fun e => (l e:ℝ)) ∈ Maximizers w k) ∧
    (∀ l ∈ Maximizers w k,
      Nat.card (Classes w k (fun e => l e ^ 2)) = 2^(N-d)*Pivot.fib (N-d) ∧
      ∃ x : Branch w.length → Place w k, RealSet w k (fun e => l e ^ 2) x ∧
        ∀ (u : Branch w.length) (a : A w k → R (Axes k)),
          (∀ i j : A w k, FibLift.len (x u i.val) (x u j.val) = FibLift.len (a i) (a j)) →
          ∃ z : Branch w.length → Place w k, (∀ i (j : A w k), z i j.val = a j) ∧
            RealSet w k (fun e => l e ^ 2) z ∧ Exhausts w k z) := by
  obtain ⟨vn,dim,edges,minimality,finite,greatest,op,ne,all,ints⟩ := theorem_one w (d-3)
  dsimp only at dim edges greatest all ⊢
  rw [show 3+(d-3)=d by omega] at dim edges greatest all
  rw [full_locus]
  refine ⟨vn,dim,edges,minimality,finite,greatest,op,ne,ints,?_⟩
  intro l hl
  obtain ⟨eq,x,hx,_⟩ := all l hl
  exact ⟨eq,x,hx,arbitrary_frame w (d-3) hx⟩

end FibAffine.Canonical
