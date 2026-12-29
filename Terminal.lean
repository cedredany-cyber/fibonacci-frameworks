module

public import Pivot

@[expose] public section

namespace Pivot
/- k counts splits, so the first level corresponds to six vertices.
The inequalities model guaranteed children and aligned children.
Only the terminal total needs an upper bound. -/
theorem terminal (N : Nat) (R L : Nat → Nat)
    (b : 16 ≤ R 0 ∧ 8 ≤ L 0)
    (step : ∀ i, i < N → 2*R i + 2*L i ≤ R (i+1) ∧ 2*R i ≤ L (i+1))
    (cap : R N ≤ 2^(N+3)*(MP N).1) :
    (∀ i, i ≤ N → R i = (RL i).1) ∧
    (∀ i, i < N → L i = (RL i).2) := by
  have lower (i : Nat) (hi : i ≤ N) : (RL i).1 ≤ R i ∧ (RL i).2 ≤ L i := by
    induction i with
    | zero => exact b
    | succ i ih =>
      have prev := ih (by omega)
      have nxt := step i hi
      rw [RL]
      dsimp only
      omega
  have grow (i : Nat) (h : i < N) (hs : (RL i).1 < R i) :
      (RL (i+1)).1 < R (i+1) := by
    have lb := lower i (by omega)
    have st := step i h
    rw [RL]
    dsimp only
    omega
  have eq (i : Nat) (hi : i ≤ N) : R i = (RL i).1 := by
    have lb := lower i hi
    apply Nat.le_antisymm _ lb.1
    apply Nat.le_of_not_gt
    intro strict
    have propagate (k : Nat) (hk : k ≤ N) (hki : i ≤ k) : (RL k).1 < R k := by
      induction k with
      | zero => have h : i=0 := by omega
                simpa only [←h] using strict
      | succ k ih =>
        by_cases hit : i = k+1
        · rw [←hit]; exact strict
        · exact grow k hk (ih (by omega) (by omega))
    have impossible := propagate N (Nat.le_refl _) hi
    rw [rl_mp] at impossible
    exact Nat.not_lt_of_le cap impossible
  refine ⟨eq,?_⟩
  intro i hi
  have lb := lower i (by omega)
  have st := step i hi
  have nxt := eq (i+1) hi
  rw [RL] at nxt
  dsimp only at nxt
  omega

end Pivot
