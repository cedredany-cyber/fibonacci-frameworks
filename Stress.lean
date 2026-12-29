module

public import RankDef

@[expose] public section

noncomputable section
namespace FibAffine
open Finset
open FibLift (dp dp_sub sub_dp dp_swap dp_scale scale_dp dp_sum)
variable {D W E J : Type} [Fintype D] [Fintype J]

/-- Against any dependence of the rays, the first variation of their Gram
    matrix has zero quadratic form. A diagonal variation supported at k
    then forbids a nonzero coefficient at k. -/
theorem gram_stress [DecidableEq J] (r u : J → R D) (k : J)
    (diag : ∀ i j, dp (r i) (u j) + dp (r j) (u i) =
      if i=k ∧ j=k then 2 else 0)
    (c : J → ℝ) (hc : ∑ i, c i • r i = 0) : c k = 0 := by
  let s := ∑ i, c i • u i
  have he (j : J) : dp (r j) s = if j=k then 2*c k else 0 := by
    have hz : (∑ i, c i * dp (r i) (u j)) = 0 := by
      have hh := congrArg (fun x => dp (u j) x) hc
      change dp (u j) (∑ i, c i • r i) = dp (u j) 0 at hh
      rw [dp_sum,FibLift.dp_zero] at hh
      simp only [scale_dp] at hh
      simpa only [dp_swap (u j)] using hh
    unfold s
    conv_lhs => rw [dp_sum,←zero_add (∑ i, dp (r j) (c i • u i)),←hz,←sum_add_distrib]
    simp only [scale_dp,←mul_add,diag]
    by_cases h : j=k
    · simp [h,mul_comm]
    · simp [h]
  have hz := congrArg (fun x => dp s x) hc
  change dp s (∑ i, c i • r i) = dp s 0 at hz
  rw [dp_sum,FibLift.dp_zero] at hz
  simp only [scale_dp] at hz
  simp only [dp_swap s,he] at hz
  have hn : c k * (2*c k) = 0 := by simpa using hz
  rcases mul_eq_zero.mp hn with h|h
  · exact h
  · exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem clique_independent {G : E → W × W} {y : W → R D}
    (sur : Function.Surjective (deriv G y)) (a : J → W) (inj : Function.Injective a)
    (clique : ∀ i j, i ≠ j → ∃ e, G e = (a i,a j) ∨ G e = (a j,a i)) :
    AffineIndependent ℝ (y ∘ a) := by
  classical
  by_cases hj : Nonempty J
  case neg =>
    let : IsEmpty J := not_nonempty_iff.mp hj
    exact affineIndependent_of_subsingleton ℝ _
  obtain ⟨o⟩ := hj
  let J' := {j : J // j ≠ o}
  let r (i : J') := y (a i) - y (a o)
  apply (affineIndependent_iff_linearIndependent_vsub ℝ _ o).mpr
  change LinearIndependent ℝ r
  apply Fintype.linearIndependent_iff.mpr
  intro c hc k
  let g (w : W) : ℝ := if w = a k then 1 else 0
  obtain ⟨v,hv⟩ := sur (fun e => g (G e).1 + g (G e).2)
  have bar (i j : J) (h : i ≠ j) :
      dp (y (a i)-y (a j)) (v (a i)-v (a j)) = g (a i) + g (a j) := by
    obtain ⟨e,he⟩ := clique i j h
    have hh := congrFun hv e
    change dp (y (G e).1 - y (G e).2) (v (G e).1 - v (G e).2) = g (G e).1 + g (G e).2 at hh
    rcases he with he|he
    · rw [he] at hh
      exact hh
    · rw [he] at hh
      simp only [dp_sub,sub_dp] at hh ⊢
      linarith
  let u (i : J') := v (a i) - v (a o)
  have go : g (a o) = 0 := ite_eq_right (fun h => k.property (inj h).symm)
  have rad (i : J') : dp (r i) (u i) = g (a i) := by
    simpa only [go,add_zero] using bar i o i.property
  refine gram_stress r u k ?_ c hc
  intro i j
  by_cases h : i=j
  · subst j
    rw [rad]
    by_cases e : i=k
    · simp [e,g]; norm_num
    · have hne : a i ≠ a k := fun he => e (Subtype.ext (inj he))
      simp [g,e,hne]
  · have hh : dp (r i-r j) (u i-u j) = g (a i) + g (a j) := by
      unfold r u
      rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
      exact bar i j (fun he => h (Subtype.ext he))
    rw [dp_sub,sub_dp (r i) (u i) (u j),sub_dp (r j) (u i) (u j),rad,rad] at hh
    rw [ite_eq_right (fun e => h (e.1.trans e.2.symm))]
    linarith
end FibAffine
