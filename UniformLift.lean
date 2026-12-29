module

public import LiftRank

@[expose] public section

noncomputable section
namespace FibLift
open Finset
variable {K P I J : Type} [Fintype K] [Fintype P]
variable [Fintype J] [DecidableEq J] [DecidableEq P]
def Recip (X f : J → V K) (o : J) : Prop :=
  X o = 0 ∧ ∀ i j, dp (X i) (f j) = if i=j ∧ j≠o then 1 else 0
def northDual (X f : J → V K) (t L : ℝ) : A K P :=
  (-(∑ j, (2-den t (X j)) • f j), L⁻¹, 0)
def liftDual (X f : J → V K) (o : J) (t L : ℝ) : J ⊕ P → A K P
| .inl j => if j=o then northDual X f t L else (den t (X j) • f j, 0, 0)
| .inr i => pole i
variable {t L : ℝ} (H : Sphere t L)

omit [Fintype J] in
theorem dp_sum (s : Finset J) (f : J → V K) (x : V K) :
    dp x (∑ i ∈ s, f i) = ∑ i ∈ s, dp x (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,add_dp,ih]
include H
omit [DecidableEq P] in
theorem north_dual (X f : J → V K) (o i : J) (hr : Recip X f o) :
    ap (phi t L (X i) : A K P) (northDual X f t L) = if i = o then 1 else 0 := by
  rw [phi,ap_scale]
  simp only [na,northDual,ap,dp_zero,add_zero]
  have hl := H.hL.ne'
  by_cases h : i = o
  · subst i; simp [hr.1,den]; field_simp; ring
  · have hs : dp (X i) (∑ j, (2-den t (X j)) • f j) = 2-den t (X i) := by
      rw [dp_sum, sum_eq_single i]
      · simp [scale_dp,hr.2,h]
      · intro j _ hj
        simp [scale_dp,hr.2,Ne.symm hj]
      · simp
    rw [←zero_sub, sub_dp, dp_zero,hs,ite_eq_right h]
    have hc : L * (2-den t (X i)) * L⁻¹ = 2-den t (X i) := by field_simp
    rw [hc]; ring

theorem dual_ok (a : J → I) (x : I → V K) (f : J → V K) (o : J)
    (hr : Recip (x ∘ a) f o) :
    Dual ((pos t L x : I ⊕ P → A K P) ∘ (pins a)) (liftDual (x ∘ a) f o t L) := by
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change ap (phi t L ((x ∘ a) i) : A K P) (liftDual (x ∘ a) f o t L (.inl j)) = _
      rw [liftDual]
      by_cases hj : j=o
      · subst j
        simpa using north_dual (P:=P) H (x ∘ a) f o i hr
      · rw [ite_eq_right hj,phi,ap_scale]
        have hi := (den_pos H (x (a i))).ne'
        simp only [na,ap,dp_zero,add_zero,mul_zero,scale_dp,hr.2,Sum.inl.injEq]
        by_cases hij : i=j
        · subst j; simp [hj,hi]
        · simp [hij]
    | inr j =>
      change ap (phi t L (x (a i))) (pole j) = _
      simp
  | inr i =>
    cases j with
    | inr j =>
      change ap (pole i : A K P) (pole j) = _
      rw [ap_pole]; simp [pole,std]
    | inl j =>
      change ap (pole i) (liftDual (x ∘ a) f o t L (.inl j)) = _
      rw [pole_ap,liftDual]
      split <;> simp [northDual]

omit [Fintype J] [DecidableEq J] in
theorem lift_inj (x : I → V K) (hx : Function.Injective x) :
    Function.Injective (pos t L x : I ⊕ P → A K P) := by
  intro i j hij
  have hn (k : I) (p : P) : (phi t L (x k) : A K P) ≠ pole p := by
    intro he
    have hh := congrArg (fun v : A K P => v.2.2 p) he
    simp only [transverse,pole,std,Pi.zero_apply] at hh
    exact zero_ne_one hh
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (hx (injective H (P:=P) hij))
    | inr j => exact (hn i j hij).elim
  | inr i =>
    cases j with
    | inl j => exact (hn j i hij.symm).elim
    | inr j =>
      by_cases h : j=i
      · rw [h]
      · have hb := congrArg (fun v : A K P => v.2.2 i) hij
        change std i i = std j i at hb
        simp [std,h] at hb

omit [Fintype J] [DecidableEq J] in
theorem lift_ne_zero (x : I → V K) (i : I ⊕ P) : pos t L x i ≠ (0 : A K P) := by
  cases i with
  | inl j => exact phi_ne H (x j)
  | inr j =>
    intro he
    change (pole j : A K P) = 0 at he
    have hp := pole_sq (K:=K) j
    rw [he,ap_zero] at hp
    exact zero_ne_one hp

/-- Uniform in the set of transverse basis poles, possibly empty.
    The original zero pole is encoded by its velocity in Rigid. -/
theorem uniform_lift (E : I → I → Prop) (a : J → I) (x : I → V K) (s : I → I → ℝ)
    (clique : ∀ i j, i ≠ j → E (a i) (a j)) (hx : Function.Injective x)
    (realized : ∀ i j, E i j → bar t (x i) (x j) (s i j))
    (reg : Pinned E a x s t) (f : J → V K) (o : J) (hr : Recip (x ∘ a) f o) :
    let Y := (pos t L x : I ⊕ P → A K P)
    Rigid (join E) Y ∧ Function.Injective Y ∧ (∀ i, Y i ≠ 0) ∧
    (∀ i j, E i j → dist2 (Y (.inl i)) (Y (.inl j)) = s i j) ∧
    (∀ i, ap (Y (.inl i)) (Y (.inl i)) = L^2) ∧
    (∀ i j, dist2 (Y (.inl i)) (Y (.inr j)) = L^2+1) := by
  refine ⟨lift_rank H E a x s clique realized reg _ (dual_ok H a x f o hr),
    lift_inj H x hx, lift_ne_zero H x, ?_, ?_, ?_⟩
  · intro i j e
    exact (edge_iff H _ _ _).mpr (realized i j e)
  · intro i
    exact norm_phi H (x i)
  · exact fun i j => pole_edge H (x i) j
end FibLift
