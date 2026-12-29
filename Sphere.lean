module

public import Frame

@[expose] public section

noncomputable section
namespace FibLift
open Finset
variable {K P : Type} [Fintype K] [Fintype P]
def den (t : ℝ) (x : V K) := 1 + t*dp x x
def na (t L : ℝ) (x : V K) : A K P := (x,L*(2-den t x),0)
def phi (t L : ℝ) (x : V K) : A K P := (den t x)⁻¹ • na t L x
def dist2 (x y : A K P) := ap (x-y) (x-y)
def len (x y : V K) := dp (x-y) (x-y)
def bar (t : ℝ) (x y : V K) (s : ℝ) := len x y = s * den t x * den t y
structure Sphere (t L : ℝ) : Prop where
  hp : 0 < t
  hL : 0 < L
  rel : 4*t*L^2 = 1

variable {t L : ℝ} (H : Sphere t L)
include H
theorem den_pos (x : V K) : 0 < den t x :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg H.hp.le (dp_nonneg x))
theorem base_norm (x : V K) : dp x x = 4*L^2*(den t x - 1) := by
  unfold den
  linear_combination -(dp x x)*H.rel
omit [Fintype P] in
theorem rescale (x : V K) :
    den t x • (phi t L x : A K P) = na t L x :=
  by apply Prod.ext; · funext i; simp [phi, (den_pos H x).ne']
     apply Prod.ext; · simp [phi,(den_pos H x).ne']
     funext i; simp [phi,(den_pos H x).ne']
theorem chord_num (x y : V K) :
    2*(L^2*den t x*den t y - ap (na t L x : A K P) (na t L y)) = len x y := by
  simp only [len,dp_sub, sub_dp, dp_swap y x, ap, na, dp_zero]
  linear_combination -(base_norm H x) - (base_norm H y)
theorem gram (x y : V K) :
    (2*(L^2 - ap (phi t L x : A K P) (phi t L y))) * den t x * den t y = len x y := by
  have h := chord_num (P := P) H x y
  rw [←rescale H x, ←rescale H y, ap_scale,scale_ap] at h
  linear_combination h
theorem norm_phi (x : V K) : ap (phi t L x : A K P) (phi t L x) = L^2 := by
  have h := gram (P := P) H x x
  simp only [len,sub_self,dp_zero] at h
  have h' := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (den_pos H x).ne')).resolve_right (den_pos H x).ne'
  linarith
omit H in
theorem dist_formula (x y : A K P) : dist2 x y = ap x x + ap y y - 2*ap x y := by
 simp only [dist2,ap_sub,sub_ap,ap_swap y x]; ring
theorem dist_phi (x y : V K) :
    dist2 (phi t L x : A K P) (phi t L y) * den t x * den t y = len x y := by
  rw [dist_formula,norm_phi H,norm_phi H]
  linear_combination gram (P := P) H x y
theorem edge_iff (x y : V K) (s : ℝ) :
    dist2 (phi t L x : A K P) (phi t L y) = s ↔ bar t x y s := by
  unfold bar
  rw [←dist_phi (P := P) H x y, mul_left_inj' (den_pos H y).ne', mul_left_inj' (den_pos H x).ne']
theorem injective : Function.Injective (phi t L : V K → A K P) := by
  intro x y he
  have h := dist_phi (P := P) H x y
  simp only [he,dist2,sub_self,ap_zero,zero_mul] at h
  exact sub_eq_zero.mp (dp_eq_zero h.symm)
theorem phi_ne (x : V K) : (phi t L x : A K P) ≠ 0 := by
 intro h
 have hn := norm_phi (P := P) H x
 rw [h,ap_zero] at hn
 exact (sq_pos_of_pos H.hL).ne hn
omit H [Fintype P] in
@[simp] theorem transverse (x : V K) : (phi t L x : A K P).2.2 = 0 := by simp [phi,na]
variable [DecidableEq P]
theorem pole_edge (x : V K) (i : P) :
    dist2 (phi t L x) (pole i) = L^2 + 1 := by
  rw [dist_formula,norm_phi H,pole_sq,ap_pole,transverse]; simp
omit H in
theorem pinned_iff (u : A K P) : (ap u u = L^2 ∧ ∀ i : P, dist2 u (pole i) = L^2 + 1) ↔
    ap u u = L^2 ∧ u.2.2 = 0 := by
  constructor
  · intro ⟨hu,h⟩
    refine ⟨hu, ?_⟩
    funext j
    have hh := h j
    rw [dist_formula,hu,pole_sq,ap_pole] at hh
    change u.2.2 j = 0
    linarith
  · intro ⟨hu,h⟩
    exact ⟨hu, fun i => by rw [dist_formula,hu,pole_sq,ap_pole,h]; simp⟩
end FibLift
