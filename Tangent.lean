module

public import Sphere

@[expose] public section

noncomputable section
namespace FibLift
variable {K P : Type} [Fintype K] [Fintype P]
def da (t L : ℝ) (x : V K) (q : A K P) := -(den t x ^ 2 * q.2.1)/(2*L)
def ynum (t L : ℝ) (x : V K) (q : A K P) :=
 den t x • q + da t L x q • phi t L x
def pull (t L : ℝ) (x : V K) (q : A K P) := (ynum t L x q).1
def jac (t : ℝ) (x y v w : V K) (s : ℝ) :=
  dp (x-y) (v-w) = t*s*(dp x v * den t y + dp y w * den t x)
variable {t L : ℝ} (H : Sphere t L)
include H
omit [Fintype P] in
theorem vertical (x : V K) (q : A K P) :
    (ynum t L x q).2.1 = -L * da t L x q := by
  have ha := (den_pos H x).ne'
  have hl := H.hL.ne'
  simp [ynum, da, phi, na]
  field_simp
  ring

theorem pair_ident (x y : V K) (r : A K P) :
    dp x (pull t L y r) - L^2*(2-den t x)*da t L y r =
    den t x*(den t y*ap (phi t L x) r + da t L y r * ap (phi t L x : A K P) (phi t L y)) := by
  calc
    _ = ap (na t L x) (ynum t L y r) := by
      unfold ap
      rw [vertical H]; simp only [na, pull, zero_dp]; ring
    _ = _ := by
      rw [←rescale H x,ap_scale]
      simp only [ynum,add_ap,scale_ap]

theorem tangent (x : V K) (q : A K P) (hq : ap (phi t L x) q = 0) :
    dp x (pull t L x q) = 2*L^2*da t L x q := by
  have f := pair_ident H x x q
  rw [norm_phi H,hq] at f
  linear_combination f

theorem pull_jac (x y : V K) (q r : A K P) (s : ℝ)
    (hs : dist2 (phi t L x : A K P) (phi t L y) = s)
    (hq : ap (phi t L x) q = 0) (hr : ap (phi t L y) r = 0)
    (he : ap (phi t L x - phi t L y) (q-r) = 0) :
    jac t x y (pull t L x q) (pull t L y r) s := by
  have hu := tangent H x q hq
  have hv := tangent H y r hr
  have h1 := pair_ident H x y r
  have h2 := pair_ident H y x q
  rw [ap_swap (phi t L y) (phi t L x)] at h2
  rw [dist_formula,norm_phi H,norm_phi H] at hs
  rw [ap_sub,sub_ap,sub_ap,hq,hr] at he
  unfold jac
  rw [dp_sub,sub_dp,sub_dp,hu,hv]
  let f := da t L x q * den t y + da t L y r * den t x
  have hn : 2*t*L^2 = (1:ℝ)/2 := by linarith only [H.rel]
  have hc : dp (x-y) (pull t L x q-pull t L y r) = (s / 2) * f := by
    rw [dp_sub, sub_dp, sub_dp, hu, hv]
    unfold f
    linear_combination -h1 - h2 + den t x * den t y * he +
      (da t L x q * den t y + da t L y r * den t x) / 2 * hs
  rw [dp_sub, sub_dp, sub_dp, hu, hv] at hc
  unfold f at hc
  linear_combination hc - s * (da t L x q * den t y + da t L y r * den t x) * hn

theorem pull_inj (x : V K) (q : A K P) (hq : ap (phi t L x) q = 0)
    (ht : q.2.2 = 0) (h : pull t L x q = 0) : q = 0 := by
  have f := tangent H x q hq
  rw [h,dp_zero] at f
  have hda : da t L x q = 0 := (mul_eq_zero.mp f.symm).resolve_left
    (mul_ne_zero (by norm_num) (sq_pos_of_pos H.hL).ne')
  have ha := (den_pos H x).ne'
  have hv := vertical H x q
  rw [hda] at hv
  simp [ynum,hda,ha] at hv
  unfold pull ynum at h
  rw [hda] at h
  apply Prod.ext
  · funext i
    have hh := congrFun h i
    simpa [ha] using hh
  · exact Prod.ext hv ht
end FibLift
