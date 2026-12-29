module

public import Frame

@[expose] public section

noncomputable section
namespace FibLift
open Finset
variable {K P J : Type} [Fintype K] [Fintype P]
def skew (S : A K P → A K P) := ∀ x y, ap (S x) y + ap (S y) x = 0

omit [Fintype K] [Fintype P] in
@[simp] theorem zero_s (v : A K P) : (0 : ℝ) • v = 0 := by
  apply Prod.ext; · funext i; simp
  apply Prod.ext; · simp
  funext i; simp
omit [Fintype K] [Fintype P] in
@[simp] theorem one_s (v : A K P) : (1 : ℝ) • v = v := by
  apply Prod.ext; · funext i; simp
  apply Prod.ext; · simp
  funext i; simp
theorem ap_sum (s : Finset J) (f : J → A K P) (y : A K P) :
    ap (∑ i ∈ s, f i) y = ∑ i ∈ s, ap (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,ap_add,ih]

variable [Fintype J] [DecidableEq J]
def Dual (p d : J → A K P) := ∀ i j, ap (p i) (d j) = if i=j then 1 else 0
omit [DecidableEq J] in
def extVal (u d : J → A K P) (x : A K P) : A K P :=
  ∑ i, ap x (d i) • u i
def extSkew (p u d : J → A K P) (x : A K P) : A K P :=
  extVal u d x - ∑ i, (ap x (u i) + ap (extVal u d x) (p i)) • d i

omit [DecidableEq J] in
theorem ext_pair (p u d : J → A K P) (x y : A K P) :
    ap (extSkew p u d x) y = ap (extVal u d x) y - ap (extVal u d y) x -
      ap (extVal p d y) (extVal u d x) := by
  rw [extSkew,ap_sub,ap_sum]
  have hu : ap (extVal u d y) x = ∑ i, ap y (d i) * ap (u i) x := by
    rw [extVal,ap_sum]; simp only [ap_scale]
  have hp : ap (extVal p d y) (extVal u d x) =
      ∑ i, ap y (d i) * ap (p i) (extVal u d x) := by
    rw [extVal,ap_sum]; simp only [ap_scale]
  rw [hu,hp,sub_sub,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [ap_scale,ap_swap (d i),ap_swap (u i),ap_swap (p i)]
  ring

omit [DecidableEq J] in
theorem ext_skew (p u d : J → A K P)
    (hu : ∀ i j, ap (p i) (u j) + ap (p j) (u i) = 0) : skew (extSkew p u d) := by
  intro x y
  rw [ext_pair,ext_pair]
  have h : ap (extVal p d y) (extVal u d x) + ap (extVal p d x) (extVal u d y) = 0 := by
    have form : ∀ a b, ap (extVal p d a) (extVal u d b) =
        ∑ i, ∑ j, ap a (d i) * ap b (d j) * ap (p i) (u j) := by
      intro a b
      rw [extVal,ap_sum]
      apply sum_congr rfl
      intro i _
      rw [ap_scale, ap_swap (p i),extVal,ap_sum,mul_sum]
      apply sum_congr rfl
      intro j _
      rw [ap_scale,ap_swap (u j)]
      ring
    rw [form, form, sum_comm (f := fun i j => ap x (d i) * ap y (d j) * ap (p i) (u j)), ←sum_add_distrib]
    apply sum_eq_zero
    intro i _
    rw [←sum_add_distrib]
    apply sum_eq_zero
    intro j _
    linear_combination ap y (d i) * ap x (d j) * hu i j
  linarith

theorem ext_pins (p u d : J → A K P) (hd : Dual p d)
    (hu : ∀ i j, ap (p i) (u j) + ap (p j) (u i) = 0) (k : J) :
    extSkew p u d (p k) = u k := by
  have hh : extVal u d (p k) = u k := by
    simp [extVal, hd _, ite_smul]
  rw [extSkew,hh]
  have hz : ∀ i, ap (p k) (u i) + ap (u k) (p i) = 0 := by
    intro i
    rw [ap_swap (u k)]
    exact hu k i
  simp [hz]
end FibLift
