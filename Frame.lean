module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace FibLift
open Finset
variable {K P : Type} [Fintype K] [Fintype P]
abbrev V (K : Type) := K → ℝ
abbrev A (K P : Type) := V K × ℝ × V P

def dp (x y : V K) : ℝ := ∑ i, x i * y i
def ap (x y : A K P) : ℝ := dp x.1 y.1 + x.2.1*y.2.1 + dp x.2.2 y.2.2

@[simp] theorem dp_zero (x : V K) : dp x 0 = 0 := by simp [dp]
@[simp] theorem zero_dp (x : V K) : dp 0 x = 0 := by simp [dp]
theorem dp_swap (x y : V K) : dp x y = dp y x := by simp only [dp, mul_comm]
theorem dp_add (x y z : V K) : dp (x+y) z = dp x z + dp y z := by
  simp [dp, add_mul, sum_add_distrib]
theorem add_dp (x y z : V K) : dp x (y+z) = dp x y + dp x z := by
  rw [dp_swap,dp_add,dp_swap y,dp_swap z]
theorem dp_sub (x y z : V K) : dp (x-y) z = dp x z - dp y z := by
  simp [dp, sub_mul, sum_sub_distrib]
theorem sub_dp (x y z : V K) : dp x (y-z) = dp x y - dp x z := by
  rw [dp_swap,dp_sub,dp_swap y,dp_swap z]
theorem dp_scale (a : ℝ) (x y : V K) : dp (a • x) y = a*dp x y := by
  simp [dp, mul_sum, mul_assoc]
theorem scale_dp (a : ℝ) (x y : V K) : dp x (a • y) = a*dp x y := by
  rw [dp_swap,dp_scale,dp_swap y]
theorem dp_nonneg (x : V K) : 0 ≤ dp x x :=
  sum_nonneg fun i _ => mul_self_nonneg (x i)
theorem dp_eq_zero {x : V K} (h : dp x x = 0) : x = 0 := by
  funext i
  have t := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun i => x i * x i) (fun j _ => mul_self_nonneg (x j))).mp h i (mem_univ i)
  exact (mul_self_eq_zero.mp t)
@[simp] theorem ap_zero (x : A K P) : ap x 0 = 0 := by simp [ap]
@[simp] theorem zero_ap (x : A K P) : ap 0 x = 0 := by simp [ap]
theorem ap_swap (x y : A K P) : ap x y = ap y x := by
  simp only [ap,dp_swap x.1,dp_swap x.2.2,mul_comm]
theorem ap_sub (x y z : A K P) : ap (x-y) z = ap x z - ap y z := by
  simp [ap,dp_sub,sub_mul]; ring
theorem sub_ap (x y z : A K P) : ap x (y-z) = ap x y - ap x z := by
  rw [ap_swap,ap_sub,ap_swap y,ap_swap z]
theorem ap_add (x y z : A K P) : ap (x+y) z = ap x z + ap y z := by
  simp [ap,dp_add,add_mul]; ring
theorem add_ap (x y z : A K P) : ap x (y+z) = ap x y + ap x z := by
  rw [ap_swap,ap_add,ap_swap y,ap_swap z]
theorem ap_scale (a : ℝ) (x y : A K P) : ap (a • x) y = a*ap x y := by
  simp [ap,dp_scale,mul_assoc,mul_add]
theorem scale_ap (a : ℝ) (x y : A K P) : ap x (a • y) = a*ap x y := by
  rw [ap_swap,ap_scale,ap_swap y]

variable [DecidableEq P]
def std (i : P) : V P := fun j => if i = j then 1 else 0
@[simp] theorem dp_std (i : P) (x : V P) : dp x (std i) = x i := by
  simp [dp,std]
@[simp] theorem std_dp (i : P) (x : V P) : dp (std i) x = x i := by rw [dp_swap,dp_std]
def pole (i : P) : A K P := (0,0,std i)
@[simp] theorem ap_pole (i : P) (x : A K P) : ap x (pole i) = x.2.2 i := by simp [ap,pole]
@[simp] theorem pole_ap (i : P) (x : A K P) : ap (pole i) x = x.2.2 i := by rw [ap_swap,ap_pole]
@[simp] theorem pole_sq (i : P) : ap (pole i : A K P) (pole i) = 1 := by
 rw [ap_pole]; simp [pole,std]
end FibLift
