module

public import ComplexPersistence
public import Sphere
public import Mathlib.Data.Fintype.Sum

@[expose] public section

noncomputable section
namespace FibAffine
open Finset
open scoped ContDiff
variable {D I J E : Type} [Fintype D]
abbrev R (D : Type) := D → ℝ
abbrev C (D : Type) := D → ℂ
abbrev X (D I : Type) := I → (C D × ℂ)
abbrev Y (I E : Type) := I ⊕ E → ℂ
def dot (u v : C D) := ∑ d, u d * v d
def incl (x : R D) : C D := fun d => x d

@[simp] theorem dot_incl (x y : R D) : dot (incl x) (incl y) = (FibLift.dp x y : ℂ) := by
  simp [dot,incl,FibLift.dp]

theorem dot_swap (x y : C D) : dot x y = dot y x := by simp only [dot, mul_comm]
theorem dot_sub (x y z : C D) : dot (x-y) z = dot x z - dot y z := by
  simp [dot, sub_mul, sum_sub_distrib]
theorem sub_dot (x y z : C D) : dot x (y-z) = dot x y - dot x z := by
  rw [dot_swap,dot_sub,dot_swap y,dot_swap z]
omit [Fintype D] in
theorem in_sub (x y : R D) : incl x - incl y = incl (x-y) := by
  funext k; simp [incl]
omit [Fintype D] in
theorem incl_inj : Function.Injective (incl (D:=D)) := by
  intro x y h
  exact funext fun i => Complex.ofReal_injective (congrFun h i)

def both (x : I → R D) (a : J → R D) := Sum.elim x a
def zeroAnchor {K : Type} [Zero K] (x : I → D → K) : I ⊕ J → D → K :=
  Sum.elim x (fun _ => 0)

structure System (D I J E : Type) where
  l : E → I
  r : E → I ⊕ J
  a : J → R D
  s : E → ℝ

namespace System
variable (G : System D I J E)
def Solves (x : I → R D) := ∀ e,
  FibLift.len (x (G.l e)) (both x G.a (G.r e)) = G.s e

def Pinned (x : I → R D) := ∀ v : I → R D, (∀ e,
  FibLift.dp (x (G.l e) - both x G.a (G.r e)) (v (G.l e) - zeroAnchor v (G.r e)) = 0) → v = 0
def CPinned (x : I → R D) := ∀ v : I → C D, (∀ e,
  dot (incl (x (G.l e)) - incl (both x G.a (G.r e))) (v (G.l e) - zeroAnchor v (G.r e)) = 0) →
  v = 0

theorem scalar_extension {x : I → R D} (h : G.Pinned x) : G.CPinned x := by
  intro v hv
  let r := fun i d => (v i d).re
  let m := fun i d => (v i d).im
  have hr : r = 0 := by
    apply h
    intro e
    have hh := hv e
    rw [in_sub] at hh
    have he := congrArg Complex.re hh
    cases hq : G.r e <;> simpa [dot,incl,zeroAnchor,hq,r,FibLift.dp,Complex.re_sum] using he
  have hm : m = 0 := by
    apply h
    intro e
    have hh := hv e
    rw [in_sub] at hh
    have he := congrArg Complex.im hh
    cases hq : G.r e <;> simpa [dot,incl,zeroAnchor,hq,m,FibLift.dp,Complex.im_sum] using he
  funext i d
  exact Complex.ext (congrFun (congrFun hr i) d) (congrFun (congrFun hm i) d)

def shell (x : R D) : C D × ℂ := (incl x,dot (incl x) (incl x))
def root (x : I → R D) : X D I := fun i => shell (x i)
def value (x : X D I) : I ⊕ J → C D × ℂ := Sum.elim x (fun j => shell (G.a j))
def delta (v : X D I) : I ⊕ J → C D × ℂ := Sum.elim v (fun _ => 0)
def quad (z : C D × ℂ) := z.2 - dot z.1 z.1
def pair (z w : C D × ℂ) (s : ℝ) := z.2+w.2-2*dot z.1 w.1-s
def affine (x : X D I) : Y I E
  | .inl i => quad (x i)
  | .inr e => pair (x (G.l e)) (G.value x (G.r e)) (G.s e)

def dquad (z v : C D × ℂ) := v.2 - 2*dot z.1 v.1
def dpair (z w u v : C D × ℂ) := u.2 + v.2 - 2*(dot u.1 w.1 + dot z.1 v.1)
def lin (x v : X D I) : Y I E
  | .inl i => dquad (x i) (v i)
  | .inr e => dpair (x (G.l e)) (G.value x (G.r e)) (v (G.l e)) (delta v (G.r e))

theorem value_root (x : I → R D) (i : I ⊕ J) :
    G.value (root x) i = shell (both x G.a i) := by cases i <;>rfl

theorem pair_shell (x y : R D) (s : ℝ) :
    pair (shell x) (shell y) s = ((FibLift.len x y - s : ℝ) : ℂ) := by
  simp only [pair,shell,dot_incl]
  unfold FibLift.len
  rw [FibLift.dp_sub,FibLift.sub_dp,FibLift.sub_dp,FibLift.dp_swap y x]
  push_cast
  ring

theorem affine_zero {x : I → R D} (h : G.Solves x) : G.affine (root x) = 0 := by
  funext b
  cases b with
  | inl i => exact sub_self _
  | inr e =>
    simp only [affine,value_root,root,pair_shell,h e,sub_self,Complex.ofReal_zero,Pi.zero_apply]

theorem eliminate {z w u v : C D × ℂ} (h : dquad z u = 0) (k : dquad w v = 0) :
    dpair z w u v = 2*dot (z.1 - w.1) (u.1 - v.1) := by
  unfold dpair
  rw [sub_eq_zero.mp h,sub_eq_zero.mp k,dot_sub,sub_dot,sub_dot,dot_swap u.1]
  ring

theorem lin_inj {x : I → R D} (h : G.Pinned x) (v : X D I)
    (hv : G.lin (root x) v = 0) : v = 0 := by
  have hq (i : I) : dquad (root x i) (v i) = 0 := congrFun hv (.inl i)
  have he (j : I ⊕ J) : dquad (G.value (root x) j) (delta v j) = 0 := by
    cases j with
    | inl i => exact hq i
    | inr _ => simp [dquad,delta,dot]
  have hx : (fun i => (v i).1) = 0 := by
    apply G.scalar_extension h
    intro e
    have hh := congrFun hv (.inr e)
    simp only [lin,eliminate (hq (G.l e)) (he (G.r e)),Pi.zero_apply] at hh
    rw [value_root] at hh
    have hd (j : I ⊕ J) :
        (delta v j).1 = zeroAnchor (fun i => (v i).1) j := by cases j <;>rfl
    rw [hd] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  funext i
  have hh : (v i).1 = 0 := congrFun hx i
  refine Prod.ext hh ?_
  simpa [dquad,hh,dot] using hq i
end System
end FibAffine
