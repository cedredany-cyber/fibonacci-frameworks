module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/- Polynomial portions of the split and curved transfer.
   These lemmas use the indicated dot product values as scalar inputs.
   The implicit function theorem, rank and projective count are external. -/
namespace SplitAlgebra

/-- Cleared numerator c w + (α²-W)t dotted into any of the first two vectors. -/
theorem first_dot (c W α h : ℝ) :
    c * (h*α) + (α^2-W)*0 = (α*c)*h := by ring

/-- The same numerator dotted with w. -/
theorem third_dot (c W α : ℝ) :
    c*W+(α^2-W)*c = (α*c)*α := by ring

/-- E=e². The left side is the squared norm of the numerator minus (α c)². -/
theorem factor (c W S E α : ℝ) (hs : E*(W-S)=c^2) :
    c^2*W + 2*c*(α^2-W)*c + (α^2-W)^2*E - (α*c)^2 =
       E*(α^2-W)*(α^2-S) := by
  linear_combination -(α^2-W)*hs

theorem disjoint (c W S E α : ℝ) (hs : E*(W-S)=c^2) (hc:c≠0)
    (hw : α^2=W) (hu : α^2=S) : False := by
  rw [←hw,←hu,sub_self,mul_zero] at hs
  exact hc (sq_eq_zero_iff.mp hs.symm)

theorem no_vanishing_branch (α h C S : ℝ) (hp : C*h^2 < 1)
    (hb : S ≤ C*(h*α)^2) (hα : α^2=S) : α=0 := by
  by_contra hn
  have hh := mul_lt_mul_of_pos_right hp (sq_pos_of_ne_zero hn)
  linarith only [hb,hα,hh]

/-- X=|x|², Y=|y|², Z=x⋅y. First coordinates before division by A or B
are vectors x or y. The last coordinate has multiplier L, with 4tL²=1.
This identity is multiplied by 4t. -/
theorem chord (X Y Z t : ℝ) :
    let A:=1+t*X
    let B:=1+t*Y
    4*t*(B^2*X + A^2*Y - 2*A*B*Z) + ((1-t*X)*B - (1-t*Y)*A)^2
    = 4*t*A*B*(X+Y-2*Z) := by
  dsimp only
  ring

theorem sphere (X t : ℝ) :
    4*t*X+(1-t*X)^2 = (1+t*X)^2 := by ring

end SplitAlgebra
