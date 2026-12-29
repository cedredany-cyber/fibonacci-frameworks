module

public import BridgeLift
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
namespace FibLift
open Filter Set Finset
open scoped Topology ContDiff
abbrev Three := Fin 3
variable {I B C P N : Type}
def Tri (x : Three → V Three) :=
  x 0 = 0 ∧ x 1 1 = 0 ∧ x 1 2 = 0 ∧ x 2 2 = 0
def Plus (x : Three → V Three) := 0 < x 1 0 ∧ 0 < x 2 1

/-- Dual frame for the standard triangular slice. -/
theorem triangular (x : Three → V Three) (ht : Tri x) (hp : Plus x) :
    ∃ f o, Recip x f o := by
  let a := x 1 0
  let b := x 2 0
  let c := x 2 1
  let f : Three → V Three := fun i j =>
    if i = 1 then (if j=0 then a⁻¹ else if j=1 then -b/(a*c) else 0)
    else if i=2 ∧ j=1 then c⁻¹ else 0
  obtain ⟨h0,h1,_,_⟩ := ht
  have ha := hp.1.ne'
  have hc := hp.2.ne'
  refine ⟨f,0,h0,?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [f,a,b,c,dp,Fin.sum_univ_three,h0,h1,ha,hc]
  field_simp
  ring

def det3 (u v w : V Three) :=
  u 0*(v 1*w 2-v 2*w 1) - u 1*(v 0*w 2-v 2*w 0) + u 2*(v 0*w 1-v 1*w 0)

def same3 (x y : I → V Three) (a : Three → I) :=
 (∀ i j, dp (x i) (x j) = dp (y i) (y j)) ∧
 (∀ i, det3 (x (a 1)) (x (a 2)) (x i) = det3 (y (a 1)) (y (a 2)) (y i))

theorem same3_eq {x y : I → V Three} {a : Three → I}
    (tx : Tri (x ∘ a)) (ty : Tri (y ∘ a)) (px : Plus (x ∘ a)) (py : Plus (y ∘ a))
    (h : same3 x y a) : x = y := by
  unfold Tri at tx ty
  unfold Plus at px py
  simp only [Function.comp_apply] at tx ty px py
  have h0 : x (a 1) 0 = y (a 1) 0 := by
    have hh := h.1 (a 1) (a 1)
    simp [dp,Fin.sum_univ_three,tx.2.1,ty.2.1,tx.2.2.1,ty.2.2.1] at hh
    apply mul_right_cancel₀ (add_pos px.1 py.1).ne'
    linear_combination hh
  have hx (i : I) : x i 0 = y i 0 := by
    have hh := h.1 (a 1) i
    simp [dp,Fin.sum_univ_three,tx.2.1,ty.2.1,tx.2.2.1,ty.2.2.1,h0] at hh
    exact hh.resolve_right py.1.ne'
  have h1 : x (a 2) 1 = y (a 2) 1 := by
    have hh := h.1 (a 2) (a 2)
    simp [dp,Fin.sum_univ_three,tx.2.2.2,ty.2.2.2,hx] at hh
    apply mul_right_cancel₀ (add_pos px.2 py.2).ne'
    linear_combination hh
  have hy (i : I) : x i 1 = y i 1 := by
    have hh := h.1 (a 2) i
    simp [dp,Fin.sum_univ_three,tx.2.2.2,ty.2.2.2,hx,h1] at hh
    exact hh.resolve_right py.2.ne'
  have hz (i : I) : x i 2 = y i 2 := by
    have hh := h.2 i
    simp [det3,tx.2.1,ty.2.1,tx.2.2.1,ty.2.2.1,tx.2.2.2,ty.2.2.2,h0,h1] at hh
    exact (hh.resolve_right py.1.ne').resolve_right py.2.ne'
  funext i j
  fin_cases j
  · exact hx i
  · exact hy i
  · exact hz i

def horizontal (t L : ℝ) (x : I → V Three) (P : Type) (i : I) :=
  (phi t L (x i) : A Three P).1

theorem tri_horiz {t L : ℝ} (H : Sphere t L) (x : I → V Three) (a : Three → I) (P : Type)
    (ht : Tri (x ∘ a)) (hp : Plus (x ∘ a)) :
    Tri (horizontal t L x P ∘ a) ∧ Plus (horizontal t L x P ∘ a) := by
  unfold Tri at ht
  unfold Plus at hp
  simp only [Function.comp_apply] at ht hp
  constructor
  · unfold Tri
    simp [horizontal,phi,na,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2]
  · unfold Plus
    exact ⟨mul_pos (inv_pos.mpr (den_pos H _)) hp.1,mul_pos (inv_pos.mpr (den_pos H _)) hp.2⟩
end FibLift
