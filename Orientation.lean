module

public import SpatialLift
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

noncomputable section
namespace FibLift
open Matrix
variable {P I : Type} [DecidableEq P] [Fintype P]
abbrev D (P : Type) := Three ⊕ (Fin 1 ⊕ P)
def coords (z : A Three P) : D P → ℝ
  | .inl i => z.1 i
  | .inr (.inl _) => z.2.1
  | .inr (.inr i) => z.2.2 i
def north (L : ℝ) : A Three P := (0,L,0)
def columns (L : ℝ) (u : Three → A Three P) : D P → A Three P
  | .inl i => u i
  | .inr (.inl _) => north L
  | .inr (.inr i) => pole i
def bracket (L : ℝ) (u : Three → A Three P) :=
  Matrix.of (fun i j => coords (columns L u j) i)

theorem bracket_det (L : ℝ) (u : Three → A Three P) :
    (bracket L u).det = det3 (u 0).1 (u 1).1 (u 2).1 * L := by
  let X : Matrix Three Three ℝ := Matrix.of (fun i j => (u j).1 i)
  let Y : Matrix (Fin 1 ⊕ P) Three ℝ := Matrix.of (fun i j => coords (u j) (.inr i))
  let Z : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ => L)
  let W : Matrix (Fin 1 ⊕ P) (Fin 1 ⊕ P) ℝ :=
    fromBlocks Z 0 0 (1 : Matrix P P ℝ)
  have he : bracket L u = fromBlocks X 0 Y W := by
    ext i j
    cases i <;> cases j
    · rfl
    · rename_i i j; cases j <;> rfl
    · rfl
    · rename_i i j
      cases i <;> cases j
      · rfl
      · rfl
      · rfl
      · simp [bracket,columns,coords,pole,std,W,Matrix.one_apply,eq_comm]
  rw [he,det_fromBlocks_zero₁₂]
  unfold W
  rw [det_fromBlocks_zero₁₂,det_fin_one,det_one,mul_one,det_fin_three]
  simp only [X,Z,of_apply,det3]
  ring

/-- The extra pole at zero forces a translation term to vanish.
    We require the matrix of the residual motion to have determinant one
    and preserve all indicated inner products, allowing even arbitrary
    linear maps meeting only these conditions. -/
def Direct (Y Z : I ⊕ P → A Three P) : Prop :=
  (∀ i j, ap (Y i) (Y j) = ap (Z i) (Z j)) ∧
  ∃ M : Matrix (D P) (D P) ℝ, M.det = 1 ∧ ∀ i, M *ᵥ coords (Y i) = coords (Z i)
omit [Fintype P] [DecidableEq P] in
theorem phi_origin (t L : ℝ) : (phi t L (0 : V Three) : A Three P) = north L := by
  simp [phi,na,north,den]
  ring

theorem direct_same {t L : ℝ} (H : Sphere t L) {x y : I → V Three} {a : Three → I}
    (tx : Tri (x ∘ a)) (ty : Tri (y ∘ a))
    (h : Direct (pos t L x : I ⊕ P → A Three P) (pos t L y)) :
    Same a (pos t L x : I ⊕ P → A Three P) (pos t L y) := by
  obtain ⟨hg,M,hM,he⟩ := h
  refine ⟨fun i j => hg (.inl i) (.inl j),?_⟩
  intro i
  let ix : Three → I := fun j => if j=0 then a 1 else if j=1 then a 2 else i
  let U := fun j => (phi t L (x (ix j)) : A Three P)
  let W := fun j => (phi t L (y (ix j)) : A Three P)
  have hf (j : D P) : M *ᵥ coords (columns L U j) = coords (columns L W j) := by
    cases j with
    | inl j => exact he (.inl (ix j))
    | inr j =>
      cases j with
      | inr j => exact he (.inr j)
      | inl _ =>
        have h0 := he (.inl (a 0))
        change M *ᵥ coords (phi t L (x (a 0))) = coords (phi t L (y (a 0))) at h0
        rw [show x (a 0) = 0 from tx.1,show y (a 0) = 0 from ty.1,phi_origin] at h0
        exact h0
  have ha : M * bracket L U = bracket L W := by
    ext r c
    exact congrFun (hf c) r
  have hb := congrArg Matrix.det ha
  rw [Matrix.det_mul,hM,one_mul,bracket_det,bracket_det] at hb
  exact mul_right_cancel₀ H.hL.ne' hb

end FibLift
