module

public import LiftTheorem
public import AffineModel

@[expose] public section

noncomputable section
namespace FibAffine
open FibLift (dp)
variable {D I J V E : Type} [Fintype D]

def Rigid (edge : V → V → Prop) (y : V → R D) :=
  ∀ w : V → R D, (∀ i j, edge i j → dp (y i - y j) (w i - w j) = 0) →
    ∃ (T : R D →ₗ[ℝ] R D) (b : R D),
      (∀ i j, dp (T i) j + dp (T j) i = 0) ∧ ∀ i, w i = T (y i) + b

theorem skew_hyperplane [Fintype J] (a : J → R D)
    (hi : AffineIndependent ℝ a) (count : Fintype.card J = Fintype.card D)
    (j₀ : J) (T : R D →ₗ[ℝ] R D) (b : R D)
    (ht : ∀ i j, dp (T i) j + dp (T j) i = 0)
    (hz : ∀ j, T (a j) + b = 0) : ∀ x, T x + b = 0 := by
  classical
  let J' := {j : J // j ≠ j₀}
  let v : J' → R D := fun j => a j - a j₀
  have iv : LinearIndependent ℝ v :=
    (affineIndependent_iff_linearIndependent_vsub ℝ a j₀).mp hi
  have hv (j : J') : T (v j) = 0 := by
    unfold v
    rw [map_sub]
    exact sub_eq_zero.mpr (add_right_cancel ((hz _).trans (hz _).symm))
  have hk : Submodule.span ℝ (Set.range v) ≤ T.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    exact hv j
  have hy : ∀ y, T y = 0 := by
    intro y
    by_contra hn
    have ns : y ∉ Submodule.span ℝ (Set.range v) := fun h => hn (hk h)
    have hcard : Fintype.card (Option J') = Module.finrank ℝ (R D) := by
      have hh : Fintype.card J' = Fintype.card J - 1 := by
        simp [J']

      have hp : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j₀⟩
      rw [Fintype.card_option,hh,Module.finrank_pi]
      omega
    let l : R D →ₗ[ℝ] ℝ := {
      toFun := fun x => dp (T y) x
      map_add' := FibLift.add_dp _
      map_smul' := fun c x => FibLift.scale_dp c _ x }
    have hs := (iv.option ns).span_eq_top_of_card_eq_finrank hcard
    have hl : (⊤ : Submodule ℝ (R D)) ≤ l.ker := by
      rw [←hs]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      cases j with
      | none =>
        change dp (T y) y = 0
        linarith only [ht y y]
      | some j =>
        change dp (T y) (v j) = 0
        simpa [hv j] using ht y (v j)
    exact hn (FibLift.dp_eq_zero (hl (show T y ∈ ⊤ from Submodule.mem_top)))
  intro x
  simpa only [hy] using hz j₀

namespace System
variable (G : System D I J E)
/-- Every unpinned bar is listed, in either orientation, in the affine system. -/
def Covers (edge : V → V → Prop) (f : I ⊕ J ≃ V) :=
  ∀ u v, edge u v → (∃ i j, u = f (.inr i) ∧ v = f (.inr j)) ∨
    ∃ e, (u = f (.inl (G.l e)) ∧ v = f (G.r e)) ∨ (v = f (.inl (G.l e)) ∧ u = f (G.r e))

theorem pinned_of_rigid [Fintype J] {edge : V → V → Prop} {y : V → R D}
    {x : I → R D} (f : I ⊕ J ≃ V) (hc : G.Covers edge f)
    (pos : ∀ i, y (f i) = both x G.a i) (hr : Rigid edge y)
    (ha : AffineIndependent ℝ G.a) (count : Fintype.card J = Fintype.card D) (j₀ : J) :
    G.Pinned x := by
  intro v hv
  let w := fun u => zeroAnchor v (f.symm u)
  have he (i : I ⊕ J) : w (f i) = zeroAnchor v i := by simp [w]
  have hw (i j : V) (e : edge i j) : dp (y i - y j) (w i - w j) = 0 := by
    rcases hc i j e with ⟨l,m,rfl,rfl⟩|⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · simp [he,zeroAnchor]
    · rw [pos,pos,he,he]; exact hv k
    · rw [pos,pos,he,he,←neg_sub,←neg_sub (zeroAnchor v _) (zeroAnchor v _)]
      rw [←neg_one_smul ℝ,←neg_one_smul ℝ (zeroAnchor v _ - zeroAnchor v _),
        FibLift.dp_scale,FibLift.scale_dp]
      change -1 * (-1 * dp (x _ - _) (v _ - _)) = 0
      rw [hv]
      ring
  obtain ⟨T,b,ht,hb⟩ := hr w hw
  have hz (j : J) : T (G.a j) + b = 0 := by
    have hh := hb (f (.inr j))
    rw [he,pos] at hh
    exact hh.symm
  have hk := skew_hyperplane _ ha count j₀ T b ht hz
  funext i
  have hh := hb (f (.inl i))
  rw [he,hk] at hh
  exact hh
end System
end FibAffine
