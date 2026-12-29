module

public import AnchorKernel

@[expose] public section

noncomputable section
namespace FibLift
variable {P I J E W : Type}
def flatten (P : Type) : A Three P ≃ₗ[ℝ] V (D P) where
  toFun := coords
  invFun v := (fun i => v (.inl i),v (.inr (.inl 0)),fun i => v (.inr (.inr i)))
  left_inv := fun _ => rfl
  right_inv := by
    intro x
    funext j
    cases j with
    | inl i => rfl
    | inr j =>
      cases j with
      | inr i => rfl
      | inl i => fin_cases i; rfl
  map_add' := by
    intro x y
    funext j
    cases j with
    | inl i => rfl
    | inr j => cases j <;>rfl
  map_smul' := by
    intro c x
    funext j
    cases j with
    | inl i => rfl
    | inr j => cases j <;>rfl

variable [Fintype P]
theorem flatten_ap (x y : A Three P) : dp (flatten P x) (flatten P y) = ap x y :=
  coords_ap x y

theorem rigid_flatten {edge : W → W → Prop} {y : W → A Three P}
    (h : velocity edge y) : FibAffine.Rigid edge (flatten P ∘ y) := by
  intro w hw
  let L := flatten P
  let v := L.symm ∘ w
  have he (i : W) : L (v i) = w i := L.apply_symm_apply _
  have hv (i j : W) (e : edge i j) : ap (y i - y j) (v i - v j) = 0 := by
    rw [←flatten_ap,map_sub,map_sub,show flatten P = L by rfl,he,he]
    exact hw i j e
  obtain ⟨T,b,ht,hb⟩ := h v hv
  let U := (L.toLinearMap.comp T).comp L.symm.toLinearMap
  have hu (z : A Three P) : U (L z) = L (T z) := by
    change L (T (L.symm (L z))) = _
    rw [L.symm_apply_apply]
  refine ⟨U,L b,?_,?_⟩
  · intro i j
    obtain ⟨i,rfl⟩ := L.surjective i
    obtain ⟨j,rfl⟩ := L.surjective j
    rw [hu,hu]
    unfold L
    rw [flatten_ap,flatten_ap]
    exact ht i j
  · intro i
    change w i = U (L (y i)) + L b
    rw [hu,←map_add,←hb,he]

theorem pinned_of_velocity [Fintype J] (G : FibAffine.System (D P) I J E)
    {edge : W → W → Prop} {y : W → A Three P}
    {x : I → FibAffine.R (D P)} (f : I ⊕ J ≃ W) (hc : G.Covers edge f)
    (pos : ∀ i, coords (y (f i)) = FibAffine.both x G.a i) (hr : velocity edge y)
    (ha : AffineIndependent ℝ G.a) (count : Fintype.card J = Fintype.card (D P)) (j₀ : J) :
    G.Pinned x :=
  G.pinned_of_rigid f hc pos (rigid_flatten hr) ha count j₀

end FibLift
