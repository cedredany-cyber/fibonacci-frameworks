module

public import PinLift

@[expose] public section

noncomputable section
namespace FibAffine
open FibLift (dp)
variable {D I J V E A D' : Type} [Fintype D]
namespace System
variable (G : System D I J E)

def Indexed (edge : V → V → Prop) (f : V → I ⊕ J) :=
  ∀ u v, edge u v → (∃ i j, f u = .inr i ∧ f v = .inr j) ∨
    ∃ e, (f u = .inl (G.l e) ∧ f v = G.r e) ∨ (f v = .inl (G.l e) ∧ f u = G.r e)

theorem pinned_indexed [Fintype A] {edge : V → V → Prop} {y : V → R D}
    {x : I → R D} (f : V → I ⊕ J) (hc : G.Indexed edge f)
    (free : ∀ i, ∃ u, f u = .inl i) (pos : ∀ u, y u = both x G.a (f u)) (hr : Rigid edge y)
    (k : A → V) (hk : ∀ i, ∃ j, f (k i) = .inr j)
    (ha : AffineIndependent ℝ (y ∘ k)) (count : Fintype.card A = Fintype.card D) (j₀ : A) :
    G.Pinned x := by
  intro v hv
  let w := fun u => zeroAnchor v (f u)
  have hw (i j : V) (e : edge i j) : dp (y i - y j) (w i - w j) = 0 := by
    unfold w
    rw [pos,pos]
    rcases hc i j e with ⟨l,m,ei,ej⟩|⟨k,⟨ei,ej⟩|⟨ej,ei⟩⟩
    · simp [ei,ej,zeroAnchor]
    · rw [ei,ej]; exact hv k
    · rw [ei,ej,←neg_sub,←neg_sub (zeroAnchor v _) (zeroAnchor v _)]
      rw [←neg_one_smul ℝ,←neg_one_smul ℝ (zeroAnchor v _ - zeroAnchor v _),
        FibLift.dp_scale,FibLift.scale_dp]
      change -1 * (-1 * dp (x _ - _) (v _ - _)) = 0
      rw [hv]
      ring
  obtain ⟨T,b,ht,hb⟩ := hr w hw
  have hz (i : A) : T ((y ∘ k) i) + b = 0 := by
    obtain ⟨j,hj⟩ := hk i
    simpa [w,hj,zeroAnchor] using (hb (k i)).symm
  have ht' := skew_hyperplane _ ha count j₀ T b ht hz
  funext i
  obtain ⟨u,hu⟩ := free i
  have hh := hb u
  rw [ht'] at hh
  simpa only [w,hu,zeroAnchor,Sum.elim_inl,Pi.zero_apply] using hh
end System

theorem rigid_move [Fintype D'] {edge : V → V → Prop} {y : V → R D}
    (h : Rigid edge y) (L : R D ≃ₗ[ℝ] R D') (b : R D')
    (pres : ∀ x z, dp (L x) (L z) = dp x z) :
    Rigid edge (fun i => L (y i)+b) := by
  intro w hw
  let v := L.symm ∘ w
  have he (i : V) : L (v i) = w i := L.apply_symm_apply _
  have hv (i j : V) (e : edge i j) : dp (y i - y j) (v i - v j) = 0 := by
    rw [←pres,map_sub,map_sub,he,he]
    simpa only [add_sub_add_right_eq_sub] using hw i j e
  obtain ⟨T,a,ht,hb⟩ := h v hv
  let U := (L.toLinearMap.comp T).comp L.symm.toLinearMap
  have hu (z : R D) : U (L z) = L (T z) := by
    change L (T (L.symm (L z))) = _
    rw [L.symm_apply_apply]
  refine ⟨U,L a - U b,?_,?_⟩
  · intro i j
    obtain ⟨i,rfl⟩ := L.surjective i
    obtain ⟨j,rfl⟩ := L.surjective j
    rw [hu,hu,pres,pres]
    exact ht i j
  · intro i
    rw [map_add,hu,←he i,hb,map_add]
    abel
end FibAffine
