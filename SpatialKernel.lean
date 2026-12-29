module

public import PackChart
public import PinIndex

@[expose] public section

noncomputable section
namespace Split3.Gauge
open FibLift (dp Three)
variable {I E : Type} {G : E → I × I}

def crossLinear (a : V) : X3 →ₗ[ℝ] X3 where
  toFun := fun x => to3 (cross a (from3 x))
  map_add' := by
    intro x y
    funext j
    fin_cases j <;> simp [cross,to3,from3] <;>ring
  map_smul' := by
    intro c x
    funext j
    fin_cases j <;> simp [cross,to3,from3] <;>ring
theorem crossSkew (a : V) (x y : X3) :
    dp (crossLinear a x) y + dp (crossLinear a y) x = 0 := by
  change dp (to3 (cross a (from3 x))) y + dp (to3 (cross a (from3 y))) x = 0
  simp [dp,Fin.sum_univ_three,cross,to3,from3]
  ring

theorem rigid_spatial {p : X I} {A : I} (h : Rigid G p A) :
    FibAffine.Rigid (link G) (to3 ∘ p) := by
  intro w hw
  let v := from3 ∘ w
  have he (i : I) : to3 (v i) = w i := to_from _
  have hv (e : E) : dot (edge G e p) (edge G e v) = 0 := by
    rw [edge,edge,←sub_dp3,he,he]
    exact hw _ _ ⟨e,Or.inl rfl⟩
  obtain ⟨a,ha⟩ := h v hv
  refine ⟨crossLinear a,w A-crossLinear a (to3 (p A)),crossSkew a,?_⟩
  intro i
  have hk : w i - w A = crossLinear a (to3 (p i) - to3 (p A)) := by
    have hu := ha i
    unfold ray at hu
    change w i - w A = to3 (cross a (p i - p A))
    rw [←hu,←he i,←he A]
    funext j
    fin_cases j <;>rfl
  change w i = crossLinear a (to3 (p i)) + _
  rw [map_sub] at hk
  rw [sub_eq_iff_eq_add.mp hk]
  abel
end Split3.Gauge

namespace FibAffine
variable {V W D : Type} [Fintype D]
theorem rigid_relabel {adj : V → V → Prop} {edge : W → W → Prop} {y : V → R D}
    (h : Rigid adj y) (f : W ≃ V) (he : ∀ i j, adj (f i) (f j) → edge i j) :
    Rigid edge (y ∘ f) := by
  intro v hv
  have hh (i j : V) (e : adj i j) : FibLift.dp (y i-y j) (v (f.symm i)-v (f.symm j)) = 0 := by
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
      hv (f.symm i) (f.symm j) (he _ _ (by simpa only [Equiv.apply_symm_apply] using e))
  obtain ⟨T,b,ht,hb⟩ := h (v ∘ f.symm) hh
  refine ⟨T,b,ht,fun i => ?_⟩
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hb (f i)
end FibAffine
