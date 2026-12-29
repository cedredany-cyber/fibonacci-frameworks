module

public import Normalize
public import SpatialKernel

@[expose] public section

noncomputable section
namespace Split3.Gauge
open FibTree Matrix
open FibLift (Three dp len Proper)

variable {I E : Type} {G : E → I × I} {A B C D T : I} {n : ℕ}

def space3 (p : X I) : I → X3 := to3 ∘ p

def signedMatrix (p : X I) (a i j k : I) : Matrix Three Three ℝ :=
  Matrix.of fun r c => (space3 p (![i,j,k] c) - space3 p a) r

theorem signed_det (p : X I) (a i j k : I) :
    (signedMatrix p a i j k).det =
      dot (cross (ray a i p) (ray a j p)) (ray a k p) := by
  rw [Matrix.det_fin_three]
  simp [signedMatrix,space3,to3,ray,dot,cross]
  ring

theorem direct_signature {p q : X I} (h : Proper (space3 p) (space3 q)) :
    signature p = signature q := by
  apply Prod.ext
  · funext i j
    have hh := (h.lengths j i).symm
    simp only [len,space3,Function.comp_apply,sub_dp3] at hh
    exact hh
  · funext a i j k
    obtain ⟨M,b,hd,_,hu⟩ := h
    have he (l : I) : M *ᵥ (space3 p l - space3 p a) = space3 q l - space3 q a := by
      rw [← hu l, ← hu a, add_sub_add_right_eq_sub, Matrix.mulVec_sub]
    have hm : M * signedMatrix p a i j k = signedMatrix q a i j k := by
      ext r c
      exact congrFun (he (![i,j,k] c)) r
    have hh := congrArg Matrix.det hm
    rw [Matrix.det_mul,hd,one_mul,signed_det,signed_det] at hh
    exact hh

theorem space3_len (p : X I) (a b : I) : len (space3 p a) (space3 p b) = oldLen p a b := by
  rw [len,space3,Function.comp_apply,Function.comp_apply,sub_dp3,oldSym]
  rfl

theorem Pack.spatialCoordinates {p : Branch n → X I} (h : Pack n G A B C D T p) :
    (∀ i, FibAffine.Rigid (link G) (space3 (p i))) ∧
    (∀ i j, Proper (space3 (p i)) (space3 (p j)) → i = j) ∧
    (∀ i, Function.Injective (space3 (p i))) ∧
    (∀ i j a b, link G a b →
      len (space3 (p i) a) (space3 (p i) b) = len (space3 (p j) a) (space3 (p j) b)) := by
  refine ⟨fun i => rigid_spatial (h.rig i), fun i j he => h.separate (direct_signature he),
    fun i => inj3.comp (h.inject i), ?_⟩
  rintro i j a b ⟨e,he⟩
  rw [space3_len, space3_len, oldLen, oldLen, ←he.sq, ←he.sq, h.shared i j]

end Split3.Gauge
