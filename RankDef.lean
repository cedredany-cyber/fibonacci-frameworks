module

public import AnchorKernel

@[expose] public section

noncomputable section
namespace FibAffine
open FibLift (dp)
variable {D W E : Type} [Fintype D]
def deriv (G : E → W × W) (y : W → R D) : (W → R D) →ₗ[ℝ] (E → ℝ) where
  toFun := fun v e => dp (y (G e).1 - y (G e).2) (v (G e).1 - v (G e).2)
  map_add' := by
    intro v w
    funext e
    simp only [Pi.add_apply,add_sub_add_comm,FibLift.add_dp]
  map_smul' := by
    intro c v
    funext e
    simp only [Pi.smul_apply,←smul_sub,FibLift.scale_dp,RingHom.id_apply,smul_eq_mul]
end FibAffine
