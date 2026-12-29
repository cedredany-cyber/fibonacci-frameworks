module

public import FullRank

@[expose] public section

noncomputable section
namespace FibAffine
open Matrix
open FibLift (dp)
variable {D W E J : Type} [Fintype D]

theorem wedge_skew (u : Upper D → ℝ) : (wedge u)ᵀ = -wedge u := by
  ext i j
  rcases lt_trichotomy (index i) (index j) with h|h|h
  · simp [wedge,h,not_lt_of_ge h.le]
  · have eq := (Fintype.equivFin D).injective h
    subst j
    simp [wedge]
  · simp [wedge,h,not_lt_of_ge h.le]

theorem wedge_linear (u : Upper D → ℝ) (i j : R D) :
    dp ((wedge u).mulVecLin i) j + dp ((wedge u).mulVecLin j) i = 0 := by
  change ((wedge u) *ᵥ i) ⬝ᵥ j + ((wedge u) *ᵥ j) ⬝ᵥ i = 0
  rw [dotProduct_comm _ i,dotProduct_mulVec,←mulVec_transpose,wedge_skew,
    neg_mulVec,neg_dotProduct,add_neg_cancel]

theorem motion_injective [Fintype J] {y : W → R D}
    (a : J → W) (ha : AffineIndependent ℝ (y ∘ a))
    (card : Fintype.card J = Fintype.card D) (j₀ : J) :
    Function.Injective (motion y) := by
  classical
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  rintro ⟨u,b⟩ h
  have ht := skew_hyperplane _ ha card j₀ (wedge u).mulVecLin b
    (wedge_linear u) (fun j => congrFun h (a j))
  have hb : b = 0 := by simpa using ht 0
  refine Prod.ext ?_ hb
  funext k
  obtain ⟨⟨i,j⟩,hij⟩ := k
  change index i < index j at hij
  have hc := ht (Pi.single j 1)
  rw [hb,add_zero,Matrix.mulVecLin_apply,Matrix.mulVec_single_one] at hc
  change u ⟨(i,j),hij⟩ = 0
  simpa only [col_apply,wedge,of_apply,dite_eq_left hij,Pi.zero_apply] using congrFun hc i

theorem motion_sub (G : E → W × W) (y : W → R D) :
    (motion y).range ≤ (deriv G y).ker := by
  rintro v ⟨⟨u,b⟩,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext e
  let i := (G e).1
  let j := (G e).2
  change dp (y i-y j) (wedge u *ᵥ y i + b - (wedge u *ᵥ y j+b)) = 0
  rw [add_sub_add_right_eq_sub,←mulVec_sub,FibLift.dp_swap]
  have hs := wedge_linear u (y i-y j) (y i-y j)
  rw [Matrix.mulVecLin_apply] at hs
  linarith only [hs]

theorem rigid_rank [Fintype W] [Fintype E] [Fintype J] {G : E → W × W}
    {edge : W → W → Prop} {y : W → R D}
    (link : ∀ e, edge (G e).1 (G e).2)
    (sur : Function.Surjective (deriv G y))
    (cnt : 2*Fintype.card E + Fintype.card D*(Fintype.card D+1) =
       2*(Fintype.card D*Fintype.card W))
    (a : J → W) (ha : AffineIndependent ℝ (y ∘ a))
    (card : Fintype.card J = Fintype.card D) (j₀ : J) :
    Rigid edge y := by
  have eq : (motion y).range = (deriv G y).ker := by
    refine Submodule.eq_of_le_of_finrank_le (motion_sub G y) ?_
    rw [LinearMap.finrank_range_of_inj (motion_injective a ha card j₀)]
    have rk := (deriv G y).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top] at rk
    have lo := upper_count D
    simp only [R,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
      Finset.sum_const,Finset.card_univ,smul_eq_mul] at rk ⊢
    nlinarith
  intro v hv
  have h : v ∈ (deriv G y).ker := LinearMap.mem_ker.mpr
    (funext fun e => hv _ _ (link e))
  rw [←eq] at h
  obtain ⟨⟨u,b⟩,hu⟩ := h
  exact ⟨(wedge u).mulVecLin,b,wedge_linear u,fun i => (congrFun hu i).symm⟩

end FibAffine
