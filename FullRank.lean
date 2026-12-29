module

public import RankDef

@[expose] public section

noncomputable section
namespace FibAffine
open Matrix
open FibLift (dp)
variable {D W E : Type} [Fintype D]
abbrev index (i : D) := Fintype.equivFin D i
abbrev Upper (D : Type) [Fintype D] := {ij : D × D // index ij.1 < index ij.2}

def entries (D : Type) [Fintype D] : D ⊕ Upper D ⊕ Upper D → D × D
  | .inl i => (i,i)
  | .inr (.inl e) => e.val
  | .inr (.inr e) => e.val.swap

theorem upper_count (D : Type) [Fintype D] :
    Fintype.card D + (Fintype.card (Upper D) + Fintype.card (Upper D)) =
      Fintype.card D * Fintype.card D := by
  let back := fun t : D × D =>
    if h : index t.1 < index t.2 then Sum.inr (Sum.inl (⟨t,h⟩ : Upper D))
    else if h : index t.2 < index t.1 then Sum.inr (Sum.inr (⟨t.swap,h⟩ : Upper D))
    else Sum.inl t.1
  have inv : Function.LeftInverse back (entries D) := by
    rintro (i|(⟨⟨i,j⟩,h⟩|⟨⟨i,j⟩,h⟩))
    · simp [back,entries]
    · change index i < index j at h
      simp [back,entries,h]
    · change index i < index j at h
      simp [back,entries,h,not_lt_of_ge h.le]
  have rev : Function.RightInverse back (entries D) := by
    rintro ⟨i,j⟩
    rcases lt_trichotomy (index i) (index j) with h|h|h
    · simp [back,h,entries]
    · have eq := (Fintype.equivFin D).injective h
      subst j
      simp [back,entries]
    · simp [back,h,entries,not_lt_of_ge h.le]
  simpa only [Fintype.card_sum,Fintype.card_prod] using Fintype.card_congr
    (show (D ⊕ Upper D ⊕ Upper D) ≃ D × D from ⟨entries D,back,inv,rev⟩)

def wedge (a : Upper D → ℝ) : Matrix D D ℝ := Matrix.of fun i j =>
    if h : index i < index j then a ⟨(i,j),h⟩
    else if h : index j < index i then -a ⟨(j,i),h⟩ else 0

def motion (y : W → R D) : ((Upper D → ℝ) × R D) →ₗ[ℝ] (W → R D) where
  toFun := fun a i => wedge a.1 *ᵥ y i + a.2
  map_add' := by
    intro a b
    have eq : wedge (a.1+b.1) = wedge a.1 + wedge b.1 := by
      ext i j; simp only [wedge,of_apply,Pi.add_apply,Matrix.add_apply];split <;> try rfl
      split <;> ring
    funext i
    simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add,eq,add_mulVec,add_add_add_comm]
  map_smul' := by
    intro c a
    have eq : wedge (c • a.1) = c • wedge a.1 := by
      ext i j; simp only [wedge,of_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
      split <;> try rfl
      split <;> ring
    funext i
    simp only [Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,eq,smul_mulVec,smul_add,RingHom.id_apply]

theorem skew_wedge [DecidableEq D] {T : R D →ₗ[ℝ] R D}
    (ht : ∀ i j, dp (T i) j + dp (T j) i = 0) : ∃ a, wedge a = LinearMap.toMatrix' T := by
  let M := LinearMap.toMatrix' T
  have hs (i j : D) : M i j + M j i = 0 := by
    have e := ht (Pi.single j 1) (Pi.single i 1)
    change T _ ⬝ᵥ Pi.single i 1 + T _ ⬝ᵥ Pi.single j 1 = 0 at e
    simpa only [dotProduct_single,mul_one,M,LinearMap.toMatrix'_apply] using e
  refine ⟨fun u => M u.val.1 u.val.2,?_⟩
  ext i j
  change wedge _ i j = M i j
  rw [wedge,of_apply]
  split
  · rfl
  · split
    · change -M j i = M i j
      linarith only [hs i j]
    · rename_i h k
      have eq := (Fintype.equivFin D).injective (le_antisymm (not_lt.mp k) (not_lt.mp h))
      subst j
      linarith only [hs i i]

theorem full_rank [Fintype W] [Fintype E] {G : E → W × W}
    {y : W → R D} {edge : W → W → Prop}
    (cov : ∀ i j, edge i j → ∃ e, G e = (i,j) ∨ G e = (j,i))
    (h : Rigid edge y)
    (cnt : 2*Fintype.card E + Fintype.card D*(Fintype.card D+1) =
       2*(Fintype.card D*Fintype.card W)) :
    Function.Surjective (deriv G y) := by
  classical
  have sub : (deriv G y).ker ≤ (motion y).range := by
    intro v hv
    have he (e) : dp (y (G e).1 - y (G e).2) (v (G e).1 - v (G e).2) = 0 := congrFun hv e
    have hh (i j) (hd : edge i j) : dp (y i-y j) (v i-v j) = 0 := by
      obtain ⟨e,heq|heq⟩ := cov i j hd
      · simpa only [heq] using he e
      · rw [←neg_sub (y j), ←neg_sub (v j),←neg_one_smul ℝ,←neg_one_smul ℝ (v j-v i),FibLift.dp_scale,FibLift.scale_dp]
        simpa only [heq, neg_one_mul,neg_neg] using he e
    obtain ⟨T,b,ht,hb⟩ := h v hh
    obtain ⟨a,ha⟩ := skew_wedge ht
    refine ⟨(a,b),?_⟩
    funext i
    change wedge a *ᵥ y i+b = v i
    rw [ha,LinearMap.toMatrix'_mulVec,hb]
  have dim := (Submodule.finrank_mono sub).trans (motion y).finrank_range_le
  have rk := (deriv G y).finrank_range_add_finrank_ker
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have le := (deriv G y).range.finrank_le
  have lo := upper_count D
  simp only [R,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
    Finset.sum_const,Finset.card_univ,smul_eq_mul] at dim rk le ⊢
  nlinarith
end FibAffine
