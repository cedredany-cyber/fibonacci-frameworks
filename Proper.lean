module

public import Sphere
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
Direct placement of at most d labelled anchors, without an
affine-independence hypothesis. All inner products are FibLift.dp.
-/
noncomputable section
namespace FibLift
open Matrix
variable {D J : Type} [Fintype D] [DecidableEq D]

def house (n : V D) : Matrix D D ℝ :=
  1 + replicateCol Unit ((-2 / dp n n) • n) * replicateRow Unit n

theorem house_apply (n x : V D) :
    house n *ᵥ x = x + ((-2 / dp n n) * dp n x) • n := by
  rw [house, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  funext i
  simp only [mulVec, dotProduct, Fintype.sum_unique, dp, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, replicateCol_apply, replicateRow_apply]
  ring

theorem house_det (n : V D) (hn : n ≠ 0) : (house n).det = -1 := by
  have hp : dp n n ≠ 0 := fun h => hn (dp_eq_zero h)
  rw [house, Matrix.det_one_add_replicateCol_mul_replicateRow]
  change 1 + dp n ((-2 / dp n n) • n) = _
  rw [scale_dp]
  field_simp
  ring

theorem house_iso (n : V D) (hn : n ≠ 0) (v w : V D) :
    dp (house n *ᵥ v) (house n *ᵥ w) = dp v w := by
  have hp : dp n n ≠ 0 := fun h => hn (dp_eq_zero h)
  rw [house_apply, house_apply, dp_add, dp_scale, add_dp, add_dp, scale_dp, scale_dp,
      dp_swap v n]
  field_simp
  ring

theorem house_fixed (n x : V D) (h : dp n x = 0) : house n *ᵥ x = x := by
  rw [house_apply,h,mul_zero,zero_smul,add_zero]

theorem house_align (x y : V D) (he : dp x x = dp y y) (hne : x ≠ y) :
    house (x-y) *ᵥ x = y := by
  have hp : dp (x-y) (x-y) ≠ 0 :=
    fun h => hne (sub_eq_zero.mp (dp_eq_zero h))
  have hs : (-2 / dp (x-y) (x-y)) * dp (x-y) x = -1 := by
    field_simp
    rw [dp_sub, dp_sub, sub_dp, sub_dp, dp_swap y x]
    linarith
  rw [house_apply, hs, neg_one_smul]
  funext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  ring

def GramFit (x y : J → V D) := ∀ i j, dp (x i) (x j) = dp (y i) (y j)

theorem gram_list (x y : J → V D) (h : GramFit x y) (L : List J) :
    ∃ M : Matrix D D ℝ, (M.det = 1 ∨ M.det = -1) ∧
      (∀ v w, dp (M *ᵥ v) (M *ᵥ w) = dp v w) ∧
      ∀ j ∈ L, M *ᵥ x j = y j := by
  induction L with
  | nil => exact ⟨1, Or.inl Matrix.det_one, by simp, by simp⟩
  | cons i l ih =>
    obtain ⟨M,hd,hi,hm⟩ := ih
    by_cases he : M *ᵥ x i = y i
    · refine ⟨M,hd,hi,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact he
      · exact hm j hj
    let n := M *ᵥ x i - y i
    have hn : n ≠ 0 := sub_ne_zero.mpr he
    refine ⟨house n * M, ?_, ?_, ?_⟩
    · rw [Matrix.det_mul,house_det n hn]
      rcases hd with hd|hd <;> simp [hd]
    · intro v w
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, house_iso n hn, hi]
    · intro j hj
      rw [← Matrix.mulVec_mulVec]
      rcases List.mem_cons.mp hj with rfl|hj
      · exact house_align _ _ ((hi _ _).trans (h _ _)) he
      · rw [hm j hj]
        apply house_fixed
        unfold n
        rw [dp_sub, ← hm j hj, hi, hm j hj, h, sub_self]


variable [Fintype J]

omit [DecidableEq D] in
theorem orthogonal_to_anchors (y : J → V D) (o : J)
    (hc : Fintype.card J ≤ Fintype.card D) :
    ∃ n : V D, n ≠ 0 ∧ ∀ j, dp n (y j - y o) = 0 := by
  classical
  let L := (Finset.univ : Finset J).erase o
  have hs : L.card < Fintype.card D := by
    have hh : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨o⟩
    rw [show L.card = Fintype.card J - 1 by simp [L]]
    omega
  let F (i : L) : V D →ₗ[ℝ] ℝ :=
    { toFun := fun n => dp n (y i.val - y o)
      map_add' := fun x z => dp_add x z _
      map_smul' := fun a x => dp_scale a x _ }
  let A : V D →ₗ[ℝ] (↥L → ℝ) := LinearMap.pi F
  have ha : LinearMap.ker A ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    change Module.finrank ℝ (↥L → ℝ) < Module.finrank ℝ (D → ℝ)
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe]
    exact hs
  obtain ⟨n,hn,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
  refine ⟨n,hne,?_⟩
  intro j
  by_cases hj : j = o
  · rw [hj,sub_self,dp_zero]
  · have hm : j ∈ L := by simp [L,hj]
    exact congrFun (LinearMap.mem_ker.mp hn) (⟨j,hm⟩ : L)

omit [DecidableEq D] [Fintype J] in
theorem based_gram (x y : J → V D) (o : J)
    (he : ∀ i j, len (x i) (x j) = len (y i) (y j)) :
    GramFit (fun j => x j - x o) (fun j => y j - y o) := by
  intro i j
  have pol (a b c : V D) :
      2 * dp (a-c) (b-c) = len a c + len b c - len a b := by
    simp only [len, dp_sub, sub_dp]
    rw [dp_swap c b,dp_swap c a,dp_swap b a]
    ring
  have H := pol (x i) (x j) (x o)
  rw [he,he,he,← pol] at H
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) H

variable [Nonempty J]

theorem proper_anchors_le (x y : J → V D) (hc : Fintype.card J ≤ Fintype.card D)
    (he : ∀ i j, len (x i) (x j) = len (y i) (y j)) :
    ∃ (M : Matrix D D ℝ) (b : V D), M.det = 1 ∧
      (∀ v w, dp (M *ᵥ v) (M *ᵥ w) = dp v w) ∧ ∀ j, M *ᵥ x j + b = y j := by
  let o : J := Classical.arbitrary J
  obtain ⟨M,hd,hi,hm⟩ := gram_list _ _ (based_gram x y o he) (Finset.univ : Finset J).toList
  have hall (j : J) : M *ᵥ (x j - x o) = y j - y o := hm j (by simp)
  have orient : ∃ U : Matrix D D ℝ, U.det = 1 ∧
      (∀ v w, dp (U *ᵥ v) (U *ᵥ w) = dp v w) ∧
      ∀ j, U *ᵥ (x j - x o) = y j - y o := by
    rcases hd with hd|hd
    · exact ⟨M,hd,hi,hall⟩
    obtain ⟨n,hn,h⟩ := orthogonal_to_anchors y o hc
    refine ⟨house n * M, ?_, ?_, ?_⟩
    · rw [Matrix.det_mul, house_det n hn,hd]
      ring
    · intro v w
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, house_iso n hn,hi]
    · intro j
      rw [← Matrix.mulVec_mulVec, hall,house_fixed n _ (h j)]
  obtain ⟨U,hu,hv,ht⟩ := orient
  refine ⟨U,y o - U *ᵥ x o,hu,hv,?_⟩
  intro j
  have hh := ht j
  rw [Matrix.mulVec_sub] at hh
  rw [show U *ᵥ x j + (y o - U *ᵥ x o) = U *ᵥ x j - U *ᵥ x o + y o from by
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (y o)], hh, sub_add_cancel]

theorem proper_anchors (x y : J → V D) (hc : Fintype.card J = Fintype.card D)
    (he : ∀ i j, len (x i) (x j) = len (y i) (y j)) :
    ∃ (M : Matrix D D ℝ) (b : V D), M.det = 1 ∧
      (∀ v w, dp (M *ᵥ v) (M *ᵥ w) = dp v w) ∧ ∀ j, M *ᵥ x j + b = y j :=
  proper_anchors_le x y hc.le he

end FibLift
