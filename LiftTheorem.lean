module

public import FullLift

@[expose] public section

noncomputable section
namespace FibLift
open Matrix Filter Set Finset
open scoped Topology ContDiff
variable {I B C P N : Type} [Fintype P]
theorem coords_ap (x y : A Three P) : dp (coords x) (coords y) = ap x y := by
  simp only [dp,ap,Fintype.sum_sum_type,Fintype.sum_unique,coords]
  ring

theorem coords_zero (P : Type) : coords (0 : A Three P) = 0 := by
  funext i
  cases i with
  | inl i => rfl
  | inr i => cases i <;>rfl

variable [DecidableEq P]
def Congruent (Y Z : Vert I P → A Three P) :=
  ∃ (M : Matrix (D P) (D P) ℝ) (b : V (D P)), M.det = 1 ∧
   (∀ x y, dp (M *ᵥ x) (M *ᵥ y) = dp x y) ∧
   (∀ i, M *ᵥ coords (Y i) + b = coords (Z i))

theorem direct_of_motion {Y Z : I ⊕ P → A Three P} (h : Congruent (full Y) (full Z)) :
    Direct Y Z := by
  obtain ⟨M,b,hd,hm,hy⟩ := h
  have hb : b = 0 := by simpa [full,coords_zero] using hy none
  have hh (i : I ⊕ P) : M *ᵥ coords (Y i) = coords (Z i) := by
    simpa only [full,hb,add_zero] using hy (some i)
  refine ⟨?_,M,hd,hh⟩
  intro i j
  have he := hm (coords (Y i)) (coords (Y j))
  rw [hh,hh,coords_ap,coords_ap] at he
  exact he.symm

namespace Data
variable [Fintype I] [Fintype B] [Fintype C] [Finite N]
variable (G : Data Three I Three B C)

theorem poles (sq : Square (K:=Three) (I:=I) (B:=B) (C:=C))
    (clique : ∀ i j, i ≠ j → G.E (G.a i) (G.a j))
    (gauge : ∀ y, G.Framed y → Tri (y ∘ G.a))
    (x : N → I → V Three) (hx : Function.Injective x) (hb : ∀ n, G.Base (x n))
    (hi : ∀ n, Function.Injective (x n)) (hp : ∀ n, Plus (x n ∘ G.a)) :
    ∃ b : N → ℝ → I → V Three, (∀ n, b n 0 = x n) ∧ (∀ n, ContDiffAt ℝ 1 (b n) 0) ∧
    ∀ᶠ L : ℝ in atTop, 0 < L ∧
      ∀ (P : Type) [Fintype P] [DecidableEq P],
      let t := (4*L^2)⁻¹
      let Y := fun n => full (pos t L (b n t) : I ⊕ P → A Three P)
      (∀ n, Exact G.E G.s L (Y n)) ∧ (∀ n m, Congruent (Y n) (Y m) → n = m) := by
  let U := {y : I → V Three | Plus (y ∘ G.a)}
  have ho : IsOpen U := by
    let s (i k : Three) := {y : I → V Three | 0 < y (G.a i) k}
    have hs (i k : Three) : IsOpen (s i k) :=
      isOpen_lt continuous_const ((continuous_apply k).comp (continuous_apply (G.a i)))
    exact (hs 1 0).inter (hs 2 1)
  have fr : ∀ y ∈ U, G.Framed y → ∃ f o, Recip (y ∘ G.a) f o :=
    fun y hy hf => triangular _ (gauge y hf) hy
  obtain ⟨b,hb0,hc,he⟩ := G.transfer sq clique x hx hb hi U ho hp fr
  have ht : Tendsto (fun L : ℝ => (4*L^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (α:=ℝ) (n:=2) (by decide)).const_mul_atTop (by norm_num : (0:ℝ)<4))
  refine ⟨b,hb0,hc,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually he] with L hL heL
  have h4 : 0 < 4*L^2 := mul_pos (by norm_num) (sq_pos_of_pos hL)
  have H : Sphere (4*L^2)⁻¹ L := by
    refine ⟨inv_pos.mpr h4,hL,?_⟩
    field_simp
  refine ⟨hL,?_⟩
  intro P _ _
  obtain ⟨hin,hc'⟩ := heL L H P
  refine ⟨fun n => exact_full G _ _ _ (hc' n).2.2,?_⟩
  intro n m hnm
  have hh := distinguish H (gauge _ (hc' n).1) (gauge _ (hc' m).1)
    (hc' n).2.1 (hc' m).2.1
    (direct_same H (gauge _ (hc' n).1) (gauge _ (hc' m).1) (direct_of_motion hnm))
  apply hin
  simp only [hh]
end Data
end FibLift
