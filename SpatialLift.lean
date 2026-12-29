module

public import Spatial

@[expose] public section

noncomputable section
namespace FibLift
open Filter Set Finset
open scoped Topology ContDiff
variable {I B C P N : Type} [Fintype P]
/-- In a frame containing the origin, the transverse basis and the first
point at north, dot products and the oriented minors obtained by completing
these fixed columns with three further old points are direct invariants.
The constant north factor is suppressed in the minors. -/
def Same (a : Three → I) (Y Z : I ⊕ P → A Three P) :=
  (∀ i j, ap (Y (.inl i)) (Y (.inl j)) = ap (Z (.inl i)) (Z (.inl j))) ∧
  (∀ i, det3 (Y (.inl (a 1))).1 (Y (.inl (a 2))).1 (Y (.inl i)).1 =
         det3 (Z (.inl (a 1))).1 (Z (.inl (a 2))).1 (Z (.inl i)).1)
variable [DecidableEq P]
theorem distinguish {t L : ℝ} (H : Sphere t L) {x y : I → V Three} {a : Three → I}
    (tx : Tri (x ∘ a)) (ty : Tri (y ∘ a)) (px : Plus (x ∘ a)) (py : Plus (y ∘ a))
    (h : Same a (pos t L x : I ⊕ P → A Three P) (pos t L y)) : x=y := by
  let X := fun i => (phi t L (x i) : A Three P)
  let Y := fun i => (phi t L (y i) : A Three P)
  have he (i j : I) : ap (X i) (X j) = ap (Y i) (Y j) := h.1 i j
  have hn : ∀ i, (X i).2.1 = (Y i).2.1 := by
    intro i
    have hh := he (a 0) i
    have hx : x (a 0) = 0 := tx.1
    have hy : y (a 0) = 0 := ty.1
    have north (z : A Three P) : ap (phi t L (0 : V Three)) z = L * z.2.1 := by
      simp [ap,phi,na,den]; ring_nf; simp
    change ap (phi t L (x (a 0))) (X i) = ap (phi t L (y (a 0))) (Y i) at hh
    rw [hx,hy,north,north] at hh
    exact mul_left_cancel₀ H.hL.ne' hh
  have hd : same3 (horizontal t L x P) (horizontal t L y P) a := by
    refine ⟨?_,h.2⟩
    intro i j
    have hh := he i j
    unfold ap at hh
    rw [hn i, hn j, show (X i).2.2 = 0 from transverse _,show (Y i).2.2 = 0 from transverse _,
      zero_dp,zero_dp,add_zero,add_zero] at hh
    exact add_right_cancel hh
  obtain ⟨t1,p1⟩ := tri_horiz H x a P tx px
  obtain ⟨t2,p2⟩ := tri_horiz H y a P ty py
  have hh := same3_eq t1 t2 p1 p2 hd
  funext i
  apply injective H (P:=P)
  exact Prod.ext (congrFun hh i) (Prod.ext (hn i) (by simp))

namespace Data
variable [Fintype I] [Fintype B] [Fintype C] [Finite N]
variable (G : Data Three I Three B C)

theorem spatial_lift (sq : Square (K:=Three) (I:=I) (B:=B) (C:=C))
    (clique : ∀ i j, i ≠ j → G.E (G.a i) (G.a j))
    (gauge : ∀ y, G.Framed y → Tri (y ∘ G.a))
    (x : N → I → V Three) (hx : Function.Injective x) (hb : ∀ n, G.Base (x n))
    (hi : ∀ n, Function.Injective (x n)) (hp : ∀ n, Plus (x n ∘ G.a)) :
    ∃ b : N → ℝ → I → V Three, (∀ n, b n 0 = x n) ∧ (∀ n, ContDiffAt ℝ 1 (b n) 0) ∧
    ∀ᶠ L : ℝ in atTop, 0 < L ∧
      ∀ (P : Type) [Fintype P] [DecidableEq P],
      let t := (4*L^2)⁻¹
      let Y := fun n => (pos t L (b n t) : I ⊕ P → A Three P)
      (∀ n, G.Lifted t L (b n t) P) ∧ (∀ n m, Same G.a (Y n) (Y m) → n = m) := by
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
  refine ⟨fun n => (hc' n).2.2,?_⟩
  intro n m hnm
  have hh := distinguish H (gauge _ (hc' n).1) (gauge _ (hc' m).1)
    (hc' n).2.1 (hc' m).2.1 hnm
  apply hin
  simp only [hh]
end Data
end FibLift
