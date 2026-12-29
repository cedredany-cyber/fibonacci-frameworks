module

public import AllDim
public import Separation
public import OpenRank
public import IntegerMetric

@[expose] public section

noncomputable section
namespace FibAffine.Canonical
open FibTree Filter Matrix
open scoped Topology
variable (w : List Pivot.Lettre) (p : ℕ)
variable {N : Type}

abbrev Place (w : List Pivot.Lettre) (p : ℕ) := Vt w p → R (Axes p)
abbrev Data (w : List Pivot.Lettre) (p : ℕ) := Ed w p → ℝ

/-- All solutions use q, indexed by the exact bar list, and all are
    injective and full row rank. Only direct isometries are quotiented out. -/
structure RealSet (q : Data w p) (x : N → Place w p) : Prop where
  regular : ∀ i, Regular w p (x i)
  injective : ∀ i, Function.Injective (x i)
  separated : ∀ i j, FibLift.Proper (x i) (x j) → i=j
  common : ∀ i, metric (bars w p) (x i) = q

def Attains (q : Data w p) : Prop :=
  ∃ x : Branch w.length → Place w p, RealSet w p q x

theorem realize : ∃ q, Attains w p q := by
  obtain ⟨x,h⟩ := any_dimension w p
  let i := Split3.Gauge.firstBranch w.length
  refine ⟨metric (bars w p) (x i),x,fun j => reg_of_rigid w p (dimension p) (h.rig j),
    h.inj,h.sep,?_⟩
  intro j
  funext e
  exact h.same j i _ _ (bar_ends w p e)

theorem RealSet.orbits {x : N → Place w p} {q : Data w p}
    (h : RealSet w p q x) : OrbitFamily w p x := by
  refine ⟨fun i => (rigid_iff w p (dimension p)).mpr (h.regular i),h.separated,h.injective,?_⟩
  intro i j a b hab
  obtain ⟨e,he⟩ := bar_covers w p a b hab
  have eq := congrFun ((h.common i).trans (h.common j).symm) e
  unfold metric at eq
  rcases he with he|he
  · rw [he] at eq; exact eq
  · rw [he] at eq
    have sym (x y : R (Axes p)) : FibLift.len x y = FibLift.len y x := by
      unfold FibLift.len
      rw [←neg_sub y x,←neg_one_smul ℝ,FibLift.dp_scale,FibLift.scale_dp]
      ring
    rw [sym,sym (x j a)];exact eq

theorem bound [Fintype N] {x : N → Place w p} {q : Data w p}
    (h : RealSet w p q x) : Fintype.card N ≤ System.fibNumber w :=
  sharp_upper w p (dimension p) (h.orbits w p)

theorem positive_metric {q : Data w p} (h : Attains w p q) (e : Ed w p) : 0 < q e := by
  obtain ⟨x,hx⟩ := h
  let i := Split3.Gauge.firstBranch w.length
  have he := (FibEdges.full_join_simple (FibEdges.fibonacci w).1 p).2.2 _ e.property
  have hn : (bars w p e).1 ≠ (bars w p e).2 := fun eq => he.ne' (congrArg Fin.val eq)
  have nz := sub_ne_zero.mpr (fun he => hn (hx.injective i he))
  rw [←hx.common i]
  exact lt_of_le_of_ne (FibLift.dp_nonneg _) (fun h0 => nz (FibLift.dp_eq_zero h0.symm))

theorem open_metric {q : Data w p} (h : Attains w p q) :
    ∀ᶠ u in 𝓝 q, Attains w p u := by
  obtain ⟨x,hx⟩ := h
  have br (i : Branch w.length) :
      ∃ b : Data w p → Place w p, b q = x i ∧ ContinuousAt b q ∧
        ∀ᶠ u in 𝓝 q, metric (bars w p) (b u) = u ∧ Regular w p (b u) := by
    obtain ⟨b,e,c,r⟩ := open_rank (bars w p) (x i) (hx.regular i)
    rw [hx.common i] at e c r
    exact ⟨b,e,c.continuousAt,r⟩
  choose b e c r using br
  have sep := FibLift.separated (origin w p).val b c
    (by intro i j;rw [e,e]; exact hx.separated i j)
  have inj : ∀ᶠ u in 𝓝 q, ∀ i, Function.Injective (b i u) := by
    refine eventually_all.mpr fun i => ?_
    have ii : Function.Injective (b i q) := by rw [e];exact hx.injective i
    exact FibReal.separate (b:=fun j t => b i t j) ii
      (fun j => (continuous_apply j).continuousAt.comp (c i))
  filter_upwards [sep,inj,eventually_all.mpr r] with u hu hi hr
  exact ⟨fun i => b i u,fun i => (hr i).2,hi,hu,fun i => (hr i).1⟩

theorem scale (q : Data w p) (r : ℝ) (hr : 0 < r) (h : Attains w p q) :
    Attains w p (fun e => r^2*q e) := by
  obtain ⟨x,hx⟩ := h
  have rn := hr.ne'
  refine ⟨fun i => r • x i,?_,?_,?_,?_⟩
  · intro i u
    obtain ⟨v,hv⟩ := hx.regular i (r⁻¹ • u)
    refine ⟨v,?_⟩
    funext e
    have ev := congrFun hv e
    simp only [FibAffine.deriv,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul] at ev ⊢
    rw [←smul_sub,FibLift.dp_scale,ev,mul_inv_cancel_left₀ rn]
  · intro i j k he
    exact hx.injective i (smul_right_injective _ rn he)
  · rintro i j ⟨M,a,hm,ho,he⟩
    refine hx.separated i j ⟨M,r⁻¹ • a,hm,ho,?_⟩
    intro k
    have hh := he k
    simp only [Pi.smul_apply,mulVec_smul] at hh
    apply smul_right_injective (R (Axes p)) rn
    dsimp only
    rw [smul_add,smul_inv_smul₀ rn,hh]
  · intro i
    funext e
    rw [←hx.common i]
    simp only [metric,FibLift.len,Pi.smul_apply,←smul_sub,FibLift.dp_scale,FibLift.scale_dp]
    ring

theorem integer_lengths :
    ∃ l : Ed w p → ℕ, Function.Injective l ∧ (∀ e, 0 < l e) ∧
      Attains w p (fun i => (l i:ℝ)^2) := by
  obtain ⟨q,h⟩ := realize w p
  exact FibLift.integer_metric (Attains w p) q (positive_metric w p h) (open_metric w p h)
    (scale w p)
end FibAffine.Canonical
