module

public import Join
public import SplitRank

@[expose] public section

noncomputable section
namespace FibReal
open Filter Set Split3
open scoped Topology ContDiff

theorem cdot {u v : ℝ → V} (hu : ContinuousAt u 0) (hv : ContinuousAt v 0) :
    ContinuousAt (fun k => dot (u k) (v k)) 0 := by
  unfold dot
  exact ((hu.fst.mul hv.fst).add (hu.snd.fst.mul hv.snd.fst)).add (hu.snd.snd.mul hv.snd.snd)

namespace Chart
variable (p : Chart)
def slope (f : ℝ → V) (k : ℝ) : V := fderiv ℝ f k 1
theorem slope_cont {f : ℝ → V} (hf : ContDiffAt ℝ 1 f 0) :
    ContinuousAt (slope f) 0 :=
  (hf.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

def correction (k : ℝ) : ℝ :=
    (dot (p.w k) (p.t k) / dot (p.t k) (p.t k)) *
    (dot (p.t k) (slope p.w k) + dot (p.w k) (slope p.t k))

theorem correction_cont : ContinuousAt p.correction 0 :=
  ((cdot p.cw.continuousAt p.ct.continuousAt).div
   (cdot p.ct.continuousAt p.ct.continuousAt) (normSq_ne p.init.nonzero.2.2.2)).mul
    ((cdot p.ct.continuousAt (slope_cont p.cw)).add
     (cdot p.cw.continuousAt (slope_cont p.ct)))

/-- Rank against the actual tangent direction of the one-dimensional chart.
   U,Vv,W,T denote relative velocities, Y=A+hX with h held fixed. -/
def Regular (h a : ℝ) : Prop :=
  let k := h*a
  let x := sol (p.w k) (p.t k) a
  ∀ (r : ℝ) (U Vv W T X : V),
    Motion (p.u k) (p.v k) (p.w k) (p.t k) x U Vv W T X h →
    dot (p.w k) W = h*r →
    U = (h*r) • slope p.u k → Vv = (h*r) • slope p.v k →
    W = (h*r) • slope p.w k → T = (h*r) • slope p.t k →
    r = 0 ∧ U = 0 ∧ Vv = 0 ∧ W = 0 ∧ T = 0 ∧ X = 0

theorem reg {tag : Bool} {h a : ℝ} (hc : p.Child tag h a)
    (hne : a ≠ h) (hs : a-h+h*p.correction (h*a) ≠ 0) :
    p.Regular h a := by
  let k := h*a
  intro r U Vv W T X m hr hu hv hw ht
  obtain ⟨_,g,hk,hb,_⟩ := hc
  refine rank_transfer g hk hb m hr (dw := h • slope p.w k) (dt := h • slope p.t k)
    ?_ ?_ hne ?_ ?_
  · rw [hw,smul_smul,mul_comm h r]
  · rw [ht,smul_smul,mul_comm h r]
  · intro _
    rw [dot_smul,dot_smul,←mul_add, mul_left_comm _ h]
    exact hs
  · intro hz
    rw [←hr,hz,zero_smul] at hu hv hw ht
    exact ⟨hu,hv,hw,ht⟩

/-- Each admissible factor yields two real, distinct and regular children
    for the same sufficiently small h; the sign variable is Bool. -/
theorem regular_paths (tag : Bool) (ht : tag = true ∨ p.aligned) :
    ∃ b : Bool → ℝ → ℝ, (∀ s, ContDiffAt ℝ 1 (b s) 0) ∧
    ∀ᶠ h in 𝓝 (0:ℝ), h ≠ 0 → Function.Injective (fun s => b s h) ∧
       ∀ s, p.Child tag h (b s h) ∧ p.Regular h (b s h) := by
  obtain ⟨b,hb,he⟩ := p.children tag ht
  have work : ∀ᶠ h in 𝓝 (0:ℝ), ∀ s, h ≠ 0 →
      p.Child tag h (b s h) ∧ p.Regular h (b s h) := by
    refine eventually_all.mpr fun s => ?_
    have bn : b s 0 ≠ 0 := by
      have hh : ∀ᶠ h in 𝓝[≠] (0:ℝ), (b s h)^2 = p.target tag (h*b s h) := by
        filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hh h0
        exact sub_eq_zero.mp ((hh h0).2 s).1.1
      have l1 := ((hb s).continuousAt.tendsto.pow 2).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      have kl : Tendsto (fun h => h * b s h) (𝓝 (0:ℝ)) (𝓝 0) := by
        simpa using (tendsto_id.mul (hb s).continuousAt.tendsto)
      have ll := ((p.target_good tag ht).1.continuousAt.tendsto.comp kl).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      have eq := tendsto_nhds_unique (l1.congr' hh) ll
      intro hz
      rw [hz,zero_pow (by decide)] at eq
      exact (p.target_good tag ht).2.ne eq
    have kl : Tendsto (fun h => h * b s h) (𝓝 (0:ℝ)) (𝓝 0) := by
      simpa using (tendsto_id.mul (hb s).continuousAt.tendsto)
    have ht1 : Tendsto (fun h => b s h - h) (𝓝 (0:ℝ)) (𝓝 (b s 0)) := by
      simpa using ((hb s).continuousAt.tendsto.sub tendsto_id)
    have ht2 : Tendsto (fun h => b s h - h + h*p.correction (h*b s h))
        (𝓝 (0:ℝ)) (𝓝 (b s 0)) := by
      simpa [Function.comp_def] using
        ht1.add (tendsto_id.mul (p.correction_cont.tendsto.comp kl))
    filter_upwards [he,ht1.eventually_ne bn,ht2.eventually_ne bn] with h hh hn hz
    intro h0
    exact ⟨(hh h0).2 s,p.reg ((hh h0).2 s) (sub_ne_zero.mp hn) hz⟩
  refine ⟨b,hb,?_⟩
  filter_upwards [he, work] with h hh hw
  exact fun h0 => ⟨(hh h0).1,fun s => hw s h0⟩
end Chart
end FibReal
