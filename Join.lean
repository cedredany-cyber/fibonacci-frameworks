module

public import Roots
public import SplitState

@[expose] public section

/- Starting at a smooth one-dimensional parent measurement chart, actually
   solve the four new bar equations, prove the pivot conditions for each
   child, and separate the children by the deleted squared distance. -/
noncomputable section
namespace FibReal
open Filter Set Split3
open scoped Topology ContDiff

theorem dot_pos {x : V} (hx : x ≠ 0) : 0 < dot x x := by
  refine lt_of_le_of_ne ?_ (Ne.symm (normSq_ne hx))
  unfold dot
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

theorem alt_pos {w t : V} (h : ¬ Align w t) (ht : t ≠ 0) : 0 < alt w t := by
  have hc : 0 < dot (cross w t) (cross w t) := dot_pos h
  have he : dot (cross w t) (cross w t) =
       dot w w * dot t t - dot w t ^ 2 := by simp [dot,cross];ring
  rw [he] at hc
  exact sub_pos.mpr ((div_lt_iff₀ (dot_pos ht)).mpr (by linarith))

theorem dot_cd {u v : ℝ → V} (hu : ContDiffAt ℝ 1 u 0) (hv : ContDiffAt ℝ 1 v 0) :
    ContDiffAt ℝ 1 (fun k => dot (u k) (v k)) 0 := by
  unfold dot
  exact ((hu.fst.mul hv.fst).add (hu.snd.fst.mul hv.snd.fst)).add (hu.snd.snd.mul hv.snd.snd)

structure Chart where
  u : ℝ → V
  v : ℝ → V
  w : ℝ → V
  t : ℝ → V
  cu : ContDiffAt ℝ 1 u 0
  cv : ContDiffAt ℝ 1 v 0
  cw : ContDiffAt ℝ 1 w 0
  ct : ContDiffAt ℝ 1 t 0
  init : Split3.Pivot (u 0) (v 0) (w 0) (t 0)
  lengths : ∀ᶠ k in 𝓝 (0:ℝ),
    dot (w k) (u k) = k ∧ dot (w k) (v k) = k ∧
    dot (t k) (u k) = 0 ∧ dot (t k) (v k) = 0 ∧
    dot (u k) (u k) = dot (u 0) (u 0) ∧ dot (v k) (v k) = dot (v 0) (v 0) ∧
    dot (w k) (w k) = dot (w 0) (w 0) + 2*k

namespace Chart
variable (p : Chart)
def W (k : ℝ) := dot (p.w k) (p.w k)
def S (k : ℝ) := alt (p.w k) (p.t k)
def aligned := Align (p.u 0) (p.v 0)
def target (tag : Bool) : ℝ → ℝ := if tag then p.W else p.S

theorem target_good (tag : Bool) (ht : tag = true ∨ p.aligned) :
    ContDiffAt ℝ 1 (p.target tag) 0 ∧ 0 < p.target tag 0 := by
  have w := dot_cd p.cw p.cw
  have tn := p.init.nonzero.2.2.2
  cases tag with
  | true => exact ⟨w,dot_pos p.init.nonzero.2.2.1⟩
  | false =>
    have na := p.init.alt.mp (ht.resolve_left (by decide))
    refine ⟨?_,alt_pos na tn⟩
    exact w.sub (((dot_cd p.cw p.ct).pow 2).div (dot_cd p.ct p.ct) (normSq_ne tn))

def Child (tag : Bool) (h a : ℝ) : Prop :=
  let k := h * a
  let y := h • sol (p.w k) (p.t k) a
  Simple (eqn (p.target tag)) h a ∧
  Data (p.u k) (p.v k) (p.w k) (p.t k) h a ∧
  dot (p.w k) (p.w k) = p.W 0 + 2*h*a ∧
  Bars (p.u k) (p.v k) (p.w k) y h (p.W 0) ∧
  dot (p.u k-y) (p.u k-y) = dot (p.u 0) (p.u 0) - h^2 ∧
  dot (p.v k-y) (p.v k-y) = dot (p.v 0) (p.v 0) - h^2 ∧
  Split3.Pivot (0-y) (p.w k-y) (p.u k-y) (p.v k-y) ∧
  (Align (0-y) (p.w k-y) ↔ tag = true)

theorem children (tag : Bool) (ht : tag = true ∨ p.aligned) :
    ∃ b : Bool → ℝ → ℝ, (∀ s, ContDiffAt ℝ 1 (b s) 0) ∧
    ∀ᶠ h in 𝓝 (0:ℝ), h ≠ 0 →
      Function.Injective (fun s => b s h) ∧ ∀ s, p.Child tag h (b s h) := by
  obtain ⟨hd,hp⟩ := p.target_good tag ht
  obtain ⟨b,hb,bs,_,he⟩ := signed hd hp
  refine ⟨b,hb,?_⟩
  have work : ∀ᶠ h in 𝓝 (0:ℝ), Works (p.target tag) h (fun s => b s h) := he
  have good : ∀ᶠ h in 𝓝 (0:ℝ), ∀ s, h ≠ 0 → p.Child tag h (b s h) := by
    refine eventually_all.mpr fun s => ?_
    have bn : b s 0 ≠ 0 := by
      intro hz
      have hh := bs s
      rw [hz,zero_pow (by decide)] at hh
      exact hp.ne hh
    have kl : Tendsto (fun h => h * b s h) (𝓝 (0:ℝ)) (𝓝 0) := by
      simpa [Function.comp_def] using (tendsto_id.mul (hb s).continuousAt.tendsto)
    have c := kl.eventually ((dot_cd p.cw p.ct).continuousAt.eventually_ne p.init.trans)
    have m : Tendsto (fun h => dot (p.u (h*b s h)) (p.v (h*b s h)) - h^2)
        (𝓝 (0:ℝ)) (𝓝 (dot (p.u 0) (p.v 0))) := by
      simpa [Function.comp_def] using (((dot_cd p.cu p.cv).continuousAt.tendsto.comp kl).sub
        (tendsto_id.pow 2))
    have n : Tendsto (fun h => b s h - h) (𝓝 (0:ℝ)) (𝓝 (b s 0)) := by
      simpa using ((hb s).continuousAt.tendsto.sub tendsto_id)
    filter_upwards [work, kl.eventually p.lengths,c,m.eventually_ne p.init.axial,
      n.eventually_ne bn] with h hw hk hc hm hn
    intro hh
    obtain ⟨hu,hv,tu,tv,uu,vv,ww⟩ := hk
    have ha := hw.ne s
    let a := b s h
    let k := h*a
    have g : Data (p.u k) (p.v k) (p.w k) (p.t k) h a :=
      ⟨hu,hv,tu,tv,hc,by rw [show dot (p.u k) (p.u k) = _ from uu,
        show dot (p.v k) (p.v k) = _ from vv]; exact p.init.radii,hh,ha⟩
    have tw : dot (p.w k) (p.w k) = p.W 0 + 2*h*a := by
      rw [mul_assoc]
      exact ww
    have eq : a^2 = p.target tag k := hw.eq s
    have ab : a^2 = dot (p.w k) (p.w k) ∨ a^2 = alt (p.w k) (p.t k) := by
      cases tag
      · exact Or.inr eq
      · exact Or.inl eq
    let x := sol (p.w k) (p.t k) a
    have bar : Bars (p.u k) (p.v k) (p.w k) (h • x) h (p.W 0) :=
      (g.bars_iff tw).mpr ⟨rfl,ab⟩
    obtain ⟨pv,al,_⟩ := propagate g tw bar (normSq_ne p.init.nonzero.2.2.1)
      (sub_ne_zero.mp hn).symm (sub_ne_zero.mp hm)
    refine ⟨hw.1 s,g,tw,bar,bar.2.1.trans (congrArg (fun z => z-h^2) uu),
      bar.2.2.1.trans (congrArg (fun z => z-h^2) vv),pv,al.trans ?_⟩
    cases tag
    · exact ⟨fun h₀ => (g.different (h₀.symm.trans eq)).elim, fun h₀ => by cases h₀⟩
    · exact ⟨fun _ => rfl, fun _ => eq⟩
  filter_upwards [work,good] with h wh gh
  exact fun hh => ⟨wh.inj,fun s => gh s hh⟩
end Chart
end FibReal
