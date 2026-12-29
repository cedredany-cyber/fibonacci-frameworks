module

public import NoPole

@[expose] public section

noncomputable section
namespace Split3.Gauge
open FibReal Filter
open scoped Topology ContDiff

theorem local_signs {W : ℝ → ℝ} (hd : ContDiffAt ℝ 1 W 0) (hw : 0 < W 0) :
    ∃ b : Bool → ℝ → ℝ, (∀ s, ContDiffAt ℝ 1 (b s) 0) ∧
    (∀ᶠ h in 𝓝 (0:ℝ), Works W h (fun s => b s h)) ∧
    ∀ᶠ p in 𝓝 ((0:ℝ),(0:ℝ)), ∀ a : ℝ, p.1 = p.2*a → a^2 = W p.1 → ∃ s, b s p.2 = a := by
  obtain ⟨b,hb,bs,hu,he⟩ := signed hd hw
  refine ⟨b,hb,he,?_⟩
  let root := fun s : Bool => fun k => if s then Real.sqrt (W k) else - Real.sqrt (W k)
  have he0 := he.self_of_nhds
  have er (s : Bool) : root s 0 = b s 0 := by
    have e : Real.sqrt (W 0) = |b s 0| := by rw [← bs s];exact Real.sqrt_sq_eq_abs _
    cases s
    · simp [root,e,abs_of_neg he0.2.1]
    · simp [root,e,abs_of_pos he0.2.2]
  have work (s : Bool) : ∀ᶠ p in 𝓝 ((0:ℝ),(0:ℝ)),
      eqn W (p.2,root s p.1) = 0 ↔ b s p.2 = root s p.1 := by
    have rc : ContinuousAt (root s) 0 := by
      cases s
      · exact hd.continuousAt.sqrt.neg
      · exact hd.continuousAt.sqrt
    have r := (continuous_snd.tendsto ((0:ℝ),(0:ℝ))).prodMk_nhds
      (rc.tendsto.comp (continuous_fst.tendsto ((0:ℝ),(0:ℝ))))
    rw [er] at r
    exact r.eventually (hu s)
  filter_upwards [eventually_all.mpr work] with p hp
  intro a ka ha
  have e : Real.sqrt (W p.1) = |a| := by rw [←ha];exact Real.sqrt_sq_eq_abs _
  obtain ⟨s,hs⟩ : ∃ s, root s p.1 = a := by
    by_cases h : 0 ≤ a
    · exact ⟨true,by simp [root,e,abs_of_nonneg h]⟩
    · exact ⟨false,by simp [root,e,abs_of_neg (not_le.mp h)]⟩
  refine ⟨s,?_⟩
  have ht := hp s
  rw [hs] at ht
  exact ht.mp (by simp only [eqn,←ka,ha,sub_self])

end Split3.Gauge

namespace Split3.Gauge
open FibReal Filter
open scoped Topology ContDiff

abbrev Choice (c : Chart) := {u : Bool // u = true ∨ c.aligned} × Bool

/- All solutions in a full neighbourhood in (k,h), with the point y measured
    from A. The parameter k is half the change in AD². For each k,h exactly
    one admissible label can realize any given solution. -/
set_option maxHeartbeats 1500000 in
theorem exhaustive (c : Chart) :
    ∃ b : Choice c → ℝ → ℝ, (∀ j, ContDiffAt ℝ 1 (b j) 0) ∧
    ∀ᶠ p in 𝓝 ((0:ℝ),(0:ℝ)), p.2 ≠ 0 → ∀ y : V,
       Bars (c.u p.1) (c.v p.1) (c.w p.1) y p.2 (c.W 0) ↔
       ∃! j, p.1 = p.2*b j p.2 ∧ y = p.2 • sol (c.w p.1) (c.t p.1) (b j p.2) := by
  choose b hb good all using fun t : {u : Bool // u = true ∨ c.aligned} =>
    local_signs (c.target_good t.val t.property).1 (c.target_good t.val t.property).2
  refine ⟨fun j => b j.1 j.2,fun j => hb _ _,?_⟩
  have fst := continuous_fst.tendsto ((0:ℝ),(0:ℝ))
  have snd := continuous_snd.tendsto ((0:ℝ),(0:ℝ))
  filter_upwards [no_pole c,eventually_all.mpr all,snd.eventually (eventually_all.mpr good),
    fst.eventually c.lengths,fst.eventually
      ((dot_cd c.cw c.ct).continuousAt.eventually_ne c.init.trans)]
    with p ne cov gs hl hc
  intro hh y
  obtain ⟨wu,wv,tu,tv,uu,vv,ww⟩ := hl
  have cond (j : Choice c) (k : p.1 = p.2*b j.1 j.2 p.2) :
      Data (c.u p.1) (c.v p.1) (c.w p.1) (c.t p.1) p.2 (b j.1 j.2 p.2) ∧
      dot (c.w p.1) (c.w p.1) = c.W 0 + 2*p.2*(b j.1 j.2 p.2) ∧
      (b j.1 j.2 p.2)^2 = c.target j.1.val p.1 := by
    refine ⟨⟨wu.trans k,wv.trans k,tu,tv,hc,?_,hh,(gs j.1).ne j.2⟩,?_,?_⟩
    · rw [uu,vv];exact c.init.radii
    · rw [ww,mul_assoc,←k];rfl
    · rw [k]; exact (gs j.1).eq j.2
  constructor
  · intro bar
    let a := p.1 / p.2
    have ka : p.1 = p.2 * a := (mul_div_cancel₀ _ hh).symm
    obtain ⟨_,hy,alt⟩ := ne a y hh ka bar
    obtain ⟨t,he⟩ : ∃ t : {u : Bool // u = true ∨ c.aligned}, a^2 = c.target t.val p.1 := by
      rcases alt with h|⟨al,h⟩
      · exact ⟨⟨true,Or.inl rfl⟩,h⟩
      · exact ⟨⟨false,Or.inr al⟩,h⟩
    obtain ⟨s,hs⟩ := cov t a ka he
    refine ⟨(t,s),⟨by dsimp only; rw [hs];exact ka,by dsimp only;rw [hs];exact hy⟩,?_⟩
    rintro ⟨r,m⟩ ⟨kr,_⟩
    have eq : b r m p.2 = b t s p.2 := mul_left_cancel₀ hh
      (kr.symm.trans (by rw [hs];exact ka))
    obtain ⟨g,_,er⟩ := cond (r,m) kr
    change (b r m p.2)^2 = c.target r.val p.1 at er
    rw [eq,hs,he] at er
    have rt : r = t := by
      apply Subtype.ext
      cases ht : t.val <;> cases hr : r.val <;> try rfl
      · rw [ht,hr] at er
        exact (g.different er.symm).elim
      · rw [ht,hr] at er
        exact (g.different er).elim
    subst r
    rw [(gs t).inj eq]
  · rintro ⟨j,⟨k,hy⟩,_⟩
    obtain ⟨g,hg,e⟩ := cond j k
    refine (g.bars_iff hg).mpr ⟨hy,?_⟩
    cases ht : j.1.val
    · rw [ht] at e;exact Or.inr e
    · rw [ht] at e;exact Or.inl e

end Split3.Gauge
