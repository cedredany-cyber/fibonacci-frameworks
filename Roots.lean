module

public import Persistence

@[expose] public section

/- The two closures are genuine implicit equations. We do not assume any
   solutions for a perturbed value of the common parameter h. -/
noncomputable section
namespace FibReal
open Filter Set
open scoped Topology ContDiff

def eqn (W : ℝ → ℝ) (p : ℝ × ℝ) := p.2 ^ 2 - W (p.1 * p.2)

theorem at_zero {W : ℝ → ℝ} {a : ℝ} (hd : ContDiffAt ℝ 1 W 0)
    (ha : a ^ 2 = W 0) (hn : a ≠ 0) : Simple (eqn W) 0 a := by
  refine ⟨by simp [eqn,ha],?_,?_⟩
  · have e : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => p.1 * p.2) (0,a) :=
      contDiffAt_fst.mul contDiffAt_snd
    exact (contDiffAt_snd.pow 2).sub ((show ContDiffAt ℝ 1 W ((0:ℝ)*a) by
      simpa using hd).comp (0,a) e)
  · have der : HasDerivAt (fun y => eqn W (0,y)) (2*a) a := by
      simpa [eqn,pow_two] using
        (((hasDerivAt_id' a).pow 2).sub_const (W 0))
    have z := der.hasFDerivAt_equiv (mul_ne_zero (by norm_num) hn)
    rw [z.fderiv]
    exact ⟨_,rfl⟩

/-- Two distinct simple branches, with the same parameter and the signs fixed.
    The local uniqueness neighbourhoods are retained. -/
theorem signed {W : ℝ → ℝ} (hd : ContDiffAt ℝ 1 W 0) (hw : 0 < W 0) :
    ∃ b : Bool → ℝ → ℝ, (∀ s, ContDiffAt ℝ 1 (b s) 0) ∧
    (∀ s, (b s 0) ^ 2 = W 0) ∧
    (∀ s, ∀ᶠ p in 𝓝 (0,b s 0), eqn W p = 0 ↔ b s p.1 = p.2) ∧
    ∀ᶠ h in 𝓝 (0:ℝ), (∀ s, Simple (eqn W) h (b s h)) ∧ b false h < 0 ∧ 0 < b true h := by
  let a : Bool → ℝ := fun s => if s then Real.sqrt (W 0) else - Real.sqrt (W 0)
  have ap : 0 < Real.sqrt (W 0) := Real.sqrt_pos.2 hw
  have sq (s) : (a s)^2 = W 0 := by cases s <;> simp [a,Real.sq_sqrt hw.le]
  have an (s) : a s ≠ 0 := by cases s <;> simp [a,ap.ne']
  choose b hb hc hs hu using fun s => single (at_zero hd (sq s) (an s))
  have neg : b false 0 < 0 := by simp [hb,a,ap]
  have pos : 0 < b true 0 := by simp [hb,a,ap]
  refine ⟨b,hc,fun s => by rw [hb,sq],fun s => by rw [hb]; exact hu s,?_⟩
  exact (eventually_all.mpr hs).and
    (((hc false).continuousAt.eventually (gt_mem_nhds neg)).and
      ((hc true).continuousAt.eventually (lt_mem_nhds pos)))

def Works (W : ℝ → ℝ) (h : ℝ) (b : Bool → ℝ) : Prop :=
  (∀ s, Simple (eqn W) h (b s)) ∧ b false < 0 ∧ 0 < b true

theorem Works.ne {W : ℝ → ℝ} {h : ℝ} {b : Bool → ℝ} (z : Works W h b) (s) :
    b s ≠ 0 := by cases s; exact z.2.1.ne; exact z.2.2.ne'

theorem Works.inj {W : ℝ → ℝ} {h : ℝ} {b : Bool → ℝ} (z : Works W h b) :
    Function.Injective b := by
  intro i j hij
  have hh := lt_trans z.2.1 z.2.2
  cases i <;> cases j
  · rfl
  · exact (hh.ne hij).elim
  · exact (hh.ne hij.symm).elim
  · rfl

theorem Works.eq {W : ℝ → ℝ} {h : ℝ} {b : Bool → ℝ} (z : Works W h b) (s) :
    b s ^ 2 = W (h*b s) := sub_eq_zero.mp (z.1 s).1

theorem two {W : ℝ → ℝ} (hd : ContDiffAt ℝ 1 W 0) (hw : 0 < W 0) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∃ b, Works W h b := by
  obtain ⟨b,_,_,_,he⟩ := signed hd hw
  exact he.mono fun h hh => ⟨fun s => b s h,hh⟩

theorem four {W S : ℝ → ℝ} (hW : ContDiffAt ℝ 1 W 0) (hS : ContDiffAt ℝ 1 S 0)
    (hs : 0 < S 0) (hl : S 0 < W 0) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∃ b c, Works W h b ∧ Works S h c ∧
      ∀ i j, b i ≠ c j := by
  obtain ⟨b,bc,bs,_,be⟩ := signed hW (hs.trans hl)
  obtain ⟨c,cc,cs,_,ce⟩ := signed hS hs
  have ne : ∀ᶠ h in 𝓝 (0:ℝ), ∀ i j, b i h ≠ c j h := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hn : b i 0 - c j 0 ≠ 0 := by
      intro h
      have e := bs i
      rw [sub_eq_zero.mp h,cs] at e
      exact hl.ne e
    filter_upwards [((bc i).continuousAt.sub (cc j).continuousAt).eventually_ne hn] with h hh
    exact sub_ne_zero.mp hh
  filter_upwards [be,ce,ne] with h bh ch nh
  exact ⟨fun s => b s h,fun s => c s h,bh,ch,nh⟩

end FibReal
