module

public import Invariants
public import ChildGraph

@[expose] public section

noncomputable section
namespace Split3.Gauge
open FibReal Filter FibTree
open scoped Topology ContDiff
variable {I E : Type} [DecidableEq E] {G : E → I × I} {ad : E} {A B C D T : I}

theorem carryInc (inc : Incidence G ad A B C D T) :
    Incidence (nextG G ad A B C D) (.inr 0) none (some A) (some D) (some B) (some C) ∧
    Incidence (nextG G ad A B C D) (.inr 1) none (some A) (some D) (some C) (some B) := by
  have keep {i j : I} (h : Fixed G ad i j) (r : Fin 3) :
      Fixed (nextG G ad A B C D) (.inr r) (some i) (some j) := by
    obtain ⟨e,he,h⟩ := h
    refine ⟨.inl e,by simp,?_⟩
    rcases h with h | h <;> simp [Touch,nextG,he,h]
  have rev {i j : I} (h : Fixed G ad i j) : Fixed G ad j i := by
    obtain ⟨e,he,h⟩ := h
    exact ⟨e,he,h.symm⟩
  have fa (r : Fin 3) : Fixed (nextG G ad A B C D) (.inr r) none (some A) :=
    ⟨.inl ad, by simp, Or.inl (by simp [nextG])⟩
  exact ⟨⟨Or.inl rfl,fa 0,⟨.inr 2,by simp only [ne_eq,Sum.inr.injEq]; decide,Or.inl rfl⟩,⟨.inr 1,by simp only [ne_eq,Sum.inr.injEq]; decide,Or.inl rfl⟩,
      keep inc.ab _,keep (rev inc.bd) _,keep inc.ac _,keep (rev inc.cd) _⟩,
    ⟨Or.inl rfl,fa 1,⟨.inr 2,by simp only [ne_eq,Sum.inr.injEq]; decide,Or.inl rfl⟩,⟨.inr 0,by simp only [ne_eq,Sum.inr.injEq]; decide,Or.inl rfl⟩,
      keep inc.ac _,keep (rev inc.cd) _,keep inc.ab _,keep (rev inc.bd) _⟩⟩

omit [DecidableEq E] in
theorem sig_old {p q : X I} {x y : V} (he : signature (extend p A x) =
    signature (extend q A y)) : signature p = signature q := by
  apply Prod.ext
  · funext i j
    exact sig_dist he (some i) (some j)
  · funext a i j k
    exact sig_vol he (some a) (some i) (some j) (some k)

omit [DecidableEq E] in
theorem old_inj [Fintype I] {z : ℝ → X I} (hz : ContinuousAt z 0)
    (hi : Function.Injective (z 0)) (A : I) :
    ∀ᶠ u : ℝ × ℝ in 𝓝 ((0:ℝ),(0:ℝ)), ∀ y : V, FibReal.sq y = u.2^2 → u.2 ≠ 0 →
      Function.Injective (extend (z u.1) A y) := by
  have ho : ∀ᶠ k in 𝓝 (0:ℝ), Function.Injective (z k) :=
    FibReal.separate (b:=fun i k => z k i) hi (fun i => (continuous_apply i).continuousAt.comp hz)
  have he : ∀ᶠ u : ℝ × ℝ in 𝓝 ((0:ℝ),(0:ℝ)), ∀ i : I, i ≠ A →
      FibReal.sq (ray A i (z u.1)) ≠ u.2^2 := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : i = A
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    have hs : FibReal.sq (ray A i (z 0)) ≠ 0 := normSq_ne (sub_ne_zero.mpr (fun e => h (hi e)))
    have f : ContinuousAt (fun u : ℝ × ℝ => ray A i (z u.1)) (0,0) :=
      ((smooth_ray A i).continuous.tendsto (z 0)).comp (hz.tendsto.comp (continuous_fst.tendsto ((0:ℝ),(0:ℝ))))
    have hc : ContinuousAt (fun u : ℝ × ℝ => FibReal.sq (ray A i (z u.1)) - u.2^2) (0,0) :=
      (((f.fst.mul f.fst).add (f.snd.fst.mul f.snd.fst)).add
        (f.snd.snd.mul f.snd.snd)).sub (continuousAt_snd.pow 2)
    filter_upwards [hc.eventually_ne (by simpa using hs)] with u hu
    exact fun _ => sub_ne_zero.mp hu
  filter_upwards [he,(continuousAt_fst (p:=((0:ℝ),(0:ℝ)))).eventually ho] with u hu hik
  intro y hy hn
  have ne (i : I) : z u.1 A + y ≠ z u.1 i := by
    intro e
    have f : ray A i (z u.1) = y := by unfold ray;rw [←e];abel
    by_cases h : i = A
    · subst i
      have yy : y = 0 := f.symm.trans (sub_self _)
      rw [yy,FibReal.sq,dot_zero] at hy
      exact pow_ne_zero 2 hn hy.symm
    exact hu i h (by rw [f,hy])
  rintro (_|i) (_|j) e
  · rfl
  · exact (ne j e).elim
  · exact (ne i e.symm).elim
  · exact congrArg some (hik e)
end Split3.Gauge
