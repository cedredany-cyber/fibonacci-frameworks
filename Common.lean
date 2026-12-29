module

public import Ranked

@[expose] public section

noncomputable section
namespace FibReal
open Filter Set Split3
open scoped Topology ContDiff

variable {I Z : Type*} [Finite I]
variable [NormedAddCommGroup Z]

abbrev Tag (p : I → Chart) := {q : I × Bool // q.2 = true ∨ (p q.1).aligned}
abbrev Kid (p : I → Chart) := Tag p × Bool

/-- All finite parent charts can share the same h. z is the measured
    old configuration in a common slice. Its value need only be continuous
    at k=0 and determine the deleted squared distance. Good can require
    old-vertex separation, a valid measurement chart and domain restrictions. -/
theorem common (p : I → Chart) (z : I → ℝ → Z) (Good : I → ℝ → Prop)
    (hz : ∀ i, ContinuousAt (z i) 0)
    (hi : Function.Injective (fun i => z i 0))
    (ok : ∀ i, ∀ᶠ k in 𝓝 (0:ℝ), Good i k)
    (hd : ∀ i k l, Good i k → Good i l → z i k = z i l → k = l) :
    ∃ b : Kid p → ℝ → ℝ, (∀ j, ContDiffAt ℝ 1 (b j) 0) ∧
    ∀ᶠ h in 𝓝 (0:ℝ), h ≠ 0 →
    Function.Injective (fun j => z j.1.val.1 (h*b j h)) ∧
    ∀ j, Good j.1.val.1 (h*b j h) ∧
      (p j.1.val.1).Child j.1.val.2 h (b j h) ∧
      (p j.1.val.1).Regular h (b j h) := by
  choose a ha he using fun i : Tag p =>
    (p i.val.1).regular_paths i.val.2 i.property
  let b := fun j : Kid p => a j.1 j.2
  have hc (j) : ContDiffAt ℝ 1 (b j) 0 := ha _ _
  have kt (j) : Tendsto (fun h => h*b j h) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mul (hc j).continuousAt.tendsto)
  have zg (j : Kid p) :
      Tendsto (fun h => z j.1.val.1 (h*b j h)) (𝓝 (0:ℝ)) (𝓝 (z j.1.val.1 0)) :=
    (hz j.1.val.1).tendsto.comp (kt j)
  have go : ∀ᶠ h in 𝓝 (0:ℝ), ∀ j : Kid p, Good j.1.val.1 (h*b j h) :=
    eventually_all.mpr fun j => (kt j).eventually (ok _)
  have dis : ∀ᶠ h in 𝓝 (0:ℝ), ∀ j l : Kid p, z j.1.val.1 (h*b j h) =
      z l.1.val.1 (h*b l h) → j.1.val.1 = l.1.val.1 := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
    by_cases h : j.1.val.1 = l.1.val.1
    · exact Eventually.of_forall fun _ _ => h
    have d : z j.1.val.1 0 - z l.1.val.1 0 ≠ 0 := sub_ne_zero.mpr (fun e => h (hi e))
    filter_upwards [((zg j).sub (zg l)).eventually_ne d] with u hu
    exact fun e => (sub_ne_zero.mp hu e).elim
  refine ⟨b,hc,?_⟩
  filter_upwards [eventually_all.mpr he,go,dis] with h hh hg hl
  intro hn
  refine ⟨?_,fun j => ⟨hg j, ((hh j.1 hn).2 j.2)⟩⟩
  rintro ⟨⟨⟨i,t⟩,ht⟩,s⟩ ⟨⟨⟨i',t'⟩,ht'⟩,s'⟩ hzz
  let j : Kid p := (⟨(i,t),ht⟩,s)
  have e : i = i' := hl j (⟨(i',t'),ht'⟩,s') hzz
  subst i'
  let l : Kid p := (⟨(i,t'),ht'⟩,s')
  have e₁ : b j h = b l h := mul_left_cancel₀ hn (hd i _ _ (hg j) (hg l) hzz)
  have c₁ : (p i).Child t h (b j h) := ((hh j.1 hn).2 j.2).1
  have c₂ : (p i).Child t' h (b j h) := by
    rw [e₁];exact ((hh l.1 hn).2 l.2).1
  have eq : t = true ↔ t' = true :=
    c₁.2.2.2.2.2.2.2.symm.trans c₂.2.2.2.2.2.2.2
  have htq : t = t' := by cases t <;> cases t' <;> simp_all only [Bool.false_eq_true,iff_false,
      iff_true, not_true_eq_false]
  subst t'
  have es : s = s' := (hh j.1 hn).1 e₁
  subst s'
  rfl
end FibReal
