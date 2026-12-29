module

public import MetricStep
public import Rigidity

@[expose] public section

noncomputable section
namespace Split3.Gauge
open FibReal Filter FibTree
open scoped Topology ContDiff
variable {I E : Type} [DecidableEq E] {G : E → I × I} {ad : E} {A B C D T : I}

variable [Fintype I] [Fintype E] {n : ℕ} {p : Branch n → X I}

/- One geometric step at common height h, for a whole family. -/
set_option maxHeartbeats 1500000 in
theorem grow_family (count : Fintype.card E+6 = 3*Fintype.card I)
    (inc : Incidence G ad A B C D T) (s : Pack n G A B C D T p) :
    ∀ᶠ h in 𝓝 (0:ℝ), h ≠ 0 → ∃ q : Branch (n+1) → X (Option I),
      Pack (n+1) (nextG G ad A B C D) none (some A) (some D) (some B) (some C) q ∧
      ∀ i j e, FibReal.sq (edge (nextG G ad A B C D) e (q i)) =
        tariff G ad A B C D (p j) h e := by
  let P := fun i => mkParent count inc (s.rig i) (s.piv i)
  choose c z rel using fun i => (P i).chart
  have zo (i) : z i 0 = p i := (rel i).1
  have ct (i) : ContinuousAt (z i) 0 := (rel i).2.1.continuousAt
  have ht (i) : (c i).aligned ↔ FibTree.aligned i.val = true := by
    have hu : (c i).u = ray A B ∘ z i := (rel i).2.2.2.1
    have hv : (c i).v = ray A C ∘ z i := (rel i).2.2.2.2.1
    rw [Chart.aligned,hu,hv,Function.comp_apply,Function.comp_apply,zo]
    exact s.state i
  let inv := fun i k => signature (z i k)
  have hi : Function.Injective (fun i => inv i 0) := by
    simpa only [inv,zo] using s.separate
  let ok := fun i k => Simple (P i).F k (z i k)
  have detect (i) k l (hk : ok i k) (hl : ok i l) (e : inv i k = inv i l) : k=l := by
    have dk := (P i).data k _ hk.1
    have dl := (P i).data l _ hl.1
    have w : (P i).w = ray A D := rfl
    have d := sig_dist e A D
    rw [←w,dk.2.2.1,dl.2.2.1] at d
    linarith only [d]
  obtain ⟨b,hb,hb'⟩ := common c inv ok
    (fun i => sig_cont.continuousAt.comp (ct i)) hi (fun i => (rel i).2.2.1) detect
  let a := fun j : Kid c => j.1.val.1
  let Q := fun h (j : Kid c) => place A (z (a j)) (c (a j)) h (b j h)
  let G' := nextG G ad A B C D
  have geo : ∀ᶠ h in 𝓝 (0:ℝ), ∀ j : Kid c, h ≠ 0 →
      Rigid G' (Q h j) none ∧ Function.Injective (Q h j) := by
    refine eventually_all.mpr fun j => ?_
    have kt : Tendsto (fun h => h*b j h) (𝓝 (0:ℝ)) (𝓝 0) := by
      simpa using (tendsto_id.mul (hb j).continuousAt.tendsto)
    have inj : Function.Injective (z (a j) 0) := by rw [zo]; exact s.inject _
    have pin := old_inj (ct (a j)) inj A
    have r := rigid_child count inc (s.rig (a j)) (s.piv (a j)) (rel (a j))
    filter_upwards [hb',kt.eventually r,(kt.prodMk_nhds tendsto_id).eventually pin]
      with h hh hr hx
    intro hn
    obtain ⟨_,ch,cr⟩ := (hh hn).2 j
    exact ⟨hr _ _ _ hn rfl ch cr,hx _ ch.2.2.2.1.1 hn⟩
  let e : Kid c ≃ Branch (n+1) := nextEquiv ht
  filter_upwards [hb',geo] with h hh geo'
  intro hn
  obtain ⟨hd,hall⟩ := hh hn
  have metric (i) (j) (f) : FibReal.sq (edge G' f (Q h i)) = tariff G ad A B C D (p j) h f :=
    (lengths_step (rel (a i)) (hall i).1 (hall i).2.1 f).trans (tariff_eq s inc (a i) j h f)
  refine ⟨Q h ∘ e.symm,⟨fun i => (geo' _ hn).1,
    fun i => (state_step (rel (a (e.symm i))) (hall _).2.1).1,?_,
    fun i => (geo' _ hn).2,?_,?_⟩,fun i j f => metric (e.symm i) j f⟩
  · intro i
    have he : FibTree.aligned i.val = (e.symm i).1.val.2 := by
      have ht' : FibTree.aligned (e (e.symm i)).val = (e.symm i).1.val.2 :=
        child_aligned ht (e.symm i)
      rwa [e.apply_symm_apply] at ht'
    rw [he]
    exact (state_step (rel (a (e.symm i))) (hall _).2.1).2
  · intro i j f
    exact (metric (e.symm i) (a (e.symm i)) f).trans (metric (e.symm j) (a (e.symm i)) f).symm
  · intro i j eq
    exact e.symm.injective (hd (sig_old eq))
end Split3.Gauge
