module

public import Triad
public import MetricStep

@[expose] public section

noncomputable section
namespace Split3.Gauge
open FibTree

variable {I E : Type} {G : E → I × I} {ad : E} {A B C D T : I} {n : ℕ}

namespace Triad
variable (t : Triad)

def turn (p : X I) (A : I) := fun j => t.R (ray A j p)

theorem turn_sub (p : X I) (A i j : I) :
    t.turn p A i - t.turn p A j = t.R (p i - p j) := by
  simp only [turn,ray,←map_sub,sub_sub_sub_cancel_right]

theorem rays (p : X I) (A i j : I) :
    ray i j (t.turn p A) = t.R (ray i j p) :=
  t.turn_sub p A j i

theorem edges (G : E → I × I) (p : X I) (A : I) (e : E) :
    edge G e (t.turn p A) = t.R (edge G e p) :=
  t.turn_sub p A _ _

theorem turn_injective {p : X I} (A : I) (hi : Function.Injective p) :
    Function.Injective (t.turn p A) := by
  intro i j h
  have he : p i-p A = p j-p A := t.inj h
  exact hi (sub_left_inj.mp he)

theorem turn_signature (p : X I) (A : I) : signature (t.turn p A) = signature p := by
  apply Prod.ext
  · funext i j
    simp only [signature,FibReal.sq,t.rays,t.scalar]
  · funext i j k l
    simp only [signature,t.rays,t.direct,t.scalar]

theorem turn_rigid {p : X I} (hr : Rigid G p A) : Rigid G (t.turn p A) A := by
  intro v hv
  let w := fun i => t.back (v i)
  have he (i j : I) : t.R (w i - w j) = v i - v j := by
    rw [map_sub,t.right,t.right]
  have hw (e : E) : dot (edge G e p) (edge G e w) = 0 := by
    rw [← t.scalar,← t.edges G p A,show t.R (edge G e w) = edge G e v from he _ _]
    exact hv e
  obtain ⟨a,ha⟩ := hr w hw
  refine ⟨t.R a,fun i => ?_⟩
  rw [t.rays,t.direct,←ha]
  exact (he _ _).symm

theorem turn_pivot {p : X I}
    (h : Pivot (ray A B p) (ray A C p) (ray A D p) (ray A T p)) :
    Pivot (ray A B (t.turn p A)) (ray A C (t.turn p A)) (ray A D (t.turn p A))
      (ray A T (t.turn p A)) := by
  constructor <;> simp only [t.rays,t.scalar,t.aligned]
  · exact h.axial
  · exact h.trans
  · exact h.radii
  · exact h.pair
  · exact h.rp
  · exact h.rq
  · exact h.sp
  · exact h.sq
  · exact h.alt

end Triad

theorem turnPack {p : Branch n → X I} (s : Pack n G A B C D T p)
    (inc : Incidence G ad A B C D T) :
    ∃ q : Branch n → X I, Pack n G A B C D T q ∧ (∀ i, signature (q i) = signature (p i)) ∧
      ∃ b d : ℝ, 0 < b ∧ 0 < d ∧ ∀ i, q i A = 0 ∧ q i B = (b,0,0) ∧ q i D = (0,d,0) := by
  let t (i : Branch n) := Triad.make (s.piv i).nonzero.1
    (s.piv i).nonzero.2.2.1 (s.piv i).rp
  let q := fun i => (t i).turn (p i) A
  have hs (i) : signature (q i) = signature (p i) := (t i).turn_signature _ _
  refine ⟨q,?_,hs,?_⟩
  · refine ⟨fun i => (t i).turn_rigid (s.rig i), fun i => (t i).turn_pivot (s.piv i),
      ?_,fun i => (t i).turn_injective _ (s.inject i),?_,?_⟩
    · intro i
      simp only [q,Triad.rays,Triad.aligned,s.state]
    · intro i j e
      simp only [q,Triad.edges,FibReal.sq,Triad.scalar]
      exact s.shared i j e
    · intro i j he
      exact s.separate ((hs i).symm.trans (he.trans (hs j)))
  · have exists_b (m : ℕ) : ∃ _ : Branch m, True := by
      induction m with
      | zero => exact ⟨seedEquiv (true,true,true,true),trivial⟩
      | succ k ih =>
        obtain ⟨j,_⟩ := ih
        exact ⟨⟨Path.W j.val true,by simpa [valid] using j.property⟩,trivial⟩
    obtain ⟨j,_⟩ := exists_b n
    refine ⟨Triad.mag (ray A B (p j)), Triad.mag (ray A D (p j)),
      Triad.mag_pos (s.piv j).nonzero.1, Triad.mag_pos (s.piv j).nonzero.2.2.1,?_⟩
    intro i
    have common {e : E} {v : I} (h : Touch G e A v) :
        Triad.mag (ray A v (p j)) = Triad.mag (ray A v (p i)) := by
      apply congrArg Real.sqrt
      change FibReal.sq _ = FibReal.sq _
      rw [←h.sq,←h.sq,s.shared j i e]
    obtain ⟨e,_,h⟩ := inc.ab
    rw [common h,common inc.release]
    exact ⟨by simp [q,Triad.turn,ray],Triad.frame (s.piv i).nonzero.1
      (s.piv i).nonzero.2.2.1 (s.piv i).rp⟩

end Split3.Gauge
