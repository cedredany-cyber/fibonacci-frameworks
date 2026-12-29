module

public import GaugeDerivative

@[expose] public section

noncomputable section
namespace Split3.Gauge
open FibReal Filter
open scoped Topology ContDiff

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq E]

set_option maxHeartbeats 1500000 in
theorem simple {G : E → I × I} {p : X I} {A B D : I} (ad : E)
    (count : Fintype.card E + 6 = 3 * Fintype.card I)
    (rig : Rigid G p A) (nd : ¬ Align (ray A B p) (ray A D p)) :
    Simple (system G p A B D ad) 0 p := by
  refine ⟨regular_zero G p A B D ad,(smooth_system G p A B D ad).contDiffAt,?_⟩
  let L := fderiv ℝ (fun q => system G p A B D ad (0,q)) p
  have hi : Function.Injective L.toLinearMap := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro v hv
    change fderiv ℝ (fun q => system G p A B D ad (0,q)) p v = 0 at hv
    rw [fiber_deriv (F := system G p A B D ad) (t := 0)
      (x := p) (smooth_system G p A B D ad).contDiffAt] at hv
    change fderiv ℝ (system G p A B D ad) (0,p) (0,v) = 0 at hv
    rw [derivative] at hv
    refine zero_kernel rig nd ?_ (congrArg (fun y : Y E => y.2.1) hv)
      (congrArg (fun y : Y E => y.2.2) hv)
    intro e
    have hh := congrFun (congrArg Prod.fst hv) e
    change 2*dot (edge G e p) (edge G e v) - (if e = ad then 2*0 else 0) = 0 at hh
    simpa using hh
  have fin : Module.finrank ℝ (X I) = Module.finrank ℝ (Y E) := by
    simp [X,Y,V,Module.finrank_pi_fintype,Module.finrank_prod,Module.finrank_self]
    omega
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap) fin).mp hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩


def Touch (G : E → I × I) (e : E) (i j : I) := G e = (i,j) ∨ G e = (j,i)
def Fixed (G : E → I × I) (ad : E) (i j : I) := ∃ e, e ≠ ad ∧ Touch G e i j

structure Incidence (G : E → I × I) (ad : E) (A B C D T : I) : Prop where
  release : Touch G ad A D
  ab : Fixed G ad A B
  ac : Fixed G ad A C
  at' : Fixed G ad A T
  bd : Fixed G ad B D
  cd : Fixed G ad C D
  bt : Fixed G ad B T
  ct : Fixed G ad C T

variable {G : E → I × I} {ad : E} {A B C D T i j : I} {p q : X I}

omit [Fintype I] [Fintype E] [DecidableEq E] in
theorem Touch.sq {e : E} (h : Touch G e i j) (q : X I) :
    FibReal.sq (edge G e q) = FibReal.sq (ray i j q) := by
  rcases h with h | h
  · simp [edge,h,ray,FibReal.sq,sub_dot,dot_sub];ring
  · simp [edge,h,ray]

omit [Fintype I] [Fintype E] in
theorem measure {e : E} {k : ℝ} (hz : system G p A B D ad (k,q) = 0)
    (h : Touch G e i j) :
    FibReal.sq (ray i j q) = FibReal.sq (ray i j p) + (if e=ad then 2*k else 0) := by
  have he := congrFun (congrArg Prod.fst hz) e
  change FibReal.sq (edge G e q) - (FibReal.sq (edge G e p) +
    if e=ad then 2*k else 0) = 0 at he
  rw [h.sq,h.sq] at he
  exact sub_eq_zero.mp he

omit [Fintype I] [Fintype E] [DecidableEq E] in
theorem distinct_axes {u v w t : V} (hp : Pivot u v w t) : ¬ Align u w := by
  intro ha
  obtain ⟨r,hr⟩ := (align_iff_scalar hp.nonzero.1).mp ha
  have hh := hp.rp
  rw [hr,dot_smul] at hh
  have hz := (mul_eq_zero.mp hh).resolve_right (normSq_ne hp.nonzero.1)
  exact hp.nonzero.2.2.1 (by rw [hr,hz,zero_smul])

omit [Fintype E] [DecidableEq E] in
theorem smooth_ray (A B : I) : ContDiff ℝ 1 (ray A B : X I → V) :=
  (contDiff_apply ℝ (fun _ : I => V) B).sub (contDiff_apply ℝ (fun _ : I => V) A)

set_option maxHeartbeats 1500000 in
def mkParent (count : Fintype.card E + 6 = 3 * Fintype.card I)
    (inc : Incidence G ad A B C D T) (rig : Rigid G p A)
    (piv : Pivot (ray A B p) (ray A C p) (ray A D p) (ray A T p)) :
    Parent (X I) (Y E) where
  x := p
  F := system G p A B D ad
  u := ray A B
  v := ray A C
  w := ray A D
  t := ray A T
  U := (smooth_ray A B).contDiffAt
  Vv := (smooth_ray A C).contDiffAt
  W := (smooth_ray A D).contDiffAt
  T := (smooth_ray A T).contDiffAt
  piv := piv
  reg := simple ad count rig (distinct_axes piv)
  data := by
    intro k q hz
    have same {i j : I} (h : Fixed G ad i j) :
        FibReal.sq (ray i j q) = FibReal.sq (ray i j p) := by
      obtain ⟨e,he,ht⟩ := h
      simpa [he] using measure hz ht
    have diff {i j : I} (h : Fixed G ad i j) (ort : dot (ray A i p) (ray A j p) = 0) :
        FibReal.sq (ray A j q - ray A i q) =
          FibReal.sq (ray A j p) + FibReal.sq (ray A i p) := by
      have sub (s : X I) : ray A j s - ray A i s = ray i j s := by unfold ray;abel
      rw [sub,same h,← sub p,sqSub,symmDot,ort,mul_zero,sub_zero]
    exact ⟨same inc.ab,same inc.ac,by simpa using measure hz inc.release,same inc.at',
      diff inc.bd piv.rp,diff inc.cd piv.sp,diff inc.bt piv.rq,diff inc.ct piv.sq⟩


end Split3.Gauge
