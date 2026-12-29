module

public import ChildGraph
public import Fibre

@[expose] public section

noncomputable section
namespace Split3.Gauge
open FibReal Filter
open scoped Topology ContDiff

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq E]
variable {G : E → I × I} {ad : E} {A B C D T i j : I} {p q : X I}

def around (q : X I) (A : I) (a : V) : X I := fun i => cross a (ray A i q)

omit [Fintype I] [Fintype E] [DecidableEq E] in
theorem cross_diff (a x y : V) : cross a x - cross a y = cross a (x-y) := by
  ext <;> simp [cross] <;> ring

omit [Fintype I] [Fintype E] [DecidableEq E] in
theorem edge_rot (G : E → I × I) (q : X I) (A : I) (a : V) (e : E) :
    edge G e (around q A a) = cross a (edge G e q) := by
  simp only [edge,around,ray,cross_diff,sub_sub_sub_cancel_right]

omit [Fintype I] [Fintype E] [DecidableEq E] in
theorem ray_sub (A i j : I) (q : X I) : ray A i q - ray A j q = q i - q j := by
  simp only [ray,sub_sub_sub_cancel_right]

omit [Fintype I] [Fintype E] [DecidableEq E] in
theorem torq_sub (p : X I) (A B D : I) (v w : X I) :
    torque p A B D (v-w) = torque p A B D v - torque p A B D w := by
  have line (i : I) : ray A i (v-w) = ray A i v - ray A i w := by
    simp only [ray,Pi.sub_apply];abel
  rw [torque,torque,torque,line,line,←cross_diff,←cross_diff]
  abel

def linTorq (p q : X I) (A B D : I) : V →ₗ[ℝ] V where
  toFun := fun a => torque p A B D (around q A a)
  map_add' := by
    intro x y
    have e : around q A (x+y) = around q A x + around q A y := by
      ext <;> simp [around,cross] <;> ring
    rw [e]
    ext <;> simp [torque,cross,ray] <;> ring
  map_smul' := by
    intro r x
    have e : around q A (r • x) = r • around q A x := by
      ext <;> simp [around,cross] <;> ring
    rw [e]
    ext <;> simp [torque,cross,ray] <;> ring

set_option maxHeartbeats 1500000 in
theorem gauge_rotation {k : ℝ} (hs : Simple (system G p A B D ad) k q)
    (nd : ¬ Align (ray A B q) (ray A C q)) (v : X I) :
    ∃ a : V, torque p A B D (v-around q A a) = 0 := by
  have hi : Function.Injective (linTorq p q A B D) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro a ha
    have hz : around q A a = 0 := by
      apply hs.2.2.injective
      rw [map_zero,fiber_deriv hs.2.1]
      change fderiv ℝ (system G p A B D ad) (k,q) (0,around q A a) = 0
      rw [derivative]
      refine Prod.ext (funext fun e => ?_) (Prod.ext ?_ ha)
      · change 2*dot (edge G e q) (edge G e (around q A a)) - (if e=ad then 2*0 else 0) = 0
        simp [edge_rot,Oct.rot_zero]
      · change around q A a A = ((0,0,0) : V)
        simp [around,ray,cross]
    by_contra hn
    obtain ⟨l,hl⟩ := (align_iff_scalar hn).mp (show Align a (ray A B q) from congrFun hz B)
    obtain ⟨m,hm⟩ := (align_iff_scalar hn).mp (show Align a (ray A C q) from congrFun hz C)
    apply nd
    rw [hl,hm];unfold Align
    ext <;> simp [cross] <;> ring
  obtain ⟨a,ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=linTorq p q A B D) rfl).mp hi (torque p A B D v)
  exact ⟨a,by rw [torq_sub];exact sub_eq_zero.mpr ha.symm⟩

end Split3.Gauge
