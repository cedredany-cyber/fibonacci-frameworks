module

public import Gauge

@[expose] public section

noncomputable section
namespace Split3.Gauge
open FibReal Filter
open scoped Topology ContDiff

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq E]

set_option maxHeartbeats 1500000 in
theorem derivative (G : E → I × I) (p : X I) (A B D : I) (ad : E)
    (k : ℝ) (q : X I) (z : ℝ) (v : X I) :
    fderiv ℝ (system G p A B D ad) (k,q) (z,v) =
    ((fun e => 2 * dot (edge G e q) (edge G e v) - (if e = ad then 2*z else 0)),
      v A, torque p A B D v) := by
  let F := system G p A B D ad
  have hd : HasFDerivAt F (fderiv ℝ F (k,q)) ((k,q)+(0:ℝ) • (z,v)) := by
    simpa using ((smooth_system G p A B D ad).differentiable one_ne_zero (k,q)).hasFDerivAt
  have proj {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] (l : Y E →L[ℝ] M) :
      HasDerivAt (fun t : ℝ => l (F ((k,q)+t • (z,v)))) (l (fderiv ℝ F (k,q) (z,v))) 0 :=
    by
      have hz := hd.comp_hasDerivAt 0 (line_derivative (k,q) (z,v))
      have hp := l.hasFDerivAt.comp_hasDerivAt 0 hz
      exact hp
  refine Prod.ext (funext fun e => ?_) (Prod.ext ?_ ?_)
  · let l : Y E →L[ℝ] ℝ := (ContinuousLinearMap.proj e).comp (ContinuousLinearMap.fst ℝ (E→ℝ) (V×V))
    have h0 := proj l
    have line (t : ℝ) : edge G e (q+t • v) = edge G e q + t • edge G e v := by
      simp only [edge,Pi.add_apply,Pi.smul_apply,smul_sub];abel
    let d := 2 * dot (edge G e q) (edge G e v) - (if e = ad then 2*z else 0)
    have fline : (fun t : ℝ => l (F ((k,q)+t • (z,v)))) =
        (fun t : ℝ => l (F (k,q)) + (t*d + t^2 * dot (edge G e v) (edge G e v))) := by
      funext t
      change FibReal.sq (edge G e (q+t • v)) -
        (FibReal.sq (edge G e p) + if e=ad then 2*(k+t*z) else 0) =
        FibReal.sq (edge G e q) - (FibReal.sq (edge G e p) + if e=ad then 2*k else 0) + _
      rw [line]
      simp only [d,FibReal.sq,add_dot,dot_add,smul_dot,dot_smul,symmDot (edge G e v) (edge G e q)]
      split <;> ring
    rw [fline] at h0
    have dd := (((hasDerivAt_id' (0:ℝ)).mul_const d).fun_add
      (((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const (dot (edge G e v) (edge G e v)))).const_add (l (F (k,q)))
    have eq := h0.unique dd
    norm_num at eq
    exact eq
  · let l : Y E →L[ℝ] V := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ (E→ℝ) (V×V))
    have ht := proj l
    have eq : (fun t : ℝ => l (F ((k,q)+t • (z,v)))) = (fun t : ℝ => q A-p A+t • v A) := by
      funext t
      change q A + t • v A - p A = q A-p A+t • v A
      abel
    rw [eq] at ht
    exact ht.unique (line_derivative _ _)
  · let l : Y E →L[ℝ] V := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ (E→ℝ) (V×V))
    have ht := proj l
    have eq : (fun t : ℝ => l (F ((k,q)+t • (z,v)))) =
        (fun t : ℝ => torque p A B D (q-p) + t • torque p A B D v) := by
      funext t
      change torque p A B D (q+t • v-p) = _
      ext <;> simp [torque,cross,ray] <;> ring
    rw [eq] at ht
    exact ht.unique (line_derivative _ _)
end Split3.Gauge
