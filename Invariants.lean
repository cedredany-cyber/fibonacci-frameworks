module

public import GaugeSystem
public import FibFinite

@[expose] public section

noncomputable section
namespace Split3.Gauge
open FibReal Filter
open scoped Topology ContDiff
variable {I : Type} [Fintype I]

def signature (p : X I) : (I → I → ℝ) × (I → I → I → I → ℝ) :=
  (fun i j => FibReal.sq (ray i j p),
   fun a i j k => dot (cross (ray a i p) (ray a j p)) (ray a k p))

theorem sig_cont : Continuous (signature (I:=I)) := by
  have r (i j : I) := (smooth_ray i j).continuous
  have d {f g : X I → V} (u : Continuous f) (v : Continuous g) :
      Continuous (fun p => dot (f p) (g p)) :=
    ((u.fst.mul v.fst).add (u.snd.fst.mul v.snd.fst)).add (u.snd.snd.mul v.snd.snd)
  refine Continuous.prodMk (continuous_pi fun i => continuous_pi fun j => d (r i j) (r i j))
    (continuous_pi fun a => continuous_pi fun i => continuous_pi fun j => continuous_pi fun k => ?_)
  refine d ?_ (r a k)
  have f := r a i
  have g := r a j
  exact ((f.snd.fst.mul g.snd.snd).sub (f.snd.snd.mul g.snd.fst)).prodMk
    (((f.snd.snd.mul g.fst).sub (f.fst.mul g.snd.snd)).prodMk
     ((f.fst.mul g.snd.fst).sub (f.snd.fst.mul g.fst)))

omit [Fintype I] in
theorem sig_dist {p q : X I} (h : signature p = signature q) (i j : I) :
    FibReal.sq (ray i j p) = FibReal.sq (ray i j q) :=
  congrFun (congrFun (congrArg Prod.fst h) i) j

omit [Fintype I] in
theorem sig_vol {p q : X I} (h : signature p = signature q) (a i j k : I) :
    dot (cross (ray a i p) (ray a j p)) (ray a k p) =
    dot (cross (ray a i q) (ray a j q)) (ray a k q) :=
  congrFun (congrFun (congrFun (congrFun (congrArg Prod.snd h) a) i) j) k
end Split3.Gauge
