module

public import Parent
public import OctCount

@[expose] public section

noncomputable section
namespace Split3.Gauge
open FibReal Filter
open scoped Topology ContDiff

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq E]

abbrev X (I : Type) := I → V
abbrev Y (E : Type) := (E → ℝ) × V × V

def edge (G : E → I × I) (e : E) (p : X I) := p (G e).1 - p (G e).2
def ray (A B : I) (p : X I) := p B - p A

def torque (p : X I) (A B D : I) (v : X I) :=
  cross (ray A B p) (ray A B v) + cross (ray A D p) (ray A D v)

def system (G : E → I × I) (p : X I) (A B D : I) (ad : E) (kq : ℝ × X I) : Y E :=
  (fun e => FibReal.sq (edge G e kq.2) - (FibReal.sq (edge G e p) + if e = ad then 2*kq.1 else 0),
    kq.2 A - p A, torque p A B D (kq.2 - p))

def Rigid (G : E → I × I) (p : X I) (A : I) : Prop :=
  ∀ v, (∀ e, dot (edge G e p) (edge G e v) = 0) →
    ∃ a : V, ∀ i, ray A i v = cross a (ray A i p)

omit [Fintype I] [Fintype E] [DecidableEq E] in
theorem zero_kernel {G : E → I × I} {p v : X I} {A B D : I}
    (rig : Rigid G p A) (nd : ¬ Align (ray A B p) (ray A D p))
    (h : ∀ e, dot (edge G e p) (edge G e v) = 0)
    (a0 : v A = 0) (t0 : torque p A B D v = 0) : v = 0 := by
  obtain ⟨a,ha⟩ := rig v h
  have work (x : V) : dot a (cross x (cross a x)) = dot (cross a x) (cross a x) := by
    simp [dot,cross];ring
  have h0 := congrArg (dot a) t0
  rw [torque,ha B,ha D,dot_add,work,work,dot_zero] at h0
  have nn (x : V) : 0 ≤ dot x x :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have he (x y : V) (hs : dot x x + dot y y = 0) : x = 0 := by
    by_contra hn
    exact (dot_pos hn).not_ge (by linarith only [hs,nn y])
  have hB := he _ _ h0
  rw [add_comm] at h0
  have hD := he _ _ h0
  have az : a = 0 := by
    by_contra hn
    obtain ⟨l,hl⟩ := (align_iff_scalar hn).mp hB
    obtain ⟨m,hm⟩ := (align_iff_scalar hn).mp hD
    apply nd
    rw [hl,hm];unfold Align
    ext <;> simp [cross] <;> ring
  funext i
  have hi := ha i
  change v i = ((0,0,0) : V)
  simpa [az,ray,a0,cross] using hi

theorem smooth_system (G : E → I × I) (p : X I) (A B D : I) (ad : E) :
    ContDiff ℝ 1 (system G p A B D ad) := by
  have point (i : I) : ContDiff ℝ 1 (fun z : ℝ × X I => z.2 i) :=
    (contDiff_apply ℝ (fun _ : I => V) i).comp contDiff_snd
  have rel (i : I) : ContDiff ℝ 1 (fun z : ℝ × X I => ray A i (z.2-p)) :=
    ((point i).sub contDiff_const).sub ((point A).sub contDiff_const)
  have lin (i : I) (x : V) :
      ContDiff ℝ 1 (fun z : ℝ × X I => cross x (ray A i (z.2-p))) := by
    have d := rel i
    exact ((d.snd.snd.const_smul x.2.1).sub (d.snd.fst.const_smul x.2.2)).prodMk
      (((d.fst.const_smul x.2.2).sub (d.snd.snd.const_smul x.1)).prodMk
       ((d.snd.fst.const_smul x.1).sub (d.fst.const_smul x.2.1)))
  refine ContDiff.prodMk (contDiff_pi.mpr fun e => ?_) (((point A).sub contDiff_const).prodMk
    ((lin B _).add (lin D _)))
  have d : ContDiff ℝ 1 (fun z : ℝ × X I => edge G e z.2) :=
    (point (G e).1).sub (point (G e).2)
  have l : ContDiff ℝ 1 (fun z : ℝ × X I => if e = ad then 2*z.1 else 0) := by
    by_cases h : e = ad
    · simp only [h]; exact contDiff_const.mul contDiff_fst
    · simp only [h]; exact contDiff_const
  exact (((d.fst.mul d.fst).add (d.snd.fst.mul d.snd.fst)).add
    (d.snd.snd.mul d.snd.snd)).sub (contDiff_const.add l)

omit [Fintype I] [Fintype E] [DecidableEq E] in
theorem line_derivative {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (x v : Z) : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)

omit [DecidableEq E] in
theorem along {F : X I → Y E} {p v : X I} (d : DifferentiableAt ℝ F p)
    (h : fderiv ℝ F p v = 0) : HasDerivAt (fun t : ℝ => F (p+t • v)) 0 0 := by
  have hd : HasFDerivAt F (fderiv ℝ F p) (p+(0:ℝ) • v) := by simpa using d.hasFDerivAt
  have r := hd.comp_hasDerivAt 0 (line_derivative p v)
  rw [h] at r
  exact r

omit [Fintype I] [Fintype E] in
theorem regular_zero (G : E → I × I) (p : X I) (A B D : I) (ad : E) :
    system G p A B D ad (0,p) = 0 := by
  ext <;> simp [system,torque,ray,cross]

end Split3.Gauge
