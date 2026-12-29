module

public import SplitRank
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/- The explicit octahedron witnesses. Labels are in order 1,4,2,3,5
   after the centre 0 has been fixed. -/
noncomputable section
namespace Split3.Oct

def sig (b : Bool) : ℝ := if b then 1 else -1
theorem sig_sq (b : Bool) : sig b ^ 2 = 1 := by cases b <;> norm_num [sig]
theorem sig_inj : Function.Injective sig := by
  intro i j
  cases i <;> cases j <;> norm_num [sig]

def i (b : Bool) : ℝ := if b then 1 else 3
def j (b s : Bool) : ℝ := sig s * (if b then 2 else 4)
def r (b : Bool) : ℝ := if b then 3 else 1
def l (b : Bool) : ℝ := if b then 4 else 2
def delta (b s : Bool) : ℝ := -i b * j b s
def f (b s : Bool) : ℝ := -(i b+j b s)/2
def g2 (b s : Bool) : ℝ := 1024 + delta b s - f b s ^2
def g (b s : Bool) : ℝ := Real.sqrt (g2 b s)
def y (b s : Bool) (x : ℝ) : ℝ := (delta b s - x^2)/(2*g b s)
def z (b s : Bool) (x : ℝ) (t : Bool) : ℝ := sig t * Real.sqrt (x^2-y b s x^2)
def first (b : Bool) : V := (i b,0,0)
def second (b s : Bool) : V := (j b s,0,0)
def lateral (b s : Bool) (x : ℝ) (t : Bool) : V := (0,y b s x,z b s x t)
def opposite (b s : Bool) : V := (f b s,g b s,0)

variable (b s m n : Bool)

theorem basic :
    (31:ℝ)^2 < g2 b s ∧ i b ≠ 0 ∧ j b s ≠ 0 ∧ i b ≠ j b s ∧
    i b^2 ≠ j b s^2 ∧ r b^2 ≠ l b^2 := by
  cases b <;> cases s <;> norm_num [g2,delta,f,i,j,r,l,sig]

theorem g_sq : g b s^2 = g2 b s := by
  have hh := (basic b s).1
  exact Real.sq_sqrt (by linarith)

theorem g_ne : g b s ≠ 0 := by
  intro hz
  have h := g_sq b s
  rw [hz] at h
  linarith [(basic b s).1]

theorem y_id (x : ℝ) : 2*g b s*y b s x = delta b s - x^2 := by
  have hg := g_ne b s
  unfold y;field_simp

theorem transverse_pos (x : ℝ) (hx : x = r b ∨ x = l b) :
    0 < x^2-y b s x^2 := by
  have h : (delta b s - x^2)^2 < 4*g2 b s*x^2 := by
    rcases hx with rfl|rfl <;> cases b <;> cases s <;>
      norm_num [g2,delta,i,j,r,l,sig,f]
  rw [← g_sq, ← y_id] at h
  apply pos_of_mul_pos_right (a:=(2*g b s)^2) _ (sq_nonneg _)
  linarith only [h]

theorem radial (x : ℝ) (hx : x = r b ∨ x = l b) (t : Bool) :
    y b s x^2 + z b s x t^2 = x^2 ∧ z b s x t ≠ 0 := by
  have hn := transverse_pos b s x hx
  have hz : z b s x t^2 = x^2-y b s x^2 := by
    unfold z
    rw [mul_pow,sig_sq,one_mul,Real.sq_sqrt hn.le]
  exact ⟨by linarith, fun he => by rw [he] at hz; linarith⟩

theorem no_double :
    y b s (r b) * z b s (l b) n ≠ z b s (r b) m * y b s (l b) := by
  intro he
  have hu := (radial b s (r b) (Or.inl rfl) m).1
  have hv := (radial b s (l b) (Or.inr rfl) n).1
  have h1 := congrArg (fun q : ℝ => q^2) he
  have h2 : (delta b s - r b^2)^2 * l b^2 ≠ (delta b s - l b^2)^2 * r b^2 := by
    cases b <;> cases s <;> norm_num [delta,i,j,r,l,sig]
  apply h2
  rw [← y_id,← y_id,← hu,← hv]
  linear_combination (2*g b s)^2 * h1

theorem lateral_dot :
    y b s (r b) * y b s (l b) + z b s (r b) m * z b s (l b) n ≠ 0 := by
  intro he
  have hu := (radial b s (r b) (Or.inl rfl) m).1
  have hv := (radial b s (l b) (Or.inr rfl) n).1
  have h1 : (y b s (r b) * y b s (l b))^2 = (z b s (r b) m * z b s (l b) n)^2 := by
    rw [show y b s (r b) * y b s (l b) = -(z b s (r b) m * z b s (l b) n) by linarith]
    ring
  have h2 : (delta b s - r b^2)^2*l b^2 + (delta b s - l b^2)^2*r b^2 ≠
      4*g2 b s*r b^2*l b^2 := by
    cases b <;> cases s <;> norm_num [g2,delta,i,j,r,l,sig,f]
  apply h2
  rw [← g_sq,← y_id,← y_id,← hu,← hv]
  linear_combination (2*g b s)^2 * h1

theorem aligned : Align (first b) (second b s) := by
  unfold Align
  ext <;> simp [first,second,cross]

theorem unaligned :
    ¬ Align (lateral b s (r b) m) (lateral b s (l b) n) := by
  intro he
  exact no_double b s m n (sub_eq_zero.mp (congrArg Prod.fst he))

theorem local_pivot :
    Pivot (first b) (second b s) (lateral b s (r b) m) (lateral b s (l b) n) := by
  obtain ⟨_,hi,hj,_,h₁,h₂⟩ := basic b s
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [dot,first,second] using (mul_ne_zero hi hj)
  · simpa [dot,lateral] using lateral_dot b s m n
  · simpa [dot,first,second,sq] using h₁
  · have hu := (radial b s (r b) (Or.inl rfl) m).1
    have hv := (radial b s (l b) (Or.inr rfl) n).1
    intro he
    apply h₂
    simpa [dot,lateral,←sq,hu,hv] using he
  · simp [first,lateral,dot]
  · simp [first,lateral,dot]
  · simp [second,lateral,dot]
  · simp [second,lateral,dot]
  · exact iff_of_true (aligned b s) (unaligned b s m n)

end Split3.Oct
