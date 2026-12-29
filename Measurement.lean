module

public import UniformLift
public import Persistence

@[expose] public section

noncomputable section
namespace FibLift
open Filter Set Finset
open scoped Topology ContDiff
variable {K I J B C : Type} [Fintype K] [Fintype I] [Fintype B] [Fintype C]
structure Data (K I J B C : Type) where
  a : J → I
  pin : C → J × K
  src : B → I
  dst : B → I
  s : I → I → ℝ
  sym : ∀ i j, s i j = s j i
namespace Data
variable (G : Data K I J B C)

def E (i j : I) := ∃ b, (G.src b = i ∧ G.dst b = j) ∨ (G.src b = j ∧ G.dst b = i)

def Framed (x : I → V K) := ∀ c, x (G.a (G.pin c).1) (G.pin c).2 = 0

def resid (t : ℝ) (x y : V K) (s : ℝ) := len x y - s * den t x * den t y
def F (p : ℝ × (I → V K)) : B ⊕ C → ℝ
 | .inl b => resid p.1 (p.2 (G.src b)) (p.2 (G.dst b)) (G.s (G.src b) (G.dst b))
 | .inr c => p.2 (G.a (G.pin c).1) (G.pin c).2

theorem smooth (p : ℝ × (I → V K)) : ContDiffAt ℝ 1 G.F p := by
  have hc (i : I) (k : K) :
      ContDiffAt ℝ 1 (fun q : ℝ × (I → V K) => q.2 i k) p :=
    contDiffAt_pi.mp (contDiffAt_pi.mp contDiffAt_snd i) k
  have hn (i : I) : ContDiffAt ℝ 1 (fun q : ℝ × (I → V K) => den q.1 (q.2 i)) p :=
    contDiffAt_const.add (contDiffAt_fst.mul (ContDiffAt.sum fun k _ => (hc i k).mul (hc i k)))
  apply contDiffAt_pi.mpr
  intro b
  cases b with
  | inl b =>
    let d := fun k => (hc (G.src b) k).sub (hc (G.dst b) k)
    unfold F resid len dp
    exact (ContDiffAt.sum (fun k _ => (d k).mul (d k))).sub
      ((contDiffAt_const.mul (hn (G.src b))).mul (hn (G.dst b)))
  | inr c => exact hc _ _

omit [Fintype I] [Fintype B] [Fintype C] in
theorem rate {f : ℝ → V K} {v : V K}
    (hv : ∀ k, HasDerivAt (fun z => f z k) (v k) 0) :
    HasDerivAt (fun z => dp (f z) (f z)) (2*dp (f 0) v) 0 := by
  have h := HasDerivAt.fun_sum (u:=univ) (fun k _ => (hv k).fun_mul (hv k))
  have he : (∑ k, (v k * f 0 k + f 0 k * v k)) = 2*dp (f 0) v := by
    unfold dp
    rw [mul_sum]; apply sum_congr rfl
    intro k _; ring
  exact he ▸ h

def raw (x v : I → V K) (t : ℝ) : B ⊕ C → ℝ
 | .inl b =>
   let i := G.src b
   let j := G.dst b
   2 * (dp (x i - x j) (v i - v j) -
       t * G.s i j * (dp (x i) (v i) * den t (x j) + dp (x j) (v j) * den t (x i)))
 | .inr c => v (G.a (G.pin c).1) (G.pin c).2

omit [Fintype I] [Fintype B] [Fintype C] in
theorem rate_F (x v : I → V K) (t : ℝ) (b : B ⊕ C) :
    HasDerivAt (fun z : ℝ => G.F (t,x + z • v) b) (G.raw x v t b) 0 := by
  let f (i : I) (z : ℝ) := (x + z • v) i
  have hc (i : I) (k : K) : HasDerivAt (fun z => f i z k) (v i k) 0 := by
    simpa [f] using (((hasDerivAt_id' (0:ℝ)).mul_const (v i k)).const_add (x i k))
  have hn (i : I) :
      HasDerivAt (fun z => den t (f i z)) (t*(2*dp (x i) (v i))) 0 := by
    have hh := ((rate (f:=f i) (v:=v i) (hc i)).const_mul t).const_add 1
    have hf : f i 0 = x i := by simp [f]
    rw [hf] at hh
    exact hh
  cases b with
  | inr c => exact hc _ _
  | inl b =>
    let i := G.src b
    let j := G.dst b
    have hd := rate (f:=fun z => f i z - f j z) (v:=v i-v j) (fun k => (hc i k).fun_sub (hc j k))
    have hh := hd.fun_sub (((hn i).const_mul (G.s i j)).fun_mul (hn j))
    have hf (l : I) : f l 0 = x l := by simp [f]
    simp only [hf] at hh
    unfold raw
    dsimp only
    convert hh using 1
    · rfl
    simp only [i,j]
    ring

theorem derivative (x v : I → V K) (t : ℝ) :
    fderiv ℝ (fun y => G.F (t,y)) x v = G.raw x v t := by
  let g := fun z : ℝ => x + z • v
  have hg : HasDerivAt g v 0 := by
    simpa [g] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have he : g 0 = x := by simp [g]
  have hF := ((G.smooth (t,x)).comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
    one_ne_zero
  have h : HasFDerivAt (fun y => G.F (t,y)) (fderiv ℝ (fun y => G.F (t,y)) x) (g 0) := by
    rw [he]; exact hF.hasFDerivAt
  have d := h.comp_hasDerivAt (0:ℝ) hg
  funext b
  let pr : (B ⊕ C → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj b
  exact (pr.hasFDerivAt.comp_hasDerivAt 0 d).unique (G.rate_F x v t b)
end Data
end FibLift
