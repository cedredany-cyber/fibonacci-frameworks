module

public import Common

@[expose] public section

noncomputable section
namespace FibReal
open Filter Set Split3
open scoped Topology ContDiff

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def sq (u : V) := dot u u

/-- The measured parent system, in any motion slice. Residual F includes
    the old edges, with AD² changed by 2k. Extra old edges are arbitrary.
    The eight conditions are the actual radial and cross-edge distances.
    The four vector maps are relative to A and do not depend on k. -/
structure Parent (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  x : X
  F : ℝ × X → Y
  u : X → V
  v : X → V
  w : X → V
  t : X → V
  U : ContDiffAt ℝ 1 u x
  Vv : ContDiffAt ℝ 1 v x
  W : ContDiffAt ℝ 1 w x
  T : ContDiffAt ℝ 1 t x
  piv : Split3.Pivot (u x) (v x) (w x) (t x)
  reg : Simple F 0 x
  data : ∀ k y, F (k,y) = 0 →
    sq (u y) = sq (u x) ∧ sq (v y) = sq (v x) ∧
    sq (w y) = sq (w x) + 2*k ∧ sq (t y) = sq (t x) ∧
    sq (w y-u y) = sq (w x)+sq (u x) ∧ sq (w y-v y) = sq (w x)+sq (v x) ∧
    sq (t y-u y) = sq (t x)+sq (u x) ∧ sq (t y-v y) = sq (t x)+sq (v x)

theorem sqSub (a b : V) : sq (a-b) = sq a + sq b - 2*dot a b := by
  simp only [sq,sub_dot,dot_sub,symmDot b a]
  ring

namespace Parent
variable (p : Parent X Y)
def Rel (c : Chart) (z : ℝ → X) : Prop :=
  z 0 = p.x ∧ ContDiffAt ℝ 1 z 0 ∧
  (∀ᶠ k in 𝓝 (0:ℝ), Simple p.F k (z k)) ∧
  c.u = p.u ∘ z ∧ c.v = p.v ∘ z ∧ c.w = p.w ∘ z ∧ c.t = p.t ∘ z

theorem chart : ∃ c z, p.Rel c z := by
  obtain ⟨z,hz,hc,he,_⟩ := single p.reg
  have lu : ContDiffAt ℝ 1 p.u (z 0) := hz.symm ▸ p.U
  have lv : ContDiffAt ℝ 1 p.v (z 0) := hz.symm ▸ p.Vv
  have lw : ContDiffAt ℝ 1 p.w (z 0) := hz.symm ▸ p.W
  have lt0 : ContDiffAt ℝ 1 p.t (z 0) := hz.symm ▸ p.T
  let c : Chart := {
    u := p.u ∘ z, v := p.v ∘ z, w := p.w ∘ z, t := p.t ∘ z
    cu := lu.comp 0 hc
    cv := lv.comp 0 hc
    cw := lw.comp 0 hc
    ct := lt0.comp 0 hc
    init := by simpa [hz] using p.piv
    lengths := by
      filter_upwards [he] with k hk
      obtain ⟨a,b,c₁,d,e,f,g,i⟩ := p.data k (z k) hk.1
      rw [sqSub,c₁,a] at e
      rw [sqSub,c₁,b] at f
      rw [sqSub,d,a] at g
      rw [sqSub,d,b] at i
      simp only [Function.comp_apply,hz]
      exact ⟨by linarith only [e],by linarith only [f],by linarith only [g],
        by linarith only [i],a,b,c₁⟩ }
  exact ⟨c,z,hz,hc,he,rfl,rfl,rfl,rfl⟩

/-- Distinct old representatives become distinct children for every sufficiently
    small common nonzero h. All unreleased measurements, the four new bars,
    the inherited state and regularity along the actual old chart are enforced. -/
theorem common_split {I : Type*} [Finite I] (P : I → Parent X Y)
    (inj : Function.Injective (fun i => (P i).x)) :
    ∃ (c : I → Chart) (z : I → ℝ → X) (b : Kid c → ℝ → ℝ),
    (∀ i, (P i).Rel (c i) (z i)) ∧ (∀ j, ContDiffAt ℝ 1 (b j) 0) ∧
    ∀ᶠ h in 𝓝 (0:ℝ), h ≠ 0 →
      Function.Injective (fun j => z j.1.val.1 (h*b j h)) ∧
      ∀ j, let i := j.1.val.1
           Simple (P i).F (h*b j h) (z i (h*b j h)) ∧
           (c i).Child j.1.val.2 h (b j h) ∧
           (c i).Regular h (b j h) := by
  choose c z hz using fun i => (P i).chart
  have zi : Function.Injective (fun i => z i 0) := by
    have e : (fun i => z i 0) = (fun i => (P i).x) := funext fun i => (hz i).1
    rw [e];exact inj
  let good := fun i k => Simple (P i).F k (z i k)
  have he (i) (k l : ℝ) (hk : good i k) (hl : good i l)
      (e : z i k = z i l) : k = l := by
    have a := ((P i).data k _ hk.1).2.2.1
    have d := ((P i).data l _ hl.1).2.2.1
    rw [e] at a
    linarith only [a,d]
  obtain ⟨b,hb,h⟩ := common c z good (fun i => (hz i).2.1.continuousAt) zi
    (fun i => (hz i).2.2.1) he
  exact ⟨c,z,b,hz,hb,h⟩
end Parent
end FibReal
