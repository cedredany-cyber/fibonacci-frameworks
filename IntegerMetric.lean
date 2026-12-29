module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
Integer edge lengths are obtained by rounding on a rational grid.
Different residues modulo (number of edges + 1) separate all edges,
including edges whose starting lengths happen to coincide.
-/
noncomputable section
namespace FibLift
open Filter
open scoped Topology

def latticeLength (m r : ℕ) (x : ℝ) (n : ℕ) := m * (⌊x * n⌋₊ + 1) + r

theorem lattice_bound (m r : ℕ) (hr : r < m) (x : ℝ) (hx : 0 ≤ x)
    (n : ℕ) (hn : 0 < n) :
    x ≤ (latticeLength m r x n : ℝ) / ((m:ℝ) * n) ∧
    (latticeLength m r x n : ℝ) / ((m:ℝ) * n) ≤ x + 2 / n := by
  have hr' : (r:ℝ) < m := Nat.cast_lt.mpr hr
  have hm : 0 < (m:ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) hr'
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hlo := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (x * n)) hm
  have hhi := mul_le_mul_of_nonneg_left
    (Nat.floor_le (mul_nonneg hx hn'.le)) hm.le
  unfold latticeLength
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  rw [le_div_iff₀ (mul_pos hm hn'), div_le_iff₀ (mul_pos hm hn')]
  constructor
  · linarith only [hlo,Nat.cast_nonneg (α := ℝ) r]
  · have hh : (x + 2 / n)*((m:ℝ) * n) = x*m*n + 2*m := by field_simp
    rw [hh]
    linarith only [hhi,hr']

theorem lattice_tendsto (m r : ℕ) (hr : r < m) (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (latticeLength m r x n : ℝ) / ((m:ℝ) * n))
      atTop (𝓝 x) := by
  have ht : Tendsto (fun n : ℕ => (2:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => x + (2:ℝ) / n) atTop (𝓝 x) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := x)).add ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (lattice_bound m r hr x hx n hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (lattice_bound m r hr x hx n hn).2

variable {E : Type} [Fintype E]

theorem integer_metric (P : (E → ℝ) → Prop) (p : E → ℝ) (hp : ∀ i, 0 < p i)
    (ho : ∀ᶠ q in 𝓝 p, P q)
    (scale : ∀ (q : E → ℝ) (r : ℝ), 0 < r → P q → P (fun i => r^2 * q i)) :
    ∃ l : E → ℕ, Function.Injective l ∧ (∀ i, 0 < l i) ∧ P (fun i => (l i:ℝ)^2) := by
  let m := Fintype.card E + 1
  let r (i : E) := (Fintype.equivFin E i).val
  have hr (i : E) : r i < m :=
    Nat.lt_succ_of_lt (Fintype.equivFin E i).isLt
  have hm : 0 < m := Nat.succ_pos _
  let l (n : ℕ) (i : E) := latticeLength m (r i) (Real.sqrt (p i)) n
  let a (n : ℕ) := (m:ℝ)*n
  let q (n : ℕ) (i : E) := ((l n i:ℝ) / a n)^2
  have hq : Tendsto q atTop (𝓝 p) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hh := (lattice_tendsto m (r i) (hr i) (Real.sqrt (p i)) (Real.sqrt_nonneg _)).pow 2
    rw [Real.sq_sqrt (hp i).le] at hh
    exact hh
  obtain ⟨n,hn,hp'⟩ := ((eventually_gt_atTop 0).and (hq.eventually ho)).exists
  have ha : 0 < a n := mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
  have rem (i : E) : l n i % m = r i := by
    rw [show l n i = m * (⌊Real.sqrt (p i) * n⌋₊+1) + r i from rfl, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (hr i)]
  refine ⟨l n, ?_, ?_, ?_⟩
  · intro i j he
    apply (Fintype.equivFin E).injective
    apply Fin.ext
    change r i = r j
    rw [← rem i, ← rem j, he]
  · intro i
    exact Nat.add_pos_left (Nat.mul_pos hm (Nat.succ_pos _)) _
  · have hs := scale _ _ ha hp'
    have hfun : (fun i => a n ^ 2 * q n i) = (fun i => (l n i:ℝ)^2) := by
      funext i
      unfold q
      rw [← mul_pow, mul_div_cancel₀ _ ha.ne']
    rwa [hfun] at hs

end FibLift
