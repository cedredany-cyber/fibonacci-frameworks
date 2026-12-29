module

public import Orientation

@[expose] public section

noncomputable section
namespace FibLift
open Matrix
variable {K P I B C : Type} [Fintype K] [Fintype P]
theorem ap_eq_zero {x : A K P} (h : ap x x = 0) : x = 0 := by
  unfold ap at h
  have ha := dp_nonneg x.1
  have hb := dp_nonneg x.2.2
  have hc := mul_self_nonneg x.2.1
  exact Prod.ext (dp_eq_zero (by linarith)) (Prod.ext (mul_self_eq_zero.mp (by linarith))
    (dp_eq_zero (by linarith)))

theorem linear_skew {S : A K P → A K P} (hs : skew S) :
    ∃ T : A K P →ₗ[ℝ] A K P, ∀ x, T x = S x := by
  have hadd (x y : A K P) : S (x+y) = S x + S y := by
    have h (z : A K P) : ap (S (x+y) - (S x + S y)) z = 0 := by
      rw [ap_sub, ap_add]
      have h' := hs (x+y) z
      rw [add_ap] at h'
      linarith only [h',hs x z,hs y z]
    exact sub_eq_zero.mp (ap_eq_zero (h _))
  have hscale (c : ℝ) (x : A K P) : S (c • x) = c • S x := by
    have h (z : A K P) : ap (S (c • x) - c • S x) z = 0 := by
      rw [ap_sub,ap_scale]
      have h' := hs (c • x) z
      rw [scale_ap] at h'
      linear_combination h' - c * hs x z
    exact sub_eq_zero.mp (ap_eq_zero (h _))
  exact ⟨{ toFun := S, map_add' := hadd, map_smul' := hscale },fun _ => rfl⟩

abbrev Vert (I P : Type) := Option (I ⊕ P)
def full (Y : I ⊕ P → A K P) : Vert I P → A K P
  | none => 0
  | some i => Y i
def graph (E : I → I → Prop) : Vert I P → Vert I P → Prop
  | none,none => False
  | some _,none => True
  | none,some _ => True
  | some i,some j => i ≠ j ∧ join E i j

def velocity (E : I → I → Prop) (Y : I → A K P) :=
  ∀ v : I → A K P, (∀ i j, E i j → ap (Y i - Y j) (v i - v j) = 0) →
    ∃ (T : A K P →ₗ[ℝ] A K P) (b : A K P), skew T ∧ ∀ i, v i = T (Y i) + b

theorem velocity_full (E : I → I → Prop) (Y : I ⊕ P → A K P)
    (h : Rigid (join E) Y) : velocity (graph E) (full Y) := by
  intro v hv
  have hf : flex (join E) Y (fun i => v (some i) - v none) := by
    constructor
    · intro i
      simpa only [full,sub_zero] using hv (some i) none trivial
    · intro i j e
      by_cases he : i=j
      · subst j; simp
      · simpa only [full,sub_sub_sub_cancel_right] using hv (some i) (some j) ⟨he,e⟩
  obtain ⟨S,hs,hv'⟩ := h (fun i => v (some i)) (v none) hf
  obtain ⟨T,ht⟩ := linear_skew hs
  refine ⟨T,v none,fun x y => by simp only [ht]; exact hs x y,?_⟩
  intro i
  cases i with
  | none => simp [full]
  | some i => simp only [full, ht]; exact hv' i

def metric (s : I → I → ℝ) (L : ℝ) : Vert I P → Vert I P → ℝ
  | none,none => 0
  | some (.inl _),none | none,some (.inl _) => L^2
  | some (.inr _),none | none,some (.inr _) => 1
  | some (.inr _),some (.inr _) => 2
  | some (.inl i),some (.inl j) => s i j
  | _,_ => L^2 + 1

variable [DecidableEq P]
theorem pole_pair (i j : P) (h : i ≠ j) : dist2 (pole i : A K P) (pole j) = 2 := by
  rw [dist_formula,pole_sq,pole_sq,ap_pole]
  simp [pole,std,h]
  norm_num

def Exact (E : I → I → Prop) (s : I → I → ℝ) (L : ℝ) (Y : Vert I P → A K P) :=
  Function.Injective Y ∧ velocity (graph E) Y ∧
   ∀ i j, graph E i j → dist2 (Y i) (Y j) = metric s L i j

theorem exact_full {J : Type} (G : Data K I J B C) (t L : ℝ) (x : I → V K)
    (h : G.Lifted t L x P) :
    Exact G.E G.s L (full (pos t L x : I ⊕ P → A K P)) := by
  let Y := (pos t L x : I ⊕ P → A K P)
  obtain ⟨hr,hi,hz,he,h0,h1⟩ := h
  refine ⟨?_,velocity_full _ _ hr,?_⟩
  · intro i j e
    cases i <;> cases j
    · rfl
    · exact False.elim (hz _ e.symm)
    · exact False.elim (hz _ e)
    · exact congrArg some (hi e)
  intro i j e
  have ds (x y : A K P) : dist2 x y = dist2 y x := by
    rw [dist_formula,dist_formula,ap_swap x y,add_comm]
  have at0 (i : I ⊕ P) : dist2 (Y i) 0 = metric G.s L (some i) none := by
    rw [dist2,sub_zero]
    cases i with
    | inl i => exact h0 i
    | inr j => exact pole_sq j
  cases i with
  | none =>
    cases j with
    | none => exact False.elim e
    | some j => rw [ds,full,full]; cases j <;> exact at0 _
  | some i =>
    cases j with
    | none => exact at0 i
    | some j =>
      cases i with
      | inl i =>
        cases j with
        | inl j => exact he i j e.2
        | inr j => exact h1 i j
      | inr i =>
        cases j with
        | inl j => rw [ds]; exact h1 j i
        | inr j => exact pole_pair i j fun hij => e.1 (congrArg Sum.inr hij)

end FibLift
