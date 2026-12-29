module

public import Tangent
public import Extend
public import Mathlib.Data.Fintype.Sum

@[expose] public section

set_option maxHeartbeats 600000
noncomputable section
namespace FibLift
open Finset
variable {K P I J : Type} [Fintype K] [Fintype P]
def join (E : I → I → Prop) : I ⊕ P → I ⊕ P → Prop
 | .inl i, .inl j => E i j
 | _,_ => True
def pins (a : J → I) : J ⊕ P → I ⊕ P := Sum.map a id
def Pinned (E : I → I → Prop) (a : J → I) (x : I → V K) (s : I → I → ℝ) (t : ℝ) :=
  ∀ v : I → V K, (∀ j, v (a j) = 0) →
   (∀ i j, E i j → jac t (x i) (x j) (v i) (v j) (s i j)) → ∀ i, v i = 0

def flex (E : I → I → Prop) (Y : I → A K P) (u : I → A K P) :=
 (∀ i, ap (Y i) (u i) = 0) ∧ (∀ i j, E i j → ap (Y i - Y j) (u i - u j) = 0)

def Rigid (E : I → I → Prop) (Y : I → A K P) :=
  ∀ (v : I → A K P) (b : A K P), flex E Y (fun i => v i - b) →
    ∃ S : A K P → A K P, skew S ∧ ∀ i, v i = S (Y i) + b

theorem skew_radial {S : A K P → A K P} (hs : skew S) (x : A K P) :
    ap x (S x) = 0 := by
  rw [ap_swap]; linarith only [hs x x]
theorem skew_bar {S : A K P → A K P} (hs : skew S) (x y : A K P) :
    ap (x-y) (S x-S y) = 0 := by
  rw [ap_sub,sub_ap,sub_ap,skew_radial hs,skew_radial hs,ap_swap x,ap_swap y]
  linarith only [hs x y]
theorem subtract_skew {E : I → I → Prop} {Y u : I → A K P} {S : A K P → A K P}
    (hu : flex E Y u) (hs : skew S) : flex E Y (fun i => u i - S (Y i)) := by
  constructor
  · intro i
    rw [sub_ap,hu.1 i,skew_radial hs,sub_self]
  · intro i j e
    rw [sub_sub_sub_comm,sub_ap,hu.2 i j e,skew_bar hs,sub_self]

theorem flex_pair {E : I → I → Prop} {Y u : I → A K P}
    (hu : flex E Y u) (i j : I) (he : i = j ∨ E i j) :
    ap (Y i) (u j) + ap (Y j) (u i) = 0 := by
  rcases he with h|h
  · subst j; rw [hu.1,add_zero]
  · have hh := hu.2 i j h
    rw [ap_sub,sub_ap,sub_ap,hu.1 i,hu.1 j] at hh
    linarith

variable [DecidableEq P]
def pos (t L : ℝ) (x : I → V K) : I ⊕ P → A K P :=
  Sum.elim (fun i => phi t L (x i)) pole
variable {t L : ℝ} (H : Sphere t L)
include H
theorem pinned_rank (E : I → I → Prop) (a : J → I) (x : I → V K) (s : I → I → ℝ)
    (realized : ∀ i j, E i j → bar t (x i) (x j) (s i j)) (reg : Pinned E a x s t)
    (u : I ⊕ P → A K P)
    (hu : flex (join E) (pos t L x) u) (hz : ∀ j, u (pins a j) = 0) :
    ∀ i, u i = 0 := by
  have ht (i : I) : ap (phi t L (x i)) (u (.inl i)) = 0 := hu.1 (.inl i)
  have he (i : I) : (u (.inl i)).2.2 = 0 := by
    funext j
    have hh := flex_pair hu (.inr j) (.inl i) (Or.inr trivial)
    change ap (pole j) (u (.inl i)) + ap (phi t L (x i)) (u (.inr j)) = 0 at hh
    have hj : u (.inr j) = 0 := hz (.inr j)
    rw [hj,ap_zero,add_zero,pole_ap] at hh
    exact hh
  have hv := reg (fun i => pull t L (x i) (u (.inl i))) (by
    intro j
    have hj : u (.inl (a j)) = 0 := hz (.inl j)
    simp [hj,pull,ynum,da]) (fun i j e =>
      pull_jac H _ _ _ _ _ ((edge_iff H _ _ _).mpr (realized i j e)) (ht i) (ht j)
        (hu.2 (.inl i) (.inl j) e))
  intro i
  cases i with
  | inl i => exact pull_inj H _ _ (ht i) (he i) (hv i)
  | inr j => exact hz (.inr j)

variable [Fintype J] [DecidableEq J]
theorem lift_rank (E : I → I → Prop) (a : J → I) (x : I → V K) (s : I → I → ℝ)
    (clique : ∀ i j, i ≠ j → E (a i) (a j))
    (realized : ∀ i j, E i j → bar t (x i) (x j) (s i j))
    (reg : Pinned E a x s t) (dual : J ⊕ P → A K P)
    (hdual : Dual ((pos t L x) ∘ (pins a)) dual) :
    Rigid (join E) (pos t L x : I ⊕ P → A K P) := by
  intro v b hv
  let Y : I ⊕ P → A K P := pos t L x
  let q := fun i => v i - b
  let f := (pins a : J ⊕ P → I ⊕ P)
  have hp : ∀ i j, ap (Y (f i)) (q (f j)) + ap (Y (f j)) (q (f i)) = 0 := by
    intro i j
    apply flex_pair hv
    cases i with
    | inr i => exact Or.inr trivial
    | inl i =>
      cases j with
      | inr j => exact Or.inr trivial
      | inl j =>
        by_cases h : i = j
        · exact Or.inl (congrArg (fun k => f (.inl k)) h)
        · exact Or.inr (clique i j h)
  let S := extSkew (Y ∘ f) (q ∘ f) dual
  have hs : skew S := ext_skew (Y ∘ f) (q ∘ f) dual hp
  have hpins (i : J ⊕ P) : q (f i) - S (Y (f i)) = 0 :=
    sub_eq_zero.mpr (ext_pins (Y ∘ f) (q ∘ f) dual hdual hp i).symm
  have hh := pinned_rank H E a x s realized reg _ (subtract_skew hv hs) hpins
  refine ⟨S,hs,?_⟩
  intro i
  exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp (hh i))
end FibLift
