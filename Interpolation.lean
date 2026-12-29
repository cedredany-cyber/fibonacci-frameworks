module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
A finite family of distinct points of a product of projective spaces
is separated by the ordered-word model of multidegree (D,...,D).
The proof uses no assumptions on the cardinality or characteristic of K.
-/
namespace FibInterp
noncomputable section

variable {ι κ K : Type} [Fintype ι] [Fintype κ] [Field K] [DecidableEq ι]
variable {N D : ℕ}

def eval (x : Fin N → ι → κ → K) (c : (ι → Fin D → κ) → K) (i : Fin N) : K :=
  ∑ m, c m * ∏ b, ∏ u, x i b (m b u)

def pointVal (L z : κ → K) : K := ∑ r, L r * z r

def prodCoeff (L : ι → Fin D → κ → K) (m : ι → Fin D → κ) : K :=
  ∏ b, ∏ u, L b u (m b u)

theorem expansion (x : Fin N → ι → κ → K) (L : ι → Fin D → κ → K) (i : Fin N) :
    (∏ b, ∏ u, pointVal (L b u) (x i b)) = eval x (prodCoeff L) i := by
  have inner (b : ι) : (∏ u, pointVal (L b u) (x i b)) =
      ∑ m : Fin D → κ, ∏ u, L b u (m u) * x i b (m u) :=
    Fintype.prod_sum (κ := fun _ => κ) (fun u r => L b u r * x i b r)
  simp only [inner, eval]
  rw [Fintype.prod_sum (κ := fun _ => Fin D → κ)]
  apply Finset.sum_congr rfl
  intro m _
  simp only [prodCoeff, Finset.prod_mul_distrib]

variable (x : Fin N → ι → κ → K)
variable (hn : ∀ i b, ∃ r, x i b r ≠ 0)
variable (hd : ∀ i j, i ≠ j → ∃ b r s, x i b r * x j b s ≠ x j b r * x i b s)

include hn in
omit [Fintype ι] [DecidableEq ι] in
theorem plain (i : Fin N) (b : ι) : ∃ L, pointVal L (x i b) ≠ 0 := by
  classical
  obtain ⟨r, hr⟩ := hn i b
  exact ⟨fun q => if r = q then 1 else 0, by simp [pointVal, ite_mul, hr]⟩

include hn hd in
omit [Fintype ι] in
theorem sep (i j : Fin N) (hne : i ≠ j) :
    ∃ F : ι → κ → K, (∀ b, pointVal (F b) (x i b) ≠ 0) ∧
      ∃ b, pointVal (F b) (x j b) = 0 := by
  classical
  choose L hL using plain x hn i
  obtain ⟨b, r, s, hrs⟩ := hd i j hne
  let a := fun q => (if r = q then x j b s else 0) - (if s = q then x j b r else 0)
  have va (k) : pointVal a (x k b) = x j b s * x k b r - x j b r * x k b s := by
    simp [a, pointVal, sub_mul, Finset.sum_sub_distrib, ite_mul]
  refine ⟨fun c => if c = b then a else L c, ?_, ⟨b, ?_⟩⟩
  · intro c
    by_cases h : c = b
    · subst c
      simp only [↓reduceIte, va]
      rw [mul_comm (x j b s), sub_ne_zero]
      exact hrs
    · simp only [h, ↓reduceIte]
      exact hL c
  · simp only [↓reduceIte, va]
    rw [mul_comm (x j b s), sub_self]

include hn hd in
omit [Fintype ι] in
theorem slot (i : Fin N) (u : Fin D) :
    ∃ F : ι → κ → K, (∀ b, pointVal (F b) (x i b) ≠ 0) ∧
      (∀ j : Fin N, i ≠ j → u.val = j.val → ∃ b, pointVal (F b) (x j b) = 0) := by
  by_cases h : ∃ j : Fin N, i ≠ j ∧ u.val = j.val
  · obtain ⟨j, hj, huj⟩ := h
    obtain ⟨F, hF, h0⟩ := sep x hn hd i j hj
    refine ⟨F, hF, ?_⟩
    intro k _ he
    have hjk : j = k := Fin.ext (huj.symm.trans he)
    subst k
    exact h0
  · choose L hL using plain x hn i
    exact ⟨L, hL, fun j hij he => False.elim (h ⟨j, hij, he⟩)⟩

include hn hd in
theorem diagonal (hD : N ≤ D) (i : Fin N) :
    ∃ c : (ι → Fin D → κ) → K, eval x c i ≠ 0 ∧
      (∀ j, i ≠ j → eval x c j = 0) := by
  choose F h1 h2 using slot (D := D) x hn hd i
  let L (b : ι) (u : Fin D) := F u b
  refine ⟨prodCoeff L, ?_, ?_⟩
  · rw [← expansion]
    apply Finset.prod_ne_zero_iff.mpr
    intro b _
    exact Finset.prod_ne_zero_iff.mpr (fun u _ => h1 u b)
  · intro j hij
    let u : Fin D := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hD⟩
    obtain ⟨b, h⟩ := h2 u j hij rfl
    rw [← expansion]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (Finset.prod_eq_zero (Finset.mem_univ u) h)

theorem linear_combo (a : Fin N → K) (G : Fin N → (ι → Fin D → κ) → K) (j : Fin N) :
    eval x (fun m => ∑ i, a i * G i m) j = ∑ i, a i * eval x (G i) j := by
  simp only [eval, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

include hn hd in
theorem surjective (hD : N ≤ D) :
    Function.Surjective (eval (D := D) x) := by
  choose G hG hOff using diagonal x hn hd hD
  intro y
  let a (i) := y i / eval x (G i) i
  refine ⟨fun m => ∑ i, a i * G i m, ?_⟩
  funext j
  rw [linear_combo, Finset.sum_eq_single j]
  · exact div_mul_cancel₀ _ (hG j)
  · intro i _ hij
    rw [hOff i j hij, mul_zero]
  · simp

end
end FibInterp
