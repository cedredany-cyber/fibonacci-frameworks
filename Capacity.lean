module

public import Saturation
public import Fibonacci

@[expose] public section

noncomputable section
namespace FibHilbert
open FibEdges
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def labels (w : List Pivot.Lettre) (code : ι → ℕ) :=
  Function.Injective code ∧ (∀ i, 3 ≤ code i ∧ code i < nbase w) ∧
  ∀ j, 3 ≤ j → j < nbase w → ∃ i, code i = j

def test (w : List Pivot.Lettre) (p : ℕ) (code : ι → ℕ) :=
  scoreAccept code (nbase w+p) (target (nbase w) (p+1))

omit [Fintype ι] in
theorem test_iff {w : List Pivot.Lettre} {code : ι → ℕ}
    (h : labels w code) (p : ℕ) (xs : List ι) :
    test w p code xs = true ↔ ∀ i, xs.count i = p+4 := by
  rw [test,scoreAccept,accepts_iff]
  constructor
  · intro hx i
    have d := h.2.1 i
    have a := hx (code i) (by omega)
    rw [target,ite_eq_left d,List.count_map_of_injective xs code h.1] at a
    omega
  · intro hx i _
    by_cases hi : 3 ≤ i ∧ i < nbase w
    · obtain ⟨j,rfl⟩ := h.2.2 i hi.1 hi.2
      rw [target,ite_eq_left hi,List.count_map_of_injective xs code h.1,hx]
      omega
    · have he : i ∉ xs.map code := by
        intro e
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp e
        exact hi (h.2.1 j)
      rw [target,ite_eq_right hi,List.count_eq_zero_of_not_mem he];rfl

theorem overfull {w : List Pivot.Lettre} {code : ι → ℕ}
    (h : labels w code) (p : ℕ) (xs : List ι)
    (size : xs.length = Fintype.card ι * (p+4)) (no : test w p code xs ≠ true) :
    ∃ i, p+5 ≤ xs.count i := by
  by_contra! hsmall
  rw [ne_eq,test_iff h] at no
  push Not at no
  obtain ⟨i,hi⟩ := no
  have ha := Finset.sum_lt_sum (s:=Finset.univ) (f:=fun i => xs.count i)
    (g:=fun _ => p+4) (fun j _ => Nat.le_of_lt_succ (hsmall j))
    ⟨i,Finset.mem_univ _,lt_of_le_of_ne (Nat.le_of_lt_succ (hsmall i)) hi⟩
  have hs : ∑ i, xs.count i = xs.length := by
    simpa only [Multiset.coe_count,Multiset.coe_card] using
      (Multiset.sum_count_eq_card (s:=Finset.univ) (m:=(xs : Multiset ι))
        (fun _ _ => Finset.mem_univ _))
  rw [hs,size,Finset.sum_const,Finset.card_univ,smul_eq_mul] at ha
  exact lt_irrefl _ ha

theorem degree_positive (w : List Pivot.Lettre) (p : ℕ) : 0 < literalCoefficient w p := by
  rw [←FibTree.card_degree]
  exact Fintype.card_pos_iff.mpr ⟨Split3.Gauge.firstBranch w.length⟩

inductive Select {ι R : Type} : Pairs ι R → List (Form ι R) → List (Form ι R) → Prop
  | nil (L) : Select [] L L
  | left {P L M a b} : Select P (a::L) M → Select ((a,b)::P) L M
  | right {P L M a b} : Select P (b::L) M → Select ((a,b)::P) L M

omit [Fintype ι] [DecidableEq ι] in
theorem pick {R : Type} (P : Pairs ι R) (L : List (Form ι R)) (f : List ι → Bool)
    (h : 0 < score f P L) : ∃ M, Select P L M ∧ f (M.map Prod.fst) = true := by
  induction P generalizing L with
  | nil => exact ⟨L,.nil _,by by_contra hn; simp [score,hn] at h⟩
  | cons pair P ih =>
    obtain ⟨a,b⟩ := pair
    rw [score] at h
    by_cases ha : 0 < score f P (a::L)
    · obtain ⟨M,hm,hf⟩ := ih (a::L) ha
      exact ⟨M,.left hm,hf⟩
    · obtain ⟨M,hm,hf⟩ := ih (b::L) (by omega)
      exact ⟨M,.right hm,hf⟩

omit [Fintype ι] in
theorem balanced {R : Type} {w : List Pivot.Lettre} {p : ℕ}
    {code : ι → ℕ} (h : labels w code) {P : Pairs ι R} {L : List (Form ι R)}
    (hp : (scoreFactors code P L).Perm (bezoutProduct w p)) :
    ∃ M, Select P L M ∧ ∀ i, (M.map Prod.fst).count i = p+4 := by
  have e := score_literal code P L w p hp
  obtain ⟨M,hM,ht⟩ := pick P L (test w p code) (e.symm ▸ degree_positive w p)
  exact ⟨M,hM,(test_iff h p _).mp ht⟩
end FibHilbert
