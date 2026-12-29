module

public import Hilbert
public import Product
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace FibEdges

theorem mult_cons (m : ℕ) (f : List ℕ) (fs : Factors) (q : Cap) :
    mult m (f :: fs) q = (f.map fun i => mult m fs (dec q i)).sum := by
  induction f with
  | nil => simp [mult,expand]
  | cons i f ih =>
    unfold mult at ih ⊢
    rw [expand] at ih
    rw [expand,List.flatMap_cons,List.countP_append,List.countP_map,
      accepts_cons,ih,List.map_cons,List.sum_cons]

theorem dec_comm (q : Cap) (a b : ℕ) :
    dec (dec q a) b = dec (dec q b) a := by
  funext i
  simp only [dec]
  omega

theorem sum_interchange (f g : List ℕ) (w : ℕ → ℕ → ℕ) :
    (f.map fun i => (g.map fun j => w i j).sum).sum =
      (g.map fun j => (f.map fun i => w i j).sum).sum := by
  induction f with
  | nil => simp
  | cons i f ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.sum_map_add]

theorem mult_perm (m : ℕ) {fs gs : Factors} (h : fs.Perm gs) (q : Cap) :
    mult m fs q = mult m gs q := by
  induction h generalizing q with
  | nil => rfl
  | cons f _ ih =>
    rw [mult_cons,mult_cons]
    simp only [ih]
  | swap f g fs =>
    simp only [mult_cons]
    rw [sum_interchange g f]
    exact congrArg List.sum (List.map_congr_left fun i _ =>
      congrArg List.sum (List.map_congr_left fun j _ => congrArg (mult m fs) (dec_comm q j i)))
  | trans _ _ ih₁ ih₂ => exact (ih₁ q).trans (ih₂ q)

end FibEdges

namespace FibHilbert
open FibEdges

variable {ι R : Type}

def scoreFactors (code : ι → ℕ) (P : Pairs ι R) (L : List (Form ι R)) : Factors :=
  P.map (fun p => [code p.1.1,code p.2.1]) ++ L.map (fun z => [code z.1])

def scoreAccept (code : ι → ℕ) (m : ℕ) (q : Cap) (xs : List ι) :=
  accepts m q (xs.map code)

theorem score_simple (code : ι → ℕ) (m : ℕ) (q : Cap) (L : List (Form ι R)) :
    mult m (scoreFactors code [] L) q =
      if scoreAccept code m q (L.map Prod.fst) then 1 else 0 := by
  induction L generalizing q with
  | nil => simp [scoreFactors,scoreAccept,mult_empty,accepts_nil]
  | cons z L ih =>
    change mult m ([code z.1] :: scoreFactors code [] L) q = _
    rw [mult_cons]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,ih,
      scoreAccept]
    exact congrArg (fun b : Bool => if b then (1:ℕ) else 0)
      (congrFun (accepts_cons m q (code z.1)) ((L.map Prod.fst).map code)).symm

theorem score_cons (code : ι → ℕ) (m : ℕ) (q : Cap) (P : Pairs ι R)
    (L : List (Form ι R)) (z : Form ι R) :
    mult m (scoreFactors code P (z::L)) q =
      mult m (scoreFactors code P L) (dec q (code z.1)) := by
  have hp : (scoreFactors code P (z::L)).Perm ([code z.1] :: scoreFactors code P L) :=
    List.perm_middle
  rw [mult_perm m hp, mult_cons]
  simp

/-- All capacities, including anchors of capacity zero, are allowed.
    No label injectivity or nonzero factor hypothesis is needed. -/
theorem score_mult (code : ι → ℕ) (m : ℕ) (q : Cap) (P : Pairs ι R)
    (L : List (Form ι R)) :
    score (scoreAccept code m q) P L = mult m (scoreFactors code P L) q := by
  induction P generalizing L with
  | nil => rw [score,score_simple]
  | cons p P ih =>
    obtain ⟨x,y⟩ := p
    rw [score, ih, ih, score_cons, score_cons]
    change _ = mult m ([code x.1,code y.1] :: scoreFactors code P L) q
    rw [mult_cons]
    simp

theorem score_perm (code : ι → ℕ) (m : ℕ) (q : Cap) (P : Pairs ι R)
    (L : List (Form ι R)) (Fs : Factors) (hp : (scoreFactors code P L).Perm Fs) :
    score (scoreAccept code m q) P L = mult m Fs q :=
  (score_mult code m q P L).trans (mult_perm m hp q)

theorem score_literal (code : ι → ℕ) (P : Pairs ι R) (L : List (Form ι R))
    (w : List Pivot.Lettre) (p : ℕ)
    (hp : (scoreFactors code P L).Perm (bezoutProduct w p)) :
    score (scoreAccept code (nbase w+p) (target (nbase w) (p+1))) P L =
      literalCoefficient w p :=
  score_perm code (nbase w+p) (target (nbase w) (p+1)) P L _ hp

theorem score_fibonacci (code : ι → ℕ) (P : Pairs ι R) (L : List (Form ι R))
    (w : List Pivot.Lettre) (p : ℕ)
    (hp : (scoreFactors code P L).Perm (bezoutProduct w p)) :
    score (scoreAccept code (nbase w+p) (target (nbase w) (p+1))) P L =
      2^(w.length+3)*Pivot.fib (w.length+3) :=
  (score_literal code P L w p hp).trans (product_fibonacci w p)

end FibHilbert
