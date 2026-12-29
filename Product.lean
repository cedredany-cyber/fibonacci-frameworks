module

public import Upper

@[expose] public section

namespace FibEdges

/-!
Literal expansion of the multidegree product in the paper.
A linear form is a list of its variables with repetition.
A monomial is a list with exponents given by List.count.
The expansion retains multiplicity.
-/
abbrev Factors := List (List Nat)
def expand : Factors → List (List Nat)
 | [] => [[]]
 | f :: fs => f.flatMap (fun i => (expand fs).map (List.cons i))

def mult (m : Nat) (fs : Factors) (q : Cap) :=
  (expand fs).countP (accepts m q)

def factors (n : Nat) (es : Edges) : Factors :=
  es.map (fun e => [e.1,e.2].filter (free n))

def quads (is : List Nat) : Factors := is.map (fun i => [i,i])

def nonpos (n : Nat) (q : Cap) := ∀ i, free n i = false → q i ≤ 0

theorem mono_dec {n : Nat} {q : Cap} (hq : nonpos n q) (i : Nat) :
    nonpos n (dec q i) := by
  intro j hj
  have hh := hq j hj
  unfold dec
  split <;> omega

theorem mult_empty (m : Nat) (q : Cap) : mult m [] q = empty m q := by
  simp [mult,expand,List.countP_cons,accepts_nil]

theorem mult_edges {m n : Nat} (es : Edges)
    (he : Fits m es) (q : Cap) (hq : nonpos n q) :
    mult m (factors n es) q = ways m es q := by
  induction es generalizing q with
  | nil => exact mult_empty m q
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨ha,hb,h⟩ := cons_fits.mp he
    have hh (i : Nat) (hi : i < m) (hz : free n i = false) :
        ways m es (dec q i) = 0 := by
      have hh := hq i hz
      apply negative hi
      simp [dec]
      omega
    rw [ways]
    change mult m (([a,b].filter (free n)) :: factors n es) q = _
    have A := ih h (dec q a) (mono_dec hq a)
    have B := ih h (dec q b) (mono_dec hq b)
    unfold mult at A B ⊢
    cases ea : free n a <;> cases eb : free n b
    · simp [expand,ea,eb,hh a ha ea,hh b hb eb]
    · simp [expand,ea,eb,hh a ha ea,List.countP_map,accepts_cons,B]
    · simp [expand,ea,eb,hh b hb eb,List.countP_map,accepts_cons,A]
    · simp [expand,ea,eb,List.countP_map,accepts_cons,A,B]

theorem mult_quads (m : Nat) (is : List Nat) (fs : Factors) (q : Cap) :
    mult m (quads is ++ fs) q = 2^is.length * mult m fs (takeAll is q) := by
  induction is generalizing q with
  | nil => simp [quads,takeAll]
  | cons i is ih =>
    have step : mult m (quads (i::is) ++ fs) q =
        mult m (quads is ++ fs) (dec q i) + mult m (quads is ++ fs) (dec q i) := by
      change mult m ([i,i] :: (quads is ++ fs)) q = _
      simp [mult,expand,List.countP_map,accepts_cons]
    rw [step,ih,takeAll,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,
      Nat.two_mul]

/-- Every variable for an original free vertex has exponent d+1.
    The fixed vertices have exponent zero. -/
def bezoutProduct (w : List Pivot.Lettre) (p : Nat) : Factors :=
  quads (mobile (nbase w)) ++ factors (nbase w) (outer w p)

def literalCoefficient (w : List Pivot.Lettre) (p : Nat) :=
  mult (nbase w+p) (bezoutProduct w p) (target (nbase w) (p+1))

theorem literal_eq (w : List Pivot.Lettre) (p : Nat) :
    literalCoefficient w p = coefficient w p := by
  have h : nonpos (nbase w) (target (nbase w) p) := by
    intro i hi
    have hh : ¬ (3 ≤ i ∧ i < nbase w) := by
      intro hi'
      simp [free,hi'] at hi
    simp [target,hh]
  rw [literalCoefficient,bezoutProduct,mult_quads,target_step,
    mult_edges (m := nbase w+p) (outer w p) (fit_join (fibonacci w).1 p) _ h,
    coefficient,assignments,← List.countP_eq_length_filter,count_exact]

theorem product_fibonacci (w : List Pivot.Lettre) (p : Nat) :
    literalCoefficient w p = 2^(w.length+3)*Pivot.fib (w.length+3) :=
  (literal_eq w p).trans (all_words w p)

end FibEdges
