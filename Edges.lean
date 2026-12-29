module

public import Pivot

@[expose] public section

/-!
Direct endpoint enumeration, with no transfer formula assumed.
The auxiliary capacities are integers so that overshooting a capacity
never leads to truncation. The first three labels are pinned.
-/
namespace FibEdges

abbrev Edges := List (Nat × Nat)
abbrev Cap := Nat → Int

def dec (q : Cap) (a i : Nat) : Int := q i - (if i = a then 1 else 0)

def empty : Nat → Cap → Nat
 | 0, _ => 1
 | n+1, q => if q n = 0 then empty n q else 0

/-- Count by expanding the two terms of every edge, including those
    incident to an anchor. The anchor target is zero. -/
def ways (n : Nat) : Edges → Cap → Nat
 | [], q => empty n q
 | (a,b)::es, q => ways n es (dec q a) + ways n es (dec q b)

def Fits (n : Nat) (es : Edges) : Prop :=
  ∀ e ∈ es, e.1 < n ∧ e.2 < n

theorem cons_fits {n a b : Nat} {es : Edges} :
    Fits n ((a,b)::es) ↔ a < n ∧ b < n ∧ Fits n es := by
  simp [Fits, and_assoc]

theorem empty_congr {n : Nat} {q r : Cap} (h : ∀ i < n, q i = r i) :
    empty n q = empty n r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [empty, empty, h n (by omega), ih (fun i hi => h i (by omega))]

theorem ways_congr {n : Nat} (es : Edges) {q r : Cap} (h : ∀ i < n, q i = r i) :
    ways n es q = ways n es r := by
  induction es generalizing q r with
  | nil => exact empty_congr h
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    rw [ways, ways]
    rw [ih (q := dec q a) (r := dec r a) (by intro i hi; simp [dec, h i hi]),
        ih (q := dec q b) (r := dec r b) (by intro i hi; simp [dec, h i hi])]

theorem forget {n : Nat} {es : Edges} (fe : Fits n es) (q : Cap) :
    ways (n+1) es q = if q n = 0 then ways n es q else 0 := by
  induction es generalizing q with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨ha,hb,h⟩ := cons_fits.mp fe
    rw [ways, ways, ih h, ih h]
    have h₁ : dec q a n = q n := by simp [dec, Nat.ne_of_gt ha]
    have h₂ : dec q b n = q n := by simp [dec, Nat.ne_of_gt hb]
    rw [h₁,h₂]
    split <;> rfl

def star (n : Nat) : List Nat → Edges → Edges
 | [], es => es
 | v::vs, es => (n,v)::star n vs es

def Low (n : Nat) (vs : List Nat) : Prop := ∀ v ∈ vs, v < n

theorem low_cons {n v : Nat} {vs : List Nat} :
    Low n (v::vs) ↔ v < n ∧ Low n vs := by simp [Low]

theorem star_fits {n : Nat} {es : Edges} (fe : Fits n es)
    {vs : List Nat} (hl : Low n vs) : Fits (n+1) (star n vs es) := by
  induction vs with
  | nil =>
    intro e he
    obtain ⟨h₁,h₂⟩ := fe e he
    exact ⟨by omega,by omega⟩
  | cons v vs ih =>
    obtain ⟨hv,h⟩ := low_cons.mp hl
    exact cons_fits.mpr ⟨by omega,by omega,ih h⟩

/-- All star edges terminate at n if n needs the whole star.
    If it needs more, no assignment can fill it. -/
theorem top {n : Nat} {es : Edges} (fe : Fits n es)
    {vs : List Nat} (hl : Low n vs) (q : Cap) (hq : (vs.length : Int) ≤ q n) :
    ways (n+1) (star n vs es) q =
      if q n = (vs.length : Int) then ways n es q else 0 := by
  induction vs generalizing q with
  | nil => exact forget fe q
  | cons v vs ih =>
    obtain ⟨hv,h⟩ := low_cons.mp hl
    have d : dec q n n = q n - 1 := by simp [dec]
    have e : dec q v n = q n := by simp [dec,Nat.ne_of_gt hv]
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one] at hq ⊢
    rw [star, ways, ih h _ (by rw [d]; omega), ih h _ (by rw [e]; omega), d, e]
    rw [ways_congr (q := dec q n) (r := q) es
      (by intro i hi; simp [dec,Nat.ne_of_lt hi])]
    repeat
      first | omega | split

def missing (n : Nat) (es : Edges) (q : Cap) : List Nat → Nat
 | [] => 0
 | v::vs => ways n es (dec q v) + missing n es q vs

theorem missing_congr {n : Nat} (es : Edges) {q r : Cap}
    (h : ∀ i < n, q i = r i) (vs : List Nat) :
    missing n es q vs = missing n es r vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [missing, missing, ih, ways_congr (q := dec q v) (r := dec r v) es
      (by intro i hi; simp [dec,h i hi])]

/-- Exactly one edge must choose the old endpoint if n needs all but one. -/
theorem one {n : Nat} {es : Edges} (fe : Fits n es)
    {vs : List Nat} (hl : Low n vs) (q : Cap) (hq : q n = (vs.length : Int)-1) :
    ways (n+1) (star n vs es) q = missing n es q vs := by
  induction vs generalizing q with
  | nil =>
    rw [star, forget fe, missing]
    simp at hq
    split <;> omega
  | cons v vs ih =>
    obtain ⟨hv,h⟩ := low_cons.mp hl
    have d : dec q n n = q n - 1 := by simp [dec]
    have e : dec q v n = q n := by simp [dec,Nat.ne_of_gt hv]
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one] at hq
    have eq : dec q v n = (vs.length : Int) := by omega
    rw [star, ways, ih h _ (by rw [d]; omega), top fe h (dec q v) (by omega), eq, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
    rw [missing_congr (q := dec q n) (r := q) es
      (by intro i hi; simp [dec,Nat.ne_of_lt hi]), missing, Nat.add_comm]

end FibEdges
