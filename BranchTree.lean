module

public import Upper

@[expose] public section

/-!
The split tree is explicit. No formula for its cardinality is assumed.
Paths are codes; the realisation map to direct classes requires geometry.
The first bit selects the aligned pair of the seed octahedron. The second
is the sign along the aligned line. The final two are transverse signs.
-/
namespace FibTree

inductive Path where
  | seed (bc positive first second : Bool)
  | W (x : Path) (positive : Bool)
  | S (x : Path) (positive : Bool)
deriving DecidableEq

def aligned : Path → Bool
  | .seed b _ _ _ => b
  | .W _ _ => true
  | .S _ _ => false

def valid : Nat → Path → Prop
  | 0, .seed _ _ _ _ => True
  | n+1, .W x _ => valid n x
  | n+1, .S x _ => valid n x ∧ aligned x = true
  | _, _ => False

def bits := [true,false]

def seeds : List Path :=
  bits.flatMap fun a => bits.flatMap fun b =>
    bits.flatMap fun c => bits.map fun d => .seed a b c d

def both (f : Path → Bool → Path) (xs : List Path) : List Path :=
  xs.map (fun x => f x true) ++ xs.map (fun x => f x false)

def grow (xs : List Path) : List Path :=
  both Path.W xs ++ both Path.S (xs.filter aligned)

def nodes : Nat → List Path
  | 0 => seeds
  | n+1 => grow (nodes n)

theorem mem_seed (x : Path) : x ∈ seeds ↔ valid 0 x := by
  cases x with
  | seed a b c d =>
    rw [valid]
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  | W x b => simp [valid,seeds,bits]
  | S x b => simp [valid,seeds,bits]

theorem mem_W (xs : List Path) (x : Path) (b : Bool) :
    Path.W x b ∈ grow xs ↔ x ∈ xs := by
  cases b <;> simp [grow,both]

theorem mem_S (xs : List Path) (x : Path) (b : Bool) :
    Path.S x b ∈ grow xs ↔ x ∈ xs ∧ aligned x = true := by
  cases b <;> simp [grow,both]

theorem mem_nodes (n : Nat) (x : Path) : x ∈ nodes n ↔ valid n x := by
  induction n generalizing x with
  | zero => exact mem_seed x
  | succ n ih =>
    rw [nodes]
    cases x with
    | seed => simp [valid,grow,both]
    | W x b => rw [mem_W,ih,valid]
    | S x b => rw [mem_S,ih,valid]

theorem no_dups_both (f : Path → Bool → Path)
    (inj : ∀ x y b c, f x b = f y c → x = y ∧ b = c)
    {xs : List Path} (h : xs.Nodup) : (both f xs).Nodup := by
  have hm (b : Bool) : (xs.map (fun x => f x b)).Nodup :=
    List.Pairwise.map (fun x => f x b)
      (by intro x y heq hf; exact heq (inj x y b b hf).1) h
  apply List.nodup_append.mpr
  refine ⟨hm true,hm false,?_⟩
  intro x hx y hy he
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  exact Bool.noConfusion (inj u v _ _ he).2

theorem distinct (n : Nat) : (nodes n).Nodup := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have w := no_dups_both Path.W (fun _ _ _ _ h => Path.W.inj h) ih
    have s := no_dups_both Path.S (fun _ _ _ _ h => Path.S.inj h)
      (List.Pairwise.filter aligned ih)
    rw [nodes,grow,List.nodup_append]
    refine ⟨w,s,?_⟩
    intro x hx y hy he
    subst y
    cases x <;> simp [both] at hx hy

theorem length_both (f : Path → Bool → Path) (xs : List Path) :
    (both f xs).length = 2*xs.length := by
  simp [both,Nat.two_mul]

theorem aligned_children (xs : List Path) :
    (grow xs).countP aligned = 2*xs.length := by
  rw [grow,List.countP_append,List.countP_eq_length.mpr,List.countP_eq_zero.mpr,
      length_both,Nat.add_zero]
  · intro x hx
    cases x <;> simp [both,aligned] at hx ⊢
  · intro x hx
    cases x <;> simp [both,aligned] at hx ⊢

theorem census (n : Nat) :
    ((nodes n).length,(nodes n).countP aligned) = Pivot.RL n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [nodes,aligned_children,grow,List.length_append,length_both,length_both,
      ← List.countP_eq_length_filter,Pivot.RL,← ih]

theorem closed (n : Nat) :
    ((nodes n).length,(nodes n).countP aligned) =
    (2^(n+3)*Pivot.fib (n+3),2^(n+3)*Pivot.fib (n+2)) := by
  rw [census,Pivot.rl_mp,Pivot.mp_fib]

theorem exact_count (w : List Pivot.Lettre) (p : Nat) :
    (nodes w.length).length = FibEdges.coefficient w p := by
  rw [FibEdges.all_words]
  exact congrArg Prod.fst (closed w.length)

end FibTree

namespace FibTree

/-- All words of the given length, independent of the path enumeration. -/
def words : Nat → List (List Pivot.Lettre)
  | 0 => [[]]
  | n+1 => (words n).map (List.cons .D) ++ (words n).map (List.cons .E)

theorem mem_words (n : Nat) (w : List Pivot.Lettre) :
    w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons l w => cases l <;> simp [words,ih]

theorem uniform {α : Type} (xs : List α) (P : α → Nat → Prop)
    (h : ∀ x ∈ xs, ∃ m, ∀ k ≥ m, P x k) :
    ∃ m, ∀ k ≥ m, ∀ x ∈ xs, P x k := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨a,ha⟩ := h x (by simp)
    obtain ⟨b,hb⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨a+b,?_⟩
    intro k hk y hy
    rcases List.mem_cons.mp hy with rfl|hin
    · exact ha k (by omega)
    · exact hb k (by omega) y hin

abbrev Test := List Pivot.Lettre → Path → Pivot.Lettre → Nat → Prop

def allAt (P : Test) (n k : Nat) :=
  ∀ (w : List Pivot.Lettre), w.length = n → ∀ x, valid n x → ∀ l, P w x l k

/-- k codes the common length h = 10^(-k). Only eventual validity of
    each individual local test is assumed, never a global threshold. -/
theorem one_length (n : Nat) (P : Test)
    (h : ∀ w : List Pivot.Lettre, w.length = n → ∀ x, valid n x → ∀ l,
      ∃ m, ∀ k ≥ m, P w x l k) :
    ∃ m, ∀ k ≥ m, allAt P n k := by
  have a (w : List Pivot.Lettre) (hw : w ∈ words n) :
      ∃ m, ∀ k ≥ m, ∀ x ∈ nodes n, ∀ l, P w x l k := by
    refine uniform (nodes n) (fun x k => ∀ l, P w x l k) ?_
    intro x hx
    have H := h w ((mem_words n w).mp hw) x ((mem_nodes n x).mp hx)
    obtain ⟨u,hu⟩ := H .D
    obtain ⟨v,hv⟩ := H .E
    refine ⟨u+v,?_⟩
    intro k hk l
    cases l with
    | D => exact hu k (by omega)
    | E => exact hv k (by omega)
  obtain ⟨m,hm⟩ := uniform (words n) (fun w k => ∀ x ∈ nodes n, ∀ l, P w x l k) a
  exact ⟨m,fun k hk w hw x hx => hm k hk w ((mem_words n w).mpr hw) x
      ((mem_nodes n x).mpr hx)⟩

/-- History is recorded newest exponent first. The invariant I records
    which real metrics already pass the geometric constraints. -/
theorem schedule (I : List Nat → Prop) (P : List Nat → Test)
    (init : I [])
    (local_test : ∀ s, I s → ∀ w : List Pivot.Lettre, w.length = s.length →
      ∀ x, valid s.length x → ∀ l, ∃ m, ∀ k ≥ m, P s w x l k)
    (close : ∀ s, I s → ∀ k, allAt (P s) s.length k → I (k::s)) :
    ∃ (H : Nat → List Nat) (K : Nat → Nat), H 0 = [] ∧
      (∀ n, H (n+1) = K n :: H n) ∧ (∀ n, (H n).length = n ∧ I (H n)) ∧
      (∀ n, allAt (P (H n)) n (K n)) ∧ (∀ n, K n < K (n+1)) := by
  let State := {s : List Nat // I s}
  have next (s : State) :
      ∃ k, (s.val.headD 0 < k) ∧ allAt (P s.val) s.val.length k := by
    obtain ⟨m,h⟩ := one_length _ _ (local_test _ s.property)
    exact ⟨m + (s.val.headD 0) + 1,by omega,h _ (by omega)⟩
  let pick (s : State) := Classical.choose (next s)
  have pick_ok (s : State) :
      s.val.headD 0 < pick s ∧ allAt (P s.val) s.val.length (pick s) :=
    Classical.choose_spec (next s)
  let step (s : State) : State :=
    ⟨pick s :: s.val, close _ s.property _ (pick_ok s).2⟩
  let states := fun n : Nat => Nat.rec (motive := fun _ => State)
    (⟨[],init⟩ : State) (fun _ s => step s) n
  let H := fun n => (states n).val
  let K := fun n => pick (states n)
  have hc (n : Nat) : H (n+1) = K n :: H n := rfl
  have hl (n : Nat) : (H n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hc,List.length_cons,ih]
  refine ⟨H,K,rfl,hc,(fun n => ⟨hl n,(states n).property⟩),?_,?_⟩
  · intro n
    have hh : allAt (P (H n)) (H n).length (K n) := (pick_ok (states n)).2
    rw [hl n] at hh
    exact hh
  · intro n
    have hh : (H (n+1)).headD 0 < K (n+1) := (pick_ok (states (n+1))).1
    rw [hc] at hh
    exact hh


end FibTree
