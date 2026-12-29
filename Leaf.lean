module

public import Hilbert
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

noncomputable section
namespace FibHilbert

open Submodule
variable {ι R : Type} [CommRing R] [Algebra ℂ R] {U : ι → Linear R}

def tag (F : ι → ℕ → R) (u : Form ι ℕ) : Form ι R := (u.1,F u.1 u.2)
def tagged (F : ι → ℕ → R) (P : Pairs ι ℕ) : Pairs ι R :=
  P.map fun u => (tag F u.1,tag F u.2)

def inventory : Pairs ι ℕ → List (Form ι ℕ) → List (Form ι ℕ)
  | [],L => L
  | (x,y)::ps,L => inventory ps (x::y::L)

theorem inv_mono {l r : List (Form ι ℕ)} (h : l.Sublist r) (P : Pairs ι ℕ) :
    (inventory P l).Sublist (inventory P r) := by
  induction P generalizing l r with
  | nil => exact h
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    exact ih ((h.cons_cons y).cons_cons x)

def Generators (U : ι → Linear R) (F : ι → ℕ → R) (K : ℕ) : Prop :=
  (∀ i h, F i h ∈ U i) ∧ ∀ i (T : Finset ℕ), T.card = K →
    U i ≤ Submodule.span ℂ (F i '' (T : Set ℕ))

theorem Generators.large {K : ℕ} {F : ι → ℕ → R} (gen : Generators U F K)
    {i : ι} {T : Finset ℕ} {W : Linear R}
    (h : K ≤ T.card) (inc : ∀ a ∈ T, F i a ∈ W) : U i ≤ W := by
  obtain ⟨t,ht,eq⟩ := Finset.exists_subset_card_eq h
  refine (gen.2 i t eq).trans (span_le.mpr ?_)
  rintro _ ⟨a,ha,rfl⟩
  exact inc a (ht ha)

variable [DecidableEq ι]

def Counts (accept : List ι → Bool) (K N : ℕ) : Prop :=
  ∀ xs : List ι, xs.length = N →
    if accept xs then ∀ i, K ≤ xs.count i + 1 else ∃ i, K ≤ xs.count i

theorem selected (F : ι → ℕ → R) (L : List (Form ι ℕ)) (h : L.Nodup) (i : ι) :
    ∃ T : Finset ℕ, T.card = (L.map Prod.fst).count i ∧
      ∀ a ∈ T, F i a ∈ block (L.map (tag F)) i := by
  let l := L.filter (fun x => x.1 == i)
  have eql (x : Form ι ℕ) (hx : x ∈ l) : x.1 = i :=
    eq_of_beq (List.mem_filter.mp hx).2
  have hn : (l.map Prod.snd).Nodup := by
    refine List.Nodup.map_on ?_ (h.filter _)
    intro x hx y hy he
    exact Prod.ext ((eql x hx).trans (eql y hy).symm) he
  refine ⟨(l.map Prod.snd).toFinset,?_,?_⟩
  · rw [List.toFinset_card_of_nodup hn,List.length_map,List.count_eq_length_filter,
      List.filter_map,List.length_map]
    rfl
  · intro a ha
    obtain ⟨⟨j,b⟩,hj,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have hji : j = i := eql _ hj
    change b = a at e
    subst j;subst b
    apply subset_span
    exact List.mem_map.mpr ⟨(i,a),(List.mem_filter.mp hj).1,rfl⟩

theorem general_count {K : ℕ} {F : ι → ℕ → R} {accept : List ι → Bool}
    (gen : Generators U F K) (P : Pairs ι ℕ) (L : List (Form ι ℕ))
    (fresh : (inventory P L).Nodup) (count : Counts accept K (P.length + L.length)) :
    general U accept (tagged F P) (L.map (tag F)) := by
  induction P generalizing L with
  | nil =>
    have h := count (L.map Prod.fst) (by simp)
    change general U accept [] _ 
    rw [general,List.map_map,show Prod.fst ∘ tag F = Prod.fst from rfl]
    split at h <;> rename_i s
    · rw [ite_eq_left s]
      intro i
      obtain ⟨T,ht,inc⟩ := selected F L fresh i
      obtain ⟨a,ha⟩ := T.exists_notMem
      refine ⟨F i a,gen.1 i a,gen.large (T:=insert a T) ?_ ?_⟩
      · rw [Finset.card_insert_of_notMem ha,ht];exact h i
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl|hb
        · exact mem_sup_right (mem_span_singleton_self _)
        · exact mem_sup_left (inc b hb)
    · rw [ite_eq_right s]
      obtain ⟨i,hi⟩ := h
      obtain ⟨T,ht,inc⟩ := selected F L fresh i
      exact ⟨i,gen.large (T:=T) (by rw [ht];exact hi) inc⟩
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    have left := fresh.sublist (inv_mono (((List.Sublist.refl L).cons y).cons_cons x) ps)
    have right := fresh.sublist (inv_mono ((List.Sublist.refl (y::L)).cons x) ps)
    have h (u : Form ι ℕ) : Counts accept K (ps.length + (u::L).length) := by
      simpa only [List.length_cons,Nat.succ_add,Nat.add_succ] using count
    exact ⟨gen.1 x.1 x.2,gen.1 y.1 y.2,ih _ left (h _),ih _ right (h _)⟩

end FibHilbert
