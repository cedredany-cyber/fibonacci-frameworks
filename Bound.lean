module

public import Hilbert

@[expose] public section

noncomputable section
namespace FibHilbert
open Submodule
variable {ι R : Type} [CommRing R] [Algebra ℂ R]
    {U : ι → Linear R} {d : Multiset ι} {V : Linear R}
    {L : List (Form ι R)} {P : Pairs ι R} {accept : List ι → Bool}

theorem merge {M N : Linear R} {f : R} {a b : ℕ}
    (h : ∃ L : List R, L.length ≤ a ∧ M ≤ (V ⊔ (ℂ ∙ f) * N) ⊔ space L)
    (k : ∃ L : List R, L.length ≤ b ∧ N ≤ V.comap (LinearMap.mulLeft ℂ f) ⊔ space L) :
    ∃ L : List R, L.length ≤ a+b ∧ M ≤ V ⊔ space L := by
  obtain ⟨A,ha,ea⟩ := h
  obtain ⟨B,hb,eb⟩ := k
  let C := A ++ B.map (fun x => f*x)
  have old : space A ≤ space C := span_mono fun x hx => List.mem_append_left _ hx
  have fresh : space B ≤ (space C).comap (LinearMap.mulLeft ℂ f) := by
    refine span_le.mpr ?_
    intro x hx
    change f*x ∈ space C
    exact subset_span (List.mem_append_right A (List.mem_map.mpr ⟨x,hx,rfl⟩) :
      f*x ∈ C)
  refine ⟨C,by simp only [C,List.length_append,List.length_map];omega,
    ea.trans (sup_le (sup_le le_sup_left ?_) (old.trans le_sup_right))⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_span_singleton_mul.mp hx
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp (eb hy)
  rw [mul_add]
  exact Submodule.add_mem _ (mem_sup_left (show f*u ∈ V from hu))
    (mem_sup_right (show f*v ∈ space C from fresh hv))

theorem leaf (h : Vanish U d V L) (hg : general U accept [] L) (hn : ∀ i, i ∈ d) :
    Covers U d V (score accept [] L) := by
  rw [general] at hg
  rw [score]
  split at hg <;> rename_i hh
  · rw [ite_eq_left hh]
    obtain ⟨r,hr⟩ := one_dim h hg
    refine ⟨[r],le_rfl,?_⟩
    simpa [space] using hr
  · rw [ite_eq_right hh]
    obtain ⟨i,hi⟩ := hg
    obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem (hn i)
    refine ⟨[],le_rfl,le_trans ?_ le_sup_left⟩
    rw [ht,cons]
    exact mul_le.mpr fun _ ha _ hb => block_vanish h i t ht (mul_mem_mul (hi ha) hb)

theorem left_branch {i j : ι} {f g : R} {t : Multiset ι}
    (h : Vanish U (i ::ₘ t) V L) (hp : Double U (i ::ₘ t) V (((i,f),(j,g))::P)) :
    let W := V ⊔ (ℂ ∙ f) * piece U t
    Vanish U (i ::ₘ t) W ((i,f)::L) ∧ Double U (i ::ₘ t) W P := by
  refine ⟨?_,?_⟩
  · intro l z hz s he x hx
    rcases List.mem_cons.mp hz with h1|h1
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h1
      have et := le_antisymm ((Multiset.cons_le_cons_iff _).mp he.le) ((Multiset.cons_le_cons_iff _).mp he.ge)
      subst s
      exact mem_sup_right (mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩)
    · exact mem_sup_left (h _ _ h1 s he x hx)
  · intro a u b v huv s he x hx
    exact mem_sup_left (hp _ _ _ _ (List.mem_cons_of_mem _ huv) _ he _ hx)

theorem right_branch {i j : ι} {f g : R} {t : Multiset ι} (hf : f ∈ U i)
    (h : Vanish U (i ::ₘ t) V L) (hp : Double U (i ::ₘ t) V (((i,f),(j,g))::P)) :
    let W := V.comap (LinearMap.mulLeft ℂ f)
    Vanish U t W ((j,g)::L) ∧ Double U t W P := by
  have hm (d) (x : R) (hx : x ∈ piece U d) : f*x ∈ piece U (i ::ₘ d) := by
    rw [cons];exact mul_mem_mul hf hx
  refine ⟨?_,?_⟩
  · intro l z hz s he x hx
    change f * (z*x) ∈ V
    rcases List.mem_cons.mp hz with h1|h1
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h1
      rw [←mul_assoc]
      exact hp _ _ _ _ List.mem_cons_self s (by rw [he]) _ hx
    · rw [mul_left_comm]
      exact h _ _ h1 (i ::ₘ s) (by rw [he,Multiset.cons_swap]) _ (hm s _ hx)
  · intro a u b v huv s he x hx
    change f * (u*v*x) ∈ V
    rw [mul_left_comm]
    exact hp _ _ _ _ (List.mem_cons_of_mem _ huv) (i ::ₘ s)
      (by rw [he,Multiset.cons_swap i a,Multiset.cons_swap i b]) _ (hm s _ hx)

/-- The Hilbert function bound by binary choices. No transversality theorem
    or assumption on the number of roots occurs in this lemma. -/
theorem split [DecidableEq ι] (hg : general U accept P L)
    (h : Vanish U d V L) (hp : Double U d V P)
    (hn : ∀ i, P.length < d.count i) : Covers U d V (score accept P L) := by
  induction P generalizing d L V with
  | nil =>
    apply leaf h hg
    intro i
    exact Multiset.count_pos.mp (hn i)
  | cons pair P ih =>
    obtain ⟨⟨i,f⟩,⟨j,g⟩⟩ := pair
    rw [general] at hg
    obtain ⟨hf,_,hl,hr⟩ := hg
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp
      (show 0 < d.count i from Nat.lt_of_le_of_lt (Nat.zero_le _) (hn i)))
    obtain ⟨a,b⟩ := left_branch h hp
    obtain ⟨c,e⟩ := right_branch hf h hp
    rw [score]
    refine merge (ih hl a b ?_) (ih hr c e ?_)
    · intro l; specialize hn l; rw [List.length_cons] at hn; omega
    · intro l; specialize hn l; rw [List.length_cons,Multiset.count_cons] at hn
      split at hn <;> omega
end FibHilbert
