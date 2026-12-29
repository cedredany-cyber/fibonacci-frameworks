module

public import ChildGraph
public import Seed
public import PivotFrame

@[expose] public section

/-!
Identification of the incidence map used in the real proof with the
ordered lists used in the endpoint-assignment proof.
-/
noncomputable section
namespace Split3.Gauge
open FibEdges

variable {I E : Type}

def edgeCode (f : I → Nat) (G : E → I × I) (e : E) : Nat × Nat :=
  FibEdges.key (f (G e).1) (f (G e).2)

def Enc (g : FibEdges.G) (G : E → I × I) (A B C D T : I) (ad at' : E) : Prop :=
  ∃ f : I → Nat,
    (∀ i, f i ≤ g.a) ∧ Function.Injective f ∧ (∀ n ≤ g.a, ∃ i, f i = n) ∧
    Function.Injective (edgeCode f G) ∧
    (∀ e, edgeCode f G e ∈ g.graph) ∧ (∀ z ∈ g.graph, ∃ e, edgeCode f G e = z) ∧
    f A = g.a ∧ f B = g.b ∧ f C = g.c ∧ f D = g.d ∧ f T = g.e ∧
    edgeCode f G ad = (g.a,g.d) ∧ edgeCode f G at' = (g.a,g.e)

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096

theorem initEnc : Enc FibEdges.start octG 0 1 4 2 3 2 3 := by
  let f (i : Fin 6) := FibEdges.label i.val
  have hn : ∀ n : Fin 6, ∃ i, f i = n.val := by unfold f; decide +kernel
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · unfold f; decide +kernel
  · unfold Function.Injective f; decide +kernel
  · exact fun n h => hn ⟨n,Nat.lt_succ_of_le h⟩
  · unfold Function.Injective f; decide +kernel
  · unfold f; decide +kernel
  · unfold f; decide +kernel

variable {g : FibEdges.G} {G : E → I × I} {A B C D T : I} {ad at' : E}

theorem Enc.bijections (h : Enc g G A B C D T ad at') :
    ∃ (f : I ≃ Fin (g.a+1)) (e : E ≃ {z // z ∈ g.graph}),
      (∀ j, (e j).val = FibEdges.key (f (G j).1).val (f (G j).2).val) ∧
      (f A).val = g.a ∧ (f B).val = g.b ∧ (f C).val = g.c ∧
      (f D).val = g.d ∧ (f T).val = g.e ∧
      (e ad).val = (g.a,g.d) ∧ (e at').val = (g.a,g.e) := by
  obtain ⟨f,le,inj,sur,ei,em,es,rest⟩ := h
  let v : I → Fin (g.a+1) := fun i => ⟨f i, Nat.lt_succ_of_le (le i)⟩
  let q : E → {z // z ∈ g.graph} := fun j => ⟨edgeCode f G j, em j⟩
  have hv : Function.Bijective v := by
    refine ⟨fun _ _ he => inj (congrArg Fin.val he), ?_⟩
    intro n
    obtain ⟨i,hi⟩ := sur n.val (Nat.le_of_lt_succ n.isLt)
    exact ⟨i, Fin.ext hi⟩
  have hq : Function.Bijective q := by
    refine ⟨fun _ _ he => ei (congrArg Subtype.val he), ?_⟩
    intro z
    obtain ⟨j,hj⟩ := es z.val z.property
    exact ⟨j, Subtype.ext hj⟩
  exact ⟨Equiv.ofBijective v hv, Equiv.ofBijective q hq, fun _ => rfl, rest⟩

variable [DecidableEq E]


theorem Enc.advance (h : Enc g G A B C D T ad at') (hv : Valid g)
    (l : _root_.Pivot.Lettre) (X : I) (ax : E)
    (hl : (l = .D ∧ X = D ∧ ax = ad) ∨ (l = .E ∧ X = T ∧ ax = at')) :
    Enc (g.step l) (nextG G ax A B C X) none (some A) (some X)
      (some B) (some C) (.inr 0) (.inr 1) := by
  obtain ⟨f,le,inj,sur,ei,em,es,ha,hb,hc,hd,ht,had,hat⟩ := h
  have hx : f X = g.lost l ∧ edgeCode f G ax = (g.a,g.lost l) := by
    rcases hl with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨hd,had⟩
    · exact ⟨ht,hat⟩
  have sb := hv.lb
  have sc := hv.lc
  have sx : g.lost l < g.a := by cases l with | D => exact hv.ld | E => exact hv.le
  have dist := hv.diff
  simp [List.nodup_cons] at dist
  have bc : g.b ≠ g.c := by omega
  have bx : g.b ≠ g.lost l := by cases l <;> simp only [FibEdges.G.lost] <;> omega
  have cx : g.c ≠ g.lost l := by cases l <;> simp only [FibEdges.G.lost] <;> omega
  obtain ⟨_,pa,pb,pc,pd,pe,pg⟩ := hv.split_edges l
  let f' : Option I → Nat := fun i => i.elim (g.a+1) f
  let K := edgeCode f' (nextG G ax A B C X)
  have cut : K (.inl ax) = (g.a+1,g.a) := by
    simp [K,edgeCode,nextG,f',FibEdges.key,ha]
  have z : K (.inr ⟨0,by decide⟩) = (g.a+1,g.b) := by
    change FibEdges.key (g.a+1) (f B) = _
    rw [hb,FibEdges.key,Nat.max_eq_left (by omega),Nat.min_eq_right (by omega)]
  have o : K (.inr ⟨1,by decide⟩) = (g.a+1,g.c) := by
    change FibEdges.key (g.a+1) (f C) = _
    rw [hc,FibEdges.key,Nat.max_eq_left (by omega),Nat.min_eq_right (by omega)]
  have t : K (.inr ⟨2,by decide⟩) = (g.a+1,g.lost l) := by
    change FibEdges.key (g.a+1) (f X) = _
    rw [hx.1,FibEdges.key,Nat.max_eq_left (by omega),Nat.min_eq_right (by omega)]
  have old (j : E) (hj : j ≠ ax) : K (.inl j) = edgeCode f G j := by
    simp [K,edgeCode,nextG,hj,f']
  have low (j : E) (u : Nat) : edgeCode f G j ≠ (g.a+1,u) := by
    intro he
    have hh := congrArg Prod.fst he
    simp only [edgeCode,FibEdges.key] at hh
    have := le (G j).1
    have := le (G j).2
    omega
  have kk : Function.Injective K := by
    intro e₁ e₂ he
    cases e₁ with
    | inl i =>
      cases e₂ with
      | inl j =>
        by_cases hi : i = ax
        · subst i
          by_cases hj : j = ax
          · rw [hj]
          rw [cut,old j hj] at he
          exact (low j g.a he.symm).elim
        by_cases hj : j = ax
        · subst j
          rw [old i hi,cut] at he
          exact (low i g.a he).elim
        rw [old i hi,old j hj] at he
        rw [ei he]
      | inr j =>
        by_cases hi : i = ax
        · subst i
          rw [cut] at he
          fin_cases j <;> simp only [z,o,t,Prod.mk.injEq] at he <;> omega
        rw [old i hi] at he
        fin_cases j <;> simp only [z,o,t] at he <;> exact (low i _ he).elim
    | inr i =>
      cases e₂ with
      | inl j =>
        by_cases hj : j = ax
        · subst j
          rw [cut] at he
          fin_cases i <;> simp only [z,o,t,Prod.mk.injEq] at he <;> omega
        rw [old j hj] at he
        fin_cases i <;> simp only [z,o,t] at he <;> exact (low j _ he.symm).elim
      | inr j =>
        fin_cases i <;> fin_cases j <;> first | rfl |
          (simp only [z,o,t,Prod.mk.injEq] at he; omega)
  refine ⟨f', ?_, ?_, ?_, kk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [pa]
    cases i with
    | none => exact Nat.le_refl _
    | some i => exact Nat.le_succ_of_le (le i)
  · intro i j he
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        change g.a+1 = f j at he
        have := le j
        omega
    | some i =>
      cases j with
      | none =>
        change f i = g.a+1 at he
        have := le i
        omega
      | some j => rw [inj (show f i = f j from he)]
  · intro n hn
    rw [pa] at hn
    by_cases h : n = g.a+1
    · exact ⟨none,h.symm⟩
    obtain ⟨i,hi⟩ := sur n (by omega)
    exact ⟨some i,hi⟩
  · intro j
    change K j ∈ _
    rw [pg]
    cases j with
    | inl i =>
      by_cases hi : i = ax
      · subst i
        rw [cut]
        exact .head _
      have ne : edgeCode f G i ≠ (g.a,g.lost l) := fun he => hi (ei (he.trans hx.2.symm))
      rw [old i hi]
      simp [FibEdges.star, List.mem_erase_of_ne ne,em]
    | inr i =>
      fin_cases i <;> simp only [z,o,t] <;> simp [FibEdges.star]
  · intro m hm
    rw [pg] at hm
    simp only [FibEdges.star,List.mem_cons] at hm
    rcases hm with rfl|rfl|rfl|rfl|hm
    · exact ⟨.inl ax,cut⟩
    · exact ⟨.inr 2,t⟩
    · exact ⟨.inr 0,z⟩
    · exact ⟨.inr 1,o⟩
    obtain ⟨i,hi⟩ := es _ (List.mem_of_mem_erase hm)
    have ne : i ≠ ax := by
      intro he
      subst i
      rw [← hi,hx.2] at hm
      exact hv.complete.2.1.not_mem_erase hm
    exact ⟨.inl i, (old i ne).trans hi⟩
  · exact pa.symm
  · exact ha.trans pb.symm
  · exact hx.1.trans pc.symm
  · exact hb.trans pd.symm
  · exact hc.trans pe.symm
  · rw [pa,pd]
    exact z
  · rw [pa,pe]
    exact o

theorem Enc.left (h : Enc g G A B C D T ad at') (hv : Valid g) :
    Enc (g.step .D) (nextG G ad A B C D) none (some A) (some D)
      (some B) (some C) (.inr 0) (.inr 1) :=
  h.advance hv .D D ad (Or.inl ⟨rfl,rfl,rfl⟩)

theorem Enc.right (h : Enc g G A B C D T ad at') (hv : Valid g) :
    Enc (g.step .E) (nextG G at' A B C T) none (some A) (some T)
      (some B) (some C) (.inr 0) (.inr 1) :=
  h.advance hv .E T at' (Or.inr ⟨rfl,rfl,rfl⟩)

end Split3.Gauge
