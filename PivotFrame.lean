module

public import Upper

@[expose] public section

namespace FibEdges

abbrev Adj (g : G) (i j : Nat) := key i j ∈ g.graph

abbrev Frame (g : G) : Prop :=
  ¬ Adj g g.b g.c ∧ ¬ Adj g g.d g.e ∧
  Adj g g.b g.d ∧ Adj g g.b g.e ∧ Adj g g.c g.d ∧ Adj g g.c g.e

theorem adj_swap (g : G) (i j : Nat) : Adj g i j ↔ Adj g j i := by
  simp only [Adj,key,Nat.max_comm i j,Nat.min_comm i j]

theorem Valid.pivot_adj {g : G} (h : Valid g) {v : Nat} (hv : v ≤ g.a) :
    Adj g g.a v ↔ v = g.b ∨ v = g.c ∨ v = g.d ∨ v = g.e := by
  rw [Adj,key,Nat.max_eq_left hv,Nat.min_eq_right hv]
  exact h.pivot_edges _

theorem Valid.inherited {g : G} (h : Valid g) (l : Pivot.Lettre) {i j : Nat}
    (hi : i ≤ g.a) (hj : j ≤ g.a) :
    Adj (g.step l) i j ↔ Adj g i j ∧ key i j ≠ (g.a,g.lost l) := by
  have ht := (h.split_edges l).2.2.2.2.2.2
  have hz : (key i j).1 ≠ g.a+1 := by simp [key]; omega
  have hne (x : Nat) : key i j ≠ (g.a+1,x) :=
    fun e => hz (congrArg Prod.fst e)
  unfold Adj
  rw [ht]
  simp only [star,List.mem_cons,hne,false_or]
  by_cases he : key i j = (g.a,g.lost l)
  · rw [he]
    simp [h.complete.2.1.not_mem_erase]
  · simp [he,List.mem_erase_of_ne he]

theorem Valid.frame_step {g : G} (h : Valid g) (hf : Frame g) (l : Pivot.Lettre) :
    Frame (g.step l) := by
  have b := h.lb
  have c := h.lc
  have d := h.ld
  have e := h.le
  let x := g.lost l
  have lox : x < g.a := by cases l <;> simp [x,G.lost,d,e]
  have xB : Adj g x g.b := by
    rw [adj_swap]
    cases l with
    | D => exact hf.2.2.1
    | E => exact hf.2.2.2.1
  have xC : Adj g x g.c := by
    rw [adj_swap]
    cases l with
    | D => exact hf.2.2.2.2.1
    | E => exact hf.2.2.2.2.2
  have hd := h.diff
  simp [List.nodup_cons] at hd
  have bx : g.b ≠ x := by cases l <;> simp only [x,G.lost] <;> omega
  have cx : g.c ≠ x := by cases l <;> simp only [x,G.lost] <;> omega
  have below {i j} (hi : i < g.a) (hj : j < g.a) :
      Adj (g.step l) i j ↔ Adj g i j := by
    rw [h.inherited l (by omega) (by omega)]
    have ne : key i j ≠ (g.a,g.lost l) := by
      intro he
      have hh := congrArg Prod.fst he
      simp only [key] at hh
      omega
    simp [ne]
  have arm {i} (hi : i < g.a) (hne : i ≠ x) (had : Adj g g.a i) :
      Adj (g.step l) g.a i := by
    apply (h.inherited l (by omega) (by omega)).mpr
    exact ⟨had,fun he => hne (by simpa [key,Nat.min_eq_right (Nat.le_of_lt hi),x] using (congrArg Prod.snd he))⟩
  have shape := (h.split_edges l).2.2
  unfold Frame
  rw [shape.1,shape.2.1,shape.2.2.1,shape.2.2.2.1]
  refine ⟨?_,?_,arm b bx ?_,arm c cx ?_,(below lox b).mpr xB,(below lox c).mpr xC⟩
  · intro he
    have ne := ((h.inherited l (Nat.le_refl _) (Nat.le_of_lt lox)).mp he).2
    exact ne (by simp [key,Nat.max_eq_left (Nat.le_of_lt lox),Nat.min_eq_right (Nat.le_of_lt lox),x])
  · exact fun hz => hf.1 ((below b c).mp hz)
  · exact (h.pivot_adj (Nat.le_of_lt b)).mpr (Or.inl rfl)
  · exact (h.pivot_adj (Nat.le_of_lt c)).mpr (Or.inr (Or.inl rfl))

def K4Free (g : G) : Prop :=
  ∀ i j k l : Nat, i < j → j < k → k < l → l ≤ g.a →
    Adj g i j → Adj g i k → Adj g j k →
    Adj g l i → Adj g l j → Adj g l k → False

set_option synthInstance.maxSize 4096
theorem initial_frame : Frame start := by
  decide +kernel

theorem initial_no_four : K4Free start := by
  have aux : ∀ i j k l : Fin 6, i < j → j < k → k < l →
      Adj start i.val j.val → Adj start i.val k.val → Adj start j.val k.val →
      Adj start l.val i.val → Adj start l.val j.val → Adj start l.val k.val → False := by
    decide +kernel
  intro i j k l hij hjk hkl hl
  change l ≤ 5 at hl
  exact aux ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩ ⟨l,by omega⟩ hij hjk hkl

theorem Valid.forbidden {g : G} (h : Valid g) (f : Frame g) {i j k : Nat}
    (hij : i < j) (hjk : j < k) (hk : k < g.a)
    (ij : Adj g i j) (ik : Adj g i k) (jk : Adj g j k)
    (ai : Adj g g.a i) (aj : Adj g g.a j) (ak : Adj g g.a k) : False := by
  have no {u v z t : Nat} (hn : ¬ Adj g u v) (hlt : z < t) (ha : Adj g z t)
      (hz : z = u ∨ z = v) (ht : t = u ∨ t = v) : False := by
    rcases hz with rfl|rfl <;> rcases ht with h₁|h₁ <;> subst_vars
    all_goals first | omega | exact hn ha | exact hn ((adj_swap _ _ _).mp ha)
  have part (x : Nat) (hx : x < g.a) (ha : Adj g g.a x) :
      (x = g.b ∨ x = g.c) ∨ (x = g.d ∨ x = g.e) := by
    have := (h.pivot_adj (Nat.le_of_lt hx)).mp ha
    omega
  rcases part i (by omega) ai with i₁|i₂ <;>
    rcases part j (by omega) aj with j₁|j₂ <;>
    rcases part k hk ak with k₁|k₂
  all_goals first
    | exact no f.1 hij ij i₁ j₁
    | exact no f.1 hjk jk j₁ k₁
    | exact no f.1 (Nat.lt_trans hij hjk) ik i₁ k₁
    | exact no f.2.1 hij ij i₂ j₂
    | exact no f.2.1 hjk jk j₂ k₂
    | exact no f.2.1 (Nat.lt_trans hij hjk) ik i₂ k₂

theorem Valid.K4_step {g : G} (h : Valid g) (f : Frame g) (h₄ : K4Free g)
    (t : Pivot.Lettre) : K4Free (g.step t) := by
  intro i j k l h₁ h₂ h₃ h₄' ij ik jk li lj lk
  have ha := (h.split_edges t).2.1
  by_cases hl : l = (g.step t).a
  · subst l
    exact (h.step t).forbidden (h.frame_step f t) h₁ h₂ h₃ ij ik jk li lj lk
  · have hh : l ≤ g.a := by omega
    exact h₄ i j k l h₁ h₂ h₃ hh
      ((h.inherited t (by omega) (by omega)).mp ij).1
      ((h.inherited t (by omega) (by omega)).mp ik).1
      ((h.inherited t (by omega) (by omega)).mp jk).1
      ((h.inherited t hh (by omega)).mp li).1
      ((h.inherited t hh (by omega)).mp lj).1
      ((h.inherited t hh (by omega)).mp lk).1

theorem pivot_frame (w : List Pivot.Lettre) :
    Frame (build w) ∧ K4Free (build w) ∧
    ∀ e ∈ triangle, e ∈ (build w).graph := by
  have carry (v : List Pivot.Lettre) (g : G) (h : Valid g) (f : Frame g) (h₄ : K4Free g) :
      Frame (v.foldl G.step g) ∧ K4Free (v.foldl G.step g) := by
    induction v generalizing g with
    | nil => exact ⟨f,h₄⟩
    | cons l v ih => exact ih _ (h.step l) (h.frame_step f l) (h.K4_step f h₄ l)
  exact ⟨(carry w start start_valid initial_frame initial_no_four).1,
    (carry w start start_valid initial_frame initial_no_four).2,
    fun _ he => List.mem_append.mpr (Or.inr he)⟩

end FibEdges
