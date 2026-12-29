module

public import Growth
public import Seed

@[expose] public section

noncomputable section
namespace Split3.Gauge
open FibReal Filter FibTree
open scoped Topology ContDiff

structure Net where
  I : Type
  E : Type
  [vi : Fintype I]
  [ei : Fintype E]
  [ed : DecidableEq E]
  G : E → I × I
  a : I
  b : I
  c : I
  d : I
  t : I
  ad : E
  at' : E

attribute [instance] Net.vi Net.ei Net.ed

def startNet : Net where
  I := Fin 6
  E := Fin 12
  G := octG
  a := 0
  b := 1
  c := 4
  d := 2
  t := 3
  ad := 2
  at' := 3

def Net.spawn (g : Net) (ad : g.E) (d : g.I) : Net where
  I := Option g.I
  E := g.E ⊕ Fin 3
  G := nextG g.G ad g.a g.b g.c d
  a := none
  b := some g.a
  c := some d
  d := some g.b
  t := some g.c
  ad := .inr 0
  at' := .inr 1

def Net.step (g : Net) : Pivot.Lettre → Net
  | .D => g.spawn g.ad g.d
  | .E => g.spawn g.at' g.t

def spaceGraph (w : List Pivot.Lettre) := w.foldl Net.step startNet

def rat (x : ℝ) : Prop := ∃ r : ℚ, (r : ℝ) = x
theorem rat_add {a b : ℝ} (ha : rat a) (hb : rat b) : rat (a+b) := by
  obtain ⟨r,rfl⟩ := ha
  obtain ⟨s,rfl⟩ := hb
  exact ⟨r+s,by simp⟩
theorem rat_sub {a b : ℝ} (ha : rat a) (hb : rat b) : rat (a-b) := by
  obtain ⟨r,rfl⟩ := ha
  obtain ⟨s,rfl⟩ := hb
  exact ⟨r-s,by simp⟩

theorem rat_tariff {I E : Type} [DecidableEq E] {G : E → I × I}
    {ad : E} {A B C D T : I} (inc : Incidence G ad A B C D T)
    {p : X I} (hp : ∀ e, rat (FibReal.sq (edge G e p)))
    {h : ℝ} (hh : rat (h^2)) (e : E ⊕ Fin 3) : rat (tariff G ad A B C D p h e) := by
  have rad {i : I} {f : E} (he : Touch G f A i) : rat (FibReal.sq (ray A i p)) := by
    rw [←he.sq];exact hp f
  obtain ⟨_,_,u⟩ := inc.ab
  obtain ⟨_,_,v⟩ := inc.ac
  cases e with
  | inl e => simp only [tariff]; split; exact hh;exact hp e
  | inr j =>
    simp only [tariff]
    split
    · exact rat_sub (rad u) hh
    split
    · exact rat_sub (rad v) hh
    · exact rat_add (rad inc.release) hh

theorem small_tenth {P : ℝ → Prop} (hp : ∀ᶠ h in 𝓝 (0:ℝ), h ≠ 0 → P h) :
    ∃ h : ℝ, 0 < h ∧ rat (h^2) ∧ P h := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/10 by norm_num) (show (1:ℝ)/10 < 1 by norm_num)
  obtain ⟨m,hm⟩ := (ht.eventually hp).exists
  have pos : 0 < ((1:ℝ)/10)^m := pow_pos (by norm_num) _
  exact ⟨_,pos,⟨(((1:ℚ)/10)^m)^2,by push_cast; rfl⟩,hm pos.ne'⟩

structure Achieved (n : ℕ) (g : Net) : Prop where
  size : Fintype.card g.I = 6+n
  count : Fintype.card g.E + 6 = 3*Fintype.card g.I
  left : Incidence g.G g.ad g.a g.b g.c g.d g.t
  right : Incidence g.G g.at' g.a g.b g.c g.t g.d
  witness : ∃ p : Branch n → X g.I, Pack n g.G g.a g.b g.c g.d g.t p ∧
    ∀ i e, rat (FibReal.sq (edge g.G e (p i)))

theorem octStart : Achieved 0 startNet := by
  refine ⟨by decide,by decide,octLeft,octRight,octP,
    ⟨octRigid,octPivot,octAlign,octInjective,octSame,octSeparate⟩,?_⟩
  intro i e
  change Fin 12 at e
  change rat (FibReal.sq (edge octG e (octP i)))
  rw [octMetric]
  change ∃ r : ℚ, (r : ℝ) = octLength e
  refine ⟨(![1,4,9,16,10,13,17,20,1026,1032,1042,1056] : Fin 12 → ℚ) e,?_⟩
  fin_cases e <;> norm_num [octLength]

theorem Achieved.advance {n : ℕ} {g : Net} (s : Achieved n g) {d t : g.I} {ad : g.E}
    (inc : Incidence g.G ad g.a g.b g.c d t)
    {p : Branch n → X g.I} (pk : Pack n g.G g.a g.b g.c d t p)
    (r : ∀ i e, rat (FibReal.sq (edge g.G e (p i)))) :
    Achieved (n+1) (g.spawn ad d) := by
  have hi := carryInc inc
  obtain ⟨h,_,hh,q,pq,hq⟩ := small_tenth (grow_family s.count inc pk)
  refine ⟨?_,?_,hi.1,hi.2,q,pq,?_⟩
  · change Fintype.card (Option g.I) = _
    rw [Fintype.card_option,s.size];omega
  · change Fintype.card (g.E ⊕ Fin 3) + 6 = 3 * Fintype.card (Option g.I)
    rw [Fintype.card_sum,Fintype.card_option,Fintype.card_fin];have := s.count;omega
  · intro i e
    have bn : Nonempty (Branch n) := by
      have ex := (nextEquiv (A:=fun j : Branch n => FibTree.aligned j.val = true) (fun _ => Iff.rfl)).symm i
      exact ⟨ex.1.val.1⟩
    obtain ⟨j⟩ := bn
    exact (hq i j e).symm ▸ rat_tariff inc (r j) hh e

theorem Achieved.step {n : ℕ} {g : Net} (s : Achieved n g) (l : Pivot.Lettre) :
    Achieved (n+1) (g.step l) := by
  obtain ⟨p,h,r⟩ := s.witness
  cases l with
  | D => exact s.advance s.left h r
  | E => exact s.advance s.right h.flip r

theorem spatial (w : List Pivot.Lettre) : Achieved w.length (spaceGraph w) := by
  have aux (v : List Pivot.Lettre) (n : ℕ) (g : Net) (s : Achieved n g) :
      Achieved (n+v.length) (v.foldl Net.step g) := by
    induction v generalizing n g with
    | nil => exact s
    | cons l v ih =>
      rw [List.foldl_cons,List.length_cons,show n+(v.length+1) = n+1+v.length by omega]
      exact ih (n+1) _ (s.step l)
  simpa only [spaceGraph,Nat.zero_add] using aux w 0 startNet octStart

theorem real_family (w : List Pivot.Lettre) (poles : ℕ) :
    let g := spaceGraph w
    Fintype.card g.I = 6 + w.length ∧
    Fintype.card (Branch w.length) = 2^(w.length+3)*Pivot.fib (w.length+3) ∧
    Fintype.card (Branch w.length) = FibEdges.literalCoefficient w poles ∧
    ∃ p : Branch w.length → X g.I, Pack w.length g.G g.a g.b g.c g.d g.t p ∧
      ∀ i e, rat (FibReal.sq (edge g.G e (p i))) := by
  exact ⟨(spatial w).size,(card_degree w poles).trans
    (FibEdges.product_fibonacci w poles),card_degree w poles,(spatial w).witness⟩
end Split3.Gauge
