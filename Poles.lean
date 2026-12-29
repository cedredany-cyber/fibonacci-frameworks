module

public import Enumerate

@[expose] public section

namespace FibEdges

/-- Add p new vertices labelled n, ..., n+p-1, each joined to all
    predecessors. This constructs the graph join before any filtering. -/
def join (n : Nat) (es : Edges) : Nat → Edges
 | 0 => es
 | p+1 => star (n+p) (List.range (n+p)) (join n es p)

def free (n i : Nat) : Bool := decide (3 ≤ i ∧ i < n)
def outside (n : Nat) (e : Nat × Nat) := free n e.1 || free n e.2
def mobile (n : Nat) := (List.range n).filter (free n)

theorem mobile_iff (n i : Nat) : i ∈ mobile n ↔ 3 ≤ i ∧ i < n := by
  simp [mobile,free]

theorem mobile_nodup (n : Nat) : (mobile n).Nodup :=
  List.Pairwise.filter _ List.nodup_range

theorem mobile_low (n p : Nat) : Low (n+p) (mobile n) := by
  intro i hi
  have := (mobile_iff n i).mp hi
  omega

theorem strip_star (n p : Nat) (vs : List Nat) (es : Edges) :
    (star (n+p) vs es).filter (outside n) =
    star (n+p) (vs.filter (free n)) (es.filter (outside n)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have h : outside n (n+p,v) = free n v := by
      have hh : ¬ (n+p < n) := by omega
      simp [outside,free,hh]
    rw [star,List.filter_cons,h,List.filter_cons,ih]
    split <;> rfl

theorem strip_mobile (n p : Nat) :
    (List.range (n+p)).filter (free n) = mobile n := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have hh : ¬ (n+p < n) := by omega
    rw [← Nat.add_assoc, List.range_succ, List.filter_append, ih]
    have hn : free n (n+p) = false := by simp [free, hh]
    simp [hn]

theorem strip_join (n p : Nat) (es : Edges) :
    (join n es (p+1)).filter (outside n) =
      star (n+p) (mobile n) ((join n es p).filter (outside n)) := by
  rw [join,strip_star,strip_mobile]

theorem strip_graph {g : G} (h : Valid g) :
    g.graph.filter (outside (g.a+1)) = g.edges := by
  have he : g.edges.filter (outside (g.a+1)) = g.edges := by
    apply List.filter_eq_self.mpr
    intro e hmem
    have hu := (h.clean.2.1 e hmem).1
    have hv := (h.clean.2.2 _ hmem).1
    simp [outside,free,hu,hv]
  rw [G.graph, List.filter_append,he]
  simp [triangle,outside,free]

theorem fit_join {g : G} (h : Valid g) (p : Nat) :
    Fits (g.a+1+p) ((join (g.a+1) g.graph p).filter (outside (g.a+1))) := by
  induction p with
  | zero => rw [join,strip_graph h]; exact h.clean.2.2
  | succ p ih => rw [strip_join]; exact star_fits ih (mobile_low _ p)

theorem star_decreasing {n : Nat} {vs : List Nat} (hl : Low n vs)
    {es : Edges} (he : ∀ e ∈ es, e.2 < e.1) :
    ∀ e ∈ star n vs es, e.2 < e.1 := by
  induction vs with
  | nil => exact he
  | cons v vs ih =>
    obtain ⟨hv,ht⟩ := low_cons.mp hl
    intro e hin
    rw [star,List.mem_cons] at hin
    rcases hin with rfl|hin
    · exact hv
    · exact ih ht e hin

theorem star_simple {n : Nat} {vs : List Nat} (hv : vs.Nodup)
    {es : Edges} (he : Fits n es) (hn : es.Nodup) : (star n vs es).Nodup := by
  have mem (x : Nat) (l : List Nat) : (n,x) ∈ star n l es ↔ x ∈ l := by
    induction l with
    | nil => simp [star,fresh he]
    | cons y ys ih => simp [star,ih]
  induction vs with
  | nil => exact hn
  | cons v vs ih =>
    rw [star,List.nodup_cons,mem]
    rw [List.nodup_cons] at hv
    exact ⟨hv.1,ih hv.2⟩

theorem join_clean {g : G} (h : Valid g) (p : Nat) :
    let E := (join (g.a+1) g.graph p).filter (outside (g.a+1))
    E.Nodup ∧ ∀ e ∈ E, e.2 < e.1 := by
  induction p with
  | zero =>
    dsimp only
    rw [join,strip_graph h]
    exact ⟨h.clean.1,fun e he => (h.clean.2.1 e he).2⟩
  | succ p ih =>
    dsimp only
    rw [strip_join]
    exact ⟨star_simple (mobile_nodup _) (fit_join h p) ih.1,
      star_decreasing (mobile_low _ p) ih.2⟩

def takeAll : List Nat → Cap → Cap
 | [], q => q
 | v::vs, q => takeAll vs (dec q v)

theorem takeAll_at (vs : List Nat) (hv : vs.Nodup) (q : Cap) (i : Nat) :
    takeAll vs q i = q i - (if i ∈ vs then 1 else 0) := by
  induction vs generalizing q with
  | nil => simp [takeAll]
  | cons v vs ih =>
    rw [List.nodup_cons] at hv
    rw [takeAll,ih hv.2]
    by_cases h : i = v
    · subst i; simp [dec,hv.1]
    · simp [dec,h]

/-- A zero slot on the new pole forces every edge to the old endpoint. -/
theorem forced {n : Nat} {vs : List Nat} {es : Edges}
    (hl : Low n vs) (he : Fits n es) (q : Cap) (hz : q n = 0) :
    ways (n+1) (star n vs es) q = ways n es (takeAll vs q) := by
  induction vs generalizing q with
  | nil => simp [star,forget he,hz,takeAll]
  | cons v vs ih =>
    obtain ⟨hv,ht⟩ := low_cons.mp hl
    rw [star,ways,negative (Nat.lt_succ_self n) _ (dec q n) (by simp [dec,hz]),
      Nat.zero_add,ih ht _ (by simp [dec,Nat.ne_of_gt hv,hz]),takeAll]

def target (n p i : Nat) : Int := if 3 ≤ i ∧ i < n then 3+(p:Int) else 0

theorem target_step (n p : Nat) : takeAll (mobile n) (target n (p+1)) = target n p := by
  funext i
  rw [takeAll_at _ (mobile_nodup _)]
  simp only [mobile_iff]
  unfold target
  split <;> omega

theorem joined_count {g : G} (h : Valid g) (p : Nat) :
    ways (g.a+1+p) ((join (g.a+1) g.graph p).filter (outside (g.a+1)))
      (target (g.a+1) p) = g.M := by
  induction p with
  | zero =>
    rw [join,strip_graph h]
    exact ways_congr _ (by intro i hi; simp [target,slots,hi])
  | succ p ih =>
    rw [strip_join,← Nat.add_assoc (g.a+1) p 1,forced (mobile_low _ p) (fit_join h p) (target (g.a+1) (p+1))
      (by simp [target,show ¬(g.a+1+p < g.a+1) by omega]),target_step,ih]

end FibEdges
