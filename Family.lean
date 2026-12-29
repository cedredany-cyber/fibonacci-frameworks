module

public import Edges

@[expose] public section

namespace FibEdges

/-- Labels 0,1,2 correspond to the anchors 1,2,5 in the article. The
    original labels 3,4,0 become 3,4,5. Later pivots retain their labels.
    The current pivot is a, the largest label. core omits the pivot and
    the three edges of the anchor triangle. -/
structure G where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  core : Edges

def start : G := ⟨5,0,4,1,3,[(4,3),(3,0),(3,2),(4,1),(4,2)]⟩

def G.swap (g : G) : G := {g with d := g.e, e := g.d}

def G.first (g : G) : G :=
  ⟨g.a+1,g.a,g.d,g.b,g.c,star g.a [g.b,g.c,g.e] g.core⟩

def G.step (g : G) (l : Pivot.Lettre) : G :=
  match l with
  | .D => g.first
  | .E => g.swap.first

def G.edges (g : G) : Edges := star g.a [g.b,g.c,g.d,g.e] g.core

def triangle : Edges := [(1,0),(2,0),(2,1)]

def G.graph (g : G) : Edges := g.edges ++ triangle

structure Valid (g : G) : Prop where
  fixed : 5 ≤ g.a
  fit : Fits g.a g.core
  lb : g.b < g.a
  lc : g.c < g.a
  ld : g.d < g.a
  le : g.e < g.a
  diff : [g.b,g.c,g.d,g.e].Nodup
  sorted : ∀ e ∈ g.core, 3 ≤ e.1 ∧ e.2 < e.1
  unique : g.core.Nodup

theorem start_valid : Valid start := by
  constructor <;> simp [start,Fits,List.nodup_cons]

theorem Valid.swap {g : G} (h : Valid g) : Valid g.swap := by
  refine ⟨h.fixed,h.fit,h.lb,h.lc,h.le,h.ld,?_,h.sorted,h.unique⟩
  have H := h.diff
  simp [G.swap,List.nodup_cons] at H ⊢
  omega

theorem fresh {a v : Nat} {es : Edges} (fe : Fits a es) :
    (a,v) ∉ es := by
  intro hv
  have h := (fe _ hv).1
  exact Nat.lt_irrefl a h

theorem Valid.first {g : G} (h : Valid g) : Valid g.first := by
  have h₁ := h.fixed
  have b := h.lb
  have c := h.lc
  have d := h.ld
  have e := h.le
  have diff := h.diff
  simp [List.nodup_cons] at diff
  refine ⟨Nat.le_succ_of_le h₁,star_fits h.fit ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [Low,b,c,e]
  · simp [G.first]
  · exact Nat.lt_succ_of_lt d
  · exact Nat.lt_succ_of_lt b
  · exact Nat.lt_succ_of_lt c
  · simp [G.first,List.nodup_cons]
    omega
  · intro f hf
    simp [G.first,star] at hf
    rcases hf with rfl | rfl | rfl | hin
    · exact ⟨by omega,b⟩
    · exact ⟨by omega,c⟩
    · exact ⟨by omega,e⟩
    · exact h.sorted f hin
  · simp [G.first,star,List.nodup_cons,fresh h.fit,h.unique]
    omega

theorem Valid.step {g : G} (h : Valid g) (l : Pivot.Lettre) :
    Valid (g.step l) := by
  cases l
  · exact h.first
  · exact h.swap.first

theorem Valid.clean {g : G} (h : Valid g) :
    g.edges.Nodup ∧ (∀ f ∈ g.edges, 3 ≤ f.1 ∧ f.2 < f.1) ∧ Fits (g.a+1) g.edges := by
  have h₁ := h.fixed
  have b := h.lb
  have c := h.lc
  have d := h.ld
  have e := h.le
  have diff := h.diff
  simp [List.nodup_cons] at diff
  refine ⟨?_,?_,star_fits h.fit (by simp [Low,b,c,d,e])⟩
  · simp [G.edges,star,List.nodup_cons,fresh h.fit,h.unique]
    omega
  · intro f hf
    simp [G.edges,star] at hf
    rcases hf with rfl | rfl | rfl | rfl | hin
    · exact ⟨by omega,b⟩
    · exact ⟨by omega,c⟩
    · exact ⟨by omega,d⟩
    · exact ⟨by omega,e⟩
    · exact h.sorted f hin

/-- Exact number of slots per vertex, with zero at the anchors. -/
def slots (i : Nat) : Int := if 3 ≤ i then 3 else 0
def G.M (g : G) := ways (g.a+1) g.edges slots
def G.f (g : G) (v : Nat) := ways g.a g.core (dec slots v)
def G.P (g : G) := g.f g.b + g.f g.c

theorem initial : (start.M,start.P) = (2,1) := by
  decide +kernel

theorem Valid.restore {g : G} (h : Valid g) :
    g.M = g.f g.b + g.f g.c + g.f g.d + g.f g.e := by
  have hh : Low g.a [g.b,g.c,g.d,g.e] := by simp [Low,h.lb,h.lc,h.ld,h.le]
  have hx : slots g.a = 3 := by simp [slots,show 3 ≤ g.a by have := h.fixed; omega]
  unfold G.M G.edges
  rw [one h.fit hh slots (by rw [hx]; rfl)]
  simp [missing,G.f,Nat.add_assoc]

theorem Valid.pivot {g : G} (h : Valid g) :
    g.first.f g.a = g.f g.b + g.f g.c + g.f g.e := by
  have hh : Low g.a [g.b,g.c,g.e] := by simp [Low,h.lb,h.lc,h.le]
  have hx : slots g.a = 3 := by simp [slots,show 3 ≤ g.a by have := h.fixed; omega]
  unfold G.f G.first
  dsimp only
  rw [one h.fit hh (dec slots g.a) (by simp [dec,hx])]
  rw [missing_congr (r := slots) _ (by intro i hi; simp [dec,Nat.ne_of_lt hi])]
  simp [missing,Nat.add_assoc]

theorem Valid.old {g : G} (h : Valid g) {v : Nat} (hv : v < g.a) :
    g.first.f v = g.f v := by
  have hh : Low g.a [g.b,g.c,g.e] := by simp [Low,h.lb,h.lc,h.le]
  have hx : slots g.a = 3 := by simp [slots,show 3 ≤ g.a by have := h.fixed; omega]
  have hy : dec slots v g.a = 3 := by simp [dec,hx,Nat.ne_of_gt hv]
  unfold G.f G.first
  dsimp only
  rw [top h.fit hh (dec slots v) (by simp [hy])]
  simp [hy]

theorem Valid.update {g : G} (h : Valid g) :
    (g.first.M,g.first.P) = (g.M+g.P,g.M) := by
  rw [h.first.restore, h.restore]
  change (g.first.f g.a + g.first.f g.d + g.first.f g.b + g.first.f g.c,
      g.first.f g.a + g.first.f g.d) =
    (g.f g.b + g.f g.c + g.f g.d + g.f g.e + (g.f g.b + g.f g.c),
      g.f g.b + g.f g.c + g.f g.d + g.f g.e)
  rw [h.pivot,h.old h.ld,h.old h.lb,h.old h.lc]
  apply Prod.ext <;> dsimp only <;> omega

theorem Valid.transfer {g : G} (h : Valid g) (l : Pivot.Lettre) :
    ((g.step l).M,(g.step l).P) = (g.M+g.P,g.M) := by
  cases l with
  | D => exact h.update
  | E =>
    change (g.swap.first.M,g.swap.first.P) = _
    rw [h.swap.update,h.swap.restore,h.restore]
    simp only [G.P,G.f,G.swap]
    apply Prod.ext <;> dsimp only <;> omega

def build (w : List Pivot.Lettre) := w.foldl G.step start

theorem all_steps (w : List Pivot.Lettre) (g : G) (n : Nat)
    (h : Valid g) (hg : (g.M,g.P) = Pivot.MP n) :
    let t := w.foldl G.step g
    Valid t ∧ t.a = g.a + w.length ∧ (t.M,t.P) = Pivot.MP (n + w.length) := by
  induction w generalizing g n with
  | nil => exact ⟨h,rfl,hg⟩
  | cons l w ih =>
    have step : ((g.step l).M,(g.step l).P) = Pivot.MP (n+1) := by
      rw [h.transfer, Pivot.MP, ← hg]
    obtain ⟨ha,hb,hc⟩ := ih (g.step l) (n+1) (h.step l) step
    have ax : (g.step l).a = g.a+1 := by cases l <;> rfl
    simp only [List.foldl_cons, List.length_cons]
    exact ⟨ha,by omega,by rw [hc]; congr 1; omega⟩

theorem fibonacci (w : List Pivot.Lettre) :
    let t := build w
    Valid t ∧ t.a = 5 + w.length ∧
    (t.M,t.P) = (Pivot.fib (w.length+3), Pivot.fib (w.length+2)) := by
  have h := all_steps w start 0 start_valid initial
  rw [Nat.zero_add, Pivot.mp_fib] at h
  exact h

end FibEdges
