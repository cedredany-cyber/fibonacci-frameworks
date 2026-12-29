module

public import SpatialFamily
public import Encoding
public import PackLift

@[expose] public section

noncomputable section
namespace Split3.Gauge
open FibTree

def Code (g : Net) (s : FibEdges.G) : Prop :=
  Enc s g.G g.a g.b g.c g.d g.t g.ad g.at'

theorem same_graph (w : List Pivot.Lettre) : Code (spaceGraph w) (FibEdges.build w) := by
  have work (v : List Pivot.Lettre) (g : Net) (s : FibEdges.G)
      (hs : FibEdges.Valid s) (h : Code g s) :
      Code (v.foldl Net.step g) (v.foldl FibEdges.G.step s) := by
    induction v generalizing g s with
    | nil => exact h
    | cons l v ih =>
      rw [List.foldl_cons, List.foldl_cons]
      apply ih _ _ (hs.step l)
      unfold Code at h
      cases l with
      | D => exact h.left hs
      | E => exact h.right hs
  exact work w startNet FibEdges.start FibEdges.start_valid initEnc

theorem positive {I E : Type} {G : E → I × I} {A B C D T : I} {ad at' : E}
    {s : FibEdges.G} (code : Enc s G A B C D T ad at') (hv : FibEdges.Valid s)
    {p : X I} (hp : Function.Injective p) (e : E) :
    0 < FibReal.sq (edge G e p) := by
  obtain ⟨f,_,_,_,_,hem,_⟩ := code
  apply FibReal.dot_pos
  apply sub_ne_zero.mpr
  intro he
  have h := hv.complete.2.2 _ (hem e)
  simp only [edgeCode,FibEdges.key,hp he,min_self,max_self] at h
  exact lt_irrefl _ h

/-- Unconditional lower witnesses, joined to the exact coefficient.
    The upper bound on the number of geometric classes is a separate issue. -/
theorem fibonacci_lower (w : List Pivot.Lettre) :
    let g := spaceGraph w
    let n := w.length
    Code g (FibEdges.build w) ∧ Fintype.card g.I = 6+n ∧
    Fintype.card g.E + 6 = 3*Fintype.card g.I ∧
    Fintype.card (Branch n) = 2^(n+3)*Pivot.fib (n+3) ∧
    (∀ poles, Fintype.card (Branch n) = FibEdges.literalCoefficient w poles) ∧
    ∃ p : Branch n → X g.I,
      Pack n g.G g.a g.b g.c g.d g.t p ∧
      (∀ i e, 0 < FibReal.sq (edge g.G e (p i)) ∧ rat (FibReal.sq (edge g.G e (p i)))) ∧
      Higher n g.G (p (firstBranch n)) := by
  have h := spatial w
  have hc := same_graph w
  obtain ⟨p,hp,hr⟩ := h.witness
  refine ⟨hc,h.size,h.count,(card_degree w 0).trans (FibEdges.product_fibonacci w 0),
    card_degree w,p,hp,?_,hp.higher h.left h.count⟩
  intro i e
  exact ⟨positive hc (FibEdges.fibonacci w).1 (hp.inject i) e,hr i e⟩
end Split3.Gauge
