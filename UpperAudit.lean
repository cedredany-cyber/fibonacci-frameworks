module

public import BranchTree
public import Product

@[expose] public section

/-!
Unconditional finite-combinatorial branch and multidegree theorem for all
binary words and all d ≥ 3. No realisation-space claim is made here.
Adjacent.lean is an independent counterexample outside the allowed rule.
-/
namespace FibEdges

theorem bridge (w : List Pivot.Lettre) (d : Nat) (hd : 3 ≤ d) :
    let N := nbase w + (d-3)
    let B := literalCoefficient w (d-3)
    let T := FibTree.nodes w.length
    let es := full w (d-3)
    N = d+3+w.length ∧
    Fits N es ∧ es.Nodup ∧ (∀ e ∈ es, e.2 < e.1) ∧
    2*es.length + d*(d+1) = 2*(d*N) ∧
    T.Nodup ∧ T.length = B ∧ B = 2^(N-d)*Pivot.fib (N-d) := by
  obtain ⟨hb,hm⟩ := in_dimension w d hd
  obtain ⟨hf,hu,hs⟩ := full_join_simple (fibonacci w).1 (d-3)
  refine ⟨?_,hf,hu,hs,hm,FibTree.distinct _,?_,?_⟩
  · rw [base_vertices]; omega
  · exact (FibTree.exact_count w (d-3)).trans (literal_eq w (d-3)).symm
  · exact (literal_eq w (d-3)).trans hb


end FibEdges
