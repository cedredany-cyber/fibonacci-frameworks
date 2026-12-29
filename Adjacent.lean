module

public import Upper

@[expose] public section

/-! A counterexample to removing the prescribed choice of shared neighbours.
    This file uses the unpermuted labels of the article. -/
namespace Adjacent
open FibEdges

def oct : Edges :=
  [(1,0),(2,0),(2,1),(3,0),(3,1),(4,0),(4,2),(4,3),
   (5,1),(5,2),(5,3),(5,4)]

def bad : Edges := star 6 [0,1,2,3] (oct.erase (3,0))

theorem oct_ok : ∀ i j : Fin 6, i < j →
    (key i.val j.val ∈ oct ↔ i.val+j.val ≠ 5) := by
  decide +kernel

theorem bad_ok :
    bad.length = 15 ∧ bad.Nodup ∧ (2,1) ∈ bad ∧
      (3,0) ∉ bad ∧ (6,3) ∈ bad ∧ (1,0) ∈ bad ∧ (2,0) ∈ bad ∧
      ∀ e ∈ bad, e.2 < e.1 ∧ e.1 < 7 := by
  simp [bad,oct,star,List.nodup_cons]

def count := ways 7 (bad.filter (outside 7)) slots

set_option maxHeartbeats 800000 in
theorem fewer : count = 2 := by decide +kernel

theorem obstruction : 2^4 * count = 32 ∧
    2^4 * count < FibEdges.coefficient [.D] 0 := by
  rw [fewer,FibEdges.all_words]
  decide

end Adjacent
