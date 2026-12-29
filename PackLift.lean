module

public import PackChart
public import DirectSlice

@[expose] public section

noncomputable section
namespace Split3.Gauge
open FibTree
variable {I E : Type} [Fintype I] [Fintype E] {G : E → I × I} {ad : E}
variable {A B C D T : I} {n : ℕ} {p : Branch n → X I}

theorem Pack.higher (s : Pack n G A B C D T p)
    (inc : Incidence G ad A B C D T)
    (count : Fintype.card E+6 = 3*Fintype.card I) :
    Higher n G (p (firstBranch n)) := by
  obtain ⟨q,hq,hs,b,d,hb,hd,hz⟩ := turnPack s inc
  exact higher_sliced hq inc count hs hb hd hz
end Split3.Gauge
