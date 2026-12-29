module

public import CanonicalFull
public import HigherLabels
public import SpatialCoordinates
public import Converse

@[expose] public section

noncomputable section
namespace FibAffine.Canonical
open FibTree
variable (w : List Pivot.Lettre) (p : ℕ)

theorem spatial_witness :
    ∃ x : Branch w.length → Vt w 0 → R FibLift.Three, OrbitFamily w 0 x := by
  obtain ⟨f,hf⟩ := spatial_labels w
  obtain ⟨_,_,_,_,_,q,hq,_⟩ := Split3.Gauge.fibonacci_lower w
  obtain ⟨rig,sep,inj,same⟩ := hq.spatialCoordinates
  let x := fun i => Split3.Gauge.space3 (q i) ∘ f.symm
  have he (i j) : adj w 0 i j ↔ Split3.Gauge.link (Split3.Gauge.spaceGraph w).G
      (f.symm i) (f.symm j) := by simpa only [Equiv.apply_symm_apply] using hf (f.symm i) (f.symm j)
  refine ⟨x,⟨fun i => rigid_relabel (rig i) f.symm (fun a b => (he a b).mpr),?_,
    fun i => (inj i).comp f.symm.injective, fun i j a b h => same i j _ _ ((he a b).mp h)⟩⟩
  rintro i j ⟨M,b,hd,hm,h⟩
  apply sep i j
  refine ⟨M,b,hd,hm,fun k => ?_⟩
  simpa only [x,Function.comp_apply,Equiv.symm_apply_apply] using h (f k)

def Axes : ℕ → Type
  | 0 => FibLift.Three
  | r+1 => FibLift.D (Fin r)

instance axesFin : (p : ℕ) → Fintype (Axes p)
  | 0 => inferInstanceAs (Fintype FibLift.Three)
  | r+1 => inferInstanceAs (Fintype (FibLift.D (Fin r)))

instance axesDec : (p : ℕ) → DecidableEq (Axes p)
  | 0 => inferInstanceAs (DecidableEq FibLift.Three)
  | r+1 => inferInstanceAs (DecidableEq (FibLift.D (Fin r)))

theorem dimension : Fintype.card (Axes p) = 3+p := by
  cases p with
  | zero => change Fintype.card FibLift.Three = 3;decide
  | succ p =>
    change Fintype.card (FibLift.D (Fin p)) = _
    simp only [FibLift.D,FibLift.Three,Fintype.card_sum,Fintype.card_fin];omega

theorem any_dimension :
    ∃ x : Branch w.length → Vt w p → R (Axes p), OrbitFamily w p x := by
  cases p with
  | zero => exact spatial_witness w
  | succ p =>
    obtain ⟨x,hi,hr,he,hs⟩ := lifted_witness w p
    exact ⟨x,⟨hr,hs,hi,he⟩⟩

variable {K N : Type} [Fintype K] [DecidableEq K]
omit [DecidableEq K] in
theorem rigid_iff (dim : Fintype.card K = 3+p) {x : Vt w p → R K} :
    FibAffine.Rigid (adj w p) x ↔ Regular w p x := by
  refine ⟨reg_of_rigid w p dim, fun hr => ?_⟩
  exact rigid_rank (bar_ends w p) hr (square w p dim) (Subtype.val : A w p → Vt w p)
    (independent w p hr) ((anchors w p).trans dim.symm) (origin w p)

theorem maximum :
    let d := 3+p
    let n := Fintype.card (Vt w p)
    Fintype.card (Axes p) = d ∧
    2*Fintype.card (Ed w p) + d*(d+1) = 2*(d*n) ∧
    Fintype.card (Branch w.length) = 2^(n-d)*Pivot.fib (n-d) ∧
    (∃ x : Branch w.length → Vt w p → R (Axes p), OrbitFamily w p x ∧
       ∀ i, Regular w p (x i)) ∧
    ∀ (T : Type) [Fintype T] (y : T → Vt w p → R (Axes p)),
      OrbitFamily w p y → Fintype.card T ≤ 2^(n-d)*Pivot.fib (n-d) := by
  have eq : Fintype.card (Vt w p) - (3+p) = w.length+3 := by
    rw [Fintype.card_fin,FibEdges.base_vertices]; omega
  have mc := square w p (dimension p)
  rw [dimension] at mc
  obtain ⟨x,h⟩ := any_dimension w p
  dsimp only
  rw [eq]
  exact ⟨dimension p,mc,(card_degree w p).trans (FibEdges.product_fibonacci w p),
    ⟨x,h,fun i => reg_of_rigid w p (dimension p) (h.rig i)⟩,
    fun _ _ _ a => sharp_upper w p (dimension p) a⟩
end FibAffine.Canonical
