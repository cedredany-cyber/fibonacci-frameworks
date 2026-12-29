module

public import LiftLabels
public import Normalize

@[expose] public section

noncomputable section
namespace FibAffine.Canonical
open FibEdges Split3.Gauge
open FibLift (Vert)
variable {I : Type} {w : List Pivot.Lettre}
def liftMap (f : I ≃ Vt w 0) (p : ℕ) : Vert I (Fin p) → Vt w (p+1)
  | none => ⟨nbase w+p,by omega⟩
  | some (.inl i) => ⟨(f i).val,by have := (f i).isLt; omega⟩
  | some (.inr j) => ⟨nbase w+j.val,by omega⟩

theorem liftMap_inj (f : I ≃ Vt w 0) (p : ℕ) : Function.Injective (liftMap f p) := by
  rintro (_|i|j) (_|k|l) h
  · rfl
  · have := (f k).isLt
    have hh := congrArg Fin.val h
    simp only [liftMap] at hh
    omega
  · have hh := congrArg Fin.val h
    simp only [liftMap] at hh
    omega
  · have := (f i).isLt
    have hh := congrArg Fin.val h
    simp only [liftMap] at hh
    omega
  · have hh := congrArg Fin.val h
    have he : i=k := f.injective (Fin.ext hh)
    rw [he]
  · have := (f i).isLt
    have hh := congrArg Fin.val h
    simp only [liftMap] at hh
    omega
  · have hh := congrArg Fin.val h
    simp only [liftMap] at hh
    omega
  · have := (f k).isLt
    have hh := congrArg Fin.val h
    simp only [liftMap] at hh
    omega
  · have hh := congrArg Fin.val h
    simp only [liftMap] at hh
    have he : j=l := Fin.ext (by omega)
    rw [he]

theorem liftMap_bij [Fintype I] (f : I ≃ Vt w 0) (p : ℕ) : Function.Bijective (liftMap f p) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨liftMap_inj f p,?_⟩
  simp only [Vert, Vt, Fintype.card_option, Fintype.card_sum, Fintype.card_congr f, Fintype.card_fin]; omega

theorem added_adj {p : ℕ} (a b : Vt w p) (h : nbase w ≤ max a.val b.val) :
    adj w p a b ↔ a ≠ b := by
  constructor
  · intro he hab
    subst b
    have hh := (full_join_simple (fibonacci w).1 p).2.2 _ he
    simp [key] at hh
  · intro he
    have hn : a.val ≠ b.val := fun eq => he (Fin.ext eq)
    unfold adj key FibEdges.full
    rw [join_member]
    exact Or.inr ⟨h,by omega,by omega⟩

theorem lifted_labels (w : List Pivot.Lettre) (p : ℕ) :
    ∃ f : Vert (spaceGraph w).I (Fin p) ≃ Vt w (p+1),
      ∀ i j, adj w (p+1) (f i) (f j) ↔ FibLift.graph (link (spaceGraph w).G) i j := by
  obtain ⟨g,hg⟩ := spatial_labels w
  refine ⟨Equiv.ofBijective _ (liftMap_bij g p),?_⟩
  intro i j
  change adj w _ (liftMap g p i) (liftMap g p j) ↔ _
  have hh (i j : Vert (spaceGraph w).I (Fin p))
      (h : nbase w ≤ max (liftMap g p i).val (liftMap g p j).val) :
      adj w (p+1) (liftMap g p i) (liftMap g p j) ↔ i ≠ j := by
    rw [added_adj _ _ h, (liftMap_inj g p).ne_iff]
  rcases i with _|i|i <;>rcases j with _|j|j
  · rw [hh _ _ (by simp only [liftMap]; omega)];simp [FibLift.graph]
  · rw [hh _ _ (by simp only [liftMap]; omega)];simp [FibLift.graph]
  · rw [hh _ _ (by simp only [liftMap]; omega)];simp [FibLift.graph]
  · rw [hh _ _ (by simp only [liftMap]; omega)];simp [FibLift.graph]
  · have hi := (g i).isLt
    have hj := (g j).isLt
    have hn : ¬ nbase w ≤ max (g i).val (g j).val := by omega
    have he : adj w (p+1) (liftMap g p (some (.inl i))) (liftMap g p (some (.inl j))) ↔
        adj w 0 (g i) (g j) := by
      unfold adj key FibEdges.full
      rw [join_member]
      simp only [liftMap,hn,false_and,or_false,FibEdges.join]
    rw [he]
    change adj w 0 (g i) (g j) ↔ Sum.inl i ≠ (Sum.inl j : _ ⊕ Fin p) ∧ link _ i j
    refine ⟨fun e => ⟨?_,(hg i j).mp e⟩,fun e => (hg i j).mpr e.2⟩
    intro eq
    have hij := Sum.inl.inj eq
    subst j
    have hloop := (full_join_simple (fibonacci w).1 0).2.2 _ e
    simp [key] at hloop
  · rw [hh _ _ (by simp only [liftMap]; omega)];simp [FibLift.graph,FibLift.join]
  · rw [hh _ _ (by simp only [liftMap]; omega)];simp [FibLift.graph]
  · rw [hh _ _ (by simp only [liftMap]; omega)];simp [FibLift.graph,FibLift.join]
  · rw [hh _ _ (by simp only [liftMap]; omega)];simp [FibLift.graph,FibLift.join]

end FibAffine.Canonical

namespace FibAffine.Canonical
open Split3.Gauge FibTree
open FibLift (Vert flatten Three len Proper)
theorem lifted_witness (w : List Pivot.Lettre) (p : ℕ) :
    ∃ y : Branch w.length → Vt w (p+1) → R (FibLift.D (Fin p)),
      (∀ i, Function.Injective (y i)) ∧ (∀ i, Rigid (adj w (p+1)) (y i)) ∧
      (∀ i j a b, adj w (p+1) a b → len (y i a) (y i b) = len (y j a) (y j b)) ∧
      (∀ i j, Proper (y i) (y j) → i=j) := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := fibonacci_lower w
  obtain ⟨L,_,hh⟩ := h.exists
  obtain ⟨Y,hY,sep⟩ := hh (Fin p)
  obtain ⟨f,hf⟩ := lifted_labels w p
  let y := fun i => (flatten (Fin p) ∘ Y i) ∘ f.symm
  have hedge (a b : Vt w (p+1)) :
      adj w (p+1) a b ↔ FibLift.graph (link (spaceGraph w).G) (f.symm a) (f.symm b) := by
    simpa only [Equiv.apply_symm_apply] using hf (f.symm a) (f.symm b)
  refine ⟨y,?_,?_,?_,?_⟩
  · intro i
    exact ((flatten (Fin p)).injective.comp (hY i).1).comp f.symm.injective
  · intro i
    exact rigid_relabel (FibLift.rigid_flatten (hY i).2.1) f.symm
      (fun a b => (hedge a b).mpr)
  · intro i j a b e
    have eq (k : Branch w.length) :
        len (y k a) (y k b) = FibLift.dist2 (Y k (f.symm a)) (Y k (f.symm b)) := by
      simp only [y,Function.comp_apply,len,←map_sub,FibLift.flatten_ap,FibLift.dist2]
    rw [eq,eq,(hY i).2.2 _ _ ((hedge a b).mp e),(hY j).2.2 _ _ ((hedge a b).mp e)]
  · intro i j q
    apply sep i j
    obtain ⟨M,b,hm,ho,hq⟩ := q
    refine ⟨M,b,hm,ho,?_⟩
    intro k
    have hx := hq (f k)
    simp only [y,Function.comp_apply,Equiv.symm_apply_apply] at hx
    exact hx
end FibAffine.Canonical
