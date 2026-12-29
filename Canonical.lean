module

public import AutoLayout

@[expose] public section

/- The anchored system is the literal edge list of the joined graph.
   Indices 0,1,2 and n,...,n+p-1 are the only anchors actually used.
   The parameter a is defined on all natural labels for convenience. -/
noncomputable section
namespace FibAffine.Canonical
open FibEdges FibHilbert

abbrev I (w : List Pivot.Lettre) := {i : ℕ // i ∈ mobile (nbase w)}
abbrev E (w : List Pivot.Lettre) (p : ℕ) := {e // e ∈ outer w p}
abbrev D (p : ℕ) := Fin (3+p)

variable (w : List Pivot.Lettre) (p : ℕ)

theorem nvertices : Fintype.card (I w) = (mobile (nbase w)).length := by
  change (mobile (nbase w)).attach.toFinset.card = _
  rw [List.toFinset_card_of_nodup (mobile_nodup _).attach,List.length_attach]

theorem nedges : Fintype.card (E w p) = (outer w p).length := by
  change (outer w p).attach.toFinset.card = _
  have he : (outer w p).Nodup := (join_clean (fibonacci w).1 p).1
  rw [List.toFinset_card_of_nodup he.attach,List.length_attach]

theorem size : Fintype.card (E w p) = Fintype.card (I w) * Fintype.card (D p) := by
  rw [nvertices,nedges,Fintype.card_fin]
  unfold outer full
  induction p with
  | zero =>
    rw [join,nbase,strip_graph (fibonacci w).1,mobile_length]
    have h := full_length w
    have hh := (fibonacci w).1.fixed
    rw [G.graph,List.length_append,show triangle.length = 3 from rfl] at h
    omega
  | succ p ih =>
    rw [strip_join,star_length,ih,← Nat.add_assoc,Nat.mul_add _ _ 1,Nat.mul_one]

theorem lab : labels w (fun i : I w => i.val) := by
  refine ⟨Subtype.val_injective, fun i => (mobile_iff _ _).mp i.property,?_⟩
  intro j hj hk
  exact ⟨⟨j,(mobile_iff _ _).mpr ⟨hj,hk⟩⟩,rfl⟩

def rows : List (I w ⊕ E w p) :=
  (mobile (nbase w)).attach.map Sum.inl ++ (outer w p).attach.map Sum.inr

theorem distinct : (rows w p).Nodup := by
  refine List.nodup_append.mpr ⟨(mobile_nodup _).attach.map Sum.inl_injective,
    ((join_clean (fibonacci w).1 p).1).attach.map Sum.inr_injective,?_⟩
  intro a ha b hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  exact Sum.inl_ne_inr

theorem all_rows (u : I w ⊕ E w p) : u ∈ rows w p := by
  cases u with
  | inl i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_attach _ _,rfl⟩)
  | inr e => exact List.mem_append_right _ (List.mem_map.mpr ⟨e,List.mem_attach _ _,rfl⟩)

theorem nrows : (rows w p).length = Fintype.card (I w) * (p+4) := by
  rw [rows,List.length_append,List.length_map,List.length_map,List.length_attach,
    List.length_attach,←nvertices,←nedges,size,Fintype.card_fin]
  rw [show p+4 = 3+p+1 by omega,Nat.mul_add _ _ 1,Nat.mul_one,Nat.add_comm]

theorem incident (e : E w p) : e.val.1 ∈ mobile (nbase w) ∨ e.val.2 ∈ mobile (nbase w) := by
  have he := (List.mem_filter.mp e.property).2
  simpa only [outside,free,Bool.or_eq_true,decide_eq_true_eq,mobile_iff] using he

def orient (e : E w p) : I w × (I w ⊕ ℕ) :=
  if h : e.val.1 ∈ mobile (nbase w) then
    (⟨e.val.1,h⟩, if k : e.val.2 ∈ mobile (nbase w) then .inl ⟨e.val.2,k⟩ else .inr e.val.2)
  else
    (⟨e.val.2,(incident w p e).resolve_left h⟩,.inr e.val.1)

variable (a : ℕ → R (D p)) (s : E w p → ℝ)
def graph : System (D p) (I w) ℕ (E w p) :=
  ⟨fun e => (orient w p e).1,fun e => (orient w p e).2,a,s⟩


theorem edge_degrees (e : E w p) :
    ((graph w p a s).blocks (.inr e)).map Subtype.val =
      [e.val.1,e.val.2].filter (free (nbase w)) := by
  have bit (i : ℕ) : free (nbase w) i = true ↔ i ∈ mobile (nbase w) := by
    simp [free,mobile_iff]
  by_cases h : e.val.1 ∈ mobile (nbase w)
  · by_cases k : e.val.2 ∈ mobile (nbase w)
    · simp [graph,orient,System.blocks,h,k,bit]
    · simp [graph,orient,System.blocks,h,k,bit]
  · have k := (incident w p e).resolve_left h
    simp [graph,orient,System.blocks,h,k,bit]

theorem factors_eq :
    (rows w p).map (fun u => ((graph w p a s).blocks u).map Subtype.val) = bezoutProduct w p := by
  rw [rows,List.map_append,List.map_map,List.map_map,bezoutProduct,quads,factors]
  congr 1
  · exact List.attach_map_val (f:=fun i => [i,i])
  · simp only [Function.comp_def,edge_degrees]
    exact List.attach_map_val (f:=fun e : ℕ × ℕ => [e.1,e.2].filter (free (nbase w)))

def layout : (graph w p a s).Layout w p :=
  Classical.choice ((graph w p a s).autoLayout w p Subtype.val (lab w) (rows w p)
    (distinct w p) (all_rows w p) (nrows w p) (by rw [factors_eq]))

end FibAffine.Canonical
