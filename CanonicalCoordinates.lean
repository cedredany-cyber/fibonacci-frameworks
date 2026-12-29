module

public import Canonical
public import AnchorKernel

@[expose] public section

noncomputable section
namespace FibAffine.Canonical
open FibEdges FibHilbert

abbrev Vt (w : List Pivot.Lettre) (p : ℕ) := Fin (nbase w+p)
abbrev A (w : List Pivot.Lettre) (p : ℕ) :=
  {i : Vt w p // ¬(3 ≤ i.val ∧ i.val < nbase w)}

variable (w : List Pivot.Lettre) (p : ℕ)
def adj (i j : Vt w p) := key i.val j.val ∈ full w p

def mobileVertex (i : I w) : Vt w p :=
  ⟨i.val, Nat.lt_of_lt_of_le ((mobile_iff _ _).mp i.property).2 (Nat.le_add_right _ _)⟩

def encode (i : Vt w p) : I w ⊕ A w p :=
  if h : i.val ∈ mobile (nbase w) then .inl ⟨i.val,h⟩
  else .inr ⟨i,fun he => h ((mobile_iff _ _).mpr he)⟩

def labelsEquiv : I w ⊕ A w p ≃ Vt w p where
  toFun := Sum.elim (mobileVertex w p) Subtype.val
  invFun := encode w p
  left_inv := by
    rintro (i|a)
    · simp [mobileVertex,encode,i.property]
    · have h : a.val.val ∉ mobile (nbase w) := fun he => a.property ((mobile_iff _ _).mp he)
      simp [encode,h]
  right_inv := by
    intro i
    unfold encode
    split <;>rfl

theorem anchors : Fintype.card (A w p) = 3+p := by
  have eq := Fintype.card_congr (labelsEquiv w p)
  rw [Fintype.card_sum,Fintype.card_fin,nvertices,mobile_length] at eq
  have := base_vertices w
  omega

def origin : A w p := ⟨⟨0,by rw [base_vertices];omega⟩,by simp⟩

def tailVertex (e : E w p) : Vt w p := ⟨e.val.1,(fit_join (fibonacci w).1 p _ e.property).1⟩
def headVertex (e : E w p) : Vt w p := ⟨e.val.2,(fit_join (fibonacci w).1 p _ e.property).2⟩

def left (e : E w p) : I w := (orient w p e).1
def other (e : E w p) : Vt w p :=
  if e.val.1 ∈ mobile (nbase w) then headVertex w p e else tailVertex w p e
def right (e : E w p) := encode w p (other w p e)

theorem endpoints (e : E w p) :
    (mobileVertex w p (left w p e) = tailVertex w p e ∧ other w p e = headVertex w p e) ∨
    (mobileVertex w p (left w p e) = headVertex w p e ∧ other w p e = tailVertex w p e) := by
  by_cases h : e.val.1 ∈ mobile (nbase w)
  · left; simp [left,orient,other,h,mobileVertex,tailVertex]
  · right; simp [left,orient,other,h,mobileVertex,headVertex]

theorem is_edge (e : E w p) : adj w p (mobileVertex w p (left w p e)) (other w p e) := by
  have lt := (join_clean (fibonacci w).1 p).2 _ e.property
  have he := (List.mem_filter.mp e.property).1
  rcases endpoints w p e with ⟨l,r⟩|⟨l,r⟩
  · rw [l,r]
    simpa [adj,tailVertex,headVertex,key,max_eq_left lt.le,min_eq_right lt.le] using he
  · rw [l,r]
    simpa [adj,tailVertex,headVertex,key,max_eq_right lt.le,min_eq_left lt.le] using he

variable {K : Type} [Fintype K]

def freePos (y : Vt w p → R K) := fun i => y (mobileVertex w p i)
def fixedPos (y : Vt w p → R K) := fun i : A w p => y i.val
def system (y : Vt w p → R K) : System K (I w) (A w p) (E w p) :=
  ⟨left w p,right w p,fixedPos w p y,fun e =>
    FibLift.len (y (mobileVertex w p (left w p e))) (y (other w p e))⟩

theorem edge_factor (y : Vt w p → R K) (e : E w p) :
    ((system w p y).blocks (.inr e)).map Subtype.val =
      [e.val.1,e.val.2].filter (FibEdges.free (nbase w)) := by
  have bit (i : ℕ) : FibEdges.free (nbase w) i = true ↔ i ∈ mobile (nbase w) := by
    simp [FibEdges.free,mobile_iff]
  by_cases h : e.val.1 ∈ mobile (nbase w)
  · by_cases k : e.val.2 ∈ mobile (nbase w)
    · simp [system,left,orient,right,encode,other,headVertex,System.blocks,h,k,bit]
    · simp [system,left,orient,right,encode,other,headVertex,System.blocks,h,k,bit]
  · have k := (incident w p e).resolve_left h
    simp [system,left,orient,right,encode,other,tailVertex,System.blocks,h,k,bit]

theorem factors_system (y : Vt w p → R K) :
    (rows w p).map (fun u => ((system w p y).blocks u).map Subtype.val) = bezoutProduct w p := by
  rw [rows,List.map_append,List.map_map,List.map_map,bezoutProduct,quads,factors]
  congr 1
  · exact List.attach_map_val (f:=fun i => [i,i])
  · simp only [Function.comp_def,edge_factor]
    exact List.attach_map_val (f:=fun e : ℕ × ℕ => [e.1,e.2].filter (FibEdges.free (nbase w)))

def system_layout (y : Vt w p → R K) : (system w p y).Layout w p :=
  Classical.choice ((system w p y).autoLayout w p Subtype.val (lab w) (rows w p)
    (distinct w p) (all_rows w p) (nrows w p) (by rw [factors_system]))


theorem right_label (e : E w p) : labelsEquiv w p (right w p e) = other w p e :=
  (labelsEquiv w p).apply_symm_apply _

theorem covers (y : Vt w p → R K) :
    (system w p y).Covers (adj w p) (labelsEquiv w p) := by
  intro u v h
  by_cases out : outside (nbase w) (key u.val v.val) = true
  · right
    let e : E w p := ⟨key u.val v.val,List.mem_filter.mpr ⟨h,out⟩⟩
    refine ⟨e,?_⟩
    change (u = mobileVertex w p (left w p e) ∧ v = labelsEquiv w p (right w p e)) ∨
      (v = mobileVertex w p (left w p e) ∧ u = labelsEquiv w p (right w p e))
    rw [right_label]
    have sorted : (u = tailVertex w p e ∧ v = headVertex w p e) ∨
        (v = tailVertex w p e ∧ u = headVertex w p e) := by
      rcases le_total u.val v.val with huv|hvu
      · right
        simp [tailVertex,headVertex,e,key,max_eq_right huv,min_eq_left huv]
      · left
        simp [tailVertex,headVertex,e,key,max_eq_left hvu,min_eq_right hvu]
    rcases endpoints w p e with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r];exact sorted
    · rw [l,r]
      exact sorted.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)
  · left
    have hu : ¬(3 ≤ u.val ∧ u.val < nbase w) ∧ ¬(3 ≤ v.val ∧ v.val < nbase w) := by
      rcases le_total u.val v.val with huv|hvu
      · simp [outside,key,max_eq_right huv,min_eq_left huv,FibEdges.free] at out
        omega
      · simp [outside,key,max_eq_left hvu,min_eq_right hvu,FibEdges.free] at out
        omega
    exact ⟨⟨u,hu.1⟩,⟨v,hu.2⟩,rfl,rfl⟩

theorem transfer (dim : Fintype.card K = 3+p) (y z : Vt w p → R K)
    (same : ∀ i j, adj w p i j → FibLift.len (z i) (z j) = FibLift.len (y i) (y j))
    (fixed : ∀ i : A w p, z i.val = y i.val)
    (rig : FibAffine.Rigid (adj w p) z)
    (ai : AffineIndependent ℝ (fixedPos w p y)) :
    (system w p y).Pinned (freePos w p z) ∧ (system w p y).Solves (freePos w p z) := by
  have pos (i : I w ⊕ A w p) :
      z (labelsEquiv w p i) = both (freePos w p z) (system w p y).a i := by
    cases i with
    | inl i => rfl
    | inr j => exact fixed j
  refine ⟨(system w p y).pinned_of_rigid (labelsEquiv w p) (covers w p y) pos rig ai
    ((anchors w p).trans dim.symm) (origin w p),?_⟩
  intro e
  rw [←pos]
  change FibLift.len (z (mobileVertex w p (left w p e))) (z (labelsEquiv w p (right w p e))) = _
  rw [right_label]
  exact same _ _ (is_edge w p e)

omit [Fintype K] in
theorem free_separates {y z : Vt w p → R K} (fixed : ∀ i : A w p, z i.val = y i.val)
    (eq : freePos w p z = freePos w p y) : z = y := by
  funext u
  obtain ⟨i,rfl⟩ := (labelsEquiv w p).surjective u
  cases i with
  | inl i => exact congrFun eq i
  | inr i => exact fixed i

theorem edge_count (dim : Fintype.card K = 3+p) :
    Fintype.card (E w p) = Fintype.card (I w) * Fintype.card K := by
  rw [size,Fintype.card_fin,dim]

end FibAffine.Canonical
