module

public import Layout

@[expose] public section

/-!
Derive the labelled factor layout directly from an enumeration of
the equations of the affine system. Each new occurrence receives a
fresh label, even when both slots of a quadric use the same block.
-/
noncomputable section
namespace FibAffine.System
open FibEdges FibHilbert

variable {D I J E : Type}

def blocks (G : System D I J E) : I ⊕ E → List I
  | .inl i => [i,i]
  | .inr e => match G.r e with
    | .inl j => [G.l e,j]
    | .inr _ => [G.l e]

variable {G : System D I J E} {u : I ⊕ E} {i j : I}

theorem blocks_single (h : G.SingleAt u i) : G.blocks u = [i] := by
  obtain ⟨e,j,rfl,h,rfl⟩ := h
  simp [blocks,h]

theorem blocks_pair (h : G.PairAt u i j) : G.blocks u = [i,j] := by
  rcases h with ⟨rfl,rfl⟩|⟨e,rfl,rfl,h⟩
  · rfl
  · simp [blocks,h]

theorem inv_insert (P : Pairs I ℕ) (L : List (Form I ℕ)) (x : Form I ℕ) :
    (inventory P (x::L)).Perm (x::inventory P L) := by
  have lemma1 (Q : Pairs I ℕ) (r : List (Form I ℕ)) :
      inventory Q r = inventory Q [] ++ r := by
    induction Q generalizing r with
    | nil => rfl
    | cons h q ih =>
      obtain ⟨a,b⟩ := h
      rw [inventory, inventory, ih (a::b::r), ih [a,b]]
      simp
  rw [lemma1 P (x::L),lemma1 P L]
  exact List.perm_middle

structure Rows (G : System D I J E) (code : I → ℕ) (R : List (I ⊕ E)) where
  L : List (Form I ℕ)
  P : Pairs I ℕ
  fresh : (inventory P L).Nodup
  bound : ∀ x ∈ inventory P L, x.2 < 2 * R.length
  degrees : (scoreFactors code P L).Perm (R.map fun v => (G.blocks v).map code)
  count : P.length + L.length = R.length
  row : I ⊕ E → Slot I
  single : ∀ i a, (i,a) ∈ L → ∃ v ∈ R, G.SingleAt v i ∧ row v = .inl (i,a)
  double : ∀ i a j b, ((i,a),(j,b)) ∈ P → ∃ v ∈ R, G.PairAt v i j ∧ row v = .inr ((i,a),(j,b))
  total : ∀ v ∈ R, (∃ x ∈ L, row v = .inl x) ∨ ∃ x ∈ P, row v = .inr x

variable {R : List (I ⊕ E)} {code : I → ℕ}

def Rows.empty (G : System D I J E) (code : I → ℕ) : Rows G code [] where
  L := []
  P := []
  fresh := by simp [inventory]
  bound := by simp [inventory]
  degrees := .nil
  count := rfl
  row := fun v => .inl (Sum.elim id G.l v,0)
  single := by simp
  double := by simp
  total := by simp

open scoped Classical in
def Rows.addSingle (r : Rows G code R) (hu : u ∉ R) (h : G.SingleAt u i) :
    Rows G code (u::R) := by
  let x : Form I ℕ := (i,2*R.length)
  have nx : x ∉ inventory r.P r.L := by
    intro he
    exact Nat.lt_irrefl _ (r.bound x he)
  have hm := inv_insert r.P r.L x
  let row : I ⊕ E → Slot I := fun v => if v = u then .inl x else r.row v
  have old (v) (hv : v ∈ R) : row v = r.row v := by
    have ne : v ≠ u := fun h => hu (h ▸ hv)
    simp [row,ne]
  refine ⟨x::r.L, r.P, hm.nodup_iff.mpr (List.nodup_cons.mpr ⟨nx,r.fresh⟩),
    ?_, ?_, ?_, row, ?_, ?_, ?_⟩
  · intro y hy
    rcases List.mem_cons.mp (hm.mem_iff.mp hy) with rfl|hy
    · simp [x]
    · have hlt := r.bound y hy
      rw [List.length_cons]
      omega
  · have hh : (scoreFactors code r.P (x::r.L)).Perm ([code i]::scoreFactors code r.P r.L) :=
      List.perm_middle
    rw [List.map_cons, blocks_single h]
    exact hh.trans (r.degrees.cons _)
  · rw [List.length_cons,List.length_cons,← Nat.add_assoc,r.count]
  · intro k a hk
    rcases List.mem_cons.mp hk with he|hk
    · exact ⟨u,by simp, by rw [show k = i from congrArg Prod.fst he]; exact h,by simp [row,he]⟩
    · obtain ⟨v,hv,hs,hr⟩ := r.single _ _ hk
      exact ⟨v,List.mem_cons_of_mem _ hv, hs, (old v hv).trans hr⟩
  · intro k a m b hk
    obtain ⟨v,hv,hs,hr⟩ := r.double _ _ _ _ hk
    exact ⟨v,List.mem_cons_of_mem _ hv, hs, (old v hv).trans hr⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact Or.inl ⟨x,by simp,by simp [row]⟩
    · rw [old v hv]
      rcases r.total _ hv with ⟨y,hy,hr⟩|hr
      · exact Or.inl ⟨_,List.mem_cons_of_mem _ hy,hr⟩
      · exact Or.inr hr

open scoped Classical in
def Rows.addPair (r : Rows G code R) (hu : u ∉ R) (h : G.PairAt u i j) :
    Rows G code (u::R) := by
  let x : Form I ℕ := (i,2*R.length)
  let y : Form I ℕ := (j,2*R.length+1)
  have nx : x ∉ inventory r.P r.L := by
    intro he
    exact Nat.lt_irrefl _ (r.bound x he)
  have ny : y ∉ inventory r.P r.L := by
    intro he
    have := r.bound y he
    simp only [y] at this
    omega
  have neq : x ≠ y := by
    intro he
    have hh := congrArg Prod.snd he
    simp [x,y] at hh
  have hm : (inventory ((x,y)::r.P) r.L).Perm (x::y::inventory r.P r.L) :=
    (inv_insert r.P (y::r.L) x).trans ((inv_insert r.P r.L y).cons _)
  let row : I ⊕ E → Slot I := fun v => if v = u then .inr (x,y) else r.row v
  have old (v) (hv : v ∈ R) : row v = r.row v := by
    have ne : v ≠ u := fun h => hu (h ▸ hv)
    simp [row,ne]
  refine ⟨r.L, (x,y)::r.P, hm.nodup_iff.mpr (by simp [List.nodup_cons,neq,nx,ny,r.fresh]),
    ?_, ?_, ?_, row, ?_, ?_, ?_⟩
  · intro a ha
    rw [List.length_cons]
    have hh := hm.mem_iff.mp ha
    simp only [List.mem_cons] at hh
    rcases hh with rfl|rfl|ha
    · simp [x]
    · simp only [y]; omega
    · have hlt := r.bound a ha
      omega
  · rw [List.map_cons, blocks_pair h]
    exact r.degrees.cons _
  · have hh := r.count
    rw [List.length_cons,List.length_cons]
    omega
  · intro k a hk
    obtain ⟨v,hv,hs,hr⟩ := r.single _ _ hk
    exact ⟨v,List.mem_cons_of_mem _ hv, hs, (old v hv).trans hr⟩
  · intro k a m b hk
    rcases List.mem_cons.mp hk with he|hk
    · have hk' : k = i := congrArg (fun t => t.1.1) he
      have hm' : m = j := congrArg (fun t => t.2.1) he
      exact ⟨u,by simp, by rw [hk',hm']; exact h,by simp [row,he]⟩
    · obtain ⟨v,hv,hs,hr⟩ := r.double _ _ _ _ hk
      exact ⟨v,List.mem_cons_of_mem _ hv, hs, (old v hv).trans hr⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact Or.inr ⟨(x,y),by simp,by simp [row]⟩
    · rw [old v hv]
      rcases r.total _ hv with hr|⟨a,ha,hr⟩
      · exact Or.inl hr
      · exact Or.inr ⟨_,List.mem_cons_of_mem _ ha,hr⟩

theorem rows_exist (G : System D I J E) (code : I → ℕ)
    (R : List (I ⊕ E)) (hr : R.Nodup) : Nonempty (Rows G code R) := by
  induction R with
  | nil => exact ⟨Rows.empty G code⟩
  | cons u R ih =>
    obtain ⟨hu,hr⟩ := List.nodup_cons.mp hr
    obtain ⟨r⟩ := ih hr
    rcases G.classify u with ⟨i,h⟩|⟨i,j,h⟩
    · exact ⟨r.addSingle hu h⟩
    · exact ⟨r.addPair hu h⟩

theorem autoLayout [Fintype I] (G : System D I J E) (w : List Pivot.Lettre) (p : ℕ)
    (code : I → ℕ) (lab : labels w code) (R : List (I ⊕ E)) (hr : R.Nodup)
    (all : ∀ u, u ∈ R) (hc : R.length = Fintype.card I * (p+4))
    (hf : (R.map (fun u => (G.blocks u).map code)).Perm (bezoutProduct w p)) :
    Nonempty (Layout G w p) := by
  obtain ⟨r⟩ := G.rows_exist code R hr
  refine ⟨⟨code,lab,r.L,r.P,r.fresh,r.degrees.trans hf,r.count.trans hc,r.row,?_,?_,
    fun u => r.total u (all u)⟩⟩
  · intro i a ha
    obtain ⟨u,_,h⟩ := r.single _ _ ha
    exact ⟨u,h⟩
  · intro i a j b ha
    obtain ⟨u,_,h⟩ := r.double _ _ _ _ ha
    exact ⟨u,h⟩

end FibAffine.System
