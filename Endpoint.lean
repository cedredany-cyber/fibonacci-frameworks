module

public import Layout
public import LeafRows

@[expose] public section

noncomputable section
namespace FibHilbert

variable {ι : Type}
theorem in_pick {P : Pairs ι ℕ} {L M : List (Form ι ℕ)} (h : Select P L M) :
    (∀ x ∈ L, x ∈ M) ∧ (∀ t ∈ P, t.1 ∈ M ∨ t.2 ∈ M) := by
  induction h with
  | nil => exact ⟨fun _ h => h, by simp⟩
  | left _ ih =>
    refine ⟨fun _ h => ih.1 _ (List.mem_cons_of_mem _ h),fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl|e
    · exact Or.inl (ih.1 _ List.mem_cons_self)
    exact ih.2 _ e
  | right _ ih =>
    refine ⟨fun _ h => ih.1 _ (List.mem_cons_of_mem _ h),fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl|e
    · exact Or.inr (ih.1 _ List.mem_cons_self)
    exact ih.2 _ e

theorem same_shape {R : Type} (F : ι → ℕ → R) (code : ι → ℕ)
    (P : Pairs ι ℕ) (L : List (Form ι ℕ)) :
    scoreFactors code (tagged F P) (L.map (tag F)) = scoreFactors code P L := by
  simp only [scoreFactors,tagged,List.map_map]
  rfl
end FibHilbert

namespace FibAffine.System
open FibEdges FibHilbert FibPencil
open scoped ContDiff
variable {D I J E : Type} [Fintype I] [Fintype D] [Fintype E] [DecidableEq I]
  {G : System D I J E} {w : List Pivot.Lettre} {p : ℕ}

def Layout.endpt (r : G.Layout w p) (F : I → ℕ → Proj D I → ℂ) (z : Proj D I) (u : I ⊕ E) :=
  match r.row u with
  | .inl (i,a) => F i a z
  | .inr ((i,a),(j,b)) => F i a z * F j b z

omit [Fintype D] [Fintype E] [DecidableEq I] in
theorem Layout.fixed (r : G.Layout w p) {M : List (Form I ℕ)} (h : Select r.P r.L M)
    {F : I → ℕ → Proj D I → ℂ} {z : Proj D I}
    (hf : ∀ i a, (i,a) ∈ M → F i a z = 0) : r.endpt F z = 0 := by
  funext u
  rcases r.total u with ⟨⟨i,a⟩,hl,he⟩|⟨⟨⟨i,a⟩,⟨j,b⟩⟩,hp,he⟩
  · simpa only [Layout.endpt,he,Pi.zero_apply] using hf _ _ ((in_pick h).1 _ hl)
  · rcases (in_pick h).2 _ hp with hh|hh
    · simp [Layout.endpt,he,hf i a hh]
    · simp [Layout.endpt,he,hf j b hh]

omit [DecidableEq I] in
theorem Layout.smooth (r : G.Layout w p) {F : I → ℕ → Proj D I → ℂ}
    (hf : ∀ i a, F i a ∈ forms D i) (x : X D I) :
    ContDiffAt ℂ 1 (fun z => r.endpt F (embed z)) x := by
  apply smooth_factors
  intro u
  rcases r.total u with ⟨⟨i,a⟩,_,he⟩|⟨⟨⟨i,a⟩,⟨j,b⟩⟩,_,he⟩
  · exact Or.inl ⟨i,_,hf i a,fun z => by simp [Layout.endpt,he]⟩
  · exact Or.inr ⟨i,_,j,_,hf i a,hf j b,fun z => by simp [Layout.endpt,he]⟩

omit [Fintype D] [Fintype E] in
theorem Layout.counts (r : G.Layout w p) :
    Counts (test w p r.code) (p+5) (r.P.length + r.L.length) := by
  intro xs h
  split <;> rename_i hh
  · intro i
    rw [(test_iff r.lab p xs).mp hh i]
  · exact overfull r.lab p xs (h.trans r.count) hh

omit [Fintype E] in
def Layout.certificate (r : G.Layout w p)
    {F : I → ℕ → Proj D I → ℂ} (gen : Generators (forms D) F (p+5)) :
    G.PencilData (r.endpt F) (2^(w.length+3)*Pivot.fib (w.length+3)) where
  singles := r.L.map (tag F)
  doubles := tagged F r.P
  accept := test w p r.code
  position := general_count gen _ _ r.fresh r.counts
  size := score_fibonacci r.code _ _ w p (by rw [same_shape];exact r.degrees)
  one := by
    intro i f h
    obtain ⟨⟨j,a⟩,he,hf⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (j,F j a) = (i,f) from hf)
    obtain ⟨u,hu,hr⟩ := r.single _ _ he
    exact G.single_remainder (H:=r.endpt F) hu (gen.1 j a) (fun _ => by simp [endpt,hr])
  two := by
    intro i f j g h
    obtain ⟨⟨⟨k,a⟩,⟨l,b⟩⟩,he,hf⟩ := List.mem_map.mp h
    have e : ((k,F k a),(l,F l b)) = ((i,f),(j,g)) := hf
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e₁
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e₂
    obtain ⟨u,hu,hr⟩ := r.double _ _ _ _ he
    exact G.double_remainder (H:=r.endpt F) hu (gen.1 k a) (gen.1 l b)
      (fun _ => by simp [endpt,hr])

theorem Layout.specialize (r : G.Layout w p) (dim : Fintype.card D = p+3)
    {z : Proj D I} (hz : Valid z) :
    ∃ H, H z = 0 ∧ (∀ x : X D I, ContDiffAt ℂ 1 (fun v => H (embed v)) x) ∧
      Nonempty (G.PencilData H (2^(w.length+3)*Pivot.fib (w.length+3))) := by
  obtain ⟨M,sel,hm⟩ := balanced r.lab r.degrees
  have hv (i : I) : z i ≠ 0 := by
    obtain ⟨a,ha⟩ := hz i
    exact fun e => ha (congrFun e a)
  have size : Fintype.card (Coord D) = p+5 := by simp [Coord,dim]
  obtain ⟨l,gen,hf⟩ := forced_list (id : Proj D I → Proj D I) z hv M
    (fun i => by rw [size,hm];omega)
  rw [size] at gen
  let F := fun i a (x : Proj D I) => l i a (x i)
  exact ⟨r.endpt F,r.fixed sel (F:=F) hf, r.smooth (F:=F) gen.1, ⟨r.certificate (F:=F) gen⟩⟩
end FibAffine.System
