module

public import Invariants
public import OctCount
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

noncomputable section
namespace Split3.Gauge
open FibReal
set_option maxHeartbeats 1300000
abbrev Seed := FibTree.Branch 0
def octG : Fin 12 → Fin 6 × Fin 6 :=
  ![(0,1),(0,4),(0,2),(0,3),(1,2),(4,2),(1,3),(4,3),(5,1),(5,4),(5,2),(5,3)]

def arrange (c : Oct.Frame) : X (Fin 6) := ![0,c.u,c.w,c.t,c.v,c.p]
def octP (i : Seed) := arrange (Oct.sample (FibTree.seedEquiv.symm i))

theorem octLeft : Incidence octG 2 0 1 4 2 3 := by
  exact ⟨Or.inl rfl, ⟨0,by decide,Or.inl rfl⟩, ⟨1,by decide,Or.inl rfl⟩,
    ⟨3,by decide,Or.inl rfl⟩,⟨4,by decide,Or.inl rfl⟩,⟨5,by decide,Or.inl rfl⟩,
    ⟨6,by decide,Or.inl rfl⟩,⟨7,by decide,Or.inl rfl⟩⟩
theorem octRight : Incidence octG 3 0 1 4 3 2 := by
  exact ⟨Or.inl rfl, ⟨0,by decide,Or.inl rfl⟩, ⟨1,by decide,Or.inl rfl⟩,
    ⟨2,by decide,Or.inl rfl⟩,⟨6,by decide,Or.inl rfl⟩,⟨7,by decide,Or.inl rfl⟩,
    ⟨4,by decide,Or.inl rfl⟩,⟨5,by decide,Or.inl rfl⟩⟩

theorem octRay (c : Oct.Frame) (i : Fin 6) : ray 0 i (arrange c) = arrange c i := by
  change arrange c i - 0 = _
  rw [sub_zero]

theorem octPivot (i : Seed) : Pivot (ray 0 1 (octP i)) (ray 0 4 (octP i))
    (ray 0 2 (octP i)) (ray 0 3 (octP i)) := by
  simp only [octP,octRay]
  exact (Oct.sixteen.2.2.2.1 (FibTree.seedEquiv.symm i)).2.2.1

theorem octAlign (i : Seed) : Align (ray 0 1 (octP i)) (ray 0 4 (octP i)) ↔
    FibTree.aligned i.val = true := by
  obtain ⟨⟨b,s,m,n⟩,rfl⟩ := FibTree.seedEquiv.surjective i
  simp only [octP,octRay,Equiv.symm_apply_apply]
  exact Oct.state b s m n

theorem octInjective (i : Seed) : Function.Injective (octP i) := by
  let c := Oct.sample (FibTree.seedEquiv.symm i)
  let l := [0,c.u,c.v,c.w,c.t,c.p]
  have hl : l.Nodup := (Oct.sixteen.2.2.2.1 (FibTree.seedEquiv.symm i)).2.1
  let π : Fin 6 → Fin 6 := ![0,1,3,4,2,5]
  have hπ : Function.Injective π := by unfold Function.Injective; unfold π; decide
  have he : octP i = fun j => l.get (π j) := by funext j; fin_cases j <;> rfl
  rw [he]
  exact hl.injective_get.comp hπ

theorem octRigid (i : Seed) : Rigid octG (octP i) 0 := by
  let c := Oct.sample (FibTree.seedEquiv.symm i)
  intro v hv
  let d : Oct.Frame := ⟨ray 0 1 v,ray 0 4 v,ray 0 2 v,ray 0 3 v,ray 0 5 v⟩
  have h0 (e : Fin 12) (j : Fin 6) (he : octG e = (0,j)) :
      dot (octP i j) (ray 0 j v) = 0 := by
    have hh := hv e
    rw [edge,edge,he] at hh
    change dot (0 - octP i j) (v 0 - v j) = 0 at hh
    simp only [ray,sub_dot,dot_sub,zero_dot] at hh ⊢
    linarith
  have hr (e : Fin 12) (j k : Fin 6) (he : octG e = (j,k)) :
      Rod (octP i j) (octP i k) (ray 0 j v) (ray 0 k v) := by
    unfold Rod ray
    rw [sub_sub_sub_cancel_right]
    simpa only [edge,he] using hv e
  have hh : Oct.Flex c d := ⟨h0 0 1 rfl,h0 1 4 rfl,h0 2 2 rfl,h0 3 3 rfl,
    hr 4 1 2 rfl,hr 6 1 3 rfl,hr 5 4 2 rfl,hr 7 4 3 rfl,
    hr 8 5 1 rfl,hr 9 5 4 rfl,hr 10 5 2 rfl,hr 11 5 3 rfl⟩
  obtain ⟨a,ha⟩ := (Oct.sixteen.2.2.2.1 (FibTree.seedEquiv.symm i)).2.2.2.2 d hh
  refine ⟨a,?_⟩
  intro j
  rw [octP,octRay]
  fin_cases j
  · change v 0-v 0 = cross a 0
    simp [cross]; rfl
  · exact congrArg Oct.Frame.u ha
  · exact congrArg Oct.Frame.w ha
  · exact congrArg Oct.Frame.t ha
  · exact congrArg Oct.Frame.v ha
  · exact congrArg Oct.Frame.p ha

def octLength : Fin 12 → ℝ := ![1,4,9,16,10,13,17,20,1026,1032,1042,1056]
theorem octMetric (i : Seed) (e : Fin 12) :
    FibReal.sq (edge octG e (octP i)) = octLength e := by
  let c := Oct.sample (FibTree.seedEquiv.symm i)
  have h : Oct.Metric c := (Oct.sixteen.2.2.2.1 (FibTree.seedEquiv.symm i)).1
  have h₀ (x : V) : FibReal.sq (0-x) = dot x x := by rw [sqSub]; simp [FibReal.sq,zero_dot]
  have hs (x y : V) (hxy : dot x y = 0) : FibReal.sq (x-y) = dot x x + dot y y :=
    by rw [sqSub]; simp [FibReal.sq,hxy]
  fin_cases e
  · exact (h₀ c.u).trans h.u
  · exact (h₀ c.v).trans h.v
  · exact (h₀ c.w).trans h.w
  · exact (h₀ c.t).trans h.t
  · exact (hs _ _ h.uw).trans (show dot c.u c.u + dot c.w c.w = 10 by rw [h.u,h.w]; norm_num)
  · exact (hs _ _ h.vw).trans (show dot c.v c.v + dot c.w c.w = 13 by rw [h.v,h.w]; norm_num)
  · exact (hs _ _ h.ut).trans (show dot c.u c.u + dot c.t c.t = 17 by rw [h.u,h.t]; norm_num)
  · exact (hs _ _ h.vt).trans (show dot c.v c.v + dot c.t c.t = 20 by rw [h.v,h.t]; norm_num)
  · exact Eq.trans h.pu (show 1024 + 2*dot c.u c.u = 1026 by rw [h.u]; norm_num)
  · exact Eq.trans h.pv (show 1024 + 2*dot c.v c.v = 1032 by rw [h.v]; norm_num)
  · exact Eq.trans h.pw (show 1024 + 2*dot c.w c.w = 1042 by rw [h.w]; norm_num)
  · exact Eq.trans h.pt (show 1024 + 2*dot c.t c.t = 1056 by rw [h.t]; norm_num)

theorem octSame (i j : Seed) (e : Fin 12) :
    FibReal.sq (edge octG e (octP i)) = FibReal.sq (edge octG e (octP j)) :=
  (octMetric i e).trans (octMetric j e).symm

open Oct in
theorem octSeparate : Function.Injective (fun i => signature (octP i)) := by
  intro i j
  obtain ⟨⟨b,s,m,n⟩,rfl⟩ := FibTree.seedEquiv.surjective i
  obtain ⟨⟨b',s',m',n'⟩,rfl⟩ := FibTree.seedEquiv.surjective j
  simp only [octP,Equiv.symm_apply_apply,sample]
  intro h
  have hd := sig_dist h 0 5
  rw [octRay,octRay] at hd
  change dot (frame b s m n).p (frame b s m n).p =
    dot (frame b' s' m' n').p (frame b' s' m' n').p at hd
  rw [show (frame b s m n).p = opposite b s by cases b <;>rfl,
      show (frame b' s' m' n').p = opposite b' s' by cases b' <;>rfl,pnorm,pnorm] at hd
  have e : b = b' ∧ s = s' := by
    cases b <;> cases b' <;> cases s <;> cases s' <;> norm_num [delta,Oct.i,Oct.j,sig] at hd <;> simp
  obtain ⟨rfl,rfl⟩ := e
  have hv (r t : Fin 6) := sig_vol h 0 r 5 t
  simp only [octRay] at hv
  have hm : m = m' ∧ n = n' := by
    cases b
    · exact ⟨scalar_sign (b:=false) (s:=s) (r false) (Or.inl rfl) (hv 2 1),
             scalar_sign (b:=false) (s:=s) (l false) (Or.inr rfl) (hv 2 4)⟩
    · exact ⟨scalar_sign (b:=true) (s:=s) (r true) (Or.inl rfl) (hv 1 2),
             scalar_sign (b:=true) (s:=s) (l true) (Or.inr rfl) (hv 1 3)⟩
  rw [hm.1,hm.2]
end Split3.Gauge
