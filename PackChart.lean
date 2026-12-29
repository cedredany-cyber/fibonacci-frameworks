module

public import LiftTheorem
public import MetricStep
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

noncomputable section
namespace Split3.Gauge
open FibTree Filter
open FibLift (Three dp Tri Plus Exact Congruent Vert)
variable {I E : Type} {G : E → I × I} {ad : E} {A B C D T : I}
variable {n : ℕ} {p q : Branch n → X I}

def firstBranch : (n : ℕ) → Branch n
  | 0 => FibTree.seedEquiv (true,true,true,true)
  | n+1 => ⟨.W (firstBranch n).val true,by rw [valid]; exact (firstBranch n).property⟩

abbrev X3 := FibLift.V Three
def to3 (x : V) : X3 := ![x.1,x.2.1,x.2.2]
def from3 (x : X3) : V := (x 0,x 1,x 2)
@[simp] theorem to_from (x : X3) : to3 (from3 x) = x := by funext i; fin_cases i <;>rfl
theorem inj3 : Function.Injective to3 := fun _ _ h => congrArg from3 h

theorem sub_dp3 (x y u v : V) :
    dp (to3 x-to3 y) (to3 u-to3 v) = dot (x-y) (u-v) := by
  simp [dp,Fin.sum_univ_three,to3,dot]

def anchors (A B D : I) : Three → I := ![A,B,D]
def gauge6 : Fin 6 → Three × Three := ![(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]
def oldLen (p : X I) (i j : I) := FibReal.sq (ray i j p)
theorem oldSym (p : X I) (i j : I) : oldLen p i j = oldLen p j i := by
  simp only [oldLen,FibReal.sq,ray,sub_dot,dot_sub];ring
def info (G : E → I × I) (A B D : I) (p : X I) : FibLift.Data Three I Three E (Fin 6) where
  a := anchors A B D
  pin := gauge6
  src := fun e => (G e).1
  dst := fun e => (G e).2
  s := oldLen p
  sym := oldSym p

def link (G : E → I × I) (i j : I) := ∃ e, Touch G e i j
theorem link_info (G : E → I × I) (A B D : I) (p : X I) :
    (info G A B D p).E = link G := by
  funext i j
  simp only [info,FibLift.Data.E,link,Touch,Prod.ext_iff]

theorem triangle (inc : Incidence G ad A B C D T) :
    ∀ i j, i ≠ j → link G (anchors A B D i) (anchors A B D j) := by
  obtain ⟨e,_,h⟩ := inc.ab
  obtain ⟨f,_,k⟩ := inc.bd
  intro i j hne
  fin_cases i <;> fin_cases j
  · exact False.elim (hne rfl)
  · exact ⟨e,h⟩
  · exact ⟨ad,inc.release⟩
  · exact ⟨e,Or.symm h⟩
  · exact False.elim (hne rfl)
  · exact ⟨f,k⟩
  · exact ⟨ad,Or.symm inc.release⟩
  · exact ⟨f,Or.symm k⟩
  · exact False.elim (hne rfl)

theorem slice_eq (G : E → I × I) (A B D : I) (p : X I) (y : I → X3) :
    (info G A B D p).Framed y ↔ Tri (y ∘ anchors A B D) := by
  constructor
  · intro h
    refine ⟨?_,h 3,h 4,h 5⟩
    funext j
    fin_cases j
    · exact h 0
    · exact h 1
    · exact h 2
  · rintro ⟨h0,h1,h2,h3⟩ j
    fin_cases j
    · exact congrFun h0 0
    · exact congrFun h0 1
    · exact congrFun h0 2
    · exact h1
    · exact h2
    · exact h3

set_option maxHeartbeats 800000 in
theorem slice_reg (p₀ z : X I) (hr : Rigid G z A) {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hz : z A = 0 ∧ z B = (b,0,0) ∧ z D = (0,d,0)) :
    (info G A B D p₀).Regular (to3 ∘ z) := by
  intro v hv he
  let w := from3 ∘ v
  have hw (e : E) : dot (edge G e z) (edge G e w) = 0 := by
    have hh := he (G e).1 (G e).2 ⟨e,Or.inl ⟨rfl,rfl⟩⟩
    unfold edge
    rw [←sub_dp3]
    simpa only [w,Function.comp_apply,to_from] using hh
  have h0 : w A = 0 := Prod.ext (hv 0) (Prod.ext (hv 1) (hv 2))
  have h1 : (w B).2.1 = 0 := hv 3
  have h2 : (w B).2.2 = 0 := hv 4
  have h3 : (w D).2.2 = 0 := hv 5
  obtain ⟨a,ha⟩ := hr w hw
  have hl (i : I) : w i = cross a (z i) := by simpa [ray,h0,hz.1] using ha i
  rw [hl B,hz.2.1] at h1 h2
  rw [hl D,hz.2.2] at h3
  simp [cross,hb.ne',hd.ne'] at h1 h2 h3
  funext i
  have heq : w i = 0 := by rw [hl]; simp [cross,h1,h2,h3]
  change from3 (v i) = 0 at heq
  rw [←to_from (v i),heq]
  funext j
  fin_cases j <;> rfl

def Higher (n : ℕ) (G : E → I × I) (p₀ : X I) :=
  ∀ᶠ L : ℝ in atTop, 0 < L ∧ ∀ (P : Type) [Fintype P] [DecidableEq P],
    ∃ Y : Branch n → Vert I P → FibLift.A Three P,
     (∀ i, Exact (link G) (oldLen p₀) L (Y i)) ∧ (∀ i j, Congruent (Y i) (Y j) → i = j)

variable [Fintype I] [Fintype E]
theorem higher_sliced (s : Pack n G A B C D T q)
    (inc : Incidence G ad A B C D T)
    (count : Fintype.card E+6 = 3*Fintype.card I)
    (hs : ∀ i, signature (q i) = signature (p i))
    {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hz : ∀ i, q i A = 0 ∧ q i B = (b,0,0) ∧ q i D = (0,d,0)) :
    Higher n G (p (firstBranch n)) := by
  let k := firstBranch n
  let p₀ := p k
  let H := info G A B D p₀
  let x := fun i => to3 ∘ q i
  have sq : FibLift.Data.Square (K:=Three) (I:=I) (B:=E) (C:=Fin 6) := by
    simp only [FibLift.Data.Square,FibLift.Three,Fintype.card_fin]
    rw [count,Nat.mul_comm]
  have hc : ∀ i j, i ≠ j → H.E (H.a i) (H.a j) := by
    unfold H
    rw [link_info]
    exact triangle inc
  have hx : Function.Injective x := by
    intro i j e
    have h : q i = q j := funext (fun l => inj3 (congrFun e l))
    apply s.separate
    exact congrArg signature h
  have hf (i : Branch n) : H.Base (x i) := by
    refine ⟨?_,?_,slice_reg p₀ (q i) (s.rig i) hb hd (hz i)⟩
    · apply (slice_eq _ _ _ _ _ _).mpr
      change to3 (q i A) = 0 ∧ to3 (q i B) 1 = 0 ∧ to3 (q i B) 2 = 0 ∧ to3 (q i D) 2 = 0
      rw [(hz i).1,(hz i).2.1,(hz i).2.2]
      refine ⟨?_,rfl,rfl,rfl⟩
      funext j
      fin_cases j <;>rfl
    · intro l m he
      change (info G A B D p₀).E l m at he
      rw [link_info] at he
      obtain ⟨e,he⟩ := he
      change dp (to3 (q i l)-to3 (q i m)) (to3 (q i l)-to3 (q i m)) = oldLen p₀ l m
      rw [sub_dp3]
      change oldLen (q i) m l = oldLen (p k) l m
      rw [oldSym _ m l]
      unfold oldLen
      rw [←sig_dist (hs k) l m,←he.sq,←he.sq,s.shared i k]
  have hplus (i : Branch n) : Plus (x i ∘ H.a) := by
    change 0 < to3 (q i B) 0 ∧ 0 < to3 (q i D) 1
    rw [(hz i).2.1,(hz i).2.2]
    exact ⟨hb,hd⟩
  obtain ⟨u,_,_,he⟩ := H.poles sq hc (fun y => (slice_eq G A B D p₀ y).mp)
    x hx hf (fun i => inj3.comp (s.inject i)) hplus
  filter_upwards [he] with L hL
  refine ⟨hL.1,?_⟩
  intro P _ _
  let Y := fun i => FibLift.full (FibLift.pos (4*L^2)⁻¹ L (u i (4*L^2)⁻¹) : I ⊕ P → FibLift.A Three P)
  refine ⟨Y,?_,(hL.2 P).2⟩
  rw [←link_info G A B D p₀]
  exact (hL.2 P).1
end Split3.Gauge
