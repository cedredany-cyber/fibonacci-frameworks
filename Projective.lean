module

public import AffineJac

@[expose] public section

noncomputable section
namespace FibAffine
open Filter
open scoped ContDiff Topology
variable {D I J E : Type}
abbrev Coord (D : Type) := Option (Option D)
abbrev Proj (D I : Type) := I → Coord D → ℂ
def homogenize (x : C D × ℂ) : Coord D → ℂ
  | none => 1
  | some none => x.2
  | some (some i) => x.1 i
def embed (x : X D I) : Proj D I := fun i => homogenize (x i)
def xyz (y : Coord D → ℂ) := fun i => y (some (some i))
def q (y : Coord D → ℂ) := y (some none)
def t (y : Coord D → ℂ) := y none

def Distinct (x y : Proj D I) :=
  ∃ i j k, x i j * y i k ≠ y i j * x i k
def Valid (y : Proj D I) := ∀ i, ∃ j, y i j ≠ 0

theorem flip {x y : Proj D I} (h : Distinct x y) : Distinct y x := by
  obtain ⟨i,j,k,h⟩ := h
  exact ⟨i,j,k,h.symm⟩

theorem aff_dist {x y : X D I} (h : x ≠ y) : Distinct (embed x) (embed y) := by
  by_contra hn
  unfold Distinct at hn
  push Not at hn
  have he (i : I) (j : Coord D) : embed x i j = embed y i j := by
    simpa [embed,homogenize] using hn i j none
  apply h
  funext i
  exact Prod.ext (funext fun j => he i (some (some j))) (he i (some none))

theorem aff_valid (x : X D I) : Valid (embed x) := fun _ => ⟨none,one_ne_zero⟩

theorem aff_scale {x : X D I} {y : Proj D I} (h : ¬ Distinct y (embed x)) (hy : Valid y) :
    ∀ i, t (y i) ≠ 0 ∧ ∀ j, y i j = t (y i)*embed x i j := by
  unfold Distinct at h
  push Not at h
  intro i
  have he (j : Coord D) : y i j = t (y i)*embed x i j := by
    simpa [embed,homogenize,t,mul_comm] using h i j none
  refine ⟨?_,he⟩
  intro hz
  obtain ⟨j,hj⟩ := hy i
  exact hj (by rw [he,hz,zero_mul])

variable [Fintype D]
namespace System
variable (G : System D I J E)
def vertex (y : Proj D I) : I ⊕ J → Coord D → ℂ :=
  Sum.elim y (fun j => homogenize (shell (G.a j)))

def projective (y : Proj D I) : Y I E
  | .inl i => q (y i) * t (y i) - dot (xyz (y i)) (xyz (y i))
  | .inr e =>
    let z := y (G.l e)
    let w := G.vertex y (G.r e)
    q z * t w + q w * t z - 2*dot (xyz z) (xyz w) - G.s e*t z*t w

theorem chart (x : X D I) : G.projective (embed x) = G.affine x := by
  have he (i : I ⊕ J) : G.vertex (embed x) i = homogenize (G.value x i) := by cases i <;>rfl
  funext b
  cases b with
  | inl i =>
    change (x i).2 * 1 - dot (x i).1 (x i).1 = (x i).2 - dot (x i).1 (x i).1
    rw [mul_one]
  | inr e =>
    simp only [projective,he]
    simp [q,t,embed,homogenize,affine,pair]; rfl

variable [Fintype I] [Fintype E]
def pencil (H : Proj D I → Y I E) (s : ℂ) (y : Proj D I) :=
    (1-s) • G.projective y + s • H y
def chartPencil (H : Proj D I → Y I E) (w : ℂ × X D I) := G.pencil H w.1 (embed w.2)
omit [Fintype I] [Fintype E] in
theorem start (H : Proj D I → Y I E) (x : X D I) : G.chartPencil H (0,x) = G.affine x := by
  simp [chartPencil,pencil,chart]
theorem pencil_simple {x : I → R D} (h : G.Pinned x) (hs : G.Solves x)
    (count : Fintype.card E = Fintype.card I * Fintype.card D)
    {H : Proj D I → Y I E} (reg : ContDiffAt ℂ 1 (fun z => H (embed z)) (root x)) :
    FibComplex.Simple (G.chartPencil H) 0 (root x) := by
  apply G.simple h hs count (G.start H)
  unfold chartPencil pencil
  simp only [chart]
  exact ((contDiffAt_const.sub contDiffAt_fst).smul ((G.smooth _).comp _ contDiffAt_snd)).add
    (contDiffAt_fst.smul (reg.comp (0,root x) (f:=Prod.snd) contDiffAt_snd))

omit [Fintype I] in
theorem inj_root : Function.Injective (root (D:=D) (I:=I)) := by
  intro x y he
  funext i
  exact incl_inj (congrArg Prod.fst (congrFun he i))

end System
end FibAffine
