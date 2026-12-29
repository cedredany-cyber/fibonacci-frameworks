module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section
namespace FibHilbert
open Submodule
variable {ι R : Type} [CommRing R] [Algebra ℂ R]
abbrev Linear (R : Type) [CommRing R] [Algebra ℂ R] := Submodule ℂ R
abbrev Form (ι R : Type) := ι × R
abbrev Pairs (ι R : Type) := List (Form ι R × Form ι R)
def piece (U : ι → Linear R) (d : Multiset ι) := (d.map U).prod

theorem cons (U : ι → Linear R) (a : ι) (d : Multiset ι) :
    piece U (a ::ₘ d) = U a * piece U d := by simp [piece]

def space (L : List R) := Submodule.span ℂ {z | z ∈ L}

def block (L : List (Form ι R)) (i : ι) : Linear R :=
  Submodule.span ℂ {z | (i,z) ∈ L}

def Covers (U : ι → Linear R) (d : Multiset ι) (V : Linear R) (B : ℕ) :=
  ∃ L : List R, L.length ≤ B ∧ piece U d ≤ V ⊔ space L

def Vanish (U : ι → Linear R) (d : Multiset ι) (V : Linear R)
    (L : List (Form ι R)) :=
  ∀ i f, (i,f) ∈ L → ∀ t, d = i ::ₘ t → ∀ x ∈ piece U t, f*x ∈ V

def Double (U : ι → Linear R) (d : Multiset ι) (V : Linear R)
    (P : Pairs ι R) :=
  ∀ i f j g, ((i,f),(j,g)) ∈ P → ∀ t, d = i ::ₘ j ::ₘ t → ∀ x ∈ piece U t, (f*g)*x ∈ V

theorem block_vanish {U : ι → Linear R} {d : Multiset ι} {V : Linear R}
    {L : List (Form ι R)} (h : Vanish U d V L) (i) (t) (e : d = i ::ₘ t) :
    block L i * piece U t ≤ V := by
  refine mul_le.mpr fun f hf x hx => ?_
  have sub : block L i ≤ V.comap (LinearMap.mulRight ℂ x) :=
    span_le.mpr (fun z hz => h i z hz t e x hx)
  exact sub hf

theorem one_dim {U : ι → Linear R} {d : Multiset ι} {V : Linear R}
    {L : List (Form ι R)} (h : Vanish U d V L)
    (hs : ∀ i, ∃ z ∈ U i, U i ≤ block L i ⊔ ℂ ∙ z) :
    ∃ r : R, piece U d ≤ V ⊔ ℂ ∙ r := by
  induction d using Multiset.induction_on generalizing V with
  | empty =>
    refine ⟨1,?_⟩
    simp only [piece,Multiset.map_zero,Multiset.prod_zero,one_eq_span]
    exact le_sup_right
  | cons i t ih =>
    obtain ⟨z,hz',hz⟩ := hs i
    · let W := V.comap (LinearMap.mulLeft ℂ z)
      have hk : Vanish U t W L := by
        intro j f hf s e x hx
        change z * (f*x) ∈ V
        rw [mul_left_comm]
        apply h _ _ hf (i ::ₘ s) (by rw [e,Multiset.cons_swap])
        rw [cons]
        exact mul_mem_mul hz' hx
      obtain ⟨r, hr⟩ := ih hk
      refine ⟨z*r,?_⟩
      rw [cons]
      refine mul_le.mpr fun a ha b hb => ?_
      obtain ⟨f,hf,g,hg,rfl⟩ := mem_sup.mp (hz ha)
      obtain ⟨c,rfl⟩ := mem_span_singleton.mp hg
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp (hr hb)
      obtain ⟨e,rfl⟩ := mem_span_singleton.mp hv
      rw [add_mul,smul_mul_assoc,mul_add z,mul_smul_comm e z]
      apply Submodule.add_mem
      · exact mem_sup_left (block_vanish h i t rfl (mul_mem_mul hf hb))
      apply Submodule.smul_mem
      exact Submodule.add_mem _ (mem_sup_left (show z*u ∈ V from hu))
        (mem_sup_right (Submodule.smul_mem _ e (mem_span_singleton_self (z*r))))
def score (accept : List ι → Bool) : Pairs ι R → List (Form ι R) → ℕ
 | [], L => if accept (L.map Prod.fst) then 1 else 0
 | (x,y)::ps, L => score accept ps (x::L) + score accept ps (y::L)

def general (U : ι → Linear R) (accept : List ι → Bool) :
    Pairs ι R → List (Form ι R) → Prop
 | [], L => if accept (L.map Prod.fst) then ∀ i, ∃ z ∈ U i, U i ≤ block L i ⊔ ℂ ∙ z
             else ∃ i, U i ≤ block L i
 | (x,y)::ps, L => x.2 ∈ U x.1 ∧ y.2 ∈ U y.1 ∧
       general U accept ps (x::L) ∧ general U accept ps (y::L)
end FibHilbert
