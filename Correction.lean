module

public import Reduction
public import WordSpan
public import Hilbert

@[expose] public section

noncomputable section
namespace FibPencil
open Filter
open scoped Topology

variable {ι κ Ω : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
variable (emb : Ω → ι → κ → ℂ) (D : ℕ) (Z : ℂ → Ω → Prop)

/- The correction on words uses fixed coefficients, independent of s and z. -/
def rem := correction (fun m : Words ι κ D => fun p => wordEval m (emb p)) Z

theorem member {a f : Ω → ℂ}
    (ha : a ∈ FibHilbert.piece (block emb) (degrees ι D))
    (hf : ∀ s z, Z s z → f z = (1-s) * a z) : f ∈ rem emb D Z := by
  rw [FibHilbert.piece,block_span] at ha
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ha
  refine ⟨c,fun s z hz => ?_⟩
  rw [hf s z hz,←hc]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem single_vanish (L : List (FibHilbert.Form ι (Ω → ℂ)))
    (h : ∀ i f, (i,f) ∈ L → ∃ a ∈ block emb i, ∀ s z, Z s z → f z = (1-s)*a z) :
    FibHilbert.Vanish (block emb) (degrees ι D) (rem emb D Z) L := by
  intro i f hf t ht x hx
  obtain ⟨a,ha,he⟩ := h i f hf
  apply member emb D Z (a:=a*x)
  · rw [ht,FibHilbert.cons]
    exact Submodule.mul_mem_mul ha hx
  · intro s z hz
    simp only [Pi.mul_apply,he s z hz,mul_assoc]

theorem double_vanish (P : FibHilbert.Pairs ι (Ω → ℂ))
    (h : ∀ i f j g, ((i,f),(j,g)) ∈ P → ∃ a ∈ block emb i * block emb j,
      ∀ s z, Z s z → f z * g z = (1-s)*a z) :
    FibHilbert.Double (block emb) (degrees ι D) (rem emb D Z) P := by
  intro i f j g hf t ht x hx
  obtain ⟨a,ha,he⟩ := h i f j g hf
  apply member emb D Z (a:=a*x)
  · rw [ht,FibHilbert.cons,FibHilbert.cons,←mul_assoc]
    exact Submodule.mul_mem_mul ha hx
  · intro s z hz
    rw [Pi.mul_apply,Pi.mul_apply,he s z hz,Pi.mul_apply,mul_assoc]

theorem cover_obstruction {B : ℕ}
    (cover : FibHilbert.Covers (block emb) (degrees ι D) (rem emb D Z) B) (hD : B+1 ≤ D) :
    ∀ᶠ s in 𝓝[≠] (0:ℂ), ∀ x : Fin (B+1) → Ω, (∀ i, Z s (x i)) →
      (∀ i b, ∃ r, emb (x i) b r ≠ 0) →
      (∀ i j, i ≠ j → ∃ b r t, emb (x i) b r * emb (x j) b t ≠
        emb (x j) b r * emb (x i) b t) → False := by
  classical
  obtain ⟨L,hl,span⟩ := cover
  rw [FibHilbert.piece,block_span] at span
  filter_upwards [reduction (fun m : Words ι κ D => fun p => wordEval m (emb p)) Z L span]
    with s hs
  intro x hz hn hd
  have contra := hs _ x hz (FibInterp.surjective (fun i => emb (x i)) hn hd hD)
  omega

end FibPencil
