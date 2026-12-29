module

public import Fibonacci
public import CanonicalCoordinates
public import SpatialKernel

@[expose] public section

noncomputable section
namespace FibAffine.Canonical
open FibEdges Split3.Gauge

theorem pair_key {a b c d : ℕ} (h : key a b = key c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [key,Prod.mk.injEq] at h
  omega

theorem spatial_labels (w : List Pivot.Lettre) :
    ∃ f : (spaceGraph w).I ≃ Vt w 0,
      ∀ i j, adj w 0 (f i) (f j) ↔ link (spaceGraph w).G i j := by
  have h := same_graph w
  unfold Code at h
  obtain ⟨f,e,he,_⟩ := h.bijections
  let G := (spaceGraph w).G
  refine ⟨f,?_⟩
  intro i j
  change key (f i).val (f j).val ∈ (build w).graph ↔ link G i j
  constructor
  · intro hm
    obtain ⟨l,hl⟩ := e.surjective ⟨_,hm⟩
    have hu := (he l).symm.trans (congrArg Subtype.val hl)
    have eq {a b : (spaceGraph w).I} (q : (f a).val = (f b).val) : a=b :=
      f.injective (Fin.ext q)
    refine ⟨l,?_⟩
    rcases pair_key hu with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Or.inl (Prod.ext (eq h1) (eq h2))
    · exact Or.inr (Prod.ext (eq h1) (eq h2))
  · rintro ⟨l,hl⟩
    have hm := (e l).property
    rw [he] at hm
    change key (f (G l).1).val (f (G l).2).val ∈ (build w).graph at hm
    rcases hl with hq|hq
    · rwa [hq] at hm
    · rw [hq] at hm
      simpa only [key,max_comm (f j).val,min_comm (f j).val] using hm

theorem star_member (m a b : ℕ) (s : List ℕ) (es : Edges) :
    (a,b) ∈ star m s es ↔ (a,b) ∈ es ∨ a=m ∧ b∈s := by
  induction s with
  | nil => simp [FibEdges.star]
  | cons i s ih =>
    simp only [FibEdges.star,List.mem_cons,Prod.mk.injEq,ih]
    tauto

theorem join_member (n p a b : ℕ) (es : Edges) :
    (a,b) ∈ FibEdges.join n es p ↔ (a,b) ∈ es ∨ n ≤ a ∧ a<n+p ∧ b<a := by
  induction p with
  | zero => rw [FibEdges.join]; exact (or_iff_left (by omega)).symm
  | succ p ih =>
    rw [FibEdges.join,star_member,ih,List.mem_range,or_assoc]
    apply or_congr_right
    omega
