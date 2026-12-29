module

public import OctRank

@[expose] public section

noncomputable section
namespace Split3.Oct

/-- After centering at vertex 0 any direct isometry preserves both scalar
    products and the oriented volumes. Even this weaker relation separates
    the sixteen witnesses. -/
def Direct (c d : Frame) : Prop :=
  ∃ R : V → V, (∀ a b, dot (R a) (R b) = dot a b) ∧
    (∀ a b z, dot (cross (R a) (R b)) (R z) = dot (cross a b) z) ∧
    R c.u = d.u ∧ R c.v = d.v ∧ R c.w = d.w ∧ R c.t = d.t ∧ R c.p = d.p

theorem Direct.flip {c d : Frame} (h : Direct c d) : Direct c.flip d.flip := by
  obtain ⟨R,a,b,u,v,w,t,p⟩ := h
  exact ⟨R,a,b,w,t,u,v,p⟩

theorem scalar_sign {b s m n : Bool} (x : ℝ) (hx : x = r b ∨ x = l b)
    (hv : dot (cross (first b) (opposite b s)) (lateral b s x m) =
          dot (cross (first b) (opposite b s)) (lateral b s x n)) :
    m = n := by
  have hh : i b*g b s*z b s x m = i b*g b s*z b s x n := by
    simpa [first,cross,opposite,dot,lateral] using hv
  have eq := mul_left_cancel₀ (mul_ne_zero (basic b s).2.1 (g_ne b s)) hh
  exact sig_inj (mul_right_cancel₀ (Real.sqrt_pos.mpr (transverse_pos b s x hx)).ne' eq)

theorem signs {b s m n m' n' : Bool} (h : Direct (raw b s m n) (raw b s m' n')) :
    m = m' ∧ n = n' := by
  obtain ⟨R,_,hv,hu,_,hw,ht,hp⟩ := h
  simp only [raw] at hu hw ht hp
  have h₁ := hv (first b) (opposite b s) (lateral b s (r b) m)
  have h₂ := hv (first b) (opposite b s) (lateral b s (l b) n)
  rw [hu,hp,hw] at h₁
  rw [hu,hp,ht] at h₂
  exact ⟨scalar_sign _ (Or.inl rfl) h₁.symm,scalar_sign _ (Or.inr rfl) h₂.symm⟩

theorem separate {b s m n b' s' m' n' : Bool}
    (h : Direct (frame b s m n) (frame b' s' m' n')) :
    b = b' ∧ s = s' ∧ m = m' ∧ n = n' := by
  have hm := h
  obtain ⟨R,hd,_,_,_,_,_,hp⟩ := hm
  rw [show (frame b s m n).p = opposite b s by cases b <;>rfl,
      show (frame b' s' m' n').p = opposite b' s' by cases b' <;>rfl] at hp
  have hδ := hd (opposite b s) (opposite b s)
  rw [hp,pnorm,pnorm] at hδ
  have e : b = b' ∧ s = s' := by
    cases b <;> cases b' <;> cases s <;> cases s' <;> norm_num [delta,i,j,sig] at hδ <;> simp
  obtain ⟨rfl,rfl⟩ := e
  refine ⟨rfl,rfl,?_⟩
  cases b
  · exact signs (b:=false) (s:=s) h.flip
  · exact signs (b:=true) (s:=s) h

abbrev I := Bool × Bool × Bool × Bool
def sample (k : I) := frame k.1 k.2.1 k.2.2.1 k.2.2.2

def indices : List I :=
  [false,true].flatMap fun b =>
    [false,true].flatMap fun s =>
      [false,true].flatMap fun m =>
        [false,true].map fun n => (b,s,m,n)

theorem sixteen :
    indices.Nodup ∧ indices.length = 16 ∧
    (indices.filter Prod.fst).length = 8 ∧
    (∀ k, let c := sample k
          Metric c ∧ [0,c.u,c.v,c.w,c.t,c.p].Nodup ∧
          Pivot c.u c.v c.w c.t ∧ (Align c.u c.v ↔ k.1 = true) ∧
          (∀ d, Flex c d → ∃ a : V, d = rotate a c)) ∧
    ∀ k j, Direct (sample k) (sample j) → k = j := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · rintro ⟨b,s,m,n⟩
    exact ⟨metric b s m n,injective b s m n,frame_pivot b s m n,state b s m n,
      fun _ h => rigid (b:=b) (s:=s) (m:=m) (n:=n) h⟩
  · rintro ⟨b,s,m,n⟩ ⟨b',s',m',n'⟩ h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := separate (b:=b) (s:=s) (m:=m) (n:=n)
      (b':=b') (s':=s') (m':=m') (n':=n') h
    rfl

end Split3.Oct
