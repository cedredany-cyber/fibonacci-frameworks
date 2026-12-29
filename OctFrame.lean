module

public import OctMetric

@[expose] public section

noncomputable section
namespace Split3.Oct

/-- Labels 1,4,2,3,5 in that order. Label 0 is the origin. -/
structure Frame where
  u : V
  v : V
  w : V
  t : V
  p : V

def Frame.flip (c : Frame) : Frame := ⟨c.w,c.t,c.u,c.v,c.p⟩
def raw (b s m n : Bool) : Frame :=
  ⟨first b,second b s,lateral b s (r b) m,lateral b s (l b) n,opposite b s⟩
def frame (b s m n : Bool) : Frame :=
  if b then raw b s m n else (raw b s m n).flip

def Opp (p a : V) : Prop := dot (p-a) (p-a) = 1024 + 2*dot a a

/-- All twelve octahedral squared distances. The cross-edge constants
    follow from the radius equations and the four zero products. -/
structure Metric (c : Frame) : Prop where
  u : dot c.u c.u = 1
  v : dot c.v c.v = 4
  w : dot c.w c.w = 9
  t : dot c.t c.t = 16
  uw : dot c.u c.w = 0
  ut : dot c.u c.t = 0
  vw : dot c.v c.w = 0
  vt : dot c.v c.t = 0
  pu : Opp c.p c.u
  pv : Opp c.p c.v
  pw : Opp c.p c.w
  pt : Opp c.p c.t

variable (b s m n : Bool)

theorem pnorm : dot (opposite b s) (opposite b s) = 1024+delta b s := by
  simp only [opposite,dot,←sq,g_sq]
  unfold g2;ring

theorem sep (a : V) (hs : 2*dot (opposite b s) a = delta b s-dot a a) :
    Opp (opposite b s) a := by
  unfold Opp
  simp only [sub_dot,dot_sub,symmDot a (opposite b s),pnorm]
  linarith

theorem opp_first : Opp (opposite b s) (first b) := by
  apply sep
  simp only [dot,opposite,first,delta,f]
  ring

theorem opp_second : Opp (opposite b s) (second b s) := by
  apply sep
  simp only [dot,opposite,second,delta,f]
  ring

theorem opp_lat (x : ℝ) (hx : x = r b ∨ x = l b) (t : Bool) :
    Opp (opposite b s) (lateral b s x t) := by
  apply sep
  have hh := (radial b s x hx t).1
  simp only [dot,opposite,lateral]
  linear_combination y_id b s x + hh

theorem Pivot_flip {a b c d : V} (hp : Pivot a b c d) : Pivot c d a b := by
  refine ⟨hp.trans,hp.axial,hp.pair,hp.radii,?_,?_,?_,?_,?_⟩
  · rw [symmDot];exact hp.rp
  · rw [symmDot];exact hp.sp
  · rw [symmDot];exact hp.rq
  · rw [symmDot];exact hp.sq
  · rw [hp.alt,not_not]

theorem frame_pivot :
    let c := frame b s m n
    Pivot c.u c.v c.w c.t := by
  cases b
  · exact Pivot_flip (local_pivot false s m n)
  · exact local_pivot true s m n

theorem state : Align (frame b s m n).u (frame b s m n).v ↔ b = true := by
  cases b
  · exact iff_of_false (unaligned false s m n) (by decide)
  · exact iff_of_true (aligned true s) rfl

theorem metric : Metric (frame b s m n) := by
  have hi : dot (first b) (first b) = i b ^ 2 := by simp [dot,first,sq]
  have hj : dot (second b s) (second b s) = (if b then (2:ℝ) else 4)^2 := by
    simp [dot,second,j,←sq,mul_pow,sig_sq]
  have hr : dot (lateral b s (r b) m) (lateral b s (r b) m) = r b ^ 2 := by
    simpa [dot,lateral,sq] using (radial b s (r b) (Or.inl rfl) m).1
  have hl : dot (lateral b s (l b) n) (lateral b s (l b) n) = l b ^ 2 := by
    simpa [dot,lateral,sq] using (radial b s (l b) (Or.inr rfl) n).1
  have hp := frame_pivot b s m n
  refine ⟨?_,?_,?_,?_,hp.rp,hp.rq,hp.sp,hp.sq,?_,?_,?_,?_⟩
  · cases b <;> norm_num [frame,raw,Frame.flip,hi,hr,i,r] at *; assumption
  · cases b <;> norm_num [frame,raw,Frame.flip,hj,hl,l] at *; assumption
  · cases b <;> norm_num [frame,raw,Frame.flip,hi,hr,i,r] at *; assumption
  · cases b <;> norm_num [frame,raw,Frame.flip,hj,hl,l] at *; assumption
  · cases b
    · exact opp_lat _ _ _ (Or.inl rfl) _
    · exact opp_first _ _
  · cases b
    · exact opp_lat _ _ _ (Or.inr rfl) _
    · exact opp_second _ _
  · cases b
    · exact opp_first _ _
    · exact opp_lat _ _ _ (Or.inl rfl) _
  · cases b
    · exact opp_second _ _
    · exact opp_lat _ _ _ (Or.inr rfl) _

/-- The six labels have pairwise distinct positions, by their radii alone. -/
theorem injective : [0,(frame b s m n).u,(frame b s m n).v,(frame b s m n).w,
    (frame b s m n).t,(frame b s m n).p].Nodup := by
  let c := frame b s m n
  have hm := metric b s m n
  have h1 : dot c.p c.p > 1000 := by
    rw [show c.p = opposite b s by cases b <;> rfl]
    rw [pnorm]
    cases b <;> cases s <;> norm_num [delta,i,j,sig]
  apply List.Nodup.of_map (fun v => dot v v)
  simp only [List.map_cons,List.map_nil,zero_dot,hm.u,hm.v,hm.w,hm.t]
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
  change dot (frame b s m n).p (frame b s m n).p > 1000 at h1
  norm_num; grind

end Split3.Oct
