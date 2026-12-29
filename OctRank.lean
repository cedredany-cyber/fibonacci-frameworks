module

public import OctFrame

@[expose] public section

noncomputable section
namespace Split3.Oct

/-- All twelve bar derivatives after translation velocity is removed. -/
structure Flex (c d : Frame) : Prop where
  au : dot c.u d.u = 0
  av : dot c.v d.v = 0
  aw : dot c.w d.w = 0
  atp : dot c.t d.t = 0
  uw : Rod c.u c.w d.u d.w
  ut : Rod c.u c.t d.u d.t
  vw : Rod c.v c.w d.v d.w
  vt : Rod c.v c.t d.v d.t
  pu : Rod c.p c.u d.p d.u
  pv : Rod c.p c.v d.p d.v
  pw : Rod c.p c.w d.p d.w
  pt : Rod c.p c.t d.p d.t

def rotate (a : V) (c : Frame) : Frame :=
  ⟨cross a c.u,cross a c.v,cross a c.w,cross a c.t,cross a c.p⟩
def diff (c d : Frame) : Frame := ⟨c.u-d.u,c.v-d.v,c.w-d.w,c.t-d.t,c.p-d.p⟩

theorem rot_zero (a x : V) : dot x (cross a x) = 0 := by unfold cross dot;ring

theorem rot_ax {x X : V} (a : V) (h : dot x X = 0) : dot x (X-cross a x) = 0 := by
  rw [dot_sub,rot_zero,h,sub_self]

theorem rot_bar {x y X Y : V} (a : V) (h : Rod x y X Y) :
    Rod x y (X-cross a x) (Y-cross a y) := by
  unfold Rod
  rw [show X-cross a x-(Y-cross a y) = (X-Y)-cross a (x-y) by
        ext <;> simp [cross] <;> ring]
  exact rot_ax a h

theorem Flex.subtract {c d : Frame} (m : Flex c d) (a : V) :
    Flex c (diff d (rotate a c)) :=
  ⟨rot_ax a m.au,rot_ax a m.av,rot_ax a m.aw,rot_ax a m.atp,
   rot_bar a m.uw,rot_bar a m.ut,rot_bar a m.vw,rot_bar a m.vt,
   rot_bar a m.pu,rot_bar a m.pv,rot_bar a m.pw,rot_bar a m.pt⟩

theorem release {x y X Y : V} (hr : Rod x y X Y)
    (hx : dot x X = 0) (hy : dot y Y = 0) : dot x Y + dot y X = 0 := by
  simp only [Rod,sub_dot,dot_sub,hx,hy] at hr; linarith

variable {b s m n : Bool} {d : Frame}

theorem first_x {x : V} (hh : dot (first b) x = 0) : x.1 = 0 := by
  have he : i b * x.1 = 0 := by simpa [first,dot] using hh
  exact (mul_eq_zero.mp he).resolve_left (basic b true).2.1

theorem lat_rigid {x : ℝ} {a : Bool} {w : V} (hx : x = r b ∨ x = l b)
    (hw : dot (lateral b s x a) w = 0) (hw₁ : w.1 = 0)
    (hp : Rod (opposite b s) (lateral b s x a) 0 w) : w = 0 := by
  have hy : dot (opposite b s) w = 0 := by
    simpa using release hp (dot_zero _) hw
  have hw₂ : w.2.1 = 0 := by
    have hg : g b s * w.2.1 = 0 := by simpa [dot,opposite,hw₁] using hy
    exact (mul_eq_zero.mp hg).resolve_left (g_ne b s)
  have hw₃ : w.2.2 = 0 := by
    have hz : z b s x a * w.2.2 = 0 := by simpa [dot,lateral,hw₂] using hw
    exact (mul_eq_zero.mp hz).resolve_left (radial b s x hx a).2
  ext <;> simp [hw₁,hw₂,hw₃]

theorem in_slice (M : Flex (raw b s m n) d) (hu : d.u = 0) (hg : d.p.2.2 = 0) :
    d.u = 0 ∧ d.v = 0 ∧ d.w = 0 ∧ d.t = 0 ∧ d.p = 0 := by
  obtain ⟨au,av,aw,atp,uw,ut,vw,vt,pu,pv,pw,pt⟩ := M
  simp only [raw,hu] at au av aw atp uw ut vw vt pu pv pw pt
  have hw1 := first_x (b:=b) (x:=d.w) (by simpa using release uw au aw)
  have ht1 := first_x (b:=b) (x:=d.t) (by simpa using release ut au atp)
  have hv : d.v = 0 := by
    have h1 : dot d.v (lateral b s (r b) m) = 0 := by
      rw [symmDot]
      have h := release vw av aw
      have hh : dot (second b s) d.w = 0 := by simp [second,dot,hw1]
      simpa only [hh,zero_add] using h
    have h2 : dot d.v (lateral b s (l b) n) = 0 := by
      rw [symmDot]
      have h := release vt av atp
      have hh : dot (second b s) d.t = 0 := by simp [second,dot,ht1]
      simpa only [hh,zero_add] using h
    have hp := local_pivot b s m n
    have h := (normal_line (unaligned b s m n) h1 h2 hp.rp hp.rq).project (second b s)
    rw [av,zero_smul,symmDot] at h
    exact (smul_eq_zero.mp h).resolve_left hp.axial
  rw [hv] at pv
  have hpu : dot (opposite b s) d.p = i b * d.p.1 := by
    simp only [Rod,sub_zero,sub_dot] at pu
    simpa [first,dot] using (sub_eq_zero.mp pu)
  have hpv : dot (opposite b s) d.p = j b s * d.p.1 := by
    simp only [Rod,sub_zero,sub_dot] at pv
    simpa [second,dot] using (sub_eq_zero.mp pv)
  have hpx : d.p.1 = 0 := by
    have h : (i b - j b s) * d.p.1 = 0 := by rw [sub_mul,← hpu,← hpv,sub_self]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (basic b s).2.2.2.1)
  have hpy : d.p.2.1 = 0 := by
    have h : g b s * d.p.2.1 = 0 := by simpa [dot,opposite,hpx] using hpu
    exact (mul_eq_zero.mp h).resolve_left (g_ne b s)
  have hp : d.p = 0 := by ext <;> simp [hpx,hpy,hg]
  rw [hp] at pw pt
  exact ⟨hu,hv,lat_rigid (Or.inl rfl) aw hw1 pw,lat_rigid (Or.inr rfl) atp ht1 pt,hp⟩

theorem raw_rigid (M : Flex (raw b s m n) d) : ∃ a : V, d = rotate a (raw b s m n) := by
  let a : V := ((d.p.2.2 - (d.u.2.2/i b)*f b s)/g b s,-(d.u.2.2/i b),d.u.2.1/i b)
  have hi := (basic b s).2.1
  have hg := g_ne b s
  have hux : d.u.1 = 0 := first_x (b:=b) M.au
  have hu : (diff d (rotate a (raw b s m n))).u = 0 := by
    ext <;> simp [a,diff,rotate,raw,cross,first,hux,div_mul_cancel₀ _ hi]
  have hp : (diff d (rotate a (raw b s m n))).p.2.2 = 0 := by
    simp only [a,diff,rotate,raw,cross,opposite,Prod.snd_sub,div_mul_cancel₀ _ hg]
    ring
  obtain ⟨u0,v0,w0,t0,p0⟩ := in_slice (M.subtract a) hu hp
  refine ⟨a,?_⟩
  cases d
  simp only [diff,sub_eq_zero] at u0 v0 w0 t0 p0
  rw [u0,v0,w0,t0,p0]

theorem rigid (M : Flex (frame b s m n) d) : ∃ a : V, d = rotate a (frame b s m n) := by
  cases b
  · have hh : Flex (raw false s m n) d.flip := by
      have flipRod : ∀ {p q P Q : V}, Rod p q P Q → Rod q p Q P := by
        intro p q P Q hh
        simp only [Rod,sub_dot,dot_sub] at hh ⊢
        linarith
      exact ⟨M.aw,M.atp,M.au,M.av,flipRod M.uw,flipRod M.vw,
        flipRod M.ut,flipRod M.vt,M.pw,M.pt,M.pu,M.pv⟩
    obtain ⟨a,ha⟩ := raw_rigid hh
    exact ⟨a,congrArg Frame.flip ha⟩
  · exact raw_rigid M

end Split3.Oct
