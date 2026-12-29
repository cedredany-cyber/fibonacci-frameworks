module

public import Measurement

@[expose] public section

noncomputable section
namespace FibLift.Data
open Filter Set Finset
open scoped Topology ContDiff
variable {K I J B C P N : Type} [Fintype K] [Fintype I] [Fintype B] [Fintype C]
variable (G : Data K I J B C)

def Regular (x : I → V K) :=
  ∀ v : I → V K, G.Framed v →
   (∀ i j, G.E i j → dp (x i - x j) (v i - v j) = 0) → v = 0

def Base (x : I → V K) :=
  G.Framed x ∧ (∀ i j, G.E i j → len (x i) (x j) = G.s i j) ∧ G.Regular x

def Square := Fintype.card I * Fintype.card K = Fintype.card B + Fintype.card C

theorem simple_start (sq : Square (K:=K) (I:=I) (B:=B) (C:=C))
    (x : I → V K) (h : G.Base x) : FibReal.Simple G.F 0 x := by
  refine ⟨?_,G.smooth _,?_⟩
  · funext b
    cases b with
    | inr c => exact h.1 c
    | inl b =>
      have he : G.E (G.src b) (G.dst b) := ⟨b,Or.inl ⟨rfl,rfl⟩⟩
      simp [F,resid,den,h.2.1 _ _ he]
  · let D := fderiv ℝ (fun y => G.F (0,y)) x
    have hD (v : I → V K) (hz : D v = 0) : v = 0 := by
      have hh := (G.derivative x v 0).symm.trans hz
      have hp : G.Framed v := fun c => congrFun hh (.inr c)
      have hd (b : B) : dp (x (G.src b) - x (G.dst b)) (v (G.src b) - v (G.dst b)) = 0 := by
        have h0 := congrFun hh (.inl b)
        simpa [raw] using h0
      apply h.2.2 v hp
      intro i j e
      obtain ⟨b, he|he⟩ := e
      · rw [←he.1,←he.2]; exact hd b
      · rw [←he.2,←he.1]
        have hq := hd b
        rw [dp_sub,sub_dp,sub_dp] at hq ⊢
        linear_combination hq
    have hi : Function.Injective D.toLinearMap :=
      LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hD)
    have hdim : Module.finrank ℝ (I → V K) = Module.finrank ℝ (B ⊕ C → ℝ) := by
      unfold V
      rw [Module.finrank_pi_fintype, Module.finrank_pi, Module.finrank_pi, Fintype.card_sum]
      simpa [Square] using sq
    have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
    exact ⟨(LinearEquiv.ofBijective D.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv, rfl⟩

theorem simple_pin {x : I → V K} {t : ℝ} (h : FibReal.Simple G.F t x) :
    G.Framed x ∧ (∀ i j, G.E i j → bar t (x i) (x j) (G.s i j)) ∧ Pinned G.E G.a x G.s t := by
  refine ⟨fun c => congrFun h.1 (.inr c), ?_, ?_⟩
  · have hb (b : B) : bar t (x (G.src b)) (x (G.dst b)) (G.s (G.src b) (G.dst b)) :=
      sub_eq_zero.mp (congrFun h.1 (.inl b))
    intro i j e
    obtain ⟨b, he|he⟩ := e
    · rw [←he.1,←he.2]; exact hb b
    · rw [←he.2,←he.1,G.sym (G.dst b)]
      have hh := hb b
      unfold bar len at hh ⊢
      rw [dp_sub,sub_dp,sub_dp] at hh ⊢
      linear_combination hh
  · intro v hz hv i
    have he : G.raw x v t = 0 := by
      funext b
      cases b with
      | inr c => simp [raw,hz]
      | inl b =>
        have e : G.E (G.src b) (G.dst b) := ⟨b,Or.inl ⟨rfl,rfl⟩⟩
        have hq := hv _ _ e
        unfold jac at hq
        simp [raw,hq]
    have hn : v = 0 := h.2.2.injective ((G.derivative x v t).trans
       (he.trans (map_zero _).symm))
    exact congrFun hn i

variable [Fintype P] [DecidableEq P]
def Lifted (t L : ℝ) (x : I → V K) (P : Type) [Fintype P] [DecidableEq P] : Prop :=
  let Y := (pos t L x : I ⊕ P → A K P)
  Rigid (join G.E) Y ∧ Function.Injective Y ∧ (∀ i, Y i ≠ 0) ∧
   (∀ i j, G.E i j → dist2 (Y (.inl i)) (Y (.inl j)) = G.s i j) ∧
   (∀ i, ap (Y (.inl i)) (Y (.inl i)) = L^2) ∧
   (∀ i j, dist2 (Y (.inl i)) (Y (.inr j)) = L^2+1)

variable [Fintype J] [DecidableEq J] [Finite N]
theorem transfer (sq : Square (K:=K) (I:=I) (B:=B) (C:=C))
    (clique : ∀ i j, i ≠ j → G.E (G.a i) (G.a j))
    (x : N → I → V K) (hx : Function.Injective x) (hb : ∀ n, G.Base (x n))
    (hi : ∀ n, Function.Injective (x n))
    (U : Set (I → V K)) (ho : IsOpen U) (hu : ∀ n, x n ∈ U)
    (fr : ∀ y ∈ U, G.Framed y → ∃ f o, Recip (y ∘ G.a) f o) :
    ∃ b : N → ℝ → I → V K, (∀ n, b n 0 = x n) ∧ (∀ n, ContDiffAt ℝ 1 (b n) 0) ∧
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ L, Sphere t L →
      ∀ (P : Type) [Fintype P] [DecidableEq P],
      Function.Injective (fun n => (pos t L (b n t) : I ⊕ P → A K P)) ∧
      ∀ n, G.Framed (b n t) ∧ b n t ∈ U ∧ G.Lifted t L (b n t) P := by
  obtain ⟨b,hb0,hc,he⟩ := FibReal.simultaneous ho hx
    (fun n => G.simple_start sq _ (hb n)) hu
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), ∀ n, Function.Injective (b n t) := by
    refine eventually_all.mpr fun n => ?_
    have h0 : Function.Injective (fun i => b n 0 i) := by simpa [hb0] using hi n
    exact FibReal.separate (b:=fun i t => b n t i) h0 (fun i =>
       (continuous_apply i).continuousAt.comp (hc n).continuousAt)
  refine ⟨b,hb0,hc,?_⟩
  filter_upwards [hh,he] with t hin hs
  intro L H P _ _
  constructor
  · intro n m hm
    apply hs.1
    funext i
    exact injective H (P:=P) (congrFun hm (.inl i))
  · intro n
    obtain ⟨hf,hr,hpin⟩ := G.simple_pin (hs.2 n).1
    obtain ⟨f,o,hf'⟩ := fr _ (hs.2 n).2 hf
    exact ⟨hf,(hs.2 n).2, uniform_lift H G.E G.a _ G.s clique (hin n) hr hpin f o hf'⟩
end FibLift.Data
