module

public import Init

@[expose] public section

/-!
Le pivot de l'octaèdre. Noyau arithmétique.

Le paramètre k compte les extensions, donc n = k + 6.
On étudie les récurrences données. Les interprétations géométriques de
R et L et le dénombrement des affectations d'arêtes sont extérieurs au fichier.
-/

namespace Pivot

/-- F(0) = 0, F(1) = 1 et F(k+2) = F(k+1) + F(k). -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => fib (k + 1) + fib k

/-- Le couple (M, P) après k extensions. -/
def MP : Nat → Nat × Nat
  | 0 => (2, 1)
  | k + 1 => ((MP k).1 + (MP k).2, (MP k).1)

/-- Le couple (R, L) après k extensions. -/
def RL : Nat → Nat × Nat
  | 0 => (16, 8)
  | k + 1 => (2 * (RL k).1 + 2 * (RL k).2, 2 * (RL k).1)

/-- Forme fermée du premier couple. -/
theorem mp_fib (k : Nat) :
    MP k = (fib (k + 3), fib (k + 2)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [MP, ih]
    rfl

/-- Une preuve directe de l'associativité, par récurrence sur le dernier facteur. -/
private theorem assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ (a * b), Nat.mul_succ b, Nat.mul_add a, ih]

/-- La multiplication par la puissance de deux relie les deux couples. -/
theorem rl_mp (k : Nat) :
    RL k = (2 ^ (k + 3) * (MP k).1, 2 ^ (k + 3) * (MP k).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [RL, ih, MP]
    change (2 * (2 ^ (k + 3) * (MP k).1) + 2 * (2 ^ (k + 3) * (MP k).2),
            2 * (2 ^ (k + 3) * (MP k).1)) =
           (2 ^ (k + 3).succ * ((MP k).1 + (MP k).2),
            2 ^ (k + 3).succ * (MP k).1)
    rw [Nat.pow_succ 2 (k + 3), Nat.mul_comm (2 ^ (k + 3)) 2,
        Nat.mul_add (2 * 2 ^ (k + 3)), assoc, assoc]

/-- Décomposition élémentaire pour garder une preuve sans axiome. -/
private theorem offset {n : Nat} (h : 6 ≤ n) : ∃ k : Nat, n = k + 6 := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, (congrArg Nat.succ hk).trans (Nat.succ_add k 6).symm⟩

/-- Énoncé indexé par le nombre de sommets, y compris les secondes composantes. -/
theorem formule (n : Nat) (h : 6 ≤ n) :
    MP (n - 6) = (fib (n - 3), fib (n - 4)) ∧
    RL (n - 6) = (2 ^ (n - 3) * fib (n - 3), 2 ^ (n - 3) * fib (n - 4)) := by
  obtain ⟨k, hk⟩ := offset h
  rw [hk]
  constructor
  · exact mp_fib k
  · exact (rl_mp k).trans (congrArg
      (fun p : Nat × Nat => (2 ^ (k + 3) * p.1, 2 ^ (k + 3) * p.2)) (mp_fib k))

/-- Égalité du premier terme de RL et du premier terme pondéré de MP. -/
theorem egalite (n : Nat) (h : 6 ≤ n) :
    (RL (n - 6)).1 = 2 ^ (n - 3) * (MP (n - 6)).1 ∧
    (RL (n - 6)).1 = 2 ^ (n - 3) * fib (n - 3) := by
  obtain ⟨hm, hr⟩ := formule n h
  rw [hm, hr]
  exact ⟨rfl, rfl⟩

/-- Application conditionnelle à des fonctions de comptage quelconques.
    Il reste à établir pour elles la valeur initiale et la règle de passage. -/
theorem application (R L : Nat → Nat)
    (base : (R 6, L 6) = (16, 8))
    (passage : ∀ i : Nat, 6 ≤ i →
      (R (i + 1), L (i + 1)) = (2 * R i + 2 * L i, 2 * R i))
    (n : Nat) (h : 6 ≤ n) :
    (R n, L n) = (2 ^ (n - 3) * fib (n - 3), 2 ^ (n - 3) * fib (n - 4)) := by
  have calcul (j : Nat) : (R (j + 6), L (j + 6)) = RL j := by
    induction j with
    | zero => exact base
    | succ j ih =>
      rw [Nat.succ_add j 6, passage _ (Nat.le_add_left 6 j), RL, ← ih]
  have aux : (R n, L n) = RL (n - 6) := by
    obtain ⟨k, hk⟩ := offset h
    rw [hk]
    exact calcul k
  exact aux.trans (formule n h).2

/- Variante qui distingue explicitement les deux choix au pivot.
Les règles de mise à jour des quatre déficits sont données par définition. -/

inductive Lettre where
  | D | E

structure Deficits where
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def resume (s : Deficits) : Nat × Nat :=
  (s.b + s.c + s.d + s.e, s.b + s.c)

def pas (s : Deficits) : Lettre → Deficits
  | .D => ⟨s.b + s.c + s.e, s.d, s.b, s.c⟩
  | .E => ⟨s.b + s.c + s.d, s.e, s.b, s.c⟩

theorem un_pas (s : Deficits) (x : Lettre) :
    resume (pas s x) = ((resume s).1 + (resume s).2, (resume s).1) := by
  cases x with
  | D =>
    change (s.b + s.c + s.e + s.d + s.b + s.c, s.b + s.c + s.e + s.d) =
           (s.b + s.c + s.d + s.e + (s.b + s.c), s.b + s.c + s.d + s.e)
    rw [Nat.add_right_comm (s.b + s.c) s.e s.d, Nat.add_assoc _ s.b s.c]
  | E =>
    change (s.b + s.c + s.d + s.e + s.b + s.c, s.b + s.c + s.d + s.e) =
           (s.b + s.c + s.d + s.e + (s.b + s.c), s.b + s.c + s.d + s.e)
    rw [Nat.add_assoc _ s.b s.c]

/-- Le mot est lu de gauche à droite. -/
theorem continuation (w : List Lettre) (k : Nat) (s : Deficits)
    (hs : resume s = MP k) :
    resume (w.foldl pas s) = MP (k + w.length) := by
  induction w generalizing k s with
  | nil => exact hs
  | cons x w ih =>
    have hstep : resume (pas s x) = MP (k + 1) := by
      rw [un_pas, hs, MP]
    have hnext := ih (k + 1) (pas s x) hstep
    rw [Nat.succ_add] at hnext
    exact hnext

/-- Le coefficient pondéré est identique pour tout mot et tout état
    initial dont le résumé est (2, 1). -/
theorem tout_mot (w : List Lettre) (s : Deficits) (hs : resume s = (2, 1)) :
    2 ^ (w.length + 3) * (resume (w.foldl pas s)).1 = (RL w.length).1 ∧
    (RL w.length).1 = 2 ^ (w.length + 3) * fib (w.length + 3) := by
  have hw := continuation w 0 s hs
  rw [Nat.zero_add] at hw
  rw [hw, rl_mp, mp_fib]
  exact ⟨rfl, rfl⟩

/-- Cinq termes pour n = 8 à 12, vérifiés par réduction dans le noyau. -/
theorem cinq_termes :
    [(RL 2).1, (RL 3).1, (RL 4).1, (RL 5).1, (RL 6).1] =
    [160, 512, 1664, 5376, 17408] := by
  rfl



end Pivot
