import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange

/-! Normalize the three-secant through 1 and 18 by the symmetries of the heavy-row supports. -/
-- Credit: @gearashi

open Finset
namespace Erdos723SecondSecant

private def D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
    [0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset

private def E (q : Fin 92) := (([[4,5]] ++ (List.finRange 6).flatMap fun a =>
    List.replicate (if 4 ≤ a.val then 5 else 6) [a])[q.val]!).toFinset

private def g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!

private def third (k : Fin 6) : Fin 19 := ⟨11+k.val, by omega⟩

private def alphaMap (k : Fin 6) (x : Fin 6) : Fin 6 :=
  match k.val with
  | 2 => match x.val with
    | 1 => 2
    | 2 => 1
    | _ => x
  | 3 => match x.val with
    | 1 => 2
    | 2 => 1
    | _ => x
  | 4 => match x.val with
    | 1 => 3
    | 3 => 1
    | _ => x
  | 5 => match x.val with
    | 1 => 3
    | 3 => 1
    | _ => x
  | _ => x

private theorem alphaInv : ∀ (k : Fin 6) (x : Fin 6), alphaMap k (alphaMap k x) = x := by decide +kernel

private def alpha (k : Fin 6) : Equiv.Perm (Fin 6) where
  toFun := alphaMap k
  invFun := alphaMap k
  left_inv := alphaInv k
  right_inv := alphaInv k

private def piMap (k : Fin 6) (x : Fin 19) : Fin 19 :=
  match k.val with
  | 1 => match x.val with
    | 11 => 12
    | 12 => 11
    | _ => x
  | 2 => match x.val with
    | 3 => 5
    | 4 => 6
    | 5 => 3
    | 6 => 4
    | 11 => 13
    | 12 => 14
    | 13 => 11
    | 14 => 12
    | _ => x
  | 3 => match x.val with
    | 3 => 5
    | 4 => 6
    | 5 => 3
    | 6 => 4
    | 11 => 14
    | 12 => 13
    | 13 => 12
    | 14 => 11
    | _ => x
  | 4 => match x.val with
    | 3 => 7
    | 4 => 8
    | 7 => 3
    | 8 => 4
    | 11 => 15
    | 12 => 16
    | 15 => 11
    | 16 => 12
    | _ => x
  | 5 => match x.val with
    | 3 => 7
    | 4 => 8
    | 7 => 3
    | 8 => 4
    | 11 => 16
    | 12 => 15
    | 15 => 12
    | 16 => 11
    | _ => x
  | _ => x

private theorem piInv : ∀ (k : Fin 6) (x : Fin 19), piMap k (piMap k x) = x := by decide +kernel

private def pi (k : Fin 6) : Equiv.Perm (Fin 19) where
  toFun := piMap k
  invFun := piMap k
  left_inv := piInv k
  right_inv := piInv k

private def epsMap (k : Fin 6) (x : Fin 92) : Fin 92 :=
  match k.val with
  | 2 => match x.val with
    | 7 => 13
    | 8 => 14
    | 9 => 15
    | 10 => 16
    | 11 => 17
    | 12 => 18
    | 13 => 7
    | 14 => 8
    | 15 => 9
    | 16 => 10
    | 17 => 11
    | 18 => 12
    | _ => x
  | 3 => match x.val with
    | 7 => 13
    | 8 => 14
    | 9 => 15
    | 10 => 16
    | 11 => 17
    | 12 => 18
    | 13 => 7
    | 14 => 8
    | 15 => 9
    | 16 => 10
    | 17 => 11
    | 18 => 12
    | _ => x
  | 4 => match x.val with
    | 7 => 19
    | 8 => 20
    | 9 => 21
    | 10 => 22
    | 11 => 23
    | 12 => 24
    | 19 => 7
    | 20 => 8
    | 21 => 9
    | 22 => 10
    | 23 => 11
    | 24 => 12
    | _ => x
  | 5 => match x.val with
    | 7 => 19
    | 8 => 20
    | 9 => 21
    | 10 => 22
    | 11 => 23
    | 12 => 24
    | 19 => 7
    | 20 => 8
    | 21 => 9
    | 22 => 10
    | 23 => 11
    | 24 => 12
    | _ => x
  | _ => x

private theorem epsInv : ∀ (k : Fin 6) (x : Fin 92), epsMap k (epsMap k x) = x := by decide +kernel

private def eps (k : Fin 6) : Equiv.Perm (Fin 92) where
  toFun := epsMap k
  invFun := epsMap k
  left_inv := epsInv k
  right_inv := epsInv k

private def rhoMap (k : Fin 6) (x : Fin 68) : Fin 68 :=
  match k.val with
  | 1 => match x.val with
    | 44 => 47
    | 45 => 48
    | 46 => 49
    | 47 => 44
    | 48 => 45
    | 49 => 46
    | _ => x
  | 2 => match x.val with
    | 14 => 22
    | 15 => 23
    | 16 => 24
    | 17 => 25
    | 18 => 26
    | 19 => 27
    | 20 => 28
    | 21 => 29
    | 22 => 14
    | 23 => 15
    | 24 => 16
    | 25 => 17
    | 26 => 18
    | 27 => 19
    | 28 => 20
    | 29 => 21
    | 44 => 50
    | 45 => 51
    | 46 => 52
    | 47 => 53
    | 48 => 54
    | 49 => 55
    | 50 => 44
    | 51 => 45
    | 52 => 46
    | 53 => 47
    | 54 => 48
    | 55 => 49
    | _ => x
  | 3 => match x.val with
    | 14 => 22
    | 15 => 23
    | 16 => 24
    | 17 => 25
    | 18 => 26
    | 19 => 27
    | 20 => 28
    | 21 => 29
    | 22 => 14
    | 23 => 15
    | 24 => 16
    | 25 => 17
    | 26 => 18
    | 27 => 19
    | 28 => 20
    | 29 => 21
    | 44 => 53
    | 45 => 54
    | 46 => 55
    | 47 => 50
    | 48 => 51
    | 49 => 52
    | 50 => 47
    | 51 => 48
    | 52 => 49
    | 53 => 44
    | 54 => 45
    | 55 => 46
    | _ => x
  | 4 => match x.val with
    | 14 => 30
    | 15 => 31
    | 16 => 32
    | 17 => 33
    | 18 => 34
    | 19 => 35
    | 20 => 36
    | 21 => 37
    | 30 => 14
    | 31 => 15
    | 32 => 16
    | 33 => 17
    | 34 => 18
    | 35 => 19
    | 36 => 20
    | 37 => 21
    | 44 => 56
    | 45 => 57
    | 46 => 58
    | 47 => 59
    | 48 => 60
    | 49 => 61
    | 56 => 44
    | 57 => 45
    | 58 => 46
    | 59 => 47
    | 60 => 48
    | 61 => 49
    | _ => x
  | 5 => match x.val with
    | 14 => 30
    | 15 => 31
    | 16 => 32
    | 17 => 33
    | 18 => 34
    | 19 => 35
    | 20 => 36
    | 21 => 37
    | 30 => 14
    | 31 => 15
    | 32 => 16
    | 33 => 17
    | 34 => 18
    | 35 => 19
    | 36 => 20
    | 37 => 21
    | 44 => 59
    | 45 => 60
    | 46 => 61
    | 47 => 56
    | 48 => 57
    | 49 => 58
    | 56 => 47
    | 57 => 48
    | 58 => 49
    | 59 => 44
    | 60 => 45
    | 61 => 46
    | _ => x
  | _ => x

private theorem rhoInv : ∀ (k : Fin 6) (x : Fin 68), rhoMap k (rhoMap k x) = x := by decide +kernel

private def rho (k : Fin 6) : Equiv.Perm (Fin 68) where
  toFun := rhoMap k
  invFun := rhoMap k
  left_inv := rhoInv k
  right_inv := rhoInv k

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private theorem preservesD : ∀ (k : Fin 6) (a : Fin 6) (p : Fin 19),
    alpha k a ∈ D (pi k p) ↔ a ∈ D p := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private theorem preservesE : ∀ (k : Fin 6) (a : Fin 6) (q : Fin 92),
    alpha k a ∈ E (eps k q) ↔ a ∈ E q := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private theorem preservesG : ∀ (k : Fin 6) (c : Fin 68), g (rho k c) = pi k (g c) := by decide +kernel

private theorem window : ∀ (k : Fin 6) (q : Fin 92),
    (35 ≤ (eps k q).val ∧ (eps k q).val < 43) ↔ (35 ≤ q.val ∧ q.val < 43) := by decide +kernel

private theorem firstPattern : ∀ (k : Fin 6) (p : Fin 19),
    (pi k p = 0 ∨ pi k p = 17 ∨ pi k p = 18) ↔ (p = 0 ∨ p = 17 ∨ p = 18) := by decide +kernel

private theorem secondPattern : ∀ (k : Fin 6) (p : Fin 19),
    (pi k p = 1 ∨ pi k p = 18 ∨ pi k p = third k) ↔ (p = 1 ∨ p = 11 ∨ p = 18) := by decide +kernel

private theorem thirdChoice : ∀ p : Fin 19, Disjoint (D 1) (D p) → Disjoint (D 18) (D p) →
    ∃ k : Fin 6, p = third k := by decide +kernel

end Erdos723SecondSecant

open Erdos723SecondSecant

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1
  dsimp only
  intro M rowPairs colPairs three one supD first
  change ∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p at supD
  have heavy (a : Fin 6) (p : Fin 19) : a ∈ D p ↔ M (.inl a) (.inl p) = true := by
    rw [← supD]
    simp
  obtain ⟨l, ⟨h1,h18⟩, _⟩ := colPairs (.inl 1) (.inl 18) (by decide)
  have ex : ∃ b : Fin 37, M (.inr (.inl b)) (.inl 1) = true ∧ M (.inr (.inl b)) (.inl 18) = true := by
    rcases l with a | (b | c)
    · have hd : Disjoint (D 1) (D 18) := by decide
      exact False.elim (disjoint_left.mp hd ((heavy a 1).mpr h1) ((heavy a 18).mpr h18))
    · exact ⟨b,h1,h18⟩
    · have sub : ({1,18} : Finset (Fin 19)) ⊆ (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true) := by
        intro p hp
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl <;> simp [*]
      have hle := card_le_card sub
      rw [one c, show ({1,18} : Finset (Fin 19)).card = 2 by decide] at hle
      omega
  obtain ⟨b,h1,h18⟩ := ex
  have hb : b ≠ 0 := by
    rintro rfl
    rw [first] at h1
    contradiction
  let T := univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true
  have ht (p : Fin 19) : p ∈ T ↔ M (.inr (.inl b)) (.inl p) = true := by simp [T]
  have hcard : T.card = 3 := three b
  have hdis (p q : Fin 19) (hp : p ∈ T) (hq : q ∈ T) (hne : p ≠ q) : Disjoint (D p) (D q) := by
    refine disjoint_left.mpr (fun a hap haq => ?_)
    obtain ⟨v, _, uniq⟩ := rowPairs (.inl a) (.inr (.inl b)) (by simp)
    have eqp := uniq (.inl p) ⟨(heavy a p).mp hap, (ht p).mp hp⟩
    have eqq := uniq (.inl q) ⟨(heavy a q).mp haq, (ht q).mp hq⟩
    exact hne (Sum.inl.inj (eqp.trans eqq.symm))
  have hex : ∃ r ∈ T, r ≠ 1 ∧ r ≠ 18 := by
    by_contra! hn
    have sub : T ⊆ ({1,18} : Finset (Fin 19)) := by
      intro r hr
      by_cases hr1 : r = 1
      · simp [hr1]
      · simp [hn r hr hr1]
    have hle := card_le_card sub
    rw [hcard, show ({1,18} : Finset (Fin 19)).card = 2 by decide] at hle
    omega
  obtain ⟨r,hr,hr1,hr18⟩ := hex
  obtain ⟨k,hrk⟩ := thirdChoice r (hdis 1 r ((ht 1).mpr h1) hr hr1.symm) (hdis 18 r ((ht 18).mpr h18) hr hr18.symm)
  have sub : ({1,18,r} : Finset (Fin 19)) ⊆ T := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (ht _).mpr h1
    · exact (ht _).mpr h18
    · exact hr
  have eqT : ({1,18,r} : Finset (Fin 19)) = T := by
    apply eq_of_subset_of_card_le sub
    rw [hcard]
    simp [hr1.symm, hr18.symm, show (1 : Fin 19) ≠ 18 by decide]
  refine ⟨alpha k, Equiv.swap 1 b, rho k, pi k, eps k, preservesD k, preservesE k, preservesG k, ?_, firstPattern k, window k, ?_⟩
  · exact Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hb)
  · intro p
    rw [Equiv.swap_apply_left]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, ← ht, ← eqT]
    simp only [mem_insert, mem_singleton, hrk]
    exact secondPattern k p
