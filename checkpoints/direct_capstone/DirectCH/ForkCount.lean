import checkpoints.direct_capstone.DirectCH.ForkIdentity

/-! # An exact degree formula for the difference of the two triple counts -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Forks
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

private lemma pair {x y : V} (xy : y ≠ x) :
    (∑ z, if z ≠ x ∧ z ≠ y then 1 else 0) = Fintype.card V - 2 := by
  rw [← card_filter]
  have e : univ.filter (fun z => z ≠ x ∧ z ≠ y) = univ \ ({x,y} : Finset V) := by
    ext; simp [not_or]
  rw [e, card_sdiff_of_subset (subset_univ _), card_univ, card_pair xy.symm]

private lemma distinct_sum :
    volume (distinct (V := V)) = Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) := by
  have one (x y : V) : (∑ z, distinct x y z) =
      if y ≠ x then Fintype.card V - 2 else 0 := by
    by_cases e : y ≠ x
    · simpa [distinct, e] using pair e
    simp [distinct, not_ne_iff.mp e]
  simp only [volume, one, ← sum_filter, sum_const, smul_eq_mul]
  have e (x : V) : univ.filter (fun y => y ≠ x) = univ.erase x := by ext; simp
  simp_rw [e, card_erase_of_mem (mem_univ _), card_univ, sum_const, smul_eq_mul, mul_assoc, card_univ]

private lemma sides (hf : IsQFree D 3) :
    volume (side D) = 2 * ArcBalls.size D * (Fintype.card V - 2) := by
  have one (x y : V) : (∑ z, side D x y z) =
      (if D x y then Fintype.card V - 2 else 0) + (if D y x then Fintype.card V - 2 else 0) := by
    have no := isQFree_irrefl (by decide : 1 ≤ 3) hf
    by_cases a : D x y
    · have b := isQFree_asym (by decide) hf a
      have e : y ≠ x := by rintro rfl; exact no _ a
      simpa [side, a, b] using pair e
    by_cases b : D y x
    · have e : y ≠ x := by rintro rfl; exact no _ b
      simpa [side, a, b] using pair e
    simp [side, a, b]
  simp only [volume, one, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, ← sum_mul]
  have e := ArcBalls.count_in D
  unfold ArcBalls.size at e ⊢
  unfold inN outN at e
  unfold outN
  linarith only [congrArg (fun x => x * (Fintype.card V - 2)) e]

private lemma wedges (D : V → V → Prop) [DecidableRel D] :
    volume (wedge D) = ∑ x, ((outN D x).card * ((outN D x).card - 1) +
      2 * (outN D x).card * (inN D x).card) := by
  have a (x y : V) : (∑ z, if D x y ∧ D x z ∧ z ≠ y then 1 else 0) =
      if D x y then (outN D x).card - 1 else 0 := by
    by_cases h : D x y
    · have e : univ.filter (fun z => D x z ∧ z ≠ y) = (outN D x).erase y := by
        ext; simp [mem_outN, and_comm]
      simp only [h, true_and, ↓reduceIte, ← card_filter, e, card_erase_of_mem (mem_outN.mpr h)]
    simp [h]
  have b (x y : V) : (∑ z, if D x y ∧ D z x then 1 else 0) =
      if D x y then (inN D x).card else 0 := by
    by_cases h : D x y <;> simp [h, inN]
  have c (x y : V) : (∑ z, if D x z ∧ D y x then 1 else 0) =
      if D y x then (outN D x).card else 0 := by
    by_cases h : D y x <;> simp [h, outN]
  unfold volume
  refine sum_congr rfl fun x _ => ?_
  simp only [wedge, sum_add_distrib, a, b, c, ← sum_filter, sum_const, smul_eq_mul]
  unfold inN outN
  ring

theorem formula (hf : IsQFree D 3) :
    triples D + 6 * ArcBalls.size D * (Fintype.card V - 2) =
    3 * forks D + Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) +
      3 * ∑ x, ((outN D x).card * ((outN D x).card - 1) +
        2 * (outN D x).card * (inN D x).card) := by
  have eq := identity hf
  rw [distinct_sum, sides hf, wedges D] at eq
  linarith only [eq]

theorem regular [Nonempty V] {r : ℕ} (hf : IsQFree D 3) (hr : 0 < r)
    (deg : ∀ x, (outN D x).card = r) (size : Fintype.card V ≤ 3 * r) :
    triples D = 3 * forks D + Fintype.card V * (3 * r - Fintype.card V + 1) *
      (3 * r - Fintype.card V + 2) := by
  have pos : 2 ≤ Fintype.card V := by
    obtain ⟨i⟩ := ‹Nonempty V›
    have a := card_lt_univ_of_notMem (s := outN D i)
      (fun h => isQFree_irrefl (by decide) hf i (mem_outN.mp h))
    have := deg i
    omega
  have m : ArcBalls.size D = Fintype.card V * r := by simp [ArcBalls.size, deg]
  have eq := formula hf
  simp only [deg, sum_add_distrib, ← mul_sum, ArcBalls.count_in, m, sum_const, smul_eq_mul,
    card_univ] at eq
  zify [size, pos, hr, show 1 ≤ Fintype.card V by omega] at eq ⊢
  linarith only [eq]

end
end LeanCH.DirectCapstone.Forks
