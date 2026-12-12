import checkpoints.direct_capstone.DirectCH.TransportCuts

/-! # Two-sided expansion and reciprocal prices -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {α : Type*} {X : Finset α} {a b h g : α → ℝ}
    {R : α → α → Prop} {s d : ℝ}

private lemma root_pair {x y : ℝ} (yn : 0 ≤ y) (xy : 1 ≤ x * y) : 2 * s ≤ x + s ^ 2 * y := by
  have xp := pos_of_mul_pos_left (zero_lt_one.trans_le xy) yn
  apply le_of_mul_le_mul_left _ xp
  linarith only [sq_nonneg (x - s), mul_le_mul_of_nonneg_left xy (sq_nonneg s)]

private lemma one_direction (cover : Covers R X X a b (s ^ 2))
    (bn : ∀ i, 0 ≤ b i)
    (hn : ∀ i, 0 ≤ h i) (gn : ∀ i, 0 ≤ g i)
    (recip : ∀ i ∈ X, ∀ j ∈ X, R i j → 1 ≤ h i * g j) (cp : (1 + s ^ 2) * d ≤ 2 * s) :
    (∑ i ∈ X, a i * max 0 (d - h i)) ≤ ∑ j ∈ X, b j * max 0 (g j - d) := by
  classical
  let F (i : α) := max 0 (d - h i)
  let G (j : α) := max 0 (g j - d)
  have step (i) (ix : i ∈ X) (j) (jx : j ∈ X) (r : R i j) :
      F i ≤ s ^ 2 * G j := by
    refine max_le (mul_nonneg (sq_nonneg s) (le_max_left _ _)) ?_
    have eq := root_pair (s := s) (gn j) (recip i ix j jx r)
    have ge : g j - d ≤ G j := le_max_right _ _
    linarith only [eq, cp, mul_le_mul_of_nonneg_left ge (sq_nonneg s)]
  by_cases z : s = 0
  · subst s
    have p : d ≤ 0 := by simpa using cp
    have fl (i : α) : max 0 (d - h i) = 0 := max_eq_left (sub_nonpos.mpr (p.trans (hn i)))
    simp_rw [fl, mul_zero, sum_const_zero]
    exact sum_nonneg fun i _ => mul_nonneg (bn i) (le_max_left _ _)
  have a1 := cover.compare (f := F) (g := fun j => s ^ 2 * G j) bn
    (fun _ _ => le_max_left _ _) (fun _ => mul_nonneg (sq_nonneg _) (le_max_left _ _)) step
  have eq (j : α) : b j * (s ^ 2 * G j) = s ^ 2 * (b j * G j) := by ring
  simp_rw [eq, ← mul_sum] at a1
  exact le_of_mul_le_mul_left a1 (sq_pos_of_ne_zero z)

/-- An expansion factor s² on both sides pays the fraction 2s/(1+s²)
of the two requested masses. -/
theorem cover_bound (forward : Covers R X X a b (s ^ 2))
    (back : Covers (flip R) X X b a (s ^ 2))
    (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i)
    (hn : ∀ i, 0 ≤ h i) (gn : ∀ i, 0 ≤ g i)
    (recip : ∀ i ∈ X, ∀ j ∈ X, R i j → 1 ≤ h i * g j) (cp : (1 + s ^ 2) * d ≤ 2 * s) :
    d * ((∑ i ∈ X, a i) + ∑ i ∈ X, b i) ≤
      (∑ i ∈ X, a i * h i) + ∑ i ∈ X, b i * g i := by
  have p := one_direction forward bn hn gn recip cp
  have r := one_direction back an gn hn
    (fun i ix j jx e => by rw [mul_comm]; exact recip j jx i ix e) cp
  have eq (a h : α → ℝ) : (∑ i ∈ X, a i * max 0 (d - h i)) -
      (∑ i ∈ X, a i * max 0 (h i - d)) = d * (∑ i ∈ X, a i) - ∑ i ∈ X, a i * h i := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rcases le_total d (h i) with e | e
    · rw [max_eq_left (sub_nonpos.mpr e), max_eq_right (sub_nonneg.mpr e)]
      ring
    rw [max_eq_right (sub_nonneg.mpr e), max_eq_left (sub_nonpos.mpr e)]
    ring
  linarith only [p, r, eq a h, eq b g]

end
end LeanCH.DirectCapstone.SquareRate
