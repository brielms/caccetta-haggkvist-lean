import checkpoints.direct_capstone.DirectCH.SquarePlan

/-! # Pricing the arcs by the two shifted inverse sums

The common mass costs two units. The squared distance between the
two vectors is an additional charge, with coefficient (q-2)/q.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j k l : V}
    {S R E F : Finset (V × V)} {u v a b : V → ℝ}

open UnitLoads
variable {q : ℕ} {f : ℕ → V × V → V × V → ℝ}

/-- The forward equalizer of the shifted game, without normalization. -/
def weights (D : V → V → Prop) [DecidableRel D] (q : ℕ) (i : V) :=
  ∑ j, shiftInverse D q i j

theorem weights_positive [Nonempty V] (P : ShiftFirst D q) (i : V) :
    0 < weights D q i := by
  have h := P.reverse.column_pos i
  rw [shiftInverse_reverse] at h
  exact h

theorem weights_total (D : V → V → Prop) [DecidableRel D] (q : ℕ) :
    (∑ i, weights (revAdj D) q i) = ∑ i, weights D q i := by
  unfold weights
  rw [shiftInverse_reverse]
  exact sum_comm (f := fun i j => shiftInverse D q j i)

lemma cross_arrows (D : V → V → Prop) [DecidableRel D] (u v : V → ℝ) :
    crossMass u v (arrows D) = ∑ i, u i * ∑ j ∈ outN D i, v j := by
  have row (i) : rowSet (arrows D) i = outN D i := by
    ext j
    simp [row_mem, mem_outN]
  rw [crossMass, split_rows]
  simp only [row, ← mul_sum]

private lemma cross_equal [Nonempty V] (P : ShiftFirst D q) (u : V → ℝ) :
    (q : ℝ) * crossMass u (weights D q) (arrows D) =
      (∑ i, u i) * ((∑ i, weights D q i) + 1) - ∑ i, u i * weights D q i := by
  rw [cross_arrows, sum_mul, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have eq : weights D q i + (q : ℝ) * (∑ j ∈ outN D i, weights D q j) -
      (∑ j, weights D q j) = 1 := P.row_sum i
  linarith only [congrArg (fun x => u i * x) eq]

private lemma gap_equal [Nonempty V] (P : ShiftFirst D q) :
    (q : ℝ) * pairMass (weights D q) (gaps D) =
      (q - 2 : ℝ) * distinctMass (weights D q) - 2 * (∑ i, weights D q i) := by
  have free : IsQFree D 3 := fun k hk le => P.free k hk (le.trans P.hq)
  have h := cross_equal P (weights D q)
  rw [show crossMass (weights D q) (weights D q) (arrows D) =
    pairMass (weights D q) (arrows D) from rfl] at h
  rw [gap_mass free, distinctMass]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  linarith only [h]

omit [DecidableEq V] in
private lemma expand_distinct (w : V → ℝ) :
    distinctMass w = (∑ i, w i) * (∑ i, w i) - ∑ i, w i * w i := by
  rw [distinctMass]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]

theorem inverse_identity [Nonempty V] (P : ShiftFirst D q) :
    let p := weights (revAdj D) q
    let w := weights D q
    (q : ℝ) * (2 * (q - 2 : ℝ) * crossMass p w (arrows D) -
      (pairMass p (gaps D) + pairMass w (gaps D))) =
        2 * q * (∑ i, w i) + (q - 2 : ℝ) * ∑ i, (p i - w i) ^ 2 := by
  dsimp only
  have a := gap_equal P
  have c := gap_equal P.reverse
  have k := cross_equal P (weights (revAdj D) q)
  have g : gaps (revAdj D) = gaps D := by ext ⟨i, j⟩; simp [revAdj, and_comm]
  rw [g, expand_distinct, weights_total] at c
  rw [expand_distinct] at a
  rw [weights_total] at k
  simp only [sub_sq]
  simp only [sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
  linarith only [a, c, congrArg (fun x : ℝ => 2 * ((q : ℝ) - 2) * x) k]

theorem inverse_errors [Nonempty V] (P : ShiftFirst D q) (route : Plan D q f) :
    let p := weights (revAdj D) q
    let w := weights D q
    2 * q * (∑ i, w i) + (q - 2 : ℝ) * (∑ i, (p i - w i) ^ 2) ≤
      (q : ℝ) * errors D q f p w := by
  dsimp only
  have h := route.bound P.free (weights_positive P.reverse) (weights_positive P)
  rw [Nat.cast_sub (show 2 ≤ q from le_trans (by decide : 2 ≤ 3) P.hq), Nat.cast_ofNat] at h
  rw [← inverse_identity P]
  exact mul_le_mul_of_nonneg_left (by linarith only [h]) (Nat.cast_nonneg q)

end
end LeanCH.DirectCapstone.SquareRate
