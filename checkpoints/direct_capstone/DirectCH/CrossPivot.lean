import checkpoints.direct_capstone.DirectCH.CrossExterior

/-! # Combining both deficits at a single pivot -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

namespace CrossCut
open UnitLoads
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ}
    {w b c a d : V → ℝ} {X Y : Finset (V × V)}
    {S : Finset V} {i : V}

open SeymourCuts

def imbalance (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) :=
  (∑ j ∈ inN D i, w j) - ∑ j ∈ outN D i, w j

omit [DecidableEq V] in
lemma cancellation (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) :
    (∑ i, w i * imbalance D w i) = 0 := by
  simp only [imbalance, mul_sub, sum_sub_distrib, sub_eq_zero, inN, outN, sum_filter, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> simp [mul_comm]

private lemma full_row (i : V) (p : TwoPrices (hasWalk D 1) (arrows D) (band D 3 1) w w b)
    (nn : ∀ j, 0 ≤ w j) :
    (∑ j ∈ outN D i, w j) ≤ (∑ j ∈ holes D i, w j) + b i := by
  apply (p i (outN D i) (fun j h => row_mem.mpr (mem_arrows.mpr (mem_outN.mp h)))).trans
  apply add_le_add_left
  refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => nn j
  intro j h
  obtain ⟨ne, no, back⟩ := mem_gaps.mp (band_mem.mp (mem_targets.mp h).1).1
  exact mem_filter.mpr ⟨mem_univ _, ne.symm, no, back⟩

private lemma back_row (i : V)
    (p : TwoPrices (revAdj (hasWalk D 1)) (flipSet (arrows D)) (band D 3 1) w w c)
    (nn : ∀ j, 0 ≤ w j) :
    (∑ j ∈ inN D i, w j) ≤ (∑ j ∈ holes D i, w j) + c i := by
  apply (p i (inN D i) (fun j h =>
    row_mem.mpr (flip_mem.mpr (mem_arrows.mpr (mem_inN.mp h))))).trans
  apply add_le_add_left
  refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => nn j
  intro j h
  obtain ⟨ne, no, back⟩ := mem_gaps.mp (band_mem.mp (mem_targets.mp h).1).1
  exact mem_filter.mpr ⟨mem_univ _, ne.symm, no, back⟩

/-- The two row tests are evaluated at the same vertex. Taking the
smaller of the two bounds keeps the common imbalance term. -/
theorem pivot_sum (free : IsQFree D 3) (nn : ∀ j, 0 ≤ w j)
    (front : TwoPrices (hasWalk D 1) (arrows D) (band D 3 1) w w b)
    (back : TwoPrices (revAdj (hasWalk D 1)) (flipSet (arrows D)) (band D 3 1) w w c)
    (r : ℝ) (rows : ∀ i, w i + 3 * (∑ j ∈ outN D i, w j) - (∑ j, w j) = r) :
    r * (∑ j, w j) ≤ ∑ i, w i * min (2 * b i - r) (c i) := by
  have bound (i) : 2 * imbalance D w i + r ≤ min (2 * b i - r) (c i) := by
    unfold imbalance
    apply le_min
    · linarith only [full_row i front nn, rows i, mass free w i]
    linarith only [back_row i back nn, rows i, mass free w i]
  have le := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (bound i) (nn i)
  simp_rw [mul_add, mul_left_comm (w _) (2 : ℝ), sum_add_distrib, ← mul_sum, ← sum_mul,
    cancellation, mul_zero, zero_add] at le
  rw [mul_comm]
  exact le

variable [Nonempty V]

theorem exclude_separated (P : ShiftFirst D 3)
    (front : TwoPrices (hasWalk D 1) (arrows D) (band D 3 1) (weights D 3) (weights D 3) b)
    (back : TwoPrices (revAdj (hasWalk D 1)) (flipSet (arrows D)) (band D 3 1)
      (weights D 3) (weights D 3) c)
    (sep : ∀ i, b i ≤ 0 ∨ c i ≤ 0) : False := by
  let w := weights D 3
  have pos : ∀ i, 0 < w i := weights_positive P
  have row (i) : w i + 3 * (∑ j ∈ outN D i, w j) - (∑ j, w j) = 1 := by
    simpa using (show w i + (3 : ℕ) * (∑ j ∈ outN D i, w j) - (∑ j, w j) = 1 from P.row_sum i)
  have small := pivot_sum P.free (fun j => (pos j).le) front back 1 row
  have large : 0 < 1 * ∑ i, w i := mul_pos one_pos (sum_pos (fun i _ => pos i) univ_nonempty)
  apply large.not_ge ∘ small.trans
  apply sum_nonpos
  intro i _
  apply mul_nonpos_of_nonneg_of_nonpos (pos i).le
  rcases sep i with h | h
  · exact (min_le_left _ _).trans (by linarith)
  exact (min_le_right _ _).trans h

/-- There is no need to optimize a cut at a pivot when even one
terminal part of its whole outgoing row is small enough. -/
theorem terminal_gap (P : ShiftFirst D 3) (sat : ShortReturnComplete D 3)
    (ne : S.Nonempty) (sub : S ⊆ outN D i)
    (sink : ∀ x ∈ S, ∀ y ∈ outN D i, D x y → y ∈ S) :
    let w := weights D 3
    w i + 3 * (imbalance D w i + 1) ≤ (∑ j ∈ S, w j) ∧
      (2 ≤ S.card → w i + 3 * (imbalance D w i + 1) < ∑ j ∈ S, w j) := by
  intro w
  have row : w i + 3 * (∑ j ∈ outN D i, w j) - (∑ j, w j) = 1 := by
    simpa using (show w i + (3 : ℕ) * (∑ j ∈ outN D i, w j) - (∑ j, w j) = 1 from P.row_sum i)
  have le : cost (hasWalk D 1) (band D 3 1) w i (outN D i) ≤ ∑ j ∈ holes D i, w j := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => (weights_positive P j).le
    intro j h
    obtain ⟨ne, no, back⟩ := mem_gaps.mp (band_mem.mp (mem_targets.mp h).1).1
    exact mem_filter.mpr ⟨mem_univ _, ne.symm, no, back⟩
  have t := terminal_bound P sat (Subset.refl (outN D i)) ne sub sink
  simp only [Nat.cast_ofNat] at t
  have h : w i + 3 * (imbalance D w i + 1) ≤ w i + 3 * ((∑ j ∈ outN D i, w j) -
      cost (hasWalk D 1) (band D 3 1) w i (outN D i)) := by
    unfold imbalance
    linarith only [mass P.free w i, row, le]
  exact ⟨h.trans t.1, fun many => h.trans_lt (t.2 many)⟩


/-- Jointly choosing the terminal parts also works. Their masses
are compared with the weighted diagonal, without an imbalance term. -/
theorem exclude_terminal_total (P : ShiftFirst D 3) (sat : ShortReturnComplete D 3)
    (U : V → Finset V) (ne : ∀ i, (U i).Nonempty) (sub : ∀ i, U i ⊆ outN D i)
    (sink : ∀ i, ∀ x ∈ U i, ∀ y ∈ outN D i, D x y → y ∈ U i)
    (small : (∑ i, weights D 3 i * ∑ j ∈ U i, weights D 3 j) ≤
      ∑ i, weights D 3 i * weights D 3 i) : False := by
  have pos := weights_positive P
  have le := (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left
    (terminal_gap P sat (ne i) (sub i) (sink i)).1 (pos i).le)).trans small
  simp_rw [mul_add, mul_one, mul_left_comm (weights D 3 _) (3 : ℝ), sum_add_distrib,
    ← mul_sum, ← sum_mul, cancellation] at le
  linarith only [le, sum_pos (s := univ) (f := weights D 3) (fun i _ => pos i) univ_nonempty]

end CrossCut
end
end LeanCH.DirectCapstone.SquareRate
