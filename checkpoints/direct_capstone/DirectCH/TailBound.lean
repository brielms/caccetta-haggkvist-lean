import checkpoints.direct_capstone.DirectCH.TailTransfer

/-! # A degree distribution bound on 52 percent of the weight -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Tail
open PathPrune.Adaptive

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {w : V → ℝ} {α b : ℝ}

theorem mixed_of_free (hf : IsQFree D 3) (al : α * factor ≤ 1) :
    Mixed D α beta := by
  intro p f pn fl
  let S := univ.filter fun i => 0 < p i
  let z (i) := outLoad D p i - f
  have pos (i) (hi : i ∈ S) : 0 < p i := (mem_filter.mp hi).2
  have zero (i) (hi : i ∉ S) : p i = 0 :=
    le_antisymm (le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)) (pn i)
  have zn (i) (hi : i ∈ S) : 0 ≤ z i := sub_nonneg.mpr (fl i (pos i hi))
  have eq (i) (_ : i ∈ S) : f + z i ≤ ∑ j ∈ outN D i ∩ S, p j := by
    have e : (∑ j ∈ outN D i ∩ S, p j) = outLoad D p i := by
      apply sum_subset inter_subset_left
      exact fun j hj miss => zero j fun h => miss (mem_inter.mpr ⟨hj,h⟩)
    rw [e]
    unfold z
    linarith
  have le := subset_surplus hf S pos zn eq
  have p0 : 0 ≤ ∑ i ∈ S, p i * (z i + p i / 2) :=
    sum_nonneg fun i h => mul_nonneg (pn i) (add_nonneg (zn i h) (half_pos (pos i h)).le)
  have cost : (∑ i ∈ S, p i * (z i + p i / 2)) =
      ∑ i, p i * (outLoad D p i - f + p i / 2) :=
    sum_subset (subset_univ S) (fun i _ h => by rw [zero i h,zero_mul])
  have sum : ∑ i ∈ S, p i = ∑ i, p i :=
    sum_subset (subset_univ S) (fun i _ h => zero i h)
  rw [← cost,← sum]
  apply (mul_le_mul_iff_right₀ factor_pos).mp
  linarith only [le,mul_le_mul_of_nonneg_right al p0]

/-- At least 52 percent of any probability is available at this
average outgoing cost, including half the square of each atom used. -/
theorem outgoing (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i) (tot : ∑ i, w i = 1) :
    ∃ z : V → ℝ, (∀ i, 0 ≤ z i) ∧ (∀ i, z i ≤ w i) ∧ (∑ i, z i) = 13 / 25 ∧
      (∑ i, z i * (outLoad D w i + z i / 2)) ≤ 13 / 25 * (171351 / 500000) := by
  have hf' := isQFree_revAdj hf
  exact fraction (D := revAdj D) (isQFree_irrefl (by decide) hf') (by norm_num : (0:ℝ) < 13/25)
    (by norm_num) (mixed_of_free hf' (by norm_num [factor,c,beta])) nn tot

/-- Rescale the integrated bound to integer degree data. -/
lemma counts [Nonempty V] (hf : IsQFree D 3) (ap : 0 < α) (al : α ≤ 1)
    (bound : Mixed (revAdj D) α b) (k : ℕ) :
    2 * α * Fintype.card V * (k - b * Fintype.card V) ≤
      ∑ i, ((2 * (k - (outN D i).card) - 1 : ℕ) : ℝ) := by
  let n : ℝ := Fintype.card V
  have np : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos (α := V)
  let p : V → ℝ := fun _ => 1/n
  have pn (i) : 0 ≤ p i := (one_div_pos.mpr np).le
  have tot : ∑ i, p i = 1 := by
    simp only [p,sum_const,card_univ,nsmul_eq_mul]
    change n * (1/n) = 1
    field_simp
  have free := isQFree_revAdj hf
  have le := transfer (isQFree_irrefl (by decide) free) ap al bound pn tot (k/n)
  have row (i) : n ^ 2 * quadHingeTerm (k/n) (inLoad (revAdj D) p i) (p i) =
      ((2 * (k - (outN D i).card) - 1 : ℕ) : ℝ) := by
    let d := (outN D i).card
    have e : inLoad (revAdj D) p i = (d:ℝ)/n := by
      change (∑ _ ∈ outN D i, 1/n) = _
      rw [sum_const,nsmul_eq_mul]
      unfold d
      ring
    rw [e]
    rcases le_or_gt k d with h | h
    · have h1 : (k:ℝ)/n ≤ (d:ℝ)/n := div_le_div_of_nonneg_right (by exact_mod_cast h) np.le
      rw [show (k - (outN D i).card) = 0 from Nat.sub_eq_zero_of_le h]
      simp [quadHingeTerm,h1]
    have h1 : (d:ℝ) + 1 ≤ k := by exact_mod_cast h
    have h2 : (d:ℝ)/n + p i ≤ k/n := by
      unfold p
      rw [← add_div]
      exact div_le_div_of_nonneg_right h1 np.le
    rw [quadHingeTerm_eq_tail (pn i) h2]
    change n ^ 2 * (2 * (1/n) * ((k:ℝ)/n - (d:ℝ)/n) - (1/n) ^ 2) =
      ((2 * (k - d) - 1 : ℕ) : ℝ)
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * (k - d)),Nat.cast_mul,Nat.cast_sub h.le]
    norm_num
    field_simp
  have high := mul_le_mul_of_nonneg_left le (sq_nonneg n)
  rw [area,mul_sum] at high
  simp_rw [row] at high
  refine le_trans ?_ high
  change 2 * α * n * (k - b * n) ≤ _
  apply le_of_eq
  field_simp

theorem distribution [Nonempty V] (hf : IsQFree D 3) (k : ℕ) :
    26 * Fintype.card V * (500000 * k - 171351 * Fintype.card V) ≤
      12500000 * ∑ i, (2 * (k - (outN D i).card) - 1) := by
  have h := counts hf (by norm_num : (0:ℝ) < 13/25) (by norm_num)
    (mixed_of_free (isQFree_revAdj hf) (by norm_num [factor,c,beta])) k
  rcases le_total (500000 * k) (171351 * Fintype.card V) with h0 | h0
  · rw [Nat.sub_eq_zero_of_le h0,mul_zero]
    exact Nat.zero_le _
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_sub h0,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  norm_num
  unfold beta at h
  linarith only [h]

end Tail

end
end LeanCH.DirectCapstone.SquareLift
