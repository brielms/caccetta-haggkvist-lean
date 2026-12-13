import checkpoints.direct_capstone.DirectCH.PoolHall

/-! # A quantitative reverse deletion bound for common targets -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

namespace Pool
open UnitLoads
open scoped Classical Matrix
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D] {S T : Finset V} {q : ℕ}

/-- After deleting T some remaining row must lose at least its slack.
Rows in S cannot be responsible because none of them reach T. -/
theorem deletion (P : ShiftFirst D q) (ns : S.Nonempty) (nt : T.Nonempty)
    (off : ∀ i ∈ S, i ∉ T) (miss : ∀ i ∈ S, ∀ j ∈ T, ¬D i j)
    (y : V → ℝ) (nn : ∀ i, 0 ≤ y i)
    (rows : ∀ i, i ∉ T → (if i ∈ S then (0 : ℝ) else 1) ≤
      y i + q * (∑ j ∈ outN D i, y j) - ∑ j, y j) :
    1 ≤ ((q : ℝ) - 1) * ∑ j ∈ T, y j := by
  by_contra! bad
  let w := weights D q
  let gap := 1 - ((q : ℝ) - 1) * ∑ j ∈ T, y j
  have gp : 0 < gap := sub_pos.mpr bad
  let r := (q * ∑ j ∈ T, w j) / gap
  have rp : 0 ≤ r := div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun i _ => (weights_positive P i).le)) gp.le
  let z (i) := w i + r * y i
  have pz (i) : 0 < z i := add_pos_of_pos_of_nonneg (weights_positive P i) (mul_nonneg rp (nn i))
  let u (i) := if i ∈ T then 0 else z i
  obtain ⟨s, hs⟩ := ns
  obtain ⟨t, ht⟩ := nt
  obtain ⟨i, pi, low⟩ := P.boundary u
    (fun j => by unfold u; split; exact le_rfl; exact (pz j).le)
    ⟨s, by simpa [u, off s hs] using pz s⟩ ⟨t, by simp [u, ht]⟩
  have hi : i ∉ T := fun h => by simp [u, h] at pi
  have split (A : Finset V) : (∑ j ∈ A, u j) = (∑ j ∈ A, z j) - ∑ j ∈ A ∩ T, z j := by
    have h : (∑ j ∈ A, u j) = ∑ j ∈ A \ T, z j := by
      rw [show A \ T = A.filter (fun j => j ∉ T) by ext; simp, sum_filter]
      simp [u, ite_not]
    rw [h, eq_sub_iff_add_eq, add_comm, sum_inter_add_sum_sdiff]
  rw [show u i = z i by simp [u, hi], split, split, univ_inter] at low
  have slack : 1 + r * (if i ∈ S then (0 : ℝ) else 1) ≤
      z i + q * (∑ j ∈ outN D i, z j) - ∑ j, z j := by
    have h : w i + q * (∑ j ∈ outN D i, w j) - (∑ j, w j) = 1 := P.row_sum i
    simp only [z, sum_add_distrib, ← mul_sum]
    linarith only [h, mul_le_mul_of_nonneg_left (rows i hi) rp]
  have tn := sum_nonneg (s := T) (f := z) fun j _ => (pz j).le
  by_cases h : i ∈ S
  · have emp : outN D i ∩ T = ∅ := eq_empty_of_forall_notMem fun j hj =>
      miss i h j (mem_inter.mp hj).2 (mem_outN.mp (mem_inter.mp hj).1)
    rw [emp, sum_empty] at low
    rw [ite_eq_left h] at slack
    linarith only [low, slack, tn]
  rw [ite_eq_right h] at slack
  have cap := sum_le_sum_of_subset_of_nonneg (show outN D i ∩ T ⊆ T from inter_subset_right)
    (f := z) (fun j _ _ => (pz j).le)
  have eq : r * gap = q * ∑ j ∈ T, w j := div_mul_cancel₀ _ gp.ne'
  unfold gap at eq
  have st : (∑ j ∈ T, z j) = (∑ j ∈ T, w j) + r * ∑ j ∈ T, y j := by
    simp only [z, sum_add_distrib, ← mul_sum]
  have pay : ((q : ℝ) - 1) * (∑ j ∈ T, z j) ≤ r := by
    rw [st]
    linarith only [eq, sum_nonneg (s := T) (f := w) fun j _ => (weights_positive P j).le]
  linarith only [low, slack, pay, mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg q)]

/-- Apply the inverse transpose to the rectangle deficit. Deleting
the whole target set in reverse forces mass back onto those targets.
This improves the strict reserve by a term depending on target count. -/
theorem quantitative (P : ShiftFirst D q) (many : 2 ≤ S.card) (ne : T.Nonempty)
    (rect : ∀ i ∈ S, ∀ j ∈ T, D i j) :
    let w := weights D q
    1 ≤ ((q : ℝ) - 1) * (T.card : ℝ) *
      ((∑ j, w j) - (∑ j ∈ S, w j) - q * (∑ j ∈ T, w j) - ((q : ℝ) - 1)) := by
  intro w
  have hq : 2 ≤ q := by have := P.hq; omega
  have off (i) (hi : i ∈ S) : i ∉ T :=
    fun ht => isQFree_irrefl (by omega) P.free i (rect i hi i ht)
  let d (j) := (1 : ℝ) - (if j ∈ S then 1 else 0) - (if j ∈ T then (q : ℝ) else 0)
  let y := shiftInverse (revAdj D) q *ᵥ d
  have eq (i) : y i = (∑ j, shiftInverse D q j i) - (∑ j ∈ S, shiftInverse D q j i) -
      q * ∑ j ∈ T, shiftInverse D q j i := by
    simp only [y, shiftInverse_reverse, Matrix.mulVec, dotProduct, Matrix.transpose_apply, d,
      mul_sub, sum_sub_distrib, mul_one, mul_ite, mul_zero, sum_ite_mem]
    simp [mul_comm, Finset.mul_sum]
  have nn (i) : 0 ≤ y i := by
    have rows (x) : (∑ j, shiftInverse D q j i) ≤ shiftInverse D q x i +
        q * ∑ j ∈ outN D x, shiftInverse D q j i := by
      apply sub_nonneg.mp
      rw [P.column]
      split <;> simp
    have h := rectangle P (fun j => P.inverse_nonneg j i) rows many rect
    linarith only [eq i, h]
  have load (i) : y i + q * (∑ j ∈ outN (revAdj D) i, y j) - (∑ j, y j) = d i := by
    rw [← shiftMat_load]
    unfold y
    rw [Matrix.mulVec_mulVec, P.reverse.mul_inverse, Matrix.one_mulVec]
  have low := deletion P.reverse (card_pos.mp (show 0 < S.card by omega)) ne off
    (fun i hi j hj => isQFree_asym hq P.free (rect i hi j hj)) y nn (by
      intro i hi
      rw [load]
      by_cases h : i ∈ S <;> simp [d, h, hi])
  have upper (i) (hi : i ∈ T) : y i ≤ (∑ j, y j) - ((q : ℝ) - 1) := by
    have h := load i
    simp [d, hi, show i ∉ S from fun e => off i e hi] at h
    linarith only [h, mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
      (sum_nonneg (s := outN (revAdj D) i) fun j _ => nn j)]
  have bound := sum_le_sum upper
  rw [sum_const, nsmul_eq_mul] at bound
  have total : (∑ i, y i) = (∑ j, w j) - (∑ j ∈ S, w j) - q * (∑ j ∈ T, w j) := by
    simp only [eq, sum_sub_distrib, ← mul_sum, w, weights]
    rw [sum_comm, sum_comm (s := univ) (t := S), sum_comm (s := univ) (t := T)]
  rw [total] at bound
  rw [mul_assoc]
  exact low.trans (mul_le_mul_of_nonneg_left bound (by
    have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith only [h]))

end Pool
end
end LeanCH.DirectCapstone.SquareRate
