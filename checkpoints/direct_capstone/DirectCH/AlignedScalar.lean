import checkpoints.direct_capstone.DirectCH.SignedSlice
import checkpoints.direct_capstone.DirectCH.EllipsoidObstruction
import checkpoints.direct_capstone.DirectCH.DoubleBoundary

/-! # An exact range of shifts for the scalar test

Take the unmodified binary adjacency matrix. Allow signs on the prices
but require nonnegative products on nonedges. Test just the shifts
l times total price, for l² + 1 ≤ ql. On an initial segment of orders
this is equivalent to the entire nonnegative fractional box problem.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone
open Finset

noncomputable section

/-- Signed rank-one tests with a common shift ratio. -/
def AlignedScalar {V : Type*} [Fintype V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ x : V → ℝ, (∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ x i * x j) →
    ∀ l : ℝ, l ^ 2 + 1 ≤ (q : ℝ) * l →
      0 ≤ normUsqShift q D x (l * ∑ i, x i)

variable {q m M : ℕ}

/-- A strict signed failure descends to a one-sign clipped failure. -/
theorem alignedScalar_of_frac {V : Type*} [Fintype V] {D : V → V → Prop} [DecidableRel D]
    (hq : 3 ≤ q) (hf : IsQFree D q)
    (prior : ∀ k, 2 ≤ k → k ≤ Fintype.card V → MSubFracCopos q k) :
    AlignedScalar q D := by
  intro x hn l hl
  by_contra! bad
  obtain ⟨S, hs, sign, t, ht, h⟩ := SignedSlice.exists_window_failure hq hf hn hl bad
  have pos (i : S) : 0 < |x i| := by
    rcases sign with p | n
    · exact abs_pos.mpr (p i i.property).ne'
    exact abs_pos.mpr (n i i.property).ne
  have card : Fintype.card S = S.card := Fintype.card_coe _
  exact h.not_ge (DegreeProduct.clipped_of_frac (by omega) (card ▸ hs)
    (by rw [card]; exact prior _ hs (card_le_univ S)) (isQFree_subtype hf (· ∈ S)) _ pos _ ht.le)

namespace PurePSDCriticalCore

variable (P : PurePSDCriticalCore q m)
include P

private lemma total_lower : 3 / 4 < P.t := by
  let _ := P.decAdj
  have cap (v : Fin m) : 2 * P.w v ≤ P.t := by
    obtain ⟨i, hv⟩ := P.inN_nonempty v
    have h : P.w v ≤ ∑ j ∈ outN P.adj i, P.w j :=
      single_le_sum (fun j _ => (P.hw_pos j).le) (mem_outN.mpr (mem_inN.mp hv))
    have row := P.hr_def i
    rw [matVec_adjMat_eq_outN] at row
    nlinarith only [row, P.hr_pos i, mul_le_mul_of_nonneg_left h
      ((show (0 : ℝ) ≤ 2 by norm_num).trans P.hq₀_ge),
      mul_le_mul_of_nonneg_right P.hq₀_ge (P.hw_pos v).le]
  have b : 2 * ∑ i, P.w i ^ 2 ≤ P.t := by
    have h := sum_le_sum (s := univ) fun i _ =>
      show 2 * P.w i ^ 2 ≤ P.t * P.w i by
        nlinarith only [mul_le_mul_of_nonneg_right (cap i) (P.hw_pos i).le]
    rwa [← mul_sum, ← mul_sum, P.hw_sum, mul_one] at h
  have h := P.hzero
  unfold normUsqShiftR at h
  rw [P.hw_sum] at h
  have nn : 0 ≤ ∑ i, (P.t - P.q₀ * ∑ j ∈ outN P.adj i, P.w j) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  by_contra! le
  nlinarith only [nn, h, b, le, pow_le_pow_left₀ P.ht_pos.le le 2]

/-- The shift minimizing the binary quadratic form on the critical
direction lies strictly inside the admissible range. No maximality is used. -/
theorem ratio_window :
    3 / 4 < (q : ℝ) / P.q₀ * P.t ∧
    (q : ℝ) / P.q₀ * P.t < 2 * (q : ℝ) / 3 ∧
    ((q : ℝ) / P.q₀ * P.t) ^ 2 + 1 < (q : ℝ) * ((q : ℝ) / P.q₀ * P.t) := by
  let l := (q : ℝ) / P.q₀ * P.t
  have pq : 0 < P.q₀ := by linarith only [P.hq₀_ge]
  have hq : (3 : ℝ) ≤ q := by exact_mod_cast P.hq
  have up : 3 / 4 < 1 / P.t := P.rev.total_lower
  have ut := (lt_div_iff₀ P.ht_pos).mp up
  have lo : 3 / 4 < l := P.total_lower.trans
    (lt_mul_of_one_lt_left P.ht_pos ((one_lt_div pq).mpr P.hq₀_lt))
  have hi : l < 2 * (q : ℝ) / 3 := by
    have cap : P.t / P.q₀ < 2 / 3 :=
      (div_lt_iff₀ pq).mpr (by linarith only [ut, P.hq₀_ge])
    unfold l
    rw [div_mul_eq_mul_div, mul_comm (2 : ℝ)]
    simpa only [mul_div_assoc] using
      mul_lt_mul_of_pos_left cap (show (0 : ℝ) < q by linarith only [hq])
  refine ⟨lo, hi, ?_⟩
  change l ^ 2 + 1 < (q : ℝ) * l
  nlinarith only [hq, mul_pos (sub_pos.mpr lo) (sub_pos.mpr hi),
    mul_nonneg (show (0 : ℝ) ≤ (q : ℝ) / 3 - 3 / 4 by linarith only [hq])
      (show 0 ≤ l by linarith only [lo])]

/-- At the original integer cutoff, rescale just the critical shift.
All the new residuals are positive and sum to the new shift. -/
theorem aligned_failure :
    let _ := P.decAdj
    let l := (q : ℝ) / P.q₀ * P.t
    (∀ i, 0 < l - (q : ℝ) * ∑ j ∈ outN P.adj i, P.w j) ∧
    (∑ i, (l - (q : ℝ) * ∑ j ∈ outN P.adj i, P.w j)) = l ∧
    normUsqShift q P.adj P.w (l * ∑ i, P.w i) < 0 := by
  let _ := P.decAdj
  let c := (q : ℝ) / P.q₀
  have pq : 0 < P.q₀ := by linarith only [P.hq₀_ge]
  have pc : 1 < c := (one_lt_div pq).mpr P.hq₀_lt
  have row (i) : c * P.t - (q : ℝ) * ∑ j ∈ outN P.adj i, P.w j = c * P.r i := by
    rw [P.hr_def, matVec_adjMat_eq_outN, mul_sub, ← mul_assoc]
    unfold c
    rw [div_mul_cancel₀ _ pq.ne']
  refine ⟨fun i => (row i).symm ▸ mul_pos (by linarith only [pc] : 0 < c) (P.hr_pos i), ?_, ?_⟩
  · change (∑ i, (c * P.t - (q : ℝ) * ∑ j ∈ outN P.adj i, P.w j)) = c * P.t
    simp_rw [row, ← mul_sum, P.hr_sum]
  have hm : 2 ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    have := P.hm
    have := P.hq
    omega
  have b := DegreeProduct.pairMass_pos hm P.w P.hw_pos
  unfold DegreeProduct.pairMass at b
  have h := P.hzero
  have old (i) : P.t - P.q₀ * ∑ j ∈ outN P.adj i, P.w j = P.r i := by
    rw [P.hr_def, matVec_adjMat_eq_outN]
  unfold normUsqShiftR at h
  simp_rw [old] at h
  change normUsqShift q P.adj P.w (c * P.t * ∑ i, P.w i) < 0
  rw [P.hw_sum, mul_one]
  unfold normUsqShift
  simp_rw [row, mul_pow, ← mul_sum]
  nlinarith only [congrArg (c ^ 2 * ·) h, mul_pos (show 0 < c ^ 2 - 1 by nlinarith only [pc]) b]

theorem not_alignedScalar : let _ := P.decAdj; ¬ AlignedScalar q P.adj := by
  let _ := P.decAdj
  dsimp only
  intro all
  exact P.aligned_failure.2.2.not_ge
    (all P.w (fun i j _ _ _ => mul_nonneg (P.hw_pos i).le (P.hw_pos j).le)
      _ P.ratio_window.2.2.le)

end PurePSDCriticalCore

/-- Exact equivalence on every initial segment, at every integer cutoff at
least three. The right side uses only full binary adjacency matrices. -/
theorem frac_iff_alignedScalar (hq : 3 ≤ q) :
    (∀ k, 2 ≤ k → k ≤ M → MSubFracCopos q k) ↔
    ∀ k, 2 ≤ k → k ≤ M → ∀ D : Fin k → Fin k → Prop, ∀ [DecidableRel D],
      IsQFree D q → AlignedScalar q D := by
  constructor
  · intro all k _ le D _ free
    exact alignedScalar_of_frac hq free (fun n hn h => all n hn (by
      rw [Fintype.card_fin] at h
      exact h.trans le))
  intro all k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hM
    by_cases small : k ≤ q
    · exact mSubFracCopos_base_le_q hk small
    intro D _ free B sub w hw
    by_contra! bad
    obtain ⟨P, _⟩ := exists_purePSDCriticalCore_of_fail hq (by omega : q < k)
      (fun n hn lt => ih n lt hn (by omega)) D free ⟨B, sub, w, hw, bad⟩
    let _ := P.decAdj
    exact P.not_alignedScalar (all k hk hM P.adj P.hfree)

/-- Signed tests throughout the interval are unconditional through 2q+2. -/
theorem alignedScalar_le_twice_add_two {V : Type*} [Fintype V]
    {D : V → V → Prop} [DecidableRel D] (hq : 3 ≤ q) (hf : IsQFree D q)
    (bound : Fintype.card V ≤ 2 * q + 2) : AlignedScalar q D :=
  alignedScalar_of_frac hq hf
    (fun _ hk le => mSubFracCopos_le_twice_add_two hq hk (le.trans bound))

end
end LeanCH.DirectCapstone
