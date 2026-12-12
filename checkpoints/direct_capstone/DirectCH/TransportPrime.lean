import checkpoints.direct_capstone.DirectCH.TransportVariance
import checkpoints.direct_capstone.DirectCH.TiedPrime

/-! # Excluding an indistinguishable set of heads by one price transfer -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.UnitLoads.ShiftFirst
open Finset SquareRate TiedNeighborhoods
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ}

/-- Put the weight of S at a single head x chosen by the small-row
theorem inside S. Some exterior row missing x must lose at least its
entire original positive slack. The statement also keeps the exact
deficit inside S at that same x. -/
theorem lost_heads (P : ShiftFirst D q) (w : V → ℝ) (pw : ∀ i, 0 < w i)
    (strict : ∀ i, (∑ j, w j) < w i + q * ∑ j ∈ outN D i, w j)
    (S : Finset V) (large : 2 ≤ S.card) (small : S.card < Fintype.card V) :
    let u := fun i => if i ∈ S then w i else 0
    ∃ x ∈ S, w x + q * (∑ j ∈ outN D x, u j) ≤ (∑ j, u j) ∧
      ∃ i ∉ S, ¬ D i x ∧ w i + q * (∑ j ∈ outN D i, w j) - (∑ j, w j) ≤
        q * ∑ j ∈ outN D i, u j := by
  intro u
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b, hb⟩ : ∃ b, b ∉ S := by
    by_contra! no
    have eq := eq_univ_of_forall no
    rw [eq, card_univ] at small
    exact lt_irrefl _ small
  have nn (i) : 0 ≤ u i := by unfold u; split; exact (pw i).le; exact le_rfl
  have ua : 0 < u a := by simpa [u, ha] using pw a
  obtain ⟨x, xp, xs⟩ := P.boundary u nn ⟨a, ua⟩ ⟨b, by simp [u, hb]⟩
  have hx : x ∈ S := by by_contra no; simp [u, no] at xp
  rw [show u x = w x from ite_eq_left hx] at xs
  refine ⟨x, hx, xs, ?_⟩
  let m := ∑ j, u j
  have mp : 0 < m := xp.trans_le (single_le_sum (f := u) (fun j _ => nn j) (mem_univ x))
  let z (i : V) := w i - u i + if i = x then m else 0
  have zx : z x = m := by simp [z, u, hx]
  have move (i) : 0 ≤ z i := by
    by_cases eq : i = x
    · subst i; rw [zx]; exact mp.le
    by_cases hi : i ∈ S
    · simp [z, u, hi, eq]
    simpa [z, u, hi, eq] using (pw i).le
  have gone : ∃ i, z i = 0 := by
    obtain ⟨j, hj, ne⟩ := exists_mem_ne (show 1 < S.card by omega) x
    exact ⟨j, by simp [z, u, hj, ne]⟩
  have total : (∑ i, z i) = ∑ i, w i := by
    simp [z, sum_add_distrib, sum_sub_distrib, m]
  obtain ⟨i, ip, low⟩ := P.boundary z move ⟨x, by rw [zx]; exact mp⟩ gone
  rw [total] at low
  have changeRow : (∑ j ∈ outN D i, z j) =
      (∑ j ∈ outN D i, w j) - (∑ j ∈ outN D i, u j) + if D i x then m else 0 := by
    simp [z, sum_add_distrib, sum_sub_distrib, mem_outN]
  rw [changeRow] at low
  have qp : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have outside : i ∉ S := by
    intro hi
    have eq : i = x := by by_contra ne; simp [z, u, hi, ne] at ip
    subst i
    rw [zx, ite_eq_right (isQFree_irrefl (by have := P.hq; omega) P.free x)] at low
    change w x + q * (∑ j ∈ outN D x, u j) ≤ m at xs
    linarith only [strict x, low, xs]
  have ne : i ≠ x := fun eq => outside (eq ▸ hx)
  rw [show z i = w i by simp [z, u, outside, ne]] at low
  by_cases edge : D i x
  · have sub : (∑ j ∈ outN D i, u j) ≤ m :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => nn j)
    rw [ite_eq_left edge] at low
    linarith only [strict i, low, mul_le_mul_of_nonneg_left sub qp]
  rw [ite_eq_right edge] at low
  exact ⟨i, outside, edge, by linarith only [low]⟩

/-- The two sides can be distinguished separately, even if the other
direction of incidence has no uniformity at all. -/
theorem split_heads (P : ShiftFirst D q) (S : Finset V)
    (large : 2 ≤ S.card) (small : S.card < Fintype.card V) :
    ∃ i ∉ S, ∃ x ∈ S, ∃ y ∈ S, ¬ D i x ∧ D i y := by
  obtain ⟨w, pos, strict⟩ := P.strict
  obtain ⟨x, hx, _, i, hi, miss, le⟩ := P.lost_heads w pos strict S large small
  refine ⟨i, hi, x, hx, ?_⟩
  by_contra! fail
  have zero : (∑ j ∈ outN D i, if j ∈ S then w j else 0) = 0 := by
    refine sum_eq_zero fun j hj => ite_eq_right fun js => ?_
    exact fail j js miss (mem_outN.mp hj)
  rw [zero, mul_zero] at le
  exact (strict i).not_ge (sub_nonpos.mp le)

theorem prime (P : ShiftFirst D q) : Prime D := by
  intro S large small a ha _ inc
  obtain ⟨i, hi, x, hx, y, hy, miss, hit⟩ := P.split_heads S large small
  exact miss ((inc i hi x hx).mpr ((inc i hi y hy).mp hit))

/-- The contact theorem forces a strict imbalance at the same weights
used to compute the variance. -/
theorem unequal_three [Nonempty V] (P : ShiftFirst D 3) (w : V → ℝ) (pw : ∀ i, 0 < w i)
    (eq : ∀ i, w i + 3 * (∑ j ∈ outN D i, w j) - (∑ j, w j) = 1) :
    ∃ i, (∑ j ∈ inN D i, w j) + 1 < ∑ j ∈ outN D i, w j := by
  by_contra! no
  apply P.no_base_three pw
  intro i
  linarith only [SeymourCuts.mass P.free w i, eq i, no i]

end
end LeanCH.DirectCapstone.UnitLoads.ShiftFirst


namespace LeanCH.DirectCapstone
open Finset UnitLoads TiedNeighborhoods SquareRate

/-- Every proper nonsingleton has an external row that distinguishes two members. -/
def SeparatedHeads {V : Type*} [Fintype V] (D : V → V → Prop) : Prop :=
  ∀ S : Finset V, 2 ≤ S.card → S.card < Fintype.card V →
    ∃ i ∉ S, ∃ x ∈ S, ∃ y ∈ S, ¬ D i x ∧ D i y

/-- At three a zero variance would contradict the contact theorem. -/
def ContactGap {V : Type*} [Fintype V] (D : V → V → Prop) [DecidableRel D]
    (q : ℕ) (w : V → ℝ) : Prop :=
  q = 3 → ∃ i, (∑ j ∈ inN D i, w j) + 1 < ∑ j ∈ outN D i, w j

theorem UnitLoads.ShiftFirst.contact_gap {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ} (P : ShiftFirst D q) :
    ContactGap D q (weights D q) := by
  rintro rfl
  apply P.unequal_three _ (weights_positive P)
  intro i
  have h : weights D 3 i + (3 : ℕ) * (∑ j ∈ outN D i, weights D 3 j) -
    (∑ j, weights D 3 j) = 1 := P.row_sum i
  simpa using h

/-- The remaining variance test may assume both separation properties
and the strict contact gaps, in addition to graph and price minimality. -/
theorem literal_CH_of_separated_variance
    (test : ∀ q m : ℕ, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      ShiftFirst D q → ShortReturnComplete D q → Stable D q → Prime D →
      SeparatedHeads D → SeparatedHeads (revAdj D) →
      ContactGap D q (weights D q) → ContactGap (revAdj D) q (weights (revAdj D) q) →
      ∀ d e, Misses D q (weights (revAdj D) q) (weights D q) d e →
      VariancePass D q (weights D q) ∨ VariancePass (revAdj D) q (weights (revAdj D) q)) :
    CH.CaccettaHaggkvistConjecture := by
  apply literal_CH_of_endpoint_variance
  intro q m hm D _ first sat best
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact test q m hm D first sat best first.prime first.split_heads first.reverse.split_heads
    first.contact_gap first.reverse.contact_gap

end LeanCH.DirectCapstone
