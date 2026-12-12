import checkpoints.direct_capstone.DirectCH.IndependentPair

/-! # Opposite two-step paths at cutoff three

For a nonadjacent pair, the two sets of intermediate vertices are
disjoint and have no edges between them. The weighted average of their
combined price is strictly greater than one on a first support. This
count does not require a large individual price.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.UnitLoads
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {a b : V → ℝ} {x y u v : V}

/-- Intermediate vertices of directed two-step walks from x to y. -/
def bank (D : V → V → Prop) [DecidableRel D] (x y : V) : Finset V :=
  outN D x ∩ inN D y

/-- All intermediate vertices in either direction. -/
def bankPair (D : V → V → Prop) [DecidableRel D] (x y : V) : Finset V :=
  bank D x y ∪ bank D y x

lemma mem_bank : u ∈ bank D x y ↔ D x u ∧ D u y := by
  simp [bank, mem_outN, mem_inN]

lemma mem_bankPair : u ∈ bankPair D x y ↔ D x u ∧ D u y ∨ D y u ∧ D u x := by
  simp [bankPair, mem_bank]

lemma bank_reverse (D : V → V → Prop) [DecidableRel D] (x y : V) :
    bank (revAdj D) x y = bank D y x := inter_comm _ _

lemma bankPair_reverse (D : V → V → Prop) [DecidableRel D] (x y : V) :
    bankPair (revAdj D) x y = bankPair D x y := by
  rw [bankPair, bank_reverse, bank_reverse, union_comm]
  rfl

lemma bank_disjoint (hf : IsQFree D 3) (x y : V) :
    Disjoint (bank D x y) (bank D y x) := disjoint_left.mpr fun _ hu hv =>
  isQFree_asym (by decide) hf (mem_bank.mp hu).1 (mem_bank.mp hv).2

/-- An edge in either direction between the banks closes a triangle. -/
lemma bank_anticomplete (hf : IsQFree D 3) (hu : u ∈ bank D x y) (hv : v ∈ bank D y x) :
    ¬ D u v ∧ ¬ D v u :=
  ⟨isQFree_no_tri le_rfl hf (mem_bank.mp hv).2 (mem_bank.mp hu).1,
    isQFree_no_tri le_rfl hf (mem_bank.mp hu).2 (mem_bank.mp hv).1⟩

/-- Rotating the four-cycle gives a nonadjacent opposite pair whose
own banks contain the old endpoints and miss both original banks. -/
theorem bank_rotation (hf : IsQFree D 3) (hu : u ∈ bank D x y) (hv : v ∈ bank D y x) :
    u ≠ v ∧ ¬ D u v ∧ ¬ D v u ∧ x ∈ bank D v u ∧ y ∈ bank D u v ∧
      Disjoint (bankPair D x y) (bankPair D u v) := by
  have e := bank_anticomplete hf hu hv
  refine ⟨fun eq => disjoint_left.mp (bank_disjoint hf x y) hu (eq.symm ▸ hv), e.1, e.2,
    mem_bank.mpr ⟨(mem_bank.mp hv).2, (mem_bank.mp hu).1⟩,
    mem_bank.mpr ⟨(mem_bank.mp hu).2, (mem_bank.mp hv).1⟩, ?_⟩
  apply disjoint_left.mpr
  intro z hz h
  rcases mem_union.mp hz with left | right
  · have none := bank_anticomplete hf left hv
    rcases mem_union.mp h with h | h
    · exact none.1 (mem_bank.mp h).2
    exact none.2 (mem_bank.mp h).1
  have none := bank_anticomplete hf hu right
  rcases mem_union.mp h with h | h
  · exact none.1 (mem_bank.mp h).1
  exact none.2 (mem_bank.mp h).2

/-- Weighted internal arc count of an outgoing neighborhood. -/
def innerArcs (D : V → V → Prop) [DecidableRel D] (a : V → ℝ) (x : V) : ℝ :=
  ∑ z ∈ outN D x, a z * ∑ y ∈ outN D x, PairSelection.pay D a z y

/-- Unnormalized weighted excess of the two banks over one unit.
Each unordered nonedge occurs in both directions. -/
def bankExcess (D : V → V → Prop) [DecidableRel D] (a : V → ℝ) : ℝ :=
  ∑ x, a x * ∑ y ∈ nonAdj D x, a y * ((∑ u ∈ bankPair D x y, a u) - 1)

namespace BankCount

private lemma separate_heads (hf : IsQFree D 3) (a : V → ℝ) (x : V) :
    a x + (∑ y ∈ outN D x, a y) + (∑ y ∈ inN D x, a y) +
      (∑ y ∈ nonAdj D x, a y) = ∑ y, a y := by
  rw [show a x = ∑ y, if y = x then a y else 0 by simp]
  simp only [outN, inN, nonAdj, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases eq : y = x
  · subst y; simp [isQFree_irrefl (by decide) hf x]
  by_cases e : D x y
  · simp [e, eq, isQFree_asym (by decide) hf e]
  by_cases d : D y x <;> simp [d, e, eq]

/-- Sum over one orientation of all two-step paths that end on
nonneighbors, at a fixed starting vertex. -/
theorem outward (hf : IsQFree D 3) (a : V → ℝ) (x : V) :
    (∑ y ∈ nonAdj D x, a y * ∑ z ∈ bank D x y, a z) =
      (∑ z ∈ outN D x, a z * ∑ y ∈ outN D z, a y) - innerArcs D a x := by
  have bank_eq (y : V) : bank D x y = (outN D x).filter fun z => D z y := by
    ext z; simp [mem_bank, mem_outN]
  have eq (y : V) : a y * ∑ z ∈ bank D x y, a z =
      ∑ z ∈ outN D x, a y * if D z y then a z else 0 := by
    rw [bank_eq, sum_filter, mul_sum]
  simp_rw [eq]
  rw [sum_comm]
  unfold innerArcs
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun z hz => ?_
  have xz := mem_outN.mp hz
  rw [nonAdj, outN, outN, sum_filter, sum_filter, sum_filter, mul_sum, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases zy : D z y
  · have ny : ¬ D y x := isQFree_no_tri le_rfl hf xz zy
    have ne : y ≠ x := fun h => isQFree_asym (by decide) hf xz (h ▸ zy)
    by_cases xy : D x y <;> simp [zy, ny, ne, xy, PairSelection.pay, mul_comm (a y)]
  simp [zy, PairSelection.pay]

omit [DecidableEq V] in
private lemma incoming_sum (D : V → V → Prop) [DecidableRel D] (a : V → ℝ) :
    ∑ x, a x * ∑ y ∈ inN D x, a y = ∑ x, a x * ∑ y ∈ outN D x, a y := by
  simp only [inN, outN, sum_filter, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split <;> ring

private lemma swap (D : V → V → Prop) [DecidableRel D] (a : V → ℝ) :
    (∑ x, a x * ∑ y ∈ nonAdj D x, a y * ∑ z ∈ bank D y x, a z) =
      ∑ x, a x * ∑ y ∈ nonAdj D x, a y * ∑ z ∈ bank D x y, a z := by
  let w := fun x y => ∑ z ∈ bank D x y, a z
  change (∑ x, a x * ∑ y ∈ nonAdj D x, a y * w y x) =
    ∑ x, a x * ∑ y ∈ nonAdj D x, a y * w x y
  simp only [nonAdj, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have symm : (x ≠ y ∧ ¬ D y x ∧ ¬ D x y) ↔ (y ≠ x ∧ ¬ D x y ∧ ¬ D y x) :=
    ⟨fun h => ⟨h.1.symm, h.2.2, h.2.1⟩, fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  simp only [symm]
  split <;> ring

/-- Total ordered nonedge weight, before averaging. -/
theorem nonedge_sum (hf : IsQFree D 3) (a : V → ℝ) :
    (∑ x, a x * ∑ y ∈ nonAdj D x, a y) =
      (∑ x, a x) ^ 2 - (∑ x, a x ^ 2) - 2 * ∑ x, a x * ∑ y ∈ outN D x, a y := by
  have eq (x : V) : a x * (∑ y ∈ nonAdj D x, a y) =
      a x * (∑ y, a y) - (a x) ^ 2 - a x * (∑ y ∈ outN D x, a y) -
        a x * ∑ y ∈ inN D x, a y := by
    have h := congrArg (fun t => a x * t) (separate_heads hf a x)
    linarith only [h]
  rw [sum_congr rfl (fun x _ => eq x), sum_sub_distrib, sum_sub_distrib, sum_sub_distrib,
    ← sum_mul, incoming_sum]
  ring

/-- Exact identity for arbitrary prices, retaining the full outgoing
load of each intermediate vertex. -/
theorem excess_identity (hf : IsQFree D 3) (a : V → ℝ) :
    bankExcess D a =
      ∑ x, a x * (2 * ((∑ z ∈ outN D x, a z * ∑ y ∈ outN D z, a y) - innerArcs D a x)
        + 2 * (∑ y ∈ outN D x, a y) + a x - ∑ y, a y) := by
  let cost := fun x y => ∑ z ∈ bank D x y, a z
  let p := fun x => ∑ y ∈ nonAdj D x, a y * cost x y
  let r := fun x => ∑ y ∈ nonAdj D x, a y * cost y x
  have split_bank (x y : V) : a y * ((∑ z ∈ bankPair D x y, a z) - 1) =
      a y * cost x y + a y * cost y x - a y := by
    unfold cost bankPair
    rw [sum_union (bank_disjoint hf x y)]
    ring
  have part (x : V) : a x * (∑ y ∈ nonAdj D x, a y * ((∑ z ∈ bankPair D x y, a z) - 1)) =
      a x * p x + a x * r x - a x * (∑ y ∈ nonAdj D x, a y) := by
    rw [sum_congr rfl (fun y _ => split_bank x y), sum_sub_distrib, sum_add_distrib,
      mul_sub, mul_add]
  have rev : ∑ x, a x * r x = ∑ x, a x * p x := swap D a
  have fw (x : V) : p x =
      (∑ z ∈ outN D x, a z * ∑ y ∈ outN D z, a y) - innerArcs D a x := outward hf a x
  have formula (x : V) : a x * (2 * ((∑ z ∈ outN D x, a z * ∑ y ∈ outN D z, a y) -
      innerArcs D a x) + 2 * (∑ y ∈ outN D x, a y) + a x - ∑ y, a y) =
      2 * (a x * p x) + 2 * (a x * ∑ y ∈ outN D x, a y) + (a x) ^ 2 - a x * ∑ y, a y := by
    rw [fw]
    ring
  unfold bankExcess
  rw [sum_congr rfl (fun x _ => part x), sum_sub_distrib, sum_add_distrib, rev, nonedge_sum hf,
    sum_congr rfl (fun x _ => formula x), sum_sub_distrib, sum_add_distrib,
    sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul]
  ring

/-- The normalized version when all outgoing loads are exactly one. -/
theorem unit_identity (hf : IsQFree D 3) (a : V → ℝ)
    (row : ∀ i, ∑ j ∈ outN D i, a j = 1) :
    bankExcess D a = (∑ i, a i) * (4 - ∑ i, a i) + (∑ i, a i ^ 2) -
      2 * ∑ i, a i * innerArcs D a i := by
  rw [excess_identity hf]
  simp_rw [row, mul_one, row]
  have form (x : V) : a x * (2 * (1 - innerArcs D a x) + 2 + a x - ∑ y, a y) =
      a x * (4 - ∑ y, a y) + a x ^ 2 - 2 * (a x * innerArcs D a x) := by ring
  rw [sum_congr rfl (fun x _ => form x), sum_sub_distrib, sum_add_distrib, ← sum_mul,
    ← mul_sum]

/-- The weighted excess is bounded below even when the row loads
are only lower bounds. The two sums of squares retain the diagonal
terms at the endpoints and in their outgoing neighborhoods. -/
theorem excess_lower (hf : IsQFree D 3) (pos : ∀ i, 0 < a i)
    (total : ∑ i, a i ≤ 3) (row : ∀ i, 1 ≤ ∑ j ∈ outN D i, a j) :
    (∑ i, a i) * (3 - ∑ i, a i) + (∑ i, a i ^ 2) +
      (∑ i, a i * ∑ j ∈ outN D i, a j ^ 2) ≤ bankExcess D a := by
  rw [excess_identity hf, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  let r := ∑ j ∈ outN D x, a j
  have low : 1 ≤ r := row x
  have high : r ≤ 3 := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ => (pos j).le)).trans total
  have cap := PairSelection.internal_bound hf pos (outN D x)
  have reach : r ≤ ∑ z ∈ outN D x, a z * ∑ y ∈ outN D z, a y :=
    sum_le_sum fun z _ => le_mul_of_one_le_right (pos z).le (row z)
  have bound : (3 - ∑ j, a j) + a x + (∑ j ∈ outN D x, a j ^ 2) ≤
      2 * ((∑ z ∈ outN D x, a z * ∑ y ∈ outN D z, a y) - innerArcs D a x)
        + 2 * r + a x - ∑ y, a y := by
    change 2 * innerArcs D a x + _ ≤ r ^ 2 at cap
    linarith only [cap, reach, mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high)]
  rw [sq, ← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left bound (pos x).le

/-- At the maximum, the bank excess covers the lower bound after
multiplication by the full weight of ordered nonedges. -/
theorem large_pair [Nonempty V] (hf : IsQFree D 3) (pos : ∀ i, 0 < a i)
    (total : ∑ i, a i ≤ 3) (row : ∀ i, 1 ≤ ∑ j ∈ outN D i, a j) :
    ∃ x y, x ≠ y ∧ ¬ D x y ∧ ¬ D y x ∧ 1 < ∑ z ∈ bankPair D x y, a z ∧
      bankExcess D a ≤
        (∑ i, a i * ∑ j ∈ nonAdj D i, a j) * ((∑ z ∈ bankPair D x y, a z) - 1) := by
  classical
  have diag : 0 < ∑ i, a i ^ 2 := sum_pos (fun i _ => sq_pos_of_pos (pos i)) univ_nonempty
  have cost : 0 ≤ ∑ i, a i * ∑ j ∈ outN D i, a j ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (pos i).le (sum_nonneg fun j _ => sq_nonneg _)
  have gap := mul_nonneg (sum_nonneg (s := univ) fun i _ => (pos i).le) (sub_nonneg.mpr total)
  have gt : 0 < bankExcess D a := by linarith only [diag, cost, gap, excess_lower hf pos total row]
  let S := (univ : Finset (V × V)).filter fun p => p.2 ∈ nonAdj D p.1
  have any : S.Nonempty := by
    by_contra none
    have empty (i : V) : nonAdj D i = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj =>
      none ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    simp [bankExcess, empty] at gt
  let value := fun p : V × V => ∑ z ∈ bankPair D p.1 p.2, a z
  obtain ⟨⟨x, y⟩, xy, best⟩ := exists_max_image S value any
  have bound : bankExcess D a ≤
      (∑ i, a i * ∑ j ∈ nonAdj D i, a j) * ((∑ z ∈ bankPair D x y, a z) - 1) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [mul_assoc, sum_mul]
    apply mul_le_mul_of_nonneg_left _ (pos i).le
    apply sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (sub_le_sub
      (best (i, j) (mem_filter.mpr ⟨mem_univ _, hj⟩)) le_rfl) (pos j).le
  have nn : 0 ≤ ∑ i, a i * ∑ j ∈ nonAdj D i, a j :=
    sum_nonneg fun i _ => mul_nonneg (pos i).le (sum_nonneg fun j _ => (pos j).le)
  have jt : y ∈ nonAdj D x := (mem_filter.mp xy).2
  obtain ⟨_, yx, no, no'⟩ := mem_filter.mp jt
  refine ⟨x, y, yx.symm, no, no', ?_, bound⟩
  by_contra! le
  exact gt.not_ge (bound.trans (mul_nonpos_of_nonneg_of_nonpos nn (sub_nonpos.mpr le)))

end BankCount
variable [Nonempty V]

/-- The existence result uses only the original lower loads. -/
theorem First.exists_heavy_banks (F : First D 3 a) :
    ∃ x y, x ≠ y ∧ ¬ D x y ∧ ¬ D y x ∧ 1 < ∑ z ∈ bankPair D x y, a z := by
  obtain ⟨x, y, ne, no, no', big, _⟩ := BankCount.large_pair F.free F.pos
    (by simpa using F.fits.1) F.fits.2
  exact ⟨x, y, ne, no, no', big⟩

theorem Tight.exists_heavy_banks (T : Tight D 3 a b) :
    ∃ x y, x ≠ y ∧ ¬ D x y ∧ ¬ D y x ∧ 1 < ∑ z ∈ bankPair D x y, a z :=
  T.right.exists_heavy_banks

/-- The reverse witness may involve different endpoints. -/
theorem Tight.exists_heavy_banks_reverse (T : Tight D 3 a b) :
    ∃ x y, x ≠ y ∧ ¬ D x y ∧ ¬ D y x ∧ 1 < ∑ z ∈ bankPair D x y, b z := by
  obtain ⟨x, y, ne, no, no', big⟩ := T.left.exists_heavy_banks
  rw [bankPair_reverse] at big
  exact ⟨x, y, ne, no', no, big⟩

omit [Nonempty V] in
/-- Under exact unit loads, a heavy union must use both directions. -/
theorem Tight.both_banks (T : Tight D 3 a b)
    (big : 1 < ∑ z ∈ bankPair D x y, a z) :
    (bank D x y).Nonempty ∧ (bank D y x).Nonempty := by
  have cap (i j : V) : ∑ z ∈ bank D i j, a z ≤ 1 := by
    rw [← T.row i]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_left (fun z _ _ => (T.right.pos z).le)
  rw [bankPair, sum_union (bank_disjoint T.right.free x y)] at big
  constructor
  · by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty, sum_empty, zero_add] at big
    exact big.not_ge (cap y x)
  by_contra empty
  rw [not_nonempty_iff_eq_empty.mp empty, sum_empty, add_zero] at big
  exact big.not_ge (cap x y)

end
end LeanCH.DirectCapstone.UnitLoads
