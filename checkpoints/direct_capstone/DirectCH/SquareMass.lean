import checkpoints.direct_capstone.DirectCH.OppositeBanks

/-! # A lower bound on the weighted number of directed four-cycles

At total price at most three and with exact outgoing loads, both sets of
intermediate vertices between some nonadjacent pair have substantial
mass. Count three-vertex configurations inside each outgoing neighborhood
to control the second moment of the two-step path weights.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.UnitLoads
open Finset
noncomputable section
namespace SquareCount

variable {V : Type*} {D : V → V → Prop} [DecidableRel D] {a : V → ℝ}

private def bit (D : V → V → Prop) [DecidableRel D] (i j : V) : ℝ := if D i j then 1 else 0

private def term (r s t : Bool) : ℤ :=
  if r then 18 + (if s then 24 else 0) - (if t then 9 else 0) else 0

/-- With all six orders included, the bound is attained on a directed
path with two arcs and on a transitive triangle. -/
private lemma six :
    ∀ r s t r' s' t' : Bool,
      ¬ (r ∧ r') → ¬ (s ∧ s') → ¬ (t ∧ t') → ¬ (r ∧ s ∧ t) → ¬ (t' ∧ s' ∧ r') →
      term r s t' + term s t r' + term t r s' +
      term t' s' r + term s' r' t + term r' t' s ≤ 60 := by
  intro r s t u v w
  cases r <;> cases s <;> cases t <;> cases u <;> cases v <;> cases w <;> decide

private def flag (D : V → V → Prop) [DecidableRel D] (i j k : V) : ℝ :=
  bit D i j * (18 + 24 * bit D j k - 9 * bit D i k)

private lemma flag_cap (hf : IsQFree D 3) (i j k : V) :
    flag D i j k + flag D j k i + flag D k i j +
    flag D i k j + flag D k j i + flag D j i k ≤ 60 := by
  have eq (x y z : V) : flag D x y z =
      (term (decide (D x y)) (decide (D y z)) (decide (D x z)) : ℝ) := by
    by_cases e : D x y <;> by_cases f : D y z <;> by_cases g : D x z <;>
      norm_num [flag, bit, term, e, f, g]
  have asym (x y : V) : ¬ (D x y ∧ D y x) :=
    fun h => isQFree_asym (by decide) hf h.1 h.2
  have tri (x y z : V) : ¬ (D x y ∧ D y z ∧ D z x) :=
    fun h => isQFree_no_tri le_rfl hf h.1 h.2.1 h.2.2
  have h := six (decide (D i j)) (decide (D j k)) (decide (D k i))
    (decide (D j i)) (decide (D k j)) (decide (D i k))
    (by simpa using asym i j) (by simpa using asym j k) (by simpa using asym k i)
    (by simpa using tri i j k) (by simpa using tri i k j)
  simp only [eq]
  exact_mod_cast h

private def avg (a : V → ℝ) (S : Finset V) (f : V → V → V → ℝ) : ℝ :=
  ∑ i ∈ S, a i * ∑ j ∈ S, a j * ∑ k ∈ S, a k * f i j k

private lemma rotate (a : V → ℝ) (S : Finset V) (f : V → V → V → ℝ) :
    avg a S (fun i j k => f j k i) = avg a S f := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  ring

private lemma reflect (a : V → ℝ) (S : Finset V) (f : V → V → V → ℝ) :
    avg a S (fun i j k => f i k j) = avg a S f := by
  unfold avg
  refine sum_congr rfl fun i _ => congrArg (a i * ·) ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

private lemma average_cap (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ a i)
    (S : Finset V) (unit : ∑ i ∈ S, a i = 1) : avg a S (flag D) ≤ 10 := by
  let f := flag D
  have bound : avg a S (fun i j k => f i j k + f j k i + f k i j +
      f i k j + f k j i + f j i k) ≤ avg a S (fun _ _ _ => 60) := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (flag_cap hf i j k) (nn k)) (nn j)) (nn i)
  have const : avg a S (fun _ _ _ => 60) = 60 := by simp [avg, ← sum_mul, unit]
  have add (g h : V → V → V → ℝ) :
      avg a S (fun i j k => g i j k + h i j k) = avg a S g + avg a S h := by
    simp only [avg, mul_add, sum_add_distrib]
  have rot := rotate a S f
  have twice := (rotate a S (fun i j k => f j k i)).trans rot
  have flip := reflect a S f
  have r1 := (rotate a S (fun i j k => f i k j)).trans flip
  have r2 := (rotate a S (fun i j k => f j i k)).trans r1
  rw [add, add, add, add, add, rot, twice, flip, r1, r2, const] at bound
  change avg a S f ≤ 10
  linarith only [bound]

private def deg (D : V → V → Prop) [DecidableRel D] (a : V → ℝ)
    (S : Finset V) (i : V) : ℝ := ∑ j ∈ S, a j * bit D i j

private lemma expand (D : V → V → Prop) [DecidableRel D] (a : V → ℝ)
    (S : Finset V) (unit : ∑ i ∈ S, a i = 1) :
    avg a S (flag D) =
      ∑ i ∈ S, a i * (18 * deg D a S i +
        24 * (∑ j ∈ S, a j * (bit D i j * deg D a S j)) - 9 * deg D a S i ^ 2) := by
  unfold avg
  refine sum_congr rfl fun i _ => congrArg (a i * ·) ?_
  have inner (j : V) : (∑ k ∈ S, a k * flag D i j k) =
      bit D i j * (18 + 24 * deg D a S j - 9 * deg D a S i) := by
    simp only [flag, mul_left_comm (a _) (bit D i j), ← mul_sum]
    simp only [mul_sub, mul_add, mul_left_comm (a _) (24 : ℝ), mul_left_comm (a _) (9 : ℝ),
      sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, unit, one_mul, deg]
  simp_rw [inner]
  have eq (j : V) : a j * (bit D i j * (18 + 24 * deg D a S j - 9 * deg D a S i)) =
      18 * (a j * bit D i j) + 24 * (a j * (bit D i j * deg D a S j)) -
      9 * ((a j * bit D i j) * deg D a S i) := by ring
  rw [sum_congr rfl (fun j _ => eq j), sum_sub_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum, ← sum_mul, sq]
  rfl

private def common (D : V → V → Prop) [DecidableRel D] (a : V → ℝ)
    (T : Finset V) (i j : V) : ℝ :=
  ∑ k ∈ T, a k * (bit D i k * bit D j k)

variable [Fintype V]

omit [Fintype V] in
private lemma full (D : V → V → Prop) [DecidableRel D] (a : V → ℝ) (S : Finset V)
    (i : V) : deg D a S i = ∑ j ∈ S, PairSelection.pay D a i j := by
  simp [deg, bit, PairSelection.pay, mul_ite]

private lemma common_le (nn : ∀ i, 0 ≤ a i) (row : ∀ i, ∑ j ∈ outN D i, a j = 1)
    (S T : Finset V) (dis : Disjoint S T) (i j : V) :
    common D a T i j ≤ 1 - deg D a S i := by
  classical
  have le : common D a T i j ≤ deg D a T i := by
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (nn k)
    by_cases e : D i k <;> by_cases f : D j k <;> norm_num [bit, e, f]
  have total : deg D a (S ∪ T) i ≤ deg D a univ i := by
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ =>
      mul_nonneg (nn k) ?_
    unfold bit
    split <;> norm_num
  have eq : deg D a univ i = 1 := by
    rw [full, ← row i, outN, sum_filter]
    rfl
  rw [eq, deg, sum_union dis] at total
  change deg D a S i + deg D a T i ≤ 1 at total
  linarith only [le, total]

/-- On an internal arc i → j charge the common exterior exits to i,
and on all other ordered pairs charge them to j. -/
private lemma pair_bound (nn : ∀ i, 0 ≤ a i) (row : ∀ i, ∑ j ∈ outN D i, a j = 1)
    (S T : Finset V) (dis : Disjoint S T) (i j : V) :
    common D a T i j ≤
      1 - deg D a S j + bit D i j * deg D a S j - bit D i j * deg D a S i := by
  by_cases e : D i j
  · rw [show bit D i j = 1 by simp [bit, e]]
    linarith only [common_le nn row S T dis i j]
  have eq : common D a T i j = common D a T j i := by
    simp only [common, mul_comm (bit D i _) (bit D j _)]
  simpa [bit, e, eq] using common_le nn row S T dis j i

private lemma local_bound (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ a i)
    (row : ∀ i, ∑ j ∈ outN D i, a j = 1) (S T : Finset V)
    (unit : ∑ i ∈ S, a i = 1) (dis : Disjoint S T) :
    (∑ i ∈ S, a i * ∑ j ∈ S, a j * common D a T i j) ≤
      1801 / 1176 - 16 / 7 * ∑ i ∈ S, a i * deg D a S i := by
  let d := deg D a S
  let I := ∑ i ∈ S, a i * d i
  let P := fun i => ∑ j ∈ S, a j * (bit D i j * d j)
  let f := fun i => 18 * d i + 24 * P i - 9 * d i ^ 2
  have cap : ∑ i ∈ S, a i * f i ≤ 10 := (expand D a S unit) ▸ average_cap hf nn S unit
  have le (i : V) : (∑ j ∈ S, a j * common D a T i j) ≤
      1 - I + 45 / 392 + f i / 24 - (9 / 7) * d i := by
    have cost (j : V) (_ : j ∈ S) : a j * common D a T i j ≤
        a j - a j * d j + a j * (bit D i j * d j) - (a j * bit D i j) * d i := by
      refine (mul_le_mul_of_nonneg_left (pair_bound nn row S T dis i j) (nn j)).trans_eq ?_
      unfold d
      ring
    have b := sum_le_sum cost
    rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, unit, ← sum_mul] at b
    change _ ≤ 1 - I + P i - d i * d i at b
    unfold f
    linarith only [b, sq_nonneg (d i - 3 / 7)]
  have b := sum_le_sum (s := S) fun i _ => mul_le_mul_of_nonneg_left (le i) (nn i)
  simp only [mul_sub, mul_add, mul_div_assoc', mul_left_comm (a _) (9 / 7 : ℝ),
    sum_sub_distrib, sum_add_distrib, ← sum_div, ← mul_sum, ← sum_mul, unit] at b
  change _ ≤ 1801 / 1176 - 16 / 7 * I
  unfold I at *
  linarith only [b, cap]

variable [DecidableEq V]

/-- Weight of the middle vertices on paths from i to j. -/
def mass (D : V → V → Prop) [DecidableRel D] (a : V → ℝ) (i j : V) : ℝ :=
  ∑ k ∈ bank D i j, a k

private lemma square_expand (D : V → V → Prop) [DecidableRel D] (a : V → ℝ) (x : V) :
    (∑ y ∈ nonAdj D x, a y * mass D a x y ^ 2) =
      ∑ i ∈ outN D x, a i * ∑ j ∈ outN D x, a j * common D a (nonAdj D x) i j := by
  have eq (y : V) : mass D a x y = ∑ i ∈ outN D x, a i * bit D i y := by
    have bank_eq : bank D x y = (outN D x).filter fun i => D i y := by
      ext i; simp [mem_bank, mem_outN]
    simp [mass, bank_eq, bit, sum_filter, mul_ite]
  simp only [eq, sq, sum_mul_sum]
  simp only [common, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
  ring

/-- The second moment at one root is bounded by an affine function of
the first moment. -/
theorem second_moment (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ a i)
    (row : ∀ i, ∑ j ∈ outN D i, a j = 1) (x : V) :
    (∑ y ∈ nonAdj D x, a y * mass D a x y ^ 2) + 887 / 1176 ≤
      16 / 7 * ∑ y ∈ nonAdj D x, a y * mass D a x y := by
  have dis : Disjoint (outN D x) (nonAdj D x) :=
    disjoint_left.mpr fun _ h k => (mem_filter.mp k).2.2.1 (mem_outN.mp h)
  have le := local_bound hf nn row _ _ (row x) dis
  simp_rw [full] at le
  rw [square_expand]
  unfold mass
  rw [BankCount.outward hf]
  simp_rw [row, mul_one, row]
  unfold innerArcs
  linarith only [le]

/-- The product of two opposite path weights at x,y counts all four-cycles
with x first and y third. All possible initial positions are counted. -/
def squares (D : V → V → Prop) [DecidableRel D] (a : V → ℝ) : ℝ :=
  ∑ x, a x * ∑ y ∈ nonAdj D x, a y * (mass D a x y * mass D a y x)

private lemma swap_ordered (D : V → V → Prop) [DecidableRel D] (a : V → ℝ)
    (g : V → V → ℝ) :
    (∑ x, a x * ∑ y ∈ nonAdj D x, a y * g y x) =
      ∑ x, a x * ∑ y ∈ nonAdj D x, a y * g x y := by
  simp only [nonAdj, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have symm : (x ≠ y ∧ ¬ D y x ∧ ¬ D x y) ↔ (y ≠ x ∧ ¬ D x y ∧ ¬ D y x) :=
    ⟨fun h => ⟨h.1.symm, h.2.2, h.2.1⟩, fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  simp only [symm]
  split <;> ring

/-- Sum the two moment estimates and complete the square at 8/7.
The correction is the full weight of ordered nonedges. -/
theorem square_lower (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ a i)
    (row : ∀ i, ∑ j ∈ outN D i, a j = 1) :
    887 / 1176 * (∑ i, a i) ≤ squares D a +
      32 / 49 * ∑ i, a i * ∑ j ∈ nonAdj D i, a j := by
  let g := fun x y => 16 / 7 * mass D a x y - mass D a x y ^ 2
  have local_le (x : V) : 887 / 1176 ≤ ∑ y ∈ nonAdj D x, a y * g x y := by
    simp only [g, mul_sub, mul_left_comm (a _) (16 / 7 : ℝ), sum_sub_distrib, ← mul_sum]
    linarith only [second_moment hf nn row x]
  have total := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (local_le x) (nn x)
  rw [← sum_mul] at total
  have per (x : V) :
      (∑ y ∈ nonAdj D x, a y * g x y) + (∑ y ∈ nonAdj D x, a y * g y x) ≤
        2 * (∑ y ∈ nonAdj D x, a y * (mass D a x y * mass D a y x)) +
          64 / 49 * ∑ y ∈ nonAdj D x, a y := by
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    unfold g
    linarith only [mul_nonneg (nn y) (sq_nonneg (mass D a x y + mass D a y x - 8 / 7))]
  have both := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (per x) (nn x)
  simp only [mul_add, mul_left_comm (a _) (2 : ℝ), mul_left_comm (a _) (64 / 49 : ℝ),
    sum_add_distrib, ← mul_sum] at both
  rw [swap_ordered D a g] at both
  unfold squares
  linarith only [total, both]

/-- In the range W ≤ 3 the ordered nonedge mass is strictly less than W. -/
theorem nonedge_lt (hf : IsQFree D 3) (pos : 0 < ∑ i, a i)
    (total : ∑ i, a i ≤ 3) (row : ∀ i, ∑ j ∈ outN D i, a j = 1) :
    (∑ i, a i * ∑ j ∈ nonAdj D i, a j) < ∑ i, a i := by
  obtain ⟨i, hi, nz⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
  have sqpos : 0 < ∑ j, a j ^ 2 :=
    sum_pos' (fun j _ => sq_nonneg _) ⟨i, hi, sq_pos_of_ne_zero nz⟩
  rw [BankCount.nonedge_sum hf]
  simp only [row, mul_one]
  linarith only [sqpos, mul_le_mul_of_nonneg_left total pos.le]

/-- A uniform lower bound independent of the number of vertices. -/
theorem abundant (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ a i) (pos : 0 < ∑ i, a i)
    (total : ∑ i, a i ≤ 3) (row : ∀ i, ∑ j ∈ outN D i, a j = 1) :
    17 / 168 * (∑ i, a i) < squares D a := by
  linarith only [square_lower hf nn row, nonedge_lt hf pos total row]

/-- Both directions can carry a fixed fraction of a unit at once. -/
theorem large_product (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ a i) (pos : 0 < ∑ i, a i)
    (total : ∑ i, a i ≤ 3) (row : ∀ i, ∑ j ∈ outN D i, a j = 1) :
    ∃ x y, y ∈ nonAdj D x ∧ 17 / 168 < mass D a x y * mass D a y x := by
  by_contra! small
  have le : squares D a ≤ (17 / 168) * ∑ x, a x * ∑ y ∈ nonAdj D x, a y := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm (17 / 168 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (nn x)
    rw [mul_sum]
    refine sum_le_sum fun y hy => ?_
    rw [mul_comm (17 / 168 : ℝ)]
    exact mul_le_mul_of_nonneg_left (small x y hy) (nn y)
  linarith only [le, nonedge_lt hf pos total row, abundant hf nn pos total row]

end SquareCount
end
end LeanCH.DirectCapstone.UnitLoads
