import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row packings for the two quadratic Caccetta–Häggkvist bounds

A cell of vertices and the out-neighborhoods of its selected rows use each
vertex at most once between them. Each cell has exactly `q` rows, and each
row is used at most `q` times across the cells.
-/

namespace LeanCH.RowPacking

open Finset
variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V]

/-- Count incidences by their second coordinate. -/
private lemma incidence_sum {U W : Type*} [Fintype W] [DecidableEq W]
    (s : Finset U) (N : U → Finset W) (x : W → ℝ) :
    ∑ u ∈ s, ∑ v ∈ N u, x v =
      ∑ v, (((s.filter fun u => v ∈ N u).card : ℝ) * x v) := by
  classical
  have rows (u : U) : (∑ v ∈ N u, x v) = ∑ v, if v ∈ N u then x v else 0 := by
    simp
  simp_rw [rows]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp [← sum_filter]

/-- A finite packing certificate for an out-neighborhood function. -/
structure Certificate (q : ℕ) (N : V → Finset V) (I : Type*) [Fintype I] where
  cell : I → Finset V
  rows : I → Finset V
  partition : ∀ v, (univ.filter fun i => v ∈ cell i).card = 1
  width : ∀ i, (rows i).card = q
  capacity : ∀ u, (univ.filter fun i => u ∈ rows i).card ≤ q
  disjoint_count : ∀ i v, ((rows i).filter fun u => v ∈ N u).card +
    (if v ∈ cell i then 1 else 0) ≤ 1

private lemma clipped_square {s z : ℝ} (hs : 0 ≤ s) (hz : 0 ≤ z) (h1 : z ≤ 1) :
    z ^ 2 + (s ^ 2 - 1) * z ≤ (max 0 (s - 1 + z)) ^ 2 := by
  by_cases h : 0 ≤ s - 1 + z
  · rw [max_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (s - 1))]
  · rw [max_eq_left (le_of_not_ge h)]
    have hs1 : s ≤ 1 := by linarith
    have : z + s ^ 2 ≤ 1 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs1)]
    nlinarith [mul_nonneg hz (sub_nonneg.mpr this)]

/-- The same certificate works for every nonnegative residual threshold. -/
theorem threshold_bound {q : ℕ} (hq : 0 < q) {N : V → Finset V}
    (C : Certificate q N I) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (h1 : ∑ v, x v = 1)
    {s : ℝ} (hs : 0 ≤ s) :
    (∑ v, x v ^ 2) + s ^ 2 - 1 ≤ ∑ u, (max 0 (s - q * ∑ v ∈ N u, x v)) ^ 2 := by
  classical
  let mass (i : I) := ∑ v ∈ C.cell i, x v
  let out (u : V) := ∑ v ∈ N u, x v
  let z (u : V) := max 0 (s - q * out u)
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  have fibers (f : V → ℝ) : (∑ i, ∑ v ∈ C.cell i, f v) = ∑ v, f v := by
    rw [incidence_sum]
    simp [C.partition]
  have mass_sum : ∑ i, mass i = 1 := (fibers x).trans h1
  have mass_pos (i : I) : 0 ≤ mass i := sum_nonneg fun v _ => hx v
  have mass_le (i : I) : mass i ≤ 1 := mass_sum ▸ single_le_sum (fun j _ => mass_pos j) (mem_univ i)
  have coverage (i : I) : (∑ u ∈ C.rows i, out u) + mass i ≤ 1 := by
    dsimp [out, mass]
    rw [incidence_sum, ← h1]
    have cell_eq : (∑ v ∈ C.cell i, x v) = ∑ v, if v ∈ C.cell i then x v else 0 := by simp
    rw [cell_eq, ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    have b := C.disjoint_count i v
    by_cases h : v ∈ C.cell i
    · simp only [ite_eq_left h] at b ⊢
      have zero : ((C.rows i).filter fun u => v ∈ N u).card = 0 := by omega
      rw [zero]
      simp
    · simp [h] at b ⊢
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast b :
        (((C.rows i).filter fun u => v ∈ N u).card : ℝ) ≤ 1) (hx v)).trans_eq (one_mul _)
  have block (i : I) : (q : ℝ) * (max 0 (s - 1 + mass i)) ^ 2 ≤
      ∑ u ∈ C.rows i, z u ^ 2 := by
    have raw : (q : ℝ) * (s - 1 + mass i) ≤ ∑ u ∈ C.rows i, z u := by
      have h := sum_le_sum (s := C.rows i) (fun u _ => le_max_right 0 (s - q * out u))
      rw [sum_sub_distrib, sum_const, C.width, nsmul_eq_mul, ← mul_sum] at h
      linarith [mul_le_mul_of_nonneg_left (coverage i) pos.le]
    have sqbound : (q : ℝ) * max 0 (s - 1 + mass i) ≤ ∑ u ∈ C.rows i, z u := by
      by_cases h : 0 ≤ s - 1 + mass i
      · simpa [max_eq_right h] using raw
      · rw [max_eq_left (le_of_not_ge h), mul_zero]
        exact sum_nonneg fun u _ => le_max_left _ _
    have cs := sq_sum_le_card_mul_sum_sq (s := C.rows i) (f := z)
    rw [C.width] at cs
    have square := pow_le_pow_left₀ (mul_nonneg pos.le (le_max_left _ _)) sqbound 2
    apply le_of_mul_le_mul_left (a := (q : ℝ)) _ pos
    nlinarith only [square, cs]
  have total := sum_le_sum (s := univ) (fun i _ => block i)
  rw [← mul_sum, incidence_sum] at total
  have cap : (∑ u, (((univ.filter fun i => u ∈ C.rows i).card : ℝ) * z u ^ 2)) ≤
      (q : ℝ) * ∑ u, z u ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (by exact_mod_cast C.capacity u) (sq_nonneg _)
  have budget := le_of_mul_le_mul_left (total.trans cap) pos
  have combine := sum_le_sum (s := univ) fun i _ => clipped_square hs (mass_pos i) (mass_le i)
  rw [sum_add_distrib, ← mul_sum, mass_sum, mul_one] at combine
  have norm_le : ∑ v, x v ^ 2 ≤ ∑ i, mass i ^ 2 := by
    rw [← fibers (fun v => x v ^ 2)]
    exact sum_le_sum fun i _ => sum_sq_le_sq_sum_of_nonneg (fun v _ => hx v)
  change _ ≤ ∑ u, z u ^ 2
  linarith only [norm_le, combine, budget]

/-- The substitution-invariant quadratic form is copositive on the simplex. -/
theorem substitution_bound {q : ℕ} (hq : 0 < q) {N : V → Finset V}
    (C : Certificate q N I) (hm : 1 < Fintype.card V)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (h1 : ∑ v, x v = 1) :
    let out := fun u => ∑ v ∈ N u, x v
    0 ≤ (q : ℝ) ^ 2 * ((∑ u, out u ^ 2) - (∑ u, out u) ^ 2 / (Fintype.card V - 1 : ℝ))
      + 1 - ∑ v, x v ^ 2 := by
  classical
  dsimp only
  let out (u : V) := ∑ v ∈ N u, x v
  let s := (q : ℝ) * (∑ u, out u) / (Fintype.card V - 1 : ℝ)
  have den : 0 < (Fintype.card V - 1 : ℝ) := sub_pos.mpr (by exact_mod_cast hm)
  have hs : 0 ≤ s := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg
    (fun u _ => sum_nonneg fun v _ => hx v))) den.le
  have bound := threshold_bound hq C x hx h1 hs
  have unclip (r : ℝ) : (max 0 r) ^ 2 ≤ r ^ 2 := by
    rcases le_total 0 r with h | h
    · simp [max_eq_right h]
    · simpa [max_eq_left h] using sq_nonneg r
  have h := bound.trans (sum_le_sum fun u _ => unclip (s - q * out u))
  have expand (u : V) : (s - q * out u) ^ 2 = s ^ 2 - 2*s*q*out u + (q : ℝ)^2 * out u ^ 2 := by ring
  simp_rw [expand] at h
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← mul_sum] at h
  change 0 ≤ (q : ℝ)^2 * ((∑ u, out u ^ 2) - (∑ u, out u)^2 / _) + 1 - _
  have identity : (Fintype.card V : ℝ) * s ^ 2 - 2 * s * q * (∑ u, out u) +
      (q : ℝ) ^ 2 * (∑ u, out u ^ 2) - s ^ 2 =
      (q : ℝ) ^ 2 * ((∑ u, out u ^ 2) - (∑ u, out u) ^ 2 / (Fintype.card V - 1 : ℝ)) := by
    dsimp [s]
    field_simp [den.ne']
    ring
  linarith only [h, identity]

omit [DecidableEq V] in
/-- Exact defect of one side of a unit singular pair, after clearing both denominators.
Apply this result to the transpose for the second defect. -/
theorem unit_pair_defect (N : V → Finset V) (x y : V → ℝ) (t q : ℝ)
    (unit_x : ∑ u, x u ^ 2 = 1) (unit_y : ∑ u, y u ^ 2 = 1)
    (row : ∀ u, t * (∑ v ∈ N u, x v) = (∑ v, x v) - y u) :
    let a := ∑ v, x v
    let b := ∑ v, y v
    let m : ℝ := Fintype.card V
    let out := fun u => ∑ v ∈ N u, x v
    t ^ 2 * (q ^ 2 * ((m - 1) * (∑ u, out u ^ 2) - (∑ u, out u) ^ 2) +
      (m - 1) * (a ^ 2 - ∑ u, x u ^ 2)) =
      -(q ^ 2 - t ^ 2) * (m - 1) * (a ^ 2 - 1) - q ^ 2 * (a - b) ^ 2 := by
  classical
  dsimp only
  let a := ∑ v, x v
  let b := ∑ v, y v
  let out (u : V) := ∑ v ∈ N u, x v
  let m : ℝ := Fintype.card V
  have first : t * (∑ u, out u) = m * a - b := by
    rw [mul_sum]
    change (∑ u, t * ∑ v ∈ N u, x v) = _
    simp_rw [row]
    simp [m, a, b, sum_sub_distrib]
  have point (u : V) : t ^ 2 * out u ^ 2 = a ^ 2 - (2 * a) * y u + y u ^ 2 := by
    rw [← mul_pow, show t * out u = a - y u from row u]
    ring
  have second : t ^ 2 * (∑ u, out u ^ 2) = m * a ^ 2 - (2 * a) * b + 1 := by
    rw [mul_sum]
    simp_rw [point]
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, unit_y]
  rw [unit_x]
  change t ^ 2 * (q ^ 2 * ((m - 1) * (∑ u, out u ^ 2) - (∑ u, out u) ^ 2) +
    (m - 1) * (a ^ 2 - 1)) = _
  change _ = -(q ^ 2 - t ^ 2) * (m - 1) * (a ^ 2 - 1) - q ^ 2 * (a - b) ^ 2
  linear_combination q ^ 2 * (m - 1) * second -
    q ^ 2 * (t * (∑ u, out u) + (m * a - b)) * first

end LeanCH.RowPacking

/-- info: 'LeanCH.RowPacking.unit_pair_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.RowPacking.unit_pair_defect

/-- info: 'LeanCH.RowPacking.threshold_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.RowPacking.threshold_bound

/-- info: 'LeanCH.RowPacking.substitution_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.RowPacking.substitution_bound

