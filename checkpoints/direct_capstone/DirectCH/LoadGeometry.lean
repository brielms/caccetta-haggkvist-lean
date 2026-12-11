import checkpoints.direct_capstone.DirectCH.UnitLoads
import checkpoints.direct_capstone.DirectCH.Bypass

/-! # Geometry of a least counterexample with unit loads -/

set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section
namespace UnitLoads

variable {V : Type*} [Fintype V] [Nonempty V] {q : ℕ}
    {D : V → V → Prop} [DecidableRel D] {w : V → ℝ}

namespace First

variable (F : First D q w)
include F

/-- With cutoff two, each incoming load would be strictly less
than one. The two weighted sums of loads agree. -/
theorem cutoff : 3 ≤ q := by
  classical
  have hq := F.hq
  by_contra! small
  have bound : ∑ i, w i ≤ 2 := F.fits.1.trans (by exact_mod_cast (show q ≤ 2 by omega))
  have low (i : V) : ∑ j ∈ inN D i, w j < 1 := by
    have dis : Disjoint (inN D i) (outN D i) := disjoint_left.mpr
      (fun j hj h => isQFree_asym hq F.free (mem_inN.mp hj) (mem_outN.mp h))
    have irr := isQFree_irrefl (by omega) F.free i
    have outside : i ∉ inN D i ∪ outN D i := by simp [mem_inN, mem_outN, irr]
    have total := sum_le_sum_of_subset_of_nonneg
      (subset_univ (insert i (inN D i ∪ outN D i))) (fun j _ _ => (F.pos j).le)
    rw [sum_insert outside, sum_union dis] at total
    linarith only [total, bound, F.fits.2 i, F.pos i]
  have lt : (∑ i, w i * ∑ j ∈ inN D i, w j) < ∑ i, w i * ∑ j ∈ outN D i, w j :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
      mul_lt_mul_of_pos_left ((low i).trans_le (F.fits.2 i)) (F.pos i)
  apply lt.ne
  simp only [inN, outN, sum_filter, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> ring

theorem order : 2 * q + 3 ≤ Fintype.card V := by
  by_contra! bad
  obtain ⟨i, h⟩ := weighted_vertex_le_twice_add_two F.cutoff F.free (by omega) w F.pos
  linarith only [F.pos i, F.fits.1, h,
    mul_le_mul_of_nonneg_left (F.fits.2 i) (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

/-- If a coordinate could pay for a whole step of the cutoff, shortcut
that vertex. The remaining graph would already fail at q − 1. -/
theorem price (j : V) : w j + ((q : ℝ) - 1) < ∑ i, w i := by
  classical
  have hq := F.cutoff
  have size := F.order
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, hi⟩ := exists_ne j
  let _ : Nonempty {i : V // i ≠ j} := ⟨⟨i, hi⟩⟩
  by_contra! le
  apply F.prior (q - 1) (Fintype.card {i : V // i ≠ j}) (.inl (by omega))
  apply failure (by omega : 2 ≤ q - 1) (CycleExterior.bypass_free F.free j)
    (a := fun i => w i) (fun i => F.pos i)
  refine ⟨?_, CycleExterior.bypass_rows (by omega) F.free w F.pos F.fits.2 j⟩
  rw [Fintype.sum_eq_add_sum_subtype_ne w j] at le
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  exact le_of_add_le_add_left le

theorem price_lt_one (j : V) : w j < 1 := by
  linarith only [F.price j, F.fits.1]

/-- A first support branches at every vertex. -/
theorem branch (i : V) : 2 ≤ (outN D i).card := by
  have lt : ∑ j ∈ outN D i, w j < ∑ _j ∈ outN D i, (1 : ℝ) := by
    have ne : (outN D i).Nonempty := by
      by_contra hn
      have h := F.fits.2 i
      rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at h
      norm_num at h
    exact sum_lt_sum_of_nonempty ne fun j _ => F.price_lt_one j
  have gt := (F.fits.2 i).trans_lt lt
  simp only [sum_const, nsmul_eq_mul, mul_one] at gt
  exact_mod_cast gt

/-- Transferring one unit from a dominated column to a dominating
column would raise every row weakly at zero total cost. -/
theorem separate (x y : V) (hne : x ≠ y) : ∃ z, D z x ∧ ¬ D z y := by
  classical
  by_contra! sub
  let c := fun j => (if j = y then (1 : ℝ) else 0) - (if j = x then 1 else 0)
  have ne : c ≠ 0 := by intro h; have := congrFun h x; norm_num [c, hne] at this
  have gain (i : V) : 0 ≤ ∑ j ∈ outN D i, c j := by
    simp only [c, sum_sub_distrib, sum_ite_eq', mem_outN]
    by_cases hx : D i x
    · simp [hx, sub i hx]
    simp only [hx, ↓reduceIte, sub_zero]
    split <;> norm_num
  have h := F.strict_direction ne gain
  simp [c, sum_sub_distrib] at h

end First

end UnitLoads
end
end LeanCH.DirectCapstone
