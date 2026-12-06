import checkpoints.subdiagonal.SubdiagonalFinite
import checkpoints.subdiagonal.StationaryCH34

/-!
# Subdiagonal Engine Aggregator (`checkpoints/subdiagonal/SubdiagonalAll.lean`)

Single entry point for the unconditional all-`q` subdiagonal formalization stack (`r > q`),
extending the 100%-closed above-diagonal engine (`checkpoints/above_diagonal/AboveDiagonalAll.lean`)
with ZERO edits to `checkpoints/above_diagonal/` or `Capstone.lean`:

- **Row `q = 1, 2` (ALL `r ≥ 1`):** `chdegAt_1_all`, `chdegAt_2_all`
- **Stationary Walk Theorems & `CHdegAt 3 4`:** `exists_stationary_dist`, `stationary_inDeg_ge`
  (Theorem A, all `r ≥ 1`), `stationary_L2_ge` (Theorem B, all `q ≥ 2`), `chdegAt_3_4_stationary`
- **Bi-Regular `q = 4, r = 5`:** `biregular_subdiag1_ch_q4`
- **Theorem 1 (`r = q + 1`, ALL `46 ≤ q`):** `subdiag1_collar_floor_ge_46`
- **Theorem 2A (`r = q + 2`, ALL `38 ≤ q`):** `subdiag_lin_collar_floor_q2_ge_38`
- **Theorem 2B (Full Subdiagonal Wedge `q + 2 ≤ r ≤ 2q ∧ 450 r² < q³`):**
  `subdiag_lin_collar_floor_450`
- **Theorem 3 (`r = q + 1`, ALL `45 ≤ q`):** `subdiag1_forces_complete_fan_ge_45`
- **All-`q` Complete-Fan Laws:** `completeFan_contraction_in_deficit`,
  `subdiag1_biregular_complete_fan_order` (Theorem M1)
- **Bi-Regular `CHdegAt q (q + 1)` (ALL `q ∈ {1, 2, 3, 4}` and ALL `45 ≤ q`):**
  `biregular_subdiag1_ch_ge_45`, `biregular_subdiag1_ch_q4`
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-- Unconditional `CHdegAt q r` for ALL `1 ≤ q` and ALL `1 ≤ r ≤ 9` (above AND below the diagonal!),
removing the unused `r ≤ q` hypothesis from `Core.ch_base_r_le_9`. Immediately closes `r = q + 1`
for all `q ∈ {1, ..., 8}` (non-biregular included!). -/
theorem chdegAt_r_le_9_all {q r : ℕ} (hq : 1 ≤ q) (r1 : 1 ≤ r) (r9 : r ≤ 9) : CHdegAt q r := by
  apply chdegAt_of_range hq
  intro n D hn hle hloop hdeg
  have hceil : CH.ceilDiv n r ≤ q := by
    unfold CH.ceilDiv
    exact (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < r)).mpr (by
      have := Nat.mul_comm q r; omega)
  obtain ⟨L, hL, hlen⟩ := LeanCH.Results.degree_one_to_nine D hn r1 r9 hloop hdeg
  exact ⟨L, hL, hlen.trans hceil⟩

/-- Unconditional `CHdegAt 1 r` for ALL `r ≥ 1`: every nonempty loopless digraph with out-degree `r`
has `r < V.card`. -/
theorem chdegAt_1_all {D : CH.Digraph} {V : Finset ℕ} {r : ℕ}
    (ne : V.Nonempty) (free : QFree D V 1)
    (reg : ∀ v ∈ V, (outN D V v).card = r) :
    1 * r < V.card := by
  obtain ⟨u, hu⟩ := ne
  have hu_not : u ∉ outN D V u := fun hm => loopfree free le_rfl hu (mem_outN.mp hm).2
  have hsub : insert u (outN D V u) ⊆ V :=
    insert_subset hu (fun y hy => (mem_outN.mp hy).1)
  have hc := card_le_card hsub
  rw [card_insert_of_notMem hu_not, reg u hu] at hc
  omega

/-- Unconditional `CHdegAt 2 r` for ALL `r ≥ 1`: every nonempty `2`-free `r`-out-regular digraph
has `2 * r < V.card`. -/
theorem chdegAt_2_all {D : CH.Digraph} {V : Finset ℕ} {r : ℕ}
    (ne : V.Nonempty) (free : QFree D V 2)
    (reg : ∀ v ∈ V, (outN D V v).card = r) :
    2 * r < V.card := by
  classical
  have hrow : ∀ u ∈ V, 1 + (outN D V u).card + (inN D V u).card ≤ V.card := by
    intro u hu
    have hu_nout : u ∉ outN D V u := fun hm => loopfree free (by decide) hu (mem_outN.mp hm).2
    have hu_nin : u ∉ inN D V u := fun hm => loopfree free (by decide) hu (mem_inN.mp hm).2
    have hdisj : Disjoint (outN D V u) (inN D V u) := by
      apply disjoint_left.mpr
      intro v hvo hvi
      exact free u 2 (by decide) le_rfl
        (.step (mem_outN.mp hvo).1 (mem_outN.mp hvo).2 (.step hu (mem_inN.mp hvi).2 (.refl u)))
    have hsub : insert u (outN D V u ∪ inN D V u) ⊆ V :=
      insert_subset hu (union_subset (fun v hv => (mem_outN.mp hv).1)
        (fun v hv => (mem_inN.mp hv).1))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hu_nout, hu_nin]), card_union_of_disjoint hdisj] at hc
    omega
  have hsum := sum_le_sum hrow
  have hswap : ∑ u ∈ V, (inN D V u).card = ∑ u ∈ V, (outN D V u).card := by
    have h1 : ∀ u ∈ V, (inN D V u).card = ∑ v ∈ V, if D v u = true then 1 else 0 := by
      intro u _; rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; rfl
    have h2 : ∀ v ∈ V, (outN D V v).card = ∑ u ∈ V, if D v u = true then 1 else 0 := by
      intro v _; rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; rfl
    rw [sum_congr rfl h1, sum_comm]
    exact (sum_congr rfl h2).symm
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hsum
  rw [hswap] at hsum
  have hout : ∑ u ∈ V, (outN D V u).card = V.card * r := by
    rw [sum_congr rfl fun u hu => reg u hu, sum_const, smul_eq_mul]
  rw [hout] at hsum
  have hpos : 0 < V.card := card_pos.mpr ne
  nlinarith only [hsum, hpos]

/-- Unconditional bi-regular `CHdegAt 4 5` (`q = 4, r = 5`):
closes via Lemma B1 + `TightPair` (no-fan branch) and Theorem M1 (complete-fan branch). -/
theorem biregular_subdiag1_ch_q4 {D : CH.Digraph} {V : Finset ℕ}
    (ne : V.Nonempty) (free : QFree D V 4)
    (outReg : ∀ v ∈ V, (outN D V v).card = 5)
    (inReg : ∀ v ∈ V, (inN D V v).card = 5) :
    4 * 5 < V.card := by
  by_contra! hV
  by_cases hfan : ∃ N T, IsCompleteFan D V 4 N T
  · obtain ⟨N, T, fan⟩ := hfan
    have hge := subdiag1_biregular_complete_fan_order (q := 4) (by decide) free outReg inReg fan
    omega
  · push Not at hfan
    have hfloors : ∀ j ≤ 4 - 4 / 2, ∀ u ∈ V,
        (4 + 1) * j ≤ (puncture D V u j).card + allowance 4 j := by
      intro j hj u hu
      have hj2 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj2 with rfl | rfl | rfl
      · simp
      · rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by decide) hu, outReg u hu]
        omega
      · have hL2 : 5 ≤ (bfs D V u 2).card := by
          by_contra hlt
          exact hfan (outN D V u) (bfs D V u 2)
            (bfs2_lt_implies_completeFan (q := 4) (by decide) free hu outReg (by omega)).1
        rw [puncture_card, show Icc 1 2 = {1, 2} by decide,
            sum_pair (by decide : (1 : ℕ) ≠ 2), bfs_one_eq_outN free (by decide) hu, outReg u hu]
        omega
    have hgt := subdiag1_order_of_ideal_floor_allow (q := 4) (by decide) ne free outReg hfloors
    omega

/-- Combined bi-regular `CHdegAt q (q + 1)` outside the 36-integer window `9 ≤ q ≤ 44`:
closes every `1 ≤ q ≤ 8` unconditionally (via `chdegAt_r_le_9_all`) and every `45 ≤ q`
(via `biregular_subdiag1_ch_ge_45`). -/
theorem biregular_subdiag1_ch_outside_9_44 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq1 : 1 ≤ q) (hgap : q ≤ 8 ∨ 45 ≤ q)
    (ne : V.Nonempty) (free : QFree D V q)
    (outReg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (inReg : ∀ v ∈ V, (inN D V v).card = q + 1) :
    q * (q + 1) < V.card := by
  rcases hgap with hle8 | hge45
  · exact chdegAt_r_le_9_all hq1 (by omega) (by omega) D V ne
      (fun v hv => (outReg v hv).ge) free
  · exact biregular_subdiag1_ch_ge_45 hge45 ne free outReg inReg

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.chdegAt_r_le_9_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.chdegAt_r_le_9_all
/-- info: 'LeanCH.Subdiagonal.chdegAt_1_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.chdegAt_1_all
/-- info: 'LeanCH.Subdiagonal.chdegAt_2_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.chdegAt_2_all
/-- info: 'LeanCH.Subdiagonal.biregular_subdiag1_ch_q4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.biregular_subdiag1_ch_q4
/-- info: 'LeanCH.Subdiagonal.biregular_subdiag1_ch_outside_9_44' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.biregular_subdiag1_ch_outside_9_44
