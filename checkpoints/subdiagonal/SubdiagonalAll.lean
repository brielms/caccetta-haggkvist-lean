import checkpoints.subdiagonal.SubdiagonalFinite
import checkpoints.subdiagonal.StationaryCH34
import checkpoints.subdiagonal.GeneralSubdiagAll
import checkpoints.subdiagonal.TiltedBallWalkQ2
import checkpoints.subdiagonal.ParabolaCollarRelV
import checkpoints.subdiagonal.UniformSubdiagDelta
import checkpoints.subdiagonal.TiltedBallWalkQ3Odd
import checkpoints.subdiagonal.TiltedBallWalkDelta
import checkpoints.subdiagonal.BallQuadraticBridge
import checkpoints.subdiagonal.EvenSubdiag3Uncond
import checkpoints.subdiagonal.ParabolicBackwardJump
import checkpoints.subdiagonal.TentKernelReachB2Walk
import checkpoints.subdiagonal.TentKernelEvenCone

/-!
# Subdiagonal Engine Aggregator (`checkpoints/subdiagonal/SubdiagonalAll.lean`)

Single entry point for the unconditional all-`q` subdiagonal formalization stack (`r > q`),
extending the 100%-closed above-diagonal engine (`checkpoints/above_diagonal/AboveDiagonalAll.lean`)
with ZERO edits to `checkpoints/above_diagonal/` or `Capstone.lean`:

- **100% First Subdiagonal (`r = q + 1`, ALL `q ≥ 1`, general non-biregular):**
  `chdegAt_subdiag1_all`, `CH_first_subdiagonal_all`
- **Second Subdiagonal Tail (`r = q + 2`, ALL `q ≥ 65`, both odd and even `q`, zero lookup tables):**
  `chdegAt_subdiag2_ge_65`, `chdegAt_subdiag2_ge_395`
- **Third Subdiagonal Tail (`r = q + 3`, ALL odd `q ≥ 77` & ALL even `q ≥ 304`, full tail `q ≥ 304`, zero lookup tables):**
  `chdegAt_subdiag3_odd_ge_77`, `chdegAt_parabolic_tent_even_23`, `chdegAt_subdiag3_even_ge_6000`, `chdegAt_subdiag3_ge_6000`
- **Log-Free Parabolic Tent-Kernel Cone (ALL even `q ≥ 304`, `3 ≤ Δ`, `(24Δ - 4)(Δ - 1) < q + Δ - 1`, plus reach-`(b + 2)` redistribution engine):**
  `chdegAt_parabolic_tent_even_23`, `no_sinkSCC_nonfan_dip_contra_gen`, `tent_odd_b2_slack_order`, `tent_even_b2_slack_order`
- **Parabolic Backward-Jump Firewall & General-`Δ` Discharging:**
  `strong_dropBase_firewall`, `ballWalk_parabolic_odd`, `ballWalk_parabolic_even`
- **General-`Δ` 1-Bit Exponentially Tilted Ball-Walk Engine (`3 ≤ Δ ≤ q / 4`, odd `q ≥ 15` & even `q ≥ 50`):**
  `ballWalk_tilted_delta_odd`, `tiltedBallWalkDelta_odd_contradiction`,
  `even_sR0_expect_gt_neg_one`, `ballWalk_tilted_delta_even`, `tiltedBallWalkDelta_even_contradiction`
- **Uniform General-`Δ` Subdiagonal Engine (`1 ≤ Δ`, `65 ≤ q`, `57 + 4 * Δ ≤ q`, asymptotic `r ≤ 1.25 q`):**
  `closed_shell_retained_budget_of_no_minFanDelta`, `rootStratDelta_floor`, `rootStratQ2_floor_ge_65`
- **Uniform Parabolic Subdiagonal Collar Floor (`70 r² < q³`, ALL `r ≥ q + 2`, breaking `r > 2q` at `q ≥ 281`, + `pLin (q + 2)` for ALL `q ≥ 65`):**
  `subdiag_parabola_collar_floor_70`, `subdiag_pLin_collar_floor_70`, `subdiag_lin_collar_floor_q2_ge_65`
- **All-`q` Bi-Regular First Subdiagonal (`r = q + 1`, ALL `q ≥ 1`):**
  `biregular_subdiag1_ch_all`, `biregular_subdiag1_ch_q4`, `biregular_subdiag1_ch_ge_45`
- **All-`q` Complete-Fan Dichotomy & Sharp `P_alt` Collar Floor (`q ≥ 9`):**
  `subdiag1_forces_complete_fan_all_ge_9`, `pAlt_all_ge_9`
- **Row `q = 1, 2` (ALL `r ≥ 1`) & `r ≤ 9` (ALL `q ≥ 1`):**
  `chdegAt_1_all`, `chdegAt_2_all`, `chdegAt_r_le_9_all`
- **Stationary Walk Theorems & `CHdegAt 3 4`:** `exists_stationary_dist`, `stationary_inDeg_ge`,
  `stationary_L2_ge`, `chdegAt_3_4_stationary`
- **Subdiagonal Wedge (`r = q + 2`, `38 ≤ q`, and `q + 2 ≤ r ≤ 2q ∧ 450 r² < q³`):**
  `subdiag_lin_collar_floor_q2_ge_38`, `subdiag_lin_collar_floor_450`
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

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
/-- info: 'LeanCH.Subdiagonal.pAlt_all_ge_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.pAlt_all_ge_9
/-- info: 'LeanCH.Subdiagonal.subdiag1_forces_complete_fan_all_ge_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.subdiag1_forces_complete_fan_all_ge_9
/-- info: 'LeanCH.Subdiagonal.biregular_subdiag1_ch_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.biregular_subdiag1_ch_all
/-- info: 'LeanCH.Subdiagonal.chdegAt_subdiag1_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.chdegAt_subdiag1_all
/-- info: 'LeanCH.Subdiagonal.CH_first_subdiagonal_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.CH_first_subdiagonal_all
/-- info: 'LeanCH.Subdiagonal.chdegAt_subdiag2_ge_395' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.chdegAt_subdiag2_ge_395
/-- info: 'LeanCH.Subdiagonal.subdiag_parabola_collar_floor_70' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.subdiag_parabola_collar_floor_70
/-- info: 'LeanCH.Subdiagonal.subdiag_pLin_collar_floor_70' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.subdiag_pLin_collar_floor_70
/-- info: 'LeanCH.Subdiagonal.subdiag_lin_collar_floor_q2_ge_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.subdiag_lin_collar_floor_q2_ge_65
/-- info: 'LeanCH.Subdiagonal.closed_shell_retained_budget_of_no_minFanDelta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.closed_shell_retained_budget_of_no_minFanDelta
/-- info: 'LeanCH.Subdiagonal.rootStratDelta_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.rootStratDelta_floor
/-- info: 'LeanCH.Subdiagonal.rootStratQ2_floor_ge_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.rootStratQ2_floor_ge_65
/-- info: 'LeanCH.Subdiagonal.chdegAt_subdiag2_ge_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.chdegAt_subdiag2_ge_65
/-- info: 'LeanCH.Subdiagonal.chdegAt_subdiag3_odd_ge_77' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.chdegAt_subdiag3_odd_ge_77
/-- info: 'LeanCH.Subdiagonal.ballWalk_tilted_delta_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.ballWalk_tilted_delta_odd
/-- info: 'LeanCH.Subdiagonal.tiltedBallWalkDelta_odd_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tiltedBallWalkDelta_odd_contradiction
/-- info: 'LeanCH.Subdiagonal.even_sR0_expect_gt_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.even_sR0_expect_gt_neg_one
/-- info: 'LeanCH.Subdiagonal.ballWalk_tilted_delta_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.ballWalk_tilted_delta_even
/-- info: 'LeanCH.Subdiagonal.tiltedBallWalkDelta_even_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tiltedBallWalkDelta_even_contradiction
/-- info: 'LeanCH.Subdiagonal.chdegAt_subdiag3_even_ge_6000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.chdegAt_subdiag3_even_ge_6000
/-- info: 'LeanCH.Subdiagonal.chdegAt_subdiag3_ge_6000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.chdegAt_subdiag3_ge_6000
/-- info: 'LeanCH.Subdiagonal.strong_dropBase_firewall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.strong_dropBase_firewall
/-- info: 'LeanCH.Subdiagonal.ballWalk_parabolic_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.ballWalk_parabolic_odd
/-- info: 'LeanCH.Subdiagonal.ballWalk_parabolic_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.ballWalk_parabolic_even
/-- info: 'LeanCH.Subdiagonal.tent_odd_b2_slack_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_odd_b2_slack_order
/-- info: 'LeanCH.Subdiagonal.tent_even_b2_slack_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_even_b2_slack_order
/-- info: 'LeanCH.Subdiagonal.no_sinkSCC_nonfan_dip_contra_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.no_sinkSCC_nonfan_dip_contra_gen
/-- info: 'LeanCH.Subdiagonal.chdegAt_parabolic_tent_even_23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.chdegAt_parabolic_tent_even_23
