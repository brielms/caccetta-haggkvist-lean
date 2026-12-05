import checkpoints.shen_extension.CHRootExclusionsCore
import checkpoints.dist_flag_n4_20261203.PublicDistFlagN4
import checkpoints.dist_flag_univ_20261203.PublicDistFlagUniv
import checkpoints.above_diagonal.AboveDiagonalAll
import checkpoints.kernel_20261201.PublicPairBoost
import checkpoints.fisher_ssnc.OutdegreeGrowth
import checkpoints.fisher_ssnc.FiveTriangle
import checkpoints.fisher_ssnc.CdfDistFlag
import checkpoints.fisher_ssnc.CdfVarianceFlag
import checkpoints.shen_extension.CatalogSyncStructuralBounds
import LeanCH.BR.BRWeightedArcCore

namespace LeanCH.BR.CHRootExclusions
open Finset BRq2 BRq3 BR45 WeightedSD

/-- Transpose the equalizer on a minimal failing induced carrier. -/
theorem smallRow_of_noInFork {q : ℕ} {D : CH.Digraph} {V : Finset ℕ} (hq : 3 ≤ q)
    (free : QFree D V q) (fork : OutFork.NoOutFork (fun i j => D j i) V) : SmallRow q D V := by
  by_contra bad
  obtain ⟨z, hz, ne, strict⟩ := strict_witness_of_not_smallRow bad
  have proper (U : Finset ℕ) (sub : U ⊆ V) (lt : U ≠ V) : SmallRow q D U := by
    have smaller : U.card < V.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, lt⟩)
    exact smallRow_of_noInFork hq (free.mono_set sub)
      (fun i hi j hj k hk => fork i (sub hi) j (sub hj) k (sub hk))
  obtain ⟨_, p, c, high, _, pos, _, unit, _, cols⟩ := strict_pair_of_proper_smallRow proper ne z hz strict
  apply (OutFork.smallRow_of_noOutFork hq free.reverse fork).no_strict ne p (fun i hi => (pos i hi).le)
  intro i hi
  change mass V p < col q D V p i
  rw [unit, cols i hi]
  exact high
termination_by V.card

/-- The unit weight converts a small-row witness to the strict order bound. -/
theorem order_of_smallRow {q r : ℕ} {D : CH.Digraph} {V : Finset ℕ} (small : SmallRow q D V)
    (ne : V.Nonempty) (degree : ∀ u ∈ V, r ≤ (outN D V u).card) : q*r < V.card := by
  obtain ⟨u, hu, bill⟩ := small (fun _ => 1) (by intros; norm_num) ne
  have count : 1 + q * (outN D V u).card ≤ V.card := by
    have h : (1 : ℚ) + q * (outN D V u).card ≤ V.card := by
      simpa [row, outW_eq_mass, mass] using bill
    exact_mod_cast h
  exact (Nat.mul_le_mul_left q (degree u hu)).trans_lt (by omega)

/-- One real vertex pays both the incoming and outgoing terms. -/
theorem growth_order {q r t : ℕ} {D : CH.Digraph} {V : Finset ℕ} (hq : 3 ≤ q)
    (ne : V.Nonempty) (free : QFree D V q) (degree : ∀ u ∈ V, r ≤ (outN D V u).card)
    (incoming : ∀ u ∈ V, t ≤ (inN D V u).card) :
    1 + Fisher.Growth.coefficient q * r + t ≤ (V.card : ℝ) := by
  obtain ⟨u, hu, bound⟩ := Fisher.Growth.qfree_degree_vertex hq ne free
  have root := (Fisher.Growth.shellRoot_spec hq).1
  have pos : 0 ≤ Fisher.Growth.coefficient q := by
    unfold Fisher.Growth.coefficient
    exact div_nonneg (by linarith) (by linarith)
  have lo : (r : ℝ) ≤ (outN D V u).card := by exact_mod_cast degree u hu
  have li : (t : ℝ) ≤ (inN D V u).card := by exact_mod_cast incoming u hu
  calc
    _ ≤ 1 + Fisher.Growth.coefficient q * (outN D V u).card + (inN D V u).card := by
      exact add_le_add (add_le_add (le_refl (1 : ℝ)) (mul_le_mul_of_nonneg_left lo pos)) li
    _ ≤ _ := bound

theorem excludes {n s q D} (hn : 0 < n) (hs : 0 < s) (hq2 : 2 ≤ q) (hcover : n ≤ q * s)
    (hloop : CH.Loopless D n) (hdegree : CH.MinOutdegreeAtLeast D n s)
    (missing : ¬CH.HasDirectedCycleAtMost D n q) (g : Gate) : ¬Holds n s q D g := by
  by_cases base : g ∈ baseGates
  · exact excludes_base hn hs hq2 hcover hloop hdegree missing g base
  have free := qfree_of_noShort hloop missing
  have ne : (range n).Nonempty := ⟨0, mem_range.mpr hn⟩
  have deg (u) (hu : u ∈ range n) := Compose.FloorSix.out_card hdegree (mem_range.mp hu)
  have cap : (range n).card ≤ q*s := by simpa using hcover
  have hq : 3 ≤ q := by
    by_contra! low
    have eq : q = 2 := by omega
    subst q
    exact missing (Compose.Boundary.ch_of_boundaryRegular hs (cutoff_two s) hn hcover hloop hdegree)
  have short {k : ℕ} (le : k ≤ q) (hit : CH.HasDirectedCycleAtMost D n k) : False := by
    obtain ⟨vs, cycle, length⟩ := hit
    exact missing ⟨vs, cycle, length.trans le⟩
  cases g with
  | densityCdf => exact fun ⟨le,fit⟩ => short le (Fisher.CdfFlags.ch_q3_34665421_100000000 D hn hloop hdegree fit)
  | densityCdfVariance => exact fun ⟨le,fit⟩ => short le (Fisher.CdfFlags.Variance.ch_q3_86659_250000 D hn hloop hdegree fit)
  | missingStar => exact fun ⟨_,star⟩ => CatalogSync.missing_star_false free hq hs deg star
  | missingMatchingThree =>
    rintro ⟨rfl,matching⟩
    exact cap.not_gt (order_of_smallRow (CatalogSync.smallRow_three_of_law free
      (CatalogSync.missing_matching_law free (by decide) ne matching)) ne deg)
  | densityThree => exact fun ⟨le, fit⟩ => short le (Results.ch_q3_17_49 D hn hloop hdegree fit)
  | fiveTriangle => exact fun ⟨le, fit⟩ => short le (Fisher.Five.ch_q3_171_500 D hn hloop hdegree fit)
  | densityFour => exact fun ⟨le, fit⟩ => short le (Results.ch_q4_21_80 D hn hloop hdegree fit)
  | densityFive => exact fun ⟨le, fit⟩ => short le (Results.ch_q5_43_200 D hn hloop hdegree fit)
  | densitySix => exact fun ⟨le, fit⟩ => short le (Results.ch_q6_9_50 D hn hloop hdegree fit)
  | diagonal => exact fun row => cap.not_gt (Results.above_diagonal_all row D _ ne deg free)
  | pairCubic => exact fun ⟨row, cube⟩ => cap.not_gt (LeanCH.Kernel.PairBoostV2.ch_cubic_43 row cube D _ ne deg free)
  | noOutFork => exact fun fork => cap.not_gt (OutFork.order_of_noOutFork hq free fork ne deg)
  | noInFork => exact fun fork => cap.not_gt (order_of_smallRow (smallRow_of_noInFork hq free fork) ne deg)
  | modularClusters =>
    rintro ⟨small, clusters⟩
    exact cap.not_gt (ClusterNonModularity.minOutDeg_lt_of_modular_clusters_and_twin_sinks
      (by omega) (by simpa using small) free ne deg clusters)
  | outGrowth =>
    have bound := (Fisher.Growth.qfree_outdegree_only hq2 hs ne free deg).1
    rw [card_range] at bound
    exact bound.not_gt
  | balancedGrowth =>
    rintro ⟨incoming, large⟩
    have bound := growth_order hq ne free deg incoming
    rw [card_range] at bound
    change (n : ℝ) < 1 + (Fisher.Growth.coefficient q + 1) * s at large
    linarith only [bound, large]
  | _ => simp [baseGates] at base

/-- info: 'LeanCH.BR.CHRootExclusions.smallRow_of_noInFork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smallRow_of_noInFork

/-- info: 'LeanCH.BR.CHRootExclusions.order_of_smallRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_of_smallRow

/-- info: 'LeanCH.BR.CHRootExclusions.growth_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms growth_order

/-- info: 'LeanCH.BR.CHRootExclusions.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms excludes

end LeanCH.BR.CHRootExclusions
