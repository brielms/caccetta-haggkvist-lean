import checkpoints.shen_extension.PublicResults
import checkpoints.pair_count_20261130.PublicPairCount
import checkpoints.kernel_20261201.PublicPairBoost
import checkpoints.kernel_20261201.PublicGradedKernel
import checkpoints.laws_external_20261130.PublicShapeRegistry
import checkpoints.laws_external_20261130.PublicFrontier
import checkpoints.laws_external_20261130.PublicExcursion
import checkpoints.laws_external_20261130.PublicLevels
import checkpoints.laws_external_20261130.PublicAssembly
import checkpoints.graph_classes_20261130.GraphCover
import checkpoints.graph_classes_20261130.NoOutFork
import checkpoints.compromise_eleven_20261201.el_Order
import checkpoints.compromise_generic_20261201.cg_CyclicPotential

/-!
# Unified Public Frontier Barrel (`checkpoints/PublicFrontier.lean`)

Imports all 13 public theorem entrypoints across the repository in a single Lean environment
(1,506 transitive modules, zero declaration collisions) and pins the core headline theorems
to standard axioms `[propext, Classical.choice, Quot.sound]`.

Acts as the live compatibility and axiom-hygiene gate for Phase 1 mathematical unification.
-/

/-- info: 'LeanCH.Results.degree_one_to_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.degree_one_to_nine

/-- info: 'LeanCH.Results.from_degree_43' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.from_degree_43

/-- info: 'LeanCH.Results.above_diagonal_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.above_diagonal_2

/-- info: 'LeanCH.Results.cubic_region_43' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.cubic_region_43

/-- info: 'LeanCH.Results.strip_frontier_43' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.strip_frontier_43

/-- info: 'LeanCH.Results.abcz_harmonic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.abcz_harmonic_bound

/-- info: 'LeanCH.Results.blowup_ch_implies_weighted_dom_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.blowup_ch_implies_weighted_dom_gt

/-- info: 'LeanCH.Results.ch_pivot_contraction_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_pivot_contraction_bound
