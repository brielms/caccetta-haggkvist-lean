import checkpoints.gate6.MissedTargetReplay
import checkpoints.shen_extension.PackingForwardRules

namespace LeanCH.BR.MissedTargetReplay.Test

open Finset BRq2 BRq3 DegreeSevenShell
open scoped BigOperators

variable {D : CH.Digraph} {W : Finset ℕ} {q d : ℕ}

/-- The generic graph law is produced before a degree has been supplied. -/
theorem unrestricted_graph (free : QFree D W q) (cutoff : 3 ≤ q) : CountingLaw D W := by
  saturate_ch_families
  assumption

/-- The degree instantiation uses the actual labels throughout. -/
theorem actual_lower_degree (free : QFree D W 3) (lower : ∀ x ∈ W, d ≤ (outN D W x).card) :
    (∑ p ∈ W, (missedSources D W d p).card) + 2 * (∑ x ∈ W, (positiveBall D W x 2).card) +
      2 * (W.card * (d+2)) ≤ 2 * (W.card * W.card) + 3 * (lowRows D W d).card := by
  saturate_ch_families
  assumption

/-- Singleton failures at the specified order produce the strict average. -/
theorem strict_from_graph (free : QFree D W 3) (order : W.card = 3 * d + 1)
    (lower : ∀ x ∈ W, d ≤ (outN D W x).card) (attained : ∃ x ∈ W, (outN D W x).card = d)
    (singleton : ∀ x ∈ W, (positiveBall D W x 3).card + 3 ≤ 3 * (outN D W x).card) :
    (∑ x ∈ W, (positiveBall D W x 2).card) < W.card * (2*d-1) := by
  saturate_ch_families
  assumption

/-- Production family closure eliminates an arbitrary goal after the labelled
count and its supplied opposite are both present. -/
theorem opposite_from_graph (goal : Prop) (free : QFree D W 3) (order : W.card = 3 * d + 1)
    (lower : ∀ x ∈ W, d ≤ (outN D W x).card) (attained : ∃ x ∈ W, (outN D W x).card = d)
    (singleton : ∀ x ∈ W, (positiveBall D W x 3).card + 3 ≤ 3 * (outN D W x).card)
    (opposite : W.card * (2 * d - 1) ≤ ∑ x ∈ W, (positiveBall D W x 2).card) : goal := by
  saturate_ch_families
  close_ch_family

/-- Smaller-order induction closes the singleton branch even before a
lower bound on the two-ball sum is supplied. -/
theorem smaller_from_graph {goal : Prop} (free : QFree D W 3)
    (smaller : WeightedSD.SmallerSmallRow 3 W.card) (order : W.card = 3 * d + 1)
    (lower : ∀ x ∈ W, d ≤ (outN D W x).card)
    (attained : ∃ x ∈ W, (outN D W x).card = d)
    (singleton : ∀ x ∈ W, (positiveBall D W x 3).card + 3 ≤ 3 * (outN D W x).card) : goal := by
  saturate_ch_families
  close_ch_family

end LeanCH.BR.MissedTargetReplay.Test

ch_catalog_axioms LeanCH.BR.MissedTargetReplay.Test.unrestricted_graph
ch_catalog_axioms LeanCH.BR.MissedTargetReplay.Test.actual_lower_degree
ch_catalog_axioms LeanCH.BR.MissedTargetReplay.Test.strict_from_graph
ch_catalog_axioms LeanCH.BR.MissedTargetReplay.Test.opposite_from_graph
ch_catalog_axioms LeanCH.BR.MissedTargetReplay.Test.smaller_from_graph
