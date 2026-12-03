import checkpoints.compromise_seventeen_20261202.sv_Overlap7
import checkpoints.compromise_seventeen_20261202.sv_Overlap8
import checkpoints.compromise_seventeen_20261202.sv_Overlap9
import checkpoints.compromise_seventeen_20261202.sv_Overlap10
import checkpoints.compromise_seventeen_20261202.sv_Ceiling
import checkpoints.compromise_generic_20261201.cg_PairedLocalInterval

namespace LeanCH.BR.CompromiseSeventeenOrder
open Finset CH.CompromiseGeneric CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

theorem zero_checks (t : ℕ) (lo : 3*(17-15)<t) (hi : t+3*(17-15)<17) : Paired.Certificate ⟨17,18,15⟩ t := by
  rcases (show t=7 ∨ t=8 ∨ t=9 ∨ t=10 by omega) with rfl|rfl|rfl|rfl
  · exact overlap_7
  · exact overlap_8
  · exact overlap_9
  · exact overlap_10

/-- In any regular degree-seventeen triangle-free digraph of order 51, at
most two vertices of indegree eighteen have no returning neutral. -/
theorem at_most_two_zero (g : RowReplacement.Regular A 17) (order : Fintype.card V=51) :
    (univ.filter fun u => (inN A u).card=18 ∧ MaxRoot.mark A u true=∅).card≤2 := by
  refine Paired.zero_packing (A:=A) (s:=⟨17,18,15⟩) (k:=2) (univ.filter fun u => (inN A u).card=18 ∧ MaxRoot.mark A u true=∅) ?_ (by decide) (by decide) (by rw [order]; decide) zero_checks
  intro u hu
  obtain ⟨full,clear⟩ := (mem_filter.mp hu).2
  have parts := MaxRoot.partition_sizes (fun v e => g.digon v v e e) g.digon u
  have deg := g.degree u
  exact ⟨g,small17 g,ceiling18 g order,full,(by change (MaxRoot.neutral A u).card=15; omega),clear,by decide⟩

/-- Some maximum-indegree vertex necessarily has a returning neutral. -/
theorem positive_maximum [Nonempty V] (g : RowReplacement.Regular A 17) (order : Fintype.card V=51) :
    ∃ y, (inN A y).card=18 ∧ (MaxRoot.mark A y true).Nonempty := by
  have lower := WeightedSeymour.max_count_lower g (by decide) (by omega) (ceiling18 g order)
  change 2*(3*17+1-Fintype.card V)<(univ.filter fun y => (inN A y).card=18).card at lower
  have cap := at_most_two_zero g order
  by_contra! none
  have sub : (univ.filter fun y => (inN A y).card=18)⊆
      (univ.filter fun y => (inN A y).card=18 ∧ MaxRoot.mark A y true=∅) := by
    intro y hy
    have h := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,h,by simpa using none y h⟩
  have b := card_le_card sub
  omega

end LeanCH.BR.CompromiseSeventeenOrder

/-- info: 'LeanCH.BR.CompromiseSeventeenOrder.positive_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSeventeenOrder.positive_maximum
