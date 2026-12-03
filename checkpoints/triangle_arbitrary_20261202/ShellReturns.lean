import checkpoints.triangle_arbitrary_20261202.ShellSegment

namespace CH.CompromiseGeneric.ShellSegment
open Finset CH.CompromiseSeven MaxRoot RowReplacement
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- A bound on the number of neutral returns gives a column with many exterior
heads. The dependence on the number of returns accounts for the size of the
remaining shell when applying the lower-degree theorem. -/
theorem exterior_of_returns {d t : ℕ} (g : Regular A d) (small : SmallUpTo A d)
    (y : V) (cap : (mark A y true).card ≤ t) (live : t < (second A y).card)
    (size : (second A y).card ≤ d) :
    ∃ z ∈ second A y, Disjoint (outN A z) (outN A y) ∧
      d ≤ ((second A y).card-t-1)/3 + t + (outN A z \ (outN A y ∪ second A y)).card := by
  let B := second A y \ mark A y true
  have sub : B ⊆ second A y := sdiff_subset
  have bc : (second A y).card ≤ B.card + t := by
    have := card_le_card_sdiff_add_card (s := second A y) (t := mark A y true)
    change (second A y).card ≤ B.card + (mark A y true).card at this
    omega
  have clear (z : V) (hz : z ∈ B) : Disjoint (outN A z) (outN A y) := by
    apply disjoint_left.mpr
    intro v zv yv
    have hs := (mem_second A y z).mp (sub hz)
    have hn := (neutral_iff y z).mpr ⟨hs.1,column_not_root A g.triangle (sub hz),hs.2.1⟩
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hn,Or.inr ⟨v,mem_inter.mpr ⟨zv,yv⟩⟩⟩)
  obtain ⟨z,hz,upper⟩ := exterior_row (q := 3) g y B sub clear
    (small B (card_pos.mp (by omega)) ((card_le_card sub).trans size))
  refine ⟨z,sub hz,clear z hz,?_⟩
  have bs := card_le_card sub
  omega

end CH.CompromiseGeneric.ShellSegment

/-- info: 'CH.CompromiseGeneric.ShellSegment.exterior_of_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.ShellSegment.exterior_of_returns
