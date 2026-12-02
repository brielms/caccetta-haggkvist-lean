import checkpoints.compromise_generic_20261201.cg_CompletedReturns

namespace CH.TriangleExtremal.CommonHeadRows
open Finset CH.CompromiseGeneric CH.CompromiseSeven MaxRoot RowReplacement
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Among rows with pairwise overlapping heads and few neutral returns, one
has low outdegree inside the family. The same argument applies to any subfamily. -/
theorem low_row {d t : ℕ} (g : Regular A d) (small : SmallUpTo A d)
    (S : Finset V) (live : S.Nonempty)
    (overlap : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (outN A u ∩ outN A v).Nonempty)
    (returns : ∀ u ∈ S, (mark A u true).card ≤ t) :
    ∃ u ∈ S, (outN A u ∩ S).card = 0 ∨ 2*(outN A u ∩ S).card < 3*t := by
  classical
  let row (v : V) := outN A v ∩ S
  obtain ⟨u,hu,least⟩ := exists_min_image S (fun v => (row v).card) live
  refine ⟨u,hu,?_⟩
  by_cases empty : (row u).card = 0
  · exact Or.inl empty
  right
  have bound : (row u).card ≤ d := (card_le_card inter_subset_left).trans_eq (g.degree u)
  obtain ⟨a,ha,cheap⟩ := small (row u) (card_pos.mp (by omega)) bound
  have ua := (mem_outN ..).mp (mem_inter.mp ha).1
  have as_ := (mem_inter.mp ha).2
  have cover : row a ⊆ (outN A a ∩ row u) ∪ mark A u true := by
    intro v hv
    have av := (mem_outN ..).mp (mem_inter.mp hv).1
    have vs := (mem_inter.mp hv).2
    by_cases e : A u v
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hv).1,mem_inter.mpr ⟨(mem_outN ..).mpr e,vs⟩⟩)
    · have diff : v ≠ u := by rintro rfl; exact g.digon _ _ ua av
      have noBack := g.triangle u a v ua av
      exact mem_union_right _ (mem_filter.mpr ⟨(neutral_iff u v).mpr ⟨diff,noBack,e⟩,
        Or.inr (overlap v vs u hu diff)⟩)
  have cap := (card_le_card cover).trans (card_union_le _ _)
  have lower := least a as_
  have top := returns u hu
  change 2*(row u).card < 3*t
  omega

/-- The common head supplies the overlap condition without any assumption
on the total order. -/
theorem low_parent {d t : ℕ} (g : Regular A d) (small : SmallUpTo A d) (y : V)
    (S : Finset V) (live : S.Nonempty) (parents : S ⊆ inN A y)
    (returns : ∀ u ∈ S, (mark A u true).card ≤ t) :
    ∃ u ∈ S, (outN A u ∩ S).card = 0 ∨ 2*(outN A u ∩ S).card < 3*t := by
  apply low_row g small S live _ returns
  intro u hu v hv _
  exact ⟨y,mem_inter.mpr ⟨(mem_outN ..).mpr ((mem_inN ..).mp (parents hu)),
    (mem_outN ..).mpr ((mem_inN ..).mp (parents hv))⟩⟩

end CH.TriangleExtremal.CommonHeadRows

/-- info: 'CH.TriangleExtremal.CommonHeadRows.low_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TriangleExtremal.CommonHeadRows.low_row
