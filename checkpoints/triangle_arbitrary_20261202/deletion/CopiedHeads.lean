import checkpoints.triangle_arbitrary_20261202.cofinal.WeightedGrid

namespace LeanCH.BR.TriangleDeletion
open Finset BRq2 BRq3 CofinalDegrees

/-- Delete S and give each vertex of T one extra copy. Some surviving row
loses more than the degree allowance even after all of its copied heads are
credited. The cutoff, degrees, carrier and both sets are arbitrary. -/
theorem copied_heads {D : CH.Digraph} {W S T : Finset ℕ} {q r m : ℕ}
    (qp : 0 < q) (mp : 0 < m) (rung : Rung q m) (safe : QFree D W q)
    (degree : ∀ v ∈ W, r ≤ (outN D W v).card)
    (sub : S ⊆ W) (copies : T ⊆ W \ S) (mass : W.card-S.card+T.card = q*m) :
    ∃ v ∈ W \ S, r + (outN D T v).card < m + (outN D S v).card := by
  classical
  let U := W \ S
  let weight (v : ℕ) := 1 + if v ∈ T then 1 else 0
  have sumWeights (B : Finset ℕ) : ∑ v ∈ B, weight v = B.card + (B ∩ T).card := by
    simp [weight,sum_add_distrib]
  have size := card_sdiff_add_card_eq_card sub
  have total : ∑ v ∈ U, weight v = q*m := by
    rw [sumWeights,inter_eq_right.mpr copies]
    dsimp only [U]
    omega
  obtain ⟨v,hv,positive,budget⟩ := WeightedGrid.weighted_row_of_rung qp mp rung
    (safe.mono_set (show U ⊆ W from sdiff_subset)) weight total
  have low : ∑ u ∈ outN D U v, weight u < m := by
    by_contra! ge
    have := Nat.mul_le_mul_left q ge
    omega
  have credit : outN D U v ∩ T = outN D T v := by
    ext x
    simp only [mem_inter,mem_outN]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨copies h.1,h.2⟩,h.1⟩⟩
  rw [sumWeights,credit] at low
  have loss : (outN D W v).card ≤ (outN D U v).card + (outN D S v).card := by
    apply (card_le_card ?_).trans (card_union_le _ _)
    intro x hx
    by_cases gone : x ∈ S
    · exact mem_union_right _ (mem_outN.mpr ⟨gone,(mem_outN.mp hx).2⟩)
    · exact mem_union_left _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨(mem_outN.mp hx).1,gone⟩,(mem_outN.mp hx).2⟩)
  have floor := degree v (mem_sdiff.mp hv).1
  exact ⟨v,hv,by omega⟩

/-- For each surviving target after a four-vertex deletion, either a surviving
row hits three deleted vertices, or a double-hit row avoids that target. -/
theorem four_and_one {D : CH.Digraph} {W S : Finset ℕ} {r z : ℕ}
    (prior : Rung 3 (r-1)) (two : 2 ≤ r) (safe : QFree D W 3)
    (degree : ∀ v ∈ W, r ≤ (outN D W v).card) (order : W.card = 3*r)
    (sub : S ⊆ W) (four : S.card = 4) (hz : z ∈ W \ S) :
    ∃ v ∈ W \ S, 3 ≤ (outN D S v).card ∨ (2 ≤ (outN D S v).card ∧ D v z = false) := by
  obtain ⟨v,hv,pay⟩ := copied_heads (T := {z}) (by decide) (by omega) prior safe degree
    sub (singleton_subset_iff.mpr hz) (by rw [card_singleton]; omega)
  refine ⟨v,hv,?_⟩
  by_cases arc : D v z = true
  · have hit : z ∈ outN D {z} v := mem_outN.mpr ⟨mem_singleton_self _,arc⟩
    have := card_pos.mpr (show (outN D {z} v).Nonempty from ⟨_,hit⟩)
    exact Or.inl (by omega)
  · exact Or.inr ⟨by omega,Bool.eq_false_iff.mpr arc⟩

end LeanCH.BR.TriangleDeletion

/-- info: 'LeanCH.BR.TriangleDeletion.four_and_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.four_and_one
