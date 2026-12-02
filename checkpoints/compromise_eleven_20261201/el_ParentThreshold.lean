import checkpoints.compromise_eleven_20261201.el_Frame

open Finset CH.CompromiseSeven

namespace CH.CompromiseEleven

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- Every column entering a parent is missed by every row to which the parent points. -/
theorem incoming_columns_missed (tri : ∀ x y z, adj x y → adj y z → ¬ adj z x)
    (Z : Finset V) {b a : V} (ba : adj b a) :
    Z ∩ inN adj b ⊆ Z \ outN adj a := by
  intro c hc
  obtain ⟨cz, cb⟩ := mem_inter.mp hc
  exact mem_sdiff.mpr ⟨cz, fun ac =>
    tri c b a ((mem_inN _ _ _).mp cb) ba ((mem_outN _ _ _).mp ac)⟩

/-- For a set T of parents with at least t incoming columns, a low internal head count
forces enough rows missing at least t columns. K can contain any additional labels. -/
theorem parent_threshold (di : ∀ x y, adj x y → ¬ adj y x)
    (tri : ∀ x y z, adj x y → adj y z → ¬ adj z x)
    (A Z B K T : Finset V) (d t k : ℕ) (sub : T ⊆ B)
    (incoming : ∀ b ∈ T, t ≤ (Z ∩ inN adj b).card)
    (degree : ∀ b ∈ T, d ≤ (outN adj b).card)
    (cover : ∀ b ∈ T, outN adj b ⊆ ((K ∪ A) ∪ Z) ∪ B)
    (low : ∃ b ∈ T, (outN adj b ∩ T).card ≤ k) :
    d + T.card + t ≤ K.card + (A.filter (fun a => t ≤ (Z \ outN adj a).card)).card +
      Z.card + B.card + k := by
  classical
  obtain ⟨b, hb, inner⟩ := low
  let R := A.filter (fun a => t ≤ (Z \ outN adj a).card)
  let C := Z \ (Z ∩ inN adj b)
  have hit := incoming b hb
  have sz : C.card + (Z ∩ inN adj b).card = Z.card := by
    dsimp [C]
    rw [card_sdiff_of_subset inter_subset_left]
    exact Nat.sub_add_cancel (card_le_card inter_subset_left)
  have heads : outN adj b ⊆ (((K ∪ R) ∪ C) ∪ (B \ T)) ∪ (outN adj b ∩ T) := by
    intro a ha
    have ba := (mem_outN _ _ _).mp ha
    rcases mem_union.mp (cover b hb ha) with here | member
    · rcases mem_union.mp here with ka | z
      · rcases mem_union.mp ka with reserve | row
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ reserve)))
        · have r : a ∈ R := mem_filter.mpr ⟨row,
            hit.trans (card_le_card (incoming_columns_missed tri Z ba))⟩
          exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ r)))
      · have c : a ∈ C := mem_sdiff.mpr ⟨z, fun h => di b a ba ((mem_inN _ _ _).mp (mem_inter.mp h).2)⟩
        exact mem_union_left _ (mem_union_left _ (mem_union_right _ c))
    · by_cases h : a ∈ T
      · exact mem_union_right _ (mem_inter.mpr ⟨ha, h⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨member, h⟩))
  have total := card_le_card heads
  have one := card_union_le K R
  have two := card_union_le (K ∪ R) C
  have three := card_union_le ((K ∪ R) ∪ C) (B \ T)
  have four := card_union_le (((K ∪ R) ∪ C) ∪ (B \ T)) (outN adj b ∩ T)
  have space := card_le_card sub
  rw [card_sdiff_of_subset sub] at three
  have deg := degree b hb
  change d + T.card + t ≤ K.card + R.card + Z.card + B.card + k
  omega

end CH.CompromiseEleven

/-- info: 'CH.CompromiseEleven.parent_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseEleven.parent_threshold
