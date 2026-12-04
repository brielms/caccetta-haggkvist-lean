import LeanCH.BR.BR45Base

/-! A counting comparison for the shared label carried by disjoint vertex banks. -/
namespace LeanCH.TensorPricing
open Finset BR.BRq2 BR.BRq3 BR.BR45

private theorem exists_heavy_in (D : CH.Digraph) {W : Finset ℕ} (ne : W.Nonempty) :
    ∃ u ∈ W, (outN D W u).card ≤ (inN D W u).card := by
  by_contra! bad
  have h := sum_lt_sum_of_nonempty ne bad
  exact h.ne (Compose.ThinRigid.sum_out_eq_sum_in D W).symm

/-- A positive one- or two-step forward walk cannot end at the root or at a parent. -/
private theorem disjoint_budget {D : CH.Digraph} {W X : Finset ℕ} {u : ℕ}
    (free : QFree D W 3) (hu : u ∈ W) (sub : X ⊆ W)
    (paths : ∀ z ∈ X, ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ Walk D W u z k) :
    1 + X.card + (inN D W u).card ≤ W.card := by
  have sep : Disjoint X (inN D W u) := by
    refine disjoint_left.mpr ?_
    intro z hz hi
    obtain ⟨k, lo, lim, w⟩ := paths z hz
    exact free u (k + 1) (by omega) (by omega) (w.snoc hu (mem_inN.mp hi).2)
  have fresh : u ∉ X ∪ inN D W u := by
    intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨k, lo, lim, w⟩ := paths u h
      exact free u k lo (by omega) w
    · exact loopfree free (by decide) hu (mem_inN.mp h).2
  have within : insert u (X ∪ inN D W u) ⊆ W := insert_subset hu
    (union_subset sub (filter_subset _ _))
  have total := card_le_card within
  rw [card_insert_of_notMem fresh, card_union_of_disjoint sep] at total
  omega

/-- On a marked arc, the internal heads are exactly the labels counted twice. -/
theorem arc_budget {D : CH.Digraph} {W : Finset ℕ} {u v : ℕ}
    (free : QFree D W 3) (hu : u ∈ W) (hv : v ∈ outN D W u) :
    1 + (outN D W u).card + (outN D W v).card + (inN D W u).card ≤
      W.card + (outN D (outN D W u) v).card := by
  classical
  let O := outN D W u
  have sub : O ⊆ W := filter_subset _ _
  have outer := disjoint_budget (u := u) (X := O ∪ outN D W v)
    free hu (union_subset sub (filter_subset _ _)) (by
      intro z hz
      rcases mem_union.mp hz with inO | next
      · obtain ⟨hzW, edge⟩ := mem_outN.mp inO
        exact ⟨1, by decide, by decide, .step hzW edge (.refl _)⟩
      · obtain ⟨hzW, edge⟩ := mem_outN.mp next
        exact ⟨2, by decide, by decide, .step (sub hv) (mem_outN.mp hv).2
          (.step hzW edge (.refl _))⟩)
  have inter : O ∩ outN D W v = outN D O v := by
    ext z
    simp only [mem_inter, mem_outN]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, sub h.1, h.2⟩⟩
  have sizes := card_union_add_card_inter O (outN D W v)
  rw [inter] at sizes
  change 1 + O.card + (outN D W v).card + (inN D W u).card ≤ W.card + (outN D O v).card
  omega

theorem two_fifths {D : CH.Digraph} {W : Finset ℕ} {R : ℕ} (ne : W.Nonempty)
    (pos : 0 < R) (free : QFree D W 3) (degree : ∀ u ∈ W, R ≤ (outN D W u).card) :
    5 * R + 3 ≤ 2 * W.card := by
  classical
  obtain ⟨u, hu, heavy⟩ := exists_heavy_in D ne
  let O := outN D W u
  have sub : O ⊆ W := filter_subset _ _
  have row : R ≤ O.card := degree u hu
  obtain ⟨v, hv, small⟩ := exists_heavy_in D (card_pos.mp (pos.trans_le row))
  have internal := disjoint_budget (u := v) (X := outN D O v)
    (free.mono_set sub) hv (filter_subset _ _) (by
      intro z hz
      obtain ⟨hzO, edge⟩ := mem_outN.mp hz
      exact ⟨1, by decide, by decide, .step hzO edge (.refl _)⟩)
  have outer := arc_budget free hu hv
  change 1 + O.card + (outN D W v).card + (inN D W u).card ≤ W.card + (outN D O v).card at outer
  change O.card ≤ (inN D W u).card at heavy
  have vrow := degree v (sub hv)
  omega

/-- info: 'LeanCH.TensorPricing.arc_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.TensorPricing.arc_budget

/-- info: 'LeanCH.TensorPricing.two_fifths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.TensorPricing.two_fifths

end LeanCH.TensorPricing
