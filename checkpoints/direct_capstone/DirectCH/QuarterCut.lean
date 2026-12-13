import checkpoints.direct_capstone.DirectCH.QuarterLedger

/-! # Keeping full payments at every pair that can afford them -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Forks
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

/-- Only positive charges can compete for capacity. -/
def candidates (D : V → V → Prop) [DecidableRel D] (x y : V) :=
  (pool D x y).filter fun z => 0 < pay D x y z

def within (D : V → V → Prop) [DecidableRel D] (x y : V) : Prop :=
  spent D x y + (if 0 < (core D x y).card then 1 else 0) ≤ 4 * (core D x y).card

/-- In an overdrawn row keep a charge if its vertex has at most one
nonneighbor among the positive charges. -/
def keep (D : V → V → Prop) [DecidableRel D] (x y z : V) : ℕ := by
  classical
  exact if within D x y ∨ (candidates D x y ∩ holes D z).card ≤ 1 then pay D x y z else 0

private lemma high (hf : IsQFree D 3) {x y z : V} (live : z ∈ candidates D x y) :
    0 < (core D x y).card := by
  obtain ⟨hz, pos⟩ := mem_filter.mp live
  have more : insert z (extra D x y z) ⊆ blind D x y z := by
    refine insert_subset (mem_sdiff.mpr ⟨hz, ?_⟩) ?_
    · exact fun e => isQFree_irrefl (by decide) hf z (mem_outN.mp e)
    intro i hi
    obtain ⟨a,b⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨a, fun e => (mem_filter.mp b).2.2.1 (mem_outN.mp e)⟩
  have e := card_le_card more
  rw [card_insert_of_notMem (by simp [extra, holes])] at e
  unfold pay coins at pos
  split at pos <;> omega

theorem keep_fits (hf : IsQFree D 3) : Fits D (keep D) := by
  classical
  intro x y _
  by_cases ok : within D x y
  · simpa [keep, ok, spent] using (show spent D x y + (if 0 < (core D x y).card then 1 else 0) ≤
      4 * (core D x y).card from ok)
  let S := (candidates D x y).filter fun z => (candidates D x y ∩ holes D z).card ≤ 1
  have sub : S ⊆ candidates D x y := filter_subset _ _
  have inc : S ⊆ pool D x y := sub.trans (filter_subset _ _)
  have one : gapsOne D S := fun z hz =>
    (card_le_card (inter_subset_inter_right sub)).trans (mem_filter.mp hz).2
  have paid : ∀ z ∈ S, 0 < pay D x y z := fun z hz => (mem_filter.mp (sub hz)).2
  have eq : (∑ z ∈ pool D x y, keep D x y z) = ∑ z ∈ S, pay D x y z := by
    rw [← sum_subset inc (f := keep D x y)]
    · apply sum_congr rfl
      intro z hz
      simp [keep, (mem_filter.mp hz).2]
    intro z hz out
    by_cases p : 0 < pay D x y z
    · have off : ¬ (candidates D x y ∩ holes D z).card ≤ 1 :=
        fun h => out (mem_filter.mpr ⟨mem_filter.mpr ⟨hz, p⟩, h⟩)
      simp [keep, ok, off]
    simp [keep, Nat.eq_zero_of_not_pos p]
  rw [eq]
  by_cases pos : 0 < (core D x y).card
  · simpa only [pos, ↓reduceIte] using spare hf inc one paid pos
  have e : S = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hz => pos (high hf (sub hz))
  simp [e, pos]

lemma keep_eq {x y z : V} (few : (extra D x y z).card < 2) :
    keep D x y z = pay D x y z := by
  have lo : (candidates D x y ∩ holes D z).card ≤ 1 :=
    (card_le_card (inter_subset_inter_right (show candidates D x y ⊆ pool D x y
      from filter_subset _ _))).trans (Nat.le_of_lt_succ few)
  simp [keep, lo]

theorem debt_bound {r : ℕ} (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) : debt D (keep D) ≤ 4 * rich D 2 := by
  unfold rich debt volume
  simp only [mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  by_cases t : tri D x y z = 1
  · rcases le_or_gt 2 (extra D x y z).card with large | few
    · simp only [t, large, true_and, ↓reduceIte]
      omega
    have b := few
    rw [extra_rot D x y z] at b
    have c := b
    rw [extra_rot D y z x] at c
    rw [keep_eq few, keep_eq b, keep_eq c]
    simp [t, Nat.sub_eq_zero_of_le (paid_in_full deg size x y z)]
  simp [t]

end
end LeanCH.DirectCapstone.Forks
