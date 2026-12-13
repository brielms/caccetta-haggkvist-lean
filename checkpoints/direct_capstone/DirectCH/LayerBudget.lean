import checkpoints.direct_capstone.DirectCH.LayerStep

/-! # Summing the two complementary contact thresholds -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankOrder
open Finset UnitLoads
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {A Y : Finset V} {r p : ℕ}

/-- All exits from the group that do not enter A, including internal arcs. -/
def lost (D : V → V → Prop) [DecidableRel D] (A Y : Finset V) :=
  ∑ y ∈ Y, (outN D y \ A).card

/-- The bound is doubled to allow half a unit per row for large groups. -/
def gain (r m a : ℕ) : ℕ := if m ≤ r ∨ a + 2 ≤ 2 * r then 2 else 1

lemma tier_sum (D : V → V → Prop) [DecidableRel D] (A Y : Finset V) :
    (∑ j ∈ range Y.card, (tier D A Y (j+1)).card) =
      ∑ y ∈ Y, (outN D y ∩ A).card := by
  have count (x : V) : (∑ j ∈ range Y.card, if j + 1 ≤ (inN D x ∩ Y).card then 1 else 0)
      = (inN D x ∩ Y).card := by
    rw [← card_filter]
    have eq : (range Y.card).filter (fun j => j + 1 ≤ (inN D x ∩ Y).card) =
        range (inN D x ∩ Y).card := by
      have h : (inN D x ∩ Y).card ≤ Y.card := card_le_card inter_subset_right
      ext
      simp only [mem_range, mem_filter]
      omega
    rw [eq, card_range]
  calc
    _ = ∑ x ∈ A, (inN D x ∩ Y).card := by
      simp only [tier, card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => count x
    _ = _ := by
      have out (i) : outN D i ∩ A = A.filter (D i) := by ext j; simp [and_comm, mem_outN]
      have inc (j) : inN D j ∩ Y = Y.filter (fun i => D i j) := by ext i; simp [and_comm, mem_inN]
      simp only [out, inc, card_filter]
      rw [sum_comm]

variable {f : ℕ → ℕ}

/-- Each threshold is allowed to choose its own witness. -/
def Fees (D : V → V → Prop) [DecidableRel D] (A Y : Finset V) (f : ℕ → ℕ) : Prop :=
  ∀ p, 1 ≤ p → p ≤ Y.card → (tier D A Y p).Nonempty →
    ∃ x ∈ tier D A Y p, toll D A Y p x ≤ f p

private lemma pair_bound (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (dis : Disjoint A Y)
    (front : Front D A (r + Y.card + A.card - Fintype.card V))
    (fee : Fees D A Y f) {j : ℕ} (hj : j ∈ range Y.card) :
    (tier D A Y (j+1)).card + (tier D A Y (Y.card - 1 - j + 1)).card + gain r Y.card A.card ≤
      2 * r + f (j+1) + f (Y.card - 1 - j + 1) := by
  have lt := mem_range.mp hj
  have a (p : ℕ) (hp : 1 ≤ p) (le : p ≤ Y.card) :
      (tier D A Y p).card + 2 * p ≤ r + Y.card + f p ∨
        ((tier D A Y p).card = 0 ∧ r < Y.card) := by
    rcases (tier D A Y p).eq_empty_or_nonempty with z | live
    · rw [z, card_empty]
      omega
    obtain ⟨x, hx, cost⟩ := fee p hp le live
    exact Or.inl ((tier_bound hf deg size dis front le hx).trans (Nat.add_le_add_left cost _))
  have b (p : ℕ) : (tier D A Y p).card + Y.card ≤ 3 * r := by
    have q := card_le_univ (A ∪ Y)
    rw [card_union_of_disjoint dis] at q
    exact (Nat.add_le_add_right (card_le_card (show tier D A Y p ⊆ A from
      filter_subset _ _)) _).trans (q.trans size)
  have b₁ := b (j + 1)
  have b₂ := b (Y.card - 1 - j + 1)
  have a₁ := a (j + 1) (by omega) (by omega)
  have a₂ := a (Y.card - 1 - j + 1) (by omega) (by omega)
  have u (p : ℕ) : (tier D A Y p).card ≤ A.card := card_le_card (filter_subset _ _)
  have u₁ := u (j+1)
  have u₂ := u (Y.card - 1 - j + 1)
  unfold gain
  split <;> omega

theorem tier_budget (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (dis : Disjoint A Y)
    (front : Front D A (r + Y.card + A.card - Fintype.card V))
    (fee : Fees D A Y f) :
    Y.card * gain r Y.card A.card ≤ 2 * (lost D A Y + ∑ j ∈ range Y.card, f (j+1)) := by
  have h := sum_le_sum (s := range Y.card) fun j hj =>
    pair_bound hf deg size dis front fee hj
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul] at h
  rw [sum_range_reflect (fun i => (tier D A Y (i+1)).card),
    sum_range_reflect (fun i => f (i+1)), tier_sum] at h
  have low := sum_le_sum (s := Y) fun i _ =>
    (deg i).trans_eq (card_inter_add_card_sdiff (outN D i) A).symm
  rw [sum_const, smul_eq_mul, sum_add_distrib] at low
  unfold lost
  linarith only [low, h]

end
end LeanCH.DirectCapstone.RankOrder
