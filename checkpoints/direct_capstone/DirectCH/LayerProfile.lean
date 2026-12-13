import checkpoints.direct_capstone.DirectCH.LayerCut

/-! # How expansion among the parents changes the total over all tiers -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankOrder
open Finset UnitLoads
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {A Y : Finset V} {r p : ℕ}

variable {f g : ℕ → ℕ}

/-- A lower bound for the number of blocked group members, with
the trivial tier-size bound available even beyond the middle level. -/
def Profile (D : V → V → Prop) [DecidableRel D] (A Y : Finset V) (r : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ p, 1 ≤ p → p ≤ Y.card → p + g p ≤ r + Y.card ∧
    (A.card + p + g p ≤ r + Y.card ∨
      ∀ P ⊆ Y, p ≤ P.card → g p ≤ (closureIn D Y P).card)

theorem profile_budget (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (dis : Disjoint A Y)
    (front : Front D A (r + Y.card + A.card - Fintype.card V))
    (fee : Fees D A Y f) (prof : Profile D A Y r g) :
    (∑ j ∈ range Y.card, (j+1 + g (j+1))) ≤
      Y.card * Y.card + lost D A Y + ∑ j ∈ range Y.card, f (j+1) := by
  have one (p : ℕ) (hp : 1 ≤ p) (le : p ≤ Y.card) :
      (tier D A Y p).card + (p + g p) ≤ r + Y.card + f p := by
    obtain ⟨empty, cut⟩ := prof p hp le
    rcases (tier D A Y p).eq_empty_or_nonempty with z | ne
    · rw [z, card_empty]; omega
    rcases cut with cap | closed
    · have u : (tier D A Y p).card ≤ A.card := card_le_card (filter_subset _ _)
      omega
    obtain ⟨x, hx, bill⟩ := fee p hp le ne
    have u := tier_closed hf deg size dis front le hx
    have v := closed (inN D x ∩ Y) inter_subset_right (mem_filter.mp hx).2
    omega
  have h := sum_le_sum (s := range Y.card) fun j hj =>
    one (j+1) (by omega) (mem_range.mp hj)
  rw [sum_add_distrib, tier_sum, sum_add_distrib (f := fun _ => r + Y.card), sum_const, card_range, smul_eq_mul] at h
  have low := sum_le_sum (s := Y) fun i _ =>
    (deg i).trans_eq (card_inter_add_card_sdiff (outN D i) A).symm
  rw [sum_const, smul_eq_mul, sum_add_distrib] at low
  unfold lost
  linarith only [h, low]

/-- Every proper nonempty part of Y has a parent in the rest of Y. -/
def Entered (D : V → V → Prop) (Y : Finset V) :=
  ∀ P ⊆ Y, P.Nonempty → P ≠ Y → ∃ y ∈ Y \ P, ∃ x ∈ P, D y x

private lemma entered_sum (m : ℕ) :
    (∑ j ∈ range m, (j+1 + ((j+1) + if j+1 < m then 1 else 0))) =
      m * m + m + (m - 1) := by
  have count : (∑ j ∈ range m, if j+1 < m then 1 else 0) = m-1 := by
    rw [← card_filter]
    have eq : (range m).filter (fun j => j+1 < m) = range (m-1) := by
      ext
      simp only [mem_filter, mem_range]
      omega
    rw [eq, card_range]
  have total : (∑ j ∈ range m, (j+1)) + (∑ j ∈ range m, (j+1)) = m * m + m := by
    conv_rhs => rw [← Nat.mul_succ]
    conv_lhs => rhs; rw [← sum_range_reflect]
    rw [← sum_add_distrib]
    have eq := sum_congr (s₁ := range m) (s₂ := range m) rfl (fun j hj =>
      (show j+1 + (m-1-j+1) = m+1 by have := mem_range.mp hj; omega))
    rw [eq, sum_const, card_range, smul_eq_mul]
  rw [sum_add_distrib, sum_add_distrib (f := fun j => j+1)
    (g := fun j => if j+1 < m then 1 else 0), count, ← add_assoc, total]

theorem entered_budget (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (dis : Disjoint A Y)
    (front : Front D A (r + Y.card + A.card - Fintype.card V))
    (fee : Fees D A Y f) (small : Y.card ≤ r) (ent : Entered D Y) :
    Y.card + (Y.card - 1) ≤ lost D A Y + ∑ j ∈ range Y.card, f (j+1) := by
  let g (p : ℕ) := p + if p < Y.card then 1 else 0
  have prof : Profile D A Y r g := by
    intro p pos le
    refine ⟨by unfold g; split <;> omega, Or.inr ?_⟩
    intro P sub lo
    have inc : P ⊆ closureIn D Y P := subset_union_left
    have high := card_le_card inc
    by_cases eq : P = Y
    · unfold g
      rw [eq] at high lo ⊢
      split <;> omega
    obtain ⟨y, hy, x, hx, d⟩ := ent P sub (card_pos.mp (by omega)) eq
    obtain ⟨a, b⟩ := mem_sdiff.mp hy
    have more : insert y P ⊆ closureIn D Y P := insert_subset
      (mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨x, hx, mem_inN.mpr d⟩, a⟩)) inc
    have m := card_le_card more
    rw [card_insert_of_notMem b] at m
    unfold g
    split <;> omega
  have b := profile_budget hf deg size dis front fee prof
  unfold g at b
  rw [entered_sum] at b
  omega

end
end LeanCH.DirectCapstone.RankOrder
