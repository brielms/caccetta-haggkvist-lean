import checkpoints.direct_capstone.DirectCH.LayerProfile

/-! # Counting a strongly connected group of arbitrary size -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankOrder
open Finset UnitLoads
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {A Y : Finset V} {r p : ℕ}

variable {f : ℕ → ℕ}

private lemma better (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (dis : Disjoint A Y)
    (front : Front D A (r + Y.card + A.card - Fintype.card V))
    (fee : Fees D A Y f) (ent : Entered D Y) (pos : 1 ≤ p) (le : p ≤ Y.card)
    (ne : (tier D A Y p).Nonempty) :
    (tier D A Y p).card + 2 * p + (if p < Y.card then 1 else 0) ≤ r + Y.card + f p := by
  obtain ⟨x, hx, cost⟩ := fee p pos le ne
  have b := tier_closed hf deg size dis front le hx
  let P := inN D x ∩ Y
  have lo : p ≤ P.card := (mem_filter.mp hx).2
  have base : P ⊆ closureIn D Y P := subset_union_left
  have c : p + (if p < Y.card then 1 else 0) ≤ (closureIn D Y P).card := by
    by_cases e : P = Y
    · have eq := card_le_card base
      have := congrArg Finset.card e
      split <;> omega
    obtain ⟨y, hy, i, hi, yi⟩ := ent P inter_subset_right (card_pos.mp (by omega)) e
    obtain ⟨a, off⟩ := mem_sdiff.mp hy
    have sub : insert y P ⊆ closureIn D Y P := insert_subset
      (mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, hi, mem_inN.mpr yi⟩, a⟩)) base
    have big := card_le_card sub
    rw [card_insert_of_notMem off] at big
    split <;> omega
  unfold P at c
  omega

/-- For a strongly connected group of at least two vertices, each pair
of reflected tiers must leave at least three units on average. -/
theorem strong_budget [Nonempty V] (hf : IsQFree D 3)
    (deg : ∀ i, r ≤ (outN D i).card) (size : Fintype.card V ≤ 3 * r)
    (dis : Disjoint A Y) (peel : Peel D A (fun _ => 0))
    (fee : Fees D A Y f) (two : 2 ≤ Y.card) (ent : Entered D Y) :
    3 * Y.card ≤ 2 * (lost D A Y + ∑ j ∈ range Y.card, f (j+1)) := by
  have cap := card_le_univ (A ∪ Y)
  rw [card_union_of_disjoint dis] at cap
  have big := PathPrune.order_342702 hf deg
  by_cases short : r + Y.card > Fintype.card V
  · have u : A ∪ Y = univ ∨ A.card + 2 ≤ r := by
      by_cases le : A.card + 2 ≤ r
      · exact Or.inr le
      left
      apply eq_univ_of_card
      rw [card_union_of_disjoint dis]
      omega
    rcases u with full | tiny
    · have h := (after_feedback hf deg size full dis peel).1
      have bound : arcs D Y ≤ lost D A Y := by
        refine sum_le_sum fun i _ => card_le_card ?_
        intro y hy
        exact mem_sdiff.mpr ⟨(mem_inter.mp hy).1, disjoint_right.mp dis (mem_inter.mp hy).2⟩
      have m : 18 ≤ Y.card := by omega
      have u : 3 * Y.card ≤ 2 * arcs D Y := by
        nlinarith only [h, Nat.mul_le_mul_right Y.card m]
      omega
    have h := sum_le_sum (s := Y) fun i _ =>
      (show 2 ≤ (outN D i \ A).card by
        have a : (outN D i ∩ A).card ≤ A.card := card_le_card inter_subset_right
        have b := card_inter_add_card_sdiff (outN D i) A
        have := deg i
        omega)
    rw [sum_const, smul_eq_mul] at h
    unfold lost
    omega
  have front : Front D A (r + Y.card + A.card - Fintype.card V) :=
    fun _ h => Peel.front peel _ (by omega)
  by_cases small : Y.card ≤ r
  · have h := entered_budget hf deg size dis front fee small ent
    omega
  have exactRow := fun p hp le ne => better hf deg size dis front fee ent (p := p) hp le ne
  have low := sum_le_sum (s := Y) fun i _ =>
    (deg i).trans_eq (card_inter_add_card_sdiff (outN D i) A).symm
  rw [sum_const, smul_eq_mul, sum_add_distrib] at low
  unfold lost
  by_cases many : r + 3 ≤ Y.card
  · have pair (j : ℕ) (hj : j ∈ range Y.card) :
        (tier D A Y (j+1)).card + (tier D A Y (Y.card - 1 - j + 1)).card + 3 ≤
          2 * r + f (j+1) + f (Y.card - 1 - j + 1) := by
      have lt := mem_range.mp hj
      have one (p) (hp : 1 ≤ p) (le : p ≤ Y.card) :
          (tier D A Y p).card = 0 ∨
            (tier D A Y p).card + 2 * p + (if p < Y.card then 1 else 0) ≤
              r + Y.card + f p := by
        rcases (tier D A Y p).eq_empty_or_nonempty with z | ne
        · exact Or.inl (card_eq_zero.mpr z)
        exact Or.inr (exactRow p hp le ne)
      have u (p : ℕ) : (tier D A Y p).card ≤ A.card := card_le_card (filter_subset _ _)
      have c := u (j+1)
      have d := u (Y.card-1-j+1)
      have l := one (j+1) (by omega) (by omega)
      have t := one (Y.card-1-j+1) (by omega) (by omega)
      split_ifs at l t <;> omega
    have a := sum_le_sum pair
    simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul] at a
    rw [sum_range_reflect (fun i => (tier D A Y (i+1)).card),
      sum_range_reflect (fun i => f (i+1)), tier_sum] at a
    linarith only [a, low]
  have one (j : ℕ) (hj : j ∈ range Y.card) :
      (tier D A Y (j+1)).card + 2 * (j+1) + 1 ≤
        r + Y.card + f (j+1) + (if j ∈ ({Y.card-2, Y.card-1} : Finset ℕ) then 3 else 0) := by
    have lt := mem_range.mp hj
    simp only [mem_insert, mem_singleton]
    rcases (tier D A Y (j+1)).eq_empty_or_nonempty with z | ne
    · rw [z, card_empty]
      split <;> omega
    have h := exactRow (j+1) (by omega) (by omega) ne
    split_ifs at h ⊢ <;> omega
  have spare : (∑ j ∈ range Y.card,
      if j ∈ ({Y.card-2, Y.card-1} : Finset ℕ) then 3 else 0) ≤ (6 : ℕ) := by
    rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul]
    have a : (range Y.card ∩ ({Y.card-2, Y.card-1} : Finset ℕ)).card ≤
        ({Y.card-2, Y.card-1} : Finset ℕ).card := card_le_card inter_subset_right
    have b := card_insert_le (Y.card-2) ({Y.card-1} : Finset ℕ)
    rw [card_singleton] at b
    omega
  have a := sum_le_sum one
  rw [sum_add_distrib, sum_add_distrib, tier_sum, ← mul_sum, sum_const, card_range,
    smul_eq_mul, sum_add_distrib (f := fun j => r + Y.card + f (j+1)),
    sum_add_distrib (f := fun _ => r + Y.card), sum_const, smul_eq_mul, card_range] at a
  have count : 2 * (∑ j ∈ range Y.card, (j+1)) = Y.card * Y.card + Y.card := by
    rw [two_mul]
    conv_lhs => rhs; rw [← sum_range_reflect]
    rw [← sum_add_distrib, ← Nat.mul_succ, ← smul_eq_mul, ← card_range Y.card, ← sum_const]
    simp only [card_range]
    exact sum_congr rfl fun j hj => by have := mem_range.mp hj; omega
  have m : 12 ≤ Y.card := by omega
  linarith only [a, low, spare, m, count]

end
end LeanCH.DirectCapstone.RankOrder
