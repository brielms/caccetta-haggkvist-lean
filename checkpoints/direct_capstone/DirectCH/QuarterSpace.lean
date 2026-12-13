import checkpoints.direct_capstone.DirectCH.QuarterLow

/-! # Strict space left over at a pair after fractional assignment -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Forks
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

variable {S : Finset V} {h : ℕ}

private lemma saving {b g k d : ℕ} (a : k ≤ b + d)
    (bnd : k + g ≤ b + d + 1) (pos : 0 < coins h b g) :
    k ≤ h + d + 1 ∧ k + 2 ≤ h + d + (4 - coins h b g) := by
  unfold coins at *
  split_ifs at pos ⊢ <;> omega

private lemma total {w : V → ℕ} (hf : IsQFree D 3) (one : gapsOne D S)
    (ne : S.Nonempty) (hp : 0 < h) (localBound : ∀ x ∈ S,
      S.card ≤ h + (outN D x ∩ S).card + 1 ∧
      S.card + 2 ≤ h + (outN D x ∩ S).card + w x) :
    4 * S.card + 1 ≤ 4 * h + ∑ i ∈ S, w i := by
  obtain ⟨x, hx, a⟩ := low hf one ne
  have l := localBound x hx
  have b : w x ≤ ∑ i ∈ S, w i := single_le_sum (fun i _ => Nat.zero_le (w i)) hx
  by_cases le : S.card ≤ h
  · omega
  by_cases live : ∀ i ∈ S, 0 < (outN D i ∩ S).card
  · let T := S.filter fun i => (outN D i ∩ S).card ≤ 1
    have many : 4 ≤ T.card := four_low hf one ne live
    have lowcost := sum_le_sum (s := T) fun i hi =>
      (show 2 + (S.card - (h + 1)) ≤ w i from by
        obtain ⟨si, small⟩ := mem_filter.mp hi
        have := localBound i si
        omega)
    rw [sum_const, smul_eq_mul] at lowcost
    have cap : ∑ i ∈ T, w i ≤ ∑ i ∈ S, w i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => Nat.zero_le _)
    have g := Nat.mul_le_mul_right (2 + (S.card - (h + 1))) many
    omega
  push Not at live
  obtain ⟨z, hz, zero⟩ := live
  have f := localBound z hz
  have size : 2 ≤ S.card := by omega
  rw [← sum_erase_add _ _ hz]
  rcases two_more hf one size hz with ⟨i, hi, si⟩ | ⟨i, hi, j, hj, ij, si, sj⟩
  · have pi := localBound i (mem_erase.mp hi).2
    have inc : w i ≤ ∑ u ∈ S.erase z, w u :=
      single_le_sum (fun u _ => Nat.zero_le (w u)) hi
    omega
  have pi := localBound i (mem_erase.mp hi).2
  have pj := localBound j (mem_erase.mp hj).2
  have pair : w i + w j ≤ ∑ u ∈ S.erase z, w u := by
    rw [← sum_erase_add _ _ hj]
    exact Nat.add_le_add_right (single_le_sum (fun u _ => Nat.zero_le (w u))
      (mem_erase.mpr ⟨ij, hi⟩)) _
  omega

theorem spare (hf : IsQFree D 3) {x y : V} (sub : S ⊆ pool D x y) (one : gapsOne D S)
    (pos : ∀ z ∈ S, 0 < pay D x y z) (high : 0 < (core D x y).card) :
    (∑ z ∈ S, pay D x y z) + 1 ≤ 4 * (core D x y).card := by
  rcases S.eq_empty_or_nonempty with e | ne
  · simp only [e, sum_empty]; omega
  let f z := 4 - pay D x y z
  have row (z) (hz : z ∈ S) :
      S.card ≤ (core D x y).card + (outN D z ∩ S).card + 1 ∧
      S.card + 2 ≤ (core D x y).card + (outN D z ∩ S).card + f z := by
    have part := card_inter_add_card_sdiff S (outN D z)
    rw [inter_comm] at part
    have inc : S \ outN D z ⊆ blind D x y z := sdiff_subset_sdiff sub (by exact le_rfl)
    have inc' : extra D x y z ⊆ blind D x y z := by
      intro i hi
      obtain ⟨a, b⟩ := mem_inter.mp hi
      exact mem_sdiff.mpr ⟨a, fun zi => (mem_filter.mp b).2.2.1 (mem_outN.mp zi)⟩
    have union := card_le_card (union_subset inc inc')
    have split := card_union_add_card_inter (S \ outN D z) (extra D x y z)
    have cap : ((S \ outN D z) ∩ extra D x y z).card ≤ 1 :=
      (card_le_card (inter_subset_inter sdiff_subset inter_subset_right)).trans (one z hz)
    have mono := card_le_card inc
    exact saving (by omega) (by omega) (pos z hz)
  have bound := total hf one ne high row
  have eq : (∑ z ∈ S, f z) + (∑ z ∈ S, pay D x y z) = 4 * S.card := by
    rw [← sum_add_distrib, mul_comm]
    have h := sum_congr (s₁ := S) (s₂ := S) rfl fun z _ =>
      (show f z + pay D x y z = 4 from Nat.sub_add_cancel (coins_cap _ _ _))
    rw [h, sum_const, smul_eq_mul]
  omega

end
end LeanCH.DirectCapstone.Forks
