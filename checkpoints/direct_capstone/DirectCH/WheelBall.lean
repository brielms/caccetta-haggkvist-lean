import checkpoints.direct_capstone.DirectCH.WheelPair

/-! # Bounding sets whose vertices have similar outgoing neighborhoods -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {r L d : ℕ}

private lemma swap_count (D : V → V → Prop) [DecidableRel D] (X Y : Finset V) :
    (∑ i ∈ X, (outN D i ∩ Y).card) = ∑ j ∈ Y, (inN D j ∩ X).card := by
  have out (i) : outN D i ∩ Y = Y.filter (D i) := by ext j; simp [and_comm, mem_outN]
  have inc (j) : inN D j ∩ X = X.filter (fun i => D i j) := by ext i; simp [and_comm, mem_inN]
  simp only [out, inc, card_filter]
  rw [sum_comm]

/-- Every arc into a set of vertices with similar successor sets costs
a missing reverse arc. -/
private lemma reverse_budget (hf : IsQFree D 3) (U B : Finset V)
    (close : ∀ y ∈ U, (B \ outN D y).card ≤ L) :
    (∑ z ∈ B, (outN D z ∩ U).card) ≤ U.card * L := by
  rw [swap_count]
  calc
    _ ≤ ∑ _y ∈ U, L := by
      apply sum_le_sum
      intro y hy
      refine (card_le_card ?_).trans (close y hy)
      intro z hz
      obtain ⟨zy, zb⟩ := mem_inter.mp hz
      exact mem_sdiff.mpr ⟨zb, fun yz =>
        isQFree_asym (by decide) hf (mem_inN.mp zy) (mem_outN.mp yz)⟩
    _ = _ := by simp

private lemma split_count (hf : IsQFree D 3) (U : Finset V) (i : V) :
    (inN D i ∩ U).card + (outN D i ∩ U).card +
    (holes D i ∩ U).card + (if i ∈ U then 1 else 0) = U.card := by
  have h := SeymourCuts.mass hf (fun j => if j ∈ U then 1 else 0) i
  simp only [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

private lemma thin_out (hf : IsQFree D 3) (i : V) (U : Finset V)
    (close : ∀ y ∈ U, (outN D i \ outN D y).card ≤ L) :
    (outN D i ∩ U).card ≤ 2 * L := by
  let B := outN D i ∩ U
  have miss (y) (hy : y ∈ B) : (B \ outN D y).card ≤ L := by
    exact (card_le_card (sdiff_subset_sdiff inter_subset_left (by exact le_rfl))).trans
      (close y (mem_inter.mp hy).2)
  have hi := reverse_budget hf B B miss
  have lo : B.card * B.card ≤ (∑ z ∈ B, (outN D z ∩ B).card) + B.card * L := by
    have h := sum_le_sum (s := B) (fun z hz =>
      show B.card ≤ (outN D z ∩ B).card + L by
        rw [inter_comm]
        have := card_inter_add_card_sdiff B (outN D z)
        have := miss z hz
        omega)
    simpa only [sum_add_distrib, sum_const, smul_eq_mul] using h
  change B.card ≤ 2 * L
  by_contra! bad
  have := Nat.mul_lt_mul_of_pos_left bad (show 0 < B.card by omega)
  rw [mul_left_comm] at this
  omega

/-- A set of nonneighbors with nearly the same outgoing neighborhood
as a vertex of high indegree must be small. -/
theorem ball_bound (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r)
    (sparse : ∀ i, ∀ T ⊆ outN D i, T.Nonempty → ∃ x ∈ T, (outN D x ∩ T).card ≤ d)
    (i : V) (U : Finset V) (close : ∀ y ∈ U, (outN D i \ outN D y).card ≤ L)
    (high : r ≤ (inN D i).card + L) (gaps : U ⊆ holes D i) :
    U.card + 1 ≤ 12 * L + 2 * d := by
  let T := (outN D i).filter fun z => 2 * (outN D z ∩ U).card ≤ U.card
  have st : T ⊆ outN D i := filter_subset _ _
  let B := outN D i \ T
  have small : B.card ≤ 2 * L := by
    rcases U.eq_empty_or_nonempty with h | ne
    · simp [B, T, h]
    have hi := reverse_budget hf U B (L := L) (fun y hy =>
      (card_le_card (sdiff_subset_sdiff sdiff_subset (by exact le_rfl))).trans (close y hy))
    have lo := sum_le_sum (s := B) (fun z hz =>
      show U.card ≤ 2 * (outN D z ∩ U).card by
        have bad := mem_sdiff.mp hz
        exact le_of_not_ge (fun h => bad.2 (mem_filter.mpr ⟨bad.1, h⟩)))
    rw [sum_const, smul_eq_mul, ← mul_sum, mul_comm B.card] at lo
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ne)
    rw [mul_left_comm]
    omega
  rcases T.eq_empty_or_nonempty with h | ne
  · simp only [B, h, sdiff_empty] at small
    have hi := card_le_univ U
    have hi' := deg i
    have nz : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  obtain ⟨z, hz, few⟩ := sparse i T st ne
  obtain ⟨iz, half⟩ := mem_filter.mp hz
  have incl : outN D z ⊆ (outN D z ∩ T) ∪ B ∪ (holes D i \ U) ∪ (outN D z ∩ U) := by
    intro y hy
    by_cases u : y ∈ U
    · exact mem_union_right _ (mem_inter.mpr ⟨hy, u⟩)
    apply mem_union_left
    by_cases a : y ∈ outN D i
    · apply mem_union_left
      by_cases b : y ∈ T
      · exact mem_union_left _ (mem_inter.mpr ⟨hy,b⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨a,b⟩)
    apply mem_union_right
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, fun h => a (mem_outN.mpr h),
      isQFree_no_tri le_rfl hf (mem_outN.mp iz) (mem_outN.mp hy)⟩, u⟩
    intro e
    subst y
    exact isQFree_asym (by decide) hf (mem_outN.mp iz) (mem_outN.mp hy)
  have total := split_count hf univ i
  simp only [inter_univ, mem_univ, ↓reduceIte, card_univ] at total
  have drop := card_sdiff_add_card_eq_card gaps
  have count := (deg z).trans (card_le_card incl)
  have c := card_union_le (outN D z ∩ T) B
  have b := card_union_le ((outN D z ∩ T) ∪ B) (holes D i \ U)
  have a := card_union_le ((outN D z ∩ T) ∪ B ∪ (holes D i \ U)) (outN D z ∩ U)
  have := deg i
  omega

/-- If all the vertices have high indegree, an averaging argument
provides a center incident with few arcs of the cluster. -/
theorem cluster_bound (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r)
    (sparse : ∀ i, ∀ T ⊆ outN D i, T.Nonempty → ∃ x ∈ T, (outN D x ∩ T).card ≤ d)
    (U : Finset V) (close : ∀ i ∈ U, ∀ y ∈ U, (outN D i \ outN D y).card ≤ L)
    (high : ∀ i ∈ U, r ≤ (inN D i).card + L) : U.card ≤ 20 * L + 2 * d := by
  rcases U.eq_empty_or_nonempty with h | ne
  · simp [h]
  have out (i) (hi : i ∈ U) := thin_out hf i U (close i hi)
  have one : ∃ i ∈ U, (inN D i ∩ U).card ≤ 2 * L := by
    by_contra! bad
    have h := sum_lt_sum_of_nonempty ne bad
    rw [← swap_count] at h
    exact h.not_ge (sum_le_sum out)
  obtain ⟨i, hi, inc⟩ := one
  have cnt := split_count hf U i
  simp only [hi, ↓reduceIte] at cnt
  have b := ball_bound hf deg size sparse i (holes D i ∩ U) (L := L)
    (fun y hy => close i hi y (mem_inter.mp hy).2) (high i hi) inter_subset_left
  have := out i hi
  omega

end
end LeanCH.DirectCapstone.Wheel
