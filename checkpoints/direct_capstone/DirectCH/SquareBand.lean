import checkpoints.direct_capstone.DirectCH.SquareOpposite

/-! # Disjoint diagonals for every cutoff

Mark two arcs on a closed walk of length q+1. If t transitions
separate them in one direction, the two tails are at exact distance
t+1, as are the two heads. This follows from the exclusion of all shorter
closed walks.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j k l : V}
    {S R E F : Finset (V × V)} {u v a b : V → ℝ}

variable {q t s : ℕ} {f : V × V → V × V → ℝ}

def positions (q : ℕ) : Finset ℕ := Icc 1 (q - 2)

def band (D : V → V → Prop) [DecidableRel D] (q t : ℕ) : Finset (V × V) := by
  classical
  exact (gaps D).filter fun e =>
    hasWalk D (t + 1) e.1 e.2 ∧ hasWalk D (q - t) e.2 e.1

lemma band_mem : (i, k) ∈ band D q t ↔
    (i, k) ∈ gaps D ∧ hasWalk D (t + 1) i k ∧ hasWalk D (q - t) k i := by
  classical
  exact mem_filter

lemma positions_mem : t ∈ positions q ↔ 1 ≤ t ∧ t ≤ q - 2 := mem_Icc

lemma positions_card (q : ℕ) : (positions q).card = q - 2 := by
  rw [positions, Nat.card_Icc]
  omega

theorem in_band (hf : IsQFree D q) (ht : t ∈ positions q)
    (a : hasWalk D (t + 1) i k) (b : hasWalk D (q - t) k i) :
    (i, k) ∈ band D q t := by
  obtain ⟨lo, hi⟩ := positions_mem.mp ht
  refine band_mem.mpr ⟨mem_gaps.mpr ⟨?_, ?_, ?_⟩, a, b⟩
  · intro e
    subst k
    exact hf _ (by omega) (by omega) i a
  · intro ik
    exact hf (1 + (q - t)) (by omega) (by omega) i
      (hasWalk_append (j := 1) (k := q - t) (b := k) ⟨k, ik, rfl⟩ b)
  intro ki
  exact hf (1 + (t + 1)) (by omega) (by omega) k
    (hasWalk_append (j := 1) (k := t + 1) (b := i) ⟨i, ki, rfl⟩ a)

theorem band_corners (hf : IsQFree D q) (ht : t ∈ positions q)
    (i j k l : V) (ij : (i, j) ∈ arrows D) (kl : (k, l) ∈ arrows D)
    (jk : hasWalk D t j k) (li : hasWalk D (q - 1 - t) l i) :
    (i, k) ∈ band D q t ∧ (j, l) ∈ band D q t := by
  have a : hasWalk D 1 i j := ⟨j, mem_arrows.mp ij, rfl⟩
  have b : hasWalk D 1 k l := ⟨l, mem_arrows.mp kl, rfl⟩
  obtain ⟨lo, hi⟩ := positions_mem.mp ht
  have e : q - t = q - 1 - t + 1 := by omega
  constructor
  · apply in_band hf ht
    · exact ⟨j, mem_arrows.mp ij, jk⟩
    rw [e]
    exact ⟨l, mem_arrows.mp kl, li⟩
  apply in_band hf ht (hasWalk_append jk b)
  rw [e]
  exact hasWalk_append li a

private lemma ordered_disjoint (hf : IsQFree D q) (hs : s ∈ positions q)
    (ht : t ∈ positions q) (lt : s < t) : Disjoint (band D q s) (band D q t) := by
  rw [disjoint_left]
  rintro ⟨i, k⟩ a b
  have x := (band_mem.mp a).2.1
  have y := (band_mem.mp b).2.2
  have := positions_mem.mp ht
  have := positions_mem.mp hs
  exact hf (s + 1 + (q - t)) (by omega) (by omega) i (hasWalk_append x y)

theorem bands_disjoint (hf : IsQFree D q) :
    Set.PairwiseDisjoint (↑(positions q) : Set ℕ) (band D q) := by
  intro s hs t ht ne
  rcases ne.lt_or_gt with h | h
  · exact ordered_disjoint hf hs ht h
  exact (ordered_disjoint hf ht hs h).symm

theorem bands_mass (hf : IsQFree D q) (nu : ∀ i, 0 ≤ u i) :
    (∑ t ∈ positions q, pairMass u (band D q t)) ≤ pairMass u (gaps D) := by
  unfold pairMass
  rw [← sum_biUnion (bands_disjoint hf)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => mul_nonneg (nu _) (nu _))
  rintro ⟨i, j⟩ h
  obtain ⟨t, _, ht⟩ := mem_biUnion.mp h
  exact (band_mem.mp ht).1

end
end LeanCH.DirectCapstone.SquareRate
