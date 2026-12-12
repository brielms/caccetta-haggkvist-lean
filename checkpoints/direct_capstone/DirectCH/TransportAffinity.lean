import checkpoints.direct_capstone.DirectCH.TransportCover

/-! # Combining local mass comparisons without a common transport -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {α : Type*} {X Y : Finset α} {a b : α → ℝ}
    {R : α → α → Prop} {d s : ℝ}

/-- A lower bound on the price of every reciprocal pair. -/
def Pays (R : α → α → Prop) (X Y : Finset α) (a b : α → ℝ) (d : ℝ) : Prop :=
  ∀ h g : α → ℝ, (∀ i, 0 ≤ h i) → (∀ j, 0 ≤ g j) →
    (∀ i ∈ X, ∀ j ∈ Y, R i j → 1 ≤ h i * g j) →
    d ≤ (∑ i ∈ X, a i * h i) + ∑ j ∈ Y, b j * g j

theorem Pays.of_covers (forward : Covers R X X a b (s ^ 2))
    (back : Covers (flip R) X X b a (s ^ 2))
    (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i)
    (cp : (1 + s ^ 2) * d ≤ 2 * s) :
    Pays R X X a b (d * ((∑ i ∈ X, a i) + ∑ i ∈ X, b i)) :=
  fun _ _ hn gn recip => cover_bound forward back an bn hn gn recip cp

/-- Divide the requests on each side independently. Cross terms can be
discarded. Neither side of a piece has to have the same mass as the other. -/
theorem Pays.split [DecidableEq α] {U W : Finset α} {e : ℝ}
    (sub : U ⊆ X) (sub' : W ⊆ Y) (p : Pays R U W a b d)
    (z : Pays R (X \ U) (Y \ W) a b e) :
    Pays R X Y a b (d + e) := by
  intro h g hn gn reci
  have u := p h g hn gn fun i ix j jy => reci i (sub ix) j (sub' jy)
  have r := z h g hn gn fun i ix j jy => reci i (mem_sdiff.mp ix).1 j (mem_sdiff.mp jy).1
  linarith only [u, r, sum_sdiff sub (f := fun i => a i * h i),
    sum_sdiff sub' (f := fun j => b j * g j)]

/-- A one-sided cut test with target ratio s². On a balanced block with
masses A,B and s²=B/A this pays 2√(AB). -/
theorem Pays.of_block (cover : Covers R X Y a b (s ^ 2))
    (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i) (sn : 0 < s) :
    Pays R X Y a b (2 * s * ∑ i ∈ X, a i) := by
  classical
  intro h g hn gn reci
  have step (i) (ix : i ∈ X) (j) (jy : j ∈ Y) (ij : R i j) :
      max 0 (2 * s - h i) ≤ s ^ 2 * g j := by
    refine max_le (mul_nonneg (sq_nonneg _) (gn j)) ?_
    have xy := reci i ix j jy ij
    have xp := pos_of_mul_pos_left (zero_lt_one.trans_le xy) (gn j)
    apply le_of_mul_le_mul_left _ xp
    linarith only [sq_nonneg (h i - s), mul_le_mul_of_nonneg_left xy (sq_nonneg s)]
  have r := cover.compare (f := fun i => max 0 (2 * s - h i)) (g := fun j => s ^ 2 * g j)
    bn (fun _ _ => le_max_left _ _) (fun j => mul_nonneg (sq_nonneg _) (gn j)) step
  have eq (j : α) : b j * (s ^ 2 * g j) = s ^ 2 * (b j * g j) := by ring
  simp_rw [eq, ← mul_sum] at r
  have l := le_of_mul_le_mul_left r (sq_pos_of_pos sn)
  have k := sum_le_sum (s := X) fun i _ => mul_le_mul_of_nonneg_left
    (le_max_right 0 (2 * s - h i)) (an i)
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul] at k
  linarith only [l, k]

/-- Two nonnegative allocations. The first respects the left budgets
and the second the right budgets. Each cell earns twice their geometric mean. -/
theorem Pays.of_allocations (F G Z : α → α → ℝ)
    (left : ∀ i ∈ X, (∑ j ∈ Y, F i j) ≤ a i)
    (right : ∀ j ∈ Y, (∑ i ∈ X, G i j) ≤ b j)
    (cells : ∀ i ∈ X, ∀ j ∈ Y, 0 ≤ F i j ∧ 0 ≤ G i j ∧
      (0 < Z i j → R i j ∧ Z i j ^ 2 ≤ F i j * G i j)) :
    Pays R X Y a b (2 * ∑ i ∈ X, ∑ j ∈ Y, Z i j) := by
  intro h g hn gn reci
  have row (i) (ix : i ∈ X) (j) (jy : j ∈ Y) :
      2 * Z i j ≤ F i j * h i + G i j * g j := by
    obtain ⟨fnn, gnn, ok⟩ := cells i ix j jy
    have x := mul_nonneg fnn (hn i)
    have y := mul_nonneg gnn (gn j)
    by_cases pos : 0 < Z i j
    · obtain ⟨edge, sq⟩ := ok pos
      have b1 := mul_le_mul_of_nonneg_left (reci i ix j jy edge) (mul_nonneg fnn gnn)
      by_contra! lt
      have z := mul_lt_mul_of_pos_right lt
        (show 0 < 2 * Z i j + (F i j * h i + G i j * g j) by linarith only [pos, x, y])
      linarith only [z, sq, b1, sq_nonneg (F i j * h i - G i j * g j)]
    linarith only [x, y, pos]
  have pay := sum_le_sum (s := X) fun i ix => sum_le_sum (s := Y) (row i ix)
  simp_rw [← mul_sum, sum_add_distrib] at pay
  have l := sum_le_sum (s := X) fun i ix => mul_le_mul_of_nonneg_right (left i ix) (hn i)
  have r := sum_le_sum (s := Y) fun j jy => mul_le_mul_of_nonneg_right (right j jy) (gn j)
  simp_rw [sum_mul] at l r
  rw [sum_comm] at r
  exact pay.trans (add_le_add l r)

end
end LeanCH.DirectCapstone.SquareRate
