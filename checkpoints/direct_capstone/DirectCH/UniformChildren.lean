import checkpoints.direct_capstone.DirectCH.ReflectionThree
import checkpoints.direct_capstone.DirectCH.DeletionCards
import checkpoints.direct_capstone.DirectCH.JointRows

/-! # The smaller uniform games supply a price on every vertex deletion -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DeletionFrame
open Finset UnitLoads
noncomputable section

open scoped Matrix

open Skew RowChoice

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {t : ℝ} {n : ℕ}

def Safe (n : ℕ) : Prop := ∀ m ≤ n, ¬Skew.Failure m

/-- No smaller positive game gives a price at this same parameter,
by applying the supported-row theorem to two equal matrices. -/
theorem Safe.price [Nonempty V] (safe : Safe n) (size : Fintype.card V ≤ n)
    (free : IsQFree D 3) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p : V → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧ ∀ j, (game D t *ᵥ p) j ≤ 0 := by
  classical
  suffices same : Same (game D t) (game D t) by
    obtain ⟨p, nn, one, low, _⟩ := same.common
    exact ⟨p, nn, one, low⟩
  intro x nn ne
  by_contra! no
  let S := univ.filter fun i => 0 < x i
  obtain ⟨i, hi⟩ := ne
  let _ : Nonempty S := ⟨⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩⟩
  let G (i j : S) := D i j
  let _ : DecidableRel G := fun i j => inferInstanceAs (Decidable (D i j))
  apply safe S.card ((card_le_univ S).trans size)
  refine ⟨S, inferInstance, inferInstance, inferInstance, Fintype.card_coe _,
    G, inferInstance, isQFree_subtype free (fun i => i ∈ S), t, ht, fun j => x j,
    fun j => (mem_filter.mp j.property).2, fun j => ?_⟩
  have keep (f : V → ℝ) (zero : ∀ k, x k = 0 → f k = 0) : ∑ k ∈ S, f k = ∑ k, f k := by
    apply sum_subset (subset_univ _)
    exact fun k hk miss => zero k (le_antisymm (le_of_not_gt fun h =>
      miss (mem_filter.mpr ⟨hk, h⟩)) (nn k))
  have val : (game G t *ᵥ (fun k => x k)) j = (game D t *ᵥ x) j.val := by
    rw [Skew.load, outN, inN, sum_filter, sum_filter,
      sum_coe_sort S (fun k => if D j.val k then x k else 0),
      sum_coe_sort S (fun k => if D k j.val then x k else 0), sum_coe_sort S x,
      keep _ (fun k h => by simp [h]), keep _ (fun k h => by simp [h]), keep _ (fun _ h => h)]
    simp only [Skew.load, outN, inN, sum_filter]
  rw [val]
  exact lt_of_not_ge fun h => (no j (mem_filter.mp j.property).2 h).not_ge h

theorem child_price (least : ∀ m < Fintype.card V, ¬Skew.Failure m)
    (free : IsQFree D 3) (ht : t ∈ Set.Icc (0 : ℝ) 1) (many : 2 ≤ Fintype.card V) (i : V) :
    ∃ p : V → ℝ, (∀ j, 0 ≤ p j) ∧ p i = 0 ∧ Away (game D t) i p := by
  classical
  let S := univ.erase i
  have size : Fintype.card S = Fintype.card V - 1 := by
    rw [Fintype.card_coe, card_erase_of_mem (mem_univ i), card_univ]
  let _ : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  have safe : Safe (Fintype.card V - 1) := fun m le => least m (by omega)
  obtain ⟨q, nn, one, low⟩ := safe.price size.le
    (isQFree_subtype free (fun j => j ∈ S)) ht
  obtain ⟨p, zero, eq, sm⟩ := pad i q
  have tot : ∑ j, p j = 1 := by
    rw [sm univ]
    simpa only [mem_univ, filter_true] using one
  refine ⟨p, fun j => ?_, zero, tot, fun j ne => ?_⟩
  · by_cases same : j = i
    · simpa [same] using zero.ge
    exact (nn ⟨j, mem_erase.mpr ⟨same, mem_univ _⟩⟩).trans_eq (eq _).symm
  have cap := low ⟨j, mem_erase.mpr ⟨ne, mem_univ _⟩⟩
  rw [Skew.load, sm (outN D j), sm (inN D j), tot,
    show p j = q ⟨j, mem_erase.mpr ⟨ne, mem_univ _⟩⟩ from eq ⟨j, mem_erase.mpr ⟨ne, mem_univ _⟩⟩]
  simpa only [Skew.load, one, outN, inN, mem_filter, mem_univ, true_and] using cap

end
end LeanCH.DirectCapstone.DeletionFrame
