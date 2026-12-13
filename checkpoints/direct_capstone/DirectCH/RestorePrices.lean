import checkpoints.direct_capstone.DirectCH.RestoreMix

/-! # Restoring the shifted and Seymour inequalities from smaller supports -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Restore
open Finset UnitLoads Skew RowChoice Tangent
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {T : Finset V}

variable {p : T → V → ℝ}

/-- A price on a deletion, written on the original vertex set. -/
def Child (M : Matrix V V ℝ) (i : V) (z : V → ℝ) : Prop :=
  z i = 0 ∧ ∀ j, j ≠ i → (M *ᵥ z) j ≤ 0

/-- Signed deletions suffice. Only the selected rows count in each
sum. The two endpoints need not attain their slack on the same rows. -/
structure Family (D : V → V → Prop) [DecidableRel D] (T : Finset V)
    (p : T → V → ℝ) : Prop where
  active : T.Nonempty
  base : ∀ i : T, Child (game D 0) i.val (p i)
  endpt : ∀ i : T, Child (game D 1) i.val (p i)
  strict : ∀ i, (∑ j : T, (game D 0 *ᵥ p i) j.val) < 0
  weak : ∀ i, (∑ j : T, (game D 1 *ᵥ p i) j.val) ≤ 0

/-- When the prices are nonnegative, one endpoint alone with a weak
budget already gives a nonnegative price for the full matrix. -/
theorem restore_one (M : Matrix V V ℝ) (ne : T.Nonempty)
    (pn : ∀ i j, 0 ≤ p i j) (pm : ∀ i, ∑ j, p i j = 1)
    (child : ∀ i : T, Child M i.val (p i))
    (weak : ∀ i, (∑ j : T, (M *ᵥ p i) j.val) ≤ 0) :
    ∃ z : V → ℝ, (∀ j, 0 ≤ z j) ∧ (∑ j, z j) = 1 ∧ ∀ j, (M *ᵥ z) j ≤ 0 := by
  obtain ⟨a, nn, one, pay⟩ := cover ne (fun i => M *ᵥ p i) (fun i => (child i).2) weak p
  obtain ⟨nz, tot⟩ := probability p a pn pm nn one
  exact ⟨_, nz, tot, pay M fun _ _ => le_rfl⟩

/-- Budgeting the larger error separately at every row gives a
single probability for the entire interval. -/
theorem restore_joint (ne : T.Nonempty)
    (pn : ∀ i j, 0 ≤ p i j) (pm : ∀ i, ∑ j, p i j = 1)
    (base : ∀ i : T, Child (game D 0) i.val (p i))
    (top : ∀ i : T, Child (game D 1) i.val (p i))
    (weak : ∀ i, (∑ j : T, max ((game D 0 *ᵥ p i) j.val) ((game D 1 *ᵥ p i) j.val)) ≤ 0) :
    Joint D := by
  let R (i : T) (j : V) := max ((game D 0 *ᵥ p i) j) ((game D 1 *ᵥ p i) j)
  have off (i : T) (j : V) (h : j ≠ i.val) : R i j ≤ 0 :=
    max_le ((base i).2 j h) ((top i).2 j h)
  obtain ⟨a, nn, one, pay⟩ := cover ne R off weak p
  obtain ⟨nz, tot⟩ := probability p a pn pm nn one
  exact ⟨_, nz, tot, pay _ (fun _ _ => le_max_left _ _), pay _ (fun _ _ => le_max_right _ _)⟩

variable {s : ℝ}

lemma interpolate (D : V → V → Prop) [DecidableRel D] (s : ℝ) (z : V → ℝ) (i : V) :
    (game D s *ᵥ z) i =
      (1 - s) * (game D 0 *ᵥ z) i + s * (game D 1 *ᵥ z) i := by
  simp only [Skew.load]
  ring

/-- Separate aggregate endpoint budgets allow the mixture to depend
on the parameter. It has a strict row among the restored vertices. -/
theorem Family.combine (L : Family D T p) (lo : 0 ≤ s) (hi : s < 1) :
    ∃ a : T → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
      (∀ j, (game D s *ᵥ (∑ i, a i • p i)) j ≤ 0) ∧
      ∃ j ∈ T, (game D s *ᵥ (∑ i, a i • p i)) j < 0 := by
  let R (i : T) := game D s *ᵥ p i
  have off (i : T) (j : V) (h : j ≠ i.val) : R i j ≤ 0 := by
    change (game D s *ᵥ p i) j ≤ 0
    rw [interpolate]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hi).le ((L.base i).2 j h))
      (mul_nonpos_of_nonneg_of_nonpos lo ((L.endpt i).2 j h))
  have total (i : T) : (∑ j : T, R i j.val) < 0 := by
    simp only [R, interpolate D s, sum_add_distrib, ← mul_sum]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hi) (L.strict i))
      (mul_nonpos_of_nonneg_of_nonpos lo (L.weak i))
  obtain ⟨a, nn, one, eq, ext⟩ := settle L.active R off
  refine ⟨a, nn, one, fun j => ?_, ?_⟩
  · rw [mixture]
    exact mixed_le nn eq ext (fun i => (total i).le) j
  obtain ⟨j, _, nz⟩ := exists_ne_zero_of_sum_ne_zero (one.trans_ne one_ne_zero)
  refine ⟨j, j.property, ?_⟩
  rw [mixture]
  exact (eq j).trans_lt (mul_neg_of_pos_of_neg ((nn j).lt_of_ne nz.symm) (total j))

end
end LeanCH.DirectCapstone.Restore
