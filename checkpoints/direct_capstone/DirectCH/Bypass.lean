import checkpoints.direct_capstone.DirectCH.DoubleBoundary

/-! # Removing a vertex with shortcuts

A short walk on the remaining vertices expands to an original walk
using at most one shortcut. Two consecutive shortcut uses, with any
number of ordinary steps between them, would return too soon to the
deleted vertex. The shortened graph keeps every lower row bound.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.CycleExterior
open Finset
noncomputable section

variable {V : Type*} {D : V → V → Prop} {q : ℕ}

/-- Delete j and shortcut all two-step walks through j. -/
def bypass (D : V → V → Prop) (j : V) (x y : {v : V // v ≠ j}) : Prop :=
  D x y ∨ D x j ∧ D j y

/-- A walk of length at most q lifts with at most one extra step.
The endpoint case n = q is useful when two shortcuts are undone. -/
lemma bypass_lift (hf : IsQFree D q) (j : V) {n : ℕ} (lt : n ≤ q)
    {x y : {v : V // v ≠ j}} (w : hasWalk (bypass D j) n x y) :
    hasWalk D n x y ∨ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = n + 1 ∧
      hasWalk D a x j ∧ hasWalk D b j y := by
  induction n generalizing x with
  | zero => exact Or.inl (congrArg Subtype.val (show x = y from w))
  | succ n ih =>
    obtain ⟨z, e, tail⟩ := w
    rcases ih (by omega) tail with path | ⟨a, b, ha, hb, eq, fw, bw⟩
    · rcases e with xz | ⟨xj, jz⟩
      · exact Or.inl ⟨_, xz, path⟩
      exact Or.inr ⟨1, n + 1, le_rfl, by omega, by omega, ⟨_, xj, rfl⟩, ⟨_, jz, path⟩⟩
    rcases e with xz | ⟨_, jz⟩
    · exact Or.inr ⟨a + 1, b, by omega, hb, by omega, ⟨_, xz, fw⟩, bw⟩
    exact (hf (a + 1) (by omega) (by omega) j ⟨_, jz, fw⟩).elim

/-- The shortest possible closed walk loses at most one step. -/
theorem bypass_free (hf : IsQFree D q) (j : V) : IsQFree (bypass D j) (q - 1) := by
  intro n hn hq x w
  rcases bypass_lift hf j (by omega) w with path | ⟨a, b, _, _, eq, fw, bw⟩
  · exact hf _ hn (by omega) x path
  exact hf (a + b) (by omega) (by omega) x (hasWalk_append fw bw)

/-- Each predecessor of j inherits its successor set. All other vertices
retain their own successor set, so the same prices still suffice. -/
theorem bypass_rows [Fintype V] [DecidableEq V] [DecidableRel D] (hq : 1 ≤ q) (hf : IsQFree D q)
    (w : V → ℝ) (hw : ∀ i, 0 < w i) (row : ∀ i, 1 ≤ ∑ y ∈ outN D i, w y) (j : V)
    [DecidableRel (bypass D j)] (i : {v : V // v ≠ j}) :
    1 ≤ ∑ y ∈ outN (bypass D j) i, w y := by
  classical
  obtain ⟨a, miss, cover⟩ : ∃ a : V, ¬ D a j ∧
      ∀ y : {v : V // v ≠ j}, D a y → bypass D j i y := by
    by_cases h : D i j
    · exact ⟨j, isQFree_irrefl hq hf j, fun _ e => Or.inr ⟨h, e⟩⟩
    exact ⟨i, h, fun _ e => Or.inl e⟩
  let emb := Function.Embedding.subtype (fun v => v ≠ j)
  have sub : outN D a ⊆ (outN (bypass D j) i).map emb := by
    intro y hy
    have e := mem_outN.mp hy
    have ne : y ≠ j := fun h => miss (h ▸ e)
    exact mem_map.mpr ⟨⟨y, ne⟩, mem_outN.mpr (cover _ e), rfl⟩
  have le := sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => (hw y).le)
  rw [sum_map] at le
  exact (row a).trans le

end

end LeanCH.DirectCapstone.CycleExterior
