import checkpoints.direct_capstone.DirectCH.RowProduct

/-! # Exact one-coordinate test for the simultaneous shifted and Seymour inequalities -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowProduct
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {S : Finset V} {x : V → ℝ} {r : ℝ} {n : ℕ}

theorem Isolated.wins {i : V} (W : Isolated D r i x) (hr : 0 < r) :
    ∃ T : Finset V, Wins D T := by
  let T := univ.filter fun k => 0 < (game D 0 *ᵥ x) k
  have pos : 0 < r * (∑ k, x k) :=
    mul_pos hr (sum_pos (fun k _ => W.pos k) ⟨i, mem_univ _⟩)
  refine ⟨T, x, W.pos, fun k => ?_⟩
  rw [pick_load]
  split
  next h => exact (mem_filter.mp h).2
  next h =>
    have low : (game D 0 *ᵥ x) k ≤ 0 :=
      le_of_not_gt fun a => h (mem_filter.mpr ⟨mem_univ k, a⟩)
    by_contra! bad
    have gt : 0 < term D r x k :=
      mul_pos (sub_pos.mpr (bad.trans_lt pos)) (sub_pos.mpr (low.trans_lt pos))
    by_cases ne : k = i
    · exact (show 0 < term D r x i from ne ▸ gt).not_ge W.neg.le
    exact gt.ne' (W.off k ne)

/-- Arbitrarily small shifts suffice. The row to be excluded does
not have to be identified in advance. -/
def Test (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ a : ℝ, 0 < a → ∃ r : ℝ, 0 < r ∧ r < a ∧ ∀ i x, ¬Isolated D r i x

theorem Test.excludes [Nonempty V] (h : Test D) (C : Core D S) : False := by
  obtain ⟨i, hi⟩ := C.nonempty
  let w := (pick D S)⁻¹ *ᵥ (1 : V → ℝ)
  have nn : ∀ j, 0 ≤ w j := C.nonneg w (by simp [w, C.solve])
  have pos : 0 < (∑ j, w j) + 1 :=
    add_pos_of_nonneg_of_pos (sum_nonneg fun j _ => nn j) one_pos
  obtain ⟨s, ps, lt, no⟩ := h _ (one_div_pos.mpr pos)
  have small : s * (∑ j, w j) < 1 := by
    linarith only [(lt_div_iff₀ pos).mp lt, ps]
  obtain ⟨z, Z⟩ := isolate C i hi ps small
  exact no i z Z

def Through (n : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U], Fintype.card U ≤ n →
    ∀ (G : U → U → Prop) [DecidableRel G], IsQFree G 3 → ShortReturnComplete G 3 → Test G

theorem through_iff (n : ℕ) : Through n ↔ ∀ m ≤ n, ¬RowChoice.Fails m := by
  constructor
  · intro test m le failure
    obtain ⟨U, _, _, _, size, G, _, T, C⟩ := RowChoice.minimal failure
    exact (test U (size.trans le) G C.free C.complete).excludes C
  intro good U _ _ _ size G _ free _ a pa
  refine ⟨a / 2, by linarith, by linarith, fun i z W => ?_⟩
  exact good _ size ⟨U, inferInstance, inferInstance, inferInstance, rfl,
    G, inferInstance, free, W.wins (by linarith)⟩

theorem Through.switch (h : Through n) : SwitchThrough n := by
  intro U _ _ _ le G _ T C
  exact ((h U le G C.free C.complete).excludes C).elim

end
end LeanCH.DirectCapstone.RowProduct
namespace LeanCH.DirectCapstone

theorem literal_CH3_of_row_products {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : RowProduct.Through n) : CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_CH3_of_row_switch hn hr hloop hmin hnr test.switch

end LeanCH.DirectCapstone
