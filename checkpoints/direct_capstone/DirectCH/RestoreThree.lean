import checkpoints.direct_capstone.DirectCH.RestorePeel

/-! # Eliminating a positive null law by mixing prices on smaller supports -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Restore
open Finset UnitLoads Skew RowChoice Tangent
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {T : Finset V}

open TiedNeighborhoods

/-- A nonempty pool rules out any strictly positive left null law,
even if the deletion prices have negative entries. -/
theorem no_left {s : ℝ} {y : V → ℝ} (lo : 0 ≤ s) (hi : s < 1)
    (py : ∀ i, 0 < y i) (null : y ᵥ* game D s = 0) : pool D = ∅ := by
  by_contra notempty
  obtain ⟨T, p, L⟩ := (pool_iff D).mp (nonempty_iff_ne_empty.mpr notempty)
  obtain ⟨a, _, _, le, j, _, lt⟩ := L.combine lo hi
  have neg : y ⬝ᵥ (game D s *ᵥ (∑ i, a i • p i)) < 0 :=
    sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (py i).le (le i))
      ⟨j, mem_univ _, mul_neg_of_pos_of_neg (py j) lt⟩
  rw [Matrix.dotProduct_mulVec, null, zero_dotProduct] at neg
  exact lt_irrefl _ neg

/-- A common null vector or a signed linear certificate from the
previous reduction can be used when pruning empties both pools. -/
def Through (n : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U], Fintype.card U ≤ n →
    ∀ (G : U → U → Prop) [DecidableRel G],
      IsQFree G 3 → ShortReturnComplete G 3 → StronglyConnected G → Prime G →
      pool G = ∅ → pool (revAdj G) = ∅ → Pass G ∨ Pass (revAdj G)

theorem Through.restrict {n : ℕ} (test : Through n) : Tangent.Through n := by
  intro U _ _ _ le G _ t u v C
  have a := no_left C.lower C.upper C.yp C.left
  have b := no_left C.lower C.upper C.xp C.reverse_pair.left
  exact ((test U le G C.free C.complete C.strong C.prime a b).elim
    C.no_pass C.reverse_pair.no_pass).elim

/-- A direct, one-endpoint use of the mixing lemma on the original
graph. The budgets may be weak and there is no hypothesis on the
other orientation. -/
theorem no_strict (ne : T.Nonempty) {p : T → V → ℝ}
    (pn : ∀ i j, 0 ≤ p i j) (pm : ∀ i, ∑ j, p i j = 1)
    (child : ∀ i : T, Child (game (revAdj D) 0) i.val (p i))
    (weak : ∀ i, (∑ j : T, (game (revAdj D) 0 *ᵥ p i) j.val) ≤ 0)
    (x : V → ℝ) (nn : ∀ i, 0 ≤ x i) : ¬∀ i, 0 < (game D 0 *ᵥ x) i := by
  intro bad
  obtain ⟨z, nz, one, le⟩ := restore_one _ ne pn pm child weak
  obtain ⟨j, _, pos⟩ := exists_ne_zero_of_sum_ne_zero (one.trans_ne one_ne_zero)
  have h : 0 < z ⬝ᵥ (game D 0 *ᵥ x) :=
    sum_pos' (fun i _ => mul_nonneg (nz i) (bad i).le)
      ⟨j, mem_univ _, mul_pos ((nz j).lt_of_ne pos.symm) (bad j)⟩
  have low : x ⬝ᵥ (game (revAdj D) 0 *ᵥ z) ≤ 0 :=
    sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (nn i) (le i)
  rw [Skew.reverse, Matrix.dotProduct_transpose_mulVec] at low
  exact h.not_ge low

/-- The degree bound on the original graph needs only a one-endpoint
family with nonnegative prices and weak budgets. -/
theorem degree (ne : T.Nonempty) {p : T → V → ℝ}
    (pn : ∀ i j, 0 ≤ p i j) (pm : ∀ i, ∑ j, p i j = 1)
    (child : ∀ i : T, Child (game (revAdj D) 0) i.val (p i))
    (weak : ∀ i, (∑ j : T, (game (revAdj D) 0 *ᵥ p i) j.val) ≤ 0) :
    ∃ i, 1 + 3 * (outN D i).card ≤ Fintype.card V := by
  by_contra! high
  apply no_strict ne pn pm child weak (fun _ => 1) (fun _ => zero_le_one)
  intro i
  rw [game, zero_smul, sub_zero, shiftMat_load, sub_pos]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact_mod_cast high i

end
end LeanCH.DirectCapstone.Restore

namespace LeanCH.DirectCapstone

theorem literal_CH3_of_restoration {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : Restore.Through n) : CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_CH3_of_tangent hn hr hloop hmin hnr test.restrict

end LeanCH.DirectCapstone
