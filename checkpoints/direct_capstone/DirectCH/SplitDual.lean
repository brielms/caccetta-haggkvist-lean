import checkpoints.direct_capstone.DirectCH.SplitThree

/-! # Linear scores paying both alternatives of each separate row -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowSplit
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {U S B : Finset V} {i : V} {h x : V → ℝ} {k : ℕ}

/-- Each score must be nonpositive on each of its two branches.
It can be represented by different multipliers on the two sides. -/
structure Scores (D : V → V → Prop) [DecidableRel D] (U : Finset V)
    (i : V) (h : V → ℝ) (g : Matrix V V ℝ) : Prop where
  total : ∀ z, Cone D U i h z → (game D 0 *ᵥ z) i ≤ ∑ j ∈ U.erase i, g j ⬝ᵥ z
  seymour : ∀ j ∈ U.erase i, ∀ z, Cone D U i h z →
    (game D 1 *ᵥ z) j = h j * (game D 0 *ᵥ z) i → g j ⬝ᵥ z ≤ 0
  shifted : ∀ j ∈ U.erase i, ∀ z, Cone D U i h z →
    (game D 0 *ᵥ z) j = h j * (game D 0 *ᵥ z) i →
    (game D 1 *ᵥ z) j ≤ 0 → g j ⬝ᵥ z ≤ 0

variable {g : Matrix V V ℝ}

theorem Scores.excludes (P : Scores D U i h g) (L : Lift D U i h 1 x) : False := by
  apply L.hot.not_ge
  apply (P.total x L.toCone).trans
  refine sum_nonpos fun j hj => ?_
  obtain ⟨y, sum_y, ok⟩ := L.split {j} (singleton_subset_iff.mpr hj) (by simp)
  rw [← sum_y, dotProduct_sum]
  apply sum_nonpos
  intro W hw
  obtain ⟨c, br⟩ := ok W hw
  have h := br j (mem_singleton_self _)
  split at h
  · exact P.shifted j hj _ c h.1 h.2
  exact P.seymour j hj _ c h

def Scored (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ i, ∃ (h : V → ℝ) (g : Matrix V V ℝ), (∀ j, 0 ≤ h j) ∧ Scores D univ i h g

theorem Scored.all (R : Scored D) : AllPivots 1 D := by
  intro j
  obtain ⟨r, f, nr, a⟩ := R j
  exact ⟨r, nr, fun _ => a.excludes⟩

theorem Scored.or_route {n : ℕ}
    (test : RowProduct.OnPrimes (fun D _ => Scored D ∨ RowProduct.Route D) n) :
    SwitchThrough n := by
  intro V _ _ _ size G _ T C
  rcases test V size G C.free C.complete (RowProduct.strong C)
    (RowProduct.prime C) with s | a | b
  · exact (s.all.eliminates.excludes C).elim
  · exact (a.test.excludes C).elim
  exact (b.excludes C).elim

end
end LeanCH.DirectCapstone.RowSplit
namespace LeanCH.DirectCapstone

theorem literal_CH3_of_split_scores {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : RowProduct.OnPrimes (fun D _ => RowSplit.Scored D ∨ RowProduct.Route D) n) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_CH3_of_row_switch hn hr hloop hmin hnr (RowSplit.Scored.or_route test)

end LeanCH.DirectCapstone
