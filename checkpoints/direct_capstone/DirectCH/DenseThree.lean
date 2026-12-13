import checkpoints.direct_capstone.DirectCH.DenseLimits

/-! # The dense and sparse sides of a cycle transversal at cutoff three -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankOrder
open Finset UnitLoads
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {B : Finset V} {r q : ℕ}

/-- The same set B must pay in both arcs and gaps. -/
theorem feedback_window [Nonempty V] (hf : IsQFree D 3)
    (deg : ∀ i, r ≤ (outN D i).card) (size : Fintype.card V ≤ 3 * r)
    (rate : Rate D B q) (peel : Peel D (univ \ B) (fun _ => 0)) :
    B.card ^ 2 < 12 * arcs D B ∧ Fintype.card V ^ 2 < 84 * arcs D B ∧
    (max 1 (B.card + 2 * r - Fintype.card V))^2 ≤ q * holesInside D B := by
  have part : (univ \ B) ∪ B = univ := sdiff_union_of_subset (subset_univ _)
  have pair := after_feedback hf deg size part sdiff_disjoint peel
  exact ⟨pair.1, pair.2, feedback_limit hf deg size rate peel⟩

end
end LeanCH.DirectCapstone.RankOrder

namespace LeanCH.DirectCapstone
open Finset RankOrder

theorem literal_CH3_of_dense_subset {G : CH.Digraph} {n r q u : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r)
    {B : Finset (Fin n)} (ne : B.Nonempty) (rate : Rate (chAdj G n) B q)
    (parents : ∀ i ∈ B, u ≤ (inN (chAdj G n) i \ B).card)
    (dense : q * holesInside (chAdj G n) B <
      (B.card + 2 * r + u - (n + 171351 * (r - 1) / 500000)) ^ 2) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have b := limit hf deg ne rate parents
  rw [Fintype.card_fin] at b
  exact dense.not_ge b

theorem literal_CH3_of_dense_rim_cut {G : CH.Digraph} {n r q u k : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r)
    {B : Finset (Fin n)} (ne : B.Nonempty) (rate : Rate (chAdj G n) B q)
    (parents : ∀ i ∈ B, u ≤ (inN (chAdj G n) i \ B).card)
    (hk : 0 < k) (avoid : ∀ i ∈ B,
      IsQFree (fun x y : ↥(outN (chAdj G n) i \ B) => chAdj G n x y) (k + 10))
    (dense : q * holesInside (chAdj G n) B < (B.card + 2 * r + u - (n + r / k)) ^ 2) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have b := rim_limit hf deg ne rate parents hk avoid
  rw [Fintype.card_fin] at b
  exact dense.not_ge b

theorem literal_CH3_of_dense_feedback {G : CH.Digraph} {n r q : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {B : Finset (Fin n)} (rate : Rate (chAdj G n) B q)
    (peel : Peel (chAdj G n) (univ \ B) (fun _ => 0))
    (dense : q * holesInside (chAdj G n) B < (max 1 (B.card + 2 * r - n)) ^ 2) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have bound := feedback_limit hf deg (by simpa only [Fintype.card_fin] using size) rate peel
  rw [Fintype.card_fin] at bound
  exact dense.not_ge bound

/-- All directed cycles meet one set whose distinct vertices are pairwise adjacent. -/
theorem literal_CH3_of_tournament_feedback {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {B : Finset (Fin n)} (peel : Peel (chAdj G n) (univ \ B) (fun _ => 0))
    (complete : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → chAdj G n i j ∨ chAdj G n j i) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply literal_CH3_of_dense_feedback hn hr hloop hmin size (q := 6) (.inl rfl) peel
  have empty : holesInside (chAdj G n) B = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨jb, hole⟩ := mem_inter.mp hj
    obtain ⟨_, ne, a, b⟩ := mem_filter.mp hole
    exact (complete i hi j jb ne.symm).elim a b
  rw [empty, mul_zero]
  exact Nat.pow_pos (lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _))

end LeanCH.DirectCapstone
