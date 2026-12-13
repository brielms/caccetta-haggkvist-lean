import checkpoints.direct_capstone.DirectCH.PoolBalance

/-! # Literal CH at cutoff three by balance of common nonneighborhoods -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Forks
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]


/-- The three counts measure the other vertices adjacent to precisely
one member of an independent triple, grouped by that member. -/
def sideCount (D : V → V → Prop) [DecidableRel D] (x y z : V) :=
  (pool D x y).card - ((extra D x y z).card + 1)

lemma side_partition {x y z : V} (hz : z ∈ pool D x y) :
    (pool D x y).card = sideCount D x y z + (extra D x y z).card + 1 := by
  have sub : extra D x y z ⊂ pool D x y := by
    refine ⟨inter_subset_left, fun h => ?_⟩
    have k := (mem_inter.mp (h hz)).2
    simp [holes] at k
  have := card_lt_card sub
  unfold sideCount
  omega

/-- No upper bound on any of the four counts in the partition. -/
def EvenSides (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ x, ∀ y ∈ holes D x, ∀ z ∈ pool D x y,
    3 * sideCount D x y z ≤ 2 * (sideCount D y z x + sideCount D z x y) + 4

theorem side_iff : EvenSides D ↔ BalancedPools D := by
  constructor
  · intro h x y hy z hz
    have p := next_pair hy hz
    have q := next_pair p.1 p.2
    have a := h x y hy z hz
    have b := h y z p.1 x p.2
    have c := h z x q.1 y q.2
    have u := side_partition hz
    have v := side_partition p.2
    have w := side_partition q.2
    rw [← extra_rot D y z x, ← extra_rot D x y z] at w
    rw [← extra_rot D x y z] at v
    unfold widest combined
    omega
  intro h x y hy z hz
  have p := next_pair hy hz
  have q := next_pair p.1 p.2
  have a := h x y hy z hz
  have u := side_partition hz
  have v := side_partition p.2
  have w := side_partition q.2
  rw [← extra_rot D y z x, ← extra_rot D x y z] at w
  rw [← extra_rot D x y z] at v
  unfold widest combined at a
  omega

end
end LeanCH.DirectCapstone.Forks

namespace LeanCH.DirectCapstone
open Forks

/-- Only the missing pairs of the regular graph enter the side test. -/
theorem literal_CH3_of_even_sides {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (reg : ∀ i, (outN (chAdj G n) i).card = r) (even : EvenSides (chAdj G n)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf _
  exact regular_unbalanced hf hr reg (by simpa only [Fintype.card_fin] using size) (side_iff.mp even)

/-- The global test compares different triples and allows variable outdegrees. -/
theorem literal_CH3_of_pool_balance {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (test : 6 * (loss (chAdj G n) r : ℝ) <
      totalOn (chAdj G n) (allowance (chAdj G n)) + 2 * baseline n r) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have h := global_bound hf hr deg (by simpa only [Fintype.card_fin] using size)
  rw [Fintype.card_fin] at h
  exact test.not_ge h

/-- The global test on any one regular spanning subgraph. -/
theorem literal_CH3_of_pool_trim {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {D : Fin n → Fin n → Prop} [DecidableRel D]
    (sub : ∀ i j, D i j → chAdj G n i j) (reg : ∀ i, (outN D i).card = r)
    (test : 0 < totalOn D (allowance D) + 2 * baseline n r) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf _
  have h := regular_bound (isQFree_mono sub hf) hr reg (by simpa only [Fintype.card_fin] using size)
  rw [Fintype.card_fin] at h
  exact test.not_ge h

end LeanCH.DirectCapstone
