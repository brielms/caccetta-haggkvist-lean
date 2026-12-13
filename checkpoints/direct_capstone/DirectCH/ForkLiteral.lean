import checkpoints.direct_capstone.DirectCH.ForkLoss

/-! # Literal CH at cutoff three from independent triples and their extensions -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Forks
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

/-- The general criterion allows both a pair-dependent reserve and a
bound on the number of independent triples that escape assignment. -/
theorem exclude [Nonempty V] {r k c : ℕ} {w : V → V → ℕ}
    (hf : IsQFree D 3) (hr : 0 < r)
    (deg : ∀ i, r ≤ (outN D i).card) (size : Fintype.card V ≤ 3 * r)
    (choose : Choice D c)
    (tight : ∀ x y z, tri D x y z = 1 → (extra D x y z).card < k →
      Fintype.card V + (2 + 3 * c) * (extra D x y z).card + w x y + w y z + w z x <
        (outN D x).card + (outN D y).card + (outN D z).card + 3 +
          (core D x y ∩ outN D z).card)
    (few : rich D k + 3 * remaining D w + 3 * loss D r <
      3 * forks D + baseline (Fintype.card V) r) : False := by
  have h := needed choose tight
  have b := balance hf hr deg size
  omega

end
end LeanCH.DirectCapstone.Forks

namespace LeanCH.DirectCapstone
open Finset Forks SeymourCuts

/-- An irregular graph is tested directly, with no deletions. -/
theorem literal_CH3_of_few_extendible_triples {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (few : 2 * rich (chAdj G n) 1 + 6 * loss (chAdj G n) r <
      2 * baseline n r + 3 * reserve (chAdj G n) r) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  have h := richness hf hr deg sz
  rw [Fintype.card_fin] at h
  exact few.not_ge h

/-- The indegree test applies only to vertices of outdegree greater than r. -/
theorem literal_CH3_of_no_four_surplus {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (no : NoFour (chAdj G n))
    (surplus : ∀ i, r < (outN (chAdj G n) i).card →
      2 * n ≤ 3 * r + (outN (chAdj G n) i).card + 3 + 2 * (inN (chAdj G n) i).card) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  exact independent_four hf hr deg sz (by simpa only [Fintype.card_fin] using surplus) no

/-- Independence number at most three and constant outdegree suffice. -/
theorem literal_CH3_of_regular_no_four {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (reg : ∀ i, (outN (chAdj G n) i).card = r)
    (no : NoFour (chAdj G n)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  exact independent_four hf hr deg sz (fun i h => False.elim (h.ne (reg i).symm)) no

/-- The count and independence conditions concern the same regular subgraph. -/
theorem literal_CH3_of_trim_few_extensions {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {D : Fin n → Fin n → Prop} [DecidableRel D]
    (sub : ∀ i j, D i j → chAdj G n i j) (reg : ∀ i, (outN D i).card = r)
    (few : 2 * rich D 1 < 2 * baseline n r + 3 * shared D) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf _
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  have h := regular_rich (isQFree_mono sub hf) hr reg sz
  rw [Fintype.card_fin] at h
  exact few.not_ge h

/-- Acyclic common nonneighborhoods allow one extension at every triple. -/
theorem literal_CH3_of_few_double_extensions {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (reg : ∀ i, (outN (chAdj G n) i).card = r)
    (sink : ∀ x, ∀ y ∈ holes (chAdj G n) x,
      RankOrder.Peel (chAdj G n) (pool (chAdj G n) x y) (fun _ => 0))
    (few : rich (chAdj G n) 2 < baseline n r) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf _
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  have h := regular_twice hf hr reg sz sink
  rw [Fintype.card_fin] at h
  exact few.not_ge h

end LeanCH.DirectCapstone
