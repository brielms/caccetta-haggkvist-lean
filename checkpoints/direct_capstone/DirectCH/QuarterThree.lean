import checkpoints.direct_capstone.DirectCH.QuarterOverlap

/-! # Literal CH at cutoff three without the acyclic common nonneighborhood condition -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Forks
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

variable {r : ℕ}

/-- A regular failure requires both an overdrawn pair and an overlap
of two four-sets at positive entries of that pair. -/
theorem overdrawn [Nonempty V] (hf : IsQFree D 3) (hr : 0 < r)
    (deg : ∀ i, (outN D i).card = r) (size : Fintype.card V ≤ 3 * r) :
    ∃ x, ∃ y ∈ holes D x, 4 * (core D x y).card ≤ spent D x y ∧
      ∃ z ∈ candidates D x y, 2 ≤ (candidates D x y ∩ holes D z).card := by
  have no := overlap hf hr (fun i => (deg i).ge) size
    (fun i hi => False.elim (hi.ne (deg i).symm))
  unfold LocalTest within gapsOne at no
  push Not at no
  obtain ⟨x, y, hy, hi, z, hz, big⟩ := no
  exact ⟨x, y, hy, by split_ifs at hi <;> omega, z, hz, big⟩

end
end LeanCH.DirectCapstone.Forks

namespace LeanCH.DirectCapstone
open Finset Forks

/-- No two independent sets of four share a triple. There is no assumption on cycles in common nonneighborhoods. -/
theorem literal_CH3_of_unique_extension {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (reg : ∀ i, (outN (chAdj G n) i).card = r)
    (unique : UniqueExtension (chAdj G n)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  exact overlap hf hr deg sz (fun i hi => False.elim (hi.ne (reg i).symm)) unique.localTest

/-- The local test permits unrestricted overlap at pairs which have enough common successors. -/
theorem literal_CH3_of_quarter_local {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (test : LocalTest (chAdj G n))
    (surplus : ∀ i, r < (outN (chAdj G n) i).card →
      2 * n ≤ 3 * r + (outN (chAdj G n) i).card + 3 + 2 * (inN (chAdj G n) i).card) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  exact overlap hf hr deg sz (by simpa only [Fintype.card_fin] using surplus) test

/-- An irregular version counting only triples that have at least two extensions. -/
theorem literal_CH3_of_quarter_bound {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (few : 4 * rich (chAdj G n) 2 + 12 * loss (chAdj G n) r <
      4 * baseline n r + 3 * shared (chAdj G n)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  have h := double_bound hf hr deg sz
  rw [Fintype.card_fin] at h
  exact few.not_ge h

/-- Use the exact unpaid fractions instead of counting all doubly extendible triples. -/
theorem literal_CH3_of_quarter_debt {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (few : debt (chAdj G n) (keep (chAdj G n)) + 12 * loss (chAdj G n) r <
      4 * baseline n r + 3 * shared (chAdj G n)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  have h := (keep_fits hf).bound hf hr deg sz
  rw [Fintype.card_fin] at h
  exact few.not_ge h

/-- Both the triple and common-target counts are evaluated on the same regular subgraph. -/
theorem literal_CH3_of_quarter_trim {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {D : Fin n → Fin n → Prop} [DecidableRel D]
    (sub : ∀ i j, D i j → chAdj G n i j) (reg : ∀ i, (outN D i).card = r)
    (few : 4 * rich D 2 < 4 * baseline n r + 3 * shared D) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf _
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  have h := regular_double (isQFree_mono sub hf) hr reg sz
  rw [Fintype.card_fin] at h
  exact few.not_ge h

/-- A general test allowing arbitrary payments that obey the pair capacities. -/
theorem literal_CH3_of_quarter_cover {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {D : Fin n → Fin n → Prop} [DecidableRel D]
    (sub : ∀ i j, D i j → chAdj G n i j) (reg : ∀ i, (outN D i).card = r)
    {f : Fin n → Fin n → Fin n → ℕ} (fit : Fits D f)
    (cheap : debt D f < 4 * baseline n r + 3 * shared D) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf _
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  have h := fit.exact (isQFree_mono sub hf) hr reg sz
  rw [Fintype.card_fin] at h
  exact cheap.not_ge h

end LeanCH.DirectCapstone
