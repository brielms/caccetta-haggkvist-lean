import checkpoints.direct_capstone.DirectCH.RankGirth

/-! # Literal CH at three from sparse sets meeting cycles -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankOrder
open Finset UnitLoads
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {A B H : Finset V} {r : ℕ}

/-- A sparse first set can be followed by an arbitrary second set.
In particular, greedily packing short cycles cannot stop while their
union has size at most one part in 144 of the complement. -/
theorem short_after_more [Nonempty V] (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (part : A ∪ B = univ) (dis : Disjoint A B)
    (few : 165 * arcs D B ≤ Fintype.card V ^ 2 ∨ 21 * arcs D B ≤ B.card ^ 2)
    (small : 144 * H.card ≤ A.card) : ¬ IsQFree (fun i j : ↥(A \ H) => D i j) 154 := by
  intro free
  obtain ⟨T, sub, ne, high⟩ := core_after_sparse hf deg size part dis few
  have live : (T \ H).Nonempty := by
    obtain ⟨i, hi⟩ := ne
    have cap : (outN D i ∩ T).card ≤ T.card := card_le_card inter_subset_right
    have u := high i hi
    exact sdiff_nonempty.mpr fun s => by have := card_le_card s; omega
  have inc : T \ H ⊆ A \ H := sdiff_subset_sdiff sub (by exact le_rfl)
  obtain ⟨i, hi, low⟩ := peel_of_girth (q := 144) free (by decide) _ inc live
  change (outN D i ∩ (T \ H)).card ≤ (A \ H).card / 144 at low
  have cap : (A \ H).card ≤ A.card := card_le_card sdiff_subset
  have u := high i (mem_sdiff.mp hi).1
  have v : (outN D i ∩ T).card ≤ (outN D i ∩ (T \ H)).card + H.card := by
    have eq : outN D i ∩ (T \ H) = (outN D i ∩ T) \ H := by ext; simp [and_assoc]
    rw [eq]
    have e := card_inter_add_card_sdiff (outN D i ∩ T) H
    have g : ((outN D i ∩ T) ∩ H).card ≤ H.card := card_le_card inter_subset_right
    omega
  omega

end
end LeanCH.DirectCapstone.RankOrder

namespace LeanCH.DirectCapstone
open Finset RankOrder

theorem literal_CH3_of_rank_cost {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {A B : Finset (Fin n)} (part : A ∪ B = univ) (dis : Disjoint A B)
    {c h : Fin n → ℕ} (peel : Peel (chAdj G n) A c) (pay : Cost (chAdj G n) A c h)
    (cheap : 12 * A.card * B.card + 36 * (arcs (chAdj G n) B + ∑ i ∈ A, h i) <
      4 * A.card * A.card + 12 * B.card * B.card + 8 * A.card) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  exact cheap.not_ge (partition_bound hf deg sz part dis peel pay)

theorem literal_CH3_of_sparse_feedback {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {A B : Finset (Fin n)} (part : A ∪ B = univ) (dis : Disjoint A B)
    (peel : Peel (chAdj G n) A (fun _ => 0))
    (few : 12 * arcs (chAdj G n) B ≤ B.card ^ 2 ∨ 84 * arcs (chAdj G n) B ≤ n ^ 2) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  obtain ⟨h, g⟩ := after_feedback hf deg sz part dis peel
  rw [Fintype.card_fin] at g
  exact few.elim h.not_ge g.not_ge

theorem literal_CH3_of_sparse_short_hits {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {A B : Finset (Fin n)} (part : A ∪ B = univ) (dis : Disjoint A B)
    (few : 165 * arcs (chAdj G n) B ≤ n ^ 2 ∨ 21 * arcs (chAdj G n) B ≤ B.card ^ 2)
    (hit : IsQFree (fun i j : A => chAdj G n i j) 82) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  exact short_after_sparse hf deg sz part dis (by simpa only [Fintype.card_fin] using few) hit

theorem literal_CH3_of_independent_short_hits {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {A B : Finset (Fin n)} (part : A ∪ B = univ) (dis : Disjoint A B)
    (empty : arcs (chAdj G n) B = 0)
    (hit : IsQFree (fun i j : A => chAdj G n i j) 46) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  exact short_after_independent hf deg sz part dis empty hit

theorem literal_CH3_of_sparse_hits_extra {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {A B : Finset (Fin n)} (part : A ∪ B = univ) (dis : Disjoint A B)
    (few : 165 * arcs (chAdj G n) B ≤ n ^ 2 ∨ 21 * arcs (chAdj G n) B ≤ B.card ^ 2)
    {H : Finset (Fin n)} (small : 144 * H.card ≤ A.card)
    (hit : IsQFree (fun i j : ↥(A \ H) => chAdj G n i j) 154) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  exact short_after_more hf deg sz part dis (by simpa only [Fintype.card_fin] using few) small hit

end LeanCH.DirectCapstone
