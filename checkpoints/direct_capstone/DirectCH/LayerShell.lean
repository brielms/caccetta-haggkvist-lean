import checkpoints.direct_capstone.DirectCH.LayerStrong

/-! # Cycles in the first two outgoing layers of a group -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankOrder
open Finset UnitLoads
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {A Y : Finset V} {r p : ℕ}

/-- The positive one- and two-step images, excluding the starting group. -/
def shell (D : V → V → Prop) [DecidableRel D] (Y : Finset V) :=
  (Y.biUnion (outN D) ∪ (Y.biUnion (outN D)).biUnion (outN D)) \ Y

/-- A group too sparse to pay the threshold count. -/
def SparseGroup (D : V → V → Prop) [DecidableRel D] (Y : Finset V) :=
  arcs D Y < Y.card ∨ (2 ≤ Y.card ∧ Entered D Y ∧ 2 * arcs D Y < 3 * Y.card)

lemma in_shell {y x : V} (hy : y ∈ Y) (e : D y x) (off : x ∉ Y) :
    x ∈ shell D Y ∧ outN D x ⊆ shell D Y ∪ Y := by
  have a : x ∈ Y.biUnion (outN D) := mem_biUnion.mpr ⟨y, hy, mem_outN.mpr e⟩
  refine ⟨mem_sdiff.mpr ⟨mem_union_left _ a, off⟩, ?_⟩
  intro z hz
  by_cases h : z ∈ Y
  · exact mem_union_right _ h
  exact mem_union_left _ (mem_sdiff.mpr
    ⟨mem_union_right _ (mem_biUnion.mpr ⟨x, a, hz⟩), h⟩)

lemma shell_fee (peel : Peel D (shell D Y) (fun _ => 0)) :
    Fees D (shell D Y) Y (fun _ => 0) := by
  intro p hp _ live
  obtain ⟨x, hx, sink⟩ := peel _ (filter_subset _ _) live
  obtain ⟨a, high⟩ := mem_filter.mp hx
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (inN D x ∩ Y).card from hp.trans high)
  have sub := (in_shell (mem_inter.mp hy).2 (mem_inN.mp (mem_inter.mp hy).1)
    (mem_sdiff.mp a).2).2
  refine ⟨x, hx, ?_⟩
  rwa [toll, sdiff_eq_empty_iff_subset.mpr sub, card_empty, add_zero]

lemma shell_lost (D : V → V → Prop) [DecidableRel D] (Y : Finset V) :
    lost D (shell D Y) Y = arcs D Y := by
  refine sum_congr rfl fun y hy => congrArg Finset.card ?_
  ext i
  constructor
  · intro hi
    obtain ⟨a, b⟩ := mem_sdiff.mp hi
    exact mem_inter.mpr ⟨a, Classical.byContradiction fun off => b (in_shell hy (mem_outN.mp a) off).1⟩
  intro hi
  obtain ⟨a,b⟩ := mem_inter.mp hi
  exact mem_sdiff.mpr ⟨a, fun h => (mem_sdiff.mp h).2 b⟩

theorem shell_cycle [Nonempty V] (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (sparse : SparseGroup D Y) :
    ¬ Peel D (shell D Y) (fun _ => 0) := by
  intro peel
  have fee := shell_fee peel
  have dis : Disjoint (shell D Y) Y := sdiff_disjoint
  rcases sparse with low | ⟨two, ent, low⟩
  · have h := acyclic_budget hf deg size dis peel fee
    rw [shell_lost, sum_const_zero, add_zero] at h
    exact low.not_ge h
  have h := strong_budget hf deg size dis peel fee two ent
  rw [shell_lost, sum_const_zero, add_zero] at h
  exact low.not_ge h

/-- For a terminal group in a feedback vertex set, a complete incoming
join excludes the rest of that set from both outgoing layers. -/
theorem terminal_shell (hf : IsQFree D 3) {B : Finset V}
    (join : ∀ z ∈ B \ Y, ∀ y ∈ Y, D z y) : shell D Y ⊆ univ \ B := by
  intro z hz
  obtain ⟨h, off⟩ := mem_sdiff.mp hz
  refine mem_sdiff.mpr ⟨mem_univ _, fun zb => ?_⟩
  have edge := join z (mem_sdiff.mpr ⟨zb, off⟩)
  rcases mem_union.mp h with a | a
  · obtain ⟨y, hy, yz⟩ := mem_biUnion.mp a
    exact isQFree_asym (by decide) hf (edge y hy) (mem_outN.mp yz)
  obtain ⟨x, hx, xz⟩ := mem_biUnion.mp a
  obtain ⟨y, hy, yx⟩ := mem_biUnion.mp hx
  exact isQFree_no_tri le_rfl hf (edge y hy) (mem_outN.mp yx) (mem_outN.mp xz)

end
end LeanCH.DirectCapstone.RankOrder
