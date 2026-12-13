import checkpoints.direct_capstone.DirectCH.ProductCone
import checkpoints.direct_capstone.DirectCH.TangentPrime

/-! # Reduction of the row product test to strongly connected prime graphs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowProduct
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

open TiedNeighborhoods
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {S : Finset V} {x : V → ℝ}

theorem child (C : Core D S) (nn : ∀ i, 0 ≤ x i)
    (some : ∃ i, 0 < x i) (miss : ∃ i, x i = 0) :
    ∃ i, 0 < x i ∧ (game D 0 *ᵥ x) i ≤ 0 ∧ (game D 1 *ᵥ x) i ≤ 0 := by
  classical
  obtain ⟨j, hj⟩ := some
  let _ : Nonempty (active x) := ⟨⟨j, mem_active.mpr hj⟩⟩
  obtain ⟨i, hi⟩ := miss
  have sm : (active x).card < Fintype.card V :=
    card_lt_univ_of_notMem (show i ∉ active x by simp [hi])
  by_contra! bad
  apply C.least _ sm
  refine ⟨active x, inferInstance, inferInstance, inferInstance, Fintype.card_coe _,
    onSupport D x, inferInstance, isQFree_subtype C.free (fun i => i ∈ active x),
    univ.filter (fun k : active x => 0 < (game D 0 *ᵥ x) k.val),
    fun k => x k.val, fun k => mem_active.mp k.property, fun k => ?_⟩
  rw [pick_load, Tangent.on_active _ _ nn]
  simp only [mem_filter, mem_univ, true_and]
  split
  · assumption
  next h => exact bad k (mem_active.mp k.property) (le_of_not_gt h)

theorem prime (C : Core D S) : Prime D := by
  intro B many small a ha out inc
  obtain ⟨w, pos, high⟩ := C.live
  obtain ⟨p, z, pn, zn, pp, zp, pm, zm, ext, inside⟩ :=
    Tangent.collapse C.free pos B many small a ha out inc
  obtain ⟨i, pi, h, f⟩ := child C pn ⟨a, (pp a).mpr ha⟩ pm
  obtain ⟨j, zj, u, v⟩ := child C zn ⟨a, (zp a).mpr (.inl rfl)⟩ zm
  rcases (zp j).mp zj with e | off
  · subst j
    have win := high i
    rw [pick_load] at win
    split at win
    · linarith only [inside 0 i ((pp i).mp pi), win, h, u]
    linarith only [inside 1 i ((pp i).mp pi), win, f, v]
  have win := high j
  rw [pick_load, ← ext _ j off] at win
  split at win
  · exact win.not_ge u
  exact win.not_ge v

theorem strong (C : Core D S) : StronglyConnected D := by
  classical
  intro i j
  by_contra miss
  obtain ⟨w, pos, high⟩ := C.live
  let reach (k : V) := ∃ n, hasWalk D n i k
  let z (k) := if reach k then w k else 0
  have low (k) : z k ≤ w k := by unfold z; split; exact le_rfl; exact (pos k).le
  obtain ⟨k, nz, h, f⟩ := child C (x := z)
    (fun k => by unfold z; split; exact (pos k).le; exact le_rfl)
    ⟨i, by rw [show z i = w i from ite_eq_left (show reach i from ⟨0, rfl⟩)]; exact pos i⟩
    ⟨j, ite_eq_right miss⟩
  have along : reach k := by by_contra no; simp [z, no] at nz
  have out : (∑ a ∈ outN D k, z a) = ∑ a ∈ outN D k, w a := by
    refine sum_congr rfl fun a ha => ite_eq_left ?_
    obtain ⟨b, path⟩ := along
    exact ⟨b + 1, hasWalk_append path (show hasWalk D 1 k a from ⟨a, mem_outN.mp ha, rfl⟩)⟩
  have lost := sum_le_sum_of_subset_of_nonneg (subset_univ (inN D k))
    (f := fun a => w a - z a) (fun a _ _ => sub_nonneg.mpr (low a))
  rw [sum_sub_distrib, sum_sub_distrib] at lost
  have mass := sum_le_sum (s := univ) fun a _ => low a
  have win := high k
  rw [pick_load] at win
  rw [Skew.load, out, show z k = w k from ite_eq_left along] at h f
  split at win <;> rw [Skew.load] at win
  · linarith only [win, h, mass]
  linarith only [win, f, lost]

end
end LeanCH.DirectCapstone.RowProduct
