import checkpoints.direct_capstone.DirectCH.RowSplit

/-! # Excluding all pivots and exactness on the full block -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowSplit
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {U S B : Finset V} {i : V} {h x : V → ℝ} {k : ℕ}

open TiedNeighborhoods

/-- A pivot once excluded stays excluded after the set of
candidate shifted rows shrinks. -/
theorem Lift.enlarge (L : Lift D U i h k x) (sub : U ⊆ S) :
    Lift D S i h k x := by
  classical
  have grow {z} (C : Cone D U i h z) : Cone D S i h z :=
    ⟨C.nn, C.level, C.pivot, C.cap, fun j miss => C.fixed j fun hj => miss (sub hj)⟩
  refine ⟨grow L.toCone, L.hot, fun T inc small => ?_⟩
  let A := T ∩ U.erase i
  obtain ⟨y, eq, ok⟩ := L.split A inter_subset_right
    ((card_le_card inter_subset_left).trans small)
  let g W := if W ∈ A.powerset then y W else 0
  refine ⟨g, ?_, fun W _ => ?_⟩
  · rw [← eq, ← sum_subset (powerset_mono.mpr (show A ⊆ T from inter_subset_left))
      (f := g) (fun W _ hn => ite_eq_right hn)]
    exact sum_congr rfl fun W hW => ite_eq_left hW
  by_cases hw : W ∈ A.powerset
  · have c := (ok W hw).1
    rw [show g W = y W from ite_eq_left hw]
    refine ⟨grow c, fun j hj => ?_⟩
    by_cases ju : j ∈ U
    · have ji : j ≠ i := (mem_erase.mp (inc hj)).1
      exact (ok W hw).2 j (mem_inter.mpr ⟨hj, mem_erase.mpr ⟨ji, ju⟩⟩)
    have jw : j ∉ W := fun a => ju (mem_erase.mp
      (mem_inter.mp ((mem_powerset.mp hw) a)).2).2
    rw [ite_eq_right jw]
    exact c.fixed j ju
  rw [show g W = 0 from ite_eq_right hw]
  constructor
  · constructor <;> simp
  intro j _
  simp

/-- On the full remaining block, positive rates produce an actual
violating choice on the support of one summand. -/
theorem Lift.failure (L : Lift D U i h k x) (free : IsQFree D 3)
    (ph : ∀ j, 0 < h j) (full : (U.erase i).card ≤ k) :
    ∃ m ≤ Fintype.card V, RowChoice.Fails m := by
  classical
  obtain ⟨y, eq, ok⟩ := L.split (U.erase i) (Subset.refl _) full
  have hot := L.hot
  rw [← eq, Matrix.mulVec_sum, Finset.sum_apply] at hot
  have ex : ∃ W ∈ (U.erase i).powerset, 0 < (game D 0 *ᵥ y W) i := by
    by_contra! bad
    exact hot.not_ge (sum_nonpos bad)
  obtain ⟨W, hw, pos⟩ := ex
  obtain ⟨c, br⟩ := ok W hw
  have gain (j : V) : 0 < (game D 0 *ᵥ y W) j ∨ 0 < (game D 1 *ᵥ y W) j := by
    by_cases ji : j = i
    · exact .inl (ji.symm ▸ pos)
    have p := mul_pos (ph j) pos
    by_cases ju : j ∈ U
    · have e := br j (mem_erase.mpr ⟨ji, ju⟩)
      split at e
      · exact .inl (p.trans_eq e.1.symm)
      exact .inr (p.trans_eq e.symm)
    exact .inr (p.trans_eq (c.fixed j ju).symm)
  have some : ∃ j, 0 < y W j := by
    by_contra! bad
    have zero : y W = 0 := funext fun j => (bad j).antisymm (c.nn j)
    simp [zero] at pos
  obtain ⟨j, hj⟩ := some
  let _ : Nonempty (active (y W)) := ⟨⟨j, mem_active.mpr hj⟩⟩
  refine ⟨_, card_le_univ (active (y W)), active (y W), inferInstance,
    inferInstance, inferInstance, Fintype.card_coe _, onSupport D (y W),
    inferInstance, isQFree_subtype free (fun a => a ∈ active (y W)),
    univ.filter (fun a : active (y W) => 0 < (game D 0 *ᵥ y W) a.val),
    fun a => y W a.val, fun a => mem_active.mp a.property, fun a => ?_⟩
  rw [pick_load, Tangent.on_active _ _ c.nn]
  simp only [mem_filter, mem_univ, true_and]
  split
  · assumption
  next miss => exact (gain a).resolve_left miss

end
end LeanCH.DirectCapstone.RowSplit
