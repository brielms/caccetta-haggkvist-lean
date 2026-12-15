import checkpoints.direct_capstone.DirectCH.RimGrowth

/-! # Literal cycle bounds from fractional covers and disjoint rims -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel.Graded
open Finset
open scoped Classical
noncomputable section

open PathPrune

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {r k b d s p : ℕ} {S H : Finset V}

def HitsFractionally (D : V → V → Prop) [DecidableRel D] (y : V → ℝ) : Prop :=
  ∀ T, HasRim D T → 1 ≤ ∑ i ∈ T, y i

omit [DecidableEq V] in
private lemma load {y : V → ℝ} (ny : ∀ i, 0 ≤ y i) (hit : HitsFractionally D y)
    {F : Finset (Finset V)} (inside : Inside D S F) : (F.card : ℝ) ≤ ∑ i ∈ S, y i := by
  classical
  have h : (F.card : ℝ) ≤ ∑ T ∈ F, ∑ i ∈ id T, y i := by
    simpa using sum_le_sum (s := F) (fun T hT => hit T (inside.1 T hT).1)
  rw [← sum_biUnion inside.2] at h
  refine h.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => ny i))
  intro i hi
  obtain ⟨T,hT,inT⟩ := mem_biUnion.mp hi
  exact (inside.1 T hT).2 inT

/-- On every cut, the fractional mass meeting the rims inside it
pays its exact shortage after multiplication by 2 b. -/
theorem fractional [Nonempty V] (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (colors : Fintype.card V * k < 2 ^ b)
    {y : V → ℝ} (ny : ∀ i, 0 ≤ y i) (hit : HitsFractionally D y) (few : (∑ i, y i) < k) :
    (Fintype.card V : ℝ) < (2 * (b : ℝ) * ∑ i, y i) ^ 2 := by
  have no : ¬ Packed D k := by
    rintro ⟨F,big,ok,dis⟩
    have inn : Inside D univ F := ⟨fun U a => ⟨ok U a,subset_univ _⟩,dis⟩
    exact few.not_ge ((Nat.cast_le.mpr big).trans (load ny hit inn))
  by_contra! small
  let z i := 2 * (b : ℝ) * y i
  have nz (i) : 0 ≤ z i := mul_nonneg (by positivity) (ny i)
  rw [mul_sum] at small
  apply defeat hf deg size nz small
  intro i T sub _
  by_cases bad : (outN D i).card + (reached D i T).card < r + T.card
  · obtain ⟨F,inside,le⟩ := convert hf deg no colors sub bad
    have bnd : (r : ℝ) + T.card ≤ (outN D i).card + ((reached D i T).card : ℝ) +
        2 * b * (F.card : ℝ) := by exact_mod_cast le
    unfold z
    rw [← mul_sum]
    exact bnd.trans (add_le_add_right (mul_le_mul_of_nonneg_left (load ny hit inside)
      (by positivity)) _)
  have le : (r : ℝ) + T.card ≤ (outN D i).card + ((reached D i T).card : ℝ) := by
    exact_mod_cast le_of_not_gt bad
  exact le.trans (le_add_of_nonneg_right (sum_nonneg fun j _ => nz j))

end
end LeanCH.DirectCapstone.Wheel.Graded

namespace LeanCH.DirectCapstone
open Finset Wheel.Graded

/-- A discount schedule using the measured shortfall of each cut. -/
theorem literal_CH3_of_fractional_shortfalls {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {x : Fin n → ℝ} (nx : ∀ i, 0 ≤ x i) (cap : ∀ i, x i ≤ 1)
    (fit : CoversCuts (chAdj G n) r x)
    (small : (∑ i, x i) ^ 2 ≤ n + ∑ i, x i) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have le := threshold hf deg (by simpa using size) nx cap fit
  rw [Fintype.card_fin] at le
  exact le.not_ge small

theorem literal_CH3_of_fractional_rim_hits {G : CH.Digraph} {n r k b : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (colors : n * k < 2 ^ b) {y : Fin n → ℝ} (ny : ∀ i, 0 ≤ y i)
    (hit : HitsFractionally (chAdj G n) y) (few : (∑ i, y i) < k)
    (small : (2 * (b : ℝ) * ∑ i, y i) ^ 2 ≤ n) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have le := fractional hf deg (by simpa using size) (k := k) (b := b)
    (by simpa using colors) ny hit few
  rw [Fintype.card_fin] at le
  exact le.not_ge small

theorem literal_CH3_of_rim_packing_bound {G : CH.Digraph} {n r k b : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (hk : 0 < k) (hb : 16 ≤ b) (colors : n * k < 2 ^ b)
    (large : (240 * (k * b) ^ 2) ^ 2 ≤ n)
    (few : ¬ Wheel.Packed (chAdj G n) k) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  exact few (Wheel.Graded.many hf deg (by simpa using size) hk hb (by simpa using colors)
    (by simpa using large))

end LeanCH.DirectCapstone
