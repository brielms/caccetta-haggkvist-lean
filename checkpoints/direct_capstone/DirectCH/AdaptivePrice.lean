import checkpoints.direct_capstone.DirectCH.AdaptiveFrame

/-! # Increasing the price of the middle of a path

For a subset of successors the spare capacity in the path estimate
controls their weighted degree excess. The two-price inequality can
therefore use a different intermediate price at each vertex.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Adaptive
open Finset Cost
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w h p z : V → ℝ} {i j : V} {T : Finset V}

def stepSize : ℝ := 1 / 16
lemma step_pos : 0 < stepSize := by norm_num [stepSize]

def raised (w m : V → ℝ) (i : V) := w i * (c + stepSize * m i)

lemma linked_targets (D : V → V → Prop) [DecidableRel D] {S : Finset V}
    (sub : S ⊆ outN D i) :
    targets D (linked D) i S = reached D i S := by
  ext k
  rw [mem_targets, reach_mem]
  constructor
  · exact fun e => ⟨linked_subset D e.1, e.2⟩
  rintro ⟨g, x, hx, xk⟩
  exact ⟨mem_filter.mpr ⟨mem_univ _, Or.inl (mem_second.mpr
    ⟨g, x, mem_arrows.mpr (mem_outN.mp (sub hx)), xk⟩)⟩, x, hx, xk⟩

lemma linked_corners (hf : IsQFree D 3) :
    Corners D (arrows D) (linked D) (linked D) := by
  intro i j k l ij kl jk li
  obtain ⟨g, h⟩ := arc_corners hf i j k l ij kl jk li
  exact ⟨mem_filter.mpr ⟨mem_univ _, Or.inl (mem_second.mpr ⟨g, l, kl, li⟩)⟩,
    mem_filter.mpr ⟨mem_univ _, Or.inl (mem_second.mpr ⟨h, k, mem_arrows.mpr jk, mem_arrows.mp kl⟩)⟩⟩

namespace Frame
variable (P : Frame D w h)
include P

lemma spare (st : T ⊆ outN D i) :
    (∑ j ∈ T, w j * theta D w j) ≤ factor * (∑ j ∈ T, w j) *
      ((∑ k ∈ reached D i T, w k) + (exitsAt D w i - 1) - c * (∑ j ∈ T, w j)) := by
  let f := (∑ j ∈ T, w j) - (exitsAt D w i - 1) - ∑ k ∈ reached D i T, w k
  let x := fun j => exitsAt D w j - 1
  have nn (j) (_ : j ∈ T) : 0 ≤ x j := sub_nonneg.mpr (P.floor j)
  have floor (j) (hj : j ∈ T) : f + x j ≤ ∑ k ∈ outN D j ∩ T, w k := by
    unfold f x exitsAt
    linarith only [leave_mass P.free P.wn st hj]
  have bound := subset_surplus P.free T (fun j _ => P.pos j) nn floor
  have eq : beta * (∑ j ∈ T, w j) - f =
      (∑ k ∈ reached D i T, w k) + (exitsAt D w i - 1) - c * ∑ j ∈ T, w j := by
    unfold f c
    ring
  rw [eq] at bound
  exact bound

lemma cover {m : V → ℝ} (cap : ∀ j, m j ≤ theta D w j) (st : T ⊆ outN D i) :
    (∑ j ∈ T, raised w m j) ≤ (∑ j ∈ reached D i T, w j) + (exitsAt D w i - 1) := by
  rcases T.eq_empty_or_nonempty with rfl | ne
  · simpa [reached] using sub_nonneg.mpr (P.floor i)
  let s := (∑ k ∈ reached D i T, w k) + (exitsAt D w i - 1) - c * ∑ j ∈ T, w j
  have up : (∑ j ∈ T, w j * theta D w j) ≤ factor * (∑ j ∈ T, w j) * s := P.spare st
  have sn : 0 ≤ s := nonneg_of_mul_nonneg_right
    ((sum_nonneg (fun j _ => mul_nonneg (P.wn j) (P.theta_pos j))).trans up)
      (mul_pos factor_pos (sum_pos (fun j _ => P.pos j) ne))
  have mu : stepSize * (factor * (∑ j ∈ T, w j)) ≤ 1 := by
    have le := sum_le_sum_of_subset_of_nonneg (f := w) st (fun j _ _ => P.wn j)
    have lim := P.exit_bound i
    unfold exitsAt at lim
    unfold stepSize factor c beta
    linarith only [le, lim]
  have lt : (∑ j ∈ T, w j * m j) ≤ factor * (∑ j ∈ T, w j) * s :=
    (sum_le_sum (s := T) (fun j _ => mul_le_mul_of_nonneg_left (cap j) (P.wn j))).trans up
  have small := mul_le_mul_of_nonneg_left lt step_pos.le
  rw [← mul_assoc stepSize] at small
  have spent := small.trans ((mul_le_mul_of_nonneg_right mu sn).trans_eq (one_mul _))
  have eq : (∑ j ∈ T, raised w m j) =
      (∑ j ∈ T, w j) * c + stepSize * ∑ j ∈ T, w j * m j := by
    rw [sum_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by unfold raised; ring
  unfold s at spent
  linarith only [spent, eq]

theorem priced {m : V → ℝ} (nn : ∀ j, 0 ≤ m j) (cap : ∀ j, m j ≤ theta D w j) :
    2 * crossMass w (raised w m) (arrows D) ≤
      pairMass w (linked D) + pairMass (raised w m) (linked D) +
        2 * (pairMass w (arrows D) - ∑ i, w i) := by
  let b := fun i => exitsAt D w i - 1
  have cost : budget w b = pairMass w (arrows D) - ∑ i, w i := by
    rw [arc_rows, budget]
    simp only [b, exitsAt, mul_sub, mul_one, sum_sub_distrib]
  rw [← cost]
  refine (linked_corners P.free).two_prices (linked_sym D) P.wn
    (fun j => mul_nonneg (P.wn j) (add_nonneg c_pos.le (mul_nonneg step_pos.le (nn j)))) ?_
  intro i T st
  have sub : T ⊆ outN D i := fun k hk => mem_outN.mpr (mem_arrows.mp (row_mem.mp (st hk)))
  rw [linked_targets D sub]
  exact P.cover cap sub

end Frame

end
end LeanCH.DirectCapstone.PathPrune.Adaptive
