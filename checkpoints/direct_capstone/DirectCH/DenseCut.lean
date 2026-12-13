import checkpoints.direct_capstone.DirectCH.DenseEnergy

/-! # Charging a dense side to internal degrees on the other side -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankOrder
open Finset UnitLoads
noncomputable section

open SeymourCuts
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {B : Finset V} {w : V → ℝ}

open PathPrune
variable {t : V → ℝ} {l c : ℝ}

/-- Each center in B pays for one small internal degree in its successors
outside B. Its incoming mass from outside B and excess outdegree are free. -/
def OutsideCost (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (B : Finset V) (l : ℝ) (t : V → ℝ) : Prop :=
  ∀ i ∈ B, (outN D i \ B).Nonempty → ∃ j ∈ outN D i \ B,
    (∑ k ∈ outN D j ∩ (outN D i \ B), w k) + l ≤
      t i + (∑ k ∈ inN D i \ B, w k) + ∑ k ∈ outN D i, w k

lemma select_three (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i) :
    Selection D w B 3 := by
  intro S _ ne
  obtain ⟨x, hx, le⟩ := weighted_choice hf nn ne
  exact ⟨x, hx, by linarith only [le]⟩

lemma select_one (peel : Peel D B (fun _ => 0)) : Selection D w B 1 := by
  intro S sub ne
  obtain ⟨i, hi, lo⟩ := peel S sub ne
  have eq : S ∩ outN D i = ∅ := by
    rw [inter_comm, ← card_eq_zero]
    exact Nat.eq_zero_of_le_zero lo
  exact ⟨i, hi, by simp [exitsIn, eq]⟩

lemma outside_row (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i)
    (nt : ∀ i ∈ B, 0 ≤ t i + ∑ k ∈ inN D i \ B, w k)
    (deg : ∀ i, l ≤ ∑ j ∈ outN D i, w j)
    (fee : OutsideCost D w B l t) (i : V) (hi : i ∈ B) :
    (∑ i ∈ B, w i) + 2 * l - (∑ i, w i) ≤ gapsIn D w B i + 2 * exitsIn D w B i + t i := by
  have eq : (∑ j ∈ inN D i ∩ B, w j) + exitsIn D w B i + gapsIn D w B i + w i =
      ∑ j ∈ B, w j := by
    have e := SeymourCuts.mass hf (fun x => if x ∈ B then w x else 0) i
    simp only [← sum_filter, filter_mem_eq_inter, univ_inter, hi, ↓reduceIte] at e
    rwa [exitsIn, gapsIn, inter_comm B (outN D i), inter_comm B (holes D i)]
  have all := SeymourCuts.mass hf w i
  have inc := sum_inter_add_sum_sdiff (inN D i) B w
  have out := sum_inter_add_sum_sdiff (outN D i) B w
  rw [inter_comm (outN D i)] at out
  unfold exitsIn at eq ⊢
  rcases (outN D i \ B).eq_empty_or_nonempty with z | ne
  · rw [z, sum_empty] at out
    linarith only [out, all, inc, eq, deg i, nt i hi,
      sum_nonneg (s := holes D i) (fun j _ => nn j)]
  obtain ⟨j, hj, low⟩ := fee i hi ne
  have step := leave_mass hf nn (i := i) sdiff_subset hj
  have sub : reached D i (outN D i \ B) ⊆ holes D i := by
    intro k hk
    obtain ⟨u, v, a⟩ := mem_gaps.mp (reach_mem.mp hk).1
    exact mem_filter.mpr ⟨mem_univ _, u.symm, v, a⟩
  have le := sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => nn k)
  linarith only [step, le, low, deg j, out, all, inc, eq]

theorem dense_bound (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i) (nt : ∀ i, 0 ≤ t i)
    (deg : ∀ i, l ≤ ∑ j ∈ outN D i, w j) (ne : B.Nonempty)
    (nc : 0 ≤ c) (sel : Selection D w B c) (fee : OutsideCost D w B l t) :
    (max ((∑ i ∈ B, w i) + 2 * l - (∑ i, w i)) 0)^2 ≤
      2 * c * missing D w B + ∑ i ∈ B, (t i)^2 :=
  energy nn nt nc sel (outside_row hf nn (fun i _ =>
    add_nonneg (nt i) (sum_nonneg fun j _ => nn j)) deg fee) (.inl ne)

/-- A common tolerance can be subtracted from the threshold. It then
costs only the square of each individual excess. -/
theorem dense_excess (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i)
    (deg : ∀ i, l ≤ ∑ j ∈ outN D i, w j) (ne : B.Nonempty)
    (nc : 0 ≤ c) (sel : Selection D w B c) (m : V → ℝ)
    (low : ∀ i ∈ B, (outN D i \ B).Nonempty → ∃ j ∈ outN D i \ B,
      (∑ k ∈ outN D j ∩ (outN D i \ B), w k) ≤ m i)
    {s : ℝ} (ns : 0 ≤ s) :
    (max ((∑ i ∈ B, w i) + 2 * l - (∑ i, w i) - s) 0)^2 ≤
      2 * c * missing D w B + ∑ i ∈ B,
        (max (m i + l - (∑ k ∈ outN D i, w k) - (∑ k ∈ inN D i \ B, w k) - s) 0)^2 := by
  let t i := max (m i + l - (∑ k ∈ outN D i, w k) - (∑ k ∈ inN D i \ B, w k) - s) 0
  have nt (i) : 0 ≤ t i := le_max_right _ _
  have fee : OutsideCost D w B l (fun i => t i + s) := by
    intro i hi live
    obtain ⟨j, hj, le⟩ := low i hi live
    refine ⟨j, hj, ?_⟩
    have a : m i + l - (∑ k ∈ outN D i, w k) - (∑ k ∈ inN D i \ B, w k) - s ≤ t i :=
      le_max_left _ _
    linarith only [a, le]
  refine energy nn nt nc sel (fun i hi => ?_) (.inl ne)
  have z := outside_row hf nn (t := fun i => t i + s)
    (fun x _ => add_nonneg (add_nonneg (nt x) ns) (sum_nonneg fun j _ => nn j)) deg fee i hi
  linarith only [z]

end
end LeanCH.DirectCapstone.RankOrder
