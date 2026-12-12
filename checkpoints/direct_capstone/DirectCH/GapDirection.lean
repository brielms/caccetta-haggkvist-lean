import checkpoints.direct_capstone.DirectCH.GapMinimum

/-! # Price variation on rows attaining the minimum

An increase on rows at the floor is sufficient. Every positive row
strictly above the floor stays there under small changes, and the
direction is zero outside the positive support.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Cost
open Finset Filter Topology
noncomputable section

variable {V : Type*} [Fintype V] {D : V → V → Prop} [DecidableRel D]
    {w z u p : V → ℝ} {X : Finset (V × V)} {r a : ℝ}

private lemma vary (f : Feasible D r w)
    (same : ∀ i, w i = 0 → z i = 0)
    (rise : ∀ i, 0 < w i → (∑ j ∈ outN D i, w j) = r → 0 ≤ ∑ j ∈ outN D i, z j) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Feasible D r (fun i => w i + t * z i) := by
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 < w i → 0 < w i + t * z i := by
    refine eventually_all.mpr fun i => ?_
    by_cases ip : 0 < w i
    · have c : Continuous (fun t : ℝ => w i + t * z i) := by fun_prop
      have h := c.continuousWithinAt (x := 0) (s := Set.Ioi (0 : ℝ)) |>.eventually
        (Ioi_mem_nhds (show 0 < w i + 0 * z i by simpa using ip))
      exact h.mono fun _ ht _ => ht
    exact Eventually.of_forall fun _ a => (ip a).elim
  have lower : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 < w i →
      r ≤ (∑ j ∈ outN D i, w j) + t * ∑ j ∈ outN D i, z j := by
    refine eventually_all.mpr fun i => ?_
    by_cases ip : 0 < w i
    · rcases (f.2.2 i ip).eq_or_lt with eq | lt
      · filter_upwards [self_mem_nhdsWithin] with t ht _
        exact eq.le.trans (le_add_of_nonneg_right (mul_nonneg
          (show 0 < t from ht).le (rise i ip eq.symm)))
      have c : Continuous (fun t : ℝ => (∑ j ∈ outN D i, w j) + t * ∑ j ∈ outN D i, z j) :=
        by fun_prop
      have h := c.continuousWithinAt (x := 0) (s := Set.Ioi (0 : ℝ)) |>.eventually
        (Ioi_mem_nhds (show r < (∑ j ∈ outN D i, w j) + 0 * ∑ j ∈ outN D i, z j
          by simpa using lt))
      exact h.mono fun _ ht _ => le_of_lt ht
    exact Eventually.of_forall fun _ a => (ip a).elim
  filter_upwards [pos, lower] with t hp hl
  obtain ⟨j, jp⟩ := f.2.1
  have zero (i) (hi : ¬0 < w i) : w i + t * z i = 0 := by
    have e := le_antisymm (le_of_not_gt hi) (f.1 i)
    rw [same i e, e, mul_zero, add_zero]
  refine ⟨fun i => ?_, ⟨j, hp j jp⟩, fun i hi => ?_⟩
  · by_cases ip : 0 < w i
    · exact (hp i ip).le
    exact (zero i ip).ge
  · rw [sum_add_distrib, ← mul_sum]
    exact hl i (Classical.byContradiction fun h => hi.ne (zero i h).symm)

omit [Fintype V] in
private lemma expansion (sym : ∀ i j, (i, j) ∈ X → (j, i) ∈ X)
    (w z : V → ℝ) (t : ℝ) :
    pairMass (fun i => w i + t * z i) X =
      pairMass w X + t * (2 * crossMass z w X + t * pairMass z X) := by
  have flip : crossMass w z X = crossMass z w X := by
    refine sum_bij (fun e _ => e.swap) (fun e he => sym _ _ he)
      (fun _ _ _ _ eq => Prod.swap_injective eq) ?_ (fun e _ => mul_comm _ _)
    exact fun e he => ⟨e.swap, sym _ _ he, Prod.swap_swap e⟩
  rw [show 2 * crossMass z w X = crossMass w z X + crossMass z w X by rw [flip, two_mul]]
  unfold pairMass crossMass
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by ring

theorem optimal_direction (sym : ∀ i j, (i, j) ∈ X → (j, i) ∈ X)
    (f : Feasible D r w) (best : ∀ u, Feasible D r u → pairMass w X ≤ pairMass u X)
    (same : ∀ i, w i = 0 → z i = 0)
    (rise : ∀ i, 0 < w i → (∑ j ∈ outN D i, w j) = r → 0 ≤ ∑ j ∈ outN D i, z j) :
    0 ≤ crossMass z w X := by
  by_contra! neg
  have c : Continuous (fun t : ℝ => 2 * crossMass z w X + t * pairMass z X) := by fun_prop
  have h := c.continuousWithinAt (x := 0) (s := Set.Ioi (0 : ℝ)) |>.eventually
    (Iio_mem_nhds (show 2 * crossMass z w X + 0 * pairMass z X < 0 by linarith only [neg]))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hpos, hf⟩ := (h.and (pos.and (vary f same rise))).exists
  have ineq := best _ hf
  rw [expansion sym] at ineq
  exact (not_lt_of_ge ineq) (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg
    (show 0 < t from hpos) ht))

end
end LeanCH.DirectCapstone.PathPrune.Cost
