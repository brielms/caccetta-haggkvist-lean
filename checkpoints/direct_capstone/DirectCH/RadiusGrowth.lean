import checkpoints.direct_capstone.DirectCH.RadiusLog
import checkpoints.direct_capstone.DirectCH.RadiusRates

/-! # Bounding the total weight lost on successive distance layers -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.ShortCycle
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q k : ℕ} {w : V → ℝ}
    {H L S T R : Finset V} {i j v : V} {δ : ℝ}

/-- Weight reached by positive walks of length at most k. -/
def volume (D : V → V → Prop) (w : V → ℝ) (i : V) (k : ℕ) : ℝ :=
  ∑ j ∈ outBall D k i, w j

omit [DecidableEq V] [DecidableRel D] in
lemma volume_zero (D : V → V → Prop) (w : V → ℝ) (i : V) : volume D w i 0 = 0 := by
  have e : outBall D 0 i = ∅ := by
    ext j
    simp [mem_ball]
  simp [volume, e]

omit [DecidableEq V] [DecidableRel D] in
lemma ball_inc (D : V → V → Prop) (i : V) (k : ℕ) :
    outBall D k i ⊆ outBall D (k + 1) i := by
  intro j hj
  obtain ⟨l, lp, le, path⟩ := mem_ball.mp hj
  exact mem_ball.mpr ⟨l, lp, by omega, path⟩

omit [DecidableEq V] [DecidableRel D] in
lemma volume_inc (pw : ∀ i, 0 < w i) (D : V → V → Prop) (i : V) (k : ℕ) :
    volume D w i k ≤ volume D w i (k + 1) := sum_le pw (ball_inc D i k)

omit [DecidableEq V] in
lemma first_inside (D : V → V → Prop) [DecidableRel D] (i : V) (k : ℕ) :
    outN D i ⊆ outBall D (k + 1) i := fun j hj =>
  mem_ball.mpr ⟨1, le_rfl, by omega, j, mem_outN.mp hj, rfl⟩

omit [DecidableEq V] in
lemma next_inside (h : i ∈ outBall D k v) : outN D i ⊆ outBall D (k + 1) v := by
  obtain ⟨l, lp, le, path⟩ := mem_ball.mp h
  intro j hj
  have last : hasWalk D 1 i j := ⟨j, mem_outN.mp hj, rfl⟩
  exact mem_ball.mpr ⟨l + 1, by omega, by omega, hasWalk_append path last⟩

variable (hf : IsQFree D q) (pw : ∀ i, 0 < w i) (deg : ∀ i, 1 ≤ ∑ j ∈ outN D i, w j)

include pw deg in
theorem prefix_floors (v : V) (k : ℕ) (dp : 0 < 1 - (volume D w v (k + 2) - volume D w v (k + 1))) :
    Floors D w (outBall D k v) (outBall D (k + 1) v \ outBall D k v)
      (1 - (volume D w v (k + 2) - volume D w v (k + 1))) := by
  have eq := union_sdiff_of_subset (ball_inc D v k)
  have le := volume_inc pw D v (k + 1)
  refine ⟨pw, dp, by linarith only [le], disjoint_sdiff_self_right, ?_, ?_, ?_⟩
  · rw [eq]
    have d : 1 ≤ ∑ j ∈ outBall D (k + 1) v, w j :=
      (deg v).trans (sum_le pw (first_inside D v k))
    by_contra! e
    norm_num [e] at d
  · intro i hi
    rw [eq, inter_eq_left.mpr (next_inside hi)]
    exact deg i
  intro i hi
  rw [eq]
  have a := next_inside (mem_sdiff.mp hi).1
  have s : outN D i ⊆ (outN D i ∩ outBall D (k + 1) v) ∪
      (outBall D (k + 2) v \ outBall D (k + 1) v) := by
    intro j hj
    by_cases t : j ∈ outBall D (k + 1) v
    · exact mem_union_left _ (mem_inter.mpr ⟨hj, t⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨a hj, t⟩)
  have b := (deg i).trans (sum_le pw s)
  rw [sum_union (disjoint_sdiff_self_right.mono_left inter_subset_right)] at b
  unfold volume
  linarith only [b, sum_sdiff (ball_inc D v (k + 1)) (f := w)]

include hf pw deg in
theorem layer_charge (qp : 0 < (q : ℝ)) (v : V) (k : ℕ)
    (side : volume D w v (k + 1) ≤ (q : ℝ) / 2) :
    1 - (volume D w v (k + 2) - volume D w v (k + 1)) ≤
      charge q (volume D w v (k + 1)) - charge q (volume D w v k) := by
  have inc := volume_inc pw D v k
  by_cases dp : 0 < 1 - (volume D w v (k + 2) - volume D w v (k + 1))
  · have F := prefix_floors pw deg v k dp
    have b1 := F.basic hf
    have b2 := F.two_rates hf
    have eq : (∑ i ∈ outBall D (k + 1) v \ outBall D k v, w i) =
        volume D w v (k + 1) - volume D w v k :=
      eq_sub_of_add_eq (sum_sdiff (ball_inc D v k))
    rw [eq] at b1 b2
    apply charge_step qp inc side
    · rw [mul_comm]
      apply (le_div_iff₀ dp).mp
      change (q : ℝ) + 1 ≤ 2 * volume D w v k + _ at b1
      linarith only [b1]
    · rw [mul_comm]
      apply (le_div_iff₀ dp).mp
      change (q : ℝ) ≤ 157 / 80 * volume D w v k + _ at b2
      linarith only [b2]
  exact (not_lt.mp dp).trans (charge_step qp inc side (by linarith only [inc]) (by linarith only [inc]))

include hf pw deg in
theorem prefix_charge (qp : 0 < (q : ℝ)) (v : V) (k : ℕ)
    (side : volume D w v k ≤ (q : ℝ) / 2) :
    (k : ℝ) + 1 - volume D w v (k + 1) ≤ charge q (volume D w v k) := by
  induction k with
  | zero =>
    rw [volume_zero, charge_zero qp, Nat.cast_zero]
    have d : 1 ≤ volume D w v 1 := (deg v).trans (sum_le pw (first_inside D v 0))
    linarith only [d]
  | succ k ih =>
    have a := ih ((volume_inc pw D v k).trans side)
    have b := layer_charge hf pw deg qp v k side
    rw [Nat.cast_succ]
    linarith only [a, b]

include hf pw deg in
/-- Uniform growth up to half the cutoff, with a loss below five in total. -/
theorem prefix_growth (qp : 0 < q) (v : V) (k : ℕ) (half : 2 * k ≤ q + 1) :
    (k : ℝ) - 5 < volume D w v k := by
  cases k with
  | zero => norm_num [volume_zero]
  | succ k =>
    have qp' : 0 < (q : ℝ) := by exact_mod_cast qp
    by_cases side : volume D w v k ≤ (q : ℝ) / 2
    · have a := prefix_charge hf pw deg qp' v k side
      have b := charge_lt_five qp' side
      rw [Nat.cast_succ]
      linarith only [a, b]
    have h : 2 * ((k : ℝ)+1) ≤ (q : ℝ) + 1 := by exact_mod_cast half
    rw [Nat.cast_succ]
    linarith only [h, side, volume_inc pw D v k]

end
end LeanCH.DirectCapstone.ShortCycle
