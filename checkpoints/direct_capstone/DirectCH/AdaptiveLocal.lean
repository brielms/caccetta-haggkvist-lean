import checkpoints.direct_capstone.DirectCH.GapOpposite

/-! # A path estimate inside a set of successors

The mixed inequality bounds the average excess above an arbitrary
floor, which may be negative. It also pays for half the diagonal.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Adaptive
open Finset Cost
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w h p z : V → ℝ} {i j : V} {T : Finset V}

def beta : ℝ := 171351 / 500000
def c : ℝ := 1 - beta
def factor : ℝ := 1 + 1 / (c * (1 + c))

lemma beta_pos : 0 < beta := by norm_num [beta]
lemma beta_lt : beta < 1 := by norm_num [beta]
lemma beta_cubic : 0 ≤ cubic beta := by norm_num [cubic, beta]
lemma c_pos : 0 < c := sub_pos.mpr beta_lt
lemma factor_pos : 0 < factor := by norm_num [factor, c, beta]

private lemma local_total (hf : IsQFree D 3) (pos : ∀ i, 0 < w i) {f : ℝ}
    (floor : ∀ i, f ≤ ∑ j ∈ outN D i, w j) :
    pairMass w (arrows D) - f * (∑ i, w i) + (∑ i, w i ^ 2) / 2 ≤
      factor * (∑ i, w i) * (beta * (∑ i, w i) - f) := by
  have nn (i) := (pos i).le
  let b (i) := (∑ j ∈ outN D i, w j) - f
  have budgeted (i : V) (U : Finset V) (su : U ⊆ outN D i) :
      c * (∑ j ∈ U, w j) ≤ (∑ k ∈ reached D i U, w k) + b i := by
    rcases U.eq_empty_or_nonempty with rfl | ne
    · have hb : 0 ≤ b i := sub_nonneg.mpr (floor i)
      simpa [reached] using hb
    obtain ⟨j, hj, small⟩ := child_row hf nn beta_pos.le beta_lt beta_cubic U ne
    unfold b c
    linarith only [small, mul_pos beta_pos (pos j), floor j, leave_mass hf nn su hj]
  have main := ratio hf nn c_pos.le budgeted
  have cost : budget w b = pairMass w (arrows D) - f * ∑ i, w i := by
    rw [arc_rows, budget]
    simp only [b, mul_sub, sum_sub_distrib, ← sum_mul, mul_comm f]
  rw [cost] at main
  have js : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have ws := sq_nonneg (∑ i, w i)
  unfold factor c beta
  unfold c beta at main
  linarith only [main, pair_square hf w, js, ws]

/-- The average of the nonuniform increments is bounded solely by
the common floor and the mass of the set. -/
theorem subset_surplus (hf : IsQFree D 3) (T : Finset V)
    (pos : ∀ i ∈ T, 0 < w i) {f : ℝ}
    (nn : ∀ i ∈ T, 0 ≤ z i)
    (floor : ∀ i ∈ T, f + z i ≤ ∑ j ∈ outN D i ∩ T, w j) :
    (∑ i ∈ T, w i * (z i + w i / 2)) ≤
      factor * (∑ i ∈ T, w i) * (beta * (∑ i ∈ T, w i) - f) := by
  let R := fun i j : T => D i.1 j.1
  have row (i : T) : (∑ k ∈ outN R i, w k.1) = ∑ k ∈ outN D i.1 ∩ T, w k := by
    refine sum_bij (fun k _ => k.1) ?_ (fun _ _ _ _ eq => Subtype.ext eq) ?_ (fun _ _ => rfl)
    · intro k hk
      have e := mem_outN.mp hk
      exact mem_inter.mpr ⟨mem_outN.mpr e, k.2⟩
    intro k hk
    obtain ⟨ik, kt⟩ := mem_inter.mp hk
    have e := mem_outN.mp ik
    exact ⟨⟨k, kt⟩, mem_outN.mpr e, rfl⟩
  have d (i : T) : f + z i.1 ≤ ∑ k ∈ outN R i, w k.1 := by
    rw [row i]
    exact floor _ i.2
  have free : IsQFree R 3 := isQFree_subtype hf (· ∈ T)
  have b := local_total free (fun i : T => pos _ i.2) (f := f)
    (fun i => (le_add_of_nonneg_right (nn _ i.2)).trans (d i))
  rw [← sum_coe_sort T w, ← sum_coe_sort T (fun i => w i * (z i + w i / 2))]
  refine le_trans ?_ b
  rw [arc_rows, mul_sum, sum_div, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (d i) (pos i.1 i.2).le]

end
end LeanCH.DirectCapstone.PathPrune.Adaptive
