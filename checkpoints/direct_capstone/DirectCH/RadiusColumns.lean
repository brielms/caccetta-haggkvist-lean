import checkpoints.direct_capstone.DirectCH.RadiusPeel

/-! # Counting both ends of weighted walks -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.ShortCycle
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q k : ℕ} {w : V → ℝ}
    {H L S T R : Finset V} {i j v : V} {δ : ℝ}

/-- Price a column of a finite family of sets. -/
def column (H : Finset V) (N : V → Finset V) (j : V) := H.filter (fun i => j ∈ N i)

omit [Fintype V] in
lemma mem_column {N : V → Finset V} :
    i ∈ column H N j ↔ i ∈ H ∧ j ∈ N i := mem_filter

omit [Fintype V] in
theorem transpose (N : V → Finset V) (H : Finset V) (w u : V → ℝ) :
    (∑ i ∈ H, w i * ∑ j ∈ N i ∩ H, u j) =
      ∑ j ∈ H, u j * ∑ i ∈ column H N j, w i := by
  classical
  have step (i : V) : N i ∩ H = H.filter (fun j => j ∈ N i) := by
    ext
    simp [and_comm]
  simp_rw [step, column, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [mul_comm]

omit [Fintype V] in
lemma priced_le (N : V → Finset V) (H : Finset V) (w u : V → ℝ)
    (nn : ∀ j, 0 ≤ u j) {c : ℝ}
    (cap : ∀ j ∈ H, (∑ i ∈ column H N j, w i) ≤ c) :
    (∑ i ∈ H, w i * ∑ j ∈ N i ∩ H, u j) ≤ c * ∑ j ∈ H, u j := by
  rw [transpose, mul_sum]
  exact sum_le_sum fun j jh => by
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (cap j jh) (nn j)

/-- Under both column bounds the weighted mean loss is at least 9/160. -/
theorem mean_loss (pw : ∀ x, 0 < w x)
    (small : ∀ S : Finset V, S.Nonempty → ∃ i ∈ S,
      (∑ j ∈ outN D i ∩ S, w j) ≤ (∑ j ∈ S, w j) / 27)
    (c1 : ∀ j ∈ H, (∑ i ∈ column H (outN D) j, w i) ≤ 160 / 157)
    (c2 : ∀ j ∈ H, (∑ i ∈ column H (outBall D 2) j, w i) ≤ 240 / 157) :
    9 / 160 * (∑ i ∈ H, w i) ≤ ∑ i ∈ H, w i * loss D w H i := by
  have a := priced_le _ _ _ _ (fun i => mul_nonneg (pw i).le (loss_nn D w H i)) c1
  have b := priced_le _ _ _ _ (fun i => (pw i).le) c2
  have t := sum_le_sum (s := H) fun i _ =>
    mul_le_mul_of_nonneg_left (loss_two pw small H i) (pw i).le
  simp_rw [mul_add, mul_div_assoc', show ∀ i, w i * (146 / 243 * (1 - loss D w H i)) =
    146 / 243 * (w i - w i * loss D w H i) from fun _ => by ring] at t
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_div] at t
  linarith only [a, b, t, sum_nonneg (s := H) (f := w) (fun i _ => (pw i).le)]

end
end LeanCH.DirectCapstone.ShortCycle
