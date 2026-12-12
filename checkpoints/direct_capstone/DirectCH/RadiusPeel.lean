import checkpoints.direct_capstone.DirectCH.RadiusShortcut

/-! # Pricing the last part of an ordering by small internal rows -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.ShortCycle
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q k : ℕ} {w : V → ℝ}
    {H L S T R : Finset V} {i j v : V} {δ : ℝ}

omit [Fintype V] in
/-- Peel an expensive atom and charge as much of it as is still needed.
The last charge may use only part of the atom. -/
theorem tail_price (pw : ∀ x, 0 < w x) {f : V → ℝ} (fnn : ∀ x, 0 ≤ f x)
    {a h : ℝ} (an : 0 ≤ a)
    (row : ∀ S ⊆ T, S.Nonempty → ∃ i ∈ S, h + a * (∑ j ∈ S, w j) ≤ f i)
    {s : ℝ} (sn : 0 ≤ s) (sm : s ≤ ∑ j ∈ T, w j) :
    s * (h + a * ((∑ j ∈ T, w j) - s / 2)) ≤ ∑ j ∈ T, w j * f j := by
  induction T using Finset.strongInductionOn generalizing s with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with e | ne
    · subst T
      simp only [sum_empty] at sm
      simp [le_antisymm sm sn]
    obtain ⟨i, it, fi⟩ := row T Subset.rfl ne
    have eq := sum_erase_add _ w it
    rw [← sum_erase_add _ (fun j => w j * f j) it]
    rcases le_total s (w i) with si | is'
    · have nn := sum_nonneg (s := T.erase i) (f := fun j => w j * f j)
        (fun j _ => mul_nonneg (pw j).le (fnn j))
      have b := (mul_le_mul_of_nonneg_left fi sn).trans (mul_le_mul_of_nonneg_right si (fnn i))
      linarith only [nn, b, mul_nonneg an (sq_nonneg s)]
    have rest := ih (T.erase i) (erase_ssubset it)
      (fun S st => row S (st.trans (erase_subset _ _))) (sub_nonneg.mpr is')
      (show s - w i ≤ ∑ j ∈ T.erase i, w j by linarith only [eq, sm])
    rw [← eq] at fi ⊢
    linarith only [rest, mul_le_mul_of_nonneg_left fi (pw i).le,
      mul_nonneg an (sq_nonneg (w i))]

/-- The fraction of the unit floor which must go outside H. -/
def loss (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (H : Finset V) (i : V) : ℝ :=
  max 0 (1 - ∑ j ∈ outN D i ∩ H, w j)

lemma loss_nn (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (H : Finset V) (i : V) :
    0 ≤ loss D w H i := le_max_left _ _

lemma loss_le (pw : ∀ x, 0 < w x) (D : V → V → Prop) [DecidableRel D]
    (H : Finset V) (i : V) : loss D w H i ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (sum_nonneg fun j _ => (pw j).le))

lemma loss_floor (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (H : Finset V) (i : V) :
    1 - loss D w H i ≤ ∑ j ∈ outN D i ∩ H, w j :=
  sub_le_comm.mp (le_max_right _ _)

private lemma peel_arithmetic {b f g u : ℝ}
    (fnn : 0 ≤ f) (f1 : f ≤ 1) (le : 1 - f ≤ u) (ub : u ≤ b)
    (gain : (1 - f) / 3 * (1 - b + 26 / 27 * (u - (1 - f) / 3 / 2)) ≤ g) :
    146 / 243 * (1 - f) ≤ b / 3 + g := by
  have w := mul_nonneg fnn (show 0 ≤ b - 65 / 81 * (1 - f) by linarith)
  linarith only [gain, w, mul_le_mul_of_nonneg_left le (sub_nonneg.mpr f1)]

omit [DecidableEq V] [DecidableRel D] in
lemma mem_ball : j ∈ outBall D k i ↔ ∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧ hasWalk D r i j := by
  classical
  simp only [outBall, mem_filter, mem_univ, true_and]

/-- A small two-ball on high labels forces losses at the root or its successors. -/
theorem loss_two (pw : ∀ x, 0 < w x)
    (small : ∀ S : Finset V, S.Nonempty → ∃ i ∈ S,
      (∑ j ∈ outN D i ∩ S, w j) ≤ (∑ j ∈ S, w j) / 27) (H : Finset V) (i : V) :
    146 / 243 * (1 - loss D w H i) ≤
      (∑ j ∈ outBall D 2 i ∩ H, w j) / 3 +
        ∑ j ∈ outN D i ∩ H, w j * loss D w H j := by
  let U := outBall D 2 i ∩ H
  have sub : outN D i ∩ H ⊆ U := by
    intro j hj
    obtain ⟨ij, jh⟩ := mem_inter.mp hj
    exact mem_inter.mpr ⟨mem_ball.mpr ⟨1, le_rfl, by decide, j, mem_outN.mp ij, rfl⟩, jh⟩
  have f1 := loss_le pw D H i
  have base := loss_floor D w H i
  apply peel_arithmetic (loss_nn D w H i) f1 base (sum_le pw sub)
  apply tail_price pw (loss_nn D w H) (by norm_num) _ (by linarith only [f1])
    (by linarith only [f1, base])
  intro S st ne
  obtain ⟨j, js, dj⟩ := small S ne
  refine ⟨j, js, ?_⟩
  have ij := mem_outN.mp (mem_inter.mp (st js)).1
  have fit : (outN D j ∩ H) ∪ S ⊆ U := by
    intro z hz
    rcases mem_union.mp hz with jz | zs
    · obtain ⟨edge, zh⟩ := mem_inter.mp jz
      exact mem_inter.mpr ⟨mem_ball.mpr ⟨2, by decide, le_rfl, j, ij, z, mem_outN.mp edge, rfl⟩, zh⟩
    exact sub (st zs)
  have eq : (outN D j ∩ H) ∩ S = outN D j ∩ S := by
    ext x
    simp only [mem_inter]
    exact ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, (mem_inter.mp (st a.2)).2⟩, a.2⟩⟩
  have cost : (∑ x ∈ (outN D j ∩ H) ∪ S, w x) + (∑ x ∈ (outN D j ∩ H) ∩ S, w x) =
      (∑ x ∈ outN D j ∩ H, w x) + ∑ x ∈ S, w x := sum_union_inter
  rw [eq] at cost
  change 1 - (∑ j ∈ U, w j) + 26 / 27 * (∑ j ∈ S, w j) ≤ loss D w H j
  linarith only [loss_floor D w H j, cost, dj, sum_le pw fit]

end
end LeanCH.DirectCapstone.ShortCycle
