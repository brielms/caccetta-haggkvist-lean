import checkpoints.direct_capstone.DirectCH.JointRows

/-! # Simultaneous certificates on all proper supports -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowChoice
open Finset UnitLoads Skew
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {S : Finset V} {x : V → ℝ}

variable {t : ℝ}

theorem Joint.mix (J : Joint D) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      ∀ i, (game D t *ᵥ p) i ≤ 0 := by
  obtain ⟨p, nn, one, a, b⟩ := J
  refine ⟨p, nn, one, fun i => ?_⟩
  have base := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (a i)
  have top := mul_nonpos_of_nonneg_of_nonpos ht.1 (b i)
  rw [Skew.load] at base top ⊢
  linarith only [base, top]

theorem Joint.bounded (J : Joint D) : Skew.Bounded D := by
  refine ⟨0, le_rfl, ?_⟩
  intro s hs x y _ py _ b
  obtain ⟨p, _, one, low⟩ := J.mix ⟨hs.1, hs.2.le⟩
  have h : y ⬝ᵥ (game D s *ᵥ p) ≤ 0 :=
    sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (py i).le (low i)
  rw [Matrix.dotProduct_mulVec, b, one_dotProduct, one] at h
  exact (not_lt_of_ge h zero_lt_one).elim

theorem reverse_bounded (J : Joint (revAdj D)) : Skew.Bounded D := by
  refine ⟨0, le_rfl, ?_⟩
  intro s hs x y px _ a _
  obtain ⟨p, _, one, low⟩ := J.mix ⟨hs.1, hs.2.le⟩
  have h : x ⬝ᵥ (game (revAdj D) s *ᵥ p) ≤ 0 :=
    sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (px i).le (low i)
  rw [Skew.reverse, Matrix.dotProduct_transpose_mulVec, a, dotProduct_one, one] at h
  exact (not_lt_of_ge h zero_lt_one).elim

/-- Strictly between the endpoints, a positive left null vector
turns both inequalities into equalities on the same probability. -/
theorem Joint.rigid (J : Joint D) (lo : 0 < t) (hi : t < 1) (px : ∀ i, 0 < x i)
    (ker : x ᵥ* game D t = 0) :
    ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ r : ℝ, game D r *ᵥ p = 0 := by
  obtain ⟨p, nn, one, a, b⟩ := J
  have line (i) (s : ℝ) : (game D s *ᵥ p) i =
      (1 - s) * (game D 0 *ᵥ p) i + s * (game D 1 *ᵥ p) i := by
    simp only [Skew.load]
    ring
  have z : ∑ i, x i * (game D t *ᵥ p) i = 0 := by
    change x ⬝ᵥ (game D t *ᵥ p) = 0
    rw [Matrix.dotProduct_mulVec, ker, zero_dotProduct]
  have l (i) := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi.le) (a i)
  have h (i) := mul_nonpos_of_nonneg_of_nonpos lo.le (b i)
  have cap (i) (_ : i ∈ univ) : x i * (game D t *ᵥ p) i ≤ 0 := by
    rw [line]
    exact mul_nonpos_of_nonneg_of_nonpos (px i).le (add_nonpos (l i) (h i))
  refine ⟨p, nn, one, fun r => funext fun i => ?_⟩
  have eq := (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonpos cap).mp z i (mem_univ _))).resolve_left
    (px i).ne'
  rw [line] at eq
  have x0 : (game D 0 *ᵥ p) i = 0 :=
    (mul_eq_zero.mp (show (1 - t) * (game D 0 *ᵥ p) i = 0 by linarith only [eq, h i, l i])).resolve_left
      (sub_pos.mpr hi).ne'
  have x1 : (game D 1 *ᵥ p) i = 0 :=
    (mul_eq_zero.mp (show t * (game D 1 *ᵥ p) i = 0 by linarith only [eq, h i, l i])).resolve_left lo.ne'
  rw [line, x0, x1, mul_zero, mul_zero, add_zero, Pi.zero_apply]

theorem small_joint {n : ℕ} (hf : IsQFree D 3) [Nonempty V]
    (least : ∀ k < n, ¬Fails k) (lt : Fintype.card V < n) : Joint D := by
  suffices h : Same (game D 0) (game D 1) from h.common
  classical
  by_contra no
  unfold Same at no
  push Not at no
  obtain ⟨x, nn, ⟨i, hi⟩, fail⟩ := no
  let T := univ.filter fun j => 0 < x j
  let _ : Nonempty T := ⟨⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩⟩
  let B (i j : T) := D i j
  let _ : DecidableRel B := fun i j => inferInstanceAs (Decidable (D i j))
  apply least T.card ((card_le_univ T).trans_lt lt)
  refine ⟨T, inferInstance, inferInstance, inferInstance, Fintype.card_coe _,
    B, inferInstance, isQFree_subtype hf (fun k => k ∈ T),
    univ.filter (fun j : T => 0 < (game D 0 *ᵥ x) j.val), fun j => x j,
    fun j => (mem_filter.mp j.property).2, fun j => ?_⟩
  have keep (f : V → ℝ) (zero : ∀ j, x j = 0 → f j = 0) : ∑ j ∈ T, f j = ∑ j, f j := by
    apply sum_subset (subset_univ _)
    exact fun j hj miss => zero j (le_antisymm (le_of_not_gt fun h =>
      miss (mem_filter.mpr ⟨hj, h⟩)) (nn j))
  have val (r : ℝ) : (game B r *ᵥ (fun k => x k)) j = (game D r *ᵥ x) j.val := by
    rw [Skew.load, outN, inN, sum_filter, sum_filter,
      sum_coe_sort T (fun k => if D j.val k then x k else 0),
      sum_coe_sort T (fun k => if D k j.val then x k else 0), sum_coe_sort T x,
      keep _ (fun k h => by simp [h]), keep _ (fun k h => by simp [h]), keep _ (fun _ h => h)]
    simp only [Skew.load, outN, inN, sum_filter]
  rw [pick_load, val]
  simp only [mem_filter, mem_univ, true_and]
  split
  · assumption
  next h => exact fail j.val (mem_filter.mp j.property).2 (le_of_not_gt h)

theorem Core.child (C : Core D S) (T : Finset V) (ne : T.Nonempty) (off : T ≠ univ) :
    Joint (fun i j : T => D i j) ∧ Joint (fun i j : T => D j i) := by
  let _ : Nonempty T := ne.to_subtype
  have lt : Fintype.card T < Fintype.card V := by
    rw [Fintype.card_coe, ← card_univ]
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, off⟩)
  have free := isQFree_subtype C.free (fun i => i ∈ T)
  exact ⟨small_joint free C.least lt, small_joint (isQFree_revAdj free) C.least lt⟩

end
end LeanCH.DirectCapstone.RowChoice
