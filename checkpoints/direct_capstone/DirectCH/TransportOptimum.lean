import checkpoints.direct_capstone.DirectCH.TransportMinimum

/-! # Sharp reciprocal prices by successive minimum ratios -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {α : Type*} [DecidableEq α] {X Y U W : Finset α}
    {a b : α → ℝ} {R : α → α → Prop} {r s d : ℝ}

/-- Each recorded cut is taken on the remaining sets. Any unmatched
targets after the last step have price zero. -/
inductive Score (R : α → α → Prop) (a b : α → ℝ) :
    Finset α → Finset α → ℝ → Prop where
  | empty (Y : Finset α) : Score R a b ∅ Y 0
  | step {X Y U W : Finset α} {s d : ℝ} (B : Bottleneck R X Y a b U W s)
      (rest : Score R a b (X \ U) (Y \ W) d) :
      Score R a b X Y (2 * s * (∑ i ∈ U, a i) + d)

theorem score_exists (R : α → α → Prop) (X Y : Finset α)
    (pa : ∀ i, 0 < a i) (pb : ∀ j, 0 < b j) :
    ∃ d, Score R a b X Y d := by
  induction X using Finset.strongInductionOn generalizing Y with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with e | ne
    · subst X
      exact ⟨0, .empty Y⟩
    obtain ⟨U, W, s, B⟩ := bottleneck_exists R X Y ne pa pb
    have lt : X \ U ⊂ X := by
      obtain ⟨i, iu⟩ := B.active
      exact ⟨sdiff_subset, fun inc => (mem_sdiff.mp (inc (B.left iu))).2 iu⟩
    obtain ⟨d, rest⟩ := ih _ lt (Y \ W)
    exact ⟨_, .step B rest⟩

omit [DecidableEq α] in
private lemma zero_pays (an : ∀ i, 0 ≤ a i) (bn : ∀ j, 0 ≤ b j) :
    Pays R X Y a b 0 := by
  intro h g hn gn _
  exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (an i) (hn i))
    (sum_nonneg fun j _ => mul_nonneg (bn j) (gn j))

theorem Score.pays (S : Score R a b X Y d) (pa : ∀ i, 0 < a i) (pb : ∀ j, 0 < b j) :
    Pays R X Y a b d := by
  have an := fun i => (pa i).le
  have bn := fun i => (pb i).le
  induction S with
  | empty => exact zero_pays an bn
  | @step X Y U W s d B _ ih =>
    refine Pays.split B.left B.right ?_ ih
    rcases B.nn.eq_or_lt with ez | sp
    · rw [← ez, mul_zero, zero_mul]
      exact zero_pays an bn
    exact Pays.of_block B.local_cover an bn sp

omit [DecidableEq α] in
private lemma positive_ratio (B : Bottleneck R X Y a b U W s)
    (pb : ∀ i, 0 < b i) {j : α} (jw : j ∈ W) : 0 < s := by
  have p := sum_pos (f := b) (fun i _ => pb i) (show W.Nonempty from ⟨j, jw⟩)
  rcases B.nn.eq_or_lt with e | sp
  · rw [B.tight, ← e] at p
    norm_num at p
  exact sp

private lemma patch_sum (sub : U ⊆ X) (a h : α → ℝ) (s : ℝ) :
    (∑ i ∈ X, a i * (if i ∈ U then s else h i)) =
      (∑ i ∈ U, a i) * s + ∑ i ∈ X \ U, a i * h i := by
  rw [← sum_sdiff sub, sum_mul, add_comm]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun i iu => by rw [ite_eq_left iu])
    (sum_congr rfl fun i im => by rw [ite_eq_right (mem_sdiff.mp im).2])

/-- The reciprocal prices achieving the score also respect the inherited
lower bound on the left. This controls links to previously removed targets. -/
theorem Score.attained (S : Score R a b X Y d) (pa : ∀ i, 0 < a i) (pb : ∀ j, 0 < b j)
    (init : Covers R X Y a b (r ^ 2)) :
    ∃ h g : α → ℝ, (∀ i, 0 ≤ h i) ∧ (∀ j, 0 ≤ g j) ∧ (∀ i ∈ X, r ≤ h i) ∧
      (∀ i ∈ X, ∀ j ∈ Y, R i j → 1 ≤ h i * g j) ∧
      (∑ i ∈ X, a i * h i) + (∑ j ∈ Y, b j * g j) = d := by
  induction S generalizing r with
  | empty Y => exact ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl, by simp⟩
  | @step X Y U W s d B rest ih =>
    obtain ⟨h, g, hn, gn, hp, link, eq⟩ := ih B.residual
    have rs := B.floor pa init
    refine ⟨fun i => if i ∈ U then s else h i, fun j => if j ∈ W then s⁻¹ else g j,
      fun i => by dsimp only; split; exact B.nn; exact hn i,
      fun j => by dsimp only; split; exact inv_nonneg.mpr B.nn; exact gn j, ?_, ?_, ?_⟩
    · intro i ix
      dsimp only
      split
      · exact rs
      next out => exact rs.trans (hp i (mem_sdiff.mpr ⟨ix, out⟩))
    · intro i ix j jy e
      dsimp only
      by_cases jw : j ∈ W
      · rw [ite_eq_left jw, ← div_eq_mul_inv, le_div_iff₀ (positive_ratio B pb jw), one_mul]
        split
        · exact le_rfl
        next out => exact hp i (mem_sdiff.mpr ⟨ix, out⟩)
      have out : i ∉ U := fun iu => jw (B.closed i iu j jy e)
      rw [ite_eq_right jw, ite_eq_right out]
      exact link i (mem_sdiff.mpr ⟨ix, out⟩) j (mem_sdiff.mpr ⟨jy, jw⟩) e
    rw [patch_sum B.left, patch_sum B.right, B.tight]
    have price : s ^ 2 * (∑ i ∈ U, a i) * s⁻¹ = s * ∑ i ∈ U, a i := by
      by_cases e : s = 0
      · simp [e]
      field_simp
    linarith only [price, eq]

theorem Score.exact (S : Score R a b X Y d) (pa : ∀ i, 0 < a i)
    (pb : ∀ j, 0 < b j) {e : ℝ} : Pays R X Y a b e ↔ e ≤ d := by
  constructor
  · intro pay
    have start : Covers R X Y a b ((0 : ℝ) ^ 2) := by
      intro _ _ T _ _
      rw [zero_pow (by decide : 2 ≠ 0), zero_mul]
      exact sum_nonneg fun i _ => (pb i).le
    obtain ⟨h, g, hn, gn, _, good, eq⟩ := S.attained pa pb start
    exact (pay h g hn gn good).trans_eq eq
  intro le h g hn gn good
  exact le.trans (S.pays pa pb h g hn gn good)

end
end LeanCH.DirectCapstone.SquareRate
