import checkpoints.direct_capstone.DirectCH.RadiusPrice

/-! # An improved coefficient for the vertices with the higher degree floor -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.ShortCycle
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q k : ℕ} {w : V → ℝ}
    {H L S T R : Finset V} {i j v : V} {δ : ℝ}

namespace Floors

variable (F : Floors D w H L δ) (hf : IsQFree D q)
include F hf

theorem remove [DecidableRel (shortcut D R v)] (kq : k < q)
    (rh : R ⊆ H) (vh : v ∈ H) (back : ∀ z ∈ R, ∃ l ≤ k, hasWalk D l z v) :
    Floors (shortcut D R v) w (H \ R) L δ := by
  have eq : (H \ R) ∪ L = (H ∪ L) \ R := by
    ext x
    simp only [mem_union, mem_sdiff]
    have h : x ∈ L → x ∉ R := fun xl xr => disjoint_left.mp F.dis (rh xr) xl
    tauto
  have exit := F.high v vh
  refine ⟨F.pos, F.dp, F.le, F.dis.mono_left sdiff_subset, ?_, ?_, ?_⟩
  · have pos := zero_lt_one.trans_le exit
    rw [eq]
    apply Nonempty.mono (exits_avoid hf kq back)
    by_contra! e
    simp [e] at pos
  · intro i hi
    rw [eq]
    exact shortcut_floor hf kq F.pos back exit le_rfl (F.high i (mem_sdiff.mp hi).1)
  intro i hi
  rw [eq]
  exact shortcut_floor hf kq F.pos back exit F.le (F.low i hi)

private def Claim (V : Type*) [Fintype V] [DecidableEq V] (q : ℕ) :=
  ∀ (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (H L : Finset V) (δ : ℝ),
    Floors D w H L δ → IsQFree D q →
    (q : ℝ) ≤ 157 / 80 * (∑ i ∈ H, w i) + 3 * (∑ i ∈ L, w i) / δ

private lemma after_removal (ih : ∀ m < q, Claim V m) (kq : k < q)
    (rh : R ⊆ H) (vh : v ∈ H) (back : ∀ z ∈ R, ∃ l ≤ k, hasWalk D l z v)
    (price : (k : ℝ) + 1 ≤ 157 / 80 * (∑ i ∈ R, w i)) :
    (q : ℝ) ≤ 157 / 80 * (∑ i ∈ H, w i) + 3 * (∑ i ∈ L, w i) / δ := by
  classical
  have h := ih (q - (k+1)) (by omega) _ _ _ _ _
    (F.remove hf kq rh vh back) (shortcut_free hf back)
  rw [Nat.cast_sub kq, Nat.cast_succ] at h
  linarith only [h, price, sum_sdiff rh (f := w)]

omit F hf in
private lemma all_claims (V : Type*) [Fintype V] [DecidableEq V] (q : ℕ) : Claim V q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro D _ w H L δ F hf
    by_cases short : q ≤ 52
    · have b := F.basic hf
      have low : 0 ≤ (∑ i ∈ L, w i) / δ :=
        div_nonneg (sum_nonneg fun i _ => (F.pos i).le) F.dp.le
      have qs : (q : ℝ) ≤ 52 := by exact_mod_cast short
      rw [mul_div_assoc] at b ⊢
      linarith only [qs, low, b]
    have big : 54 ≤ (q : ℝ) + 1 := by
      have a : (53 : ℝ) ≤ q := by exact_mod_cast (show 53 ≤ q by omega)
      linarith
    by_contra fail
    have c1 (j) (jh : j ∈ H) : (∑ i ∈ column H (outN D) j, w i) ≤ 160 / 157 := by
      by_contra! rich
      refine fail (after_removal F hf ih (k := 1) (by omega)
        (R := column H (outN D) j) (filter_subset _ H) jh ?_ (by push_cast; linarith only [rich]))
      exact fun z hz => ⟨1, le_rfl, j, mem_outN.mp (mem_column.mp hz).2, rfl⟩
    have c2 (j) (jh : j ∈ H) : (∑ i ∈ column H (outBall D 2) j, w i) ≤ 240 / 157 := by
      by_contra! rich
      refine fail (after_removal F hf ih (k := 2) (by omega)
        (R := column H (outBall D 2) j) (filter_subset _ H) jh ?_ (by push_cast; linarith only [rich]))
      intro z hz
      obtain ⟨l, _, le, path⟩ := mem_ball.mp (mem_column.mp hz).2
      exact ⟨l, le, path⟩
    have small (S : Finset V) (ne : S.Nonempty) : ∃ i ∈ S,
        (∑ j ∈ outN D i ∩ S, w j) ≤ (∑ j ∈ S, w j) / 27 := by
      obtain ⟨i, it, cost⟩ := Reciprocal.smallRow hf w F.pos S ne
      refine ⟨i, it, ?_⟩
      have nn := sum_nonneg (f := w) (s := outN D i ∩ S) fun j _ => (F.pos j).le
      linarith only [cost, mul_le_mul_of_nonneg_right big nn]
    have gain := mean_loss F.pos small c1 c2
    linarith only [gain, F.reprice hf, fail]

/-- In units of the high floor, a high vertex of weight w costs 157w/80.
A vertex with floor δ costs 3w/δ. -/
theorem two_rates :
    (q : ℝ) ≤ 157 / 80 * (∑ i ∈ H, w i) + 3 * (∑ i ∈ L, w i) / δ :=
  all_claims V q D w H L δ F hf

end Floors

end
end LeanCH.DirectCapstone.ShortCycle
