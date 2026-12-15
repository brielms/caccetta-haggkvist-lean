import checkpoints.direct_capstone.DirectCH.DuplexCap

/-! # Opposite bounds on the same selected arc count -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Duplex
open Finset SquareRate Separation
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {h g p : V → V → ℝ} {i j k l : V} {d t : ℝ} {T : V → Finset V}


open Adaptive

lemma incoming (F : Data D w d) (i : V) : mass w (inN D i) ≤ 433 / 1000 := by
  have parts : mass w (inN D i) + d + mass w (SeymourCuts.holes D i) + w i = 1 := by
    rw [← F.reg i]
    exact (SeymourCuts.mass F.free w i).trans F.total
  have sub : reached D i (outN D i) ⊆ SeymourCuts.holes D i := by
    intro k hk
    obtain ⟨ne,a,b⟩ := mem_gaps.mp (reach_mem.mp hk).1
    exact mem_filter.mpr ⟨mem_univ _,ne.symm,a,b⟩
  have lower := (F.rate (Subset.refl (outN D i))).trans (inc F sub)
  rw [F.reg] at lower
  have lo := F.lo
  unfold c beta at lower
  unfold goal at lo
  linarith only [parts,lower,lo,F.pos i]

private lemma per_row (F : Data D w d) (S : Selection D w T)
    (lim : ∀ j, mass w (T j) ≤ 277 / 1000) (i : V) :
    211 / 1000 * (mass w (T i) - 78 / 1000) ≤
      ∑ j ∈ T i, w j * (277 / 1000 - mass w (T j)) := by
  by_cases big : 78 / 1000 ≤ mass w (T i)
  · have a := sum_le_sum (s := T i) fun j hj =>
      mul_le_mul_of_nonneg_left (small_child F S (by linarith only [big]) hj
        (by linarith only [big,lim j])).1 (F.nn j)
    simp only [mul_add, sum_add_distrib, ← sum_mul] at a
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    have cost := (totals F S i).1
    have sec := mul_nonneg (sub_nonneg.mpr big) (sub_nonneg.mpr (lim i))
    unfold mass at cost sec a ⊢
    linarith only [cost,a,sec,show (∑ k ∈ T i, w k) ≤ 277 / 1000 from lim i]
  exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (le_of_not_ge big))).trans
    (sum_nonneg fun j _ => mul_nonneg (F.nn j) (sub_nonneg.mpr (lim j)))

theorem demand (F : Data D w d) (S : Selection D w T) (H : Front D w h)
    (pick : ∀ i, T i = (outN D i).filter fun j => h i j < cutoff) :
    size w T ≤ 213 / 1000 := by
  have lim := cap F S H pick
  have low := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (per_row F S lim i) (F.nn i)
  have high (j : V) : load w T j ≤ 433 / 1000 := by
    unfold load
    rw [← sum_filter]
    refine (inc F ?_).trans (incoming F j)
    exact fun i hi => mem_inN.mpr (mem_outN.mp (S.sub i (mem_filter.mp hi).2))
  let z j := w j * (277 / 1000 - mass w (T j))
  have nn (j : V) : 0 ≤ z j :=
    mul_nonneg (F.nn j) (sub_nonneg.mpr (lim j))
  have a := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (high j) (nn j)
  rw [load_test, ← sum_mul] at a
  have m := low.trans a
  dsimp only [z] at m
  simp only [mul_left_comm (w _) (211 / 1000 : ℝ), mul_sub,
    sum_sub_distrib, ← sum_mul, ← mul_sum, F.total] at m
  unfold size
  linarith only [m]

theorem collision (F : Data D w d) : False := by
  obtain ⟨_,s,⟨_,H,pick⟩,big⟩ := supply F
  exact big.not_ge (demand F s H pick)

end
end LeanCH.DirectCapstone.PathPrune.Duplex
