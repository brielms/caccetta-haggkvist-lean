import checkpoints.direct_capstone.DirectCH.FracDomNonedge

/-!
# Testing the Seymour cap at a fractional nonedge stationary point

The cap only needs to hold after averaging against the actual multiplier.
This also accommodates a minimizer on the boundary of the nonnegative orthant.
The pointwise version fails even with strictly positive primal prices and a
proper set of tight vertices. The example below certifies both LP bounds.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {x μ σ : V → ℝ}

/-- Only positive primal coordinates need the Seymour inequality. The multiplier
equation is used on the supports of the primal and the test probability. -/
theorem fracDomNonedge_of_averagedSeymour {q : ℕ} (hq : 3 ≤ q)
    (hx : ∀ i, 0 ≤ x i) (hdom : ∀ i, 1 ≤ inLoad D x i)
    (hn : ∀ i, 0 ≤ μ i) (ht : ∀ i, 0 < μ i → inLoad D x i = 1)
    (hs : ∀ i, 0 ≤ σ i) (htot : ∑ i, σ i = 1)
    (hk : ∀ i, 0 < x i ∨ 0 < σ i → nonEdgeLoad D x i = outLoad D μ i)
    (hsey : ∀ i, 0 < x i → ((q : ℝ) - 2) * outLoad D σ i ≤ nonEdgeLoad D σ i)
    (havg : (q : ℝ) * (∑ i, μ i * inLoad D σ i) ≤ ∑ i, μ i) :
    fdnConst q ≤ nonEdgeQuad D x := by
  have q3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have iden (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
      (sub : ∀ i, 0 < w i → 0 < x i ∨ 0 < σ i) :
      (∑ i, w i * nonEdgeLoad D x i) = ∑ i, μ i * inLoad D w i := by
    rw [sum_mul_inLoad_eq_outLoad]
    refine sum_congr rfl fun i _ => ?_
    rcases (hw i).eq_or_lt with h | h
    · simp [← h]
    rw [hk i (sub i h)]
  have val : nonEdgeQuad D x = ∑ i, μ i := by
    rw [nonEdgeQuad_eq_sum_nonEdgeLoad, iden x hx (fun _ h => .inl h)]
    refine sum_congr rfl fun i _ => ?_
    rcases (hn i).eq_or_lt with h | h
    · simp [← h]
    rw [ht i h, mul_one]
  have lo : (q : ℝ) - 2 ≤ ∑ i, μ i * inLoad D σ i := by
    rw [← iden σ hs (fun _ h => .inr h), sum_mul_nonEdgeLoad_symm]
    calc
      _ = ((q : ℝ) - 2) * ∑ i, σ i * 1 := by simp [htot]
      _ ≤ ((q : ℝ) - 2) * ∑ i, σ i * inLoad D x i :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdom i) (hs i)) (by linarith)
      _ ≤ _ := by
        rw [sum_mul_inLoad_eq_outLoad, mul_sum]
        refine sum_le_sum fun i _ => ?_
        rcases (hx i).eq_or_lt with h | h
        · simp [← h]
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hsey i h) h.le
  rw [val]
  exact (mul_le_mul_of_nonneg_left lo (by positivity : (0 : ℝ) ≤ q)).trans havg

/-- Dual lower bound on the best possible cap, with unnormalized prices. -/
theorem seymour_cap_lower {p r : V → ℝ} {a b : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i)
    (score : ∀ i, a ≤ outLoad D r i + inLoad D p i - nonEdgeLoad D p i)
    (hs : ∀ i, 0 ≤ σ i) (htot : ∑ i, σ i = 1)
    (sey : ∀ i, outLoad D σ i ≤ nonEdgeLoad D σ i)
    (cap : ∀ i, 0 < r i → inLoad D σ i ≤ b) :
    a ≤ (∑ i, r i) * b := by
  have lo := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (score i) (hs i)
  simp only [mul_sub, mul_add, sum_add_distrib, sum_sub_distrib, ← sum_mul, htot, one_mul] at lo
  rw [← sum_mul_inLoad_eq_outLoad, sum_mul_inLoad_eq_outLoad D p σ,
      sum_mul_nonEdgeLoad_symm] at lo
  have drop := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (sey i) (hp i)
  apply le_trans (b := ∑ i, r i * inLoad D σ i) (by linarith)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rcases (hr i).eq_or_lt with h | h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (cap i h) h.le

namespace SeymourCapExample

private abbrev W := Fin 11

private def mask : W → ℕ := ![1544,481,2,1540,13,80,144,272,48,1508,484]

def edge (i j : Fin 11) : Prop := (mask i).testBit j.val = true

instance : DecidableRel edge := fun i j =>
  inferInstanceAs (Decidable ((mask i).testBit j.val = true))

set_option maxHeartbeats 4000000

theorem free : IsQFree edge 3 := by
  have loop : ∀ i, ¬ edge i i := by decide +kernel
  have two : ∀ i j, edge i j → ¬ edge j i := by decide +kernel
  have three : ∀ i j k, edge i j → edge j k → ¬ edge k i := by decide +kernel
  intro k lo hi i h
  interval_cases k
  · obtain ⟨j, e, eq⟩ := h
    change j = i at eq
    exact loop i (eq ▸ e)
  · obtain ⟨j, e, k, f, eq⟩ := h
    change k = i at eq
    exact two i j e (eq ▸ f)
  · obtain ⟨j, e, k, f, l, g, eq⟩ := h
    change l = i at eq
    exact three i j k e f (eq ▸ g)

theorem saturated : ∀ i j, i ≠ j → ¬ edge i j → ¬ edge j i →
    ∃ k, edge i k ∧ edge k j := by decide +kernel

private def X : W → ℕ := ![21,21,36,15,15,9,9,9,9,3,3]
private def U : W → ℕ := ![4,57,4,19,73,8,8,8,8,53,0]
private def P : W → ℕ := ![0,4,0,0,8,0,0,0,0,6,0]
private def R : W → ℕ := ![12,0,10,2,0,4,4,4,4,0,0]
private def S : W → ℕ := ![3,3,3,0,4,1,1,1,1,3,0]

private def incoming (f : W → ℕ) (i : W) := ∑ j ∈ inN edge i, f j
private def outgoing (f : W → ℕ) (i : W) := ∑ j ∈ outN edge i, f j
private def missing (f : W → ℕ) (i : W) :=
  ∑ j, if i ≠ j ∧ ¬ edge i j ∧ ¬ edge j i then f j else 0

private def price (f : W → ℕ) (d : ℝ) (i : W) : ℝ := (f i : ℝ) / d

private lemma lin (f : W → ℕ) (d : ℝ) (i : W) :
    inLoad edge (price f d) i = (incoming f i : ℝ) / d := by
  simp [price, inLoad, incoming, sum_div]

private lemma lout (f : W → ℕ) (d : ℝ) (i : W) :
    outLoad edge (price f d) i = (outgoing f i : ℝ) / d := by
  simp [price, outLoad, outgoing, sum_div]

private lemma lmiss (f : W → ℕ) (d : ℝ) (i : W) :
    nonEdgeLoad edge (price f d) i = (missing f i : ℝ) / d := by
  simp only [price, nonEdgeLoad, missing, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

def primal := price X 36
def multiplier := price U 36
def testProb := price S 20

theorem stationary :
    (∀ i, 0 < primal i) ∧ (∀ i, 1 ≤ inLoad edge primal i) ∧
    (∀ i, 0 ≤ multiplier i) ∧
    (∀ i, nonEdgeLoad edge primal i = outLoad edge multiplier i) ∧
    (∀ i, 0 < multiplier i ↔ inLoad edge primal i = 1) ∧
    1 < inLoad edge primal 10 ∧ nonEdgeQuad edge primal = 121 / 18 := by
  have h : ∀ i, 0 < X i ∧ 36 ≤ incoming X i ∧ missing X i = outgoing U i ∧
      (0 < U i ↔ incoming X i = 36) := by decide +kernel
  have bal (i) : nonEdgeLoad edge primal i = outLoad edge multiplier i := by
    rw [primal, multiplier, lmiss, lout, (h i).2.2.1]
  have tight (i) : 0 < multiplier i ↔ inLoad edge primal i = 1 := by
    rw [multiplier, primal, lin, price, div_eq_iff (by norm_num : (36 : ℝ) ≠ 0)]
    norm_num [div_pos_iff_of_pos_right, (h i).2.2.2]
    norm_cast
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, bal, tight, ?_, ?_⟩
  · exact div_pos (Nat.cast_pos.mpr (h i).1) (by norm_num)
  · rw [primal, lin, le_div_iff₀ (by norm_num : (0 : ℝ) < 36), one_mul]
    exact_mod_cast (h i).2.1
  · unfold multiplier price
    positivity
  · rw [primal, lin, show incoming X 10 = 39 by decide +kernel]
    norm_num
  · rw [nonEdgeQuad_eq_sum_nonEdgeLoad]
    simp_rw [bal]
    rw [← sum_mul_inLoad_eq_outLoad]
    have terms (i) : multiplier i * inLoad edge primal i = multiplier i := by
      by_cases pos : 0 < multiplier i
      · rw [(tight i).mp pos, mul_one]
      have z : multiplier i = 0 := le_antisymm (not_lt.mp pos) (by unfold multiplier price; positivity)
      rw [z, zero_mul]
    simp_rw [terms]
    unfold multiplier price
    rw [← sum_div, ← Nat.cast_sum, show ∑ i, U i = 242 by decide +kernel]
    norm_num

theorem cap_lower {s : Fin 11 → ℝ} {b : ℝ} (hs : ∀ i, 0 ≤ s i) (tot : ∑ i, s i = 1)
    (sey : ∀ i, outLoad edge s i ≤ nonEdgeLoad edge s i)
    (cap : ∀ i, 0 < multiplier i → inLoad edge s i ≤ b) :
    7 / 20 ≤ b := by
  have rows : ∀ i, 14 + missing P i ≤ outgoing R i + incoming P i ∧
      (0 < R i → 0 < U i) := by decide +kernel
  have h := seymour_cap_lower (a := 14) (b := b) (p := price P 1) (r := price R 1)
    (fun i => by unfold price; positivity) (fun i => by unfold price; positivity)
    (fun i => by
      rw [lout, lin, lmiss, le_sub_iff_add_le]
      simpa only [div_one] using
        (show (14 : ℝ) + missing P i ≤ (outgoing R i : ℝ) + incoming P i by exact_mod_cast (rows i).1))
    hs tot sey (fun i hi => cap i (by
      have ri : 0 < R i := by simpa [price] using hi
      exact div_pos (Nat.cast_pos.mpr ((rows i).2 ri)) (by norm_num)))
  unfold price at h
  rw [← sum_div, ← Nat.cast_sum, show ∑ i, R i = 40 by decide +kernel] at h
  norm_num at h
  linarith

theorem attained :
    (∀ i, 0 ≤ testProb i) ∧ (∑ i, testProb i = 1) ∧
    (∀ i, outLoad edge testProb i ≤ nonEdgeLoad edge testProb i) ∧
    (∀ i, 0 < multiplier i → inLoad edge testProb i ≤ 7 / 20) := by
  have h : ∀ i, outgoing S i ≤ missing S i ∧ incoming S i ≤ 7 := by decide +kernel
  refine ⟨fun i => by unfold testProb price; positivity, ?_, fun i => ?_, fun i _ => ?_⟩
  · unfold testProb price
    rw [← sum_div, ← Nat.cast_sum, show ∑ i, S i = 20 by decide +kernel]
    norm_num
  · rw [testProb, lout, lmiss]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (h i).1) (by norm_num)
  · rw [testProb, lin]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (h i).2) (by norm_num)

theorem no_third : ¬ ∃ s : Fin 11 → ℝ, (∀ i, 0 ≤ s i) ∧ (∑ i, s i = 1) ∧
    (∀ i, outLoad edge s i ≤ nonEdgeLoad edge s i) ∧
    (∀ i, 0 < multiplier i → inLoad edge s i ≤ 1 / 3) := by
  rintro ⟨s, hs, tot, sey, cap⟩
  have := cap_lower hs tot sey cap
  norm_num at this

end SeymourCapExample
end
end LeanCH.DirectCapstone
