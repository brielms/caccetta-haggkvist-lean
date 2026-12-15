import checkpoints.direct_capstone.DirectCH.DeletionSteps
import checkpoints.direct_capstone.DirectCH.ShortArcThree

/-! # When a cheap deletion suffices for the literal cutoff-three bound -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Peel
open PathPrune.Separation

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {t : ℝ}

omit [DecidableEq V] in
lemma fee_pos (ht : 0 < t) (i : V) : 0 < fee D t i := by unfold fee; positivity

omit [DecidableEq V] in
lemma dense (ht : 0 < t) (h : energy D t < 1) : Masked.Dense D := by
  intro i
  have l := single_le_sum (s := univ) (f := fee D t) (fun k _ => (fee_pos ht k).le)
    (mem_univ i)
  have bound := lt_of_le_of_lt (mul_le_mul_of_nonneg_left l
    (show 0 ≤ (1 + t) ^ Fintype.card V by positivity)) h
  unfold fee at bound
  rw [← mul_div_assoc,mul_one,div_lt_one (by positivity)] at bound
  by_contra! le
  have ex := pow_le_pow_right₀ (show (1:ℝ) ≤ 1 + t by linarith) le
  rw [mul_comm 3,pow_mul] at ex
  have c : 1 + 3 * t ≤ (1 + t) ^ 3 := by nlinarith [sq_nonneg t,show 0 < t ^ 3 by positivity]
  have b := pow_le_pow_left₀ (by positivity) c (outN D i).card
  rw [← pow_mul,Nat.mul_comm 3,pow_mul] at b
  exact bound.not_ge (b.trans ex)

lemma partition (hf : IsQFree D 3) (b : V → ℝ) (j : V) :
    b j + inLoad D b j + outLoad D b j + nonEdgeLoad D b j = ∑ i, b i := by
  unfold inLoad outLoad nonEdgeLoad inN outN
  rw [← sum_ite_eq_of_mem univ j b (mem_univ j)]
  simp only [sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases ej : i = j
  · subst i
    simp [isQFree_irrefl (by decide) hf j]
  by_cases h : D i j
  · simp [h,isQFree_asym (by decide) hf h,Ne.symm ej]
  by_cases h' : D j i <;> simp [h,h',Ne.symm ej]

/-- A stalled batch induction requires a reverse excess at every head.
At a reverse Seymour vertex the outgoing weight has the opposite deficit. -/
theorem deficit [Nonempty V] (stall : ¬ One D t) (hf : IsQFree D 3) (ht : 0 < t) :
    ∃ j, inLoad D (fee D t) j ≤ nonEdgeLoad D (fee D t) j ∧
      3 * t * outLoad D (fee D t) j + (3 * t + 2) * fee D t j < t * ∑ i, fee D t i := by
  obtain ⟨j,hj⟩ := weighted_secondNeighborhood_real_rev hf
    (fun i => (fee_pos (D := D) ht i).le)
  refine ⟨j,hj,?_⟩
  have lt : t * (∑ i, fee D t i) + fee D t j < 3 * t * inLoad D (fee D t) j :=
    lt_of_not_ge fun le => stall ⟨j,le⟩
  linarith only [lt,mul_le_mul_of_nonneg_left hj ht.le,
    congrArg (fun x => t * x) (partition hf (fee D t) j)]

/-- At a stalled stage the total price in excess of any common
floor must pay for the lost row and the reverse Seymour deficit. -/
theorem spread [Nonempty V] (stall : ¬ One D t) (hf : IsQFree D 3) (ht : 0 < t)
    (high : Masked.Dense D)
    {c : ℝ} (hc : 0 < c) (floor : ∀ i, c ≤ fee D t i) :
    (3 * t + 2) * c < t * ∑ i, (fee D t i - c) := by
  obtain ⟨j,_,hj⟩ := deficit stall hf ht
  have lt : (Fintype.card V : ℝ) < 3 * ((outN D j).card : ℝ) := by
    exact_mod_cast high j
  have lb : ((outN D j).card : ℝ) * c ≤ outLoad D (fee D t) j := by
    simpa [outLoad] using
      (sum_le_sum (s := outN D j) (fun i _ => floor i))
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  linarith only [hj,mul_le_mul_of_nonneg_left lb ht.le,
    mul_lt_mul_of_pos_right lt (show 0 < t * c by positivity),
    mul_le_mul_of_nonneg_left (floor j) (show 0 ≤ 3 * t + 2 by positivity)]

/-- After at most k individual deletions from a regular graph, all
surviving outdegrees lie in a band of width k. The stated budget
guarantees another deletion even when the surviving graph is irregular. -/
theorem step_band [Nonempty V] (hf : IsQFree D 3) (ht : 0 < t) (low : energy D t < 1)
    {r k : ℕ} (lo : ∀ i, r ≤ (outN D i).card) (hi : ∀ i, (outN D i).card ≤ r + k)
    (budget : t * Fintype.card V * ((1 + 3 * t) ^ k - 1) ≤ 3 * t + 2) :
    One D t := by
  by_contra fail
  let c : ℝ := 1 / (1 + 3 * t) ^ (r + k)
  have cp : 0 < c := by unfold c; positivity
  have ge : 1 ≤ 1 + 3 * t := by linarith
  have fl (i) : c ≤ fee D t i :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ ge (hi i))
  have upper (i) : fee D t i - c ≤ ((1 + 3 * t) ^ k - 1) * c := by
    have e : ((1 + 3 * t) ^ k - 1) * c = 1 / (1 + 3 * t) ^ r - c := by
      unfold c
      rw [pow_add]
      field_simp
    rw [e]
    exact sub_le_sub (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ ge (lo i))) le_rfl
  have bound := sum_le_sum (s := univ) fun i _ => upper i
  rw [sum_const,card_univ,nsmul_eq_mul] at bound
  linarith only [spread fail hf ht (dense ht low) cp fl,
    mul_le_mul_of_nonneg_left bound ht.le,mul_le_mul_of_nonneg_right budget cp.le]

theorem step_regular [Nonempty V] (hf : IsQFree D 3) (ht : 0 < t) (low : energy D t < 1)
    {r : ℕ} (reg : ∀ i, (outN D i).card = r) : One D t := by
  apply step_band hf ht low (r := r) (k := 0) (fun i => (reg i).ge) (fun i => (reg i).le)
  rw [pow_zero,sub_self,mul_zero]
  positivity

def Rule (ε : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (D : V → V → Prop)
    [DecidableRel D] (t : ℝ), 0 < t → t < ε → IsQFree D 3 →
      One D t

def Batches (ε : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (D : V → V → Prop)
    [DecidableRel D] (t : ℝ), 0 < t → t < ε → IsQFree D 3 →
      1 < Fintype.card V → Step D t

theorem Rule.batches {ε : ℝ} (h : Rule ε) : Batches ε := by
  intro U _ _ _ E _ u pos small free large
  exact (h U E u pos small free).step free large

theorem rule_of_ch (ch : CaccettaHaggkvistFixedQ 3) (ε : ℝ) : Rule ε := by
  have q : ShortArc.Literal := by
    intro G n r hn hr loop deg bd
    by_cases le : n ≤ 2 * r
    · exact ch_q_le_two hn hr loop deg le
    have h : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
    obtain ⟨l,hc,sz⟩ := ch n r G hn hr bd loop deg
    exact ⟨l,hc,sz.trans h⟩
  intro U _ _ _ G _ t ht _ hf
  let b := fee G t
  let B := ∑ i, b i
  have bp (i) : 0 < b i := fee_pos ht i
  have p : 0 < B := sum_pos (fun i _ => bp i) univ_nonempty
  obtain ⟨i,hi⟩ := probability (by norm_num : (0:ℝ) ≤ 1/3)
    (ShortArc.literal_iff_bound.mp q) (isQFree_revAdj hf) (w := fun j => b j / B)
    (fun j => (div_pos (bp j) p).le) (by rw [← sum_div]; exact div_self p.ne')
  rw [← sum_div,div_le_iff₀ p] at hi
  change inLoad G b i ≤ _ at hi
  use i
  change 3 * t * inLoad G b i ≤ t * B + b i
  linarith only [bp i,mul_le_mul_of_nonneg_left hi ht.le]

end Peel

end
end LeanCH.DirectCapstone.SquareLift

namespace LeanCH.DirectCapstone
open SquareLift

/-- It suffices to establish the deletion rule at arbitrarily small
positive rates in one uniform interval. -/
theorem literal_CH3_iff_batch_deletion {ε : ℝ} (hp : 0 < ε) :
    CaccettaHaggkvistFixedQ 3 ↔ Peel.Batches ε := by
  refine ⟨fun h => (Peel.rule_of_ch h ε).batches,?_⟩
  classical
  intro rule
  by_contra bad
  obtain ⟨t,ht,lt,U,_,_,G,_,hf,low⟩ := Peel.start bad hp
  obtain ⟨V,_,_,_,D,_,free,s⟩ := Peel.descend hf ht low
  exact s.2 (rule V D t ht lt free (s.large free ht))

/-- The stronger demand for just one vertex is also equivalent. -/
theorem literal_CH3_iff_deletion_rule {ε : ℝ} (hp : 0 < ε) :
    CaccettaHaggkvistFixedQ 3 ↔ Peel.Rule ε :=
  ⟨fun h => Peel.rule_of_ch h ε,
    fun h => (literal_CH3_iff_batch_deletion hp).mpr h.batches⟩

end LeanCH.DirectCapstone
