import checkpoints.direct_capstone.DirectCH.ChargeCut

/-! # Exact duality for a nonedge transport with variable vertex weights -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Charge
open Finset UnitLoads
noncomputable section

open SeymourCuts
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {X : V → V → ℝ} {K : ℝ}

private lemma push {ι : Type} [Fintype ι] (p : ι → ℝ) (g : ι → V) (h : V → ℝ) :
    (∑ i, (∑ a, if g a = i then p a else 0) * h i) = ∑ a, p a * h (g a) := by
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

private lemma regroup (D : V → V → Prop) [DecidableRel D] (K : ℝ) (p : Choice V → ℝ)
    (U : V → V → ℝ) :
    (∑ i, ∑ j, (∑ a : Choice V, if a.2.1 = i then p a * K * cut D a j else 0) * U i j) =
    ∑ a, p a * (K * ∑ j, cut D a j * U a.2.1 j) := by
  rw [sum_comm]
  conv_rhs => simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (Choice V))) (t := (univ : Finset V))]
  refine sum_congr rfl fun j _ => ?_
  rw [push (fun a => p a * K * cut D a j) (fun a => a.2.1) (fun i => U i j)]
  simp only [mul_assoc]

theorem Test.balance [Nonempty V] (test : Test D K) (nk : 0 ≤ K) : Balance D K := by
  classical
  obtain ⟨p, np, tot, ok⟩ := test.distribution
  let w (i : V) := ∑ a : Choice V, if a.1 = i then p a else 0
  let d (i : V) := ∑ a : Choice V, if a.2.1 = i then p a * K else 0
  let B (i j : V) := ∑ a : Choice V, if a.2.1 = i then p a * K * cut D a j else 0
  let Z (i j : V) := (if D i j then d i else 0) - B i j
  have eq (i j) : Z i j = ∑ a : Choice V, if a.2.1 = i ∧ j ∈ holes D i ∩ a.2.2
      then p a * K else 0 := by
    have e : (if D i j then d i else 0) =
        ∑ a : Choice V, if a.2.1 = i then p a * K * (if D i j then 1 else 0) else 0 := by
      by_cases u : D i j <;> simp [u, d]
    unfold Z B
    rw [e, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases t : a.2.1 = i
    · simp only [t, ↓reduceIte, true_and, cut]
      split_ifs <;> ring
    simp [t]
  have wsum : ∑ i, w i = 1 := by
    simpa [tot, w] using push p Prod.fst (fun _ => 1)
  have dsum : ∑ i, d i = K := by
    simpa [d, ← sum_mul, tot] using
      push (fun a => p a * K) (fun a => a.2.1) (fun _ => 1)
  have pay (Y : V → V → ℝ) (hy : Admissible Y) (z : V → ℝ) :
      (∑ i, w i * score D Y i i) ≤ ∑ i, ∑ j, B i j * (score D Y i j - z j) := by
    unfold B w
    rw [regroup D K p (fun i j => score D Y i j - z j), push p Prod.fst (fun i => score D Y i i)]
    have h := ok Y hy z
    simp only [scoreCut, mul_sub, sum_sub_distrib] at h
    simp only [mul_sub, sum_sub_distrib]
    exact sub_nonneg.mp h
  have bal (j : V) : ∑ i, B i j = 0 := by
    have h0 : Admissible (fun _ _ : V => 0) := by
      exact ⟨fun _ _ => le_rfl, fun _ _ => rfl, fun v => by simp⟩
    have s (r : ℝ) := pay _ h0 (fun i => if i = j then r else 0)
    have neg := s (-1)
    have pos := s 1
    simp only [score, selectorCost, sum_const_zero, mul_zero, add_zero, sub_zero, zero_sub,
      neg_ite, neg_zero, mul_ite, sum_ite_eq', mem_univ, ↓reduceIte, neg_neg, mul_one, mul_neg,
      sum_neg_distrib, neg_nonneg] at neg pos
    exact le_antisymm pos neg
  refine ⟨w, d, Z, fun i => ?_, wsum, fun i => ?_, dsum, fun i j => ?_,
    fun i j => ?_, fun j => ?_, fun Y hy => ?_⟩
  · exact sum_nonneg fun a _ => by split <;> [exact np a; exact le_rfl]
  · exact sum_nonneg fun a _ => by split <;> [exact mul_nonneg (np a) nk; exact le_rfl]
  · rw [eq]
    exact sum_nonneg fun a _ => by split <;> [exact mul_nonneg (np a) nk; exact le_rfl]
  · rw [eq]
    by_cases e : j ∈ holes D i
    · rw [ite_eq_left e]
      unfold d
      refine sum_le_sum fun a _ => ?_
      have k := mul_nonneg (np a) nk
      by_cases t : a.2.1 = i <;> by_cases u : j ∈ a.2.2 <;> simp [t, e, u, k]
    simp [e]
  · simpa only [Z, sub_sub_cancel] using bal j
  simpa only [Pi.zero_apply, sub_zero, Z, sub_sub_cancel] using pay Y hy 0

theorem balance_iff [Nonempty V] (nk : 0 ≤ K) : Balance D K ↔ Test D K :=
  ⟨Balance.test, fun h => h.balance nk⟩

end
end LeanCH.DirectCapstone.Charge
