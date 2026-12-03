import checkpoints.flag_sos_20261202.FlagSOSN6T4_17_50Data

/-! Pure-kernel `evalFast6_T4_17_50_Mask < 0` verification, part 3 (`idx ∈ [4950, 6583)`). -/

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace LeanCH.FlagSOS

private lemma eval6_T4_17_50_p3_c0 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4950 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c1 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4975 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c2 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5000 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c3 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5025 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c4 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5050 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c5 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5075 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c6 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5100 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c7 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5125 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c8 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5150 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c9 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5175 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c10 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5200 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c11 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5225 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c12 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5250 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c13 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5275 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c14 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5300 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c15 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5325 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c16 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5350 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c17 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5375 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c18 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5400 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c19 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5425 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c20 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5450 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c21 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5475 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c22 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5500 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c23 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5525 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c24 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5550 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c25 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5575 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c26 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5600 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c27 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5625 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c28 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5650 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c29 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5675 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c30 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5700 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c31 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5725 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c32 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5750 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c33 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5775 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c34 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5800 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c35 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5825 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c36 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5850 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c37 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5875 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c38 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5900 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c39 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5925 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c40 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5950 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c41 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (5975 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c42 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6000 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c43 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6025 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c44 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6050 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c45 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6075 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c46 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6100 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c47 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6125 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c48 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6150 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c49 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6175 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c50 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6200 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c51 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6225 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c52 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6250 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c53 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6275 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c54 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6300 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c55 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6325 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c56 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6350 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c57 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6375 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c58 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6400 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c59 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6425 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c60 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6450 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c61 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6475 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c62 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6500 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c63 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6525 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c64 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6550 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p3_c65 :
    (List.range 8).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (6575 + d)) < 0)) = true := by decide

theorem evalFast6_T4_17_50_Mask_part3 (idx : Nat) (hlo : 4950 ≤ idx) (hhi : idx < 6583) :
    evalFast6_T4_17_50_Mask (canon6Tree.get idx) < 0 := by
  have hdiv : (idx - 4950) / 25 < 66 := by omega
  interval_cases hq : (idx - 4950) / 25
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c0 ((idx - 4950) % 25) hm)
    have heq : 4950 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c1 ((idx - 4950) % 25) hm)
    have heq : 4975 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c2 ((idx - 4950) % 25) hm)
    have heq : 5000 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c3 ((idx - 4950) % 25) hm)
    have heq : 5025 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c4 ((idx - 4950) % 25) hm)
    have heq : 5050 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c5 ((idx - 4950) % 25) hm)
    have heq : 5075 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c6 ((idx - 4950) % 25) hm)
    have heq : 5100 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c7 ((idx - 4950) % 25) hm)
    have heq : 5125 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c8 ((idx - 4950) % 25) hm)
    have heq : 5150 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c9 ((idx - 4950) % 25) hm)
    have heq : 5175 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c10 ((idx - 4950) % 25) hm)
    have heq : 5200 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c11 ((idx - 4950) % 25) hm)
    have heq : 5225 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c12 ((idx - 4950) % 25) hm)
    have heq : 5250 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c13 ((idx - 4950) % 25) hm)
    have heq : 5275 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c14 ((idx - 4950) % 25) hm)
    have heq : 5300 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c15 ((idx - 4950) % 25) hm)
    have heq : 5325 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c16 ((idx - 4950) % 25) hm)
    have heq : 5350 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c17 ((idx - 4950) % 25) hm)
    have heq : 5375 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c18 ((idx - 4950) % 25) hm)
    have heq : 5400 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c19 ((idx - 4950) % 25) hm)
    have heq : 5425 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c20 ((idx - 4950) % 25) hm)
    have heq : 5450 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c21 ((idx - 4950) % 25) hm)
    have heq : 5475 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c22 ((idx - 4950) % 25) hm)
    have heq : 5500 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c23 ((idx - 4950) % 25) hm)
    have heq : 5525 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c24 ((idx - 4950) % 25) hm)
    have heq : 5550 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c25 ((idx - 4950) % 25) hm)
    have heq : 5575 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c26 ((idx - 4950) % 25) hm)
    have heq : 5600 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c27 ((idx - 4950) % 25) hm)
    have heq : 5625 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c28 ((idx - 4950) % 25) hm)
    have heq : 5650 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c29 ((idx - 4950) % 25) hm)
    have heq : 5675 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c30 ((idx - 4950) % 25) hm)
    have heq : 5700 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c31 ((idx - 4950) % 25) hm)
    have heq : 5725 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c32 ((idx - 4950) % 25) hm)
    have heq : 5750 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c33 ((idx - 4950) % 25) hm)
    have heq : 5775 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c34 ((idx - 4950) % 25) hm)
    have heq : 5800 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c35 ((idx - 4950) % 25) hm)
    have heq : 5825 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c36 ((idx - 4950) % 25) hm)
    have heq : 5850 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c37 ((idx - 4950) % 25) hm)
    have heq : 5875 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c38 ((idx - 4950) % 25) hm)
    have heq : 5900 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c39 ((idx - 4950) % 25) hm)
    have heq : 5925 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c40 ((idx - 4950) % 25) hm)
    have heq : 5950 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c41 ((idx - 4950) % 25) hm)
    have heq : 5975 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c42 ((idx - 4950) % 25) hm)
    have heq : 6000 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c43 ((idx - 4950) % 25) hm)
    have heq : 6025 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c44 ((idx - 4950) % 25) hm)
    have heq : 6050 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c45 ((idx - 4950) % 25) hm)
    have heq : 6075 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c46 ((idx - 4950) % 25) hm)
    have heq : 6100 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c47 ((idx - 4950) % 25) hm)
    have heq : 6125 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c48 ((idx - 4950) % 25) hm)
    have heq : 6150 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c49 ((idx - 4950) % 25) hm)
    have heq : 6175 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c50 ((idx - 4950) % 25) hm)
    have heq : 6200 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c51 ((idx - 4950) % 25) hm)
    have heq : 6225 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c52 ((idx - 4950) % 25) hm)
    have heq : 6250 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c53 ((idx - 4950) % 25) hm)
    have heq : 6275 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c54 ((idx - 4950) % 25) hm)
    have heq : 6300 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c55 ((idx - 4950) % 25) hm)
    have heq : 6325 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c56 ((idx - 4950) % 25) hm)
    have heq : 6350 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c57 ((idx - 4950) % 25) hm)
    have heq : 6375 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c58 ((idx - 4950) % 25) hm)
    have heq : 6400 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c59 ((idx - 4950) % 25) hm)
    have heq : 6425 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c60 ((idx - 4950) % 25) hm)
    have heq : 6450 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c61 ((idx - 4950) % 25) hm)
    have heq : 6475 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c62 ((idx - 4950) % 25) hm)
    have heq : 6500 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c63 ((idx - 4950) % 25) hm)
    have heq : 6525 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c64 ((idx - 4950) % 25) hm)
    have heq : 6550 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 4950) % 25 < 8 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p3_c65 ((idx - 4950) % 25) hm)
    have heq : 6575 + (idx - 4950) % 25 = idx := by omega
    rw [heq] at h1
    exact h1

end LeanCH.FlagSOS
