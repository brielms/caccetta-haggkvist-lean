import checkpoints.flag_sos_20261202.FlagSOSN6T4_17_50Data

/-! Pure-kernel `evalFast6_T4_17_50_Mask < 0` verification, part 2 (`idx ∈ [3300, 4950)`). -/

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace LeanCH.FlagSOS

private lemma eval6_T4_17_50_p2_c0 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3300 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c1 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3325 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c2 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3350 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c3 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3375 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c4 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3400 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c5 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3425 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c6 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3450 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c7 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3475 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c8 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3500 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c9 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3525 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c10 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3550 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c11 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3575 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c12 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3600 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c13 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3625 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c14 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3650 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c15 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3675 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c16 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3700 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c17 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3725 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c18 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3750 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c19 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3775 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c20 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3800 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c21 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3825 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c22 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3850 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c23 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3875 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c24 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3900 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c25 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3925 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c26 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3950 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c27 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3975 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c28 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4000 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c29 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4025 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c30 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4050 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c31 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4075 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c32 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4100 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c33 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4125 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c34 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4150 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c35 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4175 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c36 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4200 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c37 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4225 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c38 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4250 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c39 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4275 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c40 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4300 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c41 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4325 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c42 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4350 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c43 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4375 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c44 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4400 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c45 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4425 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c46 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4450 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c47 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4475 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c48 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4500 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c49 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4525 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c50 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4550 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c51 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4575 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c52 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4600 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c53 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4625 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c54 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4650 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c55 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4675 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c56 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4700 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c57 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4725 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c58 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4750 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c59 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4775 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c60 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4800 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c61 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4825 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c62 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4850 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c63 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4875 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c64 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4900 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p2_c65 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (4925 + d)) < 0)) = true := by decide

theorem evalFast6_T4_17_50_Mask_part2 (idx : Nat) (hlo : 3300 ≤ idx) (hhi : idx < 4950) :
    evalFast6_T4_17_50_Mask (canon6Tree.get idx) < 0 := by
  have hdiv : (idx - 3300) / 25 < 66 := by omega
  interval_cases hq : (idx - 3300) / 25
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c0 ((idx - 3300) % 25) hm)
    have heq : 3300 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c1 ((idx - 3300) % 25) hm)
    have heq : 3325 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c2 ((idx - 3300) % 25) hm)
    have heq : 3350 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c3 ((idx - 3300) % 25) hm)
    have heq : 3375 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c4 ((idx - 3300) % 25) hm)
    have heq : 3400 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c5 ((idx - 3300) % 25) hm)
    have heq : 3425 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c6 ((idx - 3300) % 25) hm)
    have heq : 3450 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c7 ((idx - 3300) % 25) hm)
    have heq : 3475 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c8 ((idx - 3300) % 25) hm)
    have heq : 3500 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c9 ((idx - 3300) % 25) hm)
    have heq : 3525 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c10 ((idx - 3300) % 25) hm)
    have heq : 3550 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c11 ((idx - 3300) % 25) hm)
    have heq : 3575 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c12 ((idx - 3300) % 25) hm)
    have heq : 3600 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c13 ((idx - 3300) % 25) hm)
    have heq : 3625 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c14 ((idx - 3300) % 25) hm)
    have heq : 3650 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c15 ((idx - 3300) % 25) hm)
    have heq : 3675 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c16 ((idx - 3300) % 25) hm)
    have heq : 3700 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c17 ((idx - 3300) % 25) hm)
    have heq : 3725 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c18 ((idx - 3300) % 25) hm)
    have heq : 3750 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c19 ((idx - 3300) % 25) hm)
    have heq : 3775 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c20 ((idx - 3300) % 25) hm)
    have heq : 3800 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c21 ((idx - 3300) % 25) hm)
    have heq : 3825 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c22 ((idx - 3300) % 25) hm)
    have heq : 3850 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c23 ((idx - 3300) % 25) hm)
    have heq : 3875 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c24 ((idx - 3300) % 25) hm)
    have heq : 3900 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c25 ((idx - 3300) % 25) hm)
    have heq : 3925 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c26 ((idx - 3300) % 25) hm)
    have heq : 3950 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c27 ((idx - 3300) % 25) hm)
    have heq : 3975 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c28 ((idx - 3300) % 25) hm)
    have heq : 4000 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c29 ((idx - 3300) % 25) hm)
    have heq : 4025 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c30 ((idx - 3300) % 25) hm)
    have heq : 4050 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c31 ((idx - 3300) % 25) hm)
    have heq : 4075 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c32 ((idx - 3300) % 25) hm)
    have heq : 4100 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c33 ((idx - 3300) % 25) hm)
    have heq : 4125 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c34 ((idx - 3300) % 25) hm)
    have heq : 4150 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c35 ((idx - 3300) % 25) hm)
    have heq : 4175 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c36 ((idx - 3300) % 25) hm)
    have heq : 4200 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c37 ((idx - 3300) % 25) hm)
    have heq : 4225 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c38 ((idx - 3300) % 25) hm)
    have heq : 4250 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c39 ((idx - 3300) % 25) hm)
    have heq : 4275 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c40 ((idx - 3300) % 25) hm)
    have heq : 4300 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c41 ((idx - 3300) % 25) hm)
    have heq : 4325 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c42 ((idx - 3300) % 25) hm)
    have heq : 4350 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c43 ((idx - 3300) % 25) hm)
    have heq : 4375 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c44 ((idx - 3300) % 25) hm)
    have heq : 4400 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c45 ((idx - 3300) % 25) hm)
    have heq : 4425 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c46 ((idx - 3300) % 25) hm)
    have heq : 4450 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c47 ((idx - 3300) % 25) hm)
    have heq : 4475 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c48 ((idx - 3300) % 25) hm)
    have heq : 4500 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c49 ((idx - 3300) % 25) hm)
    have heq : 4525 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c50 ((idx - 3300) % 25) hm)
    have heq : 4550 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c51 ((idx - 3300) % 25) hm)
    have heq : 4575 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c52 ((idx - 3300) % 25) hm)
    have heq : 4600 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c53 ((idx - 3300) % 25) hm)
    have heq : 4625 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c54 ((idx - 3300) % 25) hm)
    have heq : 4650 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c55 ((idx - 3300) % 25) hm)
    have heq : 4675 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c56 ((idx - 3300) % 25) hm)
    have heq : 4700 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c57 ((idx - 3300) % 25) hm)
    have heq : 4725 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c58 ((idx - 3300) % 25) hm)
    have heq : 4750 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c59 ((idx - 3300) % 25) hm)
    have heq : 4775 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c60 ((idx - 3300) % 25) hm)
    have heq : 4800 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c61 ((idx - 3300) % 25) hm)
    have heq : 4825 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c62 ((idx - 3300) % 25) hm)
    have heq : 4850 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c63 ((idx - 3300) % 25) hm)
    have heq : 4875 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c64 ((idx - 3300) % 25) hm)
    have heq : 4900 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 3300) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p2_c65 ((idx - 3300) % 25) hm)
    have heq : 4925 + (idx - 3300) % 25 = idx := by omega
    rw [heq] at h1
    exact h1

end LeanCH.FlagSOS
