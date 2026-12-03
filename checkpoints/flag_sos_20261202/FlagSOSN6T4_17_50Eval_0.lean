import checkpoints.flag_sos_20261202.FlagSOSN6T4_17_50Data

/-! Pure-kernel `evalFast6_T4_17_50_Mask < 0` verification, part 0 (`idx ∈ [0, 1650)`). -/

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace LeanCH.FlagSOS

private lemma eval6_T4_17_50_p0_c0 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (0 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c1 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (25 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c2 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (50 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c3 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (75 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c4 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (100 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c5 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (125 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c6 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (150 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c7 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (175 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c8 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (200 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c9 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (225 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c10 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (250 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c11 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (275 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c12 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (300 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c13 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (325 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c14 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (350 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c15 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (375 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c16 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (400 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c17 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (425 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c18 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (450 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c19 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (475 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c20 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (500 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c21 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (525 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c22 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (550 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c23 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (575 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c24 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (600 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c25 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (625 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c26 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (650 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c27 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (675 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c28 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (700 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c29 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (725 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c30 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (750 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c31 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (775 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c32 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (800 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c33 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (825 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c34 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (850 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c35 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (875 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c36 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (900 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c37 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (925 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c38 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (950 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c39 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (975 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c40 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1000 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c41 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1025 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c42 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1050 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c43 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1075 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c44 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1100 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c45 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1125 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c46 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1150 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c47 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1175 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c48 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1200 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c49 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1225 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c50 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1250 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c51 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1275 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c52 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1300 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c53 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1325 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c54 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1350 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c55 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1375 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c56 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1400 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c57 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1425 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c58 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1450 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c59 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1475 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c60 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1500 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c61 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1525 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c62 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1550 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c63 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1575 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c64 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1600 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p0_c65 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1625 + d)) < 0)) = true := by decide

theorem evalFast6_T4_17_50_Mask_part0 (idx : Nat) (hlo : 0 ≤ idx) (hhi : idx < 1650) :
    evalFast6_T4_17_50_Mask (canon6Tree.get idx) < 0 := by
  have hdiv : (idx - 0) / 25 < 66 := by omega
  interval_cases hq : (idx - 0) / 25
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c0 ((idx - 0) % 25) hm)
    have heq : 0 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c1 ((idx - 0) % 25) hm)
    have heq : 25 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c2 ((idx - 0) % 25) hm)
    have heq : 50 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c3 ((idx - 0) % 25) hm)
    have heq : 75 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c4 ((idx - 0) % 25) hm)
    have heq : 100 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c5 ((idx - 0) % 25) hm)
    have heq : 125 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c6 ((idx - 0) % 25) hm)
    have heq : 150 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c7 ((idx - 0) % 25) hm)
    have heq : 175 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c8 ((idx - 0) % 25) hm)
    have heq : 200 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c9 ((idx - 0) % 25) hm)
    have heq : 225 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c10 ((idx - 0) % 25) hm)
    have heq : 250 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c11 ((idx - 0) % 25) hm)
    have heq : 275 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c12 ((idx - 0) % 25) hm)
    have heq : 300 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c13 ((idx - 0) % 25) hm)
    have heq : 325 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c14 ((idx - 0) % 25) hm)
    have heq : 350 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c15 ((idx - 0) % 25) hm)
    have heq : 375 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c16 ((idx - 0) % 25) hm)
    have heq : 400 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c17 ((idx - 0) % 25) hm)
    have heq : 425 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c18 ((idx - 0) % 25) hm)
    have heq : 450 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c19 ((idx - 0) % 25) hm)
    have heq : 475 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c20 ((idx - 0) % 25) hm)
    have heq : 500 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c21 ((idx - 0) % 25) hm)
    have heq : 525 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c22 ((idx - 0) % 25) hm)
    have heq : 550 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c23 ((idx - 0) % 25) hm)
    have heq : 575 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c24 ((idx - 0) % 25) hm)
    have heq : 600 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c25 ((idx - 0) % 25) hm)
    have heq : 625 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c26 ((idx - 0) % 25) hm)
    have heq : 650 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c27 ((idx - 0) % 25) hm)
    have heq : 675 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c28 ((idx - 0) % 25) hm)
    have heq : 700 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c29 ((idx - 0) % 25) hm)
    have heq : 725 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c30 ((idx - 0) % 25) hm)
    have heq : 750 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c31 ((idx - 0) % 25) hm)
    have heq : 775 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c32 ((idx - 0) % 25) hm)
    have heq : 800 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c33 ((idx - 0) % 25) hm)
    have heq : 825 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c34 ((idx - 0) % 25) hm)
    have heq : 850 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c35 ((idx - 0) % 25) hm)
    have heq : 875 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c36 ((idx - 0) % 25) hm)
    have heq : 900 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c37 ((idx - 0) % 25) hm)
    have heq : 925 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c38 ((idx - 0) % 25) hm)
    have heq : 950 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c39 ((idx - 0) % 25) hm)
    have heq : 975 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c40 ((idx - 0) % 25) hm)
    have heq : 1000 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c41 ((idx - 0) % 25) hm)
    have heq : 1025 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c42 ((idx - 0) % 25) hm)
    have heq : 1050 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c43 ((idx - 0) % 25) hm)
    have heq : 1075 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c44 ((idx - 0) % 25) hm)
    have heq : 1100 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c45 ((idx - 0) % 25) hm)
    have heq : 1125 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c46 ((idx - 0) % 25) hm)
    have heq : 1150 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c47 ((idx - 0) % 25) hm)
    have heq : 1175 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c48 ((idx - 0) % 25) hm)
    have heq : 1200 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c49 ((idx - 0) % 25) hm)
    have heq : 1225 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c50 ((idx - 0) % 25) hm)
    have heq : 1250 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c51 ((idx - 0) % 25) hm)
    have heq : 1275 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c52 ((idx - 0) % 25) hm)
    have heq : 1300 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c53 ((idx - 0) % 25) hm)
    have heq : 1325 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c54 ((idx - 0) % 25) hm)
    have heq : 1350 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c55 ((idx - 0) % 25) hm)
    have heq : 1375 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c56 ((idx - 0) % 25) hm)
    have heq : 1400 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c57 ((idx - 0) % 25) hm)
    have heq : 1425 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c58 ((idx - 0) % 25) hm)
    have heq : 1450 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c59 ((idx - 0) % 25) hm)
    have heq : 1475 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c60 ((idx - 0) % 25) hm)
    have heq : 1500 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c61 ((idx - 0) % 25) hm)
    have heq : 1525 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c62 ((idx - 0) % 25) hm)
    have heq : 1550 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c63 ((idx - 0) % 25) hm)
    have heq : 1575 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c64 ((idx - 0) % 25) hm)
    have heq : 1600 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 0) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p0_c65 ((idx - 0) % 25) hm)
    have heq : 1625 + (idx - 0) % 25 = idx := by omega
    rw [heq] at h1
    exact h1

end LeanCH.FlagSOS
