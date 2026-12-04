import checkpoints.flag_sos_20261202.FlagSOSN6T4_17_50Data

/-! Pure-kernel `evalFast6_T4_17_50_Mask < 0` verification, part 1 (`idx ∈ [1650, 3300)`). -/

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace LeanCH.FlagSOS

private lemma eval6_T4_17_50_p1_c0 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1650 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c1 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1675 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c2 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1700 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c3 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1725 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c4 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1750 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c5 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1775 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c6 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1800 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c7 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1825 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c8 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1850 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c9 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1875 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c10 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1900 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c11 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1925 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c12 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1950 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c13 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (1975 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c14 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2000 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c15 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2025 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c16 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2050 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c17 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2075 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c18 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2100 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c19 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2125 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c20 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2150 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c21 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2175 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c22 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2200 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c23 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2225 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c24 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2250 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c25 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2275 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c26 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2300 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c27 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2325 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c28 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2350 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c29 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2375 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c30 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2400 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c31 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2425 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c32 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2450 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c33 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2475 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c34 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2500 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c35 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2525 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c36 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2550 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c37 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2575 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c38 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2600 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c39 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2625 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c40 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2650 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c41 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2675 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c42 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2700 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c43 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2725 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c44 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2750 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c45 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2775 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c46 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2800 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c47 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2825 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c48 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2850 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c49 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2875 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c50 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2900 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c51 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2925 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c52 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2950 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c53 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (2975 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c54 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3000 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c55 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3025 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c56 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3050 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c57 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3075 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c58 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3100 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c59 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3125 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c60 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3150 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c61 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3175 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c62 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3200 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c63 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3225 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c64 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3250 + d)) < 0)) = true := by decide
private lemma eval6_T4_17_50_p1_c65 :
    (List.range 25).all (fun d => decide (evalFast6_T4_17_50_Mask (canon6Tree.get (3275 + d)) < 0)) = true := by decide

theorem evalFast6_T4_17_50_Mask_part1 (idx : Nat) (hlo : 1650 ≤ idx) (hhi : idx < 3300) :
    evalFast6_T4_17_50_Mask (canon6Tree.get idx) < 0 := by
  have hdiv : (idx - 1650) / 25 < 66 := by omega
  interval_cases hq : (idx - 1650) / 25
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c0 ((idx - 1650) % 25) hm)
    have heq : 1650 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c1 ((idx - 1650) % 25) hm)
    have heq : 1675 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c2 ((idx - 1650) % 25) hm)
    have heq : 1700 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c3 ((idx - 1650) % 25) hm)
    have heq : 1725 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c4 ((idx - 1650) % 25) hm)
    have heq : 1750 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c5 ((idx - 1650) % 25) hm)
    have heq : 1775 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c6 ((idx - 1650) % 25) hm)
    have heq : 1800 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c7 ((idx - 1650) % 25) hm)
    have heq : 1825 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c8 ((idx - 1650) % 25) hm)
    have heq : 1850 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c9 ((idx - 1650) % 25) hm)
    have heq : 1875 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c10 ((idx - 1650) % 25) hm)
    have heq : 1900 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c11 ((idx - 1650) % 25) hm)
    have heq : 1925 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c12 ((idx - 1650) % 25) hm)
    have heq : 1950 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c13 ((idx - 1650) % 25) hm)
    have heq : 1975 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c14 ((idx - 1650) % 25) hm)
    have heq : 2000 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c15 ((idx - 1650) % 25) hm)
    have heq : 2025 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c16 ((idx - 1650) % 25) hm)
    have heq : 2050 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c17 ((idx - 1650) % 25) hm)
    have heq : 2075 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c18 ((idx - 1650) % 25) hm)
    have heq : 2100 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c19 ((idx - 1650) % 25) hm)
    have heq : 2125 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c20 ((idx - 1650) % 25) hm)
    have heq : 2150 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c21 ((idx - 1650) % 25) hm)
    have heq : 2175 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c22 ((idx - 1650) % 25) hm)
    have heq : 2200 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c23 ((idx - 1650) % 25) hm)
    have heq : 2225 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c24 ((idx - 1650) % 25) hm)
    have heq : 2250 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c25 ((idx - 1650) % 25) hm)
    have heq : 2275 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c26 ((idx - 1650) % 25) hm)
    have heq : 2300 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c27 ((idx - 1650) % 25) hm)
    have heq : 2325 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c28 ((idx - 1650) % 25) hm)
    have heq : 2350 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c29 ((idx - 1650) % 25) hm)
    have heq : 2375 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c30 ((idx - 1650) % 25) hm)
    have heq : 2400 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c31 ((idx - 1650) % 25) hm)
    have heq : 2425 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c32 ((idx - 1650) % 25) hm)
    have heq : 2450 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c33 ((idx - 1650) % 25) hm)
    have heq : 2475 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c34 ((idx - 1650) % 25) hm)
    have heq : 2500 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c35 ((idx - 1650) % 25) hm)
    have heq : 2525 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c36 ((idx - 1650) % 25) hm)
    have heq : 2550 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c37 ((idx - 1650) % 25) hm)
    have heq : 2575 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c38 ((idx - 1650) % 25) hm)
    have heq : 2600 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c39 ((idx - 1650) % 25) hm)
    have heq : 2625 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c40 ((idx - 1650) % 25) hm)
    have heq : 2650 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c41 ((idx - 1650) % 25) hm)
    have heq : 2675 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c42 ((idx - 1650) % 25) hm)
    have heq : 2700 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c43 ((idx - 1650) % 25) hm)
    have heq : 2725 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c44 ((idx - 1650) % 25) hm)
    have heq : 2750 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c45 ((idx - 1650) % 25) hm)
    have heq : 2775 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c46 ((idx - 1650) % 25) hm)
    have heq : 2800 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c47 ((idx - 1650) % 25) hm)
    have heq : 2825 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c48 ((idx - 1650) % 25) hm)
    have heq : 2850 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c49 ((idx - 1650) % 25) hm)
    have heq : 2875 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c50 ((idx - 1650) % 25) hm)
    have heq : 2900 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c51 ((idx - 1650) % 25) hm)
    have heq : 2925 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c52 ((idx - 1650) % 25) hm)
    have heq : 2950 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c53 ((idx - 1650) % 25) hm)
    have heq : 2975 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c54 ((idx - 1650) % 25) hm)
    have heq : 3000 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c55 ((idx - 1650) % 25) hm)
    have heq : 3025 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c56 ((idx - 1650) % 25) hm)
    have heq : 3050 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c57 ((idx - 1650) % 25) hm)
    have heq : 3075 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c58 ((idx - 1650) % 25) hm)
    have heq : 3100 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c59 ((idx - 1650) % 25) hm)
    have heq : 3125 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c60 ((idx - 1650) % 25) hm)
    have heq : 3150 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c61 ((idx - 1650) % 25) hm)
    have heq : 3175 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c62 ((idx - 1650) % 25) hm)
    have heq : 3200 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c63 ((idx - 1650) % 25) hm)
    have heq : 3225 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c64 ((idx - 1650) % 25) hm)
    have heq : 3250 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1
  · have hm : (idx - 1650) % 25 < 25 := by omega
    have h1 := of_decide_eq_true (forall_lt_of_range_all eval6_T4_17_50_p1_c65 ((idx - 1650) % 25) hm)
    have heq : 3275 + (idx - 1650) % 25 = idx := by omega
    rw [heq] at h1
    exact h1

end LeanCH.FlagSOS
