import checkpoints.dist_flag_n4_20261203.DistFlagN4Base
import checkpoints.dist_flag_n4_20261203.DistFlagN4_q4Data
import checkpoints.dist_flag_n4_20261203.DistFlagN4_q4Eval_0
import checkpoints.dist_flag_n4_20261203.DistFlagN4_q4Eval_1
import checkpoints.dist_flag_n4_20261203.DistFlagN4_q4Eval_2
import checkpoints.dist_flag_n4_20261203.DistFlagN4_q4Eval_3
import checkpoints.dist_flag_n4_20261203.DistFlagN4_q4Eval_4
import checkpoints.dist_flag_n4_20261203.DistFlagN4_q4Eval_5
import checkpoints.dist_flag_n4_20261203.DistFlagN4_q4Eval_6
import checkpoints.dist_flag_n4_20261203.DistFlagN4_q4Eval_7

/-!
# Exact Finite-`n` Zero-Blowup `N = 4` Layered-Ball Distance Bound for `q = 4` (`α = 21/80 = 0.26250`)
-/

namespace LeanCH.DistFlagN4

private lemma list_all_of_chunks {α : Type*} (l : List α) (P : α → Bool) :
    ∀ (lo : ℕ) (chunks : List ℕ),
      lo + chunks.sum ≥ l.length →
      (∀ i (hi : i < chunks.length),
        ((l.drop (lo + (chunks.take i).sum)).take chunks[i]).all P = true) →
      (l.drop lo).all P = true := by
  intro lo chunks
  induction chunks generalizing lo with
  | nil =>
    intro hlen _
    simp only [List.sum_nil, Nat.add_zero] at hlen
    rw [List.drop_eq_nil_of_le hlen]; rfl
  | cons c cs ih =>
    intro hlen hchunks
    have h0 := hchunks 0 (by simp)
    simp only [List.take_zero, List.sum_nil, Nat.add_zero, List.getElem_cons_zero] at h0
    have hrest : (l.drop (lo + c)).all P = true := by
      apply ih (lo + c)
      · simp only [List.sum_cons] at hlen; omega
      · intro i hi
        have h1 := hchunks (i + 1) (by simp; omega)
        simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ] at h1
        simpa only [Nat.add_assoc] using h1
    have hsplit : l.drop lo = (l.drop lo).take c ++ l.drop (lo + c) := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [hsplit, List.all_append, h0, hrest]; rfl

private theorem check_p01_0_0 :
    (validFlagsFor (0, 0)).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (0, 0) f.1 f.2) = true := by
  have h := list_all_of_chunks (validFlagsFor (0, 0)) (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (0, 0) f.1 f.2) 0 [5, 6] (by decide) ?_
  · simpa using h
  · intro i hi
    simp at hi
    interval_cases i
    · exact eval4_p0_c0
    · exact eval4_p0_c1

private theorem check_p01_1_4 :
    (validFlagsFor (1, 4)).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by
  have h := list_all_of_chunks (validFlagsFor (1, 4)) (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) 0 [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 3, 5, 4] (by decide) ?_
  · simpa using h
  · intro i hi
    simp at hi
    interval_cases i
    · exact eval4_p0_c2
    · exact eval4_p0_c3
    · exact eval4_p0_c4
    · exact eval4_p0_c5
    · exact eval4_p0_c6
    · exact eval4_p0_c7
    · exact eval4_p0_c8
    · exact eval4_p0_c9
    · exact eval4_p0_c10
    · exact eval4_p0_c11
    · exact eval4_p0_c12
    · exact eval4_p1_c0
    · exact eval4_p1_c1
    · exact eval4_p1_c2
    · exact eval4_p1_c3
    · exact eval4_p1_c4
    · exact eval4_p1_c5
    · exact eval4_p1_c6
    · exact eval4_p1_c7
    · exact eval4_p1_c8
    · exact eval4_p1_c9
    · exact eval4_p1_c10
    · exact eval4_p1_c11
    · exact eval4_p2_c0
    · exact eval4_p2_c1
    · exact eval4_p2_c2
    · exact eval4_p2_c3
    · exact eval4_p2_c4
    · exact eval4_p2_c5
    · exact eval4_p2_c6
    · exact eval4_p2_c7
    · exact eval4_p2_c8
    · exact eval4_p2_c9
    · exact eval4_p2_c10
    · exact eval4_p2_c11
    · exact eval4_p2_c12
    · exact eval4_p2_c13
    · exact eval4_p3_c0
    · exact eval4_p3_c1
    · exact eval4_p3_c2
    · exact eval4_p3_c3
    · exact eval4_p3_c4
    · exact eval4_p3_c5
    · exact eval4_p3_c6
    · exact eval4_p3_c7
    · exact eval4_p3_c8
    · exact eval4_p3_c9
    · exact eval4_p3_c10
    · exact eval4_p3_c11
    · exact eval4_p3_c12
    · exact eval4_p3_c13
    · exact eval4_p3_c14
    · exact eval4_p3_c15
    · exact eval4_p3_c16
    · exact eval4_p3_c17
    · exact eval4_p3_c18
    · exact eval4_p3_c19
    · exact eval4_p3_c20
    · exact eval4_p4_c0
    · exact eval4_p4_c1
    · exact eval4_p4_c2
    · exact eval4_p4_c3
    · exact eval4_p4_c4
    · exact eval4_p4_c5

private theorem check_p01_2_3 :
    (validFlagsFor (2, 3)).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by
  have h := list_all_of_chunks (validFlagsFor (2, 3)) (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) 0 [13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 7, 1, 1, 2, 3, 2, 2, 4, 4, 8] (by decide) ?_
  · simpa using h
  · intro i hi
    simp at hi
    interval_cases i
    · exact eval4_p4_c6
    · exact eval4_p4_c7
    · exact eval4_p4_c8
    · exact eval4_p4_c9
    · exact eval4_p4_c10
    · exact eval4_p4_c11
    · exact eval4_p4_c12
    · exact eval4_p4_c13
    · exact eval4_p4_c14
    · exact eval4_p4_c15
    · exact eval4_p4_c16
    · exact eval4_p4_c17
    · exact eval4_p5_c0
    · exact eval4_p5_c1
    · exact eval4_p5_c2
    · exact eval4_p5_c3
    · exact eval4_p5_c4
    · exact eval4_p5_c5
    · exact eval4_p5_c6
    · exact eval4_p5_c7
    · exact eval4_p5_c8
    · exact eval4_p5_c9
    · exact eval4_p5_c10
    · exact eval4_p5_c11
    · exact eval4_p5_c12
    · exact eval4_p5_c13
    · exact eval4_p5_c14
    · exact eval4_p5_c15
    · exact eval4_p5_c16
    · exact eval4_p5_c17
    · exact eval4_p6_c0
    · exact eval4_p6_c1
    · exact eval4_p6_c2
    · exact eval4_p6_c3
    · exact eval4_p6_c4
    · exact eval4_p6_c5
    · exact eval4_p6_c6
    · exact eval4_p6_c7
    · exact eval4_p6_c8
    · exact eval4_p6_c9
    · exact eval4_p6_c10
    · exact eval4_p6_c11
    · exact eval4_p6_c12
    · exact eval4_p6_c13
    · exact eval4_p6_c14
    · exact eval4_p6_c15
    · exact eval4_p6_c16
    · exact eval4_p6_c17
    · exact eval4_p6_c18
    · exact eval4_p6_c19
    · exact eval4_p6_c20
    · exact eval4_p6_c21
    · exact eval4_p6_c22
    · exact eval4_p7_c0

private theorem check_p01_2_4 :
    (validFlagsFor (2, 4)).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 4) f.1 f.2) = true := by
  have h := list_all_of_chunks (validFlagsFor (2, 4)) (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 4) f.1 f.2) 0 [26, 1, 2, 1, 1, 12, 2, 3, 2, 5, 3, 2, 10, 6, 9, 8] (by decide) ?_
  · simpa using h
  · intro i hi
    simp at hi
    interval_cases i
    · exact eval4_p7_c1
    · exact eval4_p7_c2
    · exact eval4_p7_c3
    · exact eval4_p7_c4
    · exact eval4_p7_c5
    · exact eval4_p7_c6
    · exact eval4_p7_c7
    · exact eval4_p7_c8
    · exact eval4_p7_c9
    · exact eval4_p7_c10
    · exact eval4_p7_c11
    · exact eval4_p7_c12
    · exact eval4_p7_c13
    · exact eval4_p7_c14
    · exact eval4_p7_c15
    · exact eval4_p7_c16

private theorem check_p01_3_3 :
    (validFlagsFor (3, 3)).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (3, 3) f.1 f.2) = true := by
  have h := list_all_of_chunks (validFlagsFor (3, 3)) (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (3, 3) f.1 f.2) 0 [59, 41] (by decide) ?_
  · simpa using h
  · intro i hi
    simp at hi
    interval_cases i
    · exact eval4_p7_c17
    · exact eval4_p7_c18

private theorem check_p01_3_4 :
    (validFlagsFor (3, 4)).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (3, 4) f.1 f.2) = true := by
  have h := list_all_of_chunks (validFlagsFor (3, 4)) (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (3, 4) f.1 f.2) 0 [96] (by decide) ?_
  · simpa using h
  · intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact eval4_p7_c19

private theorem check_p01_4_4 :
    (validFlagsFor (4, 4)).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (4, 4) f.1 f.2) = true := by
  have h := list_all_of_chunks (validFlagsFor (4, 4)) (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (4, 4) f.1 f.2) 0 [92] (by decide) ?_
  · simpa using h
  · intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact eval4_p7_c20

private theorem checkAllQuads4Fast_q4_21_80 : checkAllQuads4Fast cert_q4_21_80 fastTables_q4_21_80 = true := by
  unfold checkAllQuads4Fast halfValidPairs4
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨check_p01_0_0, check_p01_1_4, check_p01_2_3, check_p01_2_4, check_p01_3_3, check_p01_3_4, check_p01_4_4⟩

theorem checkAllQuads4_q4_21_80 : checkAllQuads4 cert_q4_21_80 = true :=
  checkAllQuads4_of_fast cert_q4_21_80 fastTables_q4_21_80 checkAllPsd_q4_21_80 checkFastTables_q4_21_80 checkAllQuads4Fast_q4_21_80

/-- **Exact finite-`n` `N = 4` zero-blowup `q = 4` theorem (`α = 21/80 = 0.26250`, `n / r ≥ 3.8095`).** -/
theorem dist_flag_q4_21_80 {n r : ℕ} (G : CH.Digraph)
    (hn : 0 < n) (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : 21 * n ≤ 80 * r) :
    CH.HasDirectedCycleAtMost G n 4 :=
  ch_of_distCert4 cert_q4_21_80 checkAllPsd_q4_21_80 checkAllQuads4_q4_21_80 G hn hloop hdeg hbound

end LeanCH.DistFlagN4
