import checkpoints.fisher_ssnc.CdfDistFlagData

/-! Finite triangle bound from the four-label distance certificate. -/

namespace LeanCH.Fisher.CdfFlags
open LeanCH.DistFlagUniv LeanCH.DistFlagN4
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private lemma list_all_of_chunks {α : Type*} (l : List α) (P : α → Bool) :
    ∀ (lo : ℕ) (chunks : List ℕ),
      lo + chunks.sum ≥ l.length →
      (∀ i (hi : i < chunks.length),
        ((l.drop (lo + (chunks.take i).sum)).take chunks[i]).all P = true) →
      (l.drop lo).all P = true := by
  intro lo chunks
  induction chunks generalizing lo with
  | nil => intro hlen _; simp only [List.sum_nil, Nat.add_zero] at hlen; rw [List.drop_eq_nil_of_le hlen]; rfl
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

private theorem eval_q3_h0_c0 : (((validFlagsFor3 (0, 0)).drop 0).take 7).all (fun f => checkFlagSliceQ3 finiteCertificate (0, 0) f.1 f.2) = true := by
  decide +kernel

private theorem check_q3_h0 : (validFlagsFor3 (0, 0)).all (fun f => checkFlagSliceQ3 finiteCertificate (0, 0) f.1 f.2) = true := by
  have h := list_all_of_chunks (validFlagsFor3 (0, 0)) (fun f => checkFlagSliceQ3 finiteCertificate (0, 0) f.1 f.2) 0 [7] (by decide) ?_
  · simpa using h
  · intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact eval_q3_h0_c0

private theorem eval_q3_h1_c0 : (((validFlagsFor3 (1, 3)).drop 0).take 3).all (fun f => checkFlagSliceQ3 finiteCertificate (1, 3) f.1 f.2) = true := by
  decide +kernel

private theorem eval_q3_h1_c1 : (((validFlagsFor3 (1, 3)).drop 3).take 1).all (fun f => checkFlagSliceQ3 finiteCertificate (1, 3) f.1 f.2) = true := by
  decide +kernel

private theorem eval_q3_h1_c2 : (((validFlagsFor3 (1, 3)).drop 4).take 1).all (fun f => checkFlagSliceQ3 finiteCertificate (1, 3) f.1 f.2) = true := by
  decide +kernel

private theorem eval_q3_h1_c3 : (((validFlagsFor3 (1, 3)).drop 5).take 1).all (fun f => checkFlagSliceQ3 finiteCertificate (1, 3) f.1 f.2) = true := by
  decide +kernel

private theorem eval_q3_h1_c4 : (((validFlagsFor3 (1, 3)).drop 6).take 1).all (fun f => checkFlagSliceQ3 finiteCertificate (1, 3) f.1 f.2) = true := by
  decide +kernel

private theorem eval_q3_h1_c5 : (((validFlagsFor3 (1, 3)).drop 7).take 1).all (fun f => checkFlagSliceQ3 finiteCertificate (1, 3) f.1 f.2) = true := by
  decide +kernel

private theorem eval_q3_h1_c6 : (((validFlagsFor3 (1, 3)).drop 8).take 1).all (fun f => checkFlagSliceQ3 finiteCertificate (1, 3) f.1 f.2) = true := by
  decide +kernel

private theorem eval_q3_h1_c7 : (((validFlagsFor3 (1, 3)).drop 9).take 1).all (fun f => checkFlagSliceQ3 finiteCertificate (1, 3) f.1 f.2) = true := by
  decide +kernel

private theorem eval_q3_h1_c8 : (((validFlagsFor3 (1, 3)).drop 10).take 1).all (fun f => checkFlagSliceQ3 finiteCertificate (1, 3) f.1 f.2) = true := by
  decide +kernel

private theorem eval_q3_h1_c9 : (((validFlagsFor3 (1, 3)).drop 11).take 2).all (fun f => checkFlagSliceQ3 finiteCertificate (1, 3) f.1 f.2) = true := by
  decide +kernel

private theorem eval_q3_h1_c10 : (((validFlagsFor3 (1, 3)).drop 13).take 2).all (fun f => checkFlagSliceQ3 finiteCertificate (1, 3) f.1 f.2) = true := by
  decide +kernel

private theorem eval_q3_h1_c11 : (((validFlagsFor3 (1, 3)).drop 15).take 2).all (fun f => checkFlagSliceQ3 finiteCertificate (1, 3) f.1 f.2) = true := by
  decide +kernel

private theorem eval_q3_h1_c12 : (((validFlagsFor3 (1, 3)).drop 17).take 2).all (fun f => checkFlagSliceQ3 finiteCertificate (1, 3) f.1 f.2) = true := by
  decide +kernel

private theorem eval_q3_h1_c13 : (((validFlagsFor3 (1, 3)).drop 19).take 3).all (fun f => checkFlagSliceQ3 finiteCertificate (1, 3) f.1 f.2) = true := by
  decide +kernel

private theorem eval_q3_h1_c14 : (((validFlagsFor3 (1, 3)).drop 22).take 4).all (fun f => checkFlagSliceQ3 finiteCertificate (1, 3) f.1 f.2) = true := by
  decide +kernel

private theorem eval_q3_h1_c15 : (((validFlagsFor3 (1, 3)).drop 26).take 7).all (fun f => checkFlagSliceQ3 finiteCertificate (1, 3) f.1 f.2) = true := by
  decide +kernel

private theorem check_q3_h1 : (validFlagsFor3 (1, 3)).all (fun f => checkFlagSliceQ3 finiteCertificate (1, 3) f.1 f.2) = true := by
  have h := list_all_of_chunks (validFlagsFor3 (1, 3)) (fun f => checkFlagSliceQ3 finiteCertificate (1, 3) f.1 f.2) 0 [3, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 4, 7] (by decide) ?_
  · simpa using h
  · intro i hi
    simp at hi; interval_cases i
    · exact eval_q3_h1_c0
    · exact eval_q3_h1_c1
    · exact eval_q3_h1_c2
    · exact eval_q3_h1_c3
    · exact eval_q3_h1_c4
    · exact eval_q3_h1_c5
    · exact eval_q3_h1_c6
    · exact eval_q3_h1_c7
    · exact eval_q3_h1_c8
    · exact eval_q3_h1_c9
    · exact eval_q3_h1_c10
    · exact eval_q3_h1_c11
    · exact eval_q3_h1_c12
    · exact eval_q3_h1_c13
    · exact eval_q3_h1_c14
    · exact eval_q3_h1_c15

private theorem eval_q3_h2_c0 : (((validFlagsFor3 (2, 2)).drop 0).take 15).all (fun f => checkFlagSliceQ3 finiteCertificate (2, 2) f.1 f.2) = true := by
  decide +kernel

private theorem eval_q3_h2_c1 : (((validFlagsFor3 (2, 2)).drop 15).take 15).all (fun f => checkFlagSliceQ3 finiteCertificate (2, 2) f.1 f.2) = true := by
  decide +kernel

private theorem eval_q3_h2_c2 : (((validFlagsFor3 (2, 2)).drop 30).take 8).all (fun f => checkFlagSliceQ3 finiteCertificate (2, 2) f.1 f.2) = true := by
  decide +kernel

private theorem check_q3_h2 : (validFlagsFor3 (2, 2)).all (fun f => checkFlagSliceQ3 finiteCertificate (2, 2) f.1 f.2) = true := by
  have h := list_all_of_chunks (validFlagsFor3 (2, 2)) (fun f => checkFlagSliceQ3 finiteCertificate (2, 2) f.1 f.2) 0 [15, 15, 8] (by decide) ?_
  · simpa using h
  · intro i hi
    simp at hi; interval_cases i
    · exact eval_q3_h2_c0
    · exact eval_q3_h2_c1
    · exact eval_q3_h2_c2

private theorem eval_q3_h3_c0 : (((validFlagsFor3 (2, 3)).drop 0).take 37).all (fun f => checkFlagSliceQ3 finiteCertificate (2, 3) f.1 f.2) = true := by
  decide +kernel

private theorem check_q3_h3 : (validFlagsFor3 (2, 3)).all (fun f => checkFlagSliceQ3 finiteCertificate (2, 3) f.1 f.2) = true := by
  have h := list_all_of_chunks (validFlagsFor3 (2, 3)) (fun f => checkFlagSliceQ3 finiteCertificate (2, 3) f.1 f.2) 0 [37] (by decide) ?_
  · simpa using h
  · intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact eval_q3_h3_c0

private theorem eval_q3_h4_c0 : (((validFlagsFor3 (3, 3)).drop 0).take 36).all (fun f => checkFlagSliceQ3 finiteCertificate (3, 3) f.1 f.2) = true := by
  decide +kernel

private theorem check_q3_h4 : (validFlagsFor3 (3, 3)).all (fun f => checkFlagSliceQ3 finiteCertificate (3, 3) f.1 f.2) = true := by
  have h := list_all_of_chunks (validFlagsFor3 (3, 3)) (fun f => checkFlagSliceQ3 finiteCertificate (3, 3) f.1 f.2) 0 [36] (by decide) ?_
  · simpa using h
  · intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact eval_q3_h4_c0

private theorem checkAllQuads_q3 : checkAllQuadsQ3 finiteCertificate = true := by
  unfold checkAllQuadsQ3 halfValidPairs3
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨check_q3_h0, check_q3_h1, check_q3_h2, check_q3_h3, check_q3_h4⟩


/-- Minimum outdegree at least 34665421/100000000 of the order forces a directed cycle of length at most three. -/
theorem ch_q3_34665421_100000000 {n r : ℕ} (G : CH.Digraph) (hn : 0 < n) (hl : CH.Loopless G n)
    (hd : CH.MinOutdegreeAtLeast G n r) (hr : 34665421 * n ≤ 100000000 * r) :
    CH.HasDirectedCycleAtMost G n 3 :=
  dist_flag_univ_n4_q3 finiteCertificate finiteGram finiteCuts checkAllQuads_q3 n r G hn hl hd hr

/-- info: 'LeanCH.Fisher.CdfFlags.ch_q3_34665421_100000000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ch_q3_34665421_100000000

end LeanCH.Fisher.CdfFlags
