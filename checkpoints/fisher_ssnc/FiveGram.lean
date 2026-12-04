import checkpoints.fisher_ssnc.FiveData

namespace LeanCH.Fisher.Five.Data
open LeanCH.DistFlagN4
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private def rowOK (g : Gram) (i : ℕ) := (List.range g.size).all fun j => (g.values.get i).get j == cross g.factors i j

private theorem gram0Index : gram0.index.all (fun i => i < gram0.size) = true := by decide +kernel
private theorem gram0Row0 : rowOK gram0 0 = true := by decide +kernel
private theorem gram0Row1 : rowOK gram0 1 = true := by decide +kernel
private theorem gram0Row2 : rowOK gram0 2 = true := by decide +kernel
private theorem gram0Row3 : rowOK gram0 3 = true := by decide +kernel
private theorem gram0Row4 : rowOK gram0 4 = true := by decide +kernel
private theorem gram0Row5 : rowOK gram0 5 = true := by decide +kernel
private theorem gram0Row6 : rowOK gram0 6 = true := by decide +kernel
private theorem gram0Row7 : rowOK gram0 7 = true := by decide +kernel
private theorem gram0Row8 : rowOK gram0 8 = true := by decide +kernel
private theorem gram0Row9 : rowOK gram0 9 = true := by decide +kernel
private theorem gram0Row10 : rowOK gram0 10 = true := by decide +kernel
private theorem gram0Row11 : rowOK gram0 11 = true := by decide +kernel
private theorem gram0Row12 : rowOK gram0 12 = true := by decide +kernel
private theorem gram0Row13 : rowOK gram0 13 = true := by decide +kernel
private theorem gram0Row14 : rowOK gram0 14 = true := by decide +kernel
private theorem gram0Row15 : rowOK gram0 15 = true := by decide +kernel
private theorem gram0Row16 : rowOK gram0 16 = true := by decide +kernel
private theorem gram0Row17 : rowOK gram0 17 = true := by decide +kernel
private theorem gram0Row18 : rowOK gram0 18 = true := by decide +kernel
private theorem gram0Row19 : rowOK gram0 19 = true := by decide +kernel
private theorem gram0Row20 : rowOK gram0 20 = true := by decide +kernel
private theorem gram0Row21 : rowOK gram0 21 = true := by decide +kernel
private theorem gram0Row22 : rowOK gram0 22 = true := by decide +kernel
private theorem gram0Row23 : rowOK gram0 23 = true := by decide +kernel
private theorem gram0Row24 : rowOK gram0 24 = true := by decide +kernel
private theorem gram0Row25 : rowOK gram0 25 = true := by decide +kernel
private theorem gram0Row26 : rowOK gram0 26 = true := by decide +kernel
private theorem gram0Row27 : rowOK gram0 27 = true := by decide +kernel
private theorem gram0Row28 : rowOK gram0 28 = true := by decide +kernel
private theorem gram0Row29 : rowOK gram0 29 = true := by decide +kernel
private theorem gram0Row30 : rowOK gram0 30 = true := by decide +kernel
private theorem gram0Verified : gram0.ok = true := by
  change (_ && (List.range 31).all (rowOK gram0)) = true
  rw [gram0Index]
  change (true && ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ).all (rowOK gram0)) = true
  simp only [List.all_cons,List.all_nil,gram0Row0, gram0Row1, gram0Row2, gram0Row3, gram0Row4, gram0Row5, gram0Row6, gram0Row7, gram0Row8, gram0Row9, gram0Row10, gram0Row11, gram0Row12, gram0Row13, gram0Row14, gram0Row15, gram0Row16, gram0Row17, gram0Row18, gram0Row19, gram0Row20, gram0Row21, gram0Row22, gram0Row23, gram0Row24, gram0Row25, gram0Row26, gram0Row27, gram0Row28, gram0Row29, gram0Row30,Bool.and_self]

private theorem gram1Index : gram1.index.all (fun i => i < gram1.size) = true := by decide +kernel
private theorem gram1Row0 : rowOK gram1 0 = true := by decide +kernel
private theorem gram1Verified : gram1.ok = true := by
  change (_ && (List.range 1).all (rowOK gram1)) = true
  rw [gram1Index]
  change (true && ([0] : List ℕ).all (rowOK gram1)) = true
  simp only [List.all_cons,List.all_nil,gram1Row0,Bool.and_self]

private theorem gram2Index : gram2.index.all (fun i => i < gram2.size) = true := by decide +kernel
private theorem gram2Row0 : rowOK gram2 0 = true := by decide +kernel
private theorem gram2Row1 : rowOK gram2 1 = true := by decide +kernel
private theorem gram2Row2 : rowOK gram2 2 = true := by decide +kernel
private theorem gram2Row3 : rowOK gram2 3 = true := by decide +kernel
private theorem gram2Row4 : rowOK gram2 4 = true := by decide +kernel
private theorem gram2Row5 : rowOK gram2 5 = true := by decide +kernel
private theorem gram2Row6 : rowOK gram2 6 = true := by decide +kernel
private theorem gram2Row7 : rowOK gram2 7 = true := by decide +kernel
private theorem gram2Row8 : rowOK gram2 8 = true := by decide +kernel
private theorem gram2Row9 : rowOK gram2 9 = true := by decide +kernel
private theorem gram2Row10 : rowOK gram2 10 = true := by decide +kernel
private theorem gram2Row11 : rowOK gram2 11 = true := by decide +kernel
private theorem gram2Row12 : rowOK gram2 12 = true := by decide +kernel
private theorem gram2Row13 : rowOK gram2 13 = true := by decide +kernel
private theorem gram2Row14 : rowOK gram2 14 = true := by decide +kernel
private theorem gram2Row15 : rowOK gram2 15 = true := by decide +kernel
private theorem gram2Row16 : rowOK gram2 16 = true := by decide +kernel
private theorem gram2Row17 : rowOK gram2 17 = true := by decide +kernel
private theorem gram2Row18 : rowOK gram2 18 = true := by decide +kernel
private theorem gram2Row19 : rowOK gram2 19 = true := by decide +kernel
private theorem gram2Row20 : rowOK gram2 20 = true := by decide +kernel
private theorem gram2Row21 : rowOK gram2 21 = true := by decide +kernel
private theorem gram2Row22 : rowOK gram2 22 = true := by decide +kernel
private theorem gram2Row23 : rowOK gram2 23 = true := by decide +kernel
private theorem gram2Row24 : rowOK gram2 24 = true := by decide +kernel
private theorem gram2Row25 : rowOK gram2 25 = true := by decide +kernel
private theorem gram2Row26 : rowOK gram2 26 = true := by decide +kernel
private theorem gram2Row27 : rowOK gram2 27 = true := by decide +kernel
private theorem gram2Verified : gram2.ok = true := by
  change (_ && (List.range 28).all (rowOK gram2)) = true
  rw [gram2Index]
  change (true && ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] : List ℕ).all (rowOK gram2)) = true
  simp only [List.all_cons,List.all_nil,gram2Row0, gram2Row1, gram2Row2, gram2Row3, gram2Row4, gram2Row5, gram2Row6, gram2Row7, gram2Row8, gram2Row9, gram2Row10, gram2Row11, gram2Row12, gram2Row13, gram2Row14, gram2Row15, gram2Row16, gram2Row17, gram2Row18, gram2Row19, gram2Row20, gram2Row21, gram2Row22, gram2Row23, gram2Row24, gram2Row25, gram2Row26, gram2Row27,Bool.and_self]

private theorem gram3Index : gram3.index.all (fun i => i < gram3.size) = true := by decide +kernel
private theorem gram3Row0 : rowOK gram3 0 = true := by decide +kernel
private theorem gram3Row1 : rowOK gram3 1 = true := by decide +kernel
private theorem gram3Row2 : rowOK gram3 2 = true := by decide +kernel
private theorem gram3Row3 : rowOK gram3 3 = true := by decide +kernel
private theorem gram3Row4 : rowOK gram3 4 = true := by decide +kernel
private theorem gram3Row5 : rowOK gram3 5 = true := by decide +kernel
private theorem gram3Row6 : rowOK gram3 6 = true := by decide +kernel
private theorem gram3Row7 : rowOK gram3 7 = true := by decide +kernel
private theorem gram3Row8 : rowOK gram3 8 = true := by decide +kernel
private theorem gram3Row9 : rowOK gram3 9 = true := by decide +kernel
private theorem gram3Row10 : rowOK gram3 10 = true := by decide +kernel
private theorem gram3Row11 : rowOK gram3 11 = true := by decide +kernel
private theorem gram3Row12 : rowOK gram3 12 = true := by decide +kernel
private theorem gram3Row13 : rowOK gram3 13 = true := by decide +kernel
private theorem gram3Row14 : rowOK gram3 14 = true := by decide +kernel
private theorem gram3Row15 : rowOK gram3 15 = true := by decide +kernel
private theorem gram3Row16 : rowOK gram3 16 = true := by decide +kernel
private theorem gram3Row17 : rowOK gram3 17 = true := by decide +kernel
private theorem gram3Row18 : rowOK gram3 18 = true := by decide +kernel
private theorem gram3Row19 : rowOK gram3 19 = true := by decide +kernel
private theorem gram3Row20 : rowOK gram3 20 = true := by decide +kernel
private theorem gram3Row21 : rowOK gram3 21 = true := by decide +kernel
private theorem gram3Row22 : rowOK gram3 22 = true := by decide +kernel
private theorem gram3Row23 : rowOK gram3 23 = true := by decide +kernel
private theorem gram3Row24 : rowOK gram3 24 = true := by decide +kernel
private theorem gram3Row25 : rowOK gram3 25 = true := by decide +kernel
private theorem gram3Verified : gram3.ok = true := by
  change (_ && (List.range 26).all (rowOK gram3)) = true
  rw [gram3Index]
  change (true && ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] : List ℕ).all (rowOK gram3)) = true
  simp only [List.all_cons,List.all_nil,gram3Row0, gram3Row1, gram3Row2, gram3Row3, gram3Row4, gram3Row5, gram3Row6, gram3Row7, gram3Row8, gram3Row9, gram3Row10, gram3Row11, gram3Row12, gram3Row13, gram3Row14, gram3Row15, gram3Row16, gram3Row17, gram3Row18, gram3Row19, gram3Row20, gram3Row21, gram3Row22, gram3Row23, gram3Row24, gram3Row25,Bool.and_self]

private theorem gram4Index : gram4.index.all (fun i => i < gram4.size) = true := by decide +kernel
private theorem gram4Row0 : rowOK gram4 0 = true := by decide +kernel
private theorem gram4Row1 : rowOK gram4 1 = true := by decide +kernel
private theorem gram4Row2 : rowOK gram4 2 = true := by decide +kernel
private theorem gram4Row3 : rowOK gram4 3 = true := by decide +kernel
private theorem gram4Row4 : rowOK gram4 4 = true := by decide +kernel
private theorem gram4Row5 : rowOK gram4 5 = true := by decide +kernel
private theorem gram4Row6 : rowOK gram4 6 = true := by decide +kernel
private theorem gram4Row7 : rowOK gram4 7 = true := by decide +kernel
private theorem gram4Row8 : rowOK gram4 8 = true := by decide +kernel
private theorem gram4Row9 : rowOK gram4 9 = true := by decide +kernel
private theorem gram4Row10 : rowOK gram4 10 = true := by decide +kernel
private theorem gram4Row11 : rowOK gram4 11 = true := by decide +kernel
private theorem gram4Row12 : rowOK gram4 12 = true := by decide +kernel
private theorem gram4Row13 : rowOK gram4 13 = true := by decide +kernel
private theorem gram4Row14 : rowOK gram4 14 = true := by decide +kernel
private theorem gram4Row15 : rowOK gram4 15 = true := by decide +kernel
private theorem gram4Row16 : rowOK gram4 16 = true := by decide +kernel
private theorem gram4Row17 : rowOK gram4 17 = true := by decide +kernel
private theorem gram4Row18 : rowOK gram4 18 = true := by decide +kernel
private theorem gram4Row19 : rowOK gram4 19 = true := by decide +kernel
private theorem gram4Row20 : rowOK gram4 20 = true := by decide +kernel
private theorem gram4Row21 : rowOK gram4 21 = true := by decide +kernel
private theorem gram4Row22 : rowOK gram4 22 = true := by decide +kernel
private theorem gram4Row23 : rowOK gram4 23 = true := by decide +kernel
private theorem gram4Verified : gram4.ok = true := by
  change (_ && (List.range 24).all (rowOK gram4)) = true
  rw [gram4Index]
  change (true && ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).all (rowOK gram4)) = true
  simp only [List.all_cons,List.all_nil,gram4Row0, gram4Row1, gram4Row2, gram4Row3, gram4Row4, gram4Row5, gram4Row6, gram4Row7, gram4Row8, gram4Row9, gram4Row10, gram4Row11, gram4Row12, gram4Row13, gram4Row14, gram4Row15, gram4Row16, gram4Row17, gram4Row18, gram4Row19, gram4Row20, gram4Row21, gram4Row22, gram4Row23,Bool.and_self]

private theorem gram5Index : gram5.index.all (fun i => i < gram5.size) = true := by decide +kernel
private theorem gram5Row0 : rowOK gram5 0 = true := by decide +kernel
private theorem gram5Row1 : rowOK gram5 1 = true := by decide +kernel
private theorem gram5Row2 : rowOK gram5 2 = true := by decide +kernel
private theorem gram5Row3 : rowOK gram5 3 = true := by decide +kernel
private theorem gram5Row4 : rowOK gram5 4 = true := by decide +kernel
private theorem gram5Row5 : rowOK gram5 5 = true := by decide +kernel
private theorem gram5Row6 : rowOK gram5 6 = true := by decide +kernel
private theorem gram5Row7 : rowOK gram5 7 = true := by decide +kernel
private theorem gram5Row8 : rowOK gram5 8 = true := by decide +kernel
private theorem gram5Row9 : rowOK gram5 9 = true := by decide +kernel
private theorem gram5Row10 : rowOK gram5 10 = true := by decide +kernel
private theorem gram5Row11 : rowOK gram5 11 = true := by decide +kernel
private theorem gram5Row12 : rowOK gram5 12 = true := by decide +kernel
private theorem gram5Row13 : rowOK gram5 13 = true := by decide +kernel
private theorem gram5Row14 : rowOK gram5 14 = true := by decide +kernel
private theorem gram5Row15 : rowOK gram5 15 = true := by decide +kernel
private theorem gram5Row16 : rowOK gram5 16 = true := by decide +kernel
private theorem gram5Row17 : rowOK gram5 17 = true := by decide +kernel
private theorem gram5Row18 : rowOK gram5 18 = true := by decide +kernel
private theorem gram5Row19 : rowOK gram5 19 = true := by decide +kernel
private theorem gram5Row20 : rowOK gram5 20 = true := by decide +kernel
private theorem gram5Row21 : rowOK gram5 21 = true := by decide +kernel
private theorem gram5Row22 : rowOK gram5 22 = true := by decide +kernel
private theorem gram5Row23 : rowOK gram5 23 = true := by decide +kernel
private theorem gram5Row24 : rowOK gram5 24 = true := by decide +kernel
private theorem gram5Verified : gram5.ok = true := by
  change (_ && (List.range 25).all (rowOK gram5)) = true
  rw [gram5Index]
  change (true && ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] : List ℕ).all (rowOK gram5)) = true
  simp only [List.all_cons,List.all_nil,gram5Row0, gram5Row1, gram5Row2, gram5Row3, gram5Row4, gram5Row5, gram5Row6, gram5Row7, gram5Row8, gram5Row9, gram5Row10, gram5Row11, gram5Row12, gram5Row13, gram5Row14, gram5Row15, gram5Row16, gram5Row17, gram5Row18, gram5Row19, gram5Row20, gram5Row21, gram5Row22, gram5Row23, gram5Row24,Bool.and_self]

private theorem gram6Index : gram6.index.all (fun i => i < gram6.size) = true := by decide +kernel
private theorem gram6Row0 : rowOK gram6 0 = true := by decide +kernel
private theorem gram6Row1 : rowOK gram6 1 = true := by decide +kernel
private theorem gram6Row2 : rowOK gram6 2 = true := by decide +kernel
private theorem gram6Row3 : rowOK gram6 3 = true := by decide +kernel
private theorem gram6Row4 : rowOK gram6 4 = true := by decide +kernel
private theorem gram6Row5 : rowOK gram6 5 = true := by decide +kernel
private theorem gram6Row6 : rowOK gram6 6 = true := by decide +kernel
private theorem gram6Row7 : rowOK gram6 7 = true := by decide +kernel
private theorem gram6Row8 : rowOK gram6 8 = true := by decide +kernel
private theorem gram6Row9 : rowOK gram6 9 = true := by decide +kernel
private theorem gram6Row10 : rowOK gram6 10 = true := by decide +kernel
private theorem gram6Row11 : rowOK gram6 11 = true := by decide +kernel
private theorem gram6Row12 : rowOK gram6 12 = true := by decide +kernel
private theorem gram6Row13 : rowOK gram6 13 = true := by decide +kernel
private theorem gram6Row14 : rowOK gram6 14 = true := by decide +kernel
private theorem gram6Row15 : rowOK gram6 15 = true := by decide +kernel
private theorem gram6Row16 : rowOK gram6 16 = true := by decide +kernel
private theorem gram6Row17 : rowOK gram6 17 = true := by decide +kernel
private theorem gram6Row18 : rowOK gram6 18 = true := by decide +kernel
private theorem gram6Row19 : rowOK gram6 19 = true := by decide +kernel
private theorem gram6Row20 : rowOK gram6 20 = true := by decide +kernel
private theorem gram6Row21 : rowOK gram6 21 = true := by decide +kernel
private theorem gram6Row22 : rowOK gram6 22 = true := by decide +kernel
private theorem gram6Row23 : rowOK gram6 23 = true := by decide +kernel
private theorem gram6Row24 : rowOK gram6 24 = true := by decide +kernel
private theorem gram6Row25 : rowOK gram6 25 = true := by decide +kernel
private theorem gram6Verified : gram6.ok = true := by
  change (_ && (List.range 26).all (rowOK gram6)) = true
  rw [gram6Index]
  change (true && ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] : List ℕ).all (rowOK gram6)) = true
  simp only [List.all_cons,List.all_nil,gram6Row0, gram6Row1, gram6Row2, gram6Row3, gram6Row4, gram6Row5, gram6Row6, gram6Row7, gram6Row8, gram6Row9, gram6Row10, gram6Row11, gram6Row12, gram6Row13, gram6Row14, gram6Row15, gram6Row16, gram6Row17, gram6Row18, gram6Row19, gram6Row20, gram6Row21, gram6Row22, gram6Row23, gram6Row24, gram6Row25,Bool.and_self]

private theorem gram7Index : gram7.index.all (fun i => i < gram7.size) = true := by decide +kernel
private theorem gram7Row0 : rowOK gram7 0 = true := by decide +kernel
private theorem gram7Row1 : rowOK gram7 1 = true := by decide +kernel
private theorem gram7Row2 : rowOK gram7 2 = true := by decide +kernel
private theorem gram7Row3 : rowOK gram7 3 = true := by decide +kernel
private theorem gram7Row4 : rowOK gram7 4 = true := by decide +kernel
private theorem gram7Row5 : rowOK gram7 5 = true := by decide +kernel
private theorem gram7Row6 : rowOK gram7 6 = true := by decide +kernel
private theorem gram7Row7 : rowOK gram7 7 = true := by decide +kernel
private theorem gram7Row8 : rowOK gram7 8 = true := by decide +kernel
private theorem gram7Row9 : rowOK gram7 9 = true := by decide +kernel
private theorem gram7Row10 : rowOK gram7 10 = true := by decide +kernel
private theorem gram7Row11 : rowOK gram7 11 = true := by decide +kernel
private theorem gram7Row12 : rowOK gram7 12 = true := by decide +kernel
private theorem gram7Row13 : rowOK gram7 13 = true := by decide +kernel
private theorem gram7Row14 : rowOK gram7 14 = true := by decide +kernel
private theorem gram7Row15 : rowOK gram7 15 = true := by decide +kernel
private theorem gram7Row16 : rowOK gram7 16 = true := by decide +kernel
private theorem gram7Row17 : rowOK gram7 17 = true := by decide +kernel
private theorem gram7Row18 : rowOK gram7 18 = true := by decide +kernel
private theorem gram7Row19 : rowOK gram7 19 = true := by decide +kernel
private theorem gram7Row20 : rowOK gram7 20 = true := by decide +kernel
private theorem gram7Row21 : rowOK gram7 21 = true := by decide +kernel
private theorem gram7Verified : gram7.ok = true := by
  change (_ && (List.range 22).all (rowOK gram7)) = true
  rw [gram7Index]
  change (true && ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] : List ℕ).all (rowOK gram7)) = true
  simp only [List.all_cons,List.all_nil,gram7Row0, gram7Row1, gram7Row2, gram7Row3, gram7Row4, gram7Row5, gram7Row6, gram7Row7, gram7Row8, gram7Row9, gram7Row10, gram7Row11, gram7Row12, gram7Row13, gram7Row14, gram7Row15, gram7Row16, gram7Row17, gram7Row18, gram7Row19, gram7Row20, gram7Row21,Bool.and_self]

theorem tripleGram : cert.triple.all Gram.ok = true := by
  simp only [cert,triples,BinTree.all,gram0Verified, gram1Verified, gram2Verified, gram3Verified, gram4Verified, gram5Verified, gram6Verified,Bool.and_self]
theorem singleGram : cert.single.ok = true := gram7Verified

end LeanCH.Fisher.Five.Data
