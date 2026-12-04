import checkpoints.dist_flag_n4_20261203.DistFlagN4_q4Data

/-! Pure-kernel `checkFlagSliceFast` verification (`DistFlagN4`, `q = 4`, `α = 21/80`), part 6 (6016 quads). -/

namespace LeanCH.DistFlagN4

theorem eval4_p6_c0 : (((validFlagsFor (2, 3)).drop 44).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c1 : (((validFlagsFor (2, 3)).drop 45).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c2 : (((validFlagsFor (2, 3)).drop 46).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c3 : (((validFlagsFor (2, 3)).drop 47).take 2).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c4 : (((validFlagsFor (2, 3)).drop 49).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c5 : (((validFlagsFor (2, 3)).drop 50).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c6 : (((validFlagsFor (2, 3)).drop 51).take 2).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c7 : (((validFlagsFor (2, 3)).drop 53).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c8 : (((validFlagsFor (2, 3)).drop 54).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c9 : (((validFlagsFor (2, 3)).drop 55).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c10 : (((validFlagsFor (2, 3)).drop 56).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c11 : (((validFlagsFor (2, 3)).drop 57).take 2).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c12 : (((validFlagsFor (2, 3)).drop 59).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c13 : (((validFlagsFor (2, 3)).drop 60).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c14 : (((validFlagsFor (2, 3)).drop 61).take 7).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c15 : (((validFlagsFor (2, 3)).drop 68).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c16 : (((validFlagsFor (2, 3)).drop 69).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c17 : (((validFlagsFor (2, 3)).drop 70).take 2).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c18 : (((validFlagsFor (2, 3)).drop 72).take 3).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c19 : (((validFlagsFor (2, 3)).drop 75).take 2).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c20 : (((validFlagsFor (2, 3)).drop 77).take 2).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c21 : (((validFlagsFor (2, 3)).drop 79).take 4).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p6_c22 : (((validFlagsFor (2, 3)).drop 83).take 4).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel

end LeanCH.DistFlagN4
