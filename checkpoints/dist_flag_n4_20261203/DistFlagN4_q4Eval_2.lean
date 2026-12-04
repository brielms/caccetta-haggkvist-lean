import checkpoints.dist_flag_n4_20261203.DistFlagN4_q4Data

/-! Pure-kernel `checkFlagSliceFast` verification (`DistFlagN4`, `q = 4`, `α = 21/80`), part 2 (5934 quads). -/

namespace LeanCH.DistFlagN4

theorem eval4_p2_c0 : (((validFlagsFor (1, 4)).drop 24).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p2_c1 : (((validFlagsFor (1, 4)).drop 25).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p2_c2 : (((validFlagsFor (1, 4)).drop 26).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p2_c3 : (((validFlagsFor (1, 4)).drop 27).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p2_c4 : (((validFlagsFor (1, 4)).drop 28).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p2_c5 : (((validFlagsFor (1, 4)).drop 29).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p2_c6 : (((validFlagsFor (1, 4)).drop 30).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p2_c7 : (((validFlagsFor (1, 4)).drop 31).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p2_c8 : (((validFlagsFor (1, 4)).drop 32).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p2_c9 : (((validFlagsFor (1, 4)).drop 33).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p2_c10 : (((validFlagsFor (1, 4)).drop 34).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p2_c11 : (((validFlagsFor (1, 4)).drop 35).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p2_c12 : (((validFlagsFor (1, 4)).drop 36).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p2_c13 : (((validFlagsFor (1, 4)).drop 37).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel

end LeanCH.DistFlagN4
