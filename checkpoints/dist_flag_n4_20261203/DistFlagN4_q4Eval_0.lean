import checkpoints.dist_flag_n4_20261203.DistFlagN4_q4Data

/-! Pure-kernel `checkFlagSliceFast` verification (`DistFlagN4`, `q = 4`, `α = 21/80`), part 0 (5929 quads). -/

namespace LeanCH.DistFlagN4

theorem eval4_p0_c0 : (((validFlagsFor (0, 0)).drop 0).take 5).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (0, 0) f.1 f.2) = true := by decide +kernel
theorem eval4_p0_c1 : (((validFlagsFor (0, 0)).drop 5).take 6).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (0, 0) f.1 f.2) = true := by decide +kernel
theorem eval4_p0_c2 : (((validFlagsFor (1, 4)).drop 0).take 2).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p0_c3 : (((validFlagsFor (1, 4)).drop 2).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p0_c4 : (((validFlagsFor (1, 4)).drop 3).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p0_c5 : (((validFlagsFor (1, 4)).drop 4).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p0_c6 : (((validFlagsFor (1, 4)).drop 5).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p0_c7 : (((validFlagsFor (1, 4)).drop 6).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p0_c8 : (((validFlagsFor (1, 4)).drop 7).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p0_c9 : (((validFlagsFor (1, 4)).drop 8).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p0_c10 : (((validFlagsFor (1, 4)).drop 9).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p0_c11 : (((validFlagsFor (1, 4)).drop 10).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p0_c12 : (((validFlagsFor (1, 4)).drop 11).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel

end LeanCH.DistFlagN4
