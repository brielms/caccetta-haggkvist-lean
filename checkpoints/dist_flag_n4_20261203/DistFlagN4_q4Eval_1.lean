import checkpoints.dist_flag_n4_20261203.DistFlagN4_q4Data

/-! Pure-kernel `checkFlagSliceFast` verification (`DistFlagN4`, `q = 4`, `α = 21/80`), part 1 (6213 quads). -/

namespace LeanCH.DistFlagN4

theorem eval4_p1_c0 : (((validFlagsFor (1, 4)).drop 12).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p1_c1 : (((validFlagsFor (1, 4)).drop 13).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p1_c2 : (((validFlagsFor (1, 4)).drop 14).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p1_c3 : (((validFlagsFor (1, 4)).drop 15).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p1_c4 : (((validFlagsFor (1, 4)).drop 16).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p1_c5 : (((validFlagsFor (1, 4)).drop 17).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p1_c6 : (((validFlagsFor (1, 4)).drop 18).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p1_c7 : (((validFlagsFor (1, 4)).drop 19).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p1_c8 : (((validFlagsFor (1, 4)).drop 20).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p1_c9 : (((validFlagsFor (1, 4)).drop 21).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p1_c10 : (((validFlagsFor (1, 4)).drop 22).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p1_c11 : (((validFlagsFor (1, 4)).drop 23).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel

end LeanCH.DistFlagN4
