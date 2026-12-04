import checkpoints.dist_flag_n4_20261203.DistFlagN4_q4Data

/-! Pure-kernel `checkFlagSliceFast` verification (`DistFlagN4`, `q = 4`, `α = 21/80`), part 4 (5934 quads). -/

namespace LeanCH.DistFlagN4

theorem eval4_p4_c0 : (((validFlagsFor (1, 4)).drop 60).take 2).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p4_c1 : (((validFlagsFor (1, 4)).drop 62).take 2).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p4_c2 : (((validFlagsFor (1, 4)).drop 64).take 2).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p4_c3 : (((validFlagsFor (1, 4)).drop 66).take 3).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p4_c4 : (((validFlagsFor (1, 4)).drop 69).take 5).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p4_c5 : (((validFlagsFor (1, 4)).drop 74).take 4).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (1, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p4_c6 : (((validFlagsFor (2, 3)).drop 0).take 13).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p4_c7 : (((validFlagsFor (2, 3)).drop 13).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p4_c8 : (((validFlagsFor (2, 3)).drop 14).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p4_c9 : (((validFlagsFor (2, 3)).drop 15).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p4_c10 : (((validFlagsFor (2, 3)).drop 16).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p4_c11 : (((validFlagsFor (2, 3)).drop 17).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p4_c12 : (((validFlagsFor (2, 3)).drop 18).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p4_c13 : (((validFlagsFor (2, 3)).drop 19).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p4_c14 : (((validFlagsFor (2, 3)).drop 20).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p4_c15 : (((validFlagsFor (2, 3)).drop 21).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p4_c16 : (((validFlagsFor (2, 3)).drop 22).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p4_c17 : (((validFlagsFor (2, 3)).drop 23).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel

end LeanCH.DistFlagN4
