import checkpoints.dist_flag_n4_20261203.DistFlagN4_q4Data

/-! Pure-kernel `checkFlagSliceFast` verification (`DistFlagN4`, `q = 4`, `α = 21/80`), part 7 (4900 quads). -/

namespace LeanCH.DistFlagN4

theorem eval4_p7_c0 : (((validFlagsFor (2, 3)).drop 87).take 8).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c1 : (((validFlagsFor (2, 4)).drop 0).take 26).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c2 : (((validFlagsFor (2, 4)).drop 26).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c3 : (((validFlagsFor (2, 4)).drop 27).take 2).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c4 : (((validFlagsFor (2, 4)).drop 29).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c5 : (((validFlagsFor (2, 4)).drop 30).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c6 : (((validFlagsFor (2, 4)).drop 31).take 12).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c7 : (((validFlagsFor (2, 4)).drop 43).take 2).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c8 : (((validFlagsFor (2, 4)).drop 45).take 3).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c9 : (((validFlagsFor (2, 4)).drop 48).take 2).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c10 : (((validFlagsFor (2, 4)).drop 50).take 5).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c11 : (((validFlagsFor (2, 4)).drop 55).take 3).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c12 : (((validFlagsFor (2, 4)).drop 58).take 2).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c13 : (((validFlagsFor (2, 4)).drop 60).take 10).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c14 : (((validFlagsFor (2, 4)).drop 70).take 6).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c15 : (((validFlagsFor (2, 4)).drop 76).take 9).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c16 : (((validFlagsFor (2, 4)).drop 85).take 8).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c17 : (((validFlagsFor (3, 3)).drop 0).take 59).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (3, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c18 : (((validFlagsFor (3, 3)).drop 59).take 41).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (3, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c19 : (((validFlagsFor (3, 4)).drop 0).take 96).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (3, 4) f.1 f.2) = true := by decide +kernel
theorem eval4_p7_c20 : (((validFlagsFor (4, 4)).drop 0).take 92).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (4, 4) f.1 f.2) = true := by decide +kernel

end LeanCH.DistFlagN4
