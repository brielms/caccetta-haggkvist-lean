import checkpoints.dist_flag_n4_20261203.DistFlagN4_q4Data

/-! Pure-kernel `checkFlagSliceFast` verification (`DistFlagN4`, `q = 4`, `α = 21/80`), part 5 (6080 quads). -/

namespace LeanCH.DistFlagN4

theorem eval4_p5_c0 : (((validFlagsFor (2, 3)).drop 24).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p5_c1 : (((validFlagsFor (2, 3)).drop 25).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p5_c2 : (((validFlagsFor (2, 3)).drop 26).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p5_c3 : (((validFlagsFor (2, 3)).drop 27).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p5_c4 : (((validFlagsFor (2, 3)).drop 28).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p5_c5 : (((validFlagsFor (2, 3)).drop 29).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p5_c6 : (((validFlagsFor (2, 3)).drop 30).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p5_c7 : (((validFlagsFor (2, 3)).drop 31).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p5_c8 : (((validFlagsFor (2, 3)).drop 32).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p5_c9 : (((validFlagsFor (2, 3)).drop 33).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p5_c10 : (((validFlagsFor (2, 3)).drop 34).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p5_c11 : (((validFlagsFor (2, 3)).drop 35).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p5_c12 : (((validFlagsFor (2, 3)).drop 36).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p5_c13 : (((validFlagsFor (2, 3)).drop 37).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p5_c14 : (((validFlagsFor (2, 3)).drop 38).take 2).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p5_c15 : (((validFlagsFor (2, 3)).drop 40).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p5_c16 : (((validFlagsFor (2, 3)).drop 41).take 2).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel
theorem eval4_p5_c17 : (((validFlagsFor (2, 3)).drop 43).take 1).all (fun f => checkFlagSliceFast cert_q4_21_80 fastTables_q4_21_80 (2, 3) f.1 f.2) = true := by decide +kernel

end LeanCH.DistFlagN4
