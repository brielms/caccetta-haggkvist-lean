import checkpoints.kernel_20261201.v2certs.Defs

namespace LeanCH.Kernel.PairBoostV2Certs

theorem cert_exc04 : ([(28, 26), (30, 28), (32, 30), (38, 37)] : List (Nat × Nat)).all (fun p => checkExcursionCellN p.1 p.2) = true := by
  decide +kernel

end LeanCH.Kernel.PairBoostV2Certs
