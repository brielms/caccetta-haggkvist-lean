import checkpoints.kernel_20261201.v2certs.Defs

namespace LeanCH.Kernel.PairBoostV2Certs

theorem cert_exc02 : ([(20, 18), (21, 20), (22, 20), (23, 22)] : List (Nat × Nat)).all (fun p => checkExcursionCellN p.1 p.2) = true := by
  decide +kernel

end LeanCH.Kernel.PairBoostV2Certs
