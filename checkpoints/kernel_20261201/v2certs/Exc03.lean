import checkpoints.kernel_20261201.v2certs.Defs

namespace LeanCH.Kernel.PairBoostV2Certs

theorem cert_exc03 : ([(24, 22), (25, 24), (26, 24), (27, 26)] : List (Nat × Nat)).all (fun p => checkExcursionCellN p.1 p.2) = true := by
  decide +kernel

end LeanCH.Kernel.PairBoostV2Certs
