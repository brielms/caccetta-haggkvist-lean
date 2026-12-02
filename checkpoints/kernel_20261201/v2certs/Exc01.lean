import checkpoints.kernel_20261201.v2certs.Defs

namespace LeanCH.Kernel.PairBoostV2Certs

theorem cert_exc01 : ([(14, 13), (16, 15), (18, 17), (19, 18)] : List (Nat × Nat)).all (fun p => checkExcursionCellN p.1 p.2) = true := by
  decide +kernel

end LeanCH.Kernel.PairBoostV2Certs
