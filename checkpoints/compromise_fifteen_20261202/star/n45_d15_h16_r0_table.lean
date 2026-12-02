import checkpoints.compromise_fifteen_20261202.star.n45_d15_h16_r0_data
import checkpoints.compromise_fifteen_20261202.star.n45_d15_h16_r0_weights

namespace CH.CompromiseGeneric.Cases.n45_d15_h16_r0
open StarSampling
def starNet : FullFour.Score := fun a b c v ab ac av bc bv cv =>
  score a b c v ab ac av bc bv cv + sampleScore 44 starWeights a b c v ab ac av bc bv cv
def cachedStar : FullFour.Score := fun a b c v ab ac av bc bv cv =>
  cachedScore a b c v ab ac av bc bv cv + sampleScore 44 starWeights a b c v ab ac av bc bv cv
theorem cachedStar_eq : cachedStar=starNet :=
  congrArg (fun (g : FullFour.Score) a b c v ab ac av bc bv cv =>
    g a b c v ab ac av bc bv cv + sampleScore 44 starWeights a b c v ab ac av bc bv cv) cachedScore_eq

end CH.CompromiseGeneric.Cases.n45_d15_h16_r0
