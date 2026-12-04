import checkpoints.compromise_eighteen_20261202.max20.Palette
import checkpoints.compromise_eighteen_20261202.max20.packed.weights
import checkpoints.compromise_eighteen_20261202.max20.packed.g0
import checkpoints.compromise_eighteen_20261202.max20.packed.g1
import checkpoints.compromise_eighteen_20261202.max20.packed.g6
import checkpoints.compromise_eighteen_20261202.max20.packed.g7
import checkpoints.compromise_eighteen_20261202.max20.packed.g9
import checkpoints.compromise_eighteen_20261202.max20.packed.g10
import checkpoints.compromise_eighteen_20261202.max20.packed.g12
import checkpoints.compromise_eighteen_20261202.max20.packed.g14
import checkpoints.compromise_eighteen_20261202.max20.packed.g42
import checkpoints.compromise_eighteen_20261202.max20.packed.g43
import checkpoints.compromise_eighteen_20261202.max20.packed.g46
import checkpoints.compromise_eighteen_20261202.max20.packed.g47
import checkpoints.compromise_eighteen_20261202.max20.packed.g48
import checkpoints.compromise_eighteen_20261202.max20.packed.g49
import checkpoints.compromise_eighteen_20261202.max20.packed.g50
import checkpoints.compromise_eighteen_20261202.max20.packed.g66
import checkpoints.compromise_eighteen_20261202.max20.packed.g67
import checkpoints.compromise_eighteen_20261202.max20.packed.g68
import checkpoints.compromise_eighteen_20261202.max20.packed.g84
import checkpoints.compromise_eighteen_20261202.max20.packed.g85

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CH.CompromiseGeneric.TagCases.n54d18h20
open CH.CompromiseGeneric CH.CompromiseGeneric.Tagged CH.CompromiseGeneric.PairMoment

def gram (p x y : Nat) : Int := match p with
  | 0 => G0.value x y
  | 1 => G1.value x y
  | 6 => G6.value x y
  | 7 => G7.value x y
  | 9 => G9.value x y
  | 10 => G10.value x y
  | 12 => G12.value x y
  | 14 => G14.value x y
  | 42 => G42.value x y
  | 43 => G43.value x y
  | 46 => G46.value x y
  | 47 => G47.value x y
  | 48 => G48.value x y
  | 49 => G49.value x y
  | 50 => G50.value x y
  | 66 => G66.value x y
  | 67 => G67.value x y
  | 68 => G68.value x y
  | 84 => G84.value x y
  | 85 => G85.value x y
  | _ => 0
def value := score frame weights gram fee
def pass (a b c d : Nat) := !(a≤b && b≤c && c≤d && packedPalette a b c d) || palette frame plain value a b c d

end CH.CompromiseGeneric.TagCases.n54d18h20
