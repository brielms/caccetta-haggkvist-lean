import checkpoints.compromise_seventeen_20261202.compact.paths11_11.weights
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g0
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g1
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g3
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g4
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g5
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g6
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g7
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g9
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g11
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g18
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g19
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g20
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g21
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g22
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g23
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g30
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g31
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g33
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g34
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g35
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g45
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.g46

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CH.CompromiseGeneric.Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_11_11
open CH.CompromiseGeneric CH.CompromiseGeneric.PairMoment CH.CompromiseGeneric.BudgetTable

def gram (p x y : Nat) : Int := match p with
  | 0 => G0.value x y
  | 1 => G1.value x y
  | 3 => G3.value x y
  | 4 => G4.value x y
  | 5 => G5.value x y
  | 6 => G6.value x y
  | 7 => G7.value x y
  | 9 => G9.value x y
  | 11 => G11.value x y
  | 18 => G18.value x y
  | 19 => G19.value x y
  | 20 => G20.value x y
  | 21 => G21.value x y
  | 22 => G22.value x y
  | 23 => G23.value x y
  | 30 => G30.value x y
  | 31 => G31.value x y
  | 33 => G33.value x y
  | 34 => G34.value x y
  | 35 => G35.value x y
  | 45 => G45.value x y
  | 46 => G46.value x y
  | _ => 0
def value := Ports.score shape weights ports portWeights gram

end CH.CompromiseGeneric.Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_11_11
