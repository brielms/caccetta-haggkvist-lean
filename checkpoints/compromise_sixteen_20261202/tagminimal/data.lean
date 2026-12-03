import checkpoints.compromise_sixteen_20261202.tagminimal.weights
import checkpoints.compromise_sixteen_20261202.tagminimal.g0
import checkpoints.compromise_sixteen_20261202.tagminimal.g1
import checkpoints.compromise_sixteen_20261202.tagminimal.g4
import checkpoints.compromise_sixteen_20261202.tagminimal.g5
import checkpoints.compromise_sixteen_20261202.tagminimal.g6
import checkpoints.compromise_sixteen_20261202.tagminimal.g7
import checkpoints.compromise_sixteen_20261202.tagminimal.g9
import checkpoints.compromise_sixteen_20261202.tagminimal.g10
import checkpoints.compromise_sixteen_20261202.tagminimal.g12
import checkpoints.compromise_sixteen_20261202.tagminimal.g14
import checkpoints.compromise_sixteen_20261202.tagminimal.g15
import checkpoints.compromise_sixteen_20261202.tagminimal.g17
import checkpoints.compromise_sixteen_20261202.tagminimal.g22
import checkpoints.compromise_sixteen_20261202.tagminimal.g24
import checkpoints.compromise_sixteen_20261202.tagminimal.g25
import checkpoints.compromise_sixteen_20261202.tagminimal.g27
import checkpoints.compromise_sixteen_20261202.tagminimal.g28
import checkpoints.compromise_sixteen_20261202.tagminimal.g30
import checkpoints.compromise_sixteen_20261202.tagminimal.g32
import checkpoints.compromise_sixteen_20261202.tagminimal.g33
import checkpoints.compromise_sixteen_20261202.tagminimal.g35
import checkpoints.compromise_sixteen_20261202.tagminimal.g42
import checkpoints.compromise_sixteen_20261202.tagminimal.g43
import checkpoints.compromise_sixteen_20261202.tagminimal.g46
import checkpoints.compromise_sixteen_20261202.tagminimal.g47
import checkpoints.compromise_sixteen_20261202.tagminimal.g48
import checkpoints.compromise_sixteen_20261202.tagminimal.g49
import checkpoints.compromise_sixteen_20261202.tagminimal.g50
import checkpoints.compromise_sixteen_20261202.tagminimal.g51
import checkpoints.compromise_sixteen_20261202.tagminimal.g52
import checkpoints.compromise_sixteen_20261202.tagminimal.g53
import checkpoints.compromise_sixteen_20261202.tagminimal.g64
import checkpoints.compromise_sixteen_20261202.tagminimal.g66
import checkpoints.compromise_sixteen_20261202.tagminimal.g67
import checkpoints.compromise_sixteen_20261202.tagminimal.g68
import checkpoints.compromise_sixteen_20261202.tagminimal.g69
import checkpoints.compromise_sixteen_20261202.tagminimal.g70
import checkpoints.compromise_sixteen_20261202.tagminimal.g71
import checkpoints.compromise_sixteen_20261202.tagminimal.g84
import checkpoints.compromise_sixteen_20261202.tagminimal.g85
import checkpoints.compromise_sixteen_20261202.tagminimal.g88
import checkpoints.compromise_sixteen_20261202.tagminimal.g89
import checkpoints.compromise_sixteen_20261202.tagminimal.g106

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CH.CompromiseGeneric.TagCases.n48d16h17
open CH.CompromiseGeneric CH.CompromiseGeneric.Tagged CH.CompromiseGeneric.PairMoment

def gram (p x y : Nat) : Int := match p with
  | 0 => G0.value x y
  | 1 => G1.value x y
  | 4 => G4.value x y
  | 5 => G5.value x y
  | 6 => G6.value x y
  | 7 => G7.value x y
  | 9 => G9.value x y
  | 10 => G10.value x y
  | 12 => G12.value x y
  | 14 => G14.value x y
  | 15 => G15.value x y
  | 17 => G17.value x y
  | 22 => G22.value x y
  | 24 => G24.value x y
  | 25 => G25.value x y
  | 27 => G27.value x y
  | 28 => G28.value x y
  | 30 => G30.value x y
  | 32 => G32.value x y
  | 33 => G33.value x y
  | 35 => G35.value x y
  | 42 => G42.value x y
  | 43 => G43.value x y
  | 46 => G46.value x y
  | 47 => G47.value x y
  | 48 => G48.value x y
  | 49 => G49.value x y
  | 50 => G50.value x y
  | 51 => G51.value x y
  | 52 => G52.value x y
  | 53 => G53.value x y
  | 64 => G64.value x y
  | 66 => G66.value x y
  | 67 => G67.value x y
  | 68 => G68.value x y
  | 69 => G69.value x y
  | 70 => G70.value x y
  | 71 => G71.value x y
  | 84 => G84.value x y
  | 85 => G85.value x y
  | 88 => G88.value x y
  | 89 => G89.value x y
  | 106 => G106.value x y
  | _ => 0
def value := score frame weights gram fee
def pass (a b c d : Nat) := !(a≤b && b≤c && c≤d) || palette frame plain value a b c d

end CH.CompromiseGeneric.TagCases.n48d16h17
