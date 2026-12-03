import checkpoints.compromise_sixteen_20261202.tagminimal.data
import checkpoints.compromise_sixteen_20261202.tagminimal.proof0
import checkpoints.compromise_sixteen_20261202.tagminimal.proof1
import checkpoints.compromise_sixteen_20261202.tagminimal.proof4
import checkpoints.compromise_sixteen_20261202.tagminimal.proof5
import checkpoints.compromise_sixteen_20261202.tagminimal.proof6
import checkpoints.compromise_sixteen_20261202.tagminimal.proof7
import checkpoints.compromise_sixteen_20261202.tagminimal.proof9
import checkpoints.compromise_sixteen_20261202.tagminimal.proof10
import checkpoints.compromise_sixteen_20261202.tagminimal.proof12
import checkpoints.compromise_sixteen_20261202.tagminimal.proof14
import checkpoints.compromise_sixteen_20261202.tagminimal.proof15
import checkpoints.compromise_sixteen_20261202.tagminimal.proof17
import checkpoints.compromise_sixteen_20261202.tagminimal.proof22
import checkpoints.compromise_sixteen_20261202.tagminimal.proof24
import checkpoints.compromise_sixteen_20261202.tagminimal.proof25
import checkpoints.compromise_sixteen_20261202.tagminimal.proof27
import checkpoints.compromise_sixteen_20261202.tagminimal.proof28
import checkpoints.compromise_sixteen_20261202.tagminimal.proof30
import checkpoints.compromise_sixteen_20261202.tagminimal.proof32
import checkpoints.compromise_sixteen_20261202.tagminimal.proof33
import checkpoints.compromise_sixteen_20261202.tagminimal.proof35
import checkpoints.compromise_sixteen_20261202.tagminimal.proof42
import checkpoints.compromise_sixteen_20261202.tagminimal.proof43
import checkpoints.compromise_sixteen_20261202.tagminimal.proof46
import checkpoints.compromise_sixteen_20261202.tagminimal.proof47
import checkpoints.compromise_sixteen_20261202.tagminimal.proof48
import checkpoints.compromise_sixteen_20261202.tagminimal.proof49
import checkpoints.compromise_sixteen_20261202.tagminimal.proof50
import checkpoints.compromise_sixteen_20261202.tagminimal.proof51
import checkpoints.compromise_sixteen_20261202.tagminimal.proof52
import checkpoints.compromise_sixteen_20261202.tagminimal.proof53
import checkpoints.compromise_sixteen_20261202.tagminimal.proof64
import checkpoints.compromise_sixteen_20261202.tagminimal.proof66
import checkpoints.compromise_sixteen_20261202.tagminimal.proof67
import checkpoints.compromise_sixteen_20261202.tagminimal.proof68
import checkpoints.compromise_sixteen_20261202.tagminimal.proof69
import checkpoints.compromise_sixteen_20261202.tagminimal.proof70
import checkpoints.compromise_sixteen_20261202.tagminimal.proof71
import checkpoints.compromise_sixteen_20261202.tagminimal.proof84
import checkpoints.compromise_sixteen_20261202.tagminimal.proof85
import checkpoints.compromise_sixteen_20261202.tagminimal.proof88
import checkpoints.compromise_sixteen_20261202.tagminimal.proof89
import checkpoints.compromise_sixteen_20261202.tagminimal.proof106

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CH.CompromiseGeneric.TagCases.n48d16h17
open CH.CompromiseGeneric CH.CompromiseGeneric.Tagged CH.CompromiseGeneric.PairMoment

def factors (p : Nat) : Factors := match p with
  | 0 => G0.factors
  | 1 => G1.factors
  | 4 => G4.factors
  | 5 => G5.factors
  | 6 => G6.factors
  | 7 => G7.factors
  | 9 => G9.factors
  | 10 => G10.factors
  | 12 => G12.factors
  | 14 => G14.factors
  | 15 => G15.factors
  | 17 => G17.factors
  | 22 => G22.factors
  | 24 => G24.factors
  | 25 => G25.factors
  | 27 => G27.factors
  | 28 => G28.factors
  | 30 => G30.factors
  | 32 => G32.factors
  | 33 => G33.factors
  | 35 => G35.factors
  | 42 => G42.factors
  | 43 => G43.factors
  | 46 => G46.factors
  | 47 => G47.factors
  | 48 => G48.factors
  | 49 => G49.factors
  | 50 => G50.factors
  | 51 => G51.factors
  | 52 => G52.factors
  | 53 => G53.factors
  | 64 => G64.factors
  | 66 => G66.factors
  | 67 => G67.factors
  | 68 => G68.factors
  | 69 => G69.factors
  | 70 => G70.factors
  | 71 => G71.factors
  | 84 => G84.factors
  | 85 => G85.factors
  | 88 => G88.factors
  | 89 => G89.factors
  | 106 => G106.factors
  | _ => []
def index (p x : Nat) : Nat := match p with
  | 0 => (G0.idx x).val
  | 1 => (G1.idx x).val
  | 4 => (G4.idx x).val
  | 5 => (G5.idx x).val
  | 6 => (G6.idx x).val
  | 7 => (G7.idx x).val
  | 9 => (G9.idx x).val
  | 10 => (G10.idx x).val
  | 12 => (G12.idx x).val
  | 14 => (G14.idx x).val
  | 15 => (G15.idx x).val
  | 17 => (G17.idx x).val
  | 22 => (G22.idx x).val
  | 24 => (G24.idx x).val
  | 25 => (G25.idx x).val
  | 27 => (G27.idx x).val
  | 28 => (G28.idx x).val
  | 30 => (G30.idx x).val
  | 32 => (G32.idx x).val
  | 33 => (G33.idx x).val
  | 35 => (G35.idx x).val
  | 42 => (G42.idx x).val
  | 43 => (G43.idx x).val
  | 46 => (G46.idx x).val
  | 47 => (G47.idx x).val
  | 48 => (G48.idx x).val
  | 49 => (G49.idx x).val
  | 50 => (G50.idx x).val
  | 51 => (G51.idx x).val
  | 52 => (G52.idx x).val
  | 53 => (G53.idx x).val
  | 64 => (G64.idx x).val
  | 66 => (G66.idx x).val
  | 67 => (G67.idx x).val
  | 68 => (G68.idx x).val
  | 69 => (G69.idx x).val
  | 70 => (G70.idx x).val
  | 71 => (G71.idx x).val
  | 84 => (G84.idx x).val
  | 85 => (G85.idx x).val
  | 88 => (G88.idx x).val
  | 89 => (G89.idx x).val
  | 106 => (G106.idx x).val
  | _ => 0
theorem gram_correct : ∀ p x y, gram p x y=dot (factors p) (index p x) (index p y)
  | 0,x,y => G0.exactValue x y
  | 1,x,y => G1.exactValue x y
  | 2,_,_ => rfl
  | 3,_,_ => rfl
  | 4,x,y => G4.exactValue x y
  | 5,x,y => G5.exactValue x y
  | 6,x,y => G6.exactValue x y
  | 7,x,y => G7.exactValue x y
  | 8,_,_ => rfl
  | 9,x,y => G9.exactValue x y
  | 10,x,y => G10.exactValue x y
  | 11,_,_ => rfl
  | 12,x,y => G12.exactValue x y
  | 13,_,_ => rfl
  | 14,x,y => G14.exactValue x y
  | 15,x,y => G15.exactValue x y
  | 16,_,_ => rfl
  | 17,x,y => G17.exactValue x y
  | 18,_,_ => rfl
  | 19,_,_ => rfl
  | 20,_,_ => rfl
  | 21,_,_ => rfl
  | 22,x,y => G22.exactValue x y
  | 23,_,_ => rfl
  | 24,x,y => G24.exactValue x y
  | 25,x,y => G25.exactValue x y
  | 26,_,_ => rfl
  | 27,x,y => G27.exactValue x y
  | 28,x,y => G28.exactValue x y
  | 29,_,_ => rfl
  | 30,x,y => G30.exactValue x y
  | 31,_,_ => rfl
  | 32,x,y => G32.exactValue x y
  | 33,x,y => G33.exactValue x y
  | 34,_,_ => rfl
  | 35,x,y => G35.exactValue x y
  | 36,_,_ => rfl
  | 37,_,_ => rfl
  | 38,_,_ => rfl
  | 39,_,_ => rfl
  | 40,_,_ => rfl
  | 41,_,_ => rfl
  | 42,x,y => G42.exactValue x y
  | 43,x,y => G43.exactValue x y
  | 44,_,_ => rfl
  | 45,_,_ => rfl
  | 46,x,y => G46.exactValue x y
  | 47,x,y => G47.exactValue x y
  | 48,x,y => G48.exactValue x y
  | 49,x,y => G49.exactValue x y
  | 50,x,y => G50.exactValue x y
  | 51,x,y => G51.exactValue x y
  | 52,x,y => G52.exactValue x y
  | 53,x,y => G53.exactValue x y
  | 54,_,_ => rfl
  | 55,_,_ => rfl
  | 56,_,_ => rfl
  | 57,_,_ => rfl
  | 58,_,_ => rfl
  | 59,_,_ => rfl
  | 60,_,_ => rfl
  | 61,_,_ => rfl
  | 62,_,_ => rfl
  | 63,_,_ => rfl
  | 64,x,y => G64.exactValue x y
  | 65,_,_ => rfl
  | 66,x,y => G66.exactValue x y
  | 67,x,y => G67.exactValue x y
  | 68,x,y => G68.exactValue x y
  | 69,x,y => G69.exactValue x y
  | 70,x,y => G70.exactValue x y
  | 71,x,y => G71.exactValue x y
  | 72,_,_ => rfl
  | 73,_,_ => rfl
  | 74,_,_ => rfl
  | 75,_,_ => rfl
  | 76,_,_ => rfl
  | 77,_,_ => rfl
  | 78,_,_ => rfl
  | 79,_,_ => rfl
  | 80,_,_ => rfl
  | 81,_,_ => rfl
  | 82,_,_ => rfl
  | 83,_,_ => rfl
  | 84,x,y => G84.exactValue x y
  | 85,x,y => G85.exactValue x y
  | 86,_,_ => rfl
  | 87,_,_ => rfl
  | 88,x,y => G88.exactValue x y
  | 89,x,y => G89.exactValue x y
  | 90,_,_ => rfl
  | 91,_,_ => rfl
  | 92,_,_ => rfl
  | 93,_,_ => rfl
  | 94,_,_ => rfl
  | 95,_,_ => rfl
  | 96,_,_ => rfl
  | 97,_,_ => rfl
  | 98,_,_ => rfl
  | 99,_,_ => rfl
  | 100,_,_ => rfl
  | 101,_,_ => rfl
  | 102,_,_ => rfl
  | 103,_,_ => rfl
  | 104,_,_ => rfl
  | 105,_,_ => rfl
  | 106,x,y => G106.exactValue x y
  | _+107,_,_ => rfl

end CH.CompromiseGeneric.TagCases.n48d16h17
