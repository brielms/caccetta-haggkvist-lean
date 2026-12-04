import checkpoints.compromise_eighteen_20261202.max20.packed.data
import checkpoints.compromise_eighteen_20261202.max20.packed.proof0
import checkpoints.compromise_eighteen_20261202.max20.packed.proof1
import checkpoints.compromise_eighteen_20261202.max20.packed.proof6
import checkpoints.compromise_eighteen_20261202.max20.packed.proof7
import checkpoints.compromise_eighteen_20261202.max20.packed.proof9
import checkpoints.compromise_eighteen_20261202.max20.packed.proof10
import checkpoints.compromise_eighteen_20261202.max20.packed.proof12
import checkpoints.compromise_eighteen_20261202.max20.packed.proof14
import checkpoints.compromise_eighteen_20261202.max20.packed.proof42
import checkpoints.compromise_eighteen_20261202.max20.packed.proof43
import checkpoints.compromise_eighteen_20261202.max20.packed.proof46
import checkpoints.compromise_eighteen_20261202.max20.packed.proof47
import checkpoints.compromise_eighteen_20261202.max20.packed.proof48
import checkpoints.compromise_eighteen_20261202.max20.packed.proof49
import checkpoints.compromise_eighteen_20261202.max20.packed.proof50
import checkpoints.compromise_eighteen_20261202.max20.packed.proof66
import checkpoints.compromise_eighteen_20261202.max20.packed.proof67
import checkpoints.compromise_eighteen_20261202.max20.packed.proof68
import checkpoints.compromise_eighteen_20261202.max20.packed.proof84
import checkpoints.compromise_eighteen_20261202.max20.packed.proof85

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CH.CompromiseGeneric.TagCases.n54d18h20
open CH.CompromiseGeneric CH.CompromiseGeneric.Tagged CH.CompromiseGeneric.PairMoment

def factors (p : Nat) : Factors := match p with
  | 0 => G0.factors
  | 1 => G1.factors
  | 6 => G6.factors
  | 7 => G7.factors
  | 9 => G9.factors
  | 10 => G10.factors
  | 12 => G12.factors
  | 14 => G14.factors
  | 42 => G42.factors
  | 43 => G43.factors
  | 46 => G46.factors
  | 47 => G47.factors
  | 48 => G48.factors
  | 49 => G49.factors
  | 50 => G50.factors
  | 66 => G66.factors
  | 67 => G67.factors
  | 68 => G68.factors
  | 84 => G84.factors
  | 85 => G85.factors
  | _ => []
def index (p x : Nat) : Nat := match p with
  | 0 => (G0.idx x).val
  | 1 => (G1.idx x).val
  | 6 => (G6.idx x).val
  | 7 => (G7.idx x).val
  | 9 => (G9.idx x).val
  | 10 => (G10.idx x).val
  | 12 => (G12.idx x).val
  | 14 => (G14.idx x).val
  | 42 => (G42.idx x).val
  | 43 => (G43.idx x).val
  | 46 => (G46.idx x).val
  | 47 => (G47.idx x).val
  | 48 => (G48.idx x).val
  | 49 => (G49.idx x).val
  | 50 => (G50.idx x).val
  | 66 => (G66.idx x).val
  | 67 => (G67.idx x).val
  | 68 => (G68.idx x).val
  | 84 => (G84.idx x).val
  | 85 => (G85.idx x).val
  | _ => 0
theorem gram_correct : ∀ p x y, gram p x y=dot (factors p) (index p x) (index p y)
  | 0,x,y => G0.exactValue x y
  | 1,x,y => G1.exactValue x y
  | 2,_,_ => rfl
  | 3,_,_ => rfl
  | 4,_,_ => rfl
  | 5,_,_ => rfl
  | 6,x,y => G6.exactValue x y
  | 7,x,y => G7.exactValue x y
  | 8,_,_ => rfl
  | 9,x,y => G9.exactValue x y
  | 10,x,y => G10.exactValue x y
  | 11,_,_ => rfl
  | 12,x,y => G12.exactValue x y
  | 13,_,_ => rfl
  | 14,x,y => G14.exactValue x y
  | 15,_,_ => rfl
  | 16,_,_ => rfl
  | 17,_,_ => rfl
  | 18,_,_ => rfl
  | 19,_,_ => rfl
  | 20,_,_ => rfl
  | 21,_,_ => rfl
  | 22,_,_ => rfl
  | 23,_,_ => rfl
  | 24,_,_ => rfl
  | 25,_,_ => rfl
  | 26,_,_ => rfl
  | 27,_,_ => rfl
  | 28,_,_ => rfl
  | 29,_,_ => rfl
  | 30,_,_ => rfl
  | 31,_,_ => rfl
  | 32,_,_ => rfl
  | 33,_,_ => rfl
  | 34,_,_ => rfl
  | 35,_,_ => rfl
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
  | 51,_,_ => rfl
  | 52,_,_ => rfl
  | 53,_,_ => rfl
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
  | 64,_,_ => rfl
  | 65,_,_ => rfl
  | 66,x,y => G66.exactValue x y
  | 67,x,y => G67.exactValue x y
  | 68,x,y => G68.exactValue x y
  | 69,_,_ => rfl
  | 70,_,_ => rfl
  | 71,_,_ => rfl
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
  | _+86,_,_ => rfl

end CH.CompromiseGeneric.TagCases.n54d18h20
