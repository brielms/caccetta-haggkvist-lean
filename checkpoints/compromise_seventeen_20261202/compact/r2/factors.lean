import checkpoints.compromise_seventeen_20261202.compact.r2.data
import checkpoints.compromise_seventeen_20261202.compact.r2.proof0
import checkpoints.compromise_seventeen_20261202.compact.r2.proof1
import checkpoints.compromise_seventeen_20261202.compact.r2.proof3
import checkpoints.compromise_seventeen_20261202.compact.r2.proof4
import checkpoints.compromise_seventeen_20261202.compact.r2.proof5
import checkpoints.compromise_seventeen_20261202.compact.r2.proof6
import checkpoints.compromise_seventeen_20261202.compact.r2.proof7
import checkpoints.compromise_seventeen_20261202.compact.r2.proof9
import checkpoints.compromise_seventeen_20261202.compact.r2.proof11
import checkpoints.compromise_seventeen_20261202.compact.r2.proof15
import checkpoints.compromise_seventeen_20261202.compact.r2.proof16
import checkpoints.compromise_seventeen_20261202.compact.r2.proof18
import checkpoints.compromise_seventeen_20261202.compact.r2.proof19
import checkpoints.compromise_seventeen_20261202.compact.r2.proof20
import checkpoints.compromise_seventeen_20261202.compact.r2.proof21
import checkpoints.compromise_seventeen_20261202.compact.r2.proof22
import checkpoints.compromise_seventeen_20261202.compact.r2.proof23
import checkpoints.compromise_seventeen_20261202.compact.r2.proof30
import checkpoints.compromise_seventeen_20261202.compact.r2.proof31
import checkpoints.compromise_seventeen_20261202.compact.r2.proof33
import checkpoints.compromise_seventeen_20261202.compact.r2.proof34
import checkpoints.compromise_seventeen_20261202.compact.r2.proof35
import checkpoints.compromise_seventeen_20261202.compact.r2.proof45
import checkpoints.compromise_seventeen_20261202.compact.r2.proof46

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CH.CompromiseGeneric.Compact.n51_d17_h18_r2
open CH.CompromiseGeneric CH.CompromiseGeneric.PairMoment CH.CompromiseGeneric.BudgetTable

def factors (p : Nat) : Factors := match p with
  | 0 => pullFactors (fun x => (G0.idx x).val) G0.factors
  | 1 => pullFactors (fun x => (G1.idx x).val) G1.factors
  | 3 => pullFactors (fun x => (G3.idx x).val) G3.factors
  | 4 => pullFactors (fun x => (G4.idx x).val) G4.factors
  | 5 => pullFactors (fun x => (G5.idx x).val) G5.factors
  | 6 => pullFactors (fun x => (G6.idx x).val) G6.factors
  | 7 => pullFactors (fun x => (G7.idx x).val) G7.factors
  | 9 => pullFactors (fun x => (G9.idx x).val) G9.factors
  | 11 => pullFactors (fun x => (G11.idx x).val) G11.factors
  | 15 => pullFactors (fun x => (G15.idx x).val) G15.factors
  | 16 => pullFactors (fun x => (G16.idx x).val) G16.factors
  | 18 => pullFactors (fun x => (G18.idx x).val) G18.factors
  | 19 => pullFactors (fun x => (G19.idx x).val) G19.factors
  | 20 => pullFactors (fun x => (G20.idx x).val) G20.factors
  | 21 => pullFactors (fun x => (G21.idx x).val) G21.factors
  | 22 => pullFactors (fun x => (G22.idx x).val) G22.factors
  | 23 => pullFactors (fun x => (G23.idx x).val) G23.factors
  | 30 => pullFactors (fun x => (G30.idx x).val) G30.factors
  | 31 => pullFactors (fun x => (G31.idx x).val) G31.factors
  | 33 => pullFactors (fun x => (G33.idx x).val) G33.factors
  | 34 => pullFactors (fun x => (G34.idx x).val) G34.factors
  | 35 => pullFactors (fun x => (G35.idx x).val) G35.factors
  | 45 => pullFactors (fun x => (G45.idx x).val) G45.factors
  | 46 => pullFactors (fun x => (G46.idx x).val) G46.factors
  | _ => []
theorem gram_correct : ∀ p x y, gram p x y=dot (factors p) x y
  | 0,x,y => by simpa only [gram,factors,dot_pull] using G0.exactValue x y
  | 1,x,y => by simpa only [gram,factors,dot_pull] using G1.exactValue x y
  | 2,_,_ => rfl
  | 3,x,y => by simpa only [gram,factors,dot_pull] using G3.exactValue x y
  | 4,x,y => by simpa only [gram,factors,dot_pull] using G4.exactValue x y
  | 5,x,y => by simpa only [gram,factors,dot_pull] using G5.exactValue x y
  | 6,x,y => by simpa only [gram,factors,dot_pull] using G6.exactValue x y
  | 7,x,y => by simpa only [gram,factors,dot_pull] using G7.exactValue x y
  | 8,_,_ => rfl
  | 9,x,y => by simpa only [gram,factors,dot_pull] using G9.exactValue x y
  | 10,_,_ => rfl
  | 11,x,y => by simpa only [gram,factors,dot_pull] using G11.exactValue x y
  | 12,_,_ => rfl
  | 13,_,_ => rfl
  | 14,_,_ => rfl
  | 15,x,y => by simpa only [gram,factors,dot_pull] using G15.exactValue x y
  | 16,x,y => by simpa only [gram,factors,dot_pull] using G16.exactValue x y
  | 17,_,_ => rfl
  | 18,x,y => by simpa only [gram,factors,dot_pull] using G18.exactValue x y
  | 19,x,y => by simpa only [gram,factors,dot_pull] using G19.exactValue x y
  | 20,x,y => by simpa only [gram,factors,dot_pull] using G20.exactValue x y
  | 21,x,y => by simpa only [gram,factors,dot_pull] using G21.exactValue x y
  | 22,x,y => by simpa only [gram,factors,dot_pull] using G22.exactValue x y
  | 23,x,y => by simpa only [gram,factors,dot_pull] using G23.exactValue x y
  | 24,_,_ => rfl
  | 25,_,_ => rfl
  | 26,_,_ => rfl
  | 27,_,_ => rfl
  | 28,_,_ => rfl
  | 29,_,_ => rfl
  | 30,x,y => by simpa only [gram,factors,dot_pull] using G30.exactValue x y
  | 31,x,y => by simpa only [gram,factors,dot_pull] using G31.exactValue x y
  | 32,_,_ => rfl
  | 33,x,y => by simpa only [gram,factors,dot_pull] using G33.exactValue x y
  | 34,x,y => by simpa only [gram,factors,dot_pull] using G34.exactValue x y
  | 35,x,y => by simpa only [gram,factors,dot_pull] using G35.exactValue x y
  | 36,_,_ => rfl
  | 37,_,_ => rfl
  | 38,_,_ => rfl
  | 39,_,_ => rfl
  | 40,_,_ => rfl
  | 41,_,_ => rfl
  | 42,_,_ => rfl
  | 43,_,_ => rfl
  | 44,_,_ => rfl
  | 45,x,y => by simpa only [gram,factors,dot_pull] using G45.exactValue x y
  | 46,x,y => by simpa only [gram,factors,dot_pull] using G46.exactValue x y
  | _+47,_,_ => rfl

end CH.CompromiseGeneric.Compact.n51_d17_h18_r2
