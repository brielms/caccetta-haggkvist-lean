import checkpoints.compromise_seventeen_20261202.compact.r3.data
import checkpoints.compromise_seventeen_20261202.compact.r3.proof0
import checkpoints.compromise_seventeen_20261202.compact.r3.proof1
import checkpoints.compromise_seventeen_20261202.compact.r3.proof3
import checkpoints.compromise_seventeen_20261202.compact.r3.proof4
import checkpoints.compromise_seventeen_20261202.compact.r3.proof5
import checkpoints.compromise_seventeen_20261202.compact.r3.proof6
import checkpoints.compromise_seventeen_20261202.compact.r3.proof7
import checkpoints.compromise_seventeen_20261202.compact.r3.proof9
import checkpoints.compromise_seventeen_20261202.compact.r3.proof11
import checkpoints.compromise_seventeen_20261202.compact.r3.proof15
import checkpoints.compromise_seventeen_20261202.compact.r3.proof16
import checkpoints.compromise_seventeen_20261202.compact.r3.proof18
import checkpoints.compromise_seventeen_20261202.compact.r3.proof19
import checkpoints.compromise_seventeen_20261202.compact.r3.proof20
import checkpoints.compromise_seventeen_20261202.compact.r3.proof21
import checkpoints.compromise_seventeen_20261202.compact.r3.proof22
import checkpoints.compromise_seventeen_20261202.compact.r3.proof23
import checkpoints.compromise_seventeen_20261202.compact.r3.proof30
import checkpoints.compromise_seventeen_20261202.compact.r3.proof31
import checkpoints.compromise_seventeen_20261202.compact.r3.proof33
import checkpoints.compromise_seventeen_20261202.compact.r3.proof34
import checkpoints.compromise_seventeen_20261202.compact.r3.proof35
import checkpoints.compromise_seventeen_20261202.compact.r3.proof45
import checkpoints.compromise_seventeen_20261202.compact.r3.proof46

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CH.CompromiseGeneric.Compact.n51_d17_h18_r3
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
  | 0,x,y => by
    change G0.value x y=dot (pullFactors (fun j => (G0.idx j).val) G0.factors) x y
    rw [dot_pull]; exact G0.exactValue x y
  | 1,x,y => by
    change G1.value x y=dot (pullFactors (fun j => (G1.idx j).val) G1.factors) x y
    rw [dot_pull]; exact G1.exactValue x y
  | 2,_,_ => rfl
  | 3,x,y => by
    change G3.value x y=dot (pullFactors (fun j => (G3.idx j).val) G3.factors) x y
    rw [dot_pull]; exact G3.exactValue x y
  | 4,x,y => by
    change G4.value x y=dot (pullFactors (fun j => (G4.idx j).val) G4.factors) x y
    rw [dot_pull]; exact G4.exactValue x y
  | 5,x,y => by
    change G5.value x y=dot (pullFactors (fun j => (G5.idx j).val) G5.factors) x y
    rw [dot_pull]; exact G5.exactValue x y
  | 6,x,y => by
    change G6.value x y=dot (pullFactors (fun j => (G6.idx j).val) G6.factors) x y
    rw [dot_pull]; exact G6.exactValue x y
  | 7,x,y => by
    change G7.value x y=dot (pullFactors (fun j => (G7.idx j).val) G7.factors) x y
    rw [dot_pull]; exact G7.exactValue x y
  | 8,_,_ => rfl
  | 9,x,y => by
    change G9.value x y=dot (pullFactors (fun j => (G9.idx j).val) G9.factors) x y
    rw [dot_pull]; exact G9.exactValue x y
  | 10,_,_ => rfl
  | 11,x,y => by
    change G11.value x y=dot (pullFactors (fun j => (G11.idx j).val) G11.factors) x y
    rw [dot_pull]; exact G11.exactValue x y
  | 12,_,_ => rfl
  | 13,_,_ => rfl
  | 14,_,_ => rfl
  | 15,x,y => by
    change G15.value x y=dot (pullFactors (fun j => (G15.idx j).val) G15.factors) x y
    rw [dot_pull]; exact G15.exactValue x y
  | 16,x,y => by
    change G16.value x y=dot (pullFactors (fun j => (G16.idx j).val) G16.factors) x y
    rw [dot_pull]; exact G16.exactValue x y
  | 17,_,_ => rfl
  | 18,x,y => by
    change G18.value x y=dot (pullFactors (fun j => (G18.idx j).val) G18.factors) x y
    rw [dot_pull]; exact G18.exactValue x y
  | 19,x,y => by
    change G19.value x y=dot (pullFactors (fun j => (G19.idx j).val) G19.factors) x y
    rw [dot_pull]; exact G19.exactValue x y
  | 20,x,y => by
    change G20.value x y=dot (pullFactors (fun j => (G20.idx j).val) G20.factors) x y
    rw [dot_pull]; exact G20.exactValue x y
  | 21,x,y => by
    change G21.value x y=dot (pullFactors (fun j => (G21.idx j).val) G21.factors) x y
    rw [dot_pull]; exact G21.exactValue x y
  | 22,x,y => by
    change G22.value x y=dot (pullFactors (fun j => (G22.idx j).val) G22.factors) x y
    rw [dot_pull]; exact G22.exactValue x y
  | 23,x,y => by
    change G23.value x y=dot (pullFactors (fun j => (G23.idx j).val) G23.factors) x y
    rw [dot_pull]; exact G23.exactValue x y
  | 24,_,_ => rfl
  | 25,_,_ => rfl
  | 26,_,_ => rfl
  | 27,_,_ => rfl
  | 28,_,_ => rfl
  | 29,_,_ => rfl
  | 30,x,y => by
    change G30.value x y=dot (pullFactors (fun j => (G30.idx j).val) G30.factors) x y
    rw [dot_pull]; exact G30.exactValue x y
  | 31,x,y => by
    change G31.value x y=dot (pullFactors (fun j => (G31.idx j).val) G31.factors) x y
    rw [dot_pull]; exact G31.exactValue x y
  | 32,_,_ => rfl
  | 33,x,y => by
    change G33.value x y=dot (pullFactors (fun j => (G33.idx j).val) G33.factors) x y
    rw [dot_pull]; exact G33.exactValue x y
  | 34,x,y => by
    change G34.value x y=dot (pullFactors (fun j => (G34.idx j).val) G34.factors) x y
    rw [dot_pull]; exact G34.exactValue x y
  | 35,x,y => by
    change G35.value x y=dot (pullFactors (fun j => (G35.idx j).val) G35.factors) x y
    rw [dot_pull]; exact G35.exactValue x y
  | 36,_,_ => rfl
  | 37,_,_ => rfl
  | 38,_,_ => rfl
  | 39,_,_ => rfl
  | 40,_,_ => rfl
  | 41,_,_ => rfl
  | 42,_,_ => rfl
  | 43,_,_ => rfl
  | 44,_,_ => rfl
  | 45,x,y => by
    change G45.value x y=dot (pullFactors (fun j => (G45.idx j).val) G45.factors) x y
    rw [dot_pull]; exact G45.exactValue x y
  | 46,x,y => by
    change G46.value x y=dot (pullFactors (fun j => (G46.idx j).val) G46.factors) x y
    rw [dot_pull]; exact G46.exactValue x y
  | _+47,_,_ => rfl

end CH.CompromiseGeneric.Compact.n51_d17_h18_r3
