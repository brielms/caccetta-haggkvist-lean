import checkpoints.compromise_seventeen_20261202.compact.paths12z0.data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CH.CompromiseGeneric.Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_12_12_p1_2_2_0_0
open CH.CompromiseGeneric CH.CompromiseGeneric.PairMoment CH.CompromiseGeneric.BudgetTable

private theorem b0 : FullFour.checkBlock value 2 2 2 3 0 27=true := by decide +kernel
private theorem b1 : FullFour.checkBlock value 2 2 2 3 27 27=true := by decide +kernel
private theorem b2 : FullFour.checkBlock value 2 2 2 3 54 27=true := by decide +kernel
private theorem b3 : FullFour.checkBlock value 2 2 2 3 81 27=true := by decide +kernel
private theorem b4 : FullFour.checkBlock value 2 2 2 3 108 27=true := by decide +kernel
private theorem b5 : FullFour.checkBlock value 2 2 2 3 135 27=true := by decide +kernel
private theorem b6 : FullFour.checkBlock value 2 2 2 3 162 27=true := by decide +kernel
private theorem b7 : FullFour.checkBlock value 2 2 2 3 189 27=true := by decide +kernel
private theorem b8 : FullFour.checkBlock value 2 2 2 3 216 27=true := by decide +kernel
private theorem b9 : FullFour.checkBlock value 2 2 2 3 243 27=true := by decide +kernel
private theorem b10 : FullFour.checkBlock value 2 2 2 3 270 27=true := by decide +kernel
private theorem b11 : FullFour.checkBlock value 2 2 2 3 297 27=true := by decide +kernel
private theorem b12 : FullFour.checkBlock value 2 2 2 3 324 27=true := by decide +kernel
private theorem b13 : FullFour.checkBlock value 2 2 2 3 351 27=true := by decide +kernel
private theorem b14 : FullFour.checkBlock value 2 2 2 3 378 27=true := by decide +kernel
private theorem b15 : FullFour.checkBlock value 2 2 2 3 405 27=true := by decide +kernel
private theorem b16 : FullFour.checkBlock value 2 2 2 3 432 27=true := by decide +kernel
private theorem b17 : FullFour.checkBlock value 2 2 2 3 459 27=true := by decide +kernel
private theorem b18 : FullFour.checkBlock value 2 2 2 3 486 27=true := by decide +kernel
private theorem b19 : FullFour.checkBlock value 2 2 2 3 513 27=true := by decide +kernel
private theorem b20 : FullFour.checkBlock value 2 2 2 3 540 27=true := by decide +kernel
private theorem b21 : FullFour.checkBlock value 2 2 2 3 567 27=true := by decide +kernel
private theorem b22 : FullFour.checkBlock value 2 2 2 3 594 27=true := by decide +kernel
private theorem b23 : FullFour.checkBlock value 2 2 2 3 621 27=true := by decide +kernel
private theorem b24 : FullFour.checkBlock value 2 2 2 3 648 27=true := by decide +kernel
private theorem b25 : FullFour.checkBlock value 2 2 2 3 675 27=true := by decide +kernel
private theorem b26 : FullFour.checkBlock value 2 2 2 3 702 27=true := by decide +kernel
private theorem blocks : ∀ i : Fin 27, FullFour.checkBlock value 2 2 2 3 (27*i.val) 27=true
  | ⟨0,_⟩ => b0
  | ⟨1,_⟩ => b1
  | ⟨2,_⟩ => b2
  | ⟨3,_⟩ => b3
  | ⟨4,_⟩ => b4
  | ⟨5,_⟩ => b5
  | ⟨6,_⟩ => b6
  | ⟨7,_⟩ => b7
  | ⟨8,_⟩ => b8
  | ⟨9,_⟩ => b9
  | ⟨10,_⟩ => b10
  | ⟨11,_⟩ => b11
  | ⟨12,_⟩ => b12
  | ⟨13,_⟩ => b13
  | ⟨14,_⟩ => b14
  | ⟨15,_⟩ => b15
  | ⟨16,_⟩ => b16
  | ⟨17,_⟩ => b17
  | ⟨18,_⟩ => b18
  | ⟨19,_⟩ => b19
  | ⟨20,_⟩ => b20
  | ⟨21,_⟩ => b21
  | ⟨22,_⟩ => b22
  | ⟨23,_⟩ => b23
  | ⟨24,_⟩ => b24
  | ⟨25,_⟩ => b25
  | ⟨26,_⟩ => b26
  | ⟨n+27,h⟩ => by omega
theorem checked171 : FullFour.checkPalette value (admit shape) 171=true := FullFour.palette_of_full _ _ _ (FullFour.coverOrientations _ 2 2 2 3 blocks)

end CH.CompromiseGeneric.Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_12_12_p1_2_2_0_0
