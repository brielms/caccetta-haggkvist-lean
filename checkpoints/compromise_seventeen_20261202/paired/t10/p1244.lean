import checkpoints.compromise_seventeen_20261202.paired.t10.data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CH.CompromiseGeneric.PairedCases.n51d17h18t10
open CH.CompromiseGeneric CH.CompromiseGeneric.Paired

private theorem b0 : block value 1 2 4 4 0 27=true := by decide +kernel
private theorem b1 : block value 1 2 4 4 27 27=true := by decide +kernel
private theorem b2 : block value 1 2 4 4 54 27=true := by decide +kernel
private theorem b3 : block value 1 2 4 4 81 27=true := by decide +kernel
private theorem b4 : block value 1 2 4 4 108 27=true := by decide +kernel
private theorem b5 : block value 1 2 4 4 135 27=true := by decide +kernel
private theorem b6 : block value 1 2 4 4 162 27=true := by decide +kernel
private theorem b7 : block value 1 2 4 4 189 27=true := by decide +kernel
private theorem b8 : block value 1 2 4 4 216 27=true := by decide +kernel
private theorem b9 : block value 1 2 4 4 243 27=true := by decide +kernel
private theorem b10 : block value 1 2 4 4 270 27=true := by decide +kernel
private theorem b11 : block value 1 2 4 4 297 27=true := by decide +kernel
private theorem b12 : block value 1 2 4 4 324 27=true := by decide +kernel
private theorem b13 : block value 1 2 4 4 351 27=true := by decide +kernel
private theorem b14 : block value 1 2 4 4 378 27=true := by decide +kernel
private theorem b15 : block value 1 2 4 4 405 27=true := by decide +kernel
private theorem b16 : block value 1 2 4 4 432 27=true := by decide +kernel
private theorem b17 : block value 1 2 4 4 459 27=true := by decide +kernel
private theorem b18 : block value 1 2 4 4 486 27=true := by decide +kernel
private theorem b19 : block value 1 2 4 4 513 27=true := by decide +kernel
private theorem b20 : block value 1 2 4 4 540 27=true := by decide +kernel
private theorem b21 : block value 1 2 4 4 567 27=true := by decide +kernel
private theorem b22 : block value 1 2 4 4 594 27=true := by decide +kernel
private theorem b23 : block value 1 2 4 4 621 27=true := by decide +kernel
private theorem b24 : block value 1 2 4 4 648 27=true := by decide +kernel
private theorem b25 : block value 1 2 4 4 675 27=true := by decide +kernel
private theorem b26 : block value 1 2 4 4 702 27=true := by decide +kernel
private theorem blocks : ∀ i : Fin 27, block value 1 2 4 4 (27*i.val) 27=true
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
theorem checked1244 : palette value 1 2 4 4=true := parts _ _ _ _ _ blocks

end CH.CompromiseGeneric.PairedCases.n51d17h18t10
