import checkpoints.compromise_sixteen_20261202.tagminimal.data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CH.CompromiseGeneric.TagCases.n48d16h17
open CH.CompromiseGeneric CH.CompromiseGeneric.Tagged CH.CompromiseGeneric.PairMoment

private theorem b0 : block frame plain value 0 1 1 5 0 27=true := by decide +kernel
private theorem b1 : block frame plain value 0 1 1 5 27 27=true := by decide +kernel
private theorem b2 : block frame plain value 0 1 1 5 54 27=true := by decide +kernel
private theorem b3 : block frame plain value 0 1 1 5 81 27=true := by decide +kernel
private theorem b4 : block frame plain value 0 1 1 5 108 27=true := by decide +kernel
private theorem b5 : block frame plain value 0 1 1 5 135 27=true := by decide +kernel
private theorem b6 : block frame plain value 0 1 1 5 162 27=true := by decide +kernel
private theorem b7 : block frame plain value 0 1 1 5 189 27=true := by decide +kernel
private theorem b8 : block frame plain value 0 1 1 5 216 27=true := by decide +kernel
private theorem b9 : block frame plain value 0 1 1 5 243 27=true := by decide +kernel
private theorem b10 : block frame plain value 0 1 1 5 270 27=true := by decide +kernel
private theorem b11 : block frame plain value 0 1 1 5 297 27=true := by decide +kernel
private theorem b12 : block frame plain value 0 1 1 5 324 27=true := by decide +kernel
private theorem b13 : block frame plain value 0 1 1 5 351 27=true := by decide +kernel
private theorem b14 : block frame plain value 0 1 1 5 378 27=true := by decide +kernel
private theorem b15 : block frame plain value 0 1 1 5 405 27=true := by decide +kernel
private theorem b16 : block frame plain value 0 1 1 5 432 27=true := by decide +kernel
private theorem b17 : block frame plain value 0 1 1 5 459 27=true := by decide +kernel
private theorem b18 : block frame plain value 0 1 1 5 486 27=true := by decide +kernel
private theorem b19 : block frame plain value 0 1 1 5 513 27=true := by decide +kernel
private theorem b20 : block frame plain value 0 1 1 5 540 27=true := by decide +kernel
private theorem b21 : block frame plain value 0 1 1 5 567 27=true := by decide +kernel
private theorem b22 : block frame plain value 0 1 1 5 594 27=true := by decide +kernel
private theorem b23 : block frame plain value 0 1 1 5 621 27=true := by decide +kernel
private theorem b24 : block frame plain value 0 1 1 5 648 27=true := by decide +kernel
private theorem b25 : block frame plain value 0 1 1 5 675 27=true := by decide +kernel
private theorem b26 : block frame plain value 0 1 1 5 702 27=true := by decide +kernel
private theorem blocks : ∀ i : Fin 27, block frame plain value 0 1 1 5 (27*i.val) 27=true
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
theorem checked0115 : palette frame plain value 0 1 1 5=true := parts _ _ _ _ _ _ _ blocks

end CH.CompromiseGeneric.TagCases.n48d16h17
