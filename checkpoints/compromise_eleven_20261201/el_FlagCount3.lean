import checkpoints.compromise_eleven_20261201.el_FlagLocal

namespace CH.CompromiseEleven.Flags

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem pass_3_0 : checkPaletteBlock 3 0 = true := by decide +kernel
theorem pass_3_1 : checkPaletteBlock 3 1 = true := by decide +kernel
theorem pass_3_2 : checkPaletteBlock 3 2 = true := by decide +kernel
theorem pass_3_3 : checkPaletteBlock 3 3 = true := by decide +kernel
theorem pass_3_4 : checkPaletteBlock 3 4 = true := by decide +kernel
theorem pass_3_5 : checkPaletteBlock 3 5 = true := by decide +kernel
theorem pass_3_6 : checkPaletteBlock 3 6 = true := by decide +kernel
theorem pass_3_7 : checkPaletteBlock 3 7 = true := by decide +kernel
theorem pass_3_8 : checkPaletteBlock 3 8 = true := by decide +kernel
theorem pass_3_9 : checkPaletteBlock 3 9 = true := by decide +kernel
theorem pass_3_10 : checkPaletteBlock 3 10 = true := by decide +kernel
theorem pass_3_11 : checkPaletteBlock 3 11 = true := by decide +kernel
theorem pass_3_12 : checkPaletteBlock 3 12 = true := by decide +kernel
theorem pass_3_13 : checkPaletteBlock 3 13 = true := by decide +kernel
theorem pass_3_14 : checkPaletteBlock 3 14 = true := by decide +kernel
theorem pass_3_15 : checkPaletteBlock 3 15 = true := by decide +kernel

theorem pass_3 : ∀ b : Fin 16, checkPaletteBlock 3 b.val = true
  | ⟨0,_⟩ => pass_3_0
  | ⟨1,_⟩ => pass_3_1
  | ⟨2,_⟩ => pass_3_2
  | ⟨3,_⟩ => pass_3_3
  | ⟨4,_⟩ => pass_3_4
  | ⟨5,_⟩ => pass_3_5
  | ⟨6,_⟩ => pass_3_6
  | ⟨7,_⟩ => pass_3_7
  | ⟨8,_⟩ => pass_3_8
  | ⟨9,_⟩ => pass_3_9
  | ⟨10,_⟩ => pass_3_10
  | ⟨11,_⟩ => pass_3_11
  | ⟨12,_⟩ => pass_3_12
  | ⟨13,_⟩ => pass_3_13
  | ⟨14,_⟩ => pass_3_14
  | ⟨15,_⟩ => pass_3_15

end CH.CompromiseEleven.Flags
