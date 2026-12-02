import checkpoints.compromise_eleven_20261201.el_FlagLocal

namespace CH.CompromiseEleven.Flags

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem pass_1_0 : checkPaletteBlock 1 0 = true := by decide +kernel
theorem pass_1_1 : checkPaletteBlock 1 1 = true := by decide +kernel
theorem pass_1_2 : checkPaletteBlock 1 2 = true := by decide +kernel
theorem pass_1_3 : checkPaletteBlock 1 3 = true := by decide +kernel
theorem pass_1_4 : checkPaletteBlock 1 4 = true := by decide +kernel
theorem pass_1_5 : checkPaletteBlock 1 5 = true := by decide +kernel
theorem pass_1_6 : checkPaletteBlock 1 6 = true := by decide +kernel
theorem pass_1_7 : checkPaletteBlock 1 7 = true := by decide +kernel
theorem pass_1_8 : checkPaletteBlock 1 8 = true := by decide +kernel
theorem pass_1_9 : checkPaletteBlock 1 9 = true := by decide +kernel
theorem pass_1_10 : checkPaletteBlock 1 10 = true := by decide +kernel
theorem pass_1_11 : checkPaletteBlock 1 11 = true := by decide +kernel
theorem pass_1_12 : checkPaletteBlock 1 12 = true := by decide +kernel
theorem pass_1_13 : checkPaletteBlock 1 13 = true := by decide +kernel
theorem pass_1_14 : checkPaletteBlock 1 14 = true := by decide +kernel
theorem pass_1_15 : checkPaletteBlock 1 15 = true := by decide +kernel

theorem pass_1 : ∀ b : Fin 16, checkPaletteBlock 1 b.val = true
  | ⟨0,_⟩ => pass_1_0
  | ⟨1,_⟩ => pass_1_1
  | ⟨2,_⟩ => pass_1_2
  | ⟨3,_⟩ => pass_1_3
  | ⟨4,_⟩ => pass_1_4
  | ⟨5,_⟩ => pass_1_5
  | ⟨6,_⟩ => pass_1_6
  | ⟨7,_⟩ => pass_1_7
  | ⟨8,_⟩ => pass_1_8
  | ⟨9,_⟩ => pass_1_9
  | ⟨10,_⟩ => pass_1_10
  | ⟨11,_⟩ => pass_1_11
  | ⟨12,_⟩ => pass_1_12
  | ⟨13,_⟩ => pass_1_13
  | ⟨14,_⟩ => pass_1_14
  | ⟨15,_⟩ => pass_1_15

end CH.CompromiseEleven.Flags
