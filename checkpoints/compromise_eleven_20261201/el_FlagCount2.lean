import checkpoints.compromise_eleven_20261201.el_FlagLocal

namespace CH.CompromiseEleven.Flags

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem pass_2_0 : checkPaletteBlock 2 0 = true := by decide +kernel
theorem pass_2_1 : checkPaletteBlock 2 1 = true := by decide +kernel
theorem pass_2_2 : checkPaletteBlock 2 2 = true := by decide +kernel
theorem pass_2_3 : checkPaletteBlock 2 3 = true := by decide +kernel
theorem pass_2_4 : checkPaletteBlock 2 4 = true := by decide +kernel
theorem pass_2_5 : checkPaletteBlock 2 5 = true := by decide +kernel
theorem pass_2_6 : checkPaletteBlock 2 6 = true := by decide +kernel
theorem pass_2_7 : checkPaletteBlock 2 7 = true := by decide +kernel
theorem pass_2_8 : checkPaletteBlock 2 8 = true := by decide +kernel
theorem pass_2_9 : checkPaletteBlock 2 9 = true := by decide +kernel
theorem pass_2_10 : checkPaletteBlock 2 10 = true := by decide +kernel
theorem pass_2_11 : checkPaletteBlock 2 11 = true := by decide +kernel
theorem pass_2_12 : checkPaletteBlock 2 12 = true := by decide +kernel
theorem pass_2_13 : checkPaletteBlock 2 13 = true := by decide +kernel
theorem pass_2_14 : checkPaletteBlock 2 14 = true := by decide +kernel
theorem pass_2_15 : checkPaletteBlock 2 15 = true := by decide +kernel

theorem pass_2 : ∀ b : Fin 16, checkPaletteBlock 2 b.val = true
  | ⟨0,_⟩ => pass_2_0
  | ⟨1,_⟩ => pass_2_1
  | ⟨2,_⟩ => pass_2_2
  | ⟨3,_⟩ => pass_2_3
  | ⟨4,_⟩ => pass_2_4
  | ⟨5,_⟩ => pass_2_5
  | ⟨6,_⟩ => pass_2_6
  | ⟨7,_⟩ => pass_2_7
  | ⟨8,_⟩ => pass_2_8
  | ⟨9,_⟩ => pass_2_9
  | ⟨10,_⟩ => pass_2_10
  | ⟨11,_⟩ => pass_2_11
  | ⟨12,_⟩ => pass_2_12
  | ⟨13,_⟩ => pass_2_13
  | ⟨14,_⟩ => pass_2_14
  | ⟨15,_⟩ => pass_2_15

end CH.CompromiseEleven.Flags
