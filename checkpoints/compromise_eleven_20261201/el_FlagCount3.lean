import checkpoints.compromise_eleven_20261201.el_FlagLocal

namespace CH.CompromiseEleven.Flags

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem palette_3_0_0 : checkBlock 3 0 0 0 0 0 27 = true := by decide +kernel
private theorem palette_3_0_1 : checkBlock 3 0 0 0 0 27 27 = true := by decide +kernel
private theorem palette_3_0_2 : checkBlock 3 0 0 0 0 54 27 = true := by decide +kernel
private theorem palette_3_0_3 : checkBlock 3 0 0 0 0 81 27 = true := by decide +kernel
private theorem palette_3_0_4 : checkBlock 3 0 0 0 0 108 27 = true := by decide +kernel
private theorem palette_3_0_5 : checkBlock 3 0 0 0 0 135 27 = true := by decide +kernel
private theorem palette_3_0_6 : checkBlock 3 0 0 0 0 162 27 = true := by decide +kernel
private theorem palette_3_0_7 : checkBlock 3 0 0 0 0 189 27 = true := by decide +kernel
private theorem palette_3_0_8 : checkBlock 3 0 0 0 0 216 27 = true := by decide +kernel
private theorem palette_3_0_9 : checkBlock 3 0 0 0 0 243 27 = true := by decide +kernel
private theorem palette_3_0_10 : checkBlock 3 0 0 0 0 270 27 = true := by decide +kernel
private theorem palette_3_0_11 : checkBlock 3 0 0 0 0 297 27 = true := by decide +kernel
private theorem palette_3_0_12 : checkBlock 3 0 0 0 0 324 27 = true := by decide +kernel
private theorem palette_3_0_13 : checkBlock 3 0 0 0 0 351 27 = true := by decide +kernel
private theorem palette_3_0_14 : checkBlock 3 0 0 0 0 378 27 = true := by decide +kernel
private theorem palette_3_0_15 : checkBlock 3 0 0 0 0 405 27 = true := by decide +kernel
private theorem palette_3_0_16 : checkBlock 3 0 0 0 0 432 27 = true := by decide +kernel
private theorem palette_3_0_17 : checkBlock 3 0 0 0 0 459 27 = true := by decide +kernel
private theorem palette_3_0_18 : checkBlock 3 0 0 0 0 486 27 = true := by decide +kernel
private theorem palette_3_0_19 : checkBlock 3 0 0 0 0 513 27 = true := by decide +kernel
private theorem palette_3_0_20 : checkBlock 3 0 0 0 0 540 27 = true := by decide +kernel
private theorem palette_3_0_21 : checkBlock 3 0 0 0 0 567 27 = true := by decide +kernel
private theorem palette_3_0_22 : checkBlock 3 0 0 0 0 594 27 = true := by decide +kernel
private theorem palette_3_0_23 : checkBlock 3 0 0 0 0 621 27 = true := by decide +kernel
private theorem palette_3_0_24 : checkBlock 3 0 0 0 0 648 27 = true := by decide +kernel
private theorem palette_3_0_25 : checkBlock 3 0 0 0 0 675 27 = true := by decide +kernel
private theorem palette_3_0_26 : checkBlock 3 0 0 0 0 702 27 = true := by decide +kernel

private theorem palette_3_0 : checkPalette 3 0 = true := by
  change checkBlock 3 0 0 0 0 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_0_0
    | ⟨1,_⟩ => palette_3_0_1
    | ⟨2,_⟩ => palette_3_0_2
    | ⟨3,_⟩ => palette_3_0_3
    | ⟨4,_⟩ => palette_3_0_4
    | ⟨5,_⟩ => palette_3_0_5
    | ⟨6,_⟩ => palette_3_0_6
    | ⟨7,_⟩ => palette_3_0_7
    | ⟨8,_⟩ => palette_3_0_8
    | ⟨9,_⟩ => palette_3_0_9
    | ⟨10,_⟩ => palette_3_0_10
    | ⟨11,_⟩ => palette_3_0_11
    | ⟨12,_⟩ => palette_3_0_12
    | ⟨13,_⟩ => palette_3_0_13
    | ⟨14,_⟩ => palette_3_0_14
    | ⟨15,_⟩ => palette_3_0_15
    | ⟨16,_⟩ => palette_3_0_16
    | ⟨17,_⟩ => palette_3_0_17
    | ⟨18,_⟩ => palette_3_0_18
    | ⟨19,_⟩ => palette_3_0_19
    | ⟨20,_⟩ => palette_3_0_20
    | ⟨21,_⟩ => palette_3_0_21
    | ⟨22,_⟩ => palette_3_0_22
    | ⟨23,_⟩ => palette_3_0_23
    | ⟨24,_⟩ => palette_3_0_24
    | ⟨25,_⟩ => palette_3_0_25
    | ⟨26,_⟩ => palette_3_0_26

private theorem palette_3_1_0 : checkBlock 3 0 0 0 1 0 27 = true := by decide +kernel
private theorem palette_3_1_1 : checkBlock 3 0 0 0 1 27 27 = true := by decide +kernel
private theorem palette_3_1_2 : checkBlock 3 0 0 0 1 54 27 = true := by decide +kernel
private theorem palette_3_1_3 : checkBlock 3 0 0 0 1 81 27 = true := by decide +kernel
private theorem palette_3_1_4 : checkBlock 3 0 0 0 1 108 27 = true := by decide +kernel
private theorem palette_3_1_5 : checkBlock 3 0 0 0 1 135 27 = true := by decide +kernel
private theorem palette_3_1_6 : checkBlock 3 0 0 0 1 162 27 = true := by decide +kernel
private theorem palette_3_1_7 : checkBlock 3 0 0 0 1 189 27 = true := by decide +kernel
private theorem palette_3_1_8 : checkBlock 3 0 0 0 1 216 27 = true := by decide +kernel
private theorem palette_3_1_9 : checkBlock 3 0 0 0 1 243 27 = true := by decide +kernel
private theorem palette_3_1_10 : checkBlock 3 0 0 0 1 270 27 = true := by decide +kernel
private theorem palette_3_1_11 : checkBlock 3 0 0 0 1 297 27 = true := by decide +kernel
private theorem palette_3_1_12 : checkBlock 3 0 0 0 1 324 27 = true := by decide +kernel
private theorem palette_3_1_13 : checkBlock 3 0 0 0 1 351 27 = true := by decide +kernel
private theorem palette_3_1_14 : checkBlock 3 0 0 0 1 378 27 = true := by decide +kernel
private theorem palette_3_1_15 : checkBlock 3 0 0 0 1 405 27 = true := by decide +kernel
private theorem palette_3_1_16 : checkBlock 3 0 0 0 1 432 27 = true := by decide +kernel
private theorem palette_3_1_17 : checkBlock 3 0 0 0 1 459 27 = true := by decide +kernel
private theorem palette_3_1_18 : checkBlock 3 0 0 0 1 486 27 = true := by decide +kernel
private theorem palette_3_1_19 : checkBlock 3 0 0 0 1 513 27 = true := by decide +kernel
private theorem palette_3_1_20 : checkBlock 3 0 0 0 1 540 27 = true := by decide +kernel
private theorem palette_3_1_21 : checkBlock 3 0 0 0 1 567 27 = true := by decide +kernel
private theorem palette_3_1_22 : checkBlock 3 0 0 0 1 594 27 = true := by decide +kernel
private theorem palette_3_1_23 : checkBlock 3 0 0 0 1 621 27 = true := by decide +kernel
private theorem palette_3_1_24 : checkBlock 3 0 0 0 1 648 27 = true := by decide +kernel
private theorem palette_3_1_25 : checkBlock 3 0 0 0 1 675 27 = true := by decide +kernel
private theorem palette_3_1_26 : checkBlock 3 0 0 0 1 702 27 = true := by decide +kernel

private theorem palette_3_1 : checkPalette 3 1 = true := by
  change checkBlock 3 0 0 0 1 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_1_0
    | ⟨1,_⟩ => palette_3_1_1
    | ⟨2,_⟩ => palette_3_1_2
    | ⟨3,_⟩ => palette_3_1_3
    | ⟨4,_⟩ => palette_3_1_4
    | ⟨5,_⟩ => palette_3_1_5
    | ⟨6,_⟩ => palette_3_1_6
    | ⟨7,_⟩ => palette_3_1_7
    | ⟨8,_⟩ => palette_3_1_8
    | ⟨9,_⟩ => palette_3_1_9
    | ⟨10,_⟩ => palette_3_1_10
    | ⟨11,_⟩ => palette_3_1_11
    | ⟨12,_⟩ => palette_3_1_12
    | ⟨13,_⟩ => palette_3_1_13
    | ⟨14,_⟩ => palette_3_1_14
    | ⟨15,_⟩ => palette_3_1_15
    | ⟨16,_⟩ => palette_3_1_16
    | ⟨17,_⟩ => palette_3_1_17
    | ⟨18,_⟩ => palette_3_1_18
    | ⟨19,_⟩ => palette_3_1_19
    | ⟨20,_⟩ => palette_3_1_20
    | ⟨21,_⟩ => palette_3_1_21
    | ⟨22,_⟩ => palette_3_1_22
    | ⟨23,_⟩ => palette_3_1_23
    | ⟨24,_⟩ => palette_3_1_24
    | ⟨25,_⟩ => palette_3_1_25
    | ⟨26,_⟩ => palette_3_1_26

private theorem palette_3_2_0 : checkBlock 3 0 0 0 2 0 27 = true := by decide +kernel
private theorem palette_3_2_1 : checkBlock 3 0 0 0 2 27 27 = true := by decide +kernel
private theorem palette_3_2_2 : checkBlock 3 0 0 0 2 54 27 = true := by decide +kernel
private theorem palette_3_2_3 : checkBlock 3 0 0 0 2 81 27 = true := by decide +kernel
private theorem palette_3_2_4 : checkBlock 3 0 0 0 2 108 27 = true := by decide +kernel
private theorem palette_3_2_5 : checkBlock 3 0 0 0 2 135 27 = true := by decide +kernel
private theorem palette_3_2_6 : checkBlock 3 0 0 0 2 162 27 = true := by decide +kernel
private theorem palette_3_2_7 : checkBlock 3 0 0 0 2 189 27 = true := by decide +kernel
private theorem palette_3_2_8 : checkBlock 3 0 0 0 2 216 27 = true := by decide +kernel
private theorem palette_3_2_9 : checkBlock 3 0 0 0 2 243 27 = true := by decide +kernel
private theorem palette_3_2_10 : checkBlock 3 0 0 0 2 270 27 = true := by decide +kernel
private theorem palette_3_2_11 : checkBlock 3 0 0 0 2 297 27 = true := by decide +kernel
private theorem palette_3_2_12 : checkBlock 3 0 0 0 2 324 27 = true := by decide +kernel
private theorem palette_3_2_13 : checkBlock 3 0 0 0 2 351 27 = true := by decide +kernel
private theorem palette_3_2_14 : checkBlock 3 0 0 0 2 378 27 = true := by decide +kernel
private theorem palette_3_2_15 : checkBlock 3 0 0 0 2 405 27 = true := by decide +kernel
private theorem palette_3_2_16 : checkBlock 3 0 0 0 2 432 27 = true := by decide +kernel
private theorem palette_3_2_17 : checkBlock 3 0 0 0 2 459 27 = true := by decide +kernel
private theorem palette_3_2_18 : checkBlock 3 0 0 0 2 486 27 = true := by decide +kernel
private theorem palette_3_2_19 : checkBlock 3 0 0 0 2 513 27 = true := by decide +kernel
private theorem palette_3_2_20 : checkBlock 3 0 0 0 2 540 27 = true := by decide +kernel
private theorem palette_3_2_21 : checkBlock 3 0 0 0 2 567 27 = true := by decide +kernel
private theorem palette_3_2_22 : checkBlock 3 0 0 0 2 594 27 = true := by decide +kernel
private theorem palette_3_2_23 : checkBlock 3 0 0 0 2 621 27 = true := by decide +kernel
private theorem palette_3_2_24 : checkBlock 3 0 0 0 2 648 27 = true := by decide +kernel
private theorem palette_3_2_25 : checkBlock 3 0 0 0 2 675 27 = true := by decide +kernel
private theorem palette_3_2_26 : checkBlock 3 0 0 0 2 702 27 = true := by decide +kernel

private theorem palette_3_2 : checkPalette 3 2 = true := by
  change checkBlock 3 0 0 0 2 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_2_0
    | ⟨1,_⟩ => palette_3_2_1
    | ⟨2,_⟩ => palette_3_2_2
    | ⟨3,_⟩ => palette_3_2_3
    | ⟨4,_⟩ => palette_3_2_4
    | ⟨5,_⟩ => palette_3_2_5
    | ⟨6,_⟩ => palette_3_2_6
    | ⟨7,_⟩ => palette_3_2_7
    | ⟨8,_⟩ => palette_3_2_8
    | ⟨9,_⟩ => palette_3_2_9
    | ⟨10,_⟩ => palette_3_2_10
    | ⟨11,_⟩ => palette_3_2_11
    | ⟨12,_⟩ => palette_3_2_12
    | ⟨13,_⟩ => palette_3_2_13
    | ⟨14,_⟩ => palette_3_2_14
    | ⟨15,_⟩ => palette_3_2_15
    | ⟨16,_⟩ => palette_3_2_16
    | ⟨17,_⟩ => palette_3_2_17
    | ⟨18,_⟩ => palette_3_2_18
    | ⟨19,_⟩ => palette_3_2_19
    | ⟨20,_⟩ => palette_3_2_20
    | ⟨21,_⟩ => palette_3_2_21
    | ⟨22,_⟩ => palette_3_2_22
    | ⟨23,_⟩ => palette_3_2_23
    | ⟨24,_⟩ => palette_3_2_24
    | ⟨25,_⟩ => palette_3_2_25
    | ⟨26,_⟩ => palette_3_2_26

private theorem palette_3_3_0 : checkBlock 3 0 0 0 3 0 27 = true := by decide +kernel
private theorem palette_3_3_1 : checkBlock 3 0 0 0 3 27 27 = true := by decide +kernel
private theorem palette_3_3_2 : checkBlock 3 0 0 0 3 54 27 = true := by decide +kernel
private theorem palette_3_3_3 : checkBlock 3 0 0 0 3 81 27 = true := by decide +kernel
private theorem palette_3_3_4 : checkBlock 3 0 0 0 3 108 27 = true := by decide +kernel
private theorem palette_3_3_5 : checkBlock 3 0 0 0 3 135 27 = true := by decide +kernel
private theorem palette_3_3_6 : checkBlock 3 0 0 0 3 162 27 = true := by decide +kernel
private theorem palette_3_3_7 : checkBlock 3 0 0 0 3 189 27 = true := by decide +kernel
private theorem palette_3_3_8 : checkBlock 3 0 0 0 3 216 27 = true := by decide +kernel
private theorem palette_3_3_9 : checkBlock 3 0 0 0 3 243 27 = true := by decide +kernel
private theorem palette_3_3_10 : checkBlock 3 0 0 0 3 270 27 = true := by decide +kernel
private theorem palette_3_3_11 : checkBlock 3 0 0 0 3 297 27 = true := by decide +kernel
private theorem palette_3_3_12 : checkBlock 3 0 0 0 3 324 27 = true := by decide +kernel
private theorem palette_3_3_13 : checkBlock 3 0 0 0 3 351 27 = true := by decide +kernel
private theorem palette_3_3_14 : checkBlock 3 0 0 0 3 378 27 = true := by decide +kernel
private theorem palette_3_3_15 : checkBlock 3 0 0 0 3 405 27 = true := by decide +kernel
private theorem palette_3_3_16 : checkBlock 3 0 0 0 3 432 27 = true := by decide +kernel
private theorem palette_3_3_17 : checkBlock 3 0 0 0 3 459 27 = true := by decide +kernel
private theorem palette_3_3_18 : checkBlock 3 0 0 0 3 486 27 = true := by decide +kernel
private theorem palette_3_3_19 : checkBlock 3 0 0 0 3 513 27 = true := by decide +kernel
private theorem palette_3_3_20 : checkBlock 3 0 0 0 3 540 27 = true := by decide +kernel
private theorem palette_3_3_21 : checkBlock 3 0 0 0 3 567 27 = true := by decide +kernel
private theorem palette_3_3_22 : checkBlock 3 0 0 0 3 594 27 = true := by decide +kernel
private theorem palette_3_3_23 : checkBlock 3 0 0 0 3 621 27 = true := by decide +kernel
private theorem palette_3_3_24 : checkBlock 3 0 0 0 3 648 27 = true := by decide +kernel
private theorem palette_3_3_25 : checkBlock 3 0 0 0 3 675 27 = true := by decide +kernel
private theorem palette_3_3_26 : checkBlock 3 0 0 0 3 702 27 = true := by decide +kernel

private theorem palette_3_3 : checkPalette 3 3 = true := by
  change checkBlock 3 0 0 0 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_3_0
    | ⟨1,_⟩ => palette_3_3_1
    | ⟨2,_⟩ => palette_3_3_2
    | ⟨3,_⟩ => palette_3_3_3
    | ⟨4,_⟩ => palette_3_3_4
    | ⟨5,_⟩ => palette_3_3_5
    | ⟨6,_⟩ => palette_3_3_6
    | ⟨7,_⟩ => palette_3_3_7
    | ⟨8,_⟩ => palette_3_3_8
    | ⟨9,_⟩ => palette_3_3_9
    | ⟨10,_⟩ => palette_3_3_10
    | ⟨11,_⟩ => palette_3_3_11
    | ⟨12,_⟩ => palette_3_3_12
    | ⟨13,_⟩ => palette_3_3_13
    | ⟨14,_⟩ => palette_3_3_14
    | ⟨15,_⟩ => palette_3_3_15
    | ⟨16,_⟩ => palette_3_3_16
    | ⟨17,_⟩ => palette_3_3_17
    | ⟨18,_⟩ => palette_3_3_18
    | ⟨19,_⟩ => palette_3_3_19
    | ⟨20,_⟩ => palette_3_3_20
    | ⟨21,_⟩ => palette_3_3_21
    | ⟨22,_⟩ => palette_3_3_22
    | ⟨23,_⟩ => palette_3_3_23
    | ⟨24,_⟩ => palette_3_3_24
    | ⟨25,_⟩ => palette_3_3_25
    | ⟨26,_⟩ => palette_3_3_26

private theorem palette_3_5_0 : checkBlock 3 0 0 1 1 0 27 = true := by decide +kernel
private theorem palette_3_5_1 : checkBlock 3 0 0 1 1 27 27 = true := by decide +kernel
private theorem palette_3_5_2 : checkBlock 3 0 0 1 1 54 27 = true := by decide +kernel
private theorem palette_3_5_3 : checkBlock 3 0 0 1 1 81 27 = true := by decide +kernel
private theorem palette_3_5_4 : checkBlock 3 0 0 1 1 108 27 = true := by decide +kernel
private theorem palette_3_5_5 : checkBlock 3 0 0 1 1 135 27 = true := by decide +kernel
private theorem palette_3_5_6 : checkBlock 3 0 0 1 1 162 27 = true := by decide +kernel
private theorem palette_3_5_7 : checkBlock 3 0 0 1 1 189 27 = true := by decide +kernel
private theorem palette_3_5_8 : checkBlock 3 0 0 1 1 216 27 = true := by decide +kernel
private theorem palette_3_5_9 : checkBlock 3 0 0 1 1 243 27 = true := by decide +kernel
private theorem palette_3_5_10 : checkBlock 3 0 0 1 1 270 27 = true := by decide +kernel
private theorem palette_3_5_11 : checkBlock 3 0 0 1 1 297 27 = true := by decide +kernel
private theorem palette_3_5_12 : checkBlock 3 0 0 1 1 324 27 = true := by decide +kernel
private theorem palette_3_5_13 : checkBlock 3 0 0 1 1 351 27 = true := by decide +kernel
private theorem palette_3_5_14 : checkBlock 3 0 0 1 1 378 27 = true := by decide +kernel
private theorem palette_3_5_15 : checkBlock 3 0 0 1 1 405 27 = true := by decide +kernel
private theorem palette_3_5_16 : checkBlock 3 0 0 1 1 432 27 = true := by decide +kernel
private theorem palette_3_5_17 : checkBlock 3 0 0 1 1 459 27 = true := by decide +kernel
private theorem palette_3_5_18 : checkBlock 3 0 0 1 1 486 27 = true := by decide +kernel
private theorem palette_3_5_19 : checkBlock 3 0 0 1 1 513 27 = true := by decide +kernel
private theorem palette_3_5_20 : checkBlock 3 0 0 1 1 540 27 = true := by decide +kernel
private theorem palette_3_5_21 : checkBlock 3 0 0 1 1 567 27 = true := by decide +kernel
private theorem palette_3_5_22 : checkBlock 3 0 0 1 1 594 27 = true := by decide +kernel
private theorem palette_3_5_23 : checkBlock 3 0 0 1 1 621 27 = true := by decide +kernel
private theorem palette_3_5_24 : checkBlock 3 0 0 1 1 648 27 = true := by decide +kernel
private theorem palette_3_5_25 : checkBlock 3 0 0 1 1 675 27 = true := by decide +kernel
private theorem palette_3_5_26 : checkBlock 3 0 0 1 1 702 27 = true := by decide +kernel

private theorem palette_3_5 : checkPalette 3 5 = true := by
  change checkBlock 3 0 0 1 1 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_5_0
    | ⟨1,_⟩ => palette_3_5_1
    | ⟨2,_⟩ => palette_3_5_2
    | ⟨3,_⟩ => palette_3_5_3
    | ⟨4,_⟩ => palette_3_5_4
    | ⟨5,_⟩ => palette_3_5_5
    | ⟨6,_⟩ => palette_3_5_6
    | ⟨7,_⟩ => palette_3_5_7
    | ⟨8,_⟩ => palette_3_5_8
    | ⟨9,_⟩ => palette_3_5_9
    | ⟨10,_⟩ => palette_3_5_10
    | ⟨11,_⟩ => palette_3_5_11
    | ⟨12,_⟩ => palette_3_5_12
    | ⟨13,_⟩ => palette_3_5_13
    | ⟨14,_⟩ => palette_3_5_14
    | ⟨15,_⟩ => palette_3_5_15
    | ⟨16,_⟩ => palette_3_5_16
    | ⟨17,_⟩ => palette_3_5_17
    | ⟨18,_⟩ => palette_3_5_18
    | ⟨19,_⟩ => palette_3_5_19
    | ⟨20,_⟩ => palette_3_5_20
    | ⟨21,_⟩ => palette_3_5_21
    | ⟨22,_⟩ => palette_3_5_22
    | ⟨23,_⟩ => palette_3_5_23
    | ⟨24,_⟩ => palette_3_5_24
    | ⟨25,_⟩ => palette_3_5_25
    | ⟨26,_⟩ => palette_3_5_26

private theorem palette_3_6_0 : checkBlock 3 0 0 1 2 0 27 = true := by decide +kernel
private theorem palette_3_6_1 : checkBlock 3 0 0 1 2 27 27 = true := by decide +kernel
private theorem palette_3_6_2 : checkBlock 3 0 0 1 2 54 27 = true := by decide +kernel
private theorem palette_3_6_3 : checkBlock 3 0 0 1 2 81 27 = true := by decide +kernel
private theorem palette_3_6_4 : checkBlock 3 0 0 1 2 108 27 = true := by decide +kernel
private theorem palette_3_6_5 : checkBlock 3 0 0 1 2 135 27 = true := by decide +kernel
private theorem palette_3_6_6 : checkBlock 3 0 0 1 2 162 27 = true := by decide +kernel
private theorem palette_3_6_7 : checkBlock 3 0 0 1 2 189 27 = true := by decide +kernel
private theorem palette_3_6_8 : checkBlock 3 0 0 1 2 216 27 = true := by decide +kernel
private theorem palette_3_6_9 : checkBlock 3 0 0 1 2 243 27 = true := by decide +kernel
private theorem palette_3_6_10 : checkBlock 3 0 0 1 2 270 27 = true := by decide +kernel
private theorem palette_3_6_11 : checkBlock 3 0 0 1 2 297 27 = true := by decide +kernel
private theorem palette_3_6_12 : checkBlock 3 0 0 1 2 324 27 = true := by decide +kernel
private theorem palette_3_6_13 : checkBlock 3 0 0 1 2 351 27 = true := by decide +kernel
private theorem palette_3_6_14 : checkBlock 3 0 0 1 2 378 27 = true := by decide +kernel
private theorem palette_3_6_15 : checkBlock 3 0 0 1 2 405 27 = true := by decide +kernel
private theorem palette_3_6_16 : checkBlock 3 0 0 1 2 432 27 = true := by decide +kernel
private theorem palette_3_6_17 : checkBlock 3 0 0 1 2 459 27 = true := by decide +kernel
private theorem palette_3_6_18 : checkBlock 3 0 0 1 2 486 27 = true := by decide +kernel
private theorem palette_3_6_19 : checkBlock 3 0 0 1 2 513 27 = true := by decide +kernel
private theorem palette_3_6_20 : checkBlock 3 0 0 1 2 540 27 = true := by decide +kernel
private theorem palette_3_6_21 : checkBlock 3 0 0 1 2 567 27 = true := by decide +kernel
private theorem palette_3_6_22 : checkBlock 3 0 0 1 2 594 27 = true := by decide +kernel
private theorem palette_3_6_23 : checkBlock 3 0 0 1 2 621 27 = true := by decide +kernel
private theorem palette_3_6_24 : checkBlock 3 0 0 1 2 648 27 = true := by decide +kernel
private theorem palette_3_6_25 : checkBlock 3 0 0 1 2 675 27 = true := by decide +kernel
private theorem palette_3_6_26 : checkBlock 3 0 0 1 2 702 27 = true := by decide +kernel

private theorem palette_3_6 : checkPalette 3 6 = true := by
  change checkBlock 3 0 0 1 2 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_6_0
    | ⟨1,_⟩ => palette_3_6_1
    | ⟨2,_⟩ => palette_3_6_2
    | ⟨3,_⟩ => palette_3_6_3
    | ⟨4,_⟩ => palette_3_6_4
    | ⟨5,_⟩ => palette_3_6_5
    | ⟨6,_⟩ => palette_3_6_6
    | ⟨7,_⟩ => palette_3_6_7
    | ⟨8,_⟩ => palette_3_6_8
    | ⟨9,_⟩ => palette_3_6_9
    | ⟨10,_⟩ => palette_3_6_10
    | ⟨11,_⟩ => palette_3_6_11
    | ⟨12,_⟩ => palette_3_6_12
    | ⟨13,_⟩ => palette_3_6_13
    | ⟨14,_⟩ => palette_3_6_14
    | ⟨15,_⟩ => palette_3_6_15
    | ⟨16,_⟩ => palette_3_6_16
    | ⟨17,_⟩ => palette_3_6_17
    | ⟨18,_⟩ => palette_3_6_18
    | ⟨19,_⟩ => palette_3_6_19
    | ⟨20,_⟩ => palette_3_6_20
    | ⟨21,_⟩ => palette_3_6_21
    | ⟨22,_⟩ => palette_3_6_22
    | ⟨23,_⟩ => palette_3_6_23
    | ⟨24,_⟩ => palette_3_6_24
    | ⟨25,_⟩ => palette_3_6_25
    | ⟨26,_⟩ => palette_3_6_26

private theorem palette_3_7_0 : checkBlock 3 0 0 1 3 0 27 = true := by decide +kernel
private theorem palette_3_7_1 : checkBlock 3 0 0 1 3 27 27 = true := by decide +kernel
private theorem palette_3_7_2 : checkBlock 3 0 0 1 3 54 27 = true := by decide +kernel
private theorem palette_3_7_3 : checkBlock 3 0 0 1 3 81 27 = true := by decide +kernel
private theorem palette_3_7_4 : checkBlock 3 0 0 1 3 108 27 = true := by decide +kernel
private theorem palette_3_7_5 : checkBlock 3 0 0 1 3 135 27 = true := by decide +kernel
private theorem palette_3_7_6 : checkBlock 3 0 0 1 3 162 27 = true := by decide +kernel
private theorem palette_3_7_7 : checkBlock 3 0 0 1 3 189 27 = true := by decide +kernel
private theorem palette_3_7_8 : checkBlock 3 0 0 1 3 216 27 = true := by decide +kernel
private theorem palette_3_7_9 : checkBlock 3 0 0 1 3 243 27 = true := by decide +kernel
private theorem palette_3_7_10 : checkBlock 3 0 0 1 3 270 27 = true := by decide +kernel
private theorem palette_3_7_11 : checkBlock 3 0 0 1 3 297 27 = true := by decide +kernel
private theorem palette_3_7_12 : checkBlock 3 0 0 1 3 324 27 = true := by decide +kernel
private theorem palette_3_7_13 : checkBlock 3 0 0 1 3 351 27 = true := by decide +kernel
private theorem palette_3_7_14 : checkBlock 3 0 0 1 3 378 27 = true := by decide +kernel
private theorem palette_3_7_15 : checkBlock 3 0 0 1 3 405 27 = true := by decide +kernel
private theorem palette_3_7_16 : checkBlock 3 0 0 1 3 432 27 = true := by decide +kernel
private theorem palette_3_7_17 : checkBlock 3 0 0 1 3 459 27 = true := by decide +kernel
private theorem palette_3_7_18 : checkBlock 3 0 0 1 3 486 27 = true := by decide +kernel
private theorem palette_3_7_19 : checkBlock 3 0 0 1 3 513 27 = true := by decide +kernel
private theorem palette_3_7_20 : checkBlock 3 0 0 1 3 540 27 = true := by decide +kernel
private theorem palette_3_7_21 : checkBlock 3 0 0 1 3 567 27 = true := by decide +kernel
private theorem palette_3_7_22 : checkBlock 3 0 0 1 3 594 27 = true := by decide +kernel
private theorem palette_3_7_23 : checkBlock 3 0 0 1 3 621 27 = true := by decide +kernel
private theorem palette_3_7_24 : checkBlock 3 0 0 1 3 648 27 = true := by decide +kernel
private theorem palette_3_7_25 : checkBlock 3 0 0 1 3 675 27 = true := by decide +kernel
private theorem palette_3_7_26 : checkBlock 3 0 0 1 3 702 27 = true := by decide +kernel

private theorem palette_3_7 : checkPalette 3 7 = true := by
  change checkBlock 3 0 0 1 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_7_0
    | ⟨1,_⟩ => palette_3_7_1
    | ⟨2,_⟩ => palette_3_7_2
    | ⟨3,_⟩ => palette_3_7_3
    | ⟨4,_⟩ => palette_3_7_4
    | ⟨5,_⟩ => palette_3_7_5
    | ⟨6,_⟩ => palette_3_7_6
    | ⟨7,_⟩ => palette_3_7_7
    | ⟨8,_⟩ => palette_3_7_8
    | ⟨9,_⟩ => palette_3_7_9
    | ⟨10,_⟩ => palette_3_7_10
    | ⟨11,_⟩ => palette_3_7_11
    | ⟨12,_⟩ => palette_3_7_12
    | ⟨13,_⟩ => palette_3_7_13
    | ⟨14,_⟩ => palette_3_7_14
    | ⟨15,_⟩ => palette_3_7_15
    | ⟨16,_⟩ => palette_3_7_16
    | ⟨17,_⟩ => palette_3_7_17
    | ⟨18,_⟩ => palette_3_7_18
    | ⟨19,_⟩ => palette_3_7_19
    | ⟨20,_⟩ => palette_3_7_20
    | ⟨21,_⟩ => palette_3_7_21
    | ⟨22,_⟩ => palette_3_7_22
    | ⟨23,_⟩ => palette_3_7_23
    | ⟨24,_⟩ => palette_3_7_24
    | ⟨25,_⟩ => palette_3_7_25
    | ⟨26,_⟩ => palette_3_7_26

private theorem palette_3_10_0 : checkBlock 3 0 0 2 2 0 27 = true := by decide +kernel
private theorem palette_3_10_1 : checkBlock 3 0 0 2 2 27 27 = true := by decide +kernel
private theorem palette_3_10_2 : checkBlock 3 0 0 2 2 54 27 = true := by decide +kernel
private theorem palette_3_10_3 : checkBlock 3 0 0 2 2 81 27 = true := by decide +kernel
private theorem palette_3_10_4 : checkBlock 3 0 0 2 2 108 27 = true := by decide +kernel
private theorem palette_3_10_5 : checkBlock 3 0 0 2 2 135 27 = true := by decide +kernel
private theorem palette_3_10_6 : checkBlock 3 0 0 2 2 162 27 = true := by decide +kernel
private theorem palette_3_10_7 : checkBlock 3 0 0 2 2 189 27 = true := by decide +kernel
private theorem palette_3_10_8 : checkBlock 3 0 0 2 2 216 27 = true := by decide +kernel
private theorem palette_3_10_9 : checkBlock 3 0 0 2 2 243 27 = true := by decide +kernel
private theorem palette_3_10_10 : checkBlock 3 0 0 2 2 270 27 = true := by decide +kernel
private theorem palette_3_10_11 : checkBlock 3 0 0 2 2 297 27 = true := by decide +kernel
private theorem palette_3_10_12 : checkBlock 3 0 0 2 2 324 27 = true := by decide +kernel
private theorem palette_3_10_13 : checkBlock 3 0 0 2 2 351 27 = true := by decide +kernel
private theorem palette_3_10_14 : checkBlock 3 0 0 2 2 378 27 = true := by decide +kernel
private theorem palette_3_10_15 : checkBlock 3 0 0 2 2 405 27 = true := by decide +kernel
private theorem palette_3_10_16 : checkBlock 3 0 0 2 2 432 27 = true := by decide +kernel
private theorem palette_3_10_17 : checkBlock 3 0 0 2 2 459 27 = true := by decide +kernel
private theorem palette_3_10_18 : checkBlock 3 0 0 2 2 486 27 = true := by decide +kernel
private theorem palette_3_10_19 : checkBlock 3 0 0 2 2 513 27 = true := by decide +kernel
private theorem palette_3_10_20 : checkBlock 3 0 0 2 2 540 27 = true := by decide +kernel
private theorem palette_3_10_21 : checkBlock 3 0 0 2 2 567 27 = true := by decide +kernel
private theorem palette_3_10_22 : checkBlock 3 0 0 2 2 594 27 = true := by decide +kernel
private theorem palette_3_10_23 : checkBlock 3 0 0 2 2 621 27 = true := by decide +kernel
private theorem palette_3_10_24 : checkBlock 3 0 0 2 2 648 27 = true := by decide +kernel
private theorem palette_3_10_25 : checkBlock 3 0 0 2 2 675 27 = true := by decide +kernel
private theorem palette_3_10_26 : checkBlock 3 0 0 2 2 702 27 = true := by decide +kernel

private theorem palette_3_10 : checkPalette 3 10 = true := by
  change checkBlock 3 0 0 2 2 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_10_0
    | ⟨1,_⟩ => palette_3_10_1
    | ⟨2,_⟩ => palette_3_10_2
    | ⟨3,_⟩ => palette_3_10_3
    | ⟨4,_⟩ => palette_3_10_4
    | ⟨5,_⟩ => palette_3_10_5
    | ⟨6,_⟩ => palette_3_10_6
    | ⟨7,_⟩ => palette_3_10_7
    | ⟨8,_⟩ => palette_3_10_8
    | ⟨9,_⟩ => palette_3_10_9
    | ⟨10,_⟩ => palette_3_10_10
    | ⟨11,_⟩ => palette_3_10_11
    | ⟨12,_⟩ => palette_3_10_12
    | ⟨13,_⟩ => palette_3_10_13
    | ⟨14,_⟩ => palette_3_10_14
    | ⟨15,_⟩ => palette_3_10_15
    | ⟨16,_⟩ => palette_3_10_16
    | ⟨17,_⟩ => palette_3_10_17
    | ⟨18,_⟩ => palette_3_10_18
    | ⟨19,_⟩ => palette_3_10_19
    | ⟨20,_⟩ => palette_3_10_20
    | ⟨21,_⟩ => palette_3_10_21
    | ⟨22,_⟩ => palette_3_10_22
    | ⟨23,_⟩ => palette_3_10_23
    | ⟨24,_⟩ => palette_3_10_24
    | ⟨25,_⟩ => palette_3_10_25
    | ⟨26,_⟩ => palette_3_10_26

private theorem palette_3_11_0 : checkBlock 3 0 0 2 3 0 27 = true := by decide +kernel
private theorem palette_3_11_1 : checkBlock 3 0 0 2 3 27 27 = true := by decide +kernel
private theorem palette_3_11_2 : checkBlock 3 0 0 2 3 54 27 = true := by decide +kernel
private theorem palette_3_11_3 : checkBlock 3 0 0 2 3 81 27 = true := by decide +kernel
private theorem palette_3_11_4 : checkBlock 3 0 0 2 3 108 27 = true := by decide +kernel
private theorem palette_3_11_5 : checkBlock 3 0 0 2 3 135 27 = true := by decide +kernel
private theorem palette_3_11_6 : checkBlock 3 0 0 2 3 162 27 = true := by decide +kernel
private theorem palette_3_11_7 : checkBlock 3 0 0 2 3 189 27 = true := by decide +kernel
private theorem palette_3_11_8 : checkBlock 3 0 0 2 3 216 27 = true := by decide +kernel
private theorem palette_3_11_9 : checkBlock 3 0 0 2 3 243 27 = true := by decide +kernel
private theorem palette_3_11_10 : checkBlock 3 0 0 2 3 270 27 = true := by decide +kernel
private theorem palette_3_11_11 : checkBlock 3 0 0 2 3 297 27 = true := by decide +kernel
private theorem palette_3_11_12 : checkBlock 3 0 0 2 3 324 27 = true := by decide +kernel
private theorem palette_3_11_13 : checkBlock 3 0 0 2 3 351 27 = true := by decide +kernel
private theorem palette_3_11_14 : checkBlock 3 0 0 2 3 378 27 = true := by decide +kernel
private theorem palette_3_11_15 : checkBlock 3 0 0 2 3 405 27 = true := by decide +kernel
private theorem palette_3_11_16 : checkBlock 3 0 0 2 3 432 27 = true := by decide +kernel
private theorem palette_3_11_17 : checkBlock 3 0 0 2 3 459 27 = true := by decide +kernel
private theorem palette_3_11_18 : checkBlock 3 0 0 2 3 486 27 = true := by decide +kernel
private theorem palette_3_11_19 : checkBlock 3 0 0 2 3 513 27 = true := by decide +kernel
private theorem palette_3_11_20 : checkBlock 3 0 0 2 3 540 27 = true := by decide +kernel
private theorem palette_3_11_21 : checkBlock 3 0 0 2 3 567 27 = true := by decide +kernel
private theorem palette_3_11_22 : checkBlock 3 0 0 2 3 594 27 = true := by decide +kernel
private theorem palette_3_11_23 : checkBlock 3 0 0 2 3 621 27 = true := by decide +kernel
private theorem palette_3_11_24 : checkBlock 3 0 0 2 3 648 27 = true := by decide +kernel
private theorem palette_3_11_25 : checkBlock 3 0 0 2 3 675 27 = true := by decide +kernel
private theorem palette_3_11_26 : checkBlock 3 0 0 2 3 702 27 = true := by decide +kernel

private theorem palette_3_11 : checkPalette 3 11 = true := by
  change checkBlock 3 0 0 2 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_11_0
    | ⟨1,_⟩ => palette_3_11_1
    | ⟨2,_⟩ => palette_3_11_2
    | ⟨3,_⟩ => palette_3_11_3
    | ⟨4,_⟩ => palette_3_11_4
    | ⟨5,_⟩ => palette_3_11_5
    | ⟨6,_⟩ => palette_3_11_6
    | ⟨7,_⟩ => palette_3_11_7
    | ⟨8,_⟩ => palette_3_11_8
    | ⟨9,_⟩ => palette_3_11_9
    | ⟨10,_⟩ => palette_3_11_10
    | ⟨11,_⟩ => palette_3_11_11
    | ⟨12,_⟩ => palette_3_11_12
    | ⟨13,_⟩ => palette_3_11_13
    | ⟨14,_⟩ => palette_3_11_14
    | ⟨15,_⟩ => palette_3_11_15
    | ⟨16,_⟩ => palette_3_11_16
    | ⟨17,_⟩ => palette_3_11_17
    | ⟨18,_⟩ => palette_3_11_18
    | ⟨19,_⟩ => palette_3_11_19
    | ⟨20,_⟩ => palette_3_11_20
    | ⟨21,_⟩ => palette_3_11_21
    | ⟨22,_⟩ => palette_3_11_22
    | ⟨23,_⟩ => palette_3_11_23
    | ⟨24,_⟩ => palette_3_11_24
    | ⟨25,_⟩ => palette_3_11_25
    | ⟨26,_⟩ => palette_3_11_26

private theorem palette_3_15_0 : checkBlock 3 0 0 3 3 0 27 = true := by decide +kernel
private theorem palette_3_15_1 : checkBlock 3 0 0 3 3 27 27 = true := by decide +kernel
private theorem palette_3_15_2 : checkBlock 3 0 0 3 3 54 27 = true := by decide +kernel
private theorem palette_3_15_3 : checkBlock 3 0 0 3 3 81 27 = true := by decide +kernel
private theorem palette_3_15_4 : checkBlock 3 0 0 3 3 108 27 = true := by decide +kernel
private theorem palette_3_15_5 : checkBlock 3 0 0 3 3 135 27 = true := by decide +kernel
private theorem palette_3_15_6 : checkBlock 3 0 0 3 3 162 27 = true := by decide +kernel
private theorem palette_3_15_7 : checkBlock 3 0 0 3 3 189 27 = true := by decide +kernel
private theorem palette_3_15_8 : checkBlock 3 0 0 3 3 216 27 = true := by decide +kernel
private theorem palette_3_15_9 : checkBlock 3 0 0 3 3 243 27 = true := by decide +kernel
private theorem palette_3_15_10 : checkBlock 3 0 0 3 3 270 27 = true := by decide +kernel
private theorem palette_3_15_11 : checkBlock 3 0 0 3 3 297 27 = true := by decide +kernel
private theorem palette_3_15_12 : checkBlock 3 0 0 3 3 324 27 = true := by decide +kernel
private theorem palette_3_15_13 : checkBlock 3 0 0 3 3 351 27 = true := by decide +kernel
private theorem palette_3_15_14 : checkBlock 3 0 0 3 3 378 27 = true := by decide +kernel
private theorem palette_3_15_15 : checkBlock 3 0 0 3 3 405 27 = true := by decide +kernel
private theorem palette_3_15_16 : checkBlock 3 0 0 3 3 432 27 = true := by decide +kernel
private theorem palette_3_15_17 : checkBlock 3 0 0 3 3 459 27 = true := by decide +kernel
private theorem palette_3_15_18 : checkBlock 3 0 0 3 3 486 27 = true := by decide +kernel
private theorem palette_3_15_19 : checkBlock 3 0 0 3 3 513 27 = true := by decide +kernel
private theorem palette_3_15_20 : checkBlock 3 0 0 3 3 540 27 = true := by decide +kernel
private theorem palette_3_15_21 : checkBlock 3 0 0 3 3 567 27 = true := by decide +kernel
private theorem palette_3_15_22 : checkBlock 3 0 0 3 3 594 27 = true := by decide +kernel
private theorem palette_3_15_23 : checkBlock 3 0 0 3 3 621 27 = true := by decide +kernel
private theorem palette_3_15_24 : checkBlock 3 0 0 3 3 648 27 = true := by decide +kernel
private theorem palette_3_15_25 : checkBlock 3 0 0 3 3 675 27 = true := by decide +kernel
private theorem palette_3_15_26 : checkBlock 3 0 0 3 3 702 27 = true := by decide +kernel

private theorem palette_3_15 : checkPalette 3 15 = true := by
  change checkBlock 3 0 0 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_15_0
    | ⟨1,_⟩ => palette_3_15_1
    | ⟨2,_⟩ => palette_3_15_2
    | ⟨3,_⟩ => palette_3_15_3
    | ⟨4,_⟩ => palette_3_15_4
    | ⟨5,_⟩ => palette_3_15_5
    | ⟨6,_⟩ => palette_3_15_6
    | ⟨7,_⟩ => palette_3_15_7
    | ⟨8,_⟩ => palette_3_15_8
    | ⟨9,_⟩ => palette_3_15_9
    | ⟨10,_⟩ => palette_3_15_10
    | ⟨11,_⟩ => palette_3_15_11
    | ⟨12,_⟩ => palette_3_15_12
    | ⟨13,_⟩ => palette_3_15_13
    | ⟨14,_⟩ => palette_3_15_14
    | ⟨15,_⟩ => palette_3_15_15
    | ⟨16,_⟩ => palette_3_15_16
    | ⟨17,_⟩ => palette_3_15_17
    | ⟨18,_⟩ => palette_3_15_18
    | ⟨19,_⟩ => palette_3_15_19
    | ⟨20,_⟩ => palette_3_15_20
    | ⟨21,_⟩ => palette_3_15_21
    | ⟨22,_⟩ => palette_3_15_22
    | ⟨23,_⟩ => palette_3_15_23
    | ⟨24,_⟩ => palette_3_15_24
    | ⟨25,_⟩ => palette_3_15_25
    | ⟨26,_⟩ => palette_3_15_26

private theorem palette_3_21_0 : checkBlock 3 0 1 1 1 0 27 = true := by decide +kernel
private theorem palette_3_21_1 : checkBlock 3 0 1 1 1 27 27 = true := by decide +kernel
private theorem palette_3_21_2 : checkBlock 3 0 1 1 1 54 27 = true := by decide +kernel
private theorem palette_3_21_3 : checkBlock 3 0 1 1 1 81 27 = true := by decide +kernel
private theorem palette_3_21_4 : checkBlock 3 0 1 1 1 108 27 = true := by decide +kernel
private theorem palette_3_21_5 : checkBlock 3 0 1 1 1 135 27 = true := by decide +kernel
private theorem palette_3_21_6 : checkBlock 3 0 1 1 1 162 27 = true := by decide +kernel
private theorem palette_3_21_7 : checkBlock 3 0 1 1 1 189 27 = true := by decide +kernel
private theorem palette_3_21_8 : checkBlock 3 0 1 1 1 216 27 = true := by decide +kernel
private theorem palette_3_21_9 : checkBlock 3 0 1 1 1 243 27 = true := by decide +kernel
private theorem palette_3_21_10 : checkBlock 3 0 1 1 1 270 27 = true := by decide +kernel
private theorem palette_3_21_11 : checkBlock 3 0 1 1 1 297 27 = true := by decide +kernel
private theorem palette_3_21_12 : checkBlock 3 0 1 1 1 324 27 = true := by decide +kernel
private theorem palette_3_21_13 : checkBlock 3 0 1 1 1 351 27 = true := by decide +kernel
private theorem palette_3_21_14 : checkBlock 3 0 1 1 1 378 27 = true := by decide +kernel
private theorem palette_3_21_15 : checkBlock 3 0 1 1 1 405 27 = true := by decide +kernel
private theorem palette_3_21_16 : checkBlock 3 0 1 1 1 432 27 = true := by decide +kernel
private theorem palette_3_21_17 : checkBlock 3 0 1 1 1 459 27 = true := by decide +kernel
private theorem palette_3_21_18 : checkBlock 3 0 1 1 1 486 27 = true := by decide +kernel
private theorem palette_3_21_19 : checkBlock 3 0 1 1 1 513 27 = true := by decide +kernel
private theorem palette_3_21_20 : checkBlock 3 0 1 1 1 540 27 = true := by decide +kernel
private theorem palette_3_21_21 : checkBlock 3 0 1 1 1 567 27 = true := by decide +kernel
private theorem palette_3_21_22 : checkBlock 3 0 1 1 1 594 27 = true := by decide +kernel
private theorem palette_3_21_23 : checkBlock 3 0 1 1 1 621 27 = true := by decide +kernel
private theorem palette_3_21_24 : checkBlock 3 0 1 1 1 648 27 = true := by decide +kernel
private theorem palette_3_21_25 : checkBlock 3 0 1 1 1 675 27 = true := by decide +kernel
private theorem palette_3_21_26 : checkBlock 3 0 1 1 1 702 27 = true := by decide +kernel

private theorem palette_3_21 : checkPalette 3 21 = true := by
  change checkBlock 3 0 1 1 1 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_21_0
    | ⟨1,_⟩ => palette_3_21_1
    | ⟨2,_⟩ => palette_3_21_2
    | ⟨3,_⟩ => palette_3_21_3
    | ⟨4,_⟩ => palette_3_21_4
    | ⟨5,_⟩ => palette_3_21_5
    | ⟨6,_⟩ => palette_3_21_6
    | ⟨7,_⟩ => palette_3_21_7
    | ⟨8,_⟩ => palette_3_21_8
    | ⟨9,_⟩ => palette_3_21_9
    | ⟨10,_⟩ => palette_3_21_10
    | ⟨11,_⟩ => palette_3_21_11
    | ⟨12,_⟩ => palette_3_21_12
    | ⟨13,_⟩ => palette_3_21_13
    | ⟨14,_⟩ => palette_3_21_14
    | ⟨15,_⟩ => palette_3_21_15
    | ⟨16,_⟩ => palette_3_21_16
    | ⟨17,_⟩ => palette_3_21_17
    | ⟨18,_⟩ => palette_3_21_18
    | ⟨19,_⟩ => palette_3_21_19
    | ⟨20,_⟩ => palette_3_21_20
    | ⟨21,_⟩ => palette_3_21_21
    | ⟨22,_⟩ => palette_3_21_22
    | ⟨23,_⟩ => palette_3_21_23
    | ⟨24,_⟩ => palette_3_21_24
    | ⟨25,_⟩ => palette_3_21_25
    | ⟨26,_⟩ => palette_3_21_26

private theorem palette_3_22_0 : checkBlock 3 0 1 1 2 0 27 = true := by decide +kernel
private theorem palette_3_22_1 : checkBlock 3 0 1 1 2 27 27 = true := by decide +kernel
private theorem palette_3_22_2 : checkBlock 3 0 1 1 2 54 27 = true := by decide +kernel
private theorem palette_3_22_3 : checkBlock 3 0 1 1 2 81 27 = true := by decide +kernel
private theorem palette_3_22_4 : checkBlock 3 0 1 1 2 108 27 = true := by decide +kernel
private theorem palette_3_22_5 : checkBlock 3 0 1 1 2 135 27 = true := by decide +kernel
private theorem palette_3_22_6 : checkBlock 3 0 1 1 2 162 27 = true := by decide +kernel
private theorem palette_3_22_7 : checkBlock 3 0 1 1 2 189 27 = true := by decide +kernel
private theorem palette_3_22_8 : checkBlock 3 0 1 1 2 216 27 = true := by decide +kernel
private theorem palette_3_22_9 : checkBlock 3 0 1 1 2 243 27 = true := by decide +kernel
private theorem palette_3_22_10 : checkBlock 3 0 1 1 2 270 27 = true := by decide +kernel
private theorem palette_3_22_11 : checkBlock 3 0 1 1 2 297 27 = true := by decide +kernel
private theorem palette_3_22_12 : checkBlock 3 0 1 1 2 324 27 = true := by decide +kernel
private theorem palette_3_22_13 : checkBlock 3 0 1 1 2 351 27 = true := by decide +kernel
private theorem palette_3_22_14 : checkBlock 3 0 1 1 2 378 27 = true := by decide +kernel
private theorem palette_3_22_15 : checkBlock 3 0 1 1 2 405 27 = true := by decide +kernel
private theorem palette_3_22_16 : checkBlock 3 0 1 1 2 432 27 = true := by decide +kernel
private theorem palette_3_22_17 : checkBlock 3 0 1 1 2 459 27 = true := by decide +kernel
private theorem palette_3_22_18 : checkBlock 3 0 1 1 2 486 27 = true := by decide +kernel
private theorem palette_3_22_19 : checkBlock 3 0 1 1 2 513 27 = true := by decide +kernel
private theorem palette_3_22_20 : checkBlock 3 0 1 1 2 540 27 = true := by decide +kernel
private theorem palette_3_22_21 : checkBlock 3 0 1 1 2 567 27 = true := by decide +kernel
private theorem palette_3_22_22 : checkBlock 3 0 1 1 2 594 27 = true := by decide +kernel
private theorem palette_3_22_23 : checkBlock 3 0 1 1 2 621 27 = true := by decide +kernel
private theorem palette_3_22_24 : checkBlock 3 0 1 1 2 648 27 = true := by decide +kernel
private theorem palette_3_22_25 : checkBlock 3 0 1 1 2 675 27 = true := by decide +kernel
private theorem palette_3_22_26 : checkBlock 3 0 1 1 2 702 27 = true := by decide +kernel

private theorem palette_3_22 : checkPalette 3 22 = true := by
  change checkBlock 3 0 1 1 2 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_22_0
    | ⟨1,_⟩ => palette_3_22_1
    | ⟨2,_⟩ => palette_3_22_2
    | ⟨3,_⟩ => palette_3_22_3
    | ⟨4,_⟩ => palette_3_22_4
    | ⟨5,_⟩ => palette_3_22_5
    | ⟨6,_⟩ => palette_3_22_6
    | ⟨7,_⟩ => palette_3_22_7
    | ⟨8,_⟩ => palette_3_22_8
    | ⟨9,_⟩ => palette_3_22_9
    | ⟨10,_⟩ => palette_3_22_10
    | ⟨11,_⟩ => palette_3_22_11
    | ⟨12,_⟩ => palette_3_22_12
    | ⟨13,_⟩ => palette_3_22_13
    | ⟨14,_⟩ => palette_3_22_14
    | ⟨15,_⟩ => palette_3_22_15
    | ⟨16,_⟩ => palette_3_22_16
    | ⟨17,_⟩ => palette_3_22_17
    | ⟨18,_⟩ => palette_3_22_18
    | ⟨19,_⟩ => palette_3_22_19
    | ⟨20,_⟩ => palette_3_22_20
    | ⟨21,_⟩ => palette_3_22_21
    | ⟨22,_⟩ => palette_3_22_22
    | ⟨23,_⟩ => palette_3_22_23
    | ⟨24,_⟩ => palette_3_22_24
    | ⟨25,_⟩ => palette_3_22_25
    | ⟨26,_⟩ => palette_3_22_26

private theorem palette_3_23_0 : checkBlock 3 0 1 1 3 0 27 = true := by decide +kernel
private theorem palette_3_23_1 : checkBlock 3 0 1 1 3 27 27 = true := by decide +kernel
private theorem palette_3_23_2 : checkBlock 3 0 1 1 3 54 27 = true := by decide +kernel
private theorem palette_3_23_3 : checkBlock 3 0 1 1 3 81 27 = true := by decide +kernel
private theorem palette_3_23_4 : checkBlock 3 0 1 1 3 108 27 = true := by decide +kernel
private theorem palette_3_23_5 : checkBlock 3 0 1 1 3 135 27 = true := by decide +kernel
private theorem palette_3_23_6 : checkBlock 3 0 1 1 3 162 27 = true := by decide +kernel
private theorem palette_3_23_7 : checkBlock 3 0 1 1 3 189 27 = true := by decide +kernel
private theorem palette_3_23_8 : checkBlock 3 0 1 1 3 216 27 = true := by decide +kernel
private theorem palette_3_23_9 : checkBlock 3 0 1 1 3 243 27 = true := by decide +kernel
private theorem palette_3_23_10 : checkBlock 3 0 1 1 3 270 27 = true := by decide +kernel
private theorem palette_3_23_11 : checkBlock 3 0 1 1 3 297 27 = true := by decide +kernel
private theorem palette_3_23_12 : checkBlock 3 0 1 1 3 324 27 = true := by decide +kernel
private theorem palette_3_23_13 : checkBlock 3 0 1 1 3 351 27 = true := by decide +kernel
private theorem palette_3_23_14 : checkBlock 3 0 1 1 3 378 27 = true := by decide +kernel
private theorem palette_3_23_15 : checkBlock 3 0 1 1 3 405 27 = true := by decide +kernel
private theorem palette_3_23_16 : checkBlock 3 0 1 1 3 432 27 = true := by decide +kernel
private theorem palette_3_23_17 : checkBlock 3 0 1 1 3 459 27 = true := by decide +kernel
private theorem palette_3_23_18 : checkBlock 3 0 1 1 3 486 27 = true := by decide +kernel
private theorem palette_3_23_19 : checkBlock 3 0 1 1 3 513 27 = true := by decide +kernel
private theorem palette_3_23_20 : checkBlock 3 0 1 1 3 540 27 = true := by decide +kernel
private theorem palette_3_23_21 : checkBlock 3 0 1 1 3 567 27 = true := by decide +kernel
private theorem palette_3_23_22 : checkBlock 3 0 1 1 3 594 27 = true := by decide +kernel
private theorem palette_3_23_23 : checkBlock 3 0 1 1 3 621 27 = true := by decide +kernel
private theorem palette_3_23_24 : checkBlock 3 0 1 1 3 648 27 = true := by decide +kernel
private theorem palette_3_23_25 : checkBlock 3 0 1 1 3 675 27 = true := by decide +kernel
private theorem palette_3_23_26 : checkBlock 3 0 1 1 3 702 27 = true := by decide +kernel

private theorem palette_3_23 : checkPalette 3 23 = true := by
  change checkBlock 3 0 1 1 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_23_0
    | ⟨1,_⟩ => palette_3_23_1
    | ⟨2,_⟩ => palette_3_23_2
    | ⟨3,_⟩ => palette_3_23_3
    | ⟨4,_⟩ => palette_3_23_4
    | ⟨5,_⟩ => palette_3_23_5
    | ⟨6,_⟩ => palette_3_23_6
    | ⟨7,_⟩ => palette_3_23_7
    | ⟨8,_⟩ => palette_3_23_8
    | ⟨9,_⟩ => palette_3_23_9
    | ⟨10,_⟩ => palette_3_23_10
    | ⟨11,_⟩ => palette_3_23_11
    | ⟨12,_⟩ => palette_3_23_12
    | ⟨13,_⟩ => palette_3_23_13
    | ⟨14,_⟩ => palette_3_23_14
    | ⟨15,_⟩ => palette_3_23_15
    | ⟨16,_⟩ => palette_3_23_16
    | ⟨17,_⟩ => palette_3_23_17
    | ⟨18,_⟩ => palette_3_23_18
    | ⟨19,_⟩ => palette_3_23_19
    | ⟨20,_⟩ => palette_3_23_20
    | ⟨21,_⟩ => palette_3_23_21
    | ⟨22,_⟩ => palette_3_23_22
    | ⟨23,_⟩ => palette_3_23_23
    | ⟨24,_⟩ => palette_3_23_24
    | ⟨25,_⟩ => palette_3_23_25
    | ⟨26,_⟩ => palette_3_23_26

private theorem palette_3_26_0 : checkBlock 3 0 1 2 2 0 27 = true := by decide +kernel
private theorem palette_3_26_1 : checkBlock 3 0 1 2 2 27 27 = true := by decide +kernel
private theorem palette_3_26_2 : checkBlock 3 0 1 2 2 54 27 = true := by decide +kernel
private theorem palette_3_26_3 : checkBlock 3 0 1 2 2 81 27 = true := by decide +kernel
private theorem palette_3_26_4 : checkBlock 3 0 1 2 2 108 27 = true := by decide +kernel
private theorem palette_3_26_5 : checkBlock 3 0 1 2 2 135 27 = true := by decide +kernel
private theorem palette_3_26_6 : checkBlock 3 0 1 2 2 162 27 = true := by decide +kernel
private theorem palette_3_26_7 : checkBlock 3 0 1 2 2 189 27 = true := by decide +kernel
private theorem palette_3_26_8 : checkBlock 3 0 1 2 2 216 27 = true := by decide +kernel
private theorem palette_3_26_9 : checkBlock 3 0 1 2 2 243 27 = true := by decide +kernel
private theorem palette_3_26_10 : checkBlock 3 0 1 2 2 270 27 = true := by decide +kernel
private theorem palette_3_26_11 : checkBlock 3 0 1 2 2 297 27 = true := by decide +kernel
private theorem palette_3_26_12 : checkBlock 3 0 1 2 2 324 27 = true := by decide +kernel
private theorem palette_3_26_13 : checkBlock 3 0 1 2 2 351 27 = true := by decide +kernel
private theorem palette_3_26_14 : checkBlock 3 0 1 2 2 378 27 = true := by decide +kernel
private theorem palette_3_26_15 : checkBlock 3 0 1 2 2 405 27 = true := by decide +kernel
private theorem palette_3_26_16 : checkBlock 3 0 1 2 2 432 27 = true := by decide +kernel
private theorem palette_3_26_17 : checkBlock 3 0 1 2 2 459 27 = true := by decide +kernel
private theorem palette_3_26_18 : checkBlock 3 0 1 2 2 486 27 = true := by decide +kernel
private theorem palette_3_26_19 : checkBlock 3 0 1 2 2 513 27 = true := by decide +kernel
private theorem palette_3_26_20 : checkBlock 3 0 1 2 2 540 27 = true := by decide +kernel
private theorem palette_3_26_21 : checkBlock 3 0 1 2 2 567 27 = true := by decide +kernel
private theorem palette_3_26_22 : checkBlock 3 0 1 2 2 594 27 = true := by decide +kernel
private theorem palette_3_26_23 : checkBlock 3 0 1 2 2 621 27 = true := by decide +kernel
private theorem palette_3_26_24 : checkBlock 3 0 1 2 2 648 27 = true := by decide +kernel
private theorem palette_3_26_25 : checkBlock 3 0 1 2 2 675 27 = true := by decide +kernel
private theorem palette_3_26_26 : checkBlock 3 0 1 2 2 702 27 = true := by decide +kernel

private theorem palette_3_26 : checkPalette 3 26 = true := by
  change checkBlock 3 0 1 2 2 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_26_0
    | ⟨1,_⟩ => palette_3_26_1
    | ⟨2,_⟩ => palette_3_26_2
    | ⟨3,_⟩ => palette_3_26_3
    | ⟨4,_⟩ => palette_3_26_4
    | ⟨5,_⟩ => palette_3_26_5
    | ⟨6,_⟩ => palette_3_26_6
    | ⟨7,_⟩ => palette_3_26_7
    | ⟨8,_⟩ => palette_3_26_8
    | ⟨9,_⟩ => palette_3_26_9
    | ⟨10,_⟩ => palette_3_26_10
    | ⟨11,_⟩ => palette_3_26_11
    | ⟨12,_⟩ => palette_3_26_12
    | ⟨13,_⟩ => palette_3_26_13
    | ⟨14,_⟩ => palette_3_26_14
    | ⟨15,_⟩ => palette_3_26_15
    | ⟨16,_⟩ => palette_3_26_16
    | ⟨17,_⟩ => palette_3_26_17
    | ⟨18,_⟩ => palette_3_26_18
    | ⟨19,_⟩ => palette_3_26_19
    | ⟨20,_⟩ => palette_3_26_20
    | ⟨21,_⟩ => palette_3_26_21
    | ⟨22,_⟩ => palette_3_26_22
    | ⟨23,_⟩ => palette_3_26_23
    | ⟨24,_⟩ => palette_3_26_24
    | ⟨25,_⟩ => palette_3_26_25
    | ⟨26,_⟩ => palette_3_26_26

private theorem palette_3_27_0 : checkBlock 3 0 1 2 3 0 27 = true := by decide +kernel
private theorem palette_3_27_1 : checkBlock 3 0 1 2 3 27 27 = true := by decide +kernel
private theorem palette_3_27_2 : checkBlock 3 0 1 2 3 54 27 = true := by decide +kernel
private theorem palette_3_27_3 : checkBlock 3 0 1 2 3 81 27 = true := by decide +kernel
private theorem palette_3_27_4 : checkBlock 3 0 1 2 3 108 27 = true := by decide +kernel
private theorem palette_3_27_5 : checkBlock 3 0 1 2 3 135 27 = true := by decide +kernel
private theorem palette_3_27_6 : checkBlock 3 0 1 2 3 162 27 = true := by decide +kernel
private theorem palette_3_27_7 : checkBlock 3 0 1 2 3 189 27 = true := by decide +kernel
private theorem palette_3_27_8 : checkBlock 3 0 1 2 3 216 27 = true := by decide +kernel
private theorem palette_3_27_9 : checkBlock 3 0 1 2 3 243 27 = true := by decide +kernel
private theorem palette_3_27_10 : checkBlock 3 0 1 2 3 270 27 = true := by decide +kernel
private theorem palette_3_27_11 : checkBlock 3 0 1 2 3 297 27 = true := by decide +kernel
private theorem palette_3_27_12 : checkBlock 3 0 1 2 3 324 27 = true := by decide +kernel
private theorem palette_3_27_13 : checkBlock 3 0 1 2 3 351 27 = true := by decide +kernel
private theorem palette_3_27_14 : checkBlock 3 0 1 2 3 378 27 = true := by decide +kernel
private theorem palette_3_27_15 : checkBlock 3 0 1 2 3 405 27 = true := by decide +kernel
private theorem palette_3_27_16 : checkBlock 3 0 1 2 3 432 27 = true := by decide +kernel
private theorem palette_3_27_17 : checkBlock 3 0 1 2 3 459 27 = true := by decide +kernel
private theorem palette_3_27_18 : checkBlock 3 0 1 2 3 486 27 = true := by decide +kernel
private theorem palette_3_27_19 : checkBlock 3 0 1 2 3 513 27 = true := by decide +kernel
private theorem palette_3_27_20 : checkBlock 3 0 1 2 3 540 27 = true := by decide +kernel
private theorem palette_3_27_21 : checkBlock 3 0 1 2 3 567 27 = true := by decide +kernel
private theorem palette_3_27_22 : checkBlock 3 0 1 2 3 594 27 = true := by decide +kernel
private theorem palette_3_27_23 : checkBlock 3 0 1 2 3 621 27 = true := by decide +kernel
private theorem palette_3_27_24 : checkBlock 3 0 1 2 3 648 27 = true := by decide +kernel
private theorem palette_3_27_25 : checkBlock 3 0 1 2 3 675 27 = true := by decide +kernel
private theorem palette_3_27_26 : checkBlock 3 0 1 2 3 702 27 = true := by decide +kernel

private theorem palette_3_27 : checkPalette 3 27 = true := by
  change checkBlock 3 0 1 2 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_27_0
    | ⟨1,_⟩ => palette_3_27_1
    | ⟨2,_⟩ => palette_3_27_2
    | ⟨3,_⟩ => palette_3_27_3
    | ⟨4,_⟩ => palette_3_27_4
    | ⟨5,_⟩ => palette_3_27_5
    | ⟨6,_⟩ => palette_3_27_6
    | ⟨7,_⟩ => palette_3_27_7
    | ⟨8,_⟩ => palette_3_27_8
    | ⟨9,_⟩ => palette_3_27_9
    | ⟨10,_⟩ => palette_3_27_10
    | ⟨11,_⟩ => palette_3_27_11
    | ⟨12,_⟩ => palette_3_27_12
    | ⟨13,_⟩ => palette_3_27_13
    | ⟨14,_⟩ => palette_3_27_14
    | ⟨15,_⟩ => palette_3_27_15
    | ⟨16,_⟩ => palette_3_27_16
    | ⟨17,_⟩ => palette_3_27_17
    | ⟨18,_⟩ => palette_3_27_18
    | ⟨19,_⟩ => palette_3_27_19
    | ⟨20,_⟩ => palette_3_27_20
    | ⟨21,_⟩ => palette_3_27_21
    | ⟨22,_⟩ => palette_3_27_22
    | ⟨23,_⟩ => palette_3_27_23
    | ⟨24,_⟩ => palette_3_27_24
    | ⟨25,_⟩ => palette_3_27_25
    | ⟨26,_⟩ => palette_3_27_26

private theorem palette_3_31_0 : checkBlock 3 0 1 3 3 0 27 = true := by decide +kernel
private theorem palette_3_31_1 : checkBlock 3 0 1 3 3 27 27 = true := by decide +kernel
private theorem palette_3_31_2 : checkBlock 3 0 1 3 3 54 27 = true := by decide +kernel
private theorem palette_3_31_3 : checkBlock 3 0 1 3 3 81 27 = true := by decide +kernel
private theorem palette_3_31_4 : checkBlock 3 0 1 3 3 108 27 = true := by decide +kernel
private theorem palette_3_31_5 : checkBlock 3 0 1 3 3 135 27 = true := by decide +kernel
private theorem palette_3_31_6 : checkBlock 3 0 1 3 3 162 27 = true := by decide +kernel
private theorem palette_3_31_7 : checkBlock 3 0 1 3 3 189 27 = true := by decide +kernel
private theorem palette_3_31_8 : checkBlock 3 0 1 3 3 216 27 = true := by decide +kernel
private theorem palette_3_31_9 : checkBlock 3 0 1 3 3 243 27 = true := by decide +kernel
private theorem palette_3_31_10 : checkBlock 3 0 1 3 3 270 27 = true := by decide +kernel
private theorem palette_3_31_11 : checkBlock 3 0 1 3 3 297 27 = true := by decide +kernel
private theorem palette_3_31_12 : checkBlock 3 0 1 3 3 324 27 = true := by decide +kernel
private theorem palette_3_31_13 : checkBlock 3 0 1 3 3 351 27 = true := by decide +kernel
private theorem palette_3_31_14 : checkBlock 3 0 1 3 3 378 27 = true := by decide +kernel
private theorem palette_3_31_15 : checkBlock 3 0 1 3 3 405 27 = true := by decide +kernel
private theorem palette_3_31_16 : checkBlock 3 0 1 3 3 432 27 = true := by decide +kernel
private theorem palette_3_31_17 : checkBlock 3 0 1 3 3 459 27 = true := by decide +kernel
private theorem palette_3_31_18 : checkBlock 3 0 1 3 3 486 27 = true := by decide +kernel
private theorem palette_3_31_19 : checkBlock 3 0 1 3 3 513 27 = true := by decide +kernel
private theorem palette_3_31_20 : checkBlock 3 0 1 3 3 540 27 = true := by decide +kernel
private theorem palette_3_31_21 : checkBlock 3 0 1 3 3 567 27 = true := by decide +kernel
private theorem palette_3_31_22 : checkBlock 3 0 1 3 3 594 27 = true := by decide +kernel
private theorem palette_3_31_23 : checkBlock 3 0 1 3 3 621 27 = true := by decide +kernel
private theorem palette_3_31_24 : checkBlock 3 0 1 3 3 648 27 = true := by decide +kernel
private theorem palette_3_31_25 : checkBlock 3 0 1 3 3 675 27 = true := by decide +kernel
private theorem palette_3_31_26 : checkBlock 3 0 1 3 3 702 27 = true := by decide +kernel

private theorem palette_3_31 : checkPalette 3 31 = true := by
  change checkBlock 3 0 1 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_31_0
    | ⟨1,_⟩ => palette_3_31_1
    | ⟨2,_⟩ => palette_3_31_2
    | ⟨3,_⟩ => palette_3_31_3
    | ⟨4,_⟩ => palette_3_31_4
    | ⟨5,_⟩ => palette_3_31_5
    | ⟨6,_⟩ => palette_3_31_6
    | ⟨7,_⟩ => palette_3_31_7
    | ⟨8,_⟩ => palette_3_31_8
    | ⟨9,_⟩ => palette_3_31_9
    | ⟨10,_⟩ => palette_3_31_10
    | ⟨11,_⟩ => palette_3_31_11
    | ⟨12,_⟩ => palette_3_31_12
    | ⟨13,_⟩ => palette_3_31_13
    | ⟨14,_⟩ => palette_3_31_14
    | ⟨15,_⟩ => palette_3_31_15
    | ⟨16,_⟩ => palette_3_31_16
    | ⟨17,_⟩ => palette_3_31_17
    | ⟨18,_⟩ => palette_3_31_18
    | ⟨19,_⟩ => palette_3_31_19
    | ⟨20,_⟩ => palette_3_31_20
    | ⟨21,_⟩ => palette_3_31_21
    | ⟨22,_⟩ => palette_3_31_22
    | ⟨23,_⟩ => palette_3_31_23
    | ⟨24,_⟩ => palette_3_31_24
    | ⟨25,_⟩ => palette_3_31_25
    | ⟨26,_⟩ => palette_3_31_26

private theorem palette_3_42_0 : checkBlock 3 0 2 2 2 0 27 = true := by decide +kernel
private theorem palette_3_42_1 : checkBlock 3 0 2 2 2 27 27 = true := by decide +kernel
private theorem palette_3_42_2 : checkBlock 3 0 2 2 2 54 27 = true := by decide +kernel
private theorem palette_3_42_3 : checkBlock 3 0 2 2 2 81 27 = true := by decide +kernel
private theorem palette_3_42_4 : checkBlock 3 0 2 2 2 108 27 = true := by decide +kernel
private theorem palette_3_42_5 : checkBlock 3 0 2 2 2 135 27 = true := by decide +kernel
private theorem palette_3_42_6 : checkBlock 3 0 2 2 2 162 27 = true := by decide +kernel
private theorem palette_3_42_7 : checkBlock 3 0 2 2 2 189 27 = true := by decide +kernel
private theorem palette_3_42_8 : checkBlock 3 0 2 2 2 216 27 = true := by decide +kernel
private theorem palette_3_42_9 : checkBlock 3 0 2 2 2 243 27 = true := by decide +kernel
private theorem palette_3_42_10 : checkBlock 3 0 2 2 2 270 27 = true := by decide +kernel
private theorem palette_3_42_11 : checkBlock 3 0 2 2 2 297 27 = true := by decide +kernel
private theorem palette_3_42_12 : checkBlock 3 0 2 2 2 324 27 = true := by decide +kernel
private theorem palette_3_42_13 : checkBlock 3 0 2 2 2 351 27 = true := by decide +kernel
private theorem palette_3_42_14 : checkBlock 3 0 2 2 2 378 27 = true := by decide +kernel
private theorem palette_3_42_15 : checkBlock 3 0 2 2 2 405 27 = true := by decide +kernel
private theorem palette_3_42_16 : checkBlock 3 0 2 2 2 432 27 = true := by decide +kernel
private theorem palette_3_42_17 : checkBlock 3 0 2 2 2 459 27 = true := by decide +kernel
private theorem palette_3_42_18 : checkBlock 3 0 2 2 2 486 27 = true := by decide +kernel
private theorem palette_3_42_19 : checkBlock 3 0 2 2 2 513 27 = true := by decide +kernel
private theorem palette_3_42_20 : checkBlock 3 0 2 2 2 540 27 = true := by decide +kernel
private theorem palette_3_42_21 : checkBlock 3 0 2 2 2 567 27 = true := by decide +kernel
private theorem palette_3_42_22 : checkBlock 3 0 2 2 2 594 27 = true := by decide +kernel
private theorem palette_3_42_23 : checkBlock 3 0 2 2 2 621 27 = true := by decide +kernel
private theorem palette_3_42_24 : checkBlock 3 0 2 2 2 648 27 = true := by decide +kernel
private theorem palette_3_42_25 : checkBlock 3 0 2 2 2 675 27 = true := by decide +kernel
private theorem palette_3_42_26 : checkBlock 3 0 2 2 2 702 27 = true := by decide +kernel

private theorem palette_3_42 : checkPalette 3 42 = true := by
  change checkBlock 3 0 2 2 2 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_42_0
    | ⟨1,_⟩ => palette_3_42_1
    | ⟨2,_⟩ => palette_3_42_2
    | ⟨3,_⟩ => palette_3_42_3
    | ⟨4,_⟩ => palette_3_42_4
    | ⟨5,_⟩ => palette_3_42_5
    | ⟨6,_⟩ => palette_3_42_6
    | ⟨7,_⟩ => palette_3_42_7
    | ⟨8,_⟩ => palette_3_42_8
    | ⟨9,_⟩ => palette_3_42_9
    | ⟨10,_⟩ => palette_3_42_10
    | ⟨11,_⟩ => palette_3_42_11
    | ⟨12,_⟩ => palette_3_42_12
    | ⟨13,_⟩ => palette_3_42_13
    | ⟨14,_⟩ => palette_3_42_14
    | ⟨15,_⟩ => palette_3_42_15
    | ⟨16,_⟩ => palette_3_42_16
    | ⟨17,_⟩ => palette_3_42_17
    | ⟨18,_⟩ => palette_3_42_18
    | ⟨19,_⟩ => palette_3_42_19
    | ⟨20,_⟩ => palette_3_42_20
    | ⟨21,_⟩ => palette_3_42_21
    | ⟨22,_⟩ => palette_3_42_22
    | ⟨23,_⟩ => palette_3_42_23
    | ⟨24,_⟩ => palette_3_42_24
    | ⟨25,_⟩ => palette_3_42_25
    | ⟨26,_⟩ => palette_3_42_26

private theorem palette_3_43_0 : checkBlock 3 0 2 2 3 0 27 = true := by decide +kernel
private theorem palette_3_43_1 : checkBlock 3 0 2 2 3 27 27 = true := by decide +kernel
private theorem palette_3_43_2 : checkBlock 3 0 2 2 3 54 27 = true := by decide +kernel
private theorem palette_3_43_3 : checkBlock 3 0 2 2 3 81 27 = true := by decide +kernel
private theorem palette_3_43_4 : checkBlock 3 0 2 2 3 108 27 = true := by decide +kernel
private theorem palette_3_43_5 : checkBlock 3 0 2 2 3 135 27 = true := by decide +kernel
private theorem palette_3_43_6 : checkBlock 3 0 2 2 3 162 27 = true := by decide +kernel
private theorem palette_3_43_7 : checkBlock 3 0 2 2 3 189 27 = true := by decide +kernel
private theorem palette_3_43_8 : checkBlock 3 0 2 2 3 216 27 = true := by decide +kernel
private theorem palette_3_43_9 : checkBlock 3 0 2 2 3 243 27 = true := by decide +kernel
private theorem palette_3_43_10 : checkBlock 3 0 2 2 3 270 27 = true := by decide +kernel
private theorem palette_3_43_11 : checkBlock 3 0 2 2 3 297 27 = true := by decide +kernel
private theorem palette_3_43_12 : checkBlock 3 0 2 2 3 324 27 = true := by decide +kernel
private theorem palette_3_43_13 : checkBlock 3 0 2 2 3 351 27 = true := by decide +kernel
private theorem palette_3_43_14 : checkBlock 3 0 2 2 3 378 27 = true := by decide +kernel
private theorem palette_3_43_15 : checkBlock 3 0 2 2 3 405 27 = true := by decide +kernel
private theorem palette_3_43_16 : checkBlock 3 0 2 2 3 432 27 = true := by decide +kernel
private theorem palette_3_43_17 : checkBlock 3 0 2 2 3 459 27 = true := by decide +kernel
private theorem palette_3_43_18 : checkBlock 3 0 2 2 3 486 27 = true := by decide +kernel
private theorem palette_3_43_19 : checkBlock 3 0 2 2 3 513 27 = true := by decide +kernel
private theorem palette_3_43_20 : checkBlock 3 0 2 2 3 540 27 = true := by decide +kernel
private theorem palette_3_43_21 : checkBlock 3 0 2 2 3 567 27 = true := by decide +kernel
private theorem palette_3_43_22 : checkBlock 3 0 2 2 3 594 27 = true := by decide +kernel
private theorem palette_3_43_23 : checkBlock 3 0 2 2 3 621 27 = true := by decide +kernel
private theorem palette_3_43_24 : checkBlock 3 0 2 2 3 648 27 = true := by decide +kernel
private theorem palette_3_43_25 : checkBlock 3 0 2 2 3 675 27 = true := by decide +kernel
private theorem palette_3_43_26 : checkBlock 3 0 2 2 3 702 27 = true := by decide +kernel

private theorem palette_3_43 : checkPalette 3 43 = true := by
  change checkBlock 3 0 2 2 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_43_0
    | ⟨1,_⟩ => palette_3_43_1
    | ⟨2,_⟩ => palette_3_43_2
    | ⟨3,_⟩ => palette_3_43_3
    | ⟨4,_⟩ => palette_3_43_4
    | ⟨5,_⟩ => palette_3_43_5
    | ⟨6,_⟩ => palette_3_43_6
    | ⟨7,_⟩ => palette_3_43_7
    | ⟨8,_⟩ => palette_3_43_8
    | ⟨9,_⟩ => palette_3_43_9
    | ⟨10,_⟩ => palette_3_43_10
    | ⟨11,_⟩ => palette_3_43_11
    | ⟨12,_⟩ => palette_3_43_12
    | ⟨13,_⟩ => palette_3_43_13
    | ⟨14,_⟩ => palette_3_43_14
    | ⟨15,_⟩ => palette_3_43_15
    | ⟨16,_⟩ => palette_3_43_16
    | ⟨17,_⟩ => palette_3_43_17
    | ⟨18,_⟩ => palette_3_43_18
    | ⟨19,_⟩ => palette_3_43_19
    | ⟨20,_⟩ => palette_3_43_20
    | ⟨21,_⟩ => palette_3_43_21
    | ⟨22,_⟩ => palette_3_43_22
    | ⟨23,_⟩ => palette_3_43_23
    | ⟨24,_⟩ => palette_3_43_24
    | ⟨25,_⟩ => palette_3_43_25
    | ⟨26,_⟩ => palette_3_43_26

private theorem palette_3_47_0 : checkBlock 3 0 2 3 3 0 27 = true := by decide +kernel
private theorem palette_3_47_1 : checkBlock 3 0 2 3 3 27 27 = true := by decide +kernel
private theorem palette_3_47_2 : checkBlock 3 0 2 3 3 54 27 = true := by decide +kernel
private theorem palette_3_47_3 : checkBlock 3 0 2 3 3 81 27 = true := by decide +kernel
private theorem palette_3_47_4 : checkBlock 3 0 2 3 3 108 27 = true := by decide +kernel
private theorem palette_3_47_5 : checkBlock 3 0 2 3 3 135 27 = true := by decide +kernel
private theorem palette_3_47_6 : checkBlock 3 0 2 3 3 162 27 = true := by decide +kernel
private theorem palette_3_47_7 : checkBlock 3 0 2 3 3 189 27 = true := by decide +kernel
private theorem palette_3_47_8 : checkBlock 3 0 2 3 3 216 27 = true := by decide +kernel
private theorem palette_3_47_9 : checkBlock 3 0 2 3 3 243 27 = true := by decide +kernel
private theorem palette_3_47_10 : checkBlock 3 0 2 3 3 270 27 = true := by decide +kernel
private theorem palette_3_47_11 : checkBlock 3 0 2 3 3 297 27 = true := by decide +kernel
private theorem palette_3_47_12 : checkBlock 3 0 2 3 3 324 27 = true := by decide +kernel
private theorem palette_3_47_13 : checkBlock 3 0 2 3 3 351 27 = true := by decide +kernel
private theorem palette_3_47_14 : checkBlock 3 0 2 3 3 378 27 = true := by decide +kernel
private theorem palette_3_47_15 : checkBlock 3 0 2 3 3 405 27 = true := by decide +kernel
private theorem palette_3_47_16 : checkBlock 3 0 2 3 3 432 27 = true := by decide +kernel
private theorem palette_3_47_17 : checkBlock 3 0 2 3 3 459 27 = true := by decide +kernel
private theorem palette_3_47_18 : checkBlock 3 0 2 3 3 486 27 = true := by decide +kernel
private theorem palette_3_47_19 : checkBlock 3 0 2 3 3 513 27 = true := by decide +kernel
private theorem palette_3_47_20 : checkBlock 3 0 2 3 3 540 27 = true := by decide +kernel
private theorem palette_3_47_21 : checkBlock 3 0 2 3 3 567 27 = true := by decide +kernel
private theorem palette_3_47_22 : checkBlock 3 0 2 3 3 594 27 = true := by decide +kernel
private theorem palette_3_47_23 : checkBlock 3 0 2 3 3 621 27 = true := by decide +kernel
private theorem palette_3_47_24 : checkBlock 3 0 2 3 3 648 27 = true := by decide +kernel
private theorem palette_3_47_25 : checkBlock 3 0 2 3 3 675 27 = true := by decide +kernel
private theorem palette_3_47_26 : checkBlock 3 0 2 3 3 702 27 = true := by decide +kernel

private theorem palette_3_47 : checkPalette 3 47 = true := by
  change checkBlock 3 0 2 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_47_0
    | ⟨1,_⟩ => palette_3_47_1
    | ⟨2,_⟩ => palette_3_47_2
    | ⟨3,_⟩ => palette_3_47_3
    | ⟨4,_⟩ => palette_3_47_4
    | ⟨5,_⟩ => palette_3_47_5
    | ⟨6,_⟩ => palette_3_47_6
    | ⟨7,_⟩ => palette_3_47_7
    | ⟨8,_⟩ => palette_3_47_8
    | ⟨9,_⟩ => palette_3_47_9
    | ⟨10,_⟩ => palette_3_47_10
    | ⟨11,_⟩ => palette_3_47_11
    | ⟨12,_⟩ => palette_3_47_12
    | ⟨13,_⟩ => palette_3_47_13
    | ⟨14,_⟩ => palette_3_47_14
    | ⟨15,_⟩ => palette_3_47_15
    | ⟨16,_⟩ => palette_3_47_16
    | ⟨17,_⟩ => palette_3_47_17
    | ⟨18,_⟩ => palette_3_47_18
    | ⟨19,_⟩ => palette_3_47_19
    | ⟨20,_⟩ => palette_3_47_20
    | ⟨21,_⟩ => palette_3_47_21
    | ⟨22,_⟩ => palette_3_47_22
    | ⟨23,_⟩ => palette_3_47_23
    | ⟨24,_⟩ => palette_3_47_24
    | ⟨25,_⟩ => palette_3_47_25
    | ⟨26,_⟩ => palette_3_47_26

private theorem palette_3_63_0 : checkBlock 3 0 3 3 3 0 27 = true := by decide +kernel
private theorem palette_3_63_1 : checkBlock 3 0 3 3 3 27 27 = true := by decide +kernel
private theorem palette_3_63_2 : checkBlock 3 0 3 3 3 54 27 = true := by decide +kernel
private theorem palette_3_63_3 : checkBlock 3 0 3 3 3 81 27 = true := by decide +kernel
private theorem palette_3_63_4 : checkBlock 3 0 3 3 3 108 27 = true := by decide +kernel
private theorem palette_3_63_5 : checkBlock 3 0 3 3 3 135 27 = true := by decide +kernel
private theorem palette_3_63_6 : checkBlock 3 0 3 3 3 162 27 = true := by decide +kernel
private theorem palette_3_63_7 : checkBlock 3 0 3 3 3 189 27 = true := by decide +kernel
private theorem palette_3_63_8 : checkBlock 3 0 3 3 3 216 27 = true := by decide +kernel
private theorem palette_3_63_9 : checkBlock 3 0 3 3 3 243 27 = true := by decide +kernel
private theorem palette_3_63_10 : checkBlock 3 0 3 3 3 270 27 = true := by decide +kernel
private theorem palette_3_63_11 : checkBlock 3 0 3 3 3 297 27 = true := by decide +kernel
private theorem palette_3_63_12 : checkBlock 3 0 3 3 3 324 27 = true := by decide +kernel
private theorem palette_3_63_13 : checkBlock 3 0 3 3 3 351 27 = true := by decide +kernel
private theorem palette_3_63_14 : checkBlock 3 0 3 3 3 378 27 = true := by decide +kernel
private theorem palette_3_63_15 : checkBlock 3 0 3 3 3 405 27 = true := by decide +kernel
private theorem palette_3_63_16 : checkBlock 3 0 3 3 3 432 27 = true := by decide +kernel
private theorem palette_3_63_17 : checkBlock 3 0 3 3 3 459 27 = true := by decide +kernel
private theorem palette_3_63_18 : checkBlock 3 0 3 3 3 486 27 = true := by decide +kernel
private theorem palette_3_63_19 : checkBlock 3 0 3 3 3 513 27 = true := by decide +kernel
private theorem palette_3_63_20 : checkBlock 3 0 3 3 3 540 27 = true := by decide +kernel
private theorem palette_3_63_21 : checkBlock 3 0 3 3 3 567 27 = true := by decide +kernel
private theorem palette_3_63_22 : checkBlock 3 0 3 3 3 594 27 = true := by decide +kernel
private theorem palette_3_63_23 : checkBlock 3 0 3 3 3 621 27 = true := by decide +kernel
private theorem palette_3_63_24 : checkBlock 3 0 3 3 3 648 27 = true := by decide +kernel
private theorem palette_3_63_25 : checkBlock 3 0 3 3 3 675 27 = true := by decide +kernel
private theorem palette_3_63_26 : checkBlock 3 0 3 3 3 702 27 = true := by decide +kernel

private theorem palette_3_63 : checkPalette 3 63 = true := by
  change checkBlock 3 0 3 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_63_0
    | ⟨1,_⟩ => palette_3_63_1
    | ⟨2,_⟩ => palette_3_63_2
    | ⟨3,_⟩ => palette_3_63_3
    | ⟨4,_⟩ => palette_3_63_4
    | ⟨5,_⟩ => palette_3_63_5
    | ⟨6,_⟩ => palette_3_63_6
    | ⟨7,_⟩ => palette_3_63_7
    | ⟨8,_⟩ => palette_3_63_8
    | ⟨9,_⟩ => palette_3_63_9
    | ⟨10,_⟩ => palette_3_63_10
    | ⟨11,_⟩ => palette_3_63_11
    | ⟨12,_⟩ => palette_3_63_12
    | ⟨13,_⟩ => palette_3_63_13
    | ⟨14,_⟩ => palette_3_63_14
    | ⟨15,_⟩ => palette_3_63_15
    | ⟨16,_⟩ => palette_3_63_16
    | ⟨17,_⟩ => palette_3_63_17
    | ⟨18,_⟩ => palette_3_63_18
    | ⟨19,_⟩ => palette_3_63_19
    | ⟨20,_⟩ => palette_3_63_20
    | ⟨21,_⟩ => palette_3_63_21
    | ⟨22,_⟩ => palette_3_63_22
    | ⟨23,_⟩ => palette_3_63_23
    | ⟨24,_⟩ => palette_3_63_24
    | ⟨25,_⟩ => palette_3_63_25
    | ⟨26,_⟩ => palette_3_63_26

private theorem palette_3_86_0 : checkBlock 3 1 1 1 2 0 27 = true := by decide +kernel
private theorem palette_3_86_1 : checkBlock 3 1 1 1 2 27 27 = true := by decide +kernel
private theorem palette_3_86_2 : checkBlock 3 1 1 1 2 54 27 = true := by decide +kernel
private theorem palette_3_86_3 : checkBlock 3 1 1 1 2 81 27 = true := by decide +kernel
private theorem palette_3_86_4 : checkBlock 3 1 1 1 2 108 27 = true := by decide +kernel
private theorem palette_3_86_5 : checkBlock 3 1 1 1 2 135 27 = true := by decide +kernel
private theorem palette_3_86_6 : checkBlock 3 1 1 1 2 162 27 = true := by decide +kernel
private theorem palette_3_86_7 : checkBlock 3 1 1 1 2 189 27 = true := by decide +kernel
private theorem palette_3_86_8 : checkBlock 3 1 1 1 2 216 27 = true := by decide +kernel
private theorem palette_3_86_9 : checkBlock 3 1 1 1 2 243 27 = true := by decide +kernel
private theorem palette_3_86_10 : checkBlock 3 1 1 1 2 270 27 = true := by decide +kernel
private theorem palette_3_86_11 : checkBlock 3 1 1 1 2 297 27 = true := by decide +kernel
private theorem palette_3_86_12 : checkBlock 3 1 1 1 2 324 27 = true := by decide +kernel
private theorem palette_3_86_13 : checkBlock 3 1 1 1 2 351 27 = true := by decide +kernel
private theorem palette_3_86_14 : checkBlock 3 1 1 1 2 378 27 = true := by decide +kernel
private theorem palette_3_86_15 : checkBlock 3 1 1 1 2 405 27 = true := by decide +kernel
private theorem palette_3_86_16 : checkBlock 3 1 1 1 2 432 27 = true := by decide +kernel
private theorem palette_3_86_17 : checkBlock 3 1 1 1 2 459 27 = true := by decide +kernel
private theorem palette_3_86_18 : checkBlock 3 1 1 1 2 486 27 = true := by decide +kernel
private theorem palette_3_86_19 : checkBlock 3 1 1 1 2 513 27 = true := by decide +kernel
private theorem palette_3_86_20 : checkBlock 3 1 1 1 2 540 27 = true := by decide +kernel
private theorem palette_3_86_21 : checkBlock 3 1 1 1 2 567 27 = true := by decide +kernel
private theorem palette_3_86_22 : checkBlock 3 1 1 1 2 594 27 = true := by decide +kernel
private theorem palette_3_86_23 : checkBlock 3 1 1 1 2 621 27 = true := by decide +kernel
private theorem palette_3_86_24 : checkBlock 3 1 1 1 2 648 27 = true := by decide +kernel
private theorem palette_3_86_25 : checkBlock 3 1 1 1 2 675 27 = true := by decide +kernel
private theorem palette_3_86_26 : checkBlock 3 1 1 1 2 702 27 = true := by decide +kernel

private theorem palette_3_86 : checkPalette 3 86 = true := by
  change checkBlock 3 1 1 1 2 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_86_0
    | ⟨1,_⟩ => palette_3_86_1
    | ⟨2,_⟩ => palette_3_86_2
    | ⟨3,_⟩ => palette_3_86_3
    | ⟨4,_⟩ => palette_3_86_4
    | ⟨5,_⟩ => palette_3_86_5
    | ⟨6,_⟩ => palette_3_86_6
    | ⟨7,_⟩ => palette_3_86_7
    | ⟨8,_⟩ => palette_3_86_8
    | ⟨9,_⟩ => palette_3_86_9
    | ⟨10,_⟩ => palette_3_86_10
    | ⟨11,_⟩ => palette_3_86_11
    | ⟨12,_⟩ => palette_3_86_12
    | ⟨13,_⟩ => palette_3_86_13
    | ⟨14,_⟩ => palette_3_86_14
    | ⟨15,_⟩ => palette_3_86_15
    | ⟨16,_⟩ => palette_3_86_16
    | ⟨17,_⟩ => palette_3_86_17
    | ⟨18,_⟩ => palette_3_86_18
    | ⟨19,_⟩ => palette_3_86_19
    | ⟨20,_⟩ => palette_3_86_20
    | ⟨21,_⟩ => palette_3_86_21
    | ⟨22,_⟩ => palette_3_86_22
    | ⟨23,_⟩ => palette_3_86_23
    | ⟨24,_⟩ => palette_3_86_24
    | ⟨25,_⟩ => palette_3_86_25
    | ⟨26,_⟩ => palette_3_86_26

private theorem palette_3_87_0 : checkBlock 3 1 1 1 3 0 27 = true := by decide +kernel
private theorem palette_3_87_1 : checkBlock 3 1 1 1 3 27 27 = true := by decide +kernel
private theorem palette_3_87_2 : checkBlock 3 1 1 1 3 54 27 = true := by decide +kernel
private theorem palette_3_87_3 : checkBlock 3 1 1 1 3 81 27 = true := by decide +kernel
private theorem palette_3_87_4 : checkBlock 3 1 1 1 3 108 27 = true := by decide +kernel
private theorem palette_3_87_5 : checkBlock 3 1 1 1 3 135 27 = true := by decide +kernel
private theorem palette_3_87_6 : checkBlock 3 1 1 1 3 162 27 = true := by decide +kernel
private theorem palette_3_87_7 : checkBlock 3 1 1 1 3 189 27 = true := by decide +kernel
private theorem palette_3_87_8 : checkBlock 3 1 1 1 3 216 27 = true := by decide +kernel
private theorem palette_3_87_9 : checkBlock 3 1 1 1 3 243 27 = true := by decide +kernel
private theorem palette_3_87_10 : checkBlock 3 1 1 1 3 270 27 = true := by decide +kernel
private theorem palette_3_87_11 : checkBlock 3 1 1 1 3 297 27 = true := by decide +kernel
private theorem palette_3_87_12 : checkBlock 3 1 1 1 3 324 27 = true := by decide +kernel
private theorem palette_3_87_13 : checkBlock 3 1 1 1 3 351 27 = true := by decide +kernel
private theorem palette_3_87_14 : checkBlock 3 1 1 1 3 378 27 = true := by decide +kernel
private theorem palette_3_87_15 : checkBlock 3 1 1 1 3 405 27 = true := by decide +kernel
private theorem palette_3_87_16 : checkBlock 3 1 1 1 3 432 27 = true := by decide +kernel
private theorem palette_3_87_17 : checkBlock 3 1 1 1 3 459 27 = true := by decide +kernel
private theorem palette_3_87_18 : checkBlock 3 1 1 1 3 486 27 = true := by decide +kernel
private theorem palette_3_87_19 : checkBlock 3 1 1 1 3 513 27 = true := by decide +kernel
private theorem palette_3_87_20 : checkBlock 3 1 1 1 3 540 27 = true := by decide +kernel
private theorem palette_3_87_21 : checkBlock 3 1 1 1 3 567 27 = true := by decide +kernel
private theorem palette_3_87_22 : checkBlock 3 1 1 1 3 594 27 = true := by decide +kernel
private theorem palette_3_87_23 : checkBlock 3 1 1 1 3 621 27 = true := by decide +kernel
private theorem palette_3_87_24 : checkBlock 3 1 1 1 3 648 27 = true := by decide +kernel
private theorem palette_3_87_25 : checkBlock 3 1 1 1 3 675 27 = true := by decide +kernel
private theorem palette_3_87_26 : checkBlock 3 1 1 1 3 702 27 = true := by decide +kernel

private theorem palette_3_87 : checkPalette 3 87 = true := by
  change checkBlock 3 1 1 1 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_87_0
    | ⟨1,_⟩ => palette_3_87_1
    | ⟨2,_⟩ => palette_3_87_2
    | ⟨3,_⟩ => palette_3_87_3
    | ⟨4,_⟩ => palette_3_87_4
    | ⟨5,_⟩ => palette_3_87_5
    | ⟨6,_⟩ => palette_3_87_6
    | ⟨7,_⟩ => palette_3_87_7
    | ⟨8,_⟩ => palette_3_87_8
    | ⟨9,_⟩ => palette_3_87_9
    | ⟨10,_⟩ => palette_3_87_10
    | ⟨11,_⟩ => palette_3_87_11
    | ⟨12,_⟩ => palette_3_87_12
    | ⟨13,_⟩ => palette_3_87_13
    | ⟨14,_⟩ => palette_3_87_14
    | ⟨15,_⟩ => palette_3_87_15
    | ⟨16,_⟩ => palette_3_87_16
    | ⟨17,_⟩ => palette_3_87_17
    | ⟨18,_⟩ => palette_3_87_18
    | ⟨19,_⟩ => palette_3_87_19
    | ⟨20,_⟩ => palette_3_87_20
    | ⟨21,_⟩ => palette_3_87_21
    | ⟨22,_⟩ => palette_3_87_22
    | ⟨23,_⟩ => palette_3_87_23
    | ⟨24,_⟩ => palette_3_87_24
    | ⟨25,_⟩ => palette_3_87_25
    | ⟨26,_⟩ => palette_3_87_26

private theorem palette_3_90_0 : checkBlock 3 1 1 2 2 0 27 = true := by decide +kernel
private theorem palette_3_90_1 : checkBlock 3 1 1 2 2 27 27 = true := by decide +kernel
private theorem palette_3_90_2 : checkBlock 3 1 1 2 2 54 27 = true := by decide +kernel
private theorem palette_3_90_3 : checkBlock 3 1 1 2 2 81 27 = true := by decide +kernel
private theorem palette_3_90_4 : checkBlock 3 1 1 2 2 108 27 = true := by decide +kernel
private theorem palette_3_90_5 : checkBlock 3 1 1 2 2 135 27 = true := by decide +kernel
private theorem palette_3_90_6 : checkBlock 3 1 1 2 2 162 27 = true := by decide +kernel
private theorem palette_3_90_7 : checkBlock 3 1 1 2 2 189 27 = true := by decide +kernel
private theorem palette_3_90_8 : checkBlock 3 1 1 2 2 216 27 = true := by decide +kernel
private theorem palette_3_90_9 : checkBlock 3 1 1 2 2 243 27 = true := by decide +kernel
private theorem palette_3_90_10 : checkBlock 3 1 1 2 2 270 27 = true := by decide +kernel
private theorem palette_3_90_11 : checkBlock 3 1 1 2 2 297 27 = true := by decide +kernel
private theorem palette_3_90_12 : checkBlock 3 1 1 2 2 324 27 = true := by decide +kernel
private theorem palette_3_90_13 : checkBlock 3 1 1 2 2 351 27 = true := by decide +kernel
private theorem palette_3_90_14 : checkBlock 3 1 1 2 2 378 27 = true := by decide +kernel
private theorem palette_3_90_15 : checkBlock 3 1 1 2 2 405 27 = true := by decide +kernel
private theorem palette_3_90_16 : checkBlock 3 1 1 2 2 432 27 = true := by decide +kernel
private theorem palette_3_90_17 : checkBlock 3 1 1 2 2 459 27 = true := by decide +kernel
private theorem palette_3_90_18 : checkBlock 3 1 1 2 2 486 27 = true := by decide +kernel
private theorem palette_3_90_19 : checkBlock 3 1 1 2 2 513 27 = true := by decide +kernel
private theorem palette_3_90_20 : checkBlock 3 1 1 2 2 540 27 = true := by decide +kernel
private theorem palette_3_90_21 : checkBlock 3 1 1 2 2 567 27 = true := by decide +kernel
private theorem palette_3_90_22 : checkBlock 3 1 1 2 2 594 27 = true := by decide +kernel
private theorem palette_3_90_23 : checkBlock 3 1 1 2 2 621 27 = true := by decide +kernel
private theorem palette_3_90_24 : checkBlock 3 1 1 2 2 648 27 = true := by decide +kernel
private theorem palette_3_90_25 : checkBlock 3 1 1 2 2 675 27 = true := by decide +kernel
private theorem palette_3_90_26 : checkBlock 3 1 1 2 2 702 27 = true := by decide +kernel

private theorem palette_3_90 : checkPalette 3 90 = true := by
  change checkBlock 3 1 1 2 2 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_90_0
    | ⟨1,_⟩ => palette_3_90_1
    | ⟨2,_⟩ => palette_3_90_2
    | ⟨3,_⟩ => palette_3_90_3
    | ⟨4,_⟩ => palette_3_90_4
    | ⟨5,_⟩ => palette_3_90_5
    | ⟨6,_⟩ => palette_3_90_6
    | ⟨7,_⟩ => palette_3_90_7
    | ⟨8,_⟩ => palette_3_90_8
    | ⟨9,_⟩ => palette_3_90_9
    | ⟨10,_⟩ => palette_3_90_10
    | ⟨11,_⟩ => palette_3_90_11
    | ⟨12,_⟩ => palette_3_90_12
    | ⟨13,_⟩ => palette_3_90_13
    | ⟨14,_⟩ => palette_3_90_14
    | ⟨15,_⟩ => palette_3_90_15
    | ⟨16,_⟩ => palette_3_90_16
    | ⟨17,_⟩ => palette_3_90_17
    | ⟨18,_⟩ => palette_3_90_18
    | ⟨19,_⟩ => palette_3_90_19
    | ⟨20,_⟩ => palette_3_90_20
    | ⟨21,_⟩ => palette_3_90_21
    | ⟨22,_⟩ => palette_3_90_22
    | ⟨23,_⟩ => palette_3_90_23
    | ⟨24,_⟩ => palette_3_90_24
    | ⟨25,_⟩ => palette_3_90_25
    | ⟨26,_⟩ => palette_3_90_26

private theorem palette_3_91_0 : checkBlock 3 1 1 2 3 0 27 = true := by decide +kernel
private theorem palette_3_91_1 : checkBlock 3 1 1 2 3 27 27 = true := by decide +kernel
private theorem palette_3_91_2 : checkBlock 3 1 1 2 3 54 27 = true := by decide +kernel
private theorem palette_3_91_3 : checkBlock 3 1 1 2 3 81 27 = true := by decide +kernel
private theorem palette_3_91_4 : checkBlock 3 1 1 2 3 108 27 = true := by decide +kernel
private theorem palette_3_91_5 : checkBlock 3 1 1 2 3 135 27 = true := by decide +kernel
private theorem palette_3_91_6 : checkBlock 3 1 1 2 3 162 27 = true := by decide +kernel
private theorem palette_3_91_7 : checkBlock 3 1 1 2 3 189 27 = true := by decide +kernel
private theorem palette_3_91_8 : checkBlock 3 1 1 2 3 216 27 = true := by decide +kernel
private theorem palette_3_91_9 : checkBlock 3 1 1 2 3 243 27 = true := by decide +kernel
private theorem palette_3_91_10 : checkBlock 3 1 1 2 3 270 27 = true := by decide +kernel
private theorem palette_3_91_11 : checkBlock 3 1 1 2 3 297 27 = true := by decide +kernel
private theorem palette_3_91_12 : checkBlock 3 1 1 2 3 324 27 = true := by decide +kernel
private theorem palette_3_91_13 : checkBlock 3 1 1 2 3 351 27 = true := by decide +kernel
private theorem palette_3_91_14 : checkBlock 3 1 1 2 3 378 27 = true := by decide +kernel
private theorem palette_3_91_15 : checkBlock 3 1 1 2 3 405 27 = true := by decide +kernel
private theorem palette_3_91_16 : checkBlock 3 1 1 2 3 432 27 = true := by decide +kernel
private theorem palette_3_91_17 : checkBlock 3 1 1 2 3 459 27 = true := by decide +kernel
private theorem palette_3_91_18 : checkBlock 3 1 1 2 3 486 27 = true := by decide +kernel
private theorem palette_3_91_19 : checkBlock 3 1 1 2 3 513 27 = true := by decide +kernel
private theorem palette_3_91_20 : checkBlock 3 1 1 2 3 540 27 = true := by decide +kernel
private theorem palette_3_91_21 : checkBlock 3 1 1 2 3 567 27 = true := by decide +kernel
private theorem palette_3_91_22 : checkBlock 3 1 1 2 3 594 27 = true := by decide +kernel
private theorem palette_3_91_23 : checkBlock 3 1 1 2 3 621 27 = true := by decide +kernel
private theorem palette_3_91_24 : checkBlock 3 1 1 2 3 648 27 = true := by decide +kernel
private theorem palette_3_91_25 : checkBlock 3 1 1 2 3 675 27 = true := by decide +kernel
private theorem palette_3_91_26 : checkBlock 3 1 1 2 3 702 27 = true := by decide +kernel

private theorem palette_3_91 : checkPalette 3 91 = true := by
  change checkBlock 3 1 1 2 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_91_0
    | ⟨1,_⟩ => palette_3_91_1
    | ⟨2,_⟩ => palette_3_91_2
    | ⟨3,_⟩ => palette_3_91_3
    | ⟨4,_⟩ => palette_3_91_4
    | ⟨5,_⟩ => palette_3_91_5
    | ⟨6,_⟩ => palette_3_91_6
    | ⟨7,_⟩ => palette_3_91_7
    | ⟨8,_⟩ => palette_3_91_8
    | ⟨9,_⟩ => palette_3_91_9
    | ⟨10,_⟩ => palette_3_91_10
    | ⟨11,_⟩ => palette_3_91_11
    | ⟨12,_⟩ => palette_3_91_12
    | ⟨13,_⟩ => palette_3_91_13
    | ⟨14,_⟩ => palette_3_91_14
    | ⟨15,_⟩ => palette_3_91_15
    | ⟨16,_⟩ => palette_3_91_16
    | ⟨17,_⟩ => palette_3_91_17
    | ⟨18,_⟩ => palette_3_91_18
    | ⟨19,_⟩ => palette_3_91_19
    | ⟨20,_⟩ => palette_3_91_20
    | ⟨21,_⟩ => palette_3_91_21
    | ⟨22,_⟩ => palette_3_91_22
    | ⟨23,_⟩ => palette_3_91_23
    | ⟨24,_⟩ => palette_3_91_24
    | ⟨25,_⟩ => palette_3_91_25
    | ⟨26,_⟩ => palette_3_91_26

private theorem palette_3_95_0 : checkBlock 3 1 1 3 3 0 27 = true := by decide +kernel
private theorem palette_3_95_1 : checkBlock 3 1 1 3 3 27 27 = true := by decide +kernel
private theorem palette_3_95_2 : checkBlock 3 1 1 3 3 54 27 = true := by decide +kernel
private theorem palette_3_95_3 : checkBlock 3 1 1 3 3 81 27 = true := by decide +kernel
private theorem palette_3_95_4 : checkBlock 3 1 1 3 3 108 27 = true := by decide +kernel
private theorem palette_3_95_5 : checkBlock 3 1 1 3 3 135 27 = true := by decide +kernel
private theorem palette_3_95_6 : checkBlock 3 1 1 3 3 162 27 = true := by decide +kernel
private theorem palette_3_95_7 : checkBlock 3 1 1 3 3 189 27 = true := by decide +kernel
private theorem palette_3_95_8 : checkBlock 3 1 1 3 3 216 27 = true := by decide +kernel
private theorem palette_3_95_9 : checkBlock 3 1 1 3 3 243 27 = true := by decide +kernel
private theorem palette_3_95_10 : checkBlock 3 1 1 3 3 270 27 = true := by decide +kernel
private theorem palette_3_95_11 : checkBlock 3 1 1 3 3 297 27 = true := by decide +kernel
private theorem palette_3_95_12 : checkBlock 3 1 1 3 3 324 27 = true := by decide +kernel
private theorem palette_3_95_13 : checkBlock 3 1 1 3 3 351 27 = true := by decide +kernel
private theorem palette_3_95_14 : checkBlock 3 1 1 3 3 378 27 = true := by decide +kernel
private theorem palette_3_95_15 : checkBlock 3 1 1 3 3 405 27 = true := by decide +kernel
private theorem palette_3_95_16 : checkBlock 3 1 1 3 3 432 27 = true := by decide +kernel
private theorem palette_3_95_17 : checkBlock 3 1 1 3 3 459 27 = true := by decide +kernel
private theorem palette_3_95_18 : checkBlock 3 1 1 3 3 486 27 = true := by decide +kernel
private theorem palette_3_95_19 : checkBlock 3 1 1 3 3 513 27 = true := by decide +kernel
private theorem palette_3_95_20 : checkBlock 3 1 1 3 3 540 27 = true := by decide +kernel
private theorem palette_3_95_21 : checkBlock 3 1 1 3 3 567 27 = true := by decide +kernel
private theorem palette_3_95_22 : checkBlock 3 1 1 3 3 594 27 = true := by decide +kernel
private theorem palette_3_95_23 : checkBlock 3 1 1 3 3 621 27 = true := by decide +kernel
private theorem palette_3_95_24 : checkBlock 3 1 1 3 3 648 27 = true := by decide +kernel
private theorem palette_3_95_25 : checkBlock 3 1 1 3 3 675 27 = true := by decide +kernel
private theorem palette_3_95_26 : checkBlock 3 1 1 3 3 702 27 = true := by decide +kernel

private theorem palette_3_95 : checkPalette 3 95 = true := by
  change checkBlock 3 1 1 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_95_0
    | ⟨1,_⟩ => palette_3_95_1
    | ⟨2,_⟩ => palette_3_95_2
    | ⟨3,_⟩ => palette_3_95_3
    | ⟨4,_⟩ => palette_3_95_4
    | ⟨5,_⟩ => palette_3_95_5
    | ⟨6,_⟩ => palette_3_95_6
    | ⟨7,_⟩ => palette_3_95_7
    | ⟨8,_⟩ => palette_3_95_8
    | ⟨9,_⟩ => palette_3_95_9
    | ⟨10,_⟩ => palette_3_95_10
    | ⟨11,_⟩ => palette_3_95_11
    | ⟨12,_⟩ => palette_3_95_12
    | ⟨13,_⟩ => palette_3_95_13
    | ⟨14,_⟩ => palette_3_95_14
    | ⟨15,_⟩ => palette_3_95_15
    | ⟨16,_⟩ => palette_3_95_16
    | ⟨17,_⟩ => palette_3_95_17
    | ⟨18,_⟩ => palette_3_95_18
    | ⟨19,_⟩ => palette_3_95_19
    | ⟨20,_⟩ => palette_3_95_20
    | ⟨21,_⟩ => palette_3_95_21
    | ⟨22,_⟩ => palette_3_95_22
    | ⟨23,_⟩ => palette_3_95_23
    | ⟨24,_⟩ => palette_3_95_24
    | ⟨25,_⟩ => palette_3_95_25
    | ⟨26,_⟩ => palette_3_95_26

private theorem palette_3_106_0 : checkBlock 3 1 2 2 2 0 27 = true := by decide +kernel
private theorem palette_3_106_1 : checkBlock 3 1 2 2 2 27 27 = true := by decide +kernel
private theorem palette_3_106_2 : checkBlock 3 1 2 2 2 54 27 = true := by decide +kernel
private theorem palette_3_106_3 : checkBlock 3 1 2 2 2 81 27 = true := by decide +kernel
private theorem palette_3_106_4 : checkBlock 3 1 2 2 2 108 27 = true := by decide +kernel
private theorem palette_3_106_5 : checkBlock 3 1 2 2 2 135 27 = true := by decide +kernel
private theorem palette_3_106_6 : checkBlock 3 1 2 2 2 162 27 = true := by decide +kernel
private theorem palette_3_106_7 : checkBlock 3 1 2 2 2 189 27 = true := by decide +kernel
private theorem palette_3_106_8 : checkBlock 3 1 2 2 2 216 27 = true := by decide +kernel
private theorem palette_3_106_9 : checkBlock 3 1 2 2 2 243 27 = true := by decide +kernel
private theorem palette_3_106_10 : checkBlock 3 1 2 2 2 270 27 = true := by decide +kernel
private theorem palette_3_106_11 : checkBlock 3 1 2 2 2 297 27 = true := by decide +kernel
private theorem palette_3_106_12 : checkBlock 3 1 2 2 2 324 27 = true := by decide +kernel
private theorem palette_3_106_13 : checkBlock 3 1 2 2 2 351 27 = true := by decide +kernel
private theorem palette_3_106_14 : checkBlock 3 1 2 2 2 378 27 = true := by decide +kernel
private theorem palette_3_106_15 : checkBlock 3 1 2 2 2 405 27 = true := by decide +kernel
private theorem palette_3_106_16 : checkBlock 3 1 2 2 2 432 27 = true := by decide +kernel
private theorem palette_3_106_17 : checkBlock 3 1 2 2 2 459 27 = true := by decide +kernel
private theorem palette_3_106_18 : checkBlock 3 1 2 2 2 486 27 = true := by decide +kernel
private theorem palette_3_106_19 : checkBlock 3 1 2 2 2 513 27 = true := by decide +kernel
private theorem palette_3_106_20 : checkBlock 3 1 2 2 2 540 27 = true := by decide +kernel
private theorem palette_3_106_21 : checkBlock 3 1 2 2 2 567 27 = true := by decide +kernel
private theorem palette_3_106_22 : checkBlock 3 1 2 2 2 594 27 = true := by decide +kernel
private theorem palette_3_106_23 : checkBlock 3 1 2 2 2 621 27 = true := by decide +kernel
private theorem palette_3_106_24 : checkBlock 3 1 2 2 2 648 27 = true := by decide +kernel
private theorem palette_3_106_25 : checkBlock 3 1 2 2 2 675 27 = true := by decide +kernel
private theorem palette_3_106_26 : checkBlock 3 1 2 2 2 702 27 = true := by decide +kernel

private theorem palette_3_106 : checkPalette 3 106 = true := by
  change checkBlock 3 1 2 2 2 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_106_0
    | ⟨1,_⟩ => palette_3_106_1
    | ⟨2,_⟩ => palette_3_106_2
    | ⟨3,_⟩ => palette_3_106_3
    | ⟨4,_⟩ => palette_3_106_4
    | ⟨5,_⟩ => palette_3_106_5
    | ⟨6,_⟩ => palette_3_106_6
    | ⟨7,_⟩ => palette_3_106_7
    | ⟨8,_⟩ => palette_3_106_8
    | ⟨9,_⟩ => palette_3_106_9
    | ⟨10,_⟩ => palette_3_106_10
    | ⟨11,_⟩ => palette_3_106_11
    | ⟨12,_⟩ => palette_3_106_12
    | ⟨13,_⟩ => palette_3_106_13
    | ⟨14,_⟩ => palette_3_106_14
    | ⟨15,_⟩ => palette_3_106_15
    | ⟨16,_⟩ => palette_3_106_16
    | ⟨17,_⟩ => palette_3_106_17
    | ⟨18,_⟩ => palette_3_106_18
    | ⟨19,_⟩ => palette_3_106_19
    | ⟨20,_⟩ => palette_3_106_20
    | ⟨21,_⟩ => palette_3_106_21
    | ⟨22,_⟩ => palette_3_106_22
    | ⟨23,_⟩ => palette_3_106_23
    | ⟨24,_⟩ => palette_3_106_24
    | ⟨25,_⟩ => palette_3_106_25
    | ⟨26,_⟩ => palette_3_106_26

private theorem palette_3_107_0 : checkBlock 3 1 2 2 3 0 27 = true := by decide +kernel
private theorem palette_3_107_1 : checkBlock 3 1 2 2 3 27 27 = true := by decide +kernel
private theorem palette_3_107_2 : checkBlock 3 1 2 2 3 54 27 = true := by decide +kernel
private theorem palette_3_107_3 : checkBlock 3 1 2 2 3 81 27 = true := by decide +kernel
private theorem palette_3_107_4 : checkBlock 3 1 2 2 3 108 27 = true := by decide +kernel
private theorem palette_3_107_5 : checkBlock 3 1 2 2 3 135 27 = true := by decide +kernel
private theorem palette_3_107_6 : checkBlock 3 1 2 2 3 162 27 = true := by decide +kernel
private theorem palette_3_107_7 : checkBlock 3 1 2 2 3 189 27 = true := by decide +kernel
private theorem palette_3_107_8 : checkBlock 3 1 2 2 3 216 27 = true := by decide +kernel
private theorem palette_3_107_9 : checkBlock 3 1 2 2 3 243 27 = true := by decide +kernel
private theorem palette_3_107_10 : checkBlock 3 1 2 2 3 270 27 = true := by decide +kernel
private theorem palette_3_107_11 : checkBlock 3 1 2 2 3 297 27 = true := by decide +kernel
private theorem palette_3_107_12 : checkBlock 3 1 2 2 3 324 27 = true := by decide +kernel
private theorem palette_3_107_13 : checkBlock 3 1 2 2 3 351 27 = true := by decide +kernel
private theorem palette_3_107_14 : checkBlock 3 1 2 2 3 378 27 = true := by decide +kernel
private theorem palette_3_107_15 : checkBlock 3 1 2 2 3 405 27 = true := by decide +kernel
private theorem palette_3_107_16 : checkBlock 3 1 2 2 3 432 27 = true := by decide +kernel
private theorem palette_3_107_17 : checkBlock 3 1 2 2 3 459 27 = true := by decide +kernel
private theorem palette_3_107_18 : checkBlock 3 1 2 2 3 486 27 = true := by decide +kernel
private theorem palette_3_107_19 : checkBlock 3 1 2 2 3 513 27 = true := by decide +kernel
private theorem palette_3_107_20 : checkBlock 3 1 2 2 3 540 27 = true := by decide +kernel
private theorem palette_3_107_21 : checkBlock 3 1 2 2 3 567 27 = true := by decide +kernel
private theorem palette_3_107_22 : checkBlock 3 1 2 2 3 594 27 = true := by decide +kernel
private theorem palette_3_107_23 : checkBlock 3 1 2 2 3 621 27 = true := by decide +kernel
private theorem palette_3_107_24 : checkBlock 3 1 2 2 3 648 27 = true := by decide +kernel
private theorem palette_3_107_25 : checkBlock 3 1 2 2 3 675 27 = true := by decide +kernel
private theorem palette_3_107_26 : checkBlock 3 1 2 2 3 702 27 = true := by decide +kernel

private theorem palette_3_107 : checkPalette 3 107 = true := by
  change checkBlock 3 1 2 2 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_107_0
    | ⟨1,_⟩ => palette_3_107_1
    | ⟨2,_⟩ => palette_3_107_2
    | ⟨3,_⟩ => palette_3_107_3
    | ⟨4,_⟩ => palette_3_107_4
    | ⟨5,_⟩ => palette_3_107_5
    | ⟨6,_⟩ => palette_3_107_6
    | ⟨7,_⟩ => palette_3_107_7
    | ⟨8,_⟩ => palette_3_107_8
    | ⟨9,_⟩ => palette_3_107_9
    | ⟨10,_⟩ => palette_3_107_10
    | ⟨11,_⟩ => palette_3_107_11
    | ⟨12,_⟩ => palette_3_107_12
    | ⟨13,_⟩ => palette_3_107_13
    | ⟨14,_⟩ => palette_3_107_14
    | ⟨15,_⟩ => palette_3_107_15
    | ⟨16,_⟩ => palette_3_107_16
    | ⟨17,_⟩ => palette_3_107_17
    | ⟨18,_⟩ => palette_3_107_18
    | ⟨19,_⟩ => palette_3_107_19
    | ⟨20,_⟩ => palette_3_107_20
    | ⟨21,_⟩ => palette_3_107_21
    | ⟨22,_⟩ => palette_3_107_22
    | ⟨23,_⟩ => palette_3_107_23
    | ⟨24,_⟩ => palette_3_107_24
    | ⟨25,_⟩ => palette_3_107_25
    | ⟨26,_⟩ => palette_3_107_26

private theorem palette_3_111_0 : checkBlock 3 1 2 3 3 0 27 = true := by decide +kernel
private theorem palette_3_111_1 : checkBlock 3 1 2 3 3 27 27 = true := by decide +kernel
private theorem palette_3_111_2 : checkBlock 3 1 2 3 3 54 27 = true := by decide +kernel
private theorem palette_3_111_3 : checkBlock 3 1 2 3 3 81 27 = true := by decide +kernel
private theorem palette_3_111_4 : checkBlock 3 1 2 3 3 108 27 = true := by decide +kernel
private theorem palette_3_111_5 : checkBlock 3 1 2 3 3 135 27 = true := by decide +kernel
private theorem palette_3_111_6 : checkBlock 3 1 2 3 3 162 27 = true := by decide +kernel
private theorem palette_3_111_7 : checkBlock 3 1 2 3 3 189 27 = true := by decide +kernel
private theorem palette_3_111_8 : checkBlock 3 1 2 3 3 216 27 = true := by decide +kernel
private theorem palette_3_111_9 : checkBlock 3 1 2 3 3 243 27 = true := by decide +kernel
private theorem palette_3_111_10 : checkBlock 3 1 2 3 3 270 27 = true := by decide +kernel
private theorem palette_3_111_11 : checkBlock 3 1 2 3 3 297 27 = true := by decide +kernel
private theorem palette_3_111_12 : checkBlock 3 1 2 3 3 324 27 = true := by decide +kernel
private theorem palette_3_111_13 : checkBlock 3 1 2 3 3 351 27 = true := by decide +kernel
private theorem palette_3_111_14 : checkBlock 3 1 2 3 3 378 27 = true := by decide +kernel
private theorem palette_3_111_15 : checkBlock 3 1 2 3 3 405 27 = true := by decide +kernel
private theorem palette_3_111_16 : checkBlock 3 1 2 3 3 432 27 = true := by decide +kernel
private theorem palette_3_111_17 : checkBlock 3 1 2 3 3 459 27 = true := by decide +kernel
private theorem palette_3_111_18 : checkBlock 3 1 2 3 3 486 27 = true := by decide +kernel
private theorem palette_3_111_19 : checkBlock 3 1 2 3 3 513 27 = true := by decide +kernel
private theorem palette_3_111_20 : checkBlock 3 1 2 3 3 540 27 = true := by decide +kernel
private theorem palette_3_111_21 : checkBlock 3 1 2 3 3 567 27 = true := by decide +kernel
private theorem palette_3_111_22 : checkBlock 3 1 2 3 3 594 27 = true := by decide +kernel
private theorem palette_3_111_23 : checkBlock 3 1 2 3 3 621 27 = true := by decide +kernel
private theorem palette_3_111_24 : checkBlock 3 1 2 3 3 648 27 = true := by decide +kernel
private theorem palette_3_111_25 : checkBlock 3 1 2 3 3 675 27 = true := by decide +kernel
private theorem palette_3_111_26 : checkBlock 3 1 2 3 3 702 27 = true := by decide +kernel

private theorem palette_3_111 : checkPalette 3 111 = true := by
  change checkBlock 3 1 2 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_111_0
    | ⟨1,_⟩ => palette_3_111_1
    | ⟨2,_⟩ => palette_3_111_2
    | ⟨3,_⟩ => palette_3_111_3
    | ⟨4,_⟩ => palette_3_111_4
    | ⟨5,_⟩ => palette_3_111_5
    | ⟨6,_⟩ => palette_3_111_6
    | ⟨7,_⟩ => palette_3_111_7
    | ⟨8,_⟩ => palette_3_111_8
    | ⟨9,_⟩ => palette_3_111_9
    | ⟨10,_⟩ => palette_3_111_10
    | ⟨11,_⟩ => palette_3_111_11
    | ⟨12,_⟩ => palette_3_111_12
    | ⟨13,_⟩ => palette_3_111_13
    | ⟨14,_⟩ => palette_3_111_14
    | ⟨15,_⟩ => palette_3_111_15
    | ⟨16,_⟩ => palette_3_111_16
    | ⟨17,_⟩ => palette_3_111_17
    | ⟨18,_⟩ => palette_3_111_18
    | ⟨19,_⟩ => palette_3_111_19
    | ⟨20,_⟩ => palette_3_111_20
    | ⟨21,_⟩ => palette_3_111_21
    | ⟨22,_⟩ => palette_3_111_22
    | ⟨23,_⟩ => palette_3_111_23
    | ⟨24,_⟩ => palette_3_111_24
    | ⟨25,_⟩ => palette_3_111_25
    | ⟨26,_⟩ => palette_3_111_26

private theorem palette_3_127_0 : checkBlock 3 1 3 3 3 0 27 = true := by decide +kernel
private theorem palette_3_127_1 : checkBlock 3 1 3 3 3 27 27 = true := by decide +kernel
private theorem palette_3_127_2 : checkBlock 3 1 3 3 3 54 27 = true := by decide +kernel
private theorem palette_3_127_3 : checkBlock 3 1 3 3 3 81 27 = true := by decide +kernel
private theorem palette_3_127_4 : checkBlock 3 1 3 3 3 108 27 = true := by decide +kernel
private theorem palette_3_127_5 : checkBlock 3 1 3 3 3 135 27 = true := by decide +kernel
private theorem palette_3_127_6 : checkBlock 3 1 3 3 3 162 27 = true := by decide +kernel
private theorem palette_3_127_7 : checkBlock 3 1 3 3 3 189 27 = true := by decide +kernel
private theorem palette_3_127_8 : checkBlock 3 1 3 3 3 216 27 = true := by decide +kernel
private theorem palette_3_127_9 : checkBlock 3 1 3 3 3 243 27 = true := by decide +kernel
private theorem palette_3_127_10 : checkBlock 3 1 3 3 3 270 27 = true := by decide +kernel
private theorem palette_3_127_11 : checkBlock 3 1 3 3 3 297 27 = true := by decide +kernel
private theorem palette_3_127_12 : checkBlock 3 1 3 3 3 324 27 = true := by decide +kernel
private theorem palette_3_127_13 : checkBlock 3 1 3 3 3 351 27 = true := by decide +kernel
private theorem palette_3_127_14 : checkBlock 3 1 3 3 3 378 27 = true := by decide +kernel
private theorem palette_3_127_15 : checkBlock 3 1 3 3 3 405 27 = true := by decide +kernel
private theorem palette_3_127_16 : checkBlock 3 1 3 3 3 432 27 = true := by decide +kernel
private theorem palette_3_127_17 : checkBlock 3 1 3 3 3 459 27 = true := by decide +kernel
private theorem palette_3_127_18 : checkBlock 3 1 3 3 3 486 27 = true := by decide +kernel
private theorem palette_3_127_19 : checkBlock 3 1 3 3 3 513 27 = true := by decide +kernel
private theorem palette_3_127_20 : checkBlock 3 1 3 3 3 540 27 = true := by decide +kernel
private theorem palette_3_127_21 : checkBlock 3 1 3 3 3 567 27 = true := by decide +kernel
private theorem palette_3_127_22 : checkBlock 3 1 3 3 3 594 27 = true := by decide +kernel
private theorem palette_3_127_23 : checkBlock 3 1 3 3 3 621 27 = true := by decide +kernel
private theorem palette_3_127_24 : checkBlock 3 1 3 3 3 648 27 = true := by decide +kernel
private theorem palette_3_127_25 : checkBlock 3 1 3 3 3 675 27 = true := by decide +kernel
private theorem palette_3_127_26 : checkBlock 3 1 3 3 3 702 27 = true := by decide +kernel

private theorem palette_3_127 : checkPalette 3 127 = true := by
  change checkBlock 3 1 3 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_127_0
    | ⟨1,_⟩ => palette_3_127_1
    | ⟨2,_⟩ => palette_3_127_2
    | ⟨3,_⟩ => palette_3_127_3
    | ⟨4,_⟩ => palette_3_127_4
    | ⟨5,_⟩ => palette_3_127_5
    | ⟨6,_⟩ => palette_3_127_6
    | ⟨7,_⟩ => palette_3_127_7
    | ⟨8,_⟩ => palette_3_127_8
    | ⟨9,_⟩ => palette_3_127_9
    | ⟨10,_⟩ => palette_3_127_10
    | ⟨11,_⟩ => palette_3_127_11
    | ⟨12,_⟩ => palette_3_127_12
    | ⟨13,_⟩ => palette_3_127_13
    | ⟨14,_⟩ => palette_3_127_14
    | ⟨15,_⟩ => palette_3_127_15
    | ⟨16,_⟩ => palette_3_127_16
    | ⟨17,_⟩ => palette_3_127_17
    | ⟨18,_⟩ => palette_3_127_18
    | ⟨19,_⟩ => palette_3_127_19
    | ⟨20,_⟩ => palette_3_127_20
    | ⟨21,_⟩ => palette_3_127_21
    | ⟨22,_⟩ => palette_3_127_22
    | ⟨23,_⟩ => palette_3_127_23
    | ⟨24,_⟩ => palette_3_127_24
    | ⟨25,_⟩ => palette_3_127_25
    | ⟨26,_⟩ => palette_3_127_26

private theorem palette_3_170_0 : checkBlock 3 2 2 2 2 0 27 = true := by decide +kernel
private theorem palette_3_170_1 : checkBlock 3 2 2 2 2 27 27 = true := by decide +kernel
private theorem palette_3_170_2 : checkBlock 3 2 2 2 2 54 27 = true := by decide +kernel
private theorem palette_3_170_3 : checkBlock 3 2 2 2 2 81 27 = true := by decide +kernel
private theorem palette_3_170_4 : checkBlock 3 2 2 2 2 108 27 = true := by decide +kernel
private theorem palette_3_170_5 : checkBlock 3 2 2 2 2 135 27 = true := by decide +kernel
private theorem palette_3_170_6 : checkBlock 3 2 2 2 2 162 27 = true := by decide +kernel
private theorem palette_3_170_7 : checkBlock 3 2 2 2 2 189 27 = true := by decide +kernel
private theorem palette_3_170_8 : checkBlock 3 2 2 2 2 216 27 = true := by decide +kernel
private theorem palette_3_170_9 : checkBlock 3 2 2 2 2 243 27 = true := by decide +kernel
private theorem palette_3_170_10 : checkBlock 3 2 2 2 2 270 27 = true := by decide +kernel
private theorem palette_3_170_11 : checkBlock 3 2 2 2 2 297 27 = true := by decide +kernel
private theorem palette_3_170_12 : checkBlock 3 2 2 2 2 324 27 = true := by decide +kernel
private theorem palette_3_170_13 : checkBlock 3 2 2 2 2 351 27 = true := by decide +kernel
private theorem palette_3_170_14 : checkBlock 3 2 2 2 2 378 27 = true := by decide +kernel
private theorem palette_3_170_15 : checkBlock 3 2 2 2 2 405 27 = true := by decide +kernel
private theorem palette_3_170_16 : checkBlock 3 2 2 2 2 432 27 = true := by decide +kernel
private theorem palette_3_170_17 : checkBlock 3 2 2 2 2 459 27 = true := by decide +kernel
private theorem palette_3_170_18 : checkBlock 3 2 2 2 2 486 27 = true := by decide +kernel
private theorem palette_3_170_19 : checkBlock 3 2 2 2 2 513 27 = true := by decide +kernel
private theorem palette_3_170_20 : checkBlock 3 2 2 2 2 540 27 = true := by decide +kernel
private theorem palette_3_170_21 : checkBlock 3 2 2 2 2 567 27 = true := by decide +kernel
private theorem palette_3_170_22 : checkBlock 3 2 2 2 2 594 27 = true := by decide +kernel
private theorem palette_3_170_23 : checkBlock 3 2 2 2 2 621 27 = true := by decide +kernel
private theorem palette_3_170_24 : checkBlock 3 2 2 2 2 648 27 = true := by decide +kernel
private theorem palette_3_170_25 : checkBlock 3 2 2 2 2 675 27 = true := by decide +kernel
private theorem palette_3_170_26 : checkBlock 3 2 2 2 2 702 27 = true := by decide +kernel

private theorem palette_3_170 : checkPalette 3 170 = true := by
  change checkBlock 3 2 2 2 2 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_170_0
    | ⟨1,_⟩ => palette_3_170_1
    | ⟨2,_⟩ => palette_3_170_2
    | ⟨3,_⟩ => palette_3_170_3
    | ⟨4,_⟩ => palette_3_170_4
    | ⟨5,_⟩ => palette_3_170_5
    | ⟨6,_⟩ => palette_3_170_6
    | ⟨7,_⟩ => palette_3_170_7
    | ⟨8,_⟩ => palette_3_170_8
    | ⟨9,_⟩ => palette_3_170_9
    | ⟨10,_⟩ => palette_3_170_10
    | ⟨11,_⟩ => palette_3_170_11
    | ⟨12,_⟩ => palette_3_170_12
    | ⟨13,_⟩ => palette_3_170_13
    | ⟨14,_⟩ => palette_3_170_14
    | ⟨15,_⟩ => palette_3_170_15
    | ⟨16,_⟩ => palette_3_170_16
    | ⟨17,_⟩ => palette_3_170_17
    | ⟨18,_⟩ => palette_3_170_18
    | ⟨19,_⟩ => palette_3_170_19
    | ⟨20,_⟩ => palette_3_170_20
    | ⟨21,_⟩ => palette_3_170_21
    | ⟨22,_⟩ => palette_3_170_22
    | ⟨23,_⟩ => palette_3_170_23
    | ⟨24,_⟩ => palette_3_170_24
    | ⟨25,_⟩ => palette_3_170_25
    | ⟨26,_⟩ => palette_3_170_26

private theorem palette_3_171_0 : checkBlock 3 2 2 2 3 0 27 = true := by decide +kernel
private theorem palette_3_171_1 : checkBlock 3 2 2 2 3 27 27 = true := by decide +kernel
private theorem palette_3_171_2 : checkBlock 3 2 2 2 3 54 27 = true := by decide +kernel
private theorem palette_3_171_3 : checkBlock 3 2 2 2 3 81 27 = true := by decide +kernel
private theorem palette_3_171_4 : checkBlock 3 2 2 2 3 108 27 = true := by decide +kernel
private theorem palette_3_171_5 : checkBlock 3 2 2 2 3 135 27 = true := by decide +kernel
private theorem palette_3_171_6 : checkBlock 3 2 2 2 3 162 27 = true := by decide +kernel
private theorem palette_3_171_7 : checkBlock 3 2 2 2 3 189 27 = true := by decide +kernel
private theorem palette_3_171_8 : checkBlock 3 2 2 2 3 216 27 = true := by decide +kernel
private theorem palette_3_171_9 : checkBlock 3 2 2 2 3 243 27 = true := by decide +kernel
private theorem palette_3_171_10 : checkBlock 3 2 2 2 3 270 27 = true := by decide +kernel
private theorem palette_3_171_11 : checkBlock 3 2 2 2 3 297 27 = true := by decide +kernel
private theorem palette_3_171_12 : checkBlock 3 2 2 2 3 324 27 = true := by decide +kernel
private theorem palette_3_171_13 : checkBlock 3 2 2 2 3 351 27 = true := by decide +kernel
private theorem palette_3_171_14 : checkBlock 3 2 2 2 3 378 27 = true := by decide +kernel
private theorem palette_3_171_15 : checkBlock 3 2 2 2 3 405 27 = true := by decide +kernel
private theorem palette_3_171_16 : checkBlock 3 2 2 2 3 432 27 = true := by decide +kernel
private theorem palette_3_171_17 : checkBlock 3 2 2 2 3 459 27 = true := by decide +kernel
private theorem palette_3_171_18 : checkBlock 3 2 2 2 3 486 27 = true := by decide +kernel
private theorem palette_3_171_19 : checkBlock 3 2 2 2 3 513 27 = true := by decide +kernel
private theorem palette_3_171_20 : checkBlock 3 2 2 2 3 540 27 = true := by decide +kernel
private theorem palette_3_171_21 : checkBlock 3 2 2 2 3 567 27 = true := by decide +kernel
private theorem palette_3_171_22 : checkBlock 3 2 2 2 3 594 27 = true := by decide +kernel
private theorem palette_3_171_23 : checkBlock 3 2 2 2 3 621 27 = true := by decide +kernel
private theorem palette_3_171_24 : checkBlock 3 2 2 2 3 648 27 = true := by decide +kernel
private theorem palette_3_171_25 : checkBlock 3 2 2 2 3 675 27 = true := by decide +kernel
private theorem palette_3_171_26 : checkBlock 3 2 2 2 3 702 27 = true := by decide +kernel

private theorem palette_3_171 : checkPalette 3 171 = true := by
  change checkBlock 3 2 2 2 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_171_0
    | ⟨1,_⟩ => palette_3_171_1
    | ⟨2,_⟩ => palette_3_171_2
    | ⟨3,_⟩ => palette_3_171_3
    | ⟨4,_⟩ => palette_3_171_4
    | ⟨5,_⟩ => palette_3_171_5
    | ⟨6,_⟩ => palette_3_171_6
    | ⟨7,_⟩ => palette_3_171_7
    | ⟨8,_⟩ => palette_3_171_8
    | ⟨9,_⟩ => palette_3_171_9
    | ⟨10,_⟩ => palette_3_171_10
    | ⟨11,_⟩ => palette_3_171_11
    | ⟨12,_⟩ => palette_3_171_12
    | ⟨13,_⟩ => palette_3_171_13
    | ⟨14,_⟩ => palette_3_171_14
    | ⟨15,_⟩ => palette_3_171_15
    | ⟨16,_⟩ => palette_3_171_16
    | ⟨17,_⟩ => palette_3_171_17
    | ⟨18,_⟩ => palette_3_171_18
    | ⟨19,_⟩ => palette_3_171_19
    | ⟨20,_⟩ => palette_3_171_20
    | ⟨21,_⟩ => palette_3_171_21
    | ⟨22,_⟩ => palette_3_171_22
    | ⟨23,_⟩ => palette_3_171_23
    | ⟨24,_⟩ => palette_3_171_24
    | ⟨25,_⟩ => palette_3_171_25
    | ⟨26,_⟩ => palette_3_171_26

private theorem palette_3_175_0 : checkBlock 3 2 2 3 3 0 27 = true := by decide +kernel
private theorem palette_3_175_1 : checkBlock 3 2 2 3 3 27 27 = true := by decide +kernel
private theorem palette_3_175_2 : checkBlock 3 2 2 3 3 54 27 = true := by decide +kernel
private theorem palette_3_175_3 : checkBlock 3 2 2 3 3 81 27 = true := by decide +kernel
private theorem palette_3_175_4 : checkBlock 3 2 2 3 3 108 27 = true := by decide +kernel
private theorem palette_3_175_5 : checkBlock 3 2 2 3 3 135 27 = true := by decide +kernel
private theorem palette_3_175_6 : checkBlock 3 2 2 3 3 162 27 = true := by decide +kernel
private theorem palette_3_175_7 : checkBlock 3 2 2 3 3 189 27 = true := by decide +kernel
private theorem palette_3_175_8 : checkBlock 3 2 2 3 3 216 27 = true := by decide +kernel
private theorem palette_3_175_9 : checkBlock 3 2 2 3 3 243 27 = true := by decide +kernel
private theorem palette_3_175_10 : checkBlock 3 2 2 3 3 270 27 = true := by decide +kernel
private theorem palette_3_175_11 : checkBlock 3 2 2 3 3 297 27 = true := by decide +kernel
private theorem palette_3_175_12 : checkBlock 3 2 2 3 3 324 27 = true := by decide +kernel
private theorem palette_3_175_13 : checkBlock 3 2 2 3 3 351 27 = true := by decide +kernel
private theorem palette_3_175_14 : checkBlock 3 2 2 3 3 378 27 = true := by decide +kernel
private theorem palette_3_175_15 : checkBlock 3 2 2 3 3 405 27 = true := by decide +kernel
private theorem palette_3_175_16 : checkBlock 3 2 2 3 3 432 27 = true := by decide +kernel
private theorem palette_3_175_17 : checkBlock 3 2 2 3 3 459 27 = true := by decide +kernel
private theorem palette_3_175_18 : checkBlock 3 2 2 3 3 486 27 = true := by decide +kernel
private theorem palette_3_175_19 : checkBlock 3 2 2 3 3 513 27 = true := by decide +kernel
private theorem palette_3_175_20 : checkBlock 3 2 2 3 3 540 27 = true := by decide +kernel
private theorem palette_3_175_21 : checkBlock 3 2 2 3 3 567 27 = true := by decide +kernel
private theorem palette_3_175_22 : checkBlock 3 2 2 3 3 594 27 = true := by decide +kernel
private theorem palette_3_175_23 : checkBlock 3 2 2 3 3 621 27 = true := by decide +kernel
private theorem palette_3_175_24 : checkBlock 3 2 2 3 3 648 27 = true := by decide +kernel
private theorem palette_3_175_25 : checkBlock 3 2 2 3 3 675 27 = true := by decide +kernel
private theorem palette_3_175_26 : checkBlock 3 2 2 3 3 702 27 = true := by decide +kernel

private theorem palette_3_175 : checkPalette 3 175 = true := by
  change checkBlock 3 2 2 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_175_0
    | ⟨1,_⟩ => palette_3_175_1
    | ⟨2,_⟩ => palette_3_175_2
    | ⟨3,_⟩ => palette_3_175_3
    | ⟨4,_⟩ => palette_3_175_4
    | ⟨5,_⟩ => palette_3_175_5
    | ⟨6,_⟩ => palette_3_175_6
    | ⟨7,_⟩ => palette_3_175_7
    | ⟨8,_⟩ => palette_3_175_8
    | ⟨9,_⟩ => palette_3_175_9
    | ⟨10,_⟩ => palette_3_175_10
    | ⟨11,_⟩ => palette_3_175_11
    | ⟨12,_⟩ => palette_3_175_12
    | ⟨13,_⟩ => palette_3_175_13
    | ⟨14,_⟩ => palette_3_175_14
    | ⟨15,_⟩ => palette_3_175_15
    | ⟨16,_⟩ => palette_3_175_16
    | ⟨17,_⟩ => palette_3_175_17
    | ⟨18,_⟩ => palette_3_175_18
    | ⟨19,_⟩ => palette_3_175_19
    | ⟨20,_⟩ => palette_3_175_20
    | ⟨21,_⟩ => palette_3_175_21
    | ⟨22,_⟩ => palette_3_175_22
    | ⟨23,_⟩ => palette_3_175_23
    | ⟨24,_⟩ => palette_3_175_24
    | ⟨25,_⟩ => palette_3_175_25
    | ⟨26,_⟩ => palette_3_175_26

private theorem palette_3_191_0 : checkBlock 3 2 3 3 3 0 27 = true := by decide +kernel
private theorem palette_3_191_1 : checkBlock 3 2 3 3 3 27 27 = true := by decide +kernel
private theorem palette_3_191_2 : checkBlock 3 2 3 3 3 54 27 = true := by decide +kernel
private theorem palette_3_191_3 : checkBlock 3 2 3 3 3 81 27 = true := by decide +kernel
private theorem palette_3_191_4 : checkBlock 3 2 3 3 3 108 27 = true := by decide +kernel
private theorem palette_3_191_5 : checkBlock 3 2 3 3 3 135 27 = true := by decide +kernel
private theorem palette_3_191_6 : checkBlock 3 2 3 3 3 162 27 = true := by decide +kernel
private theorem palette_3_191_7 : checkBlock 3 2 3 3 3 189 27 = true := by decide +kernel
private theorem palette_3_191_8 : checkBlock 3 2 3 3 3 216 27 = true := by decide +kernel
private theorem palette_3_191_9 : checkBlock 3 2 3 3 3 243 27 = true := by decide +kernel
private theorem palette_3_191_10 : checkBlock 3 2 3 3 3 270 27 = true := by decide +kernel
private theorem palette_3_191_11 : checkBlock 3 2 3 3 3 297 27 = true := by decide +kernel
private theorem palette_3_191_12 : checkBlock 3 2 3 3 3 324 27 = true := by decide +kernel
private theorem palette_3_191_13 : checkBlock 3 2 3 3 3 351 27 = true := by decide +kernel
private theorem palette_3_191_14 : checkBlock 3 2 3 3 3 378 27 = true := by decide +kernel
private theorem palette_3_191_15 : checkBlock 3 2 3 3 3 405 27 = true := by decide +kernel
private theorem palette_3_191_16 : checkBlock 3 2 3 3 3 432 27 = true := by decide +kernel
private theorem palette_3_191_17 : checkBlock 3 2 3 3 3 459 27 = true := by decide +kernel
private theorem palette_3_191_18 : checkBlock 3 2 3 3 3 486 27 = true := by decide +kernel
private theorem palette_3_191_19 : checkBlock 3 2 3 3 3 513 27 = true := by decide +kernel
private theorem palette_3_191_20 : checkBlock 3 2 3 3 3 540 27 = true := by decide +kernel
private theorem palette_3_191_21 : checkBlock 3 2 3 3 3 567 27 = true := by decide +kernel
private theorem palette_3_191_22 : checkBlock 3 2 3 3 3 594 27 = true := by decide +kernel
private theorem palette_3_191_23 : checkBlock 3 2 3 3 3 621 27 = true := by decide +kernel
private theorem palette_3_191_24 : checkBlock 3 2 3 3 3 648 27 = true := by decide +kernel
private theorem palette_3_191_25 : checkBlock 3 2 3 3 3 675 27 = true := by decide +kernel
private theorem palette_3_191_26 : checkBlock 3 2 3 3 3 702 27 = true := by decide +kernel

private theorem palette_3_191 : checkPalette 3 191 = true := by
  change checkBlock 3 2 3 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_191_0
    | ⟨1,_⟩ => palette_3_191_1
    | ⟨2,_⟩ => palette_3_191_2
    | ⟨3,_⟩ => palette_3_191_3
    | ⟨4,_⟩ => palette_3_191_4
    | ⟨5,_⟩ => palette_3_191_5
    | ⟨6,_⟩ => palette_3_191_6
    | ⟨7,_⟩ => palette_3_191_7
    | ⟨8,_⟩ => palette_3_191_8
    | ⟨9,_⟩ => palette_3_191_9
    | ⟨10,_⟩ => palette_3_191_10
    | ⟨11,_⟩ => palette_3_191_11
    | ⟨12,_⟩ => palette_3_191_12
    | ⟨13,_⟩ => palette_3_191_13
    | ⟨14,_⟩ => palette_3_191_14
    | ⟨15,_⟩ => palette_3_191_15
    | ⟨16,_⟩ => palette_3_191_16
    | ⟨17,_⟩ => palette_3_191_17
    | ⟨18,_⟩ => palette_3_191_18
    | ⟨19,_⟩ => palette_3_191_19
    | ⟨20,_⟩ => palette_3_191_20
    | ⟨21,_⟩ => palette_3_191_21
    | ⟨22,_⟩ => palette_3_191_22
    | ⟨23,_⟩ => palette_3_191_23
    | ⟨24,_⟩ => palette_3_191_24
    | ⟨25,_⟩ => palette_3_191_25
    | ⟨26,_⟩ => palette_3_191_26

private theorem palette_3_255_0 : checkBlock 3 3 3 3 3 0 27 = true := by decide +kernel
private theorem palette_3_255_1 : checkBlock 3 3 3 3 3 27 27 = true := by decide +kernel
private theorem palette_3_255_2 : checkBlock 3 3 3 3 3 54 27 = true := by decide +kernel
private theorem palette_3_255_3 : checkBlock 3 3 3 3 3 81 27 = true := by decide +kernel
private theorem palette_3_255_4 : checkBlock 3 3 3 3 3 108 27 = true := by decide +kernel
private theorem palette_3_255_5 : checkBlock 3 3 3 3 3 135 27 = true := by decide +kernel
private theorem palette_3_255_6 : checkBlock 3 3 3 3 3 162 27 = true := by decide +kernel
private theorem palette_3_255_7 : checkBlock 3 3 3 3 3 189 27 = true := by decide +kernel
private theorem palette_3_255_8 : checkBlock 3 3 3 3 3 216 27 = true := by decide +kernel
private theorem palette_3_255_9 : checkBlock 3 3 3 3 3 243 27 = true := by decide +kernel
private theorem palette_3_255_10 : checkBlock 3 3 3 3 3 270 27 = true := by decide +kernel
private theorem palette_3_255_11 : checkBlock 3 3 3 3 3 297 27 = true := by decide +kernel
private theorem palette_3_255_12 : checkBlock 3 3 3 3 3 324 27 = true := by decide +kernel
private theorem palette_3_255_13 : checkBlock 3 3 3 3 3 351 27 = true := by decide +kernel
private theorem palette_3_255_14 : checkBlock 3 3 3 3 3 378 27 = true := by decide +kernel
private theorem palette_3_255_15 : checkBlock 3 3 3 3 3 405 27 = true := by decide +kernel
private theorem palette_3_255_16 : checkBlock 3 3 3 3 3 432 27 = true := by decide +kernel
private theorem palette_3_255_17 : checkBlock 3 3 3 3 3 459 27 = true := by decide +kernel
private theorem palette_3_255_18 : checkBlock 3 3 3 3 3 486 27 = true := by decide +kernel
private theorem palette_3_255_19 : checkBlock 3 3 3 3 3 513 27 = true := by decide +kernel
private theorem palette_3_255_20 : checkBlock 3 3 3 3 3 540 27 = true := by decide +kernel
private theorem palette_3_255_21 : checkBlock 3 3 3 3 3 567 27 = true := by decide +kernel
private theorem palette_3_255_22 : checkBlock 3 3 3 3 3 594 27 = true := by decide +kernel
private theorem palette_3_255_23 : checkBlock 3 3 3 3 3 621 27 = true := by decide +kernel
private theorem palette_3_255_24 : checkBlock 3 3 3 3 3 648 27 = true := by decide +kernel
private theorem palette_3_255_25 : checkBlock 3 3 3 3 3 675 27 = true := by decide +kernel
private theorem palette_3_255_26 : checkBlock 3 3 3 3 3 702 27 = true := by decide +kernel

private theorem palette_3_255 : checkPalette 3 255 = true := by
  change checkBlock 3 3 3 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_3_255_0
    | ⟨1,_⟩ => palette_3_255_1
    | ⟨2,_⟩ => palette_3_255_2
    | ⟨3,_⟩ => palette_3_255_3
    | ⟨4,_⟩ => palette_3_255_4
    | ⟨5,_⟩ => palette_3_255_5
    | ⟨6,_⟩ => palette_3_255_6
    | ⟨7,_⟩ => palette_3_255_7
    | ⟨8,_⟩ => palette_3_255_8
    | ⟨9,_⟩ => palette_3_255_9
    | ⟨10,_⟩ => palette_3_255_10
    | ⟨11,_⟩ => palette_3_255_11
    | ⟨12,_⟩ => palette_3_255_12
    | ⟨13,_⟩ => palette_3_255_13
    | ⟨14,_⟩ => palette_3_255_14
    | ⟨15,_⟩ => palette_3_255_15
    | ⟨16,_⟩ => palette_3_255_16
    | ⟨17,_⟩ => palette_3_255_17
    | ⟨18,_⟩ => palette_3_255_18
    | ⟨19,_⟩ => palette_3_255_19
    | ⟨20,_⟩ => palette_3_255_20
    | ⟨21,_⟩ => palette_3_255_21
    | ⟨22,_⟩ => palette_3_255_22
    | ⟨23,_⟩ => palette_3_255_23
    | ⟨24,_⟩ => palette_3_255_24
    | ⟨25,_⟩ => palette_3_255_25
    | ⟨26,_⟩ => palette_3_255_26

private theorem paletteAll3 : ∀ p : Fin 256, checkPalette 3 p.val = true
  | ⟨0,_⟩ => palette_3_0
  | ⟨1,_⟩ => palette_3_1
  | ⟨2,_⟩ => palette_3_2
  | ⟨3,_⟩ => palette_3_3
  | ⟨4,_⟩ => by decide +kernel
  | ⟨5,_⟩ => palette_3_5
  | ⟨6,_⟩ => palette_3_6
  | ⟨7,_⟩ => palette_3_7
  | ⟨8,_⟩ => by decide +kernel
  | ⟨9,_⟩ => by decide +kernel
  | ⟨10,_⟩ => palette_3_10
  | ⟨11,_⟩ => palette_3_11
  | ⟨12,_⟩ => by decide +kernel
  | ⟨13,_⟩ => by decide +kernel
  | ⟨14,_⟩ => by decide +kernel
  | ⟨15,_⟩ => palette_3_15
  | ⟨16,_⟩ => by decide +kernel
  | ⟨17,_⟩ => by decide +kernel
  | ⟨18,_⟩ => by decide +kernel
  | ⟨19,_⟩ => by decide +kernel
  | ⟨20,_⟩ => by decide +kernel
  | ⟨21,_⟩ => palette_3_21
  | ⟨22,_⟩ => palette_3_22
  | ⟨23,_⟩ => palette_3_23
  | ⟨24,_⟩ => by decide +kernel
  | ⟨25,_⟩ => by decide +kernel
  | ⟨26,_⟩ => palette_3_26
  | ⟨27,_⟩ => palette_3_27
  | ⟨28,_⟩ => by decide +kernel
  | ⟨29,_⟩ => by decide +kernel
  | ⟨30,_⟩ => by decide +kernel
  | ⟨31,_⟩ => palette_3_31
  | ⟨32,_⟩ => by decide +kernel
  | ⟨33,_⟩ => by decide +kernel
  | ⟨34,_⟩ => by decide +kernel
  | ⟨35,_⟩ => by decide +kernel
  | ⟨36,_⟩ => by decide +kernel
  | ⟨37,_⟩ => by decide +kernel
  | ⟨38,_⟩ => by decide +kernel
  | ⟨39,_⟩ => by decide +kernel
  | ⟨40,_⟩ => by decide +kernel
  | ⟨41,_⟩ => by decide +kernel
  | ⟨42,_⟩ => palette_3_42
  | ⟨43,_⟩ => palette_3_43
  | ⟨44,_⟩ => by decide +kernel
  | ⟨45,_⟩ => by decide +kernel
  | ⟨46,_⟩ => by decide +kernel
  | ⟨47,_⟩ => palette_3_47
  | ⟨48,_⟩ => by decide +kernel
  | ⟨49,_⟩ => by decide +kernel
  | ⟨50,_⟩ => by decide +kernel
  | ⟨51,_⟩ => by decide +kernel
  | ⟨52,_⟩ => by decide +kernel
  | ⟨53,_⟩ => by decide +kernel
  | ⟨54,_⟩ => by decide +kernel
  | ⟨55,_⟩ => by decide +kernel
  | ⟨56,_⟩ => by decide +kernel
  | ⟨57,_⟩ => by decide +kernel
  | ⟨58,_⟩ => by decide +kernel
  | ⟨59,_⟩ => by decide +kernel
  | ⟨60,_⟩ => by decide +kernel
  | ⟨61,_⟩ => by decide +kernel
  | ⟨62,_⟩ => by decide +kernel
  | ⟨63,_⟩ => palette_3_63
  | ⟨64,_⟩ => by decide +kernel
  | ⟨65,_⟩ => by decide +kernel
  | ⟨66,_⟩ => by decide +kernel
  | ⟨67,_⟩ => by decide +kernel
  | ⟨68,_⟩ => by decide +kernel
  | ⟨69,_⟩ => by decide +kernel
  | ⟨70,_⟩ => by decide +kernel
  | ⟨71,_⟩ => by decide +kernel
  | ⟨72,_⟩ => by decide +kernel
  | ⟨73,_⟩ => by decide +kernel
  | ⟨74,_⟩ => by decide +kernel
  | ⟨75,_⟩ => by decide +kernel
  | ⟨76,_⟩ => by decide +kernel
  | ⟨77,_⟩ => by decide +kernel
  | ⟨78,_⟩ => by decide +kernel
  | ⟨79,_⟩ => by decide +kernel
  | ⟨80,_⟩ => by decide +kernel
  | ⟨81,_⟩ => by decide +kernel
  | ⟨82,_⟩ => by decide +kernel
  | ⟨83,_⟩ => by decide +kernel
  | ⟨84,_⟩ => by decide +kernel
  | ⟨85,_⟩ => by decide +kernel
  | ⟨86,_⟩ => palette_3_86
  | ⟨87,_⟩ => palette_3_87
  | ⟨88,_⟩ => by decide +kernel
  | ⟨89,_⟩ => by decide +kernel
  | ⟨90,_⟩ => palette_3_90
  | ⟨91,_⟩ => palette_3_91
  | ⟨92,_⟩ => by decide +kernel
  | ⟨93,_⟩ => by decide +kernel
  | ⟨94,_⟩ => by decide +kernel
  | ⟨95,_⟩ => palette_3_95
  | ⟨96,_⟩ => by decide +kernel
  | ⟨97,_⟩ => by decide +kernel
  | ⟨98,_⟩ => by decide +kernel
  | ⟨99,_⟩ => by decide +kernel
  | ⟨100,_⟩ => by decide +kernel
  | ⟨101,_⟩ => by decide +kernel
  | ⟨102,_⟩ => by decide +kernel
  | ⟨103,_⟩ => by decide +kernel
  | ⟨104,_⟩ => by decide +kernel
  | ⟨105,_⟩ => by decide +kernel
  | ⟨106,_⟩ => palette_3_106
  | ⟨107,_⟩ => palette_3_107
  | ⟨108,_⟩ => by decide +kernel
  | ⟨109,_⟩ => by decide +kernel
  | ⟨110,_⟩ => by decide +kernel
  | ⟨111,_⟩ => palette_3_111
  | ⟨112,_⟩ => by decide +kernel
  | ⟨113,_⟩ => by decide +kernel
  | ⟨114,_⟩ => by decide +kernel
  | ⟨115,_⟩ => by decide +kernel
  | ⟨116,_⟩ => by decide +kernel
  | ⟨117,_⟩ => by decide +kernel
  | ⟨118,_⟩ => by decide +kernel
  | ⟨119,_⟩ => by decide +kernel
  | ⟨120,_⟩ => by decide +kernel
  | ⟨121,_⟩ => by decide +kernel
  | ⟨122,_⟩ => by decide +kernel
  | ⟨123,_⟩ => by decide +kernel
  | ⟨124,_⟩ => by decide +kernel
  | ⟨125,_⟩ => by decide +kernel
  | ⟨126,_⟩ => by decide +kernel
  | ⟨127,_⟩ => palette_3_127
  | ⟨128,_⟩ => by decide +kernel
  | ⟨129,_⟩ => by decide +kernel
  | ⟨130,_⟩ => by decide +kernel
  | ⟨131,_⟩ => by decide +kernel
  | ⟨132,_⟩ => by decide +kernel
  | ⟨133,_⟩ => by decide +kernel
  | ⟨134,_⟩ => by decide +kernel
  | ⟨135,_⟩ => by decide +kernel
  | ⟨136,_⟩ => by decide +kernel
  | ⟨137,_⟩ => by decide +kernel
  | ⟨138,_⟩ => by decide +kernel
  | ⟨139,_⟩ => by decide +kernel
  | ⟨140,_⟩ => by decide +kernel
  | ⟨141,_⟩ => by decide +kernel
  | ⟨142,_⟩ => by decide +kernel
  | ⟨143,_⟩ => by decide +kernel
  | ⟨144,_⟩ => by decide +kernel
  | ⟨145,_⟩ => by decide +kernel
  | ⟨146,_⟩ => by decide +kernel
  | ⟨147,_⟩ => by decide +kernel
  | ⟨148,_⟩ => by decide +kernel
  | ⟨149,_⟩ => by decide +kernel
  | ⟨150,_⟩ => by decide +kernel
  | ⟨151,_⟩ => by decide +kernel
  | ⟨152,_⟩ => by decide +kernel
  | ⟨153,_⟩ => by decide +kernel
  | ⟨154,_⟩ => by decide +kernel
  | ⟨155,_⟩ => by decide +kernel
  | ⟨156,_⟩ => by decide +kernel
  | ⟨157,_⟩ => by decide +kernel
  | ⟨158,_⟩ => by decide +kernel
  | ⟨159,_⟩ => by decide +kernel
  | ⟨160,_⟩ => by decide +kernel
  | ⟨161,_⟩ => by decide +kernel
  | ⟨162,_⟩ => by decide +kernel
  | ⟨163,_⟩ => by decide +kernel
  | ⟨164,_⟩ => by decide +kernel
  | ⟨165,_⟩ => by decide +kernel
  | ⟨166,_⟩ => by decide +kernel
  | ⟨167,_⟩ => by decide +kernel
  | ⟨168,_⟩ => by decide +kernel
  | ⟨169,_⟩ => by decide +kernel
  | ⟨170,_⟩ => palette_3_170
  | ⟨171,_⟩ => palette_3_171
  | ⟨172,_⟩ => by decide +kernel
  | ⟨173,_⟩ => by decide +kernel
  | ⟨174,_⟩ => by decide +kernel
  | ⟨175,_⟩ => palette_3_175
  | ⟨176,_⟩ => by decide +kernel
  | ⟨177,_⟩ => by decide +kernel
  | ⟨178,_⟩ => by decide +kernel
  | ⟨179,_⟩ => by decide +kernel
  | ⟨180,_⟩ => by decide +kernel
  | ⟨181,_⟩ => by decide +kernel
  | ⟨182,_⟩ => by decide +kernel
  | ⟨183,_⟩ => by decide +kernel
  | ⟨184,_⟩ => by decide +kernel
  | ⟨185,_⟩ => by decide +kernel
  | ⟨186,_⟩ => by decide +kernel
  | ⟨187,_⟩ => by decide +kernel
  | ⟨188,_⟩ => by decide +kernel
  | ⟨189,_⟩ => by decide +kernel
  | ⟨190,_⟩ => by decide +kernel
  | ⟨191,_⟩ => palette_3_191
  | ⟨192,_⟩ => by decide +kernel
  | ⟨193,_⟩ => by decide +kernel
  | ⟨194,_⟩ => by decide +kernel
  | ⟨195,_⟩ => by decide +kernel
  | ⟨196,_⟩ => by decide +kernel
  | ⟨197,_⟩ => by decide +kernel
  | ⟨198,_⟩ => by decide +kernel
  | ⟨199,_⟩ => by decide +kernel
  | ⟨200,_⟩ => by decide +kernel
  | ⟨201,_⟩ => by decide +kernel
  | ⟨202,_⟩ => by decide +kernel
  | ⟨203,_⟩ => by decide +kernel
  | ⟨204,_⟩ => by decide +kernel
  | ⟨205,_⟩ => by decide +kernel
  | ⟨206,_⟩ => by decide +kernel
  | ⟨207,_⟩ => by decide +kernel
  | ⟨208,_⟩ => by decide +kernel
  | ⟨209,_⟩ => by decide +kernel
  | ⟨210,_⟩ => by decide +kernel
  | ⟨211,_⟩ => by decide +kernel
  | ⟨212,_⟩ => by decide +kernel
  | ⟨213,_⟩ => by decide +kernel
  | ⟨214,_⟩ => by decide +kernel
  | ⟨215,_⟩ => by decide +kernel
  | ⟨216,_⟩ => by decide +kernel
  | ⟨217,_⟩ => by decide +kernel
  | ⟨218,_⟩ => by decide +kernel
  | ⟨219,_⟩ => by decide +kernel
  | ⟨220,_⟩ => by decide +kernel
  | ⟨221,_⟩ => by decide +kernel
  | ⟨222,_⟩ => by decide +kernel
  | ⟨223,_⟩ => by decide +kernel
  | ⟨224,_⟩ => by decide +kernel
  | ⟨225,_⟩ => by decide +kernel
  | ⟨226,_⟩ => by decide +kernel
  | ⟨227,_⟩ => by decide +kernel
  | ⟨228,_⟩ => by decide +kernel
  | ⟨229,_⟩ => by decide +kernel
  | ⟨230,_⟩ => by decide +kernel
  | ⟨231,_⟩ => by decide +kernel
  | ⟨232,_⟩ => by decide +kernel
  | ⟨233,_⟩ => by decide +kernel
  | ⟨234,_⟩ => by decide +kernel
  | ⟨235,_⟩ => by decide +kernel
  | ⟨236,_⟩ => by decide +kernel
  | ⟨237,_⟩ => by decide +kernel
  | ⟨238,_⟩ => by decide +kernel
  | ⟨239,_⟩ => by decide +kernel
  | ⟨240,_⟩ => by decide +kernel
  | ⟨241,_⟩ => by decide +kernel
  | ⟨242,_⟩ => by decide +kernel
  | ⟨243,_⟩ => by decide +kernel
  | ⟨244,_⟩ => by decide +kernel
  | ⟨245,_⟩ => by decide +kernel
  | ⟨246,_⟩ => by decide +kernel
  | ⟨247,_⟩ => by decide +kernel
  | ⟨248,_⟩ => by decide +kernel
  | ⟨249,_⟩ => by decide +kernel
  | ⟨250,_⟩ => by decide +kernel
  | ⟨251,_⟩ => by decide +kernel
  | ⟨252,_⟩ => by decide +kernel
  | ⟨253,_⟩ => by decide +kernel
  | ⟨254,_⟩ => by decide +kernel
  | ⟨255,_⟩ => palette_3_255

theorem pass_3 (b : Fin 16) : checkPaletteBlock 3 b.val = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.mem_range.mp hi
  exact paletteAll3 ⟨16*b.val+i,by omega⟩

end CH.CompromiseEleven.Flags
