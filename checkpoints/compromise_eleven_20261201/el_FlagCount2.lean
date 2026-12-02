import checkpoints.compromise_eleven_20261201.el_FlagLocal

namespace CH.CompromiseEleven.Flags

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem palette_2_0_0 : checkBlock 2 0 0 0 0 0 27 = true := by decide +kernel
private theorem palette_2_0_1 : checkBlock 2 0 0 0 0 27 27 = true := by decide +kernel
private theorem palette_2_0_2 : checkBlock 2 0 0 0 0 54 27 = true := by decide +kernel
private theorem palette_2_0_3 : checkBlock 2 0 0 0 0 81 27 = true := by decide +kernel
private theorem palette_2_0_4 : checkBlock 2 0 0 0 0 108 27 = true := by decide +kernel
private theorem palette_2_0_5 : checkBlock 2 0 0 0 0 135 27 = true := by decide +kernel
private theorem palette_2_0_6 : checkBlock 2 0 0 0 0 162 27 = true := by decide +kernel
private theorem palette_2_0_7 : checkBlock 2 0 0 0 0 189 27 = true := by decide +kernel
private theorem palette_2_0_8 : checkBlock 2 0 0 0 0 216 27 = true := by decide +kernel
private theorem palette_2_0_9 : checkBlock 2 0 0 0 0 243 27 = true := by decide +kernel
private theorem palette_2_0_10 : checkBlock 2 0 0 0 0 270 27 = true := by decide +kernel
private theorem palette_2_0_11 : checkBlock 2 0 0 0 0 297 27 = true := by decide +kernel
private theorem palette_2_0_12 : checkBlock 2 0 0 0 0 324 27 = true := by decide +kernel
private theorem palette_2_0_13 : checkBlock 2 0 0 0 0 351 27 = true := by decide +kernel
private theorem palette_2_0_14 : checkBlock 2 0 0 0 0 378 27 = true := by decide +kernel
private theorem palette_2_0_15 : checkBlock 2 0 0 0 0 405 27 = true := by decide +kernel
private theorem palette_2_0_16 : checkBlock 2 0 0 0 0 432 27 = true := by decide +kernel
private theorem palette_2_0_17 : checkBlock 2 0 0 0 0 459 27 = true := by decide +kernel
private theorem palette_2_0_18 : checkBlock 2 0 0 0 0 486 27 = true := by decide +kernel
private theorem palette_2_0_19 : checkBlock 2 0 0 0 0 513 27 = true := by decide +kernel
private theorem palette_2_0_20 : checkBlock 2 0 0 0 0 540 27 = true := by decide +kernel
private theorem palette_2_0_21 : checkBlock 2 0 0 0 0 567 27 = true := by decide +kernel
private theorem palette_2_0_22 : checkBlock 2 0 0 0 0 594 27 = true := by decide +kernel
private theorem palette_2_0_23 : checkBlock 2 0 0 0 0 621 27 = true := by decide +kernel
private theorem palette_2_0_24 : checkBlock 2 0 0 0 0 648 27 = true := by decide +kernel
private theorem palette_2_0_25 : checkBlock 2 0 0 0 0 675 27 = true := by decide +kernel
private theorem palette_2_0_26 : checkBlock 2 0 0 0 0 702 27 = true := by decide +kernel

private theorem palette_2_0 : checkPalette 2 0 = true := by
  change checkBlock 2 0 0 0 0 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_0_0
    | ⟨1,_⟩ => palette_2_0_1
    | ⟨2,_⟩ => palette_2_0_2
    | ⟨3,_⟩ => palette_2_0_3
    | ⟨4,_⟩ => palette_2_0_4
    | ⟨5,_⟩ => palette_2_0_5
    | ⟨6,_⟩ => palette_2_0_6
    | ⟨7,_⟩ => palette_2_0_7
    | ⟨8,_⟩ => palette_2_0_8
    | ⟨9,_⟩ => palette_2_0_9
    | ⟨10,_⟩ => palette_2_0_10
    | ⟨11,_⟩ => palette_2_0_11
    | ⟨12,_⟩ => palette_2_0_12
    | ⟨13,_⟩ => palette_2_0_13
    | ⟨14,_⟩ => palette_2_0_14
    | ⟨15,_⟩ => palette_2_0_15
    | ⟨16,_⟩ => palette_2_0_16
    | ⟨17,_⟩ => palette_2_0_17
    | ⟨18,_⟩ => palette_2_0_18
    | ⟨19,_⟩ => palette_2_0_19
    | ⟨20,_⟩ => palette_2_0_20
    | ⟨21,_⟩ => palette_2_0_21
    | ⟨22,_⟩ => palette_2_0_22
    | ⟨23,_⟩ => palette_2_0_23
    | ⟨24,_⟩ => palette_2_0_24
    | ⟨25,_⟩ => palette_2_0_25
    | ⟨26,_⟩ => palette_2_0_26

private theorem palette_2_1_0 : checkBlock 2 0 0 0 1 0 27 = true := by decide +kernel
private theorem palette_2_1_1 : checkBlock 2 0 0 0 1 27 27 = true := by decide +kernel
private theorem palette_2_1_2 : checkBlock 2 0 0 0 1 54 27 = true := by decide +kernel
private theorem palette_2_1_3 : checkBlock 2 0 0 0 1 81 27 = true := by decide +kernel
private theorem palette_2_1_4 : checkBlock 2 0 0 0 1 108 27 = true := by decide +kernel
private theorem palette_2_1_5 : checkBlock 2 0 0 0 1 135 27 = true := by decide +kernel
private theorem palette_2_1_6 : checkBlock 2 0 0 0 1 162 27 = true := by decide +kernel
private theorem palette_2_1_7 : checkBlock 2 0 0 0 1 189 27 = true := by decide +kernel
private theorem palette_2_1_8 : checkBlock 2 0 0 0 1 216 27 = true := by decide +kernel
private theorem palette_2_1_9 : checkBlock 2 0 0 0 1 243 27 = true := by decide +kernel
private theorem palette_2_1_10 : checkBlock 2 0 0 0 1 270 27 = true := by decide +kernel
private theorem palette_2_1_11 : checkBlock 2 0 0 0 1 297 27 = true := by decide +kernel
private theorem palette_2_1_12 : checkBlock 2 0 0 0 1 324 27 = true := by decide +kernel
private theorem palette_2_1_13 : checkBlock 2 0 0 0 1 351 27 = true := by decide +kernel
private theorem palette_2_1_14 : checkBlock 2 0 0 0 1 378 27 = true := by decide +kernel
private theorem palette_2_1_15 : checkBlock 2 0 0 0 1 405 27 = true := by decide +kernel
private theorem palette_2_1_16 : checkBlock 2 0 0 0 1 432 27 = true := by decide +kernel
private theorem palette_2_1_17 : checkBlock 2 0 0 0 1 459 27 = true := by decide +kernel
private theorem palette_2_1_18 : checkBlock 2 0 0 0 1 486 27 = true := by decide +kernel
private theorem palette_2_1_19 : checkBlock 2 0 0 0 1 513 27 = true := by decide +kernel
private theorem palette_2_1_20 : checkBlock 2 0 0 0 1 540 27 = true := by decide +kernel
private theorem palette_2_1_21 : checkBlock 2 0 0 0 1 567 27 = true := by decide +kernel
private theorem palette_2_1_22 : checkBlock 2 0 0 0 1 594 27 = true := by decide +kernel
private theorem palette_2_1_23 : checkBlock 2 0 0 0 1 621 27 = true := by decide +kernel
private theorem palette_2_1_24 : checkBlock 2 0 0 0 1 648 27 = true := by decide +kernel
private theorem palette_2_1_25 : checkBlock 2 0 0 0 1 675 27 = true := by decide +kernel
private theorem palette_2_1_26 : checkBlock 2 0 0 0 1 702 27 = true := by decide +kernel

private theorem palette_2_1 : checkPalette 2 1 = true := by
  change checkBlock 2 0 0 0 1 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_1_0
    | ⟨1,_⟩ => palette_2_1_1
    | ⟨2,_⟩ => palette_2_1_2
    | ⟨3,_⟩ => palette_2_1_3
    | ⟨4,_⟩ => palette_2_1_4
    | ⟨5,_⟩ => palette_2_1_5
    | ⟨6,_⟩ => palette_2_1_6
    | ⟨7,_⟩ => palette_2_1_7
    | ⟨8,_⟩ => palette_2_1_8
    | ⟨9,_⟩ => palette_2_1_9
    | ⟨10,_⟩ => palette_2_1_10
    | ⟨11,_⟩ => palette_2_1_11
    | ⟨12,_⟩ => palette_2_1_12
    | ⟨13,_⟩ => palette_2_1_13
    | ⟨14,_⟩ => palette_2_1_14
    | ⟨15,_⟩ => palette_2_1_15
    | ⟨16,_⟩ => palette_2_1_16
    | ⟨17,_⟩ => palette_2_1_17
    | ⟨18,_⟩ => palette_2_1_18
    | ⟨19,_⟩ => palette_2_1_19
    | ⟨20,_⟩ => palette_2_1_20
    | ⟨21,_⟩ => palette_2_1_21
    | ⟨22,_⟩ => palette_2_1_22
    | ⟨23,_⟩ => palette_2_1_23
    | ⟨24,_⟩ => palette_2_1_24
    | ⟨25,_⟩ => palette_2_1_25
    | ⟨26,_⟩ => palette_2_1_26

private theorem palette_2_2_0 : checkBlock 2 0 0 0 2 0 27 = true := by decide +kernel
private theorem palette_2_2_1 : checkBlock 2 0 0 0 2 27 27 = true := by decide +kernel
private theorem palette_2_2_2 : checkBlock 2 0 0 0 2 54 27 = true := by decide +kernel
private theorem palette_2_2_3 : checkBlock 2 0 0 0 2 81 27 = true := by decide +kernel
private theorem palette_2_2_4 : checkBlock 2 0 0 0 2 108 27 = true := by decide +kernel
private theorem palette_2_2_5 : checkBlock 2 0 0 0 2 135 27 = true := by decide +kernel
private theorem palette_2_2_6 : checkBlock 2 0 0 0 2 162 27 = true := by decide +kernel
private theorem palette_2_2_7 : checkBlock 2 0 0 0 2 189 27 = true := by decide +kernel
private theorem palette_2_2_8 : checkBlock 2 0 0 0 2 216 27 = true := by decide +kernel
private theorem palette_2_2_9 : checkBlock 2 0 0 0 2 243 27 = true := by decide +kernel
private theorem palette_2_2_10 : checkBlock 2 0 0 0 2 270 27 = true := by decide +kernel
private theorem palette_2_2_11 : checkBlock 2 0 0 0 2 297 27 = true := by decide +kernel
private theorem palette_2_2_12 : checkBlock 2 0 0 0 2 324 27 = true := by decide +kernel
private theorem palette_2_2_13 : checkBlock 2 0 0 0 2 351 27 = true := by decide +kernel
private theorem palette_2_2_14 : checkBlock 2 0 0 0 2 378 27 = true := by decide +kernel
private theorem palette_2_2_15 : checkBlock 2 0 0 0 2 405 27 = true := by decide +kernel
private theorem palette_2_2_16 : checkBlock 2 0 0 0 2 432 27 = true := by decide +kernel
private theorem palette_2_2_17 : checkBlock 2 0 0 0 2 459 27 = true := by decide +kernel
private theorem palette_2_2_18 : checkBlock 2 0 0 0 2 486 27 = true := by decide +kernel
private theorem palette_2_2_19 : checkBlock 2 0 0 0 2 513 27 = true := by decide +kernel
private theorem palette_2_2_20 : checkBlock 2 0 0 0 2 540 27 = true := by decide +kernel
private theorem palette_2_2_21 : checkBlock 2 0 0 0 2 567 27 = true := by decide +kernel
private theorem palette_2_2_22 : checkBlock 2 0 0 0 2 594 27 = true := by decide +kernel
private theorem palette_2_2_23 : checkBlock 2 0 0 0 2 621 27 = true := by decide +kernel
private theorem palette_2_2_24 : checkBlock 2 0 0 0 2 648 27 = true := by decide +kernel
private theorem palette_2_2_25 : checkBlock 2 0 0 0 2 675 27 = true := by decide +kernel
private theorem palette_2_2_26 : checkBlock 2 0 0 0 2 702 27 = true := by decide +kernel

private theorem palette_2_2 : checkPalette 2 2 = true := by
  change checkBlock 2 0 0 0 2 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_2_0
    | ⟨1,_⟩ => palette_2_2_1
    | ⟨2,_⟩ => palette_2_2_2
    | ⟨3,_⟩ => palette_2_2_3
    | ⟨4,_⟩ => palette_2_2_4
    | ⟨5,_⟩ => palette_2_2_5
    | ⟨6,_⟩ => palette_2_2_6
    | ⟨7,_⟩ => palette_2_2_7
    | ⟨8,_⟩ => palette_2_2_8
    | ⟨9,_⟩ => palette_2_2_9
    | ⟨10,_⟩ => palette_2_2_10
    | ⟨11,_⟩ => palette_2_2_11
    | ⟨12,_⟩ => palette_2_2_12
    | ⟨13,_⟩ => palette_2_2_13
    | ⟨14,_⟩ => palette_2_2_14
    | ⟨15,_⟩ => palette_2_2_15
    | ⟨16,_⟩ => palette_2_2_16
    | ⟨17,_⟩ => palette_2_2_17
    | ⟨18,_⟩ => palette_2_2_18
    | ⟨19,_⟩ => palette_2_2_19
    | ⟨20,_⟩ => palette_2_2_20
    | ⟨21,_⟩ => palette_2_2_21
    | ⟨22,_⟩ => palette_2_2_22
    | ⟨23,_⟩ => palette_2_2_23
    | ⟨24,_⟩ => palette_2_2_24
    | ⟨25,_⟩ => palette_2_2_25
    | ⟨26,_⟩ => palette_2_2_26

private theorem palette_2_3_0 : checkBlock 2 0 0 0 3 0 27 = true := by decide +kernel
private theorem palette_2_3_1 : checkBlock 2 0 0 0 3 27 27 = true := by decide +kernel
private theorem palette_2_3_2 : checkBlock 2 0 0 0 3 54 27 = true := by decide +kernel
private theorem palette_2_3_3 : checkBlock 2 0 0 0 3 81 27 = true := by decide +kernel
private theorem palette_2_3_4 : checkBlock 2 0 0 0 3 108 27 = true := by decide +kernel
private theorem palette_2_3_5 : checkBlock 2 0 0 0 3 135 27 = true := by decide +kernel
private theorem palette_2_3_6 : checkBlock 2 0 0 0 3 162 27 = true := by decide +kernel
private theorem palette_2_3_7 : checkBlock 2 0 0 0 3 189 27 = true := by decide +kernel
private theorem palette_2_3_8 : checkBlock 2 0 0 0 3 216 27 = true := by decide +kernel
private theorem palette_2_3_9 : checkBlock 2 0 0 0 3 243 27 = true := by decide +kernel
private theorem palette_2_3_10 : checkBlock 2 0 0 0 3 270 27 = true := by decide +kernel
private theorem palette_2_3_11 : checkBlock 2 0 0 0 3 297 27 = true := by decide +kernel
private theorem palette_2_3_12 : checkBlock 2 0 0 0 3 324 27 = true := by decide +kernel
private theorem palette_2_3_13 : checkBlock 2 0 0 0 3 351 27 = true := by decide +kernel
private theorem palette_2_3_14 : checkBlock 2 0 0 0 3 378 27 = true := by decide +kernel
private theorem palette_2_3_15 : checkBlock 2 0 0 0 3 405 27 = true := by decide +kernel
private theorem palette_2_3_16 : checkBlock 2 0 0 0 3 432 27 = true := by decide +kernel
private theorem palette_2_3_17 : checkBlock 2 0 0 0 3 459 27 = true := by decide +kernel
private theorem palette_2_3_18 : checkBlock 2 0 0 0 3 486 27 = true := by decide +kernel
private theorem palette_2_3_19 : checkBlock 2 0 0 0 3 513 27 = true := by decide +kernel
private theorem palette_2_3_20 : checkBlock 2 0 0 0 3 540 27 = true := by decide +kernel
private theorem palette_2_3_21 : checkBlock 2 0 0 0 3 567 27 = true := by decide +kernel
private theorem palette_2_3_22 : checkBlock 2 0 0 0 3 594 27 = true := by decide +kernel
private theorem palette_2_3_23 : checkBlock 2 0 0 0 3 621 27 = true := by decide +kernel
private theorem palette_2_3_24 : checkBlock 2 0 0 0 3 648 27 = true := by decide +kernel
private theorem palette_2_3_25 : checkBlock 2 0 0 0 3 675 27 = true := by decide +kernel
private theorem palette_2_3_26 : checkBlock 2 0 0 0 3 702 27 = true := by decide +kernel

private theorem palette_2_3 : checkPalette 2 3 = true := by
  change checkBlock 2 0 0 0 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_3_0
    | ⟨1,_⟩ => palette_2_3_1
    | ⟨2,_⟩ => palette_2_3_2
    | ⟨3,_⟩ => palette_2_3_3
    | ⟨4,_⟩ => palette_2_3_4
    | ⟨5,_⟩ => palette_2_3_5
    | ⟨6,_⟩ => palette_2_3_6
    | ⟨7,_⟩ => palette_2_3_7
    | ⟨8,_⟩ => palette_2_3_8
    | ⟨9,_⟩ => palette_2_3_9
    | ⟨10,_⟩ => palette_2_3_10
    | ⟨11,_⟩ => palette_2_3_11
    | ⟨12,_⟩ => palette_2_3_12
    | ⟨13,_⟩ => palette_2_3_13
    | ⟨14,_⟩ => palette_2_3_14
    | ⟨15,_⟩ => palette_2_3_15
    | ⟨16,_⟩ => palette_2_3_16
    | ⟨17,_⟩ => palette_2_3_17
    | ⟨18,_⟩ => palette_2_3_18
    | ⟨19,_⟩ => palette_2_3_19
    | ⟨20,_⟩ => palette_2_3_20
    | ⟨21,_⟩ => palette_2_3_21
    | ⟨22,_⟩ => palette_2_3_22
    | ⟨23,_⟩ => palette_2_3_23
    | ⟨24,_⟩ => palette_2_3_24
    | ⟨25,_⟩ => palette_2_3_25
    | ⟨26,_⟩ => palette_2_3_26

private theorem palette_2_5_0 : checkBlock 2 0 0 1 1 0 27 = true := by decide +kernel
private theorem palette_2_5_1 : checkBlock 2 0 0 1 1 27 27 = true := by decide +kernel
private theorem palette_2_5_2 : checkBlock 2 0 0 1 1 54 27 = true := by decide +kernel
private theorem palette_2_5_3 : checkBlock 2 0 0 1 1 81 27 = true := by decide +kernel
private theorem palette_2_5_4 : checkBlock 2 0 0 1 1 108 27 = true := by decide +kernel
private theorem palette_2_5_5 : checkBlock 2 0 0 1 1 135 27 = true := by decide +kernel
private theorem palette_2_5_6 : checkBlock 2 0 0 1 1 162 27 = true := by decide +kernel
private theorem palette_2_5_7 : checkBlock 2 0 0 1 1 189 27 = true := by decide +kernel
private theorem palette_2_5_8 : checkBlock 2 0 0 1 1 216 27 = true := by decide +kernel
private theorem palette_2_5_9 : checkBlock 2 0 0 1 1 243 27 = true := by decide +kernel
private theorem palette_2_5_10 : checkBlock 2 0 0 1 1 270 27 = true := by decide +kernel
private theorem palette_2_5_11 : checkBlock 2 0 0 1 1 297 27 = true := by decide +kernel
private theorem palette_2_5_12 : checkBlock 2 0 0 1 1 324 27 = true := by decide +kernel
private theorem palette_2_5_13 : checkBlock 2 0 0 1 1 351 27 = true := by decide +kernel
private theorem palette_2_5_14 : checkBlock 2 0 0 1 1 378 27 = true := by decide +kernel
private theorem palette_2_5_15 : checkBlock 2 0 0 1 1 405 27 = true := by decide +kernel
private theorem palette_2_5_16 : checkBlock 2 0 0 1 1 432 27 = true := by decide +kernel
private theorem palette_2_5_17 : checkBlock 2 0 0 1 1 459 27 = true := by decide +kernel
private theorem palette_2_5_18 : checkBlock 2 0 0 1 1 486 27 = true := by decide +kernel
private theorem palette_2_5_19 : checkBlock 2 0 0 1 1 513 27 = true := by decide +kernel
private theorem palette_2_5_20 : checkBlock 2 0 0 1 1 540 27 = true := by decide +kernel
private theorem palette_2_5_21 : checkBlock 2 0 0 1 1 567 27 = true := by decide +kernel
private theorem palette_2_5_22 : checkBlock 2 0 0 1 1 594 27 = true := by decide +kernel
private theorem palette_2_5_23 : checkBlock 2 0 0 1 1 621 27 = true := by decide +kernel
private theorem palette_2_5_24 : checkBlock 2 0 0 1 1 648 27 = true := by decide +kernel
private theorem palette_2_5_25 : checkBlock 2 0 0 1 1 675 27 = true := by decide +kernel
private theorem palette_2_5_26 : checkBlock 2 0 0 1 1 702 27 = true := by decide +kernel

private theorem palette_2_5 : checkPalette 2 5 = true := by
  change checkBlock 2 0 0 1 1 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_5_0
    | ⟨1,_⟩ => palette_2_5_1
    | ⟨2,_⟩ => palette_2_5_2
    | ⟨3,_⟩ => palette_2_5_3
    | ⟨4,_⟩ => palette_2_5_4
    | ⟨5,_⟩ => palette_2_5_5
    | ⟨6,_⟩ => palette_2_5_6
    | ⟨7,_⟩ => palette_2_5_7
    | ⟨8,_⟩ => palette_2_5_8
    | ⟨9,_⟩ => palette_2_5_9
    | ⟨10,_⟩ => palette_2_5_10
    | ⟨11,_⟩ => palette_2_5_11
    | ⟨12,_⟩ => palette_2_5_12
    | ⟨13,_⟩ => palette_2_5_13
    | ⟨14,_⟩ => palette_2_5_14
    | ⟨15,_⟩ => palette_2_5_15
    | ⟨16,_⟩ => palette_2_5_16
    | ⟨17,_⟩ => palette_2_5_17
    | ⟨18,_⟩ => palette_2_5_18
    | ⟨19,_⟩ => palette_2_5_19
    | ⟨20,_⟩ => palette_2_5_20
    | ⟨21,_⟩ => palette_2_5_21
    | ⟨22,_⟩ => palette_2_5_22
    | ⟨23,_⟩ => palette_2_5_23
    | ⟨24,_⟩ => palette_2_5_24
    | ⟨25,_⟩ => palette_2_5_25
    | ⟨26,_⟩ => palette_2_5_26

private theorem palette_2_6_0 : checkBlock 2 0 0 1 2 0 27 = true := by decide +kernel
private theorem palette_2_6_1 : checkBlock 2 0 0 1 2 27 27 = true := by decide +kernel
private theorem palette_2_6_2 : checkBlock 2 0 0 1 2 54 27 = true := by decide +kernel
private theorem palette_2_6_3 : checkBlock 2 0 0 1 2 81 27 = true := by decide +kernel
private theorem palette_2_6_4 : checkBlock 2 0 0 1 2 108 27 = true := by decide +kernel
private theorem palette_2_6_5 : checkBlock 2 0 0 1 2 135 27 = true := by decide +kernel
private theorem palette_2_6_6 : checkBlock 2 0 0 1 2 162 27 = true := by decide +kernel
private theorem palette_2_6_7 : checkBlock 2 0 0 1 2 189 27 = true := by decide +kernel
private theorem palette_2_6_8 : checkBlock 2 0 0 1 2 216 27 = true := by decide +kernel
private theorem palette_2_6_9 : checkBlock 2 0 0 1 2 243 27 = true := by decide +kernel
private theorem palette_2_6_10 : checkBlock 2 0 0 1 2 270 27 = true := by decide +kernel
private theorem palette_2_6_11 : checkBlock 2 0 0 1 2 297 27 = true := by decide +kernel
private theorem palette_2_6_12 : checkBlock 2 0 0 1 2 324 27 = true := by decide +kernel
private theorem palette_2_6_13 : checkBlock 2 0 0 1 2 351 27 = true := by decide +kernel
private theorem palette_2_6_14 : checkBlock 2 0 0 1 2 378 27 = true := by decide +kernel
private theorem palette_2_6_15 : checkBlock 2 0 0 1 2 405 27 = true := by decide +kernel
private theorem palette_2_6_16 : checkBlock 2 0 0 1 2 432 27 = true := by decide +kernel
private theorem palette_2_6_17 : checkBlock 2 0 0 1 2 459 27 = true := by decide +kernel
private theorem palette_2_6_18 : checkBlock 2 0 0 1 2 486 27 = true := by decide +kernel
private theorem palette_2_6_19 : checkBlock 2 0 0 1 2 513 27 = true := by decide +kernel
private theorem palette_2_6_20 : checkBlock 2 0 0 1 2 540 27 = true := by decide +kernel
private theorem palette_2_6_21 : checkBlock 2 0 0 1 2 567 27 = true := by decide +kernel
private theorem palette_2_6_22 : checkBlock 2 0 0 1 2 594 27 = true := by decide +kernel
private theorem palette_2_6_23 : checkBlock 2 0 0 1 2 621 27 = true := by decide +kernel
private theorem palette_2_6_24 : checkBlock 2 0 0 1 2 648 27 = true := by decide +kernel
private theorem palette_2_6_25 : checkBlock 2 0 0 1 2 675 27 = true := by decide +kernel
private theorem palette_2_6_26 : checkBlock 2 0 0 1 2 702 27 = true := by decide +kernel

private theorem palette_2_6 : checkPalette 2 6 = true := by
  change checkBlock 2 0 0 1 2 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_6_0
    | ⟨1,_⟩ => palette_2_6_1
    | ⟨2,_⟩ => palette_2_6_2
    | ⟨3,_⟩ => palette_2_6_3
    | ⟨4,_⟩ => palette_2_6_4
    | ⟨5,_⟩ => palette_2_6_5
    | ⟨6,_⟩ => palette_2_6_6
    | ⟨7,_⟩ => palette_2_6_7
    | ⟨8,_⟩ => palette_2_6_8
    | ⟨9,_⟩ => palette_2_6_9
    | ⟨10,_⟩ => palette_2_6_10
    | ⟨11,_⟩ => palette_2_6_11
    | ⟨12,_⟩ => palette_2_6_12
    | ⟨13,_⟩ => palette_2_6_13
    | ⟨14,_⟩ => palette_2_6_14
    | ⟨15,_⟩ => palette_2_6_15
    | ⟨16,_⟩ => palette_2_6_16
    | ⟨17,_⟩ => palette_2_6_17
    | ⟨18,_⟩ => palette_2_6_18
    | ⟨19,_⟩ => palette_2_6_19
    | ⟨20,_⟩ => palette_2_6_20
    | ⟨21,_⟩ => palette_2_6_21
    | ⟨22,_⟩ => palette_2_6_22
    | ⟨23,_⟩ => palette_2_6_23
    | ⟨24,_⟩ => palette_2_6_24
    | ⟨25,_⟩ => palette_2_6_25
    | ⟨26,_⟩ => palette_2_6_26

private theorem palette_2_7_0 : checkBlock 2 0 0 1 3 0 27 = true := by decide +kernel
private theorem palette_2_7_1 : checkBlock 2 0 0 1 3 27 27 = true := by decide +kernel
private theorem palette_2_7_2 : checkBlock 2 0 0 1 3 54 27 = true := by decide +kernel
private theorem palette_2_7_3 : checkBlock 2 0 0 1 3 81 27 = true := by decide +kernel
private theorem palette_2_7_4 : checkBlock 2 0 0 1 3 108 27 = true := by decide +kernel
private theorem palette_2_7_5 : checkBlock 2 0 0 1 3 135 27 = true := by decide +kernel
private theorem palette_2_7_6 : checkBlock 2 0 0 1 3 162 27 = true := by decide +kernel
private theorem palette_2_7_7 : checkBlock 2 0 0 1 3 189 27 = true := by decide +kernel
private theorem palette_2_7_8 : checkBlock 2 0 0 1 3 216 27 = true := by decide +kernel
private theorem palette_2_7_9 : checkBlock 2 0 0 1 3 243 27 = true := by decide +kernel
private theorem palette_2_7_10 : checkBlock 2 0 0 1 3 270 27 = true := by decide +kernel
private theorem palette_2_7_11 : checkBlock 2 0 0 1 3 297 27 = true := by decide +kernel
private theorem palette_2_7_12 : checkBlock 2 0 0 1 3 324 27 = true := by decide +kernel
private theorem palette_2_7_13 : checkBlock 2 0 0 1 3 351 27 = true := by decide +kernel
private theorem palette_2_7_14 : checkBlock 2 0 0 1 3 378 27 = true := by decide +kernel
private theorem palette_2_7_15 : checkBlock 2 0 0 1 3 405 27 = true := by decide +kernel
private theorem palette_2_7_16 : checkBlock 2 0 0 1 3 432 27 = true := by decide +kernel
private theorem palette_2_7_17 : checkBlock 2 0 0 1 3 459 27 = true := by decide +kernel
private theorem palette_2_7_18 : checkBlock 2 0 0 1 3 486 27 = true := by decide +kernel
private theorem palette_2_7_19 : checkBlock 2 0 0 1 3 513 27 = true := by decide +kernel
private theorem palette_2_7_20 : checkBlock 2 0 0 1 3 540 27 = true := by decide +kernel
private theorem palette_2_7_21 : checkBlock 2 0 0 1 3 567 27 = true := by decide +kernel
private theorem palette_2_7_22 : checkBlock 2 0 0 1 3 594 27 = true := by decide +kernel
private theorem palette_2_7_23 : checkBlock 2 0 0 1 3 621 27 = true := by decide +kernel
private theorem palette_2_7_24 : checkBlock 2 0 0 1 3 648 27 = true := by decide +kernel
private theorem palette_2_7_25 : checkBlock 2 0 0 1 3 675 27 = true := by decide +kernel
private theorem palette_2_7_26 : checkBlock 2 0 0 1 3 702 27 = true := by decide +kernel

private theorem palette_2_7 : checkPalette 2 7 = true := by
  change checkBlock 2 0 0 1 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_7_0
    | ⟨1,_⟩ => palette_2_7_1
    | ⟨2,_⟩ => palette_2_7_2
    | ⟨3,_⟩ => palette_2_7_3
    | ⟨4,_⟩ => palette_2_7_4
    | ⟨5,_⟩ => palette_2_7_5
    | ⟨6,_⟩ => palette_2_7_6
    | ⟨7,_⟩ => palette_2_7_7
    | ⟨8,_⟩ => palette_2_7_8
    | ⟨9,_⟩ => palette_2_7_9
    | ⟨10,_⟩ => palette_2_7_10
    | ⟨11,_⟩ => palette_2_7_11
    | ⟨12,_⟩ => palette_2_7_12
    | ⟨13,_⟩ => palette_2_7_13
    | ⟨14,_⟩ => palette_2_7_14
    | ⟨15,_⟩ => palette_2_7_15
    | ⟨16,_⟩ => palette_2_7_16
    | ⟨17,_⟩ => palette_2_7_17
    | ⟨18,_⟩ => palette_2_7_18
    | ⟨19,_⟩ => palette_2_7_19
    | ⟨20,_⟩ => palette_2_7_20
    | ⟨21,_⟩ => palette_2_7_21
    | ⟨22,_⟩ => palette_2_7_22
    | ⟨23,_⟩ => palette_2_7_23
    | ⟨24,_⟩ => palette_2_7_24
    | ⟨25,_⟩ => palette_2_7_25
    | ⟨26,_⟩ => palette_2_7_26

private theorem palette_2_10_0 : checkBlock 2 0 0 2 2 0 27 = true := by decide +kernel
private theorem palette_2_10_1 : checkBlock 2 0 0 2 2 27 27 = true := by decide +kernel
private theorem palette_2_10_2 : checkBlock 2 0 0 2 2 54 27 = true := by decide +kernel
private theorem palette_2_10_3 : checkBlock 2 0 0 2 2 81 27 = true := by decide +kernel
private theorem palette_2_10_4 : checkBlock 2 0 0 2 2 108 27 = true := by decide +kernel
private theorem palette_2_10_5 : checkBlock 2 0 0 2 2 135 27 = true := by decide +kernel
private theorem palette_2_10_6 : checkBlock 2 0 0 2 2 162 27 = true := by decide +kernel
private theorem palette_2_10_7 : checkBlock 2 0 0 2 2 189 27 = true := by decide +kernel
private theorem palette_2_10_8 : checkBlock 2 0 0 2 2 216 27 = true := by decide +kernel
private theorem palette_2_10_9 : checkBlock 2 0 0 2 2 243 27 = true := by decide +kernel
private theorem palette_2_10_10 : checkBlock 2 0 0 2 2 270 27 = true := by decide +kernel
private theorem palette_2_10_11 : checkBlock 2 0 0 2 2 297 27 = true := by decide +kernel
private theorem palette_2_10_12 : checkBlock 2 0 0 2 2 324 27 = true := by decide +kernel
private theorem palette_2_10_13 : checkBlock 2 0 0 2 2 351 27 = true := by decide +kernel
private theorem palette_2_10_14 : checkBlock 2 0 0 2 2 378 27 = true := by decide +kernel
private theorem palette_2_10_15 : checkBlock 2 0 0 2 2 405 27 = true := by decide +kernel
private theorem palette_2_10_16 : checkBlock 2 0 0 2 2 432 27 = true := by decide +kernel
private theorem palette_2_10_17 : checkBlock 2 0 0 2 2 459 27 = true := by decide +kernel
private theorem palette_2_10_18 : checkBlock 2 0 0 2 2 486 27 = true := by decide +kernel
private theorem palette_2_10_19 : checkBlock 2 0 0 2 2 513 27 = true := by decide +kernel
private theorem palette_2_10_20 : checkBlock 2 0 0 2 2 540 27 = true := by decide +kernel
private theorem palette_2_10_21 : checkBlock 2 0 0 2 2 567 27 = true := by decide +kernel
private theorem palette_2_10_22 : checkBlock 2 0 0 2 2 594 27 = true := by decide +kernel
private theorem palette_2_10_23 : checkBlock 2 0 0 2 2 621 27 = true := by decide +kernel
private theorem palette_2_10_24 : checkBlock 2 0 0 2 2 648 27 = true := by decide +kernel
private theorem palette_2_10_25 : checkBlock 2 0 0 2 2 675 27 = true := by decide +kernel
private theorem palette_2_10_26 : checkBlock 2 0 0 2 2 702 27 = true := by decide +kernel

private theorem palette_2_10 : checkPalette 2 10 = true := by
  change checkBlock 2 0 0 2 2 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_10_0
    | ⟨1,_⟩ => palette_2_10_1
    | ⟨2,_⟩ => palette_2_10_2
    | ⟨3,_⟩ => palette_2_10_3
    | ⟨4,_⟩ => palette_2_10_4
    | ⟨5,_⟩ => palette_2_10_5
    | ⟨6,_⟩ => palette_2_10_6
    | ⟨7,_⟩ => palette_2_10_7
    | ⟨8,_⟩ => palette_2_10_8
    | ⟨9,_⟩ => palette_2_10_9
    | ⟨10,_⟩ => palette_2_10_10
    | ⟨11,_⟩ => palette_2_10_11
    | ⟨12,_⟩ => palette_2_10_12
    | ⟨13,_⟩ => palette_2_10_13
    | ⟨14,_⟩ => palette_2_10_14
    | ⟨15,_⟩ => palette_2_10_15
    | ⟨16,_⟩ => palette_2_10_16
    | ⟨17,_⟩ => palette_2_10_17
    | ⟨18,_⟩ => palette_2_10_18
    | ⟨19,_⟩ => palette_2_10_19
    | ⟨20,_⟩ => palette_2_10_20
    | ⟨21,_⟩ => palette_2_10_21
    | ⟨22,_⟩ => palette_2_10_22
    | ⟨23,_⟩ => palette_2_10_23
    | ⟨24,_⟩ => palette_2_10_24
    | ⟨25,_⟩ => palette_2_10_25
    | ⟨26,_⟩ => palette_2_10_26

private theorem palette_2_11_0 : checkBlock 2 0 0 2 3 0 27 = true := by decide +kernel
private theorem palette_2_11_1 : checkBlock 2 0 0 2 3 27 27 = true := by decide +kernel
private theorem palette_2_11_2 : checkBlock 2 0 0 2 3 54 27 = true := by decide +kernel
private theorem palette_2_11_3 : checkBlock 2 0 0 2 3 81 27 = true := by decide +kernel
private theorem palette_2_11_4 : checkBlock 2 0 0 2 3 108 27 = true := by decide +kernel
private theorem palette_2_11_5 : checkBlock 2 0 0 2 3 135 27 = true := by decide +kernel
private theorem palette_2_11_6 : checkBlock 2 0 0 2 3 162 27 = true := by decide +kernel
private theorem palette_2_11_7 : checkBlock 2 0 0 2 3 189 27 = true := by decide +kernel
private theorem palette_2_11_8 : checkBlock 2 0 0 2 3 216 27 = true := by decide +kernel
private theorem palette_2_11_9 : checkBlock 2 0 0 2 3 243 27 = true := by decide +kernel
private theorem palette_2_11_10 : checkBlock 2 0 0 2 3 270 27 = true := by decide +kernel
private theorem palette_2_11_11 : checkBlock 2 0 0 2 3 297 27 = true := by decide +kernel
private theorem palette_2_11_12 : checkBlock 2 0 0 2 3 324 27 = true := by decide +kernel
private theorem palette_2_11_13 : checkBlock 2 0 0 2 3 351 27 = true := by decide +kernel
private theorem palette_2_11_14 : checkBlock 2 0 0 2 3 378 27 = true := by decide +kernel
private theorem palette_2_11_15 : checkBlock 2 0 0 2 3 405 27 = true := by decide +kernel
private theorem palette_2_11_16 : checkBlock 2 0 0 2 3 432 27 = true := by decide +kernel
private theorem palette_2_11_17 : checkBlock 2 0 0 2 3 459 27 = true := by decide +kernel
private theorem palette_2_11_18 : checkBlock 2 0 0 2 3 486 27 = true := by decide +kernel
private theorem palette_2_11_19 : checkBlock 2 0 0 2 3 513 27 = true := by decide +kernel
private theorem palette_2_11_20 : checkBlock 2 0 0 2 3 540 27 = true := by decide +kernel
private theorem palette_2_11_21 : checkBlock 2 0 0 2 3 567 27 = true := by decide +kernel
private theorem palette_2_11_22 : checkBlock 2 0 0 2 3 594 27 = true := by decide +kernel
private theorem palette_2_11_23 : checkBlock 2 0 0 2 3 621 27 = true := by decide +kernel
private theorem palette_2_11_24 : checkBlock 2 0 0 2 3 648 27 = true := by decide +kernel
private theorem palette_2_11_25 : checkBlock 2 0 0 2 3 675 27 = true := by decide +kernel
private theorem palette_2_11_26 : checkBlock 2 0 0 2 3 702 27 = true := by decide +kernel

private theorem palette_2_11 : checkPalette 2 11 = true := by
  change checkBlock 2 0 0 2 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_11_0
    | ⟨1,_⟩ => palette_2_11_1
    | ⟨2,_⟩ => palette_2_11_2
    | ⟨3,_⟩ => palette_2_11_3
    | ⟨4,_⟩ => palette_2_11_4
    | ⟨5,_⟩ => palette_2_11_5
    | ⟨6,_⟩ => palette_2_11_6
    | ⟨7,_⟩ => palette_2_11_7
    | ⟨8,_⟩ => palette_2_11_8
    | ⟨9,_⟩ => palette_2_11_9
    | ⟨10,_⟩ => palette_2_11_10
    | ⟨11,_⟩ => palette_2_11_11
    | ⟨12,_⟩ => palette_2_11_12
    | ⟨13,_⟩ => palette_2_11_13
    | ⟨14,_⟩ => palette_2_11_14
    | ⟨15,_⟩ => palette_2_11_15
    | ⟨16,_⟩ => palette_2_11_16
    | ⟨17,_⟩ => palette_2_11_17
    | ⟨18,_⟩ => palette_2_11_18
    | ⟨19,_⟩ => palette_2_11_19
    | ⟨20,_⟩ => palette_2_11_20
    | ⟨21,_⟩ => palette_2_11_21
    | ⟨22,_⟩ => palette_2_11_22
    | ⟨23,_⟩ => palette_2_11_23
    | ⟨24,_⟩ => palette_2_11_24
    | ⟨25,_⟩ => palette_2_11_25
    | ⟨26,_⟩ => palette_2_11_26

private theorem palette_2_15_0 : checkBlock 2 0 0 3 3 0 27 = true := by decide +kernel
private theorem palette_2_15_1 : checkBlock 2 0 0 3 3 27 27 = true := by decide +kernel
private theorem palette_2_15_2 : checkBlock 2 0 0 3 3 54 27 = true := by decide +kernel
private theorem palette_2_15_3 : checkBlock 2 0 0 3 3 81 27 = true := by decide +kernel
private theorem palette_2_15_4 : checkBlock 2 0 0 3 3 108 27 = true := by decide +kernel
private theorem palette_2_15_5 : checkBlock 2 0 0 3 3 135 27 = true := by decide +kernel
private theorem palette_2_15_6 : checkBlock 2 0 0 3 3 162 27 = true := by decide +kernel
private theorem palette_2_15_7 : checkBlock 2 0 0 3 3 189 27 = true := by decide +kernel
private theorem palette_2_15_8 : checkBlock 2 0 0 3 3 216 27 = true := by decide +kernel
private theorem palette_2_15_9 : checkBlock 2 0 0 3 3 243 27 = true := by decide +kernel
private theorem palette_2_15_10 : checkBlock 2 0 0 3 3 270 27 = true := by decide +kernel
private theorem palette_2_15_11 : checkBlock 2 0 0 3 3 297 27 = true := by decide +kernel
private theorem palette_2_15_12 : checkBlock 2 0 0 3 3 324 27 = true := by decide +kernel
private theorem palette_2_15_13 : checkBlock 2 0 0 3 3 351 27 = true := by decide +kernel
private theorem palette_2_15_14 : checkBlock 2 0 0 3 3 378 27 = true := by decide +kernel
private theorem palette_2_15_15 : checkBlock 2 0 0 3 3 405 27 = true := by decide +kernel
private theorem palette_2_15_16 : checkBlock 2 0 0 3 3 432 27 = true := by decide +kernel
private theorem palette_2_15_17 : checkBlock 2 0 0 3 3 459 27 = true := by decide +kernel
private theorem palette_2_15_18 : checkBlock 2 0 0 3 3 486 27 = true := by decide +kernel
private theorem palette_2_15_19 : checkBlock 2 0 0 3 3 513 27 = true := by decide +kernel
private theorem palette_2_15_20 : checkBlock 2 0 0 3 3 540 27 = true := by decide +kernel
private theorem palette_2_15_21 : checkBlock 2 0 0 3 3 567 27 = true := by decide +kernel
private theorem palette_2_15_22 : checkBlock 2 0 0 3 3 594 27 = true := by decide +kernel
private theorem palette_2_15_23 : checkBlock 2 0 0 3 3 621 27 = true := by decide +kernel
private theorem palette_2_15_24 : checkBlock 2 0 0 3 3 648 27 = true := by decide +kernel
private theorem palette_2_15_25 : checkBlock 2 0 0 3 3 675 27 = true := by decide +kernel
private theorem palette_2_15_26 : checkBlock 2 0 0 3 3 702 27 = true := by decide +kernel

private theorem palette_2_15 : checkPalette 2 15 = true := by
  change checkBlock 2 0 0 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_15_0
    | ⟨1,_⟩ => palette_2_15_1
    | ⟨2,_⟩ => palette_2_15_2
    | ⟨3,_⟩ => palette_2_15_3
    | ⟨4,_⟩ => palette_2_15_4
    | ⟨5,_⟩ => palette_2_15_5
    | ⟨6,_⟩ => palette_2_15_6
    | ⟨7,_⟩ => palette_2_15_7
    | ⟨8,_⟩ => palette_2_15_8
    | ⟨9,_⟩ => palette_2_15_9
    | ⟨10,_⟩ => palette_2_15_10
    | ⟨11,_⟩ => palette_2_15_11
    | ⟨12,_⟩ => palette_2_15_12
    | ⟨13,_⟩ => palette_2_15_13
    | ⟨14,_⟩ => palette_2_15_14
    | ⟨15,_⟩ => palette_2_15_15
    | ⟨16,_⟩ => palette_2_15_16
    | ⟨17,_⟩ => palette_2_15_17
    | ⟨18,_⟩ => palette_2_15_18
    | ⟨19,_⟩ => palette_2_15_19
    | ⟨20,_⟩ => palette_2_15_20
    | ⟨21,_⟩ => palette_2_15_21
    | ⟨22,_⟩ => palette_2_15_22
    | ⟨23,_⟩ => palette_2_15_23
    | ⟨24,_⟩ => palette_2_15_24
    | ⟨25,_⟩ => palette_2_15_25
    | ⟨26,_⟩ => palette_2_15_26

private theorem palette_2_22_0 : checkBlock 2 0 1 1 2 0 27 = true := by decide +kernel
private theorem palette_2_22_1 : checkBlock 2 0 1 1 2 27 27 = true := by decide +kernel
private theorem palette_2_22_2 : checkBlock 2 0 1 1 2 54 27 = true := by decide +kernel
private theorem palette_2_22_3 : checkBlock 2 0 1 1 2 81 27 = true := by decide +kernel
private theorem palette_2_22_4 : checkBlock 2 0 1 1 2 108 27 = true := by decide +kernel
private theorem palette_2_22_5 : checkBlock 2 0 1 1 2 135 27 = true := by decide +kernel
private theorem palette_2_22_6 : checkBlock 2 0 1 1 2 162 27 = true := by decide +kernel
private theorem palette_2_22_7 : checkBlock 2 0 1 1 2 189 27 = true := by decide +kernel
private theorem palette_2_22_8 : checkBlock 2 0 1 1 2 216 27 = true := by decide +kernel
private theorem palette_2_22_9 : checkBlock 2 0 1 1 2 243 27 = true := by decide +kernel
private theorem palette_2_22_10 : checkBlock 2 0 1 1 2 270 27 = true := by decide +kernel
private theorem palette_2_22_11 : checkBlock 2 0 1 1 2 297 27 = true := by decide +kernel
private theorem palette_2_22_12 : checkBlock 2 0 1 1 2 324 27 = true := by decide +kernel
private theorem palette_2_22_13 : checkBlock 2 0 1 1 2 351 27 = true := by decide +kernel
private theorem palette_2_22_14 : checkBlock 2 0 1 1 2 378 27 = true := by decide +kernel
private theorem palette_2_22_15 : checkBlock 2 0 1 1 2 405 27 = true := by decide +kernel
private theorem palette_2_22_16 : checkBlock 2 0 1 1 2 432 27 = true := by decide +kernel
private theorem palette_2_22_17 : checkBlock 2 0 1 1 2 459 27 = true := by decide +kernel
private theorem palette_2_22_18 : checkBlock 2 0 1 1 2 486 27 = true := by decide +kernel
private theorem palette_2_22_19 : checkBlock 2 0 1 1 2 513 27 = true := by decide +kernel
private theorem palette_2_22_20 : checkBlock 2 0 1 1 2 540 27 = true := by decide +kernel
private theorem palette_2_22_21 : checkBlock 2 0 1 1 2 567 27 = true := by decide +kernel
private theorem palette_2_22_22 : checkBlock 2 0 1 1 2 594 27 = true := by decide +kernel
private theorem palette_2_22_23 : checkBlock 2 0 1 1 2 621 27 = true := by decide +kernel
private theorem palette_2_22_24 : checkBlock 2 0 1 1 2 648 27 = true := by decide +kernel
private theorem palette_2_22_25 : checkBlock 2 0 1 1 2 675 27 = true := by decide +kernel
private theorem palette_2_22_26 : checkBlock 2 0 1 1 2 702 27 = true := by decide +kernel

private theorem palette_2_22 : checkPalette 2 22 = true := by
  change checkBlock 2 0 1 1 2 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_22_0
    | ⟨1,_⟩ => palette_2_22_1
    | ⟨2,_⟩ => palette_2_22_2
    | ⟨3,_⟩ => palette_2_22_3
    | ⟨4,_⟩ => palette_2_22_4
    | ⟨5,_⟩ => palette_2_22_5
    | ⟨6,_⟩ => palette_2_22_6
    | ⟨7,_⟩ => palette_2_22_7
    | ⟨8,_⟩ => palette_2_22_8
    | ⟨9,_⟩ => palette_2_22_9
    | ⟨10,_⟩ => palette_2_22_10
    | ⟨11,_⟩ => palette_2_22_11
    | ⟨12,_⟩ => palette_2_22_12
    | ⟨13,_⟩ => palette_2_22_13
    | ⟨14,_⟩ => palette_2_22_14
    | ⟨15,_⟩ => palette_2_22_15
    | ⟨16,_⟩ => palette_2_22_16
    | ⟨17,_⟩ => palette_2_22_17
    | ⟨18,_⟩ => palette_2_22_18
    | ⟨19,_⟩ => palette_2_22_19
    | ⟨20,_⟩ => palette_2_22_20
    | ⟨21,_⟩ => palette_2_22_21
    | ⟨22,_⟩ => palette_2_22_22
    | ⟨23,_⟩ => palette_2_22_23
    | ⟨24,_⟩ => palette_2_22_24
    | ⟨25,_⟩ => palette_2_22_25
    | ⟨26,_⟩ => palette_2_22_26

private theorem palette_2_23_0 : checkBlock 2 0 1 1 3 0 27 = true := by decide +kernel
private theorem palette_2_23_1 : checkBlock 2 0 1 1 3 27 27 = true := by decide +kernel
private theorem palette_2_23_2 : checkBlock 2 0 1 1 3 54 27 = true := by decide +kernel
private theorem palette_2_23_3 : checkBlock 2 0 1 1 3 81 27 = true := by decide +kernel
private theorem palette_2_23_4 : checkBlock 2 0 1 1 3 108 27 = true := by decide +kernel
private theorem palette_2_23_5 : checkBlock 2 0 1 1 3 135 27 = true := by decide +kernel
private theorem palette_2_23_6 : checkBlock 2 0 1 1 3 162 27 = true := by decide +kernel
private theorem palette_2_23_7 : checkBlock 2 0 1 1 3 189 27 = true := by decide +kernel
private theorem palette_2_23_8 : checkBlock 2 0 1 1 3 216 27 = true := by decide +kernel
private theorem palette_2_23_9 : checkBlock 2 0 1 1 3 243 27 = true := by decide +kernel
private theorem palette_2_23_10 : checkBlock 2 0 1 1 3 270 27 = true := by decide +kernel
private theorem palette_2_23_11 : checkBlock 2 0 1 1 3 297 27 = true := by decide +kernel
private theorem palette_2_23_12 : checkBlock 2 0 1 1 3 324 27 = true := by decide +kernel
private theorem palette_2_23_13 : checkBlock 2 0 1 1 3 351 27 = true := by decide +kernel
private theorem palette_2_23_14 : checkBlock 2 0 1 1 3 378 27 = true := by decide +kernel
private theorem palette_2_23_15 : checkBlock 2 0 1 1 3 405 27 = true := by decide +kernel
private theorem palette_2_23_16 : checkBlock 2 0 1 1 3 432 27 = true := by decide +kernel
private theorem palette_2_23_17 : checkBlock 2 0 1 1 3 459 27 = true := by decide +kernel
private theorem palette_2_23_18 : checkBlock 2 0 1 1 3 486 27 = true := by decide +kernel
private theorem palette_2_23_19 : checkBlock 2 0 1 1 3 513 27 = true := by decide +kernel
private theorem palette_2_23_20 : checkBlock 2 0 1 1 3 540 27 = true := by decide +kernel
private theorem palette_2_23_21 : checkBlock 2 0 1 1 3 567 27 = true := by decide +kernel
private theorem palette_2_23_22 : checkBlock 2 0 1 1 3 594 27 = true := by decide +kernel
private theorem palette_2_23_23 : checkBlock 2 0 1 1 3 621 27 = true := by decide +kernel
private theorem palette_2_23_24 : checkBlock 2 0 1 1 3 648 27 = true := by decide +kernel
private theorem palette_2_23_25 : checkBlock 2 0 1 1 3 675 27 = true := by decide +kernel
private theorem palette_2_23_26 : checkBlock 2 0 1 1 3 702 27 = true := by decide +kernel

private theorem palette_2_23 : checkPalette 2 23 = true := by
  change checkBlock 2 0 1 1 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_23_0
    | ⟨1,_⟩ => palette_2_23_1
    | ⟨2,_⟩ => palette_2_23_2
    | ⟨3,_⟩ => palette_2_23_3
    | ⟨4,_⟩ => palette_2_23_4
    | ⟨5,_⟩ => palette_2_23_5
    | ⟨6,_⟩ => palette_2_23_6
    | ⟨7,_⟩ => palette_2_23_7
    | ⟨8,_⟩ => palette_2_23_8
    | ⟨9,_⟩ => palette_2_23_9
    | ⟨10,_⟩ => palette_2_23_10
    | ⟨11,_⟩ => palette_2_23_11
    | ⟨12,_⟩ => palette_2_23_12
    | ⟨13,_⟩ => palette_2_23_13
    | ⟨14,_⟩ => palette_2_23_14
    | ⟨15,_⟩ => palette_2_23_15
    | ⟨16,_⟩ => palette_2_23_16
    | ⟨17,_⟩ => palette_2_23_17
    | ⟨18,_⟩ => palette_2_23_18
    | ⟨19,_⟩ => palette_2_23_19
    | ⟨20,_⟩ => palette_2_23_20
    | ⟨21,_⟩ => palette_2_23_21
    | ⟨22,_⟩ => palette_2_23_22
    | ⟨23,_⟩ => palette_2_23_23
    | ⟨24,_⟩ => palette_2_23_24
    | ⟨25,_⟩ => palette_2_23_25
    | ⟨26,_⟩ => palette_2_23_26

private theorem palette_2_26_0 : checkBlock 2 0 1 2 2 0 27 = true := by decide +kernel
private theorem palette_2_26_1 : checkBlock 2 0 1 2 2 27 27 = true := by decide +kernel
private theorem palette_2_26_2 : checkBlock 2 0 1 2 2 54 27 = true := by decide +kernel
private theorem palette_2_26_3 : checkBlock 2 0 1 2 2 81 27 = true := by decide +kernel
private theorem palette_2_26_4 : checkBlock 2 0 1 2 2 108 27 = true := by decide +kernel
private theorem palette_2_26_5 : checkBlock 2 0 1 2 2 135 27 = true := by decide +kernel
private theorem palette_2_26_6 : checkBlock 2 0 1 2 2 162 27 = true := by decide +kernel
private theorem palette_2_26_7 : checkBlock 2 0 1 2 2 189 27 = true := by decide +kernel
private theorem palette_2_26_8 : checkBlock 2 0 1 2 2 216 27 = true := by decide +kernel
private theorem palette_2_26_9 : checkBlock 2 0 1 2 2 243 27 = true := by decide +kernel
private theorem palette_2_26_10 : checkBlock 2 0 1 2 2 270 27 = true := by decide +kernel
private theorem palette_2_26_11 : checkBlock 2 0 1 2 2 297 27 = true := by decide +kernel
private theorem palette_2_26_12 : checkBlock 2 0 1 2 2 324 27 = true := by decide +kernel
private theorem palette_2_26_13 : checkBlock 2 0 1 2 2 351 27 = true := by decide +kernel
private theorem palette_2_26_14 : checkBlock 2 0 1 2 2 378 27 = true := by decide +kernel
private theorem palette_2_26_15 : checkBlock 2 0 1 2 2 405 27 = true := by decide +kernel
private theorem palette_2_26_16 : checkBlock 2 0 1 2 2 432 27 = true := by decide +kernel
private theorem palette_2_26_17 : checkBlock 2 0 1 2 2 459 27 = true := by decide +kernel
private theorem palette_2_26_18 : checkBlock 2 0 1 2 2 486 27 = true := by decide +kernel
private theorem palette_2_26_19 : checkBlock 2 0 1 2 2 513 27 = true := by decide +kernel
private theorem palette_2_26_20 : checkBlock 2 0 1 2 2 540 27 = true := by decide +kernel
private theorem palette_2_26_21 : checkBlock 2 0 1 2 2 567 27 = true := by decide +kernel
private theorem palette_2_26_22 : checkBlock 2 0 1 2 2 594 27 = true := by decide +kernel
private theorem palette_2_26_23 : checkBlock 2 0 1 2 2 621 27 = true := by decide +kernel
private theorem palette_2_26_24 : checkBlock 2 0 1 2 2 648 27 = true := by decide +kernel
private theorem palette_2_26_25 : checkBlock 2 0 1 2 2 675 27 = true := by decide +kernel
private theorem palette_2_26_26 : checkBlock 2 0 1 2 2 702 27 = true := by decide +kernel

private theorem palette_2_26 : checkPalette 2 26 = true := by
  change checkBlock 2 0 1 2 2 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_26_0
    | ⟨1,_⟩ => palette_2_26_1
    | ⟨2,_⟩ => palette_2_26_2
    | ⟨3,_⟩ => palette_2_26_3
    | ⟨4,_⟩ => palette_2_26_4
    | ⟨5,_⟩ => palette_2_26_5
    | ⟨6,_⟩ => palette_2_26_6
    | ⟨7,_⟩ => palette_2_26_7
    | ⟨8,_⟩ => palette_2_26_8
    | ⟨9,_⟩ => palette_2_26_9
    | ⟨10,_⟩ => palette_2_26_10
    | ⟨11,_⟩ => palette_2_26_11
    | ⟨12,_⟩ => palette_2_26_12
    | ⟨13,_⟩ => palette_2_26_13
    | ⟨14,_⟩ => palette_2_26_14
    | ⟨15,_⟩ => palette_2_26_15
    | ⟨16,_⟩ => palette_2_26_16
    | ⟨17,_⟩ => palette_2_26_17
    | ⟨18,_⟩ => palette_2_26_18
    | ⟨19,_⟩ => palette_2_26_19
    | ⟨20,_⟩ => palette_2_26_20
    | ⟨21,_⟩ => palette_2_26_21
    | ⟨22,_⟩ => palette_2_26_22
    | ⟨23,_⟩ => palette_2_26_23
    | ⟨24,_⟩ => palette_2_26_24
    | ⟨25,_⟩ => palette_2_26_25
    | ⟨26,_⟩ => palette_2_26_26

private theorem palette_2_27_0 : checkBlock 2 0 1 2 3 0 27 = true := by decide +kernel
private theorem palette_2_27_1 : checkBlock 2 0 1 2 3 27 27 = true := by decide +kernel
private theorem palette_2_27_2 : checkBlock 2 0 1 2 3 54 27 = true := by decide +kernel
private theorem palette_2_27_3 : checkBlock 2 0 1 2 3 81 27 = true := by decide +kernel
private theorem palette_2_27_4 : checkBlock 2 0 1 2 3 108 27 = true := by decide +kernel
private theorem palette_2_27_5 : checkBlock 2 0 1 2 3 135 27 = true := by decide +kernel
private theorem palette_2_27_6 : checkBlock 2 0 1 2 3 162 27 = true := by decide +kernel
private theorem palette_2_27_7 : checkBlock 2 0 1 2 3 189 27 = true := by decide +kernel
private theorem palette_2_27_8 : checkBlock 2 0 1 2 3 216 27 = true := by decide +kernel
private theorem palette_2_27_9 : checkBlock 2 0 1 2 3 243 27 = true := by decide +kernel
private theorem palette_2_27_10 : checkBlock 2 0 1 2 3 270 27 = true := by decide +kernel
private theorem palette_2_27_11 : checkBlock 2 0 1 2 3 297 27 = true := by decide +kernel
private theorem palette_2_27_12 : checkBlock 2 0 1 2 3 324 27 = true := by decide +kernel
private theorem palette_2_27_13 : checkBlock 2 0 1 2 3 351 27 = true := by decide +kernel
private theorem palette_2_27_14 : checkBlock 2 0 1 2 3 378 27 = true := by decide +kernel
private theorem palette_2_27_15 : checkBlock 2 0 1 2 3 405 27 = true := by decide +kernel
private theorem palette_2_27_16 : checkBlock 2 0 1 2 3 432 27 = true := by decide +kernel
private theorem palette_2_27_17 : checkBlock 2 0 1 2 3 459 27 = true := by decide +kernel
private theorem palette_2_27_18 : checkBlock 2 0 1 2 3 486 27 = true := by decide +kernel
private theorem palette_2_27_19 : checkBlock 2 0 1 2 3 513 27 = true := by decide +kernel
private theorem palette_2_27_20 : checkBlock 2 0 1 2 3 540 27 = true := by decide +kernel
private theorem palette_2_27_21 : checkBlock 2 0 1 2 3 567 27 = true := by decide +kernel
private theorem palette_2_27_22 : checkBlock 2 0 1 2 3 594 27 = true := by decide +kernel
private theorem palette_2_27_23 : checkBlock 2 0 1 2 3 621 27 = true := by decide +kernel
private theorem palette_2_27_24 : checkBlock 2 0 1 2 3 648 27 = true := by decide +kernel
private theorem palette_2_27_25 : checkBlock 2 0 1 2 3 675 27 = true := by decide +kernel
private theorem palette_2_27_26 : checkBlock 2 0 1 2 3 702 27 = true := by decide +kernel

private theorem palette_2_27 : checkPalette 2 27 = true := by
  change checkBlock 2 0 1 2 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_27_0
    | ⟨1,_⟩ => palette_2_27_1
    | ⟨2,_⟩ => palette_2_27_2
    | ⟨3,_⟩ => palette_2_27_3
    | ⟨4,_⟩ => palette_2_27_4
    | ⟨5,_⟩ => palette_2_27_5
    | ⟨6,_⟩ => palette_2_27_6
    | ⟨7,_⟩ => palette_2_27_7
    | ⟨8,_⟩ => palette_2_27_8
    | ⟨9,_⟩ => palette_2_27_9
    | ⟨10,_⟩ => palette_2_27_10
    | ⟨11,_⟩ => palette_2_27_11
    | ⟨12,_⟩ => palette_2_27_12
    | ⟨13,_⟩ => palette_2_27_13
    | ⟨14,_⟩ => palette_2_27_14
    | ⟨15,_⟩ => palette_2_27_15
    | ⟨16,_⟩ => palette_2_27_16
    | ⟨17,_⟩ => palette_2_27_17
    | ⟨18,_⟩ => palette_2_27_18
    | ⟨19,_⟩ => palette_2_27_19
    | ⟨20,_⟩ => palette_2_27_20
    | ⟨21,_⟩ => palette_2_27_21
    | ⟨22,_⟩ => palette_2_27_22
    | ⟨23,_⟩ => palette_2_27_23
    | ⟨24,_⟩ => palette_2_27_24
    | ⟨25,_⟩ => palette_2_27_25
    | ⟨26,_⟩ => palette_2_27_26

private theorem palette_2_31_0 : checkBlock 2 0 1 3 3 0 27 = true := by decide +kernel
private theorem palette_2_31_1 : checkBlock 2 0 1 3 3 27 27 = true := by decide +kernel
private theorem palette_2_31_2 : checkBlock 2 0 1 3 3 54 27 = true := by decide +kernel
private theorem palette_2_31_3 : checkBlock 2 0 1 3 3 81 27 = true := by decide +kernel
private theorem palette_2_31_4 : checkBlock 2 0 1 3 3 108 27 = true := by decide +kernel
private theorem palette_2_31_5 : checkBlock 2 0 1 3 3 135 27 = true := by decide +kernel
private theorem palette_2_31_6 : checkBlock 2 0 1 3 3 162 27 = true := by decide +kernel
private theorem palette_2_31_7 : checkBlock 2 0 1 3 3 189 27 = true := by decide +kernel
private theorem palette_2_31_8 : checkBlock 2 0 1 3 3 216 27 = true := by decide +kernel
private theorem palette_2_31_9 : checkBlock 2 0 1 3 3 243 27 = true := by decide +kernel
private theorem palette_2_31_10 : checkBlock 2 0 1 3 3 270 27 = true := by decide +kernel
private theorem palette_2_31_11 : checkBlock 2 0 1 3 3 297 27 = true := by decide +kernel
private theorem palette_2_31_12 : checkBlock 2 0 1 3 3 324 27 = true := by decide +kernel
private theorem palette_2_31_13 : checkBlock 2 0 1 3 3 351 27 = true := by decide +kernel
private theorem palette_2_31_14 : checkBlock 2 0 1 3 3 378 27 = true := by decide +kernel
private theorem palette_2_31_15 : checkBlock 2 0 1 3 3 405 27 = true := by decide +kernel
private theorem palette_2_31_16 : checkBlock 2 0 1 3 3 432 27 = true := by decide +kernel
private theorem palette_2_31_17 : checkBlock 2 0 1 3 3 459 27 = true := by decide +kernel
private theorem palette_2_31_18 : checkBlock 2 0 1 3 3 486 27 = true := by decide +kernel
private theorem palette_2_31_19 : checkBlock 2 0 1 3 3 513 27 = true := by decide +kernel
private theorem palette_2_31_20 : checkBlock 2 0 1 3 3 540 27 = true := by decide +kernel
private theorem palette_2_31_21 : checkBlock 2 0 1 3 3 567 27 = true := by decide +kernel
private theorem palette_2_31_22 : checkBlock 2 0 1 3 3 594 27 = true := by decide +kernel
private theorem palette_2_31_23 : checkBlock 2 0 1 3 3 621 27 = true := by decide +kernel
private theorem palette_2_31_24 : checkBlock 2 0 1 3 3 648 27 = true := by decide +kernel
private theorem palette_2_31_25 : checkBlock 2 0 1 3 3 675 27 = true := by decide +kernel
private theorem palette_2_31_26 : checkBlock 2 0 1 3 3 702 27 = true := by decide +kernel

private theorem palette_2_31 : checkPalette 2 31 = true := by
  change checkBlock 2 0 1 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_31_0
    | ⟨1,_⟩ => palette_2_31_1
    | ⟨2,_⟩ => palette_2_31_2
    | ⟨3,_⟩ => palette_2_31_3
    | ⟨4,_⟩ => palette_2_31_4
    | ⟨5,_⟩ => palette_2_31_5
    | ⟨6,_⟩ => palette_2_31_6
    | ⟨7,_⟩ => palette_2_31_7
    | ⟨8,_⟩ => palette_2_31_8
    | ⟨9,_⟩ => palette_2_31_9
    | ⟨10,_⟩ => palette_2_31_10
    | ⟨11,_⟩ => palette_2_31_11
    | ⟨12,_⟩ => palette_2_31_12
    | ⟨13,_⟩ => palette_2_31_13
    | ⟨14,_⟩ => palette_2_31_14
    | ⟨15,_⟩ => palette_2_31_15
    | ⟨16,_⟩ => palette_2_31_16
    | ⟨17,_⟩ => palette_2_31_17
    | ⟨18,_⟩ => palette_2_31_18
    | ⟨19,_⟩ => palette_2_31_19
    | ⟨20,_⟩ => palette_2_31_20
    | ⟨21,_⟩ => palette_2_31_21
    | ⟨22,_⟩ => palette_2_31_22
    | ⟨23,_⟩ => palette_2_31_23
    | ⟨24,_⟩ => palette_2_31_24
    | ⟨25,_⟩ => palette_2_31_25
    | ⟨26,_⟩ => palette_2_31_26

private theorem palette_2_42_0 : checkBlock 2 0 2 2 2 0 27 = true := by decide +kernel
private theorem palette_2_42_1 : checkBlock 2 0 2 2 2 27 27 = true := by decide +kernel
private theorem palette_2_42_2 : checkBlock 2 0 2 2 2 54 27 = true := by decide +kernel
private theorem palette_2_42_3 : checkBlock 2 0 2 2 2 81 27 = true := by decide +kernel
private theorem palette_2_42_4 : checkBlock 2 0 2 2 2 108 27 = true := by decide +kernel
private theorem palette_2_42_5 : checkBlock 2 0 2 2 2 135 27 = true := by decide +kernel
private theorem palette_2_42_6 : checkBlock 2 0 2 2 2 162 27 = true := by decide +kernel
private theorem palette_2_42_7 : checkBlock 2 0 2 2 2 189 27 = true := by decide +kernel
private theorem palette_2_42_8 : checkBlock 2 0 2 2 2 216 27 = true := by decide +kernel
private theorem palette_2_42_9 : checkBlock 2 0 2 2 2 243 27 = true := by decide +kernel
private theorem palette_2_42_10 : checkBlock 2 0 2 2 2 270 27 = true := by decide +kernel
private theorem palette_2_42_11 : checkBlock 2 0 2 2 2 297 27 = true := by decide +kernel
private theorem palette_2_42_12 : checkBlock 2 0 2 2 2 324 27 = true := by decide +kernel
private theorem palette_2_42_13 : checkBlock 2 0 2 2 2 351 27 = true := by decide +kernel
private theorem palette_2_42_14 : checkBlock 2 0 2 2 2 378 27 = true := by decide +kernel
private theorem palette_2_42_15 : checkBlock 2 0 2 2 2 405 27 = true := by decide +kernel
private theorem palette_2_42_16 : checkBlock 2 0 2 2 2 432 27 = true := by decide +kernel
private theorem palette_2_42_17 : checkBlock 2 0 2 2 2 459 27 = true := by decide +kernel
private theorem palette_2_42_18 : checkBlock 2 0 2 2 2 486 27 = true := by decide +kernel
private theorem palette_2_42_19 : checkBlock 2 0 2 2 2 513 27 = true := by decide +kernel
private theorem palette_2_42_20 : checkBlock 2 0 2 2 2 540 27 = true := by decide +kernel
private theorem palette_2_42_21 : checkBlock 2 0 2 2 2 567 27 = true := by decide +kernel
private theorem palette_2_42_22 : checkBlock 2 0 2 2 2 594 27 = true := by decide +kernel
private theorem palette_2_42_23 : checkBlock 2 0 2 2 2 621 27 = true := by decide +kernel
private theorem palette_2_42_24 : checkBlock 2 0 2 2 2 648 27 = true := by decide +kernel
private theorem palette_2_42_25 : checkBlock 2 0 2 2 2 675 27 = true := by decide +kernel
private theorem palette_2_42_26 : checkBlock 2 0 2 2 2 702 27 = true := by decide +kernel

private theorem palette_2_42 : checkPalette 2 42 = true := by
  change checkBlock 2 0 2 2 2 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_42_0
    | ⟨1,_⟩ => palette_2_42_1
    | ⟨2,_⟩ => palette_2_42_2
    | ⟨3,_⟩ => palette_2_42_3
    | ⟨4,_⟩ => palette_2_42_4
    | ⟨5,_⟩ => palette_2_42_5
    | ⟨6,_⟩ => palette_2_42_6
    | ⟨7,_⟩ => palette_2_42_7
    | ⟨8,_⟩ => palette_2_42_8
    | ⟨9,_⟩ => palette_2_42_9
    | ⟨10,_⟩ => palette_2_42_10
    | ⟨11,_⟩ => palette_2_42_11
    | ⟨12,_⟩ => palette_2_42_12
    | ⟨13,_⟩ => palette_2_42_13
    | ⟨14,_⟩ => palette_2_42_14
    | ⟨15,_⟩ => palette_2_42_15
    | ⟨16,_⟩ => palette_2_42_16
    | ⟨17,_⟩ => palette_2_42_17
    | ⟨18,_⟩ => palette_2_42_18
    | ⟨19,_⟩ => palette_2_42_19
    | ⟨20,_⟩ => palette_2_42_20
    | ⟨21,_⟩ => palette_2_42_21
    | ⟨22,_⟩ => palette_2_42_22
    | ⟨23,_⟩ => palette_2_42_23
    | ⟨24,_⟩ => palette_2_42_24
    | ⟨25,_⟩ => palette_2_42_25
    | ⟨26,_⟩ => palette_2_42_26

private theorem palette_2_43_0 : checkBlock 2 0 2 2 3 0 27 = true := by decide +kernel
private theorem palette_2_43_1 : checkBlock 2 0 2 2 3 27 27 = true := by decide +kernel
private theorem palette_2_43_2 : checkBlock 2 0 2 2 3 54 27 = true := by decide +kernel
private theorem palette_2_43_3 : checkBlock 2 0 2 2 3 81 27 = true := by decide +kernel
private theorem palette_2_43_4 : checkBlock 2 0 2 2 3 108 27 = true := by decide +kernel
private theorem palette_2_43_5 : checkBlock 2 0 2 2 3 135 27 = true := by decide +kernel
private theorem palette_2_43_6 : checkBlock 2 0 2 2 3 162 27 = true := by decide +kernel
private theorem palette_2_43_7 : checkBlock 2 0 2 2 3 189 27 = true := by decide +kernel
private theorem palette_2_43_8 : checkBlock 2 0 2 2 3 216 27 = true := by decide +kernel
private theorem palette_2_43_9 : checkBlock 2 0 2 2 3 243 27 = true := by decide +kernel
private theorem palette_2_43_10 : checkBlock 2 0 2 2 3 270 27 = true := by decide +kernel
private theorem palette_2_43_11 : checkBlock 2 0 2 2 3 297 27 = true := by decide +kernel
private theorem palette_2_43_12 : checkBlock 2 0 2 2 3 324 27 = true := by decide +kernel
private theorem palette_2_43_13 : checkBlock 2 0 2 2 3 351 27 = true := by decide +kernel
private theorem palette_2_43_14 : checkBlock 2 0 2 2 3 378 27 = true := by decide +kernel
private theorem palette_2_43_15 : checkBlock 2 0 2 2 3 405 27 = true := by decide +kernel
private theorem palette_2_43_16 : checkBlock 2 0 2 2 3 432 27 = true := by decide +kernel
private theorem palette_2_43_17 : checkBlock 2 0 2 2 3 459 27 = true := by decide +kernel
private theorem palette_2_43_18 : checkBlock 2 0 2 2 3 486 27 = true := by decide +kernel
private theorem palette_2_43_19 : checkBlock 2 0 2 2 3 513 27 = true := by decide +kernel
private theorem palette_2_43_20 : checkBlock 2 0 2 2 3 540 27 = true := by decide +kernel
private theorem palette_2_43_21 : checkBlock 2 0 2 2 3 567 27 = true := by decide +kernel
private theorem palette_2_43_22 : checkBlock 2 0 2 2 3 594 27 = true := by decide +kernel
private theorem palette_2_43_23 : checkBlock 2 0 2 2 3 621 27 = true := by decide +kernel
private theorem palette_2_43_24 : checkBlock 2 0 2 2 3 648 27 = true := by decide +kernel
private theorem palette_2_43_25 : checkBlock 2 0 2 2 3 675 27 = true := by decide +kernel
private theorem palette_2_43_26 : checkBlock 2 0 2 2 3 702 27 = true := by decide +kernel

private theorem palette_2_43 : checkPalette 2 43 = true := by
  change checkBlock 2 0 2 2 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_43_0
    | ⟨1,_⟩ => palette_2_43_1
    | ⟨2,_⟩ => palette_2_43_2
    | ⟨3,_⟩ => palette_2_43_3
    | ⟨4,_⟩ => palette_2_43_4
    | ⟨5,_⟩ => palette_2_43_5
    | ⟨6,_⟩ => palette_2_43_6
    | ⟨7,_⟩ => palette_2_43_7
    | ⟨8,_⟩ => palette_2_43_8
    | ⟨9,_⟩ => palette_2_43_9
    | ⟨10,_⟩ => palette_2_43_10
    | ⟨11,_⟩ => palette_2_43_11
    | ⟨12,_⟩ => palette_2_43_12
    | ⟨13,_⟩ => palette_2_43_13
    | ⟨14,_⟩ => palette_2_43_14
    | ⟨15,_⟩ => palette_2_43_15
    | ⟨16,_⟩ => palette_2_43_16
    | ⟨17,_⟩ => palette_2_43_17
    | ⟨18,_⟩ => palette_2_43_18
    | ⟨19,_⟩ => palette_2_43_19
    | ⟨20,_⟩ => palette_2_43_20
    | ⟨21,_⟩ => palette_2_43_21
    | ⟨22,_⟩ => palette_2_43_22
    | ⟨23,_⟩ => palette_2_43_23
    | ⟨24,_⟩ => palette_2_43_24
    | ⟨25,_⟩ => palette_2_43_25
    | ⟨26,_⟩ => palette_2_43_26

private theorem palette_2_47_0 : checkBlock 2 0 2 3 3 0 27 = true := by decide +kernel
private theorem palette_2_47_1 : checkBlock 2 0 2 3 3 27 27 = true := by decide +kernel
private theorem palette_2_47_2 : checkBlock 2 0 2 3 3 54 27 = true := by decide +kernel
private theorem palette_2_47_3 : checkBlock 2 0 2 3 3 81 27 = true := by decide +kernel
private theorem palette_2_47_4 : checkBlock 2 0 2 3 3 108 27 = true := by decide +kernel
private theorem palette_2_47_5 : checkBlock 2 0 2 3 3 135 27 = true := by decide +kernel
private theorem palette_2_47_6 : checkBlock 2 0 2 3 3 162 27 = true := by decide +kernel
private theorem palette_2_47_7 : checkBlock 2 0 2 3 3 189 27 = true := by decide +kernel
private theorem palette_2_47_8 : checkBlock 2 0 2 3 3 216 27 = true := by decide +kernel
private theorem palette_2_47_9 : checkBlock 2 0 2 3 3 243 27 = true := by decide +kernel
private theorem palette_2_47_10 : checkBlock 2 0 2 3 3 270 27 = true := by decide +kernel
private theorem palette_2_47_11 : checkBlock 2 0 2 3 3 297 27 = true := by decide +kernel
private theorem palette_2_47_12 : checkBlock 2 0 2 3 3 324 27 = true := by decide +kernel
private theorem palette_2_47_13 : checkBlock 2 0 2 3 3 351 27 = true := by decide +kernel
private theorem palette_2_47_14 : checkBlock 2 0 2 3 3 378 27 = true := by decide +kernel
private theorem palette_2_47_15 : checkBlock 2 0 2 3 3 405 27 = true := by decide +kernel
private theorem palette_2_47_16 : checkBlock 2 0 2 3 3 432 27 = true := by decide +kernel
private theorem palette_2_47_17 : checkBlock 2 0 2 3 3 459 27 = true := by decide +kernel
private theorem palette_2_47_18 : checkBlock 2 0 2 3 3 486 27 = true := by decide +kernel
private theorem palette_2_47_19 : checkBlock 2 0 2 3 3 513 27 = true := by decide +kernel
private theorem palette_2_47_20 : checkBlock 2 0 2 3 3 540 27 = true := by decide +kernel
private theorem palette_2_47_21 : checkBlock 2 0 2 3 3 567 27 = true := by decide +kernel
private theorem palette_2_47_22 : checkBlock 2 0 2 3 3 594 27 = true := by decide +kernel
private theorem palette_2_47_23 : checkBlock 2 0 2 3 3 621 27 = true := by decide +kernel
private theorem palette_2_47_24 : checkBlock 2 0 2 3 3 648 27 = true := by decide +kernel
private theorem palette_2_47_25 : checkBlock 2 0 2 3 3 675 27 = true := by decide +kernel
private theorem palette_2_47_26 : checkBlock 2 0 2 3 3 702 27 = true := by decide +kernel

private theorem palette_2_47 : checkPalette 2 47 = true := by
  change checkBlock 2 0 2 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_47_0
    | ⟨1,_⟩ => palette_2_47_1
    | ⟨2,_⟩ => palette_2_47_2
    | ⟨3,_⟩ => palette_2_47_3
    | ⟨4,_⟩ => palette_2_47_4
    | ⟨5,_⟩ => palette_2_47_5
    | ⟨6,_⟩ => palette_2_47_6
    | ⟨7,_⟩ => palette_2_47_7
    | ⟨8,_⟩ => palette_2_47_8
    | ⟨9,_⟩ => palette_2_47_9
    | ⟨10,_⟩ => palette_2_47_10
    | ⟨11,_⟩ => palette_2_47_11
    | ⟨12,_⟩ => palette_2_47_12
    | ⟨13,_⟩ => palette_2_47_13
    | ⟨14,_⟩ => palette_2_47_14
    | ⟨15,_⟩ => palette_2_47_15
    | ⟨16,_⟩ => palette_2_47_16
    | ⟨17,_⟩ => palette_2_47_17
    | ⟨18,_⟩ => palette_2_47_18
    | ⟨19,_⟩ => palette_2_47_19
    | ⟨20,_⟩ => palette_2_47_20
    | ⟨21,_⟩ => palette_2_47_21
    | ⟨22,_⟩ => palette_2_47_22
    | ⟨23,_⟩ => palette_2_47_23
    | ⟨24,_⟩ => palette_2_47_24
    | ⟨25,_⟩ => palette_2_47_25
    | ⟨26,_⟩ => palette_2_47_26

private theorem palette_2_63_0 : checkBlock 2 0 3 3 3 0 27 = true := by decide +kernel
private theorem palette_2_63_1 : checkBlock 2 0 3 3 3 27 27 = true := by decide +kernel
private theorem palette_2_63_2 : checkBlock 2 0 3 3 3 54 27 = true := by decide +kernel
private theorem palette_2_63_3 : checkBlock 2 0 3 3 3 81 27 = true := by decide +kernel
private theorem palette_2_63_4 : checkBlock 2 0 3 3 3 108 27 = true := by decide +kernel
private theorem palette_2_63_5 : checkBlock 2 0 3 3 3 135 27 = true := by decide +kernel
private theorem palette_2_63_6 : checkBlock 2 0 3 3 3 162 27 = true := by decide +kernel
private theorem palette_2_63_7 : checkBlock 2 0 3 3 3 189 27 = true := by decide +kernel
private theorem palette_2_63_8 : checkBlock 2 0 3 3 3 216 27 = true := by decide +kernel
private theorem palette_2_63_9 : checkBlock 2 0 3 3 3 243 27 = true := by decide +kernel
private theorem palette_2_63_10 : checkBlock 2 0 3 3 3 270 27 = true := by decide +kernel
private theorem palette_2_63_11 : checkBlock 2 0 3 3 3 297 27 = true := by decide +kernel
private theorem palette_2_63_12 : checkBlock 2 0 3 3 3 324 27 = true := by decide +kernel
private theorem palette_2_63_13 : checkBlock 2 0 3 3 3 351 27 = true := by decide +kernel
private theorem palette_2_63_14 : checkBlock 2 0 3 3 3 378 27 = true := by decide +kernel
private theorem palette_2_63_15 : checkBlock 2 0 3 3 3 405 27 = true := by decide +kernel
private theorem palette_2_63_16 : checkBlock 2 0 3 3 3 432 27 = true := by decide +kernel
private theorem palette_2_63_17 : checkBlock 2 0 3 3 3 459 27 = true := by decide +kernel
private theorem palette_2_63_18 : checkBlock 2 0 3 3 3 486 27 = true := by decide +kernel
private theorem palette_2_63_19 : checkBlock 2 0 3 3 3 513 27 = true := by decide +kernel
private theorem palette_2_63_20 : checkBlock 2 0 3 3 3 540 27 = true := by decide +kernel
private theorem palette_2_63_21 : checkBlock 2 0 3 3 3 567 27 = true := by decide +kernel
private theorem palette_2_63_22 : checkBlock 2 0 3 3 3 594 27 = true := by decide +kernel
private theorem palette_2_63_23 : checkBlock 2 0 3 3 3 621 27 = true := by decide +kernel
private theorem palette_2_63_24 : checkBlock 2 0 3 3 3 648 27 = true := by decide +kernel
private theorem palette_2_63_25 : checkBlock 2 0 3 3 3 675 27 = true := by decide +kernel
private theorem palette_2_63_26 : checkBlock 2 0 3 3 3 702 27 = true := by decide +kernel

private theorem palette_2_63 : checkPalette 2 63 = true := by
  change checkBlock 2 0 3 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_63_0
    | ⟨1,_⟩ => palette_2_63_1
    | ⟨2,_⟩ => palette_2_63_2
    | ⟨3,_⟩ => palette_2_63_3
    | ⟨4,_⟩ => palette_2_63_4
    | ⟨5,_⟩ => palette_2_63_5
    | ⟨6,_⟩ => palette_2_63_6
    | ⟨7,_⟩ => palette_2_63_7
    | ⟨8,_⟩ => palette_2_63_8
    | ⟨9,_⟩ => palette_2_63_9
    | ⟨10,_⟩ => palette_2_63_10
    | ⟨11,_⟩ => palette_2_63_11
    | ⟨12,_⟩ => palette_2_63_12
    | ⟨13,_⟩ => palette_2_63_13
    | ⟨14,_⟩ => palette_2_63_14
    | ⟨15,_⟩ => palette_2_63_15
    | ⟨16,_⟩ => palette_2_63_16
    | ⟨17,_⟩ => palette_2_63_17
    | ⟨18,_⟩ => palette_2_63_18
    | ⟨19,_⟩ => palette_2_63_19
    | ⟨20,_⟩ => palette_2_63_20
    | ⟨21,_⟩ => palette_2_63_21
    | ⟨22,_⟩ => palette_2_63_22
    | ⟨23,_⟩ => palette_2_63_23
    | ⟨24,_⟩ => palette_2_63_24
    | ⟨25,_⟩ => palette_2_63_25
    | ⟨26,_⟩ => palette_2_63_26

private theorem palette_2_90_0 : checkBlock 2 1 1 2 2 0 27 = true := by decide +kernel
private theorem palette_2_90_1 : checkBlock 2 1 1 2 2 27 27 = true := by decide +kernel
private theorem palette_2_90_2 : checkBlock 2 1 1 2 2 54 27 = true := by decide +kernel
private theorem palette_2_90_3 : checkBlock 2 1 1 2 2 81 27 = true := by decide +kernel
private theorem palette_2_90_4 : checkBlock 2 1 1 2 2 108 27 = true := by decide +kernel
private theorem palette_2_90_5 : checkBlock 2 1 1 2 2 135 27 = true := by decide +kernel
private theorem palette_2_90_6 : checkBlock 2 1 1 2 2 162 27 = true := by decide +kernel
private theorem palette_2_90_7 : checkBlock 2 1 1 2 2 189 27 = true := by decide +kernel
private theorem palette_2_90_8 : checkBlock 2 1 1 2 2 216 27 = true := by decide +kernel
private theorem palette_2_90_9 : checkBlock 2 1 1 2 2 243 27 = true := by decide +kernel
private theorem palette_2_90_10 : checkBlock 2 1 1 2 2 270 27 = true := by decide +kernel
private theorem palette_2_90_11 : checkBlock 2 1 1 2 2 297 27 = true := by decide +kernel
private theorem palette_2_90_12 : checkBlock 2 1 1 2 2 324 27 = true := by decide +kernel
private theorem palette_2_90_13 : checkBlock 2 1 1 2 2 351 27 = true := by decide +kernel
private theorem palette_2_90_14 : checkBlock 2 1 1 2 2 378 27 = true := by decide +kernel
private theorem palette_2_90_15 : checkBlock 2 1 1 2 2 405 27 = true := by decide +kernel
private theorem palette_2_90_16 : checkBlock 2 1 1 2 2 432 27 = true := by decide +kernel
private theorem palette_2_90_17 : checkBlock 2 1 1 2 2 459 27 = true := by decide +kernel
private theorem palette_2_90_18 : checkBlock 2 1 1 2 2 486 27 = true := by decide +kernel
private theorem palette_2_90_19 : checkBlock 2 1 1 2 2 513 27 = true := by decide +kernel
private theorem palette_2_90_20 : checkBlock 2 1 1 2 2 540 27 = true := by decide +kernel
private theorem palette_2_90_21 : checkBlock 2 1 1 2 2 567 27 = true := by decide +kernel
private theorem palette_2_90_22 : checkBlock 2 1 1 2 2 594 27 = true := by decide +kernel
private theorem palette_2_90_23 : checkBlock 2 1 1 2 2 621 27 = true := by decide +kernel
private theorem palette_2_90_24 : checkBlock 2 1 1 2 2 648 27 = true := by decide +kernel
private theorem palette_2_90_25 : checkBlock 2 1 1 2 2 675 27 = true := by decide +kernel
private theorem palette_2_90_26 : checkBlock 2 1 1 2 2 702 27 = true := by decide +kernel

private theorem palette_2_90 : checkPalette 2 90 = true := by
  change checkBlock 2 1 1 2 2 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_90_0
    | ⟨1,_⟩ => palette_2_90_1
    | ⟨2,_⟩ => palette_2_90_2
    | ⟨3,_⟩ => palette_2_90_3
    | ⟨4,_⟩ => palette_2_90_4
    | ⟨5,_⟩ => palette_2_90_5
    | ⟨6,_⟩ => palette_2_90_6
    | ⟨7,_⟩ => palette_2_90_7
    | ⟨8,_⟩ => palette_2_90_8
    | ⟨9,_⟩ => palette_2_90_9
    | ⟨10,_⟩ => palette_2_90_10
    | ⟨11,_⟩ => palette_2_90_11
    | ⟨12,_⟩ => palette_2_90_12
    | ⟨13,_⟩ => palette_2_90_13
    | ⟨14,_⟩ => palette_2_90_14
    | ⟨15,_⟩ => palette_2_90_15
    | ⟨16,_⟩ => palette_2_90_16
    | ⟨17,_⟩ => palette_2_90_17
    | ⟨18,_⟩ => palette_2_90_18
    | ⟨19,_⟩ => palette_2_90_19
    | ⟨20,_⟩ => palette_2_90_20
    | ⟨21,_⟩ => palette_2_90_21
    | ⟨22,_⟩ => palette_2_90_22
    | ⟨23,_⟩ => palette_2_90_23
    | ⟨24,_⟩ => palette_2_90_24
    | ⟨25,_⟩ => palette_2_90_25
    | ⟨26,_⟩ => palette_2_90_26

private theorem palette_2_91_0 : checkBlock 2 1 1 2 3 0 27 = true := by decide +kernel
private theorem palette_2_91_1 : checkBlock 2 1 1 2 3 27 27 = true := by decide +kernel
private theorem palette_2_91_2 : checkBlock 2 1 1 2 3 54 27 = true := by decide +kernel
private theorem palette_2_91_3 : checkBlock 2 1 1 2 3 81 27 = true := by decide +kernel
private theorem palette_2_91_4 : checkBlock 2 1 1 2 3 108 27 = true := by decide +kernel
private theorem palette_2_91_5 : checkBlock 2 1 1 2 3 135 27 = true := by decide +kernel
private theorem palette_2_91_6 : checkBlock 2 1 1 2 3 162 27 = true := by decide +kernel
private theorem palette_2_91_7 : checkBlock 2 1 1 2 3 189 27 = true := by decide +kernel
private theorem palette_2_91_8 : checkBlock 2 1 1 2 3 216 27 = true := by decide +kernel
private theorem palette_2_91_9 : checkBlock 2 1 1 2 3 243 27 = true := by decide +kernel
private theorem palette_2_91_10 : checkBlock 2 1 1 2 3 270 27 = true := by decide +kernel
private theorem palette_2_91_11 : checkBlock 2 1 1 2 3 297 27 = true := by decide +kernel
private theorem palette_2_91_12 : checkBlock 2 1 1 2 3 324 27 = true := by decide +kernel
private theorem palette_2_91_13 : checkBlock 2 1 1 2 3 351 27 = true := by decide +kernel
private theorem palette_2_91_14 : checkBlock 2 1 1 2 3 378 27 = true := by decide +kernel
private theorem palette_2_91_15 : checkBlock 2 1 1 2 3 405 27 = true := by decide +kernel
private theorem palette_2_91_16 : checkBlock 2 1 1 2 3 432 27 = true := by decide +kernel
private theorem palette_2_91_17 : checkBlock 2 1 1 2 3 459 27 = true := by decide +kernel
private theorem palette_2_91_18 : checkBlock 2 1 1 2 3 486 27 = true := by decide +kernel
private theorem palette_2_91_19 : checkBlock 2 1 1 2 3 513 27 = true := by decide +kernel
private theorem palette_2_91_20 : checkBlock 2 1 1 2 3 540 27 = true := by decide +kernel
private theorem palette_2_91_21 : checkBlock 2 1 1 2 3 567 27 = true := by decide +kernel
private theorem palette_2_91_22 : checkBlock 2 1 1 2 3 594 27 = true := by decide +kernel
private theorem palette_2_91_23 : checkBlock 2 1 1 2 3 621 27 = true := by decide +kernel
private theorem palette_2_91_24 : checkBlock 2 1 1 2 3 648 27 = true := by decide +kernel
private theorem palette_2_91_25 : checkBlock 2 1 1 2 3 675 27 = true := by decide +kernel
private theorem palette_2_91_26 : checkBlock 2 1 1 2 3 702 27 = true := by decide +kernel

private theorem palette_2_91 : checkPalette 2 91 = true := by
  change checkBlock 2 1 1 2 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_91_0
    | ⟨1,_⟩ => palette_2_91_1
    | ⟨2,_⟩ => palette_2_91_2
    | ⟨3,_⟩ => palette_2_91_3
    | ⟨4,_⟩ => palette_2_91_4
    | ⟨5,_⟩ => palette_2_91_5
    | ⟨6,_⟩ => palette_2_91_6
    | ⟨7,_⟩ => palette_2_91_7
    | ⟨8,_⟩ => palette_2_91_8
    | ⟨9,_⟩ => palette_2_91_9
    | ⟨10,_⟩ => palette_2_91_10
    | ⟨11,_⟩ => palette_2_91_11
    | ⟨12,_⟩ => palette_2_91_12
    | ⟨13,_⟩ => palette_2_91_13
    | ⟨14,_⟩ => palette_2_91_14
    | ⟨15,_⟩ => palette_2_91_15
    | ⟨16,_⟩ => palette_2_91_16
    | ⟨17,_⟩ => palette_2_91_17
    | ⟨18,_⟩ => palette_2_91_18
    | ⟨19,_⟩ => palette_2_91_19
    | ⟨20,_⟩ => palette_2_91_20
    | ⟨21,_⟩ => palette_2_91_21
    | ⟨22,_⟩ => palette_2_91_22
    | ⟨23,_⟩ => palette_2_91_23
    | ⟨24,_⟩ => palette_2_91_24
    | ⟨25,_⟩ => palette_2_91_25
    | ⟨26,_⟩ => palette_2_91_26

private theorem palette_2_95_0 : checkBlock 2 1 1 3 3 0 27 = true := by decide +kernel
private theorem palette_2_95_1 : checkBlock 2 1 1 3 3 27 27 = true := by decide +kernel
private theorem palette_2_95_2 : checkBlock 2 1 1 3 3 54 27 = true := by decide +kernel
private theorem palette_2_95_3 : checkBlock 2 1 1 3 3 81 27 = true := by decide +kernel
private theorem palette_2_95_4 : checkBlock 2 1 1 3 3 108 27 = true := by decide +kernel
private theorem palette_2_95_5 : checkBlock 2 1 1 3 3 135 27 = true := by decide +kernel
private theorem palette_2_95_6 : checkBlock 2 1 1 3 3 162 27 = true := by decide +kernel
private theorem palette_2_95_7 : checkBlock 2 1 1 3 3 189 27 = true := by decide +kernel
private theorem palette_2_95_8 : checkBlock 2 1 1 3 3 216 27 = true := by decide +kernel
private theorem palette_2_95_9 : checkBlock 2 1 1 3 3 243 27 = true := by decide +kernel
private theorem palette_2_95_10 : checkBlock 2 1 1 3 3 270 27 = true := by decide +kernel
private theorem palette_2_95_11 : checkBlock 2 1 1 3 3 297 27 = true := by decide +kernel
private theorem palette_2_95_12 : checkBlock 2 1 1 3 3 324 27 = true := by decide +kernel
private theorem palette_2_95_13 : checkBlock 2 1 1 3 3 351 27 = true := by decide +kernel
private theorem palette_2_95_14 : checkBlock 2 1 1 3 3 378 27 = true := by decide +kernel
private theorem palette_2_95_15 : checkBlock 2 1 1 3 3 405 27 = true := by decide +kernel
private theorem palette_2_95_16 : checkBlock 2 1 1 3 3 432 27 = true := by decide +kernel
private theorem palette_2_95_17 : checkBlock 2 1 1 3 3 459 27 = true := by decide +kernel
private theorem palette_2_95_18 : checkBlock 2 1 1 3 3 486 27 = true := by decide +kernel
private theorem palette_2_95_19 : checkBlock 2 1 1 3 3 513 27 = true := by decide +kernel
private theorem palette_2_95_20 : checkBlock 2 1 1 3 3 540 27 = true := by decide +kernel
private theorem palette_2_95_21 : checkBlock 2 1 1 3 3 567 27 = true := by decide +kernel
private theorem palette_2_95_22 : checkBlock 2 1 1 3 3 594 27 = true := by decide +kernel
private theorem palette_2_95_23 : checkBlock 2 1 1 3 3 621 27 = true := by decide +kernel
private theorem palette_2_95_24 : checkBlock 2 1 1 3 3 648 27 = true := by decide +kernel
private theorem palette_2_95_25 : checkBlock 2 1 1 3 3 675 27 = true := by decide +kernel
private theorem palette_2_95_26 : checkBlock 2 1 1 3 3 702 27 = true := by decide +kernel

private theorem palette_2_95 : checkPalette 2 95 = true := by
  change checkBlock 2 1 1 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_95_0
    | ⟨1,_⟩ => palette_2_95_1
    | ⟨2,_⟩ => palette_2_95_2
    | ⟨3,_⟩ => palette_2_95_3
    | ⟨4,_⟩ => palette_2_95_4
    | ⟨5,_⟩ => palette_2_95_5
    | ⟨6,_⟩ => palette_2_95_6
    | ⟨7,_⟩ => palette_2_95_7
    | ⟨8,_⟩ => palette_2_95_8
    | ⟨9,_⟩ => palette_2_95_9
    | ⟨10,_⟩ => palette_2_95_10
    | ⟨11,_⟩ => palette_2_95_11
    | ⟨12,_⟩ => palette_2_95_12
    | ⟨13,_⟩ => palette_2_95_13
    | ⟨14,_⟩ => palette_2_95_14
    | ⟨15,_⟩ => palette_2_95_15
    | ⟨16,_⟩ => palette_2_95_16
    | ⟨17,_⟩ => palette_2_95_17
    | ⟨18,_⟩ => palette_2_95_18
    | ⟨19,_⟩ => palette_2_95_19
    | ⟨20,_⟩ => palette_2_95_20
    | ⟨21,_⟩ => palette_2_95_21
    | ⟨22,_⟩ => palette_2_95_22
    | ⟨23,_⟩ => palette_2_95_23
    | ⟨24,_⟩ => palette_2_95_24
    | ⟨25,_⟩ => palette_2_95_25
    | ⟨26,_⟩ => palette_2_95_26

private theorem palette_2_106_0 : checkBlock 2 1 2 2 2 0 27 = true := by decide +kernel
private theorem palette_2_106_1 : checkBlock 2 1 2 2 2 27 27 = true := by decide +kernel
private theorem palette_2_106_2 : checkBlock 2 1 2 2 2 54 27 = true := by decide +kernel
private theorem palette_2_106_3 : checkBlock 2 1 2 2 2 81 27 = true := by decide +kernel
private theorem palette_2_106_4 : checkBlock 2 1 2 2 2 108 27 = true := by decide +kernel
private theorem palette_2_106_5 : checkBlock 2 1 2 2 2 135 27 = true := by decide +kernel
private theorem palette_2_106_6 : checkBlock 2 1 2 2 2 162 27 = true := by decide +kernel
private theorem palette_2_106_7 : checkBlock 2 1 2 2 2 189 27 = true := by decide +kernel
private theorem palette_2_106_8 : checkBlock 2 1 2 2 2 216 27 = true := by decide +kernel
private theorem palette_2_106_9 : checkBlock 2 1 2 2 2 243 27 = true := by decide +kernel
private theorem palette_2_106_10 : checkBlock 2 1 2 2 2 270 27 = true := by decide +kernel
private theorem palette_2_106_11 : checkBlock 2 1 2 2 2 297 27 = true := by decide +kernel
private theorem palette_2_106_12 : checkBlock 2 1 2 2 2 324 27 = true := by decide +kernel
private theorem palette_2_106_13 : checkBlock 2 1 2 2 2 351 27 = true := by decide +kernel
private theorem palette_2_106_14 : checkBlock 2 1 2 2 2 378 27 = true := by decide +kernel
private theorem palette_2_106_15 : checkBlock 2 1 2 2 2 405 27 = true := by decide +kernel
private theorem palette_2_106_16 : checkBlock 2 1 2 2 2 432 27 = true := by decide +kernel
private theorem palette_2_106_17 : checkBlock 2 1 2 2 2 459 27 = true := by decide +kernel
private theorem palette_2_106_18 : checkBlock 2 1 2 2 2 486 27 = true := by decide +kernel
private theorem palette_2_106_19 : checkBlock 2 1 2 2 2 513 27 = true := by decide +kernel
private theorem palette_2_106_20 : checkBlock 2 1 2 2 2 540 27 = true := by decide +kernel
private theorem palette_2_106_21 : checkBlock 2 1 2 2 2 567 27 = true := by decide +kernel
private theorem palette_2_106_22 : checkBlock 2 1 2 2 2 594 27 = true := by decide +kernel
private theorem palette_2_106_23 : checkBlock 2 1 2 2 2 621 27 = true := by decide +kernel
private theorem palette_2_106_24 : checkBlock 2 1 2 2 2 648 27 = true := by decide +kernel
private theorem palette_2_106_25 : checkBlock 2 1 2 2 2 675 27 = true := by decide +kernel
private theorem palette_2_106_26 : checkBlock 2 1 2 2 2 702 27 = true := by decide +kernel

private theorem palette_2_106 : checkPalette 2 106 = true := by
  change checkBlock 2 1 2 2 2 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_106_0
    | ⟨1,_⟩ => palette_2_106_1
    | ⟨2,_⟩ => palette_2_106_2
    | ⟨3,_⟩ => palette_2_106_3
    | ⟨4,_⟩ => palette_2_106_4
    | ⟨5,_⟩ => palette_2_106_5
    | ⟨6,_⟩ => palette_2_106_6
    | ⟨7,_⟩ => palette_2_106_7
    | ⟨8,_⟩ => palette_2_106_8
    | ⟨9,_⟩ => palette_2_106_9
    | ⟨10,_⟩ => palette_2_106_10
    | ⟨11,_⟩ => palette_2_106_11
    | ⟨12,_⟩ => palette_2_106_12
    | ⟨13,_⟩ => palette_2_106_13
    | ⟨14,_⟩ => palette_2_106_14
    | ⟨15,_⟩ => palette_2_106_15
    | ⟨16,_⟩ => palette_2_106_16
    | ⟨17,_⟩ => palette_2_106_17
    | ⟨18,_⟩ => palette_2_106_18
    | ⟨19,_⟩ => palette_2_106_19
    | ⟨20,_⟩ => palette_2_106_20
    | ⟨21,_⟩ => palette_2_106_21
    | ⟨22,_⟩ => palette_2_106_22
    | ⟨23,_⟩ => palette_2_106_23
    | ⟨24,_⟩ => palette_2_106_24
    | ⟨25,_⟩ => palette_2_106_25
    | ⟨26,_⟩ => palette_2_106_26

private theorem palette_2_107_0 : checkBlock 2 1 2 2 3 0 27 = true := by decide +kernel
private theorem palette_2_107_1 : checkBlock 2 1 2 2 3 27 27 = true := by decide +kernel
private theorem palette_2_107_2 : checkBlock 2 1 2 2 3 54 27 = true := by decide +kernel
private theorem palette_2_107_3 : checkBlock 2 1 2 2 3 81 27 = true := by decide +kernel
private theorem palette_2_107_4 : checkBlock 2 1 2 2 3 108 27 = true := by decide +kernel
private theorem palette_2_107_5 : checkBlock 2 1 2 2 3 135 27 = true := by decide +kernel
private theorem palette_2_107_6 : checkBlock 2 1 2 2 3 162 27 = true := by decide +kernel
private theorem palette_2_107_7 : checkBlock 2 1 2 2 3 189 27 = true := by decide +kernel
private theorem palette_2_107_8 : checkBlock 2 1 2 2 3 216 27 = true := by decide +kernel
private theorem palette_2_107_9 : checkBlock 2 1 2 2 3 243 27 = true := by decide +kernel
private theorem palette_2_107_10 : checkBlock 2 1 2 2 3 270 27 = true := by decide +kernel
private theorem palette_2_107_11 : checkBlock 2 1 2 2 3 297 27 = true := by decide +kernel
private theorem palette_2_107_12 : checkBlock 2 1 2 2 3 324 27 = true := by decide +kernel
private theorem palette_2_107_13 : checkBlock 2 1 2 2 3 351 27 = true := by decide +kernel
private theorem palette_2_107_14 : checkBlock 2 1 2 2 3 378 27 = true := by decide +kernel
private theorem palette_2_107_15 : checkBlock 2 1 2 2 3 405 27 = true := by decide +kernel
private theorem palette_2_107_16 : checkBlock 2 1 2 2 3 432 27 = true := by decide +kernel
private theorem palette_2_107_17 : checkBlock 2 1 2 2 3 459 27 = true := by decide +kernel
private theorem palette_2_107_18 : checkBlock 2 1 2 2 3 486 27 = true := by decide +kernel
private theorem palette_2_107_19 : checkBlock 2 1 2 2 3 513 27 = true := by decide +kernel
private theorem palette_2_107_20 : checkBlock 2 1 2 2 3 540 27 = true := by decide +kernel
private theorem palette_2_107_21 : checkBlock 2 1 2 2 3 567 27 = true := by decide +kernel
private theorem palette_2_107_22 : checkBlock 2 1 2 2 3 594 27 = true := by decide +kernel
private theorem palette_2_107_23 : checkBlock 2 1 2 2 3 621 27 = true := by decide +kernel
private theorem palette_2_107_24 : checkBlock 2 1 2 2 3 648 27 = true := by decide +kernel
private theorem palette_2_107_25 : checkBlock 2 1 2 2 3 675 27 = true := by decide +kernel
private theorem palette_2_107_26 : checkBlock 2 1 2 2 3 702 27 = true := by decide +kernel

private theorem palette_2_107 : checkPalette 2 107 = true := by
  change checkBlock 2 1 2 2 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_107_0
    | ⟨1,_⟩ => palette_2_107_1
    | ⟨2,_⟩ => palette_2_107_2
    | ⟨3,_⟩ => palette_2_107_3
    | ⟨4,_⟩ => palette_2_107_4
    | ⟨5,_⟩ => palette_2_107_5
    | ⟨6,_⟩ => palette_2_107_6
    | ⟨7,_⟩ => palette_2_107_7
    | ⟨8,_⟩ => palette_2_107_8
    | ⟨9,_⟩ => palette_2_107_9
    | ⟨10,_⟩ => palette_2_107_10
    | ⟨11,_⟩ => palette_2_107_11
    | ⟨12,_⟩ => palette_2_107_12
    | ⟨13,_⟩ => palette_2_107_13
    | ⟨14,_⟩ => palette_2_107_14
    | ⟨15,_⟩ => palette_2_107_15
    | ⟨16,_⟩ => palette_2_107_16
    | ⟨17,_⟩ => palette_2_107_17
    | ⟨18,_⟩ => palette_2_107_18
    | ⟨19,_⟩ => palette_2_107_19
    | ⟨20,_⟩ => palette_2_107_20
    | ⟨21,_⟩ => palette_2_107_21
    | ⟨22,_⟩ => palette_2_107_22
    | ⟨23,_⟩ => palette_2_107_23
    | ⟨24,_⟩ => palette_2_107_24
    | ⟨25,_⟩ => palette_2_107_25
    | ⟨26,_⟩ => palette_2_107_26

private theorem palette_2_111_0 : checkBlock 2 1 2 3 3 0 27 = true := by decide +kernel
private theorem palette_2_111_1 : checkBlock 2 1 2 3 3 27 27 = true := by decide +kernel
private theorem palette_2_111_2 : checkBlock 2 1 2 3 3 54 27 = true := by decide +kernel
private theorem palette_2_111_3 : checkBlock 2 1 2 3 3 81 27 = true := by decide +kernel
private theorem palette_2_111_4 : checkBlock 2 1 2 3 3 108 27 = true := by decide +kernel
private theorem palette_2_111_5 : checkBlock 2 1 2 3 3 135 27 = true := by decide +kernel
private theorem palette_2_111_6 : checkBlock 2 1 2 3 3 162 27 = true := by decide +kernel
private theorem palette_2_111_7 : checkBlock 2 1 2 3 3 189 27 = true := by decide +kernel
private theorem palette_2_111_8 : checkBlock 2 1 2 3 3 216 27 = true := by decide +kernel
private theorem palette_2_111_9 : checkBlock 2 1 2 3 3 243 27 = true := by decide +kernel
private theorem palette_2_111_10 : checkBlock 2 1 2 3 3 270 27 = true := by decide +kernel
private theorem palette_2_111_11 : checkBlock 2 1 2 3 3 297 27 = true := by decide +kernel
private theorem palette_2_111_12 : checkBlock 2 1 2 3 3 324 27 = true := by decide +kernel
private theorem palette_2_111_13 : checkBlock 2 1 2 3 3 351 27 = true := by decide +kernel
private theorem palette_2_111_14 : checkBlock 2 1 2 3 3 378 27 = true := by decide +kernel
private theorem palette_2_111_15 : checkBlock 2 1 2 3 3 405 27 = true := by decide +kernel
private theorem palette_2_111_16 : checkBlock 2 1 2 3 3 432 27 = true := by decide +kernel
private theorem palette_2_111_17 : checkBlock 2 1 2 3 3 459 27 = true := by decide +kernel
private theorem palette_2_111_18 : checkBlock 2 1 2 3 3 486 27 = true := by decide +kernel
private theorem palette_2_111_19 : checkBlock 2 1 2 3 3 513 27 = true := by decide +kernel
private theorem palette_2_111_20 : checkBlock 2 1 2 3 3 540 27 = true := by decide +kernel
private theorem palette_2_111_21 : checkBlock 2 1 2 3 3 567 27 = true := by decide +kernel
private theorem palette_2_111_22 : checkBlock 2 1 2 3 3 594 27 = true := by decide +kernel
private theorem palette_2_111_23 : checkBlock 2 1 2 3 3 621 27 = true := by decide +kernel
private theorem palette_2_111_24 : checkBlock 2 1 2 3 3 648 27 = true := by decide +kernel
private theorem palette_2_111_25 : checkBlock 2 1 2 3 3 675 27 = true := by decide +kernel
private theorem palette_2_111_26 : checkBlock 2 1 2 3 3 702 27 = true := by decide +kernel

private theorem palette_2_111 : checkPalette 2 111 = true := by
  change checkBlock 2 1 2 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_111_0
    | ⟨1,_⟩ => palette_2_111_1
    | ⟨2,_⟩ => palette_2_111_2
    | ⟨3,_⟩ => palette_2_111_3
    | ⟨4,_⟩ => palette_2_111_4
    | ⟨5,_⟩ => palette_2_111_5
    | ⟨6,_⟩ => palette_2_111_6
    | ⟨7,_⟩ => palette_2_111_7
    | ⟨8,_⟩ => palette_2_111_8
    | ⟨9,_⟩ => palette_2_111_9
    | ⟨10,_⟩ => palette_2_111_10
    | ⟨11,_⟩ => palette_2_111_11
    | ⟨12,_⟩ => palette_2_111_12
    | ⟨13,_⟩ => palette_2_111_13
    | ⟨14,_⟩ => palette_2_111_14
    | ⟨15,_⟩ => palette_2_111_15
    | ⟨16,_⟩ => palette_2_111_16
    | ⟨17,_⟩ => palette_2_111_17
    | ⟨18,_⟩ => palette_2_111_18
    | ⟨19,_⟩ => palette_2_111_19
    | ⟨20,_⟩ => palette_2_111_20
    | ⟨21,_⟩ => palette_2_111_21
    | ⟨22,_⟩ => palette_2_111_22
    | ⟨23,_⟩ => palette_2_111_23
    | ⟨24,_⟩ => palette_2_111_24
    | ⟨25,_⟩ => palette_2_111_25
    | ⟨26,_⟩ => palette_2_111_26

private theorem palette_2_127_0 : checkBlock 2 1 3 3 3 0 27 = true := by decide +kernel
private theorem palette_2_127_1 : checkBlock 2 1 3 3 3 27 27 = true := by decide +kernel
private theorem palette_2_127_2 : checkBlock 2 1 3 3 3 54 27 = true := by decide +kernel
private theorem palette_2_127_3 : checkBlock 2 1 3 3 3 81 27 = true := by decide +kernel
private theorem palette_2_127_4 : checkBlock 2 1 3 3 3 108 27 = true := by decide +kernel
private theorem palette_2_127_5 : checkBlock 2 1 3 3 3 135 27 = true := by decide +kernel
private theorem palette_2_127_6 : checkBlock 2 1 3 3 3 162 27 = true := by decide +kernel
private theorem palette_2_127_7 : checkBlock 2 1 3 3 3 189 27 = true := by decide +kernel
private theorem palette_2_127_8 : checkBlock 2 1 3 3 3 216 27 = true := by decide +kernel
private theorem palette_2_127_9 : checkBlock 2 1 3 3 3 243 27 = true := by decide +kernel
private theorem palette_2_127_10 : checkBlock 2 1 3 3 3 270 27 = true := by decide +kernel
private theorem palette_2_127_11 : checkBlock 2 1 3 3 3 297 27 = true := by decide +kernel
private theorem palette_2_127_12 : checkBlock 2 1 3 3 3 324 27 = true := by decide +kernel
private theorem palette_2_127_13 : checkBlock 2 1 3 3 3 351 27 = true := by decide +kernel
private theorem palette_2_127_14 : checkBlock 2 1 3 3 3 378 27 = true := by decide +kernel
private theorem palette_2_127_15 : checkBlock 2 1 3 3 3 405 27 = true := by decide +kernel
private theorem palette_2_127_16 : checkBlock 2 1 3 3 3 432 27 = true := by decide +kernel
private theorem palette_2_127_17 : checkBlock 2 1 3 3 3 459 27 = true := by decide +kernel
private theorem palette_2_127_18 : checkBlock 2 1 3 3 3 486 27 = true := by decide +kernel
private theorem palette_2_127_19 : checkBlock 2 1 3 3 3 513 27 = true := by decide +kernel
private theorem palette_2_127_20 : checkBlock 2 1 3 3 3 540 27 = true := by decide +kernel
private theorem palette_2_127_21 : checkBlock 2 1 3 3 3 567 27 = true := by decide +kernel
private theorem palette_2_127_22 : checkBlock 2 1 3 3 3 594 27 = true := by decide +kernel
private theorem palette_2_127_23 : checkBlock 2 1 3 3 3 621 27 = true := by decide +kernel
private theorem palette_2_127_24 : checkBlock 2 1 3 3 3 648 27 = true := by decide +kernel
private theorem palette_2_127_25 : checkBlock 2 1 3 3 3 675 27 = true := by decide +kernel
private theorem palette_2_127_26 : checkBlock 2 1 3 3 3 702 27 = true := by decide +kernel

private theorem palette_2_127 : checkPalette 2 127 = true := by
  change checkBlock 2 1 3 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_127_0
    | ⟨1,_⟩ => palette_2_127_1
    | ⟨2,_⟩ => palette_2_127_2
    | ⟨3,_⟩ => palette_2_127_3
    | ⟨4,_⟩ => palette_2_127_4
    | ⟨5,_⟩ => palette_2_127_5
    | ⟨6,_⟩ => palette_2_127_6
    | ⟨7,_⟩ => palette_2_127_7
    | ⟨8,_⟩ => palette_2_127_8
    | ⟨9,_⟩ => palette_2_127_9
    | ⟨10,_⟩ => palette_2_127_10
    | ⟨11,_⟩ => palette_2_127_11
    | ⟨12,_⟩ => palette_2_127_12
    | ⟨13,_⟩ => palette_2_127_13
    | ⟨14,_⟩ => palette_2_127_14
    | ⟨15,_⟩ => palette_2_127_15
    | ⟨16,_⟩ => palette_2_127_16
    | ⟨17,_⟩ => palette_2_127_17
    | ⟨18,_⟩ => palette_2_127_18
    | ⟨19,_⟩ => palette_2_127_19
    | ⟨20,_⟩ => palette_2_127_20
    | ⟨21,_⟩ => palette_2_127_21
    | ⟨22,_⟩ => palette_2_127_22
    | ⟨23,_⟩ => palette_2_127_23
    | ⟨24,_⟩ => palette_2_127_24
    | ⟨25,_⟩ => palette_2_127_25
    | ⟨26,_⟩ => palette_2_127_26

private theorem palette_2_170_0 : checkBlock 2 2 2 2 2 0 27 = true := by decide +kernel
private theorem palette_2_170_1 : checkBlock 2 2 2 2 2 27 27 = true := by decide +kernel
private theorem palette_2_170_2 : checkBlock 2 2 2 2 2 54 27 = true := by decide +kernel
private theorem palette_2_170_3 : checkBlock 2 2 2 2 2 81 27 = true := by decide +kernel
private theorem palette_2_170_4 : checkBlock 2 2 2 2 2 108 27 = true := by decide +kernel
private theorem palette_2_170_5 : checkBlock 2 2 2 2 2 135 27 = true := by decide +kernel
private theorem palette_2_170_6 : checkBlock 2 2 2 2 2 162 27 = true := by decide +kernel
private theorem palette_2_170_7 : checkBlock 2 2 2 2 2 189 27 = true := by decide +kernel
private theorem palette_2_170_8 : checkBlock 2 2 2 2 2 216 27 = true := by decide +kernel
private theorem palette_2_170_9 : checkBlock 2 2 2 2 2 243 27 = true := by decide +kernel
private theorem palette_2_170_10 : checkBlock 2 2 2 2 2 270 27 = true := by decide +kernel
private theorem palette_2_170_11 : checkBlock 2 2 2 2 2 297 27 = true := by decide +kernel
private theorem palette_2_170_12 : checkBlock 2 2 2 2 2 324 27 = true := by decide +kernel
private theorem palette_2_170_13 : checkBlock 2 2 2 2 2 351 27 = true := by decide +kernel
private theorem palette_2_170_14 : checkBlock 2 2 2 2 2 378 27 = true := by decide +kernel
private theorem palette_2_170_15 : checkBlock 2 2 2 2 2 405 27 = true := by decide +kernel
private theorem palette_2_170_16 : checkBlock 2 2 2 2 2 432 27 = true := by decide +kernel
private theorem palette_2_170_17 : checkBlock 2 2 2 2 2 459 27 = true := by decide +kernel
private theorem palette_2_170_18 : checkBlock 2 2 2 2 2 486 27 = true := by decide +kernel
private theorem palette_2_170_19 : checkBlock 2 2 2 2 2 513 27 = true := by decide +kernel
private theorem palette_2_170_20 : checkBlock 2 2 2 2 2 540 27 = true := by decide +kernel
private theorem palette_2_170_21 : checkBlock 2 2 2 2 2 567 27 = true := by decide +kernel
private theorem palette_2_170_22 : checkBlock 2 2 2 2 2 594 27 = true := by decide +kernel
private theorem palette_2_170_23 : checkBlock 2 2 2 2 2 621 27 = true := by decide +kernel
private theorem palette_2_170_24 : checkBlock 2 2 2 2 2 648 27 = true := by decide +kernel
private theorem palette_2_170_25 : checkBlock 2 2 2 2 2 675 27 = true := by decide +kernel
private theorem palette_2_170_26 : checkBlock 2 2 2 2 2 702 27 = true := by decide +kernel

private theorem palette_2_170 : checkPalette 2 170 = true := by
  change checkBlock 2 2 2 2 2 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_170_0
    | ⟨1,_⟩ => palette_2_170_1
    | ⟨2,_⟩ => palette_2_170_2
    | ⟨3,_⟩ => palette_2_170_3
    | ⟨4,_⟩ => palette_2_170_4
    | ⟨5,_⟩ => palette_2_170_5
    | ⟨6,_⟩ => palette_2_170_6
    | ⟨7,_⟩ => palette_2_170_7
    | ⟨8,_⟩ => palette_2_170_8
    | ⟨9,_⟩ => palette_2_170_9
    | ⟨10,_⟩ => palette_2_170_10
    | ⟨11,_⟩ => palette_2_170_11
    | ⟨12,_⟩ => palette_2_170_12
    | ⟨13,_⟩ => palette_2_170_13
    | ⟨14,_⟩ => palette_2_170_14
    | ⟨15,_⟩ => palette_2_170_15
    | ⟨16,_⟩ => palette_2_170_16
    | ⟨17,_⟩ => palette_2_170_17
    | ⟨18,_⟩ => palette_2_170_18
    | ⟨19,_⟩ => palette_2_170_19
    | ⟨20,_⟩ => palette_2_170_20
    | ⟨21,_⟩ => palette_2_170_21
    | ⟨22,_⟩ => palette_2_170_22
    | ⟨23,_⟩ => palette_2_170_23
    | ⟨24,_⟩ => palette_2_170_24
    | ⟨25,_⟩ => palette_2_170_25
    | ⟨26,_⟩ => palette_2_170_26

private theorem palette_2_171_0 : checkBlock 2 2 2 2 3 0 27 = true := by decide +kernel
private theorem palette_2_171_1 : checkBlock 2 2 2 2 3 27 27 = true := by decide +kernel
private theorem palette_2_171_2 : checkBlock 2 2 2 2 3 54 27 = true := by decide +kernel
private theorem palette_2_171_3 : checkBlock 2 2 2 2 3 81 27 = true := by decide +kernel
private theorem palette_2_171_4 : checkBlock 2 2 2 2 3 108 27 = true := by decide +kernel
private theorem palette_2_171_5 : checkBlock 2 2 2 2 3 135 27 = true := by decide +kernel
private theorem palette_2_171_6 : checkBlock 2 2 2 2 3 162 27 = true := by decide +kernel
private theorem palette_2_171_7 : checkBlock 2 2 2 2 3 189 27 = true := by decide +kernel
private theorem palette_2_171_8 : checkBlock 2 2 2 2 3 216 27 = true := by decide +kernel
private theorem palette_2_171_9 : checkBlock 2 2 2 2 3 243 27 = true := by decide +kernel
private theorem palette_2_171_10 : checkBlock 2 2 2 2 3 270 27 = true := by decide +kernel
private theorem palette_2_171_11 : checkBlock 2 2 2 2 3 297 27 = true := by decide +kernel
private theorem palette_2_171_12 : checkBlock 2 2 2 2 3 324 27 = true := by decide +kernel
private theorem palette_2_171_13 : checkBlock 2 2 2 2 3 351 27 = true := by decide +kernel
private theorem palette_2_171_14 : checkBlock 2 2 2 2 3 378 27 = true := by decide +kernel
private theorem palette_2_171_15 : checkBlock 2 2 2 2 3 405 27 = true := by decide +kernel
private theorem palette_2_171_16 : checkBlock 2 2 2 2 3 432 27 = true := by decide +kernel
private theorem palette_2_171_17 : checkBlock 2 2 2 2 3 459 27 = true := by decide +kernel
private theorem palette_2_171_18 : checkBlock 2 2 2 2 3 486 27 = true := by decide +kernel
private theorem palette_2_171_19 : checkBlock 2 2 2 2 3 513 27 = true := by decide +kernel
private theorem palette_2_171_20 : checkBlock 2 2 2 2 3 540 27 = true := by decide +kernel
private theorem palette_2_171_21 : checkBlock 2 2 2 2 3 567 27 = true := by decide +kernel
private theorem palette_2_171_22 : checkBlock 2 2 2 2 3 594 27 = true := by decide +kernel
private theorem palette_2_171_23 : checkBlock 2 2 2 2 3 621 27 = true := by decide +kernel
private theorem palette_2_171_24 : checkBlock 2 2 2 2 3 648 27 = true := by decide +kernel
private theorem palette_2_171_25 : checkBlock 2 2 2 2 3 675 27 = true := by decide +kernel
private theorem palette_2_171_26 : checkBlock 2 2 2 2 3 702 27 = true := by decide +kernel

private theorem palette_2_171 : checkPalette 2 171 = true := by
  change checkBlock 2 2 2 2 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_171_0
    | ⟨1,_⟩ => palette_2_171_1
    | ⟨2,_⟩ => palette_2_171_2
    | ⟨3,_⟩ => palette_2_171_3
    | ⟨4,_⟩ => palette_2_171_4
    | ⟨5,_⟩ => palette_2_171_5
    | ⟨6,_⟩ => palette_2_171_6
    | ⟨7,_⟩ => palette_2_171_7
    | ⟨8,_⟩ => palette_2_171_8
    | ⟨9,_⟩ => palette_2_171_9
    | ⟨10,_⟩ => palette_2_171_10
    | ⟨11,_⟩ => palette_2_171_11
    | ⟨12,_⟩ => palette_2_171_12
    | ⟨13,_⟩ => palette_2_171_13
    | ⟨14,_⟩ => palette_2_171_14
    | ⟨15,_⟩ => palette_2_171_15
    | ⟨16,_⟩ => palette_2_171_16
    | ⟨17,_⟩ => palette_2_171_17
    | ⟨18,_⟩ => palette_2_171_18
    | ⟨19,_⟩ => palette_2_171_19
    | ⟨20,_⟩ => palette_2_171_20
    | ⟨21,_⟩ => palette_2_171_21
    | ⟨22,_⟩ => palette_2_171_22
    | ⟨23,_⟩ => palette_2_171_23
    | ⟨24,_⟩ => palette_2_171_24
    | ⟨25,_⟩ => palette_2_171_25
    | ⟨26,_⟩ => palette_2_171_26

private theorem palette_2_175_0 : checkBlock 2 2 2 3 3 0 27 = true := by decide +kernel
private theorem palette_2_175_1 : checkBlock 2 2 2 3 3 27 27 = true := by decide +kernel
private theorem palette_2_175_2 : checkBlock 2 2 2 3 3 54 27 = true := by decide +kernel
private theorem palette_2_175_3 : checkBlock 2 2 2 3 3 81 27 = true := by decide +kernel
private theorem palette_2_175_4 : checkBlock 2 2 2 3 3 108 27 = true := by decide +kernel
private theorem palette_2_175_5 : checkBlock 2 2 2 3 3 135 27 = true := by decide +kernel
private theorem palette_2_175_6 : checkBlock 2 2 2 3 3 162 27 = true := by decide +kernel
private theorem palette_2_175_7 : checkBlock 2 2 2 3 3 189 27 = true := by decide +kernel
private theorem palette_2_175_8 : checkBlock 2 2 2 3 3 216 27 = true := by decide +kernel
private theorem palette_2_175_9 : checkBlock 2 2 2 3 3 243 27 = true := by decide +kernel
private theorem palette_2_175_10 : checkBlock 2 2 2 3 3 270 27 = true := by decide +kernel
private theorem palette_2_175_11 : checkBlock 2 2 2 3 3 297 27 = true := by decide +kernel
private theorem palette_2_175_12 : checkBlock 2 2 2 3 3 324 27 = true := by decide +kernel
private theorem palette_2_175_13 : checkBlock 2 2 2 3 3 351 27 = true := by decide +kernel
private theorem palette_2_175_14 : checkBlock 2 2 2 3 3 378 27 = true := by decide +kernel
private theorem palette_2_175_15 : checkBlock 2 2 2 3 3 405 27 = true := by decide +kernel
private theorem palette_2_175_16 : checkBlock 2 2 2 3 3 432 27 = true := by decide +kernel
private theorem palette_2_175_17 : checkBlock 2 2 2 3 3 459 27 = true := by decide +kernel
private theorem palette_2_175_18 : checkBlock 2 2 2 3 3 486 27 = true := by decide +kernel
private theorem palette_2_175_19 : checkBlock 2 2 2 3 3 513 27 = true := by decide +kernel
private theorem palette_2_175_20 : checkBlock 2 2 2 3 3 540 27 = true := by decide +kernel
private theorem palette_2_175_21 : checkBlock 2 2 2 3 3 567 27 = true := by decide +kernel
private theorem palette_2_175_22 : checkBlock 2 2 2 3 3 594 27 = true := by decide +kernel
private theorem palette_2_175_23 : checkBlock 2 2 2 3 3 621 27 = true := by decide +kernel
private theorem palette_2_175_24 : checkBlock 2 2 2 3 3 648 27 = true := by decide +kernel
private theorem palette_2_175_25 : checkBlock 2 2 2 3 3 675 27 = true := by decide +kernel
private theorem palette_2_175_26 : checkBlock 2 2 2 3 3 702 27 = true := by decide +kernel

private theorem palette_2_175 : checkPalette 2 175 = true := by
  change checkBlock 2 2 2 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_175_0
    | ⟨1,_⟩ => palette_2_175_1
    | ⟨2,_⟩ => palette_2_175_2
    | ⟨3,_⟩ => palette_2_175_3
    | ⟨4,_⟩ => palette_2_175_4
    | ⟨5,_⟩ => palette_2_175_5
    | ⟨6,_⟩ => palette_2_175_6
    | ⟨7,_⟩ => palette_2_175_7
    | ⟨8,_⟩ => palette_2_175_8
    | ⟨9,_⟩ => palette_2_175_9
    | ⟨10,_⟩ => palette_2_175_10
    | ⟨11,_⟩ => palette_2_175_11
    | ⟨12,_⟩ => palette_2_175_12
    | ⟨13,_⟩ => palette_2_175_13
    | ⟨14,_⟩ => palette_2_175_14
    | ⟨15,_⟩ => palette_2_175_15
    | ⟨16,_⟩ => palette_2_175_16
    | ⟨17,_⟩ => palette_2_175_17
    | ⟨18,_⟩ => palette_2_175_18
    | ⟨19,_⟩ => palette_2_175_19
    | ⟨20,_⟩ => palette_2_175_20
    | ⟨21,_⟩ => palette_2_175_21
    | ⟨22,_⟩ => palette_2_175_22
    | ⟨23,_⟩ => palette_2_175_23
    | ⟨24,_⟩ => palette_2_175_24
    | ⟨25,_⟩ => palette_2_175_25
    | ⟨26,_⟩ => palette_2_175_26

private theorem palette_2_191_0 : checkBlock 2 2 3 3 3 0 27 = true := by decide +kernel
private theorem palette_2_191_1 : checkBlock 2 2 3 3 3 27 27 = true := by decide +kernel
private theorem palette_2_191_2 : checkBlock 2 2 3 3 3 54 27 = true := by decide +kernel
private theorem palette_2_191_3 : checkBlock 2 2 3 3 3 81 27 = true := by decide +kernel
private theorem palette_2_191_4 : checkBlock 2 2 3 3 3 108 27 = true := by decide +kernel
private theorem palette_2_191_5 : checkBlock 2 2 3 3 3 135 27 = true := by decide +kernel
private theorem palette_2_191_6 : checkBlock 2 2 3 3 3 162 27 = true := by decide +kernel
private theorem palette_2_191_7 : checkBlock 2 2 3 3 3 189 27 = true := by decide +kernel
private theorem palette_2_191_8 : checkBlock 2 2 3 3 3 216 27 = true := by decide +kernel
private theorem palette_2_191_9 : checkBlock 2 2 3 3 3 243 27 = true := by decide +kernel
private theorem palette_2_191_10 : checkBlock 2 2 3 3 3 270 27 = true := by decide +kernel
private theorem palette_2_191_11 : checkBlock 2 2 3 3 3 297 27 = true := by decide +kernel
private theorem palette_2_191_12 : checkBlock 2 2 3 3 3 324 27 = true := by decide +kernel
private theorem palette_2_191_13 : checkBlock 2 2 3 3 3 351 27 = true := by decide +kernel
private theorem palette_2_191_14 : checkBlock 2 2 3 3 3 378 27 = true := by decide +kernel
private theorem palette_2_191_15 : checkBlock 2 2 3 3 3 405 27 = true := by decide +kernel
private theorem palette_2_191_16 : checkBlock 2 2 3 3 3 432 27 = true := by decide +kernel
private theorem palette_2_191_17 : checkBlock 2 2 3 3 3 459 27 = true := by decide +kernel
private theorem palette_2_191_18 : checkBlock 2 2 3 3 3 486 27 = true := by decide +kernel
private theorem palette_2_191_19 : checkBlock 2 2 3 3 3 513 27 = true := by decide +kernel
private theorem palette_2_191_20 : checkBlock 2 2 3 3 3 540 27 = true := by decide +kernel
private theorem palette_2_191_21 : checkBlock 2 2 3 3 3 567 27 = true := by decide +kernel
private theorem palette_2_191_22 : checkBlock 2 2 3 3 3 594 27 = true := by decide +kernel
private theorem palette_2_191_23 : checkBlock 2 2 3 3 3 621 27 = true := by decide +kernel
private theorem palette_2_191_24 : checkBlock 2 2 3 3 3 648 27 = true := by decide +kernel
private theorem palette_2_191_25 : checkBlock 2 2 3 3 3 675 27 = true := by decide +kernel
private theorem palette_2_191_26 : checkBlock 2 2 3 3 3 702 27 = true := by decide +kernel

private theorem palette_2_191 : checkPalette 2 191 = true := by
  change checkBlock 2 2 3 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_191_0
    | ⟨1,_⟩ => palette_2_191_1
    | ⟨2,_⟩ => palette_2_191_2
    | ⟨3,_⟩ => palette_2_191_3
    | ⟨4,_⟩ => palette_2_191_4
    | ⟨5,_⟩ => palette_2_191_5
    | ⟨6,_⟩ => palette_2_191_6
    | ⟨7,_⟩ => palette_2_191_7
    | ⟨8,_⟩ => palette_2_191_8
    | ⟨9,_⟩ => palette_2_191_9
    | ⟨10,_⟩ => palette_2_191_10
    | ⟨11,_⟩ => palette_2_191_11
    | ⟨12,_⟩ => palette_2_191_12
    | ⟨13,_⟩ => palette_2_191_13
    | ⟨14,_⟩ => palette_2_191_14
    | ⟨15,_⟩ => palette_2_191_15
    | ⟨16,_⟩ => palette_2_191_16
    | ⟨17,_⟩ => palette_2_191_17
    | ⟨18,_⟩ => palette_2_191_18
    | ⟨19,_⟩ => palette_2_191_19
    | ⟨20,_⟩ => palette_2_191_20
    | ⟨21,_⟩ => palette_2_191_21
    | ⟨22,_⟩ => palette_2_191_22
    | ⟨23,_⟩ => palette_2_191_23
    | ⟨24,_⟩ => palette_2_191_24
    | ⟨25,_⟩ => palette_2_191_25
    | ⟨26,_⟩ => palette_2_191_26

private theorem palette_2_255_0 : checkBlock 2 3 3 3 3 0 27 = true := by decide +kernel
private theorem palette_2_255_1 : checkBlock 2 3 3 3 3 27 27 = true := by decide +kernel
private theorem palette_2_255_2 : checkBlock 2 3 3 3 3 54 27 = true := by decide +kernel
private theorem palette_2_255_3 : checkBlock 2 3 3 3 3 81 27 = true := by decide +kernel
private theorem palette_2_255_4 : checkBlock 2 3 3 3 3 108 27 = true := by decide +kernel
private theorem palette_2_255_5 : checkBlock 2 3 3 3 3 135 27 = true := by decide +kernel
private theorem palette_2_255_6 : checkBlock 2 3 3 3 3 162 27 = true := by decide +kernel
private theorem palette_2_255_7 : checkBlock 2 3 3 3 3 189 27 = true := by decide +kernel
private theorem palette_2_255_8 : checkBlock 2 3 3 3 3 216 27 = true := by decide +kernel
private theorem palette_2_255_9 : checkBlock 2 3 3 3 3 243 27 = true := by decide +kernel
private theorem palette_2_255_10 : checkBlock 2 3 3 3 3 270 27 = true := by decide +kernel
private theorem palette_2_255_11 : checkBlock 2 3 3 3 3 297 27 = true := by decide +kernel
private theorem palette_2_255_12 : checkBlock 2 3 3 3 3 324 27 = true := by decide +kernel
private theorem palette_2_255_13 : checkBlock 2 3 3 3 3 351 27 = true := by decide +kernel
private theorem palette_2_255_14 : checkBlock 2 3 3 3 3 378 27 = true := by decide +kernel
private theorem palette_2_255_15 : checkBlock 2 3 3 3 3 405 27 = true := by decide +kernel
private theorem palette_2_255_16 : checkBlock 2 3 3 3 3 432 27 = true := by decide +kernel
private theorem palette_2_255_17 : checkBlock 2 3 3 3 3 459 27 = true := by decide +kernel
private theorem palette_2_255_18 : checkBlock 2 3 3 3 3 486 27 = true := by decide +kernel
private theorem palette_2_255_19 : checkBlock 2 3 3 3 3 513 27 = true := by decide +kernel
private theorem palette_2_255_20 : checkBlock 2 3 3 3 3 540 27 = true := by decide +kernel
private theorem palette_2_255_21 : checkBlock 2 3 3 3 3 567 27 = true := by decide +kernel
private theorem palette_2_255_22 : checkBlock 2 3 3 3 3 594 27 = true := by decide +kernel
private theorem palette_2_255_23 : checkBlock 2 3 3 3 3 621 27 = true := by decide +kernel
private theorem palette_2_255_24 : checkBlock 2 3 3 3 3 648 27 = true := by decide +kernel
private theorem palette_2_255_25 : checkBlock 2 3 3 3 3 675 27 = true := by decide +kernel
private theorem palette_2_255_26 : checkBlock 2 3 3 3 3 702 27 = true := by decide +kernel

private theorem palette_2_255 : checkPalette 2 255 = true := by
  change checkBlock 2 3 3 3 3 0 729 = true
  apply coverOrientations
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_2_255_0
    | ⟨1,_⟩ => palette_2_255_1
    | ⟨2,_⟩ => palette_2_255_2
    | ⟨3,_⟩ => palette_2_255_3
    | ⟨4,_⟩ => palette_2_255_4
    | ⟨5,_⟩ => palette_2_255_5
    | ⟨6,_⟩ => palette_2_255_6
    | ⟨7,_⟩ => palette_2_255_7
    | ⟨8,_⟩ => palette_2_255_8
    | ⟨9,_⟩ => palette_2_255_9
    | ⟨10,_⟩ => palette_2_255_10
    | ⟨11,_⟩ => palette_2_255_11
    | ⟨12,_⟩ => palette_2_255_12
    | ⟨13,_⟩ => palette_2_255_13
    | ⟨14,_⟩ => palette_2_255_14
    | ⟨15,_⟩ => palette_2_255_15
    | ⟨16,_⟩ => palette_2_255_16
    | ⟨17,_⟩ => palette_2_255_17
    | ⟨18,_⟩ => palette_2_255_18
    | ⟨19,_⟩ => palette_2_255_19
    | ⟨20,_⟩ => palette_2_255_20
    | ⟨21,_⟩ => palette_2_255_21
    | ⟨22,_⟩ => palette_2_255_22
    | ⟨23,_⟩ => palette_2_255_23
    | ⟨24,_⟩ => palette_2_255_24
    | ⟨25,_⟩ => palette_2_255_25
    | ⟨26,_⟩ => palette_2_255_26

private theorem paletteAll2 : ∀ p : Fin 256, checkPalette 2 p.val = true
  | ⟨0,_⟩ => palette_2_0
  | ⟨1,_⟩ => palette_2_1
  | ⟨2,_⟩ => palette_2_2
  | ⟨3,_⟩ => palette_2_3
  | ⟨4,_⟩ => by decide +kernel
  | ⟨5,_⟩ => palette_2_5
  | ⟨6,_⟩ => palette_2_6
  | ⟨7,_⟩ => palette_2_7
  | ⟨8,_⟩ => by decide +kernel
  | ⟨9,_⟩ => by decide +kernel
  | ⟨10,_⟩ => palette_2_10
  | ⟨11,_⟩ => palette_2_11
  | ⟨12,_⟩ => by decide +kernel
  | ⟨13,_⟩ => by decide +kernel
  | ⟨14,_⟩ => by decide +kernel
  | ⟨15,_⟩ => palette_2_15
  | ⟨16,_⟩ => by decide +kernel
  | ⟨17,_⟩ => by decide +kernel
  | ⟨18,_⟩ => by decide +kernel
  | ⟨19,_⟩ => by decide +kernel
  | ⟨20,_⟩ => by decide +kernel
  | ⟨21,_⟩ => by decide +kernel
  | ⟨22,_⟩ => palette_2_22
  | ⟨23,_⟩ => palette_2_23
  | ⟨24,_⟩ => by decide +kernel
  | ⟨25,_⟩ => by decide +kernel
  | ⟨26,_⟩ => palette_2_26
  | ⟨27,_⟩ => palette_2_27
  | ⟨28,_⟩ => by decide +kernel
  | ⟨29,_⟩ => by decide +kernel
  | ⟨30,_⟩ => by decide +kernel
  | ⟨31,_⟩ => palette_2_31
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
  | ⟨42,_⟩ => palette_2_42
  | ⟨43,_⟩ => palette_2_43
  | ⟨44,_⟩ => by decide +kernel
  | ⟨45,_⟩ => by decide +kernel
  | ⟨46,_⟩ => by decide +kernel
  | ⟨47,_⟩ => palette_2_47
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
  | ⟨63,_⟩ => palette_2_63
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
  | ⟨86,_⟩ => by decide +kernel
  | ⟨87,_⟩ => by decide +kernel
  | ⟨88,_⟩ => by decide +kernel
  | ⟨89,_⟩ => by decide +kernel
  | ⟨90,_⟩ => palette_2_90
  | ⟨91,_⟩ => palette_2_91
  | ⟨92,_⟩ => by decide +kernel
  | ⟨93,_⟩ => by decide +kernel
  | ⟨94,_⟩ => by decide +kernel
  | ⟨95,_⟩ => palette_2_95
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
  | ⟨106,_⟩ => palette_2_106
  | ⟨107,_⟩ => palette_2_107
  | ⟨108,_⟩ => by decide +kernel
  | ⟨109,_⟩ => by decide +kernel
  | ⟨110,_⟩ => by decide +kernel
  | ⟨111,_⟩ => palette_2_111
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
  | ⟨127,_⟩ => palette_2_127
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
  | ⟨170,_⟩ => palette_2_170
  | ⟨171,_⟩ => palette_2_171
  | ⟨172,_⟩ => by decide +kernel
  | ⟨173,_⟩ => by decide +kernel
  | ⟨174,_⟩ => by decide +kernel
  | ⟨175,_⟩ => palette_2_175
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
  | ⟨191,_⟩ => palette_2_191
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
  | ⟨255,_⟩ => palette_2_255

theorem pass_2 (b : Fin 16) : checkPaletteBlock 2 b.val = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.mem_range.mp hi
  exact paletteAll2 ⟨16*b.val+i,by omega⟩

end CH.CompromiseEleven.Flags
