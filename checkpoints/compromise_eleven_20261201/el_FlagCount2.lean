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
  apply checkPalette_of_full 2 0
  apply coverOrientations 2 0 0 0 0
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
    | ⟨n+27,h⟩ => by omega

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
  apply checkPalette_of_full 2 1
  apply coverOrientations 2 0 0 0 1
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
    | ⟨n+27,h⟩ => by omega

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
  apply checkPalette_of_full 2 2
  apply coverOrientations 2 0 0 0 2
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
    | ⟨n+27,h⟩ => by omega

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
  apply checkPalette_of_full 2 3
  apply coverOrientations 2 0 0 0 3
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
    | ⟨n+27,h⟩ => by omega

private theorem palette_2_4 : checkPalette 2 4 = true := by decide +kernel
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
  apply checkPalette_of_full 2 5
  apply coverOrientations 2 0 0 1 1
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
    | ⟨n+27,h⟩ => by omega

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
  apply checkPalette_of_full 2 6
  apply coverOrientations 2 0 0 1 2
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
    | ⟨n+27,h⟩ => by omega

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
  apply checkPalette_of_full 2 7
  apply coverOrientations 2 0 0 1 3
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
    | ⟨n+27,h⟩ => by omega

private theorem palette_2_8 : checkPalette 2 8 = true := by decide +kernel
private theorem palette_2_9 : checkPalette 2 9 = true := by decide +kernel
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
  apply checkPalette_of_full 2 10
  apply coverOrientations 2 0 0 2 2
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
    | ⟨n+27,h⟩ => by omega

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
  apply checkPalette_of_full 2 11
  apply coverOrientations 2 0 0 2 3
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
    | ⟨n+27,h⟩ => by omega

private theorem palette_2_12 : checkPalette 2 12 = true := by decide +kernel
private theorem palette_2_13 : checkPalette 2 13 = true := by decide +kernel
private theorem palette_2_14 : checkPalette 2 14 = true := by decide +kernel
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
  apply checkPalette_of_full 2 15
  apply coverOrientations 2 0 0 3 3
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
    | ⟨n+27,h⟩ => by omega

private theorem palette_2_16 : checkPalette 2 16 = true := by decide +kernel
private theorem palette_2_17 : checkPalette 2 17 = true := by decide +kernel
private theorem palette_2_18 : checkPalette 2 18 = true := by decide +kernel
private theorem palette_2_19 : checkPalette 2 19 = true := by decide +kernel
private theorem palette_2_20 : checkPalette 2 20 = true := by decide +kernel
private theorem palette_2_21 : checkPalette 2 21 = true := by decide +kernel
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
  apply checkPalette_of_full 2 22
  apply coverOrientations 2 0 1 1 2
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
    | ⟨n+27,h⟩ => by omega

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
  apply checkPalette_of_full 2 23
  apply coverOrientations 2 0 1 1 3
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
    | ⟨n+27,h⟩ => by omega

private theorem palette_2_24 : checkPalette 2 24 = true := by decide +kernel
private theorem palette_2_25 : checkPalette 2 25 = true := by decide +kernel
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
  apply checkPalette_of_full 2 26
  apply coverOrientations 2 0 1 2 2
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
    | ⟨n+27,h⟩ => by omega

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
  apply checkPalette_of_full 2 27
  apply coverOrientations 2 0 1 2 3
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
    | ⟨n+27,h⟩ => by omega

private theorem palette_2_28 : checkPalette 2 28 = true := by decide +kernel
private theorem palette_2_29 : checkPalette 2 29 = true := by decide +kernel
private theorem palette_2_30 : checkPalette 2 30 = true := by decide +kernel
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
  apply checkPalette_of_full 2 31
  apply coverOrientations 2 0 1 3 3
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
    | ⟨n+27,h⟩ => by omega

private theorem palette_2_32 : checkPalette 2 32 = true := by decide +kernel
private theorem palette_2_33 : checkPalette 2 33 = true := by decide +kernel
private theorem palette_2_34 : checkPalette 2 34 = true := by decide +kernel
private theorem palette_2_35 : checkPalette 2 35 = true := by decide +kernel
private theorem palette_2_36 : checkPalette 2 36 = true := by decide +kernel
private theorem palette_2_37 : checkPalette 2 37 = true := by decide +kernel
private theorem palette_2_38 : checkPalette 2 38 = true := by decide +kernel
private theorem palette_2_39 : checkPalette 2 39 = true := by decide +kernel
private theorem palette_2_40 : checkPalette 2 40 = true := by decide +kernel
private theorem palette_2_41 : checkPalette 2 41 = true := by decide +kernel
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
  apply checkPalette_of_full 2 42
  apply coverOrientations 2 0 2 2 2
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
    | ⟨n+27,h⟩ => by omega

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
  apply checkPalette_of_full 2 43
  apply coverOrientations 2 0 2 2 3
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
    | ⟨n+27,h⟩ => by omega

private theorem palette_2_44 : checkPalette 2 44 = true := by decide +kernel
private theorem palette_2_45 : checkPalette 2 45 = true := by decide +kernel
private theorem palette_2_46 : checkPalette 2 46 = true := by decide +kernel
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
  apply checkPalette_of_full 2 47
  apply coverOrientations 2 0 2 3 3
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
    | ⟨n+27,h⟩ => by omega

private theorem palette_2_48 : checkPalette 2 48 = true := by decide +kernel
private theorem palette_2_49 : checkPalette 2 49 = true := by decide +kernel
private theorem palette_2_50 : checkPalette 2 50 = true := by decide +kernel
private theorem palette_2_51 : checkPalette 2 51 = true := by decide +kernel
private theorem palette_2_52 : checkPalette 2 52 = true := by decide +kernel
private theorem palette_2_53 : checkPalette 2 53 = true := by decide +kernel
private theorem palette_2_54 : checkPalette 2 54 = true := by decide +kernel
private theorem palette_2_55 : checkPalette 2 55 = true := by decide +kernel
private theorem palette_2_56 : checkPalette 2 56 = true := by decide +kernel
private theorem palette_2_57 : checkPalette 2 57 = true := by decide +kernel
private theorem palette_2_58 : checkPalette 2 58 = true := by decide +kernel
private theorem palette_2_59 : checkPalette 2 59 = true := by decide +kernel
private theorem palette_2_60 : checkPalette 2 60 = true := by decide +kernel
private theorem palette_2_61 : checkPalette 2 61 = true := by decide +kernel
private theorem palette_2_62 : checkPalette 2 62 = true := by decide +kernel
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
  apply checkPalette_of_full 2 63
  apply coverOrientations 2 0 3 3 3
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
    | ⟨n+27,h⟩ => by omega

private theorem palette_2_64 : checkPalette 2 64 = true := by decide +kernel
private theorem palette_2_65 : checkPalette 2 65 = true := by decide +kernel
private theorem palette_2_66 : checkPalette 2 66 = true := by decide +kernel
private theorem palette_2_67 : checkPalette 2 67 = true := by decide +kernel
private theorem palette_2_68 : checkPalette 2 68 = true := by decide +kernel
private theorem palette_2_69 : checkPalette 2 69 = true := by decide +kernel
private theorem palette_2_70 : checkPalette 2 70 = true := by decide +kernel
private theorem palette_2_71 : checkPalette 2 71 = true := by decide +kernel
private theorem palette_2_72 : checkPalette 2 72 = true := by decide +kernel
private theorem palette_2_73 : checkPalette 2 73 = true := by decide +kernel
private theorem palette_2_74 : checkPalette 2 74 = true := by decide +kernel
private theorem palette_2_75 : checkPalette 2 75 = true := by decide +kernel
private theorem palette_2_76 : checkPalette 2 76 = true := by decide +kernel
private theorem palette_2_77 : checkPalette 2 77 = true := by decide +kernel
private theorem palette_2_78 : checkPalette 2 78 = true := by decide +kernel
private theorem palette_2_79 : checkPalette 2 79 = true := by decide +kernel
private theorem palette_2_80 : checkPalette 2 80 = true := by decide +kernel
private theorem palette_2_81 : checkPalette 2 81 = true := by decide +kernel
private theorem palette_2_82 : checkPalette 2 82 = true := by decide +kernel
private theorem palette_2_83 : checkPalette 2 83 = true := by decide +kernel
private theorem palette_2_84 : checkPalette 2 84 = true := by decide +kernel
private theorem palette_2_85 : checkPalette 2 85 = true := by decide +kernel
private theorem palette_2_86 : checkPalette 2 86 = true := by decide +kernel
private theorem palette_2_87 : checkPalette 2 87 = true := by decide +kernel
private theorem palette_2_88 : checkPalette 2 88 = true := by decide +kernel
private theorem palette_2_89 : checkPalette 2 89 = true := by decide +kernel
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
  apply checkPalette_of_full 2 90
  apply coverOrientations 2 1 1 2 2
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
    | ⟨n+27,h⟩ => by omega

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
  apply checkPalette_of_full 2 91
  apply coverOrientations 2 1 1 2 3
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
    | ⟨n+27,h⟩ => by omega

private theorem palette_2_92 : checkPalette 2 92 = true := by decide +kernel
private theorem palette_2_93 : checkPalette 2 93 = true := by decide +kernel
private theorem palette_2_94 : checkPalette 2 94 = true := by decide +kernel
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
  apply checkPalette_of_full 2 95
  apply coverOrientations 2 1 1 3 3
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
    | ⟨n+27,h⟩ => by omega

private theorem palette_2_96 : checkPalette 2 96 = true := by decide +kernel
private theorem palette_2_97 : checkPalette 2 97 = true := by decide +kernel
private theorem palette_2_98 : checkPalette 2 98 = true := by decide +kernel
private theorem palette_2_99 : checkPalette 2 99 = true := by decide +kernel
private theorem palette_2_100 : checkPalette 2 100 = true := by decide +kernel
private theorem palette_2_101 : checkPalette 2 101 = true := by decide +kernel
private theorem palette_2_102 : checkPalette 2 102 = true := by decide +kernel
private theorem palette_2_103 : checkPalette 2 103 = true := by decide +kernel
private theorem palette_2_104 : checkPalette 2 104 = true := by decide +kernel
private theorem palette_2_105 : checkPalette 2 105 = true := by decide +kernel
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
  apply checkPalette_of_full 2 106
  apply coverOrientations 2 1 2 2 2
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
    | ⟨n+27,h⟩ => by omega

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
  apply checkPalette_of_full 2 107
  apply coverOrientations 2 1 2 2 3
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
    | ⟨n+27,h⟩ => by omega

private theorem palette_2_108 : checkPalette 2 108 = true := by decide +kernel
private theorem palette_2_109 : checkPalette 2 109 = true := by decide +kernel
private theorem palette_2_110 : checkPalette 2 110 = true := by decide +kernel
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
  apply checkPalette_of_full 2 111
  apply coverOrientations 2 1 2 3 3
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
    | ⟨n+27,h⟩ => by omega

private theorem palette_2_112 : checkPalette 2 112 = true := by decide +kernel
private theorem palette_2_113 : checkPalette 2 113 = true := by decide +kernel
private theorem palette_2_114 : checkPalette 2 114 = true := by decide +kernel
private theorem palette_2_115 : checkPalette 2 115 = true := by decide +kernel
private theorem palette_2_116 : checkPalette 2 116 = true := by decide +kernel
private theorem palette_2_117 : checkPalette 2 117 = true := by decide +kernel
private theorem palette_2_118 : checkPalette 2 118 = true := by decide +kernel
private theorem palette_2_119 : checkPalette 2 119 = true := by decide +kernel
private theorem palette_2_120 : checkPalette 2 120 = true := by decide +kernel
private theorem palette_2_121 : checkPalette 2 121 = true := by decide +kernel
private theorem palette_2_122 : checkPalette 2 122 = true := by decide +kernel
private theorem palette_2_123 : checkPalette 2 123 = true := by decide +kernel
private theorem palette_2_124 : checkPalette 2 124 = true := by decide +kernel
private theorem palette_2_125 : checkPalette 2 125 = true := by decide +kernel
private theorem palette_2_126 : checkPalette 2 126 = true := by decide +kernel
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
  apply checkPalette_of_full 2 127
  apply coverOrientations 2 1 3 3 3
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
    | ⟨n+27,h⟩ => by omega

private theorem palette_2_128 : checkPalette 2 128 = true := by decide +kernel
private theorem palette_2_129 : checkPalette 2 129 = true := by decide +kernel
private theorem palette_2_130 : checkPalette 2 130 = true := by decide +kernel
private theorem palette_2_131 : checkPalette 2 131 = true := by decide +kernel
private theorem palette_2_132 : checkPalette 2 132 = true := by decide +kernel
private theorem palette_2_133 : checkPalette 2 133 = true := by decide +kernel
private theorem palette_2_134 : checkPalette 2 134 = true := by decide +kernel
private theorem palette_2_135 : checkPalette 2 135 = true := by decide +kernel
private theorem palette_2_136 : checkPalette 2 136 = true := by decide +kernel
private theorem palette_2_137 : checkPalette 2 137 = true := by decide +kernel
private theorem palette_2_138 : checkPalette 2 138 = true := by decide +kernel
private theorem palette_2_139 : checkPalette 2 139 = true := by decide +kernel
private theorem palette_2_140 : checkPalette 2 140 = true := by decide +kernel
private theorem palette_2_141 : checkPalette 2 141 = true := by decide +kernel
private theorem palette_2_142 : checkPalette 2 142 = true := by decide +kernel
private theorem palette_2_143 : checkPalette 2 143 = true := by decide +kernel
private theorem palette_2_144 : checkPalette 2 144 = true := by decide +kernel
private theorem palette_2_145 : checkPalette 2 145 = true := by decide +kernel
private theorem palette_2_146 : checkPalette 2 146 = true := by decide +kernel
private theorem palette_2_147 : checkPalette 2 147 = true := by decide +kernel
private theorem palette_2_148 : checkPalette 2 148 = true := by decide +kernel
private theorem palette_2_149 : checkPalette 2 149 = true := by decide +kernel
private theorem palette_2_150 : checkPalette 2 150 = true := by decide +kernel
private theorem palette_2_151 : checkPalette 2 151 = true := by decide +kernel
private theorem palette_2_152 : checkPalette 2 152 = true := by decide +kernel
private theorem palette_2_153 : checkPalette 2 153 = true := by decide +kernel
private theorem palette_2_154 : checkPalette 2 154 = true := by decide +kernel
private theorem palette_2_155 : checkPalette 2 155 = true := by decide +kernel
private theorem palette_2_156 : checkPalette 2 156 = true := by decide +kernel
private theorem palette_2_157 : checkPalette 2 157 = true := by decide +kernel
private theorem palette_2_158 : checkPalette 2 158 = true := by decide +kernel
private theorem palette_2_159 : checkPalette 2 159 = true := by decide +kernel
private theorem palette_2_160 : checkPalette 2 160 = true := by decide +kernel
private theorem palette_2_161 : checkPalette 2 161 = true := by decide +kernel
private theorem palette_2_162 : checkPalette 2 162 = true := by decide +kernel
private theorem palette_2_163 : checkPalette 2 163 = true := by decide +kernel
private theorem palette_2_164 : checkPalette 2 164 = true := by decide +kernel
private theorem palette_2_165 : checkPalette 2 165 = true := by decide +kernel
private theorem palette_2_166 : checkPalette 2 166 = true := by decide +kernel
private theorem palette_2_167 : checkPalette 2 167 = true := by decide +kernel
private theorem palette_2_168 : checkPalette 2 168 = true := by decide +kernel
private theorem palette_2_169 : checkPalette 2 169 = true := by decide +kernel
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
  apply checkPalette_of_full 2 170
  apply coverOrientations 2 2 2 2 2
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
    | ⟨n+27,h⟩ => by omega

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
  apply checkPalette_of_full 2 171
  apply coverOrientations 2 2 2 2 3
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
    | ⟨n+27,h⟩ => by omega

private theorem palette_2_172 : checkPalette 2 172 = true := by decide +kernel
private theorem palette_2_173 : checkPalette 2 173 = true := by decide +kernel
private theorem palette_2_174 : checkPalette 2 174 = true := by decide +kernel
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
  apply checkPalette_of_full 2 175
  apply coverOrientations 2 2 2 3 3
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
    | ⟨n+27,h⟩ => by omega

private theorem palette_2_176 : checkPalette 2 176 = true := by decide +kernel
private theorem palette_2_177 : checkPalette 2 177 = true := by decide +kernel
private theorem palette_2_178 : checkPalette 2 178 = true := by decide +kernel
private theorem palette_2_179 : checkPalette 2 179 = true := by decide +kernel
private theorem palette_2_180 : checkPalette 2 180 = true := by decide +kernel
private theorem palette_2_181 : checkPalette 2 181 = true := by decide +kernel
private theorem palette_2_182 : checkPalette 2 182 = true := by decide +kernel
private theorem palette_2_183 : checkPalette 2 183 = true := by decide +kernel
private theorem palette_2_184 : checkPalette 2 184 = true := by decide +kernel
private theorem palette_2_185 : checkPalette 2 185 = true := by decide +kernel
private theorem palette_2_186 : checkPalette 2 186 = true := by decide +kernel
private theorem palette_2_187 : checkPalette 2 187 = true := by decide +kernel
private theorem palette_2_188 : checkPalette 2 188 = true := by decide +kernel
private theorem palette_2_189 : checkPalette 2 189 = true := by decide +kernel
private theorem palette_2_190 : checkPalette 2 190 = true := by decide +kernel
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
  apply checkPalette_of_full 2 191
  apply coverOrientations 2 2 3 3 3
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
    | ⟨n+27,h⟩ => by omega

private theorem palette_2_192 : checkPalette 2 192 = true := by decide +kernel
private theorem palette_2_193 : checkPalette 2 193 = true := by decide +kernel
private theorem palette_2_194 : checkPalette 2 194 = true := by decide +kernel
private theorem palette_2_195 : checkPalette 2 195 = true := by decide +kernel
private theorem palette_2_196 : checkPalette 2 196 = true := by decide +kernel
private theorem palette_2_197 : checkPalette 2 197 = true := by decide +kernel
private theorem palette_2_198 : checkPalette 2 198 = true := by decide +kernel
private theorem palette_2_199 : checkPalette 2 199 = true := by decide +kernel
private theorem palette_2_200 : checkPalette 2 200 = true := by decide +kernel
private theorem palette_2_201 : checkPalette 2 201 = true := by decide +kernel
private theorem palette_2_202 : checkPalette 2 202 = true := by decide +kernel
private theorem palette_2_203 : checkPalette 2 203 = true := by decide +kernel
private theorem palette_2_204 : checkPalette 2 204 = true := by decide +kernel
private theorem palette_2_205 : checkPalette 2 205 = true := by decide +kernel
private theorem palette_2_206 : checkPalette 2 206 = true := by decide +kernel
private theorem palette_2_207 : checkPalette 2 207 = true := by decide +kernel
private theorem palette_2_208 : checkPalette 2 208 = true := by decide +kernel
private theorem palette_2_209 : checkPalette 2 209 = true := by decide +kernel
private theorem palette_2_210 : checkPalette 2 210 = true := by decide +kernel
private theorem palette_2_211 : checkPalette 2 211 = true := by decide +kernel
private theorem palette_2_212 : checkPalette 2 212 = true := by decide +kernel
private theorem palette_2_213 : checkPalette 2 213 = true := by decide +kernel
private theorem palette_2_214 : checkPalette 2 214 = true := by decide +kernel
private theorem palette_2_215 : checkPalette 2 215 = true := by decide +kernel
private theorem palette_2_216 : checkPalette 2 216 = true := by decide +kernel
private theorem palette_2_217 : checkPalette 2 217 = true := by decide +kernel
private theorem palette_2_218 : checkPalette 2 218 = true := by decide +kernel
private theorem palette_2_219 : checkPalette 2 219 = true := by decide +kernel
private theorem palette_2_220 : checkPalette 2 220 = true := by decide +kernel
private theorem palette_2_221 : checkPalette 2 221 = true := by decide +kernel
private theorem palette_2_222 : checkPalette 2 222 = true := by decide +kernel
private theorem palette_2_223 : checkPalette 2 223 = true := by decide +kernel
private theorem palette_2_224 : checkPalette 2 224 = true := by decide +kernel
private theorem palette_2_225 : checkPalette 2 225 = true := by decide +kernel
private theorem palette_2_226 : checkPalette 2 226 = true := by decide +kernel
private theorem palette_2_227 : checkPalette 2 227 = true := by decide +kernel
private theorem palette_2_228 : checkPalette 2 228 = true := by decide +kernel
private theorem palette_2_229 : checkPalette 2 229 = true := by decide +kernel
private theorem palette_2_230 : checkPalette 2 230 = true := by decide +kernel
private theorem palette_2_231 : checkPalette 2 231 = true := by decide +kernel
private theorem palette_2_232 : checkPalette 2 232 = true := by decide +kernel
private theorem palette_2_233 : checkPalette 2 233 = true := by decide +kernel
private theorem palette_2_234 : checkPalette 2 234 = true := by decide +kernel
private theorem palette_2_235 : checkPalette 2 235 = true := by decide +kernel
private theorem palette_2_236 : checkPalette 2 236 = true := by decide +kernel
private theorem palette_2_237 : checkPalette 2 237 = true := by decide +kernel
private theorem palette_2_238 : checkPalette 2 238 = true := by decide +kernel
private theorem palette_2_239 : checkPalette 2 239 = true := by decide +kernel
private theorem palette_2_240 : checkPalette 2 240 = true := by decide +kernel
private theorem palette_2_241 : checkPalette 2 241 = true := by decide +kernel
private theorem palette_2_242 : checkPalette 2 242 = true := by decide +kernel
private theorem palette_2_243 : checkPalette 2 243 = true := by decide +kernel
private theorem palette_2_244 : checkPalette 2 244 = true := by decide +kernel
private theorem palette_2_245 : checkPalette 2 245 = true := by decide +kernel
private theorem palette_2_246 : checkPalette 2 246 = true := by decide +kernel
private theorem palette_2_247 : checkPalette 2 247 = true := by decide +kernel
private theorem palette_2_248 : checkPalette 2 248 = true := by decide +kernel
private theorem palette_2_249 : checkPalette 2 249 = true := by decide +kernel
private theorem palette_2_250 : checkPalette 2 250 = true := by decide +kernel
private theorem palette_2_251 : checkPalette 2 251 = true := by decide +kernel
private theorem palette_2_252 : checkPalette 2 252 = true := by decide +kernel
private theorem palette_2_253 : checkPalette 2 253 = true := by decide +kernel
private theorem palette_2_254 : checkPalette 2 254 = true := by decide +kernel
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
  apply checkPalette_of_full 2 255
  apply coverOrientations 2 3 3 3 3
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
    | ⟨n+27,h⟩ => by omega

private theorem paletteAll2 : ∀ p : Fin 256, checkPalette 2 p.val = true
  | ⟨0,_⟩ => palette_2_0
  | ⟨1,_⟩ => palette_2_1
  | ⟨2,_⟩ => palette_2_2
  | ⟨3,_⟩ => palette_2_3
  | ⟨4,_⟩ => palette_2_4
  | ⟨5,_⟩ => palette_2_5
  | ⟨6,_⟩ => palette_2_6
  | ⟨7,_⟩ => palette_2_7
  | ⟨8,_⟩ => palette_2_8
  | ⟨9,_⟩ => palette_2_9
  | ⟨10,_⟩ => palette_2_10
  | ⟨11,_⟩ => palette_2_11
  | ⟨12,_⟩ => palette_2_12
  | ⟨13,_⟩ => palette_2_13
  | ⟨14,_⟩ => palette_2_14
  | ⟨15,_⟩ => palette_2_15
  | ⟨16,_⟩ => palette_2_16
  | ⟨17,_⟩ => palette_2_17
  | ⟨18,_⟩ => palette_2_18
  | ⟨19,_⟩ => palette_2_19
  | ⟨20,_⟩ => palette_2_20
  | ⟨21,_⟩ => palette_2_21
  | ⟨22,_⟩ => palette_2_22
  | ⟨23,_⟩ => palette_2_23
  | ⟨24,_⟩ => palette_2_24
  | ⟨25,_⟩ => palette_2_25
  | ⟨26,_⟩ => palette_2_26
  | ⟨27,_⟩ => palette_2_27
  | ⟨28,_⟩ => palette_2_28
  | ⟨29,_⟩ => palette_2_29
  | ⟨30,_⟩ => palette_2_30
  | ⟨31,_⟩ => palette_2_31
  | ⟨32,_⟩ => palette_2_32
  | ⟨33,_⟩ => palette_2_33
  | ⟨34,_⟩ => palette_2_34
  | ⟨35,_⟩ => palette_2_35
  | ⟨36,_⟩ => palette_2_36
  | ⟨37,_⟩ => palette_2_37
  | ⟨38,_⟩ => palette_2_38
  | ⟨39,_⟩ => palette_2_39
  | ⟨40,_⟩ => palette_2_40
  | ⟨41,_⟩ => palette_2_41
  | ⟨42,_⟩ => palette_2_42
  | ⟨43,_⟩ => palette_2_43
  | ⟨44,_⟩ => palette_2_44
  | ⟨45,_⟩ => palette_2_45
  | ⟨46,_⟩ => palette_2_46
  | ⟨47,_⟩ => palette_2_47
  | ⟨48,_⟩ => palette_2_48
  | ⟨49,_⟩ => palette_2_49
  | ⟨50,_⟩ => palette_2_50
  | ⟨51,_⟩ => palette_2_51
  | ⟨52,_⟩ => palette_2_52
  | ⟨53,_⟩ => palette_2_53
  | ⟨54,_⟩ => palette_2_54
  | ⟨55,_⟩ => palette_2_55
  | ⟨56,_⟩ => palette_2_56
  | ⟨57,_⟩ => palette_2_57
  | ⟨58,_⟩ => palette_2_58
  | ⟨59,_⟩ => palette_2_59
  | ⟨60,_⟩ => palette_2_60
  | ⟨61,_⟩ => palette_2_61
  | ⟨62,_⟩ => palette_2_62
  | ⟨63,_⟩ => palette_2_63
  | ⟨64,_⟩ => palette_2_64
  | ⟨65,_⟩ => palette_2_65
  | ⟨66,_⟩ => palette_2_66
  | ⟨67,_⟩ => palette_2_67
  | ⟨68,_⟩ => palette_2_68
  | ⟨69,_⟩ => palette_2_69
  | ⟨70,_⟩ => palette_2_70
  | ⟨71,_⟩ => palette_2_71
  | ⟨72,_⟩ => palette_2_72
  | ⟨73,_⟩ => palette_2_73
  | ⟨74,_⟩ => palette_2_74
  | ⟨75,_⟩ => palette_2_75
  | ⟨76,_⟩ => palette_2_76
  | ⟨77,_⟩ => palette_2_77
  | ⟨78,_⟩ => palette_2_78
  | ⟨79,_⟩ => palette_2_79
  | ⟨80,_⟩ => palette_2_80
  | ⟨81,_⟩ => palette_2_81
  | ⟨82,_⟩ => palette_2_82
  | ⟨83,_⟩ => palette_2_83
  | ⟨84,_⟩ => palette_2_84
  | ⟨85,_⟩ => palette_2_85
  | ⟨86,_⟩ => palette_2_86
  | ⟨87,_⟩ => palette_2_87
  | ⟨88,_⟩ => palette_2_88
  | ⟨89,_⟩ => palette_2_89
  | ⟨90,_⟩ => palette_2_90
  | ⟨91,_⟩ => palette_2_91
  | ⟨92,_⟩ => palette_2_92
  | ⟨93,_⟩ => palette_2_93
  | ⟨94,_⟩ => palette_2_94
  | ⟨95,_⟩ => palette_2_95
  | ⟨96,_⟩ => palette_2_96
  | ⟨97,_⟩ => palette_2_97
  | ⟨98,_⟩ => palette_2_98
  | ⟨99,_⟩ => palette_2_99
  | ⟨100,_⟩ => palette_2_100
  | ⟨101,_⟩ => palette_2_101
  | ⟨102,_⟩ => palette_2_102
  | ⟨103,_⟩ => palette_2_103
  | ⟨104,_⟩ => palette_2_104
  | ⟨105,_⟩ => palette_2_105
  | ⟨106,_⟩ => palette_2_106
  | ⟨107,_⟩ => palette_2_107
  | ⟨108,_⟩ => palette_2_108
  | ⟨109,_⟩ => palette_2_109
  | ⟨110,_⟩ => palette_2_110
  | ⟨111,_⟩ => palette_2_111
  | ⟨112,_⟩ => palette_2_112
  | ⟨113,_⟩ => palette_2_113
  | ⟨114,_⟩ => palette_2_114
  | ⟨115,_⟩ => palette_2_115
  | ⟨116,_⟩ => palette_2_116
  | ⟨117,_⟩ => palette_2_117
  | ⟨118,_⟩ => palette_2_118
  | ⟨119,_⟩ => palette_2_119
  | ⟨120,_⟩ => palette_2_120
  | ⟨121,_⟩ => palette_2_121
  | ⟨122,_⟩ => palette_2_122
  | ⟨123,_⟩ => palette_2_123
  | ⟨124,_⟩ => palette_2_124
  | ⟨125,_⟩ => palette_2_125
  | ⟨126,_⟩ => palette_2_126
  | ⟨127,_⟩ => palette_2_127
  | ⟨128,_⟩ => palette_2_128
  | ⟨129,_⟩ => palette_2_129
  | ⟨130,_⟩ => palette_2_130
  | ⟨131,_⟩ => palette_2_131
  | ⟨132,_⟩ => palette_2_132
  | ⟨133,_⟩ => palette_2_133
  | ⟨134,_⟩ => palette_2_134
  | ⟨135,_⟩ => palette_2_135
  | ⟨136,_⟩ => palette_2_136
  | ⟨137,_⟩ => palette_2_137
  | ⟨138,_⟩ => palette_2_138
  | ⟨139,_⟩ => palette_2_139
  | ⟨140,_⟩ => palette_2_140
  | ⟨141,_⟩ => palette_2_141
  | ⟨142,_⟩ => palette_2_142
  | ⟨143,_⟩ => palette_2_143
  | ⟨144,_⟩ => palette_2_144
  | ⟨145,_⟩ => palette_2_145
  | ⟨146,_⟩ => palette_2_146
  | ⟨147,_⟩ => palette_2_147
  | ⟨148,_⟩ => palette_2_148
  | ⟨149,_⟩ => palette_2_149
  | ⟨150,_⟩ => palette_2_150
  | ⟨151,_⟩ => palette_2_151
  | ⟨152,_⟩ => palette_2_152
  | ⟨153,_⟩ => palette_2_153
  | ⟨154,_⟩ => palette_2_154
  | ⟨155,_⟩ => palette_2_155
  | ⟨156,_⟩ => palette_2_156
  | ⟨157,_⟩ => palette_2_157
  | ⟨158,_⟩ => palette_2_158
  | ⟨159,_⟩ => palette_2_159
  | ⟨160,_⟩ => palette_2_160
  | ⟨161,_⟩ => palette_2_161
  | ⟨162,_⟩ => palette_2_162
  | ⟨163,_⟩ => palette_2_163
  | ⟨164,_⟩ => palette_2_164
  | ⟨165,_⟩ => palette_2_165
  | ⟨166,_⟩ => palette_2_166
  | ⟨167,_⟩ => palette_2_167
  | ⟨168,_⟩ => palette_2_168
  | ⟨169,_⟩ => palette_2_169
  | ⟨170,_⟩ => palette_2_170
  | ⟨171,_⟩ => palette_2_171
  | ⟨172,_⟩ => palette_2_172
  | ⟨173,_⟩ => palette_2_173
  | ⟨174,_⟩ => palette_2_174
  | ⟨175,_⟩ => palette_2_175
  | ⟨176,_⟩ => palette_2_176
  | ⟨177,_⟩ => palette_2_177
  | ⟨178,_⟩ => palette_2_178
  | ⟨179,_⟩ => palette_2_179
  | ⟨180,_⟩ => palette_2_180
  | ⟨181,_⟩ => palette_2_181
  | ⟨182,_⟩ => palette_2_182
  | ⟨183,_⟩ => palette_2_183
  | ⟨184,_⟩ => palette_2_184
  | ⟨185,_⟩ => palette_2_185
  | ⟨186,_⟩ => palette_2_186
  | ⟨187,_⟩ => palette_2_187
  | ⟨188,_⟩ => palette_2_188
  | ⟨189,_⟩ => palette_2_189
  | ⟨190,_⟩ => palette_2_190
  | ⟨191,_⟩ => palette_2_191
  | ⟨192,_⟩ => palette_2_192
  | ⟨193,_⟩ => palette_2_193
  | ⟨194,_⟩ => palette_2_194
  | ⟨195,_⟩ => palette_2_195
  | ⟨196,_⟩ => palette_2_196
  | ⟨197,_⟩ => palette_2_197
  | ⟨198,_⟩ => palette_2_198
  | ⟨199,_⟩ => palette_2_199
  | ⟨200,_⟩ => palette_2_200
  | ⟨201,_⟩ => palette_2_201
  | ⟨202,_⟩ => palette_2_202
  | ⟨203,_⟩ => palette_2_203
  | ⟨204,_⟩ => palette_2_204
  | ⟨205,_⟩ => palette_2_205
  | ⟨206,_⟩ => palette_2_206
  | ⟨207,_⟩ => palette_2_207
  | ⟨208,_⟩ => palette_2_208
  | ⟨209,_⟩ => palette_2_209
  | ⟨210,_⟩ => palette_2_210
  | ⟨211,_⟩ => palette_2_211
  | ⟨212,_⟩ => palette_2_212
  | ⟨213,_⟩ => palette_2_213
  | ⟨214,_⟩ => palette_2_214
  | ⟨215,_⟩ => palette_2_215
  | ⟨216,_⟩ => palette_2_216
  | ⟨217,_⟩ => palette_2_217
  | ⟨218,_⟩ => palette_2_218
  | ⟨219,_⟩ => palette_2_219
  | ⟨220,_⟩ => palette_2_220
  | ⟨221,_⟩ => palette_2_221
  | ⟨222,_⟩ => palette_2_222
  | ⟨223,_⟩ => palette_2_223
  | ⟨224,_⟩ => palette_2_224
  | ⟨225,_⟩ => palette_2_225
  | ⟨226,_⟩ => palette_2_226
  | ⟨227,_⟩ => palette_2_227
  | ⟨228,_⟩ => palette_2_228
  | ⟨229,_⟩ => palette_2_229
  | ⟨230,_⟩ => palette_2_230
  | ⟨231,_⟩ => palette_2_231
  | ⟨232,_⟩ => palette_2_232
  | ⟨233,_⟩ => palette_2_233
  | ⟨234,_⟩ => palette_2_234
  | ⟨235,_⟩ => palette_2_235
  | ⟨236,_⟩ => palette_2_236
  | ⟨237,_⟩ => palette_2_237
  | ⟨238,_⟩ => palette_2_238
  | ⟨239,_⟩ => palette_2_239
  | ⟨240,_⟩ => palette_2_240
  | ⟨241,_⟩ => palette_2_241
  | ⟨242,_⟩ => palette_2_242
  | ⟨243,_⟩ => palette_2_243
  | ⟨244,_⟩ => palette_2_244
  | ⟨245,_⟩ => palette_2_245
  | ⟨246,_⟩ => palette_2_246
  | ⟨247,_⟩ => palette_2_247
  | ⟨248,_⟩ => palette_2_248
  | ⟨249,_⟩ => palette_2_249
  | ⟨250,_⟩ => palette_2_250
  | ⟨251,_⟩ => palette_2_251
  | ⟨252,_⟩ => palette_2_252
  | ⟨253,_⟩ => palette_2_253
  | ⟨254,_⟩ => palette_2_254
  | ⟨255,_⟩ => palette_2_255
  | ⟨n+256,h⟩ => by omega

theorem pass_2 (b : Fin 16) : checkPaletteBlock 2 b.val = true :=
  coverPalettes 2 paletteAll2 b

end CH.CompromiseEleven.Flags
