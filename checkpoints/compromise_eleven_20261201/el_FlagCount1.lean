import checkpoints.compromise_eleven_20261201.el_FlagLocal

namespace CH.CompromiseEleven.Flags

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem palette_1_0_0 : checkBlock 1 0 0 0 0 0 27 = true := by decide +kernel
private theorem palette_1_0_1 : checkBlock 1 0 0 0 0 27 27 = true := by decide +kernel
private theorem palette_1_0_2 : checkBlock 1 0 0 0 0 54 27 = true := by decide +kernel
private theorem palette_1_0_3 : checkBlock 1 0 0 0 0 81 27 = true := by decide +kernel
private theorem palette_1_0_4 : checkBlock 1 0 0 0 0 108 27 = true := by decide +kernel
private theorem palette_1_0_5 : checkBlock 1 0 0 0 0 135 27 = true := by decide +kernel
private theorem palette_1_0_6 : checkBlock 1 0 0 0 0 162 27 = true := by decide +kernel
private theorem palette_1_0_7 : checkBlock 1 0 0 0 0 189 27 = true := by decide +kernel
private theorem palette_1_0_8 : checkBlock 1 0 0 0 0 216 27 = true := by decide +kernel
private theorem palette_1_0_9 : checkBlock 1 0 0 0 0 243 27 = true := by decide +kernel
private theorem palette_1_0_10 : checkBlock 1 0 0 0 0 270 27 = true := by decide +kernel
private theorem palette_1_0_11 : checkBlock 1 0 0 0 0 297 27 = true := by decide +kernel
private theorem palette_1_0_12 : checkBlock 1 0 0 0 0 324 27 = true := by decide +kernel
private theorem palette_1_0_13 : checkBlock 1 0 0 0 0 351 27 = true := by decide +kernel
private theorem palette_1_0_14 : checkBlock 1 0 0 0 0 378 27 = true := by decide +kernel
private theorem palette_1_0_15 : checkBlock 1 0 0 0 0 405 27 = true := by decide +kernel
private theorem palette_1_0_16 : checkBlock 1 0 0 0 0 432 27 = true := by decide +kernel
private theorem palette_1_0_17 : checkBlock 1 0 0 0 0 459 27 = true := by decide +kernel
private theorem palette_1_0_18 : checkBlock 1 0 0 0 0 486 27 = true := by decide +kernel
private theorem palette_1_0_19 : checkBlock 1 0 0 0 0 513 27 = true := by decide +kernel
private theorem palette_1_0_20 : checkBlock 1 0 0 0 0 540 27 = true := by decide +kernel
private theorem palette_1_0_21 : checkBlock 1 0 0 0 0 567 27 = true := by decide +kernel
private theorem palette_1_0_22 : checkBlock 1 0 0 0 0 594 27 = true := by decide +kernel
private theorem palette_1_0_23 : checkBlock 1 0 0 0 0 621 27 = true := by decide +kernel
private theorem palette_1_0_24 : checkBlock 1 0 0 0 0 648 27 = true := by decide +kernel
private theorem palette_1_0_25 : checkBlock 1 0 0 0 0 675 27 = true := by decide +kernel
private theorem palette_1_0_26 : checkBlock 1 0 0 0 0 702 27 = true := by decide +kernel

private theorem palette_1_0 : checkPalette 1 0 = true := by
  apply checkPalette_of_full 1 0
  apply coverOrientations 1 0 0 0 0
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_0_0
    | ⟨1,_⟩ => palette_1_0_1
    | ⟨2,_⟩ => palette_1_0_2
    | ⟨3,_⟩ => palette_1_0_3
    | ⟨4,_⟩ => palette_1_0_4
    | ⟨5,_⟩ => palette_1_0_5
    | ⟨6,_⟩ => palette_1_0_6
    | ⟨7,_⟩ => palette_1_0_7
    | ⟨8,_⟩ => palette_1_0_8
    | ⟨9,_⟩ => palette_1_0_9
    | ⟨10,_⟩ => palette_1_0_10
    | ⟨11,_⟩ => palette_1_0_11
    | ⟨12,_⟩ => palette_1_0_12
    | ⟨13,_⟩ => palette_1_0_13
    | ⟨14,_⟩ => palette_1_0_14
    | ⟨15,_⟩ => palette_1_0_15
    | ⟨16,_⟩ => palette_1_0_16
    | ⟨17,_⟩ => palette_1_0_17
    | ⟨18,_⟩ => palette_1_0_18
    | ⟨19,_⟩ => palette_1_0_19
    | ⟨20,_⟩ => palette_1_0_20
    | ⟨21,_⟩ => palette_1_0_21
    | ⟨22,_⟩ => palette_1_0_22
    | ⟨23,_⟩ => palette_1_0_23
    | ⟨24,_⟩ => palette_1_0_24
    | ⟨25,_⟩ => palette_1_0_25
    | ⟨26,_⟩ => palette_1_0_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_1_0 : checkBlock 1 0 0 0 1 0 27 = true := by decide +kernel
private theorem palette_1_1_1 : checkBlock 1 0 0 0 1 27 27 = true := by decide +kernel
private theorem palette_1_1_2 : checkBlock 1 0 0 0 1 54 27 = true := by decide +kernel
private theorem palette_1_1_3 : checkBlock 1 0 0 0 1 81 27 = true := by decide +kernel
private theorem palette_1_1_4 : checkBlock 1 0 0 0 1 108 27 = true := by decide +kernel
private theorem palette_1_1_5 : checkBlock 1 0 0 0 1 135 27 = true := by decide +kernel
private theorem palette_1_1_6 : checkBlock 1 0 0 0 1 162 27 = true := by decide +kernel
private theorem palette_1_1_7 : checkBlock 1 0 0 0 1 189 27 = true := by decide +kernel
private theorem palette_1_1_8 : checkBlock 1 0 0 0 1 216 27 = true := by decide +kernel
private theorem palette_1_1_9 : checkBlock 1 0 0 0 1 243 27 = true := by decide +kernel
private theorem palette_1_1_10 : checkBlock 1 0 0 0 1 270 27 = true := by decide +kernel
private theorem palette_1_1_11 : checkBlock 1 0 0 0 1 297 27 = true := by decide +kernel
private theorem palette_1_1_12 : checkBlock 1 0 0 0 1 324 27 = true := by decide +kernel
private theorem palette_1_1_13 : checkBlock 1 0 0 0 1 351 27 = true := by decide +kernel
private theorem palette_1_1_14 : checkBlock 1 0 0 0 1 378 27 = true := by decide +kernel
private theorem palette_1_1_15 : checkBlock 1 0 0 0 1 405 27 = true := by decide +kernel
private theorem palette_1_1_16 : checkBlock 1 0 0 0 1 432 27 = true := by decide +kernel
private theorem palette_1_1_17 : checkBlock 1 0 0 0 1 459 27 = true := by decide +kernel
private theorem palette_1_1_18 : checkBlock 1 0 0 0 1 486 27 = true := by decide +kernel
private theorem palette_1_1_19 : checkBlock 1 0 0 0 1 513 27 = true := by decide +kernel
private theorem palette_1_1_20 : checkBlock 1 0 0 0 1 540 27 = true := by decide +kernel
private theorem palette_1_1_21 : checkBlock 1 0 0 0 1 567 27 = true := by decide +kernel
private theorem palette_1_1_22 : checkBlock 1 0 0 0 1 594 27 = true := by decide +kernel
private theorem palette_1_1_23 : checkBlock 1 0 0 0 1 621 27 = true := by decide +kernel
private theorem palette_1_1_24 : checkBlock 1 0 0 0 1 648 27 = true := by decide +kernel
private theorem palette_1_1_25 : checkBlock 1 0 0 0 1 675 27 = true := by decide +kernel
private theorem palette_1_1_26 : checkBlock 1 0 0 0 1 702 27 = true := by decide +kernel

private theorem palette_1_1 : checkPalette 1 1 = true := by
  apply checkPalette_of_full 1 1
  apply coverOrientations 1 0 0 0 1
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_1_0
    | ⟨1,_⟩ => palette_1_1_1
    | ⟨2,_⟩ => palette_1_1_2
    | ⟨3,_⟩ => palette_1_1_3
    | ⟨4,_⟩ => palette_1_1_4
    | ⟨5,_⟩ => palette_1_1_5
    | ⟨6,_⟩ => palette_1_1_6
    | ⟨7,_⟩ => palette_1_1_7
    | ⟨8,_⟩ => palette_1_1_8
    | ⟨9,_⟩ => palette_1_1_9
    | ⟨10,_⟩ => palette_1_1_10
    | ⟨11,_⟩ => palette_1_1_11
    | ⟨12,_⟩ => palette_1_1_12
    | ⟨13,_⟩ => palette_1_1_13
    | ⟨14,_⟩ => palette_1_1_14
    | ⟨15,_⟩ => palette_1_1_15
    | ⟨16,_⟩ => palette_1_1_16
    | ⟨17,_⟩ => palette_1_1_17
    | ⟨18,_⟩ => palette_1_1_18
    | ⟨19,_⟩ => palette_1_1_19
    | ⟨20,_⟩ => palette_1_1_20
    | ⟨21,_⟩ => palette_1_1_21
    | ⟨22,_⟩ => palette_1_1_22
    | ⟨23,_⟩ => palette_1_1_23
    | ⟨24,_⟩ => palette_1_1_24
    | ⟨25,_⟩ => palette_1_1_25
    | ⟨26,_⟩ => palette_1_1_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_2_0 : checkBlock 1 0 0 0 2 0 27 = true := by decide +kernel
private theorem palette_1_2_1 : checkBlock 1 0 0 0 2 27 27 = true := by decide +kernel
private theorem palette_1_2_2 : checkBlock 1 0 0 0 2 54 27 = true := by decide +kernel
private theorem palette_1_2_3 : checkBlock 1 0 0 0 2 81 27 = true := by decide +kernel
private theorem palette_1_2_4 : checkBlock 1 0 0 0 2 108 27 = true := by decide +kernel
private theorem palette_1_2_5 : checkBlock 1 0 0 0 2 135 27 = true := by decide +kernel
private theorem palette_1_2_6 : checkBlock 1 0 0 0 2 162 27 = true := by decide +kernel
private theorem palette_1_2_7 : checkBlock 1 0 0 0 2 189 27 = true := by decide +kernel
private theorem palette_1_2_8 : checkBlock 1 0 0 0 2 216 27 = true := by decide +kernel
private theorem palette_1_2_9 : checkBlock 1 0 0 0 2 243 27 = true := by decide +kernel
private theorem palette_1_2_10 : checkBlock 1 0 0 0 2 270 27 = true := by decide +kernel
private theorem palette_1_2_11 : checkBlock 1 0 0 0 2 297 27 = true := by decide +kernel
private theorem palette_1_2_12 : checkBlock 1 0 0 0 2 324 27 = true := by decide +kernel
private theorem palette_1_2_13 : checkBlock 1 0 0 0 2 351 27 = true := by decide +kernel
private theorem palette_1_2_14 : checkBlock 1 0 0 0 2 378 27 = true := by decide +kernel
private theorem palette_1_2_15 : checkBlock 1 0 0 0 2 405 27 = true := by decide +kernel
private theorem palette_1_2_16 : checkBlock 1 0 0 0 2 432 27 = true := by decide +kernel
private theorem palette_1_2_17 : checkBlock 1 0 0 0 2 459 27 = true := by decide +kernel
private theorem palette_1_2_18 : checkBlock 1 0 0 0 2 486 27 = true := by decide +kernel
private theorem palette_1_2_19 : checkBlock 1 0 0 0 2 513 27 = true := by decide +kernel
private theorem palette_1_2_20 : checkBlock 1 0 0 0 2 540 27 = true := by decide +kernel
private theorem palette_1_2_21 : checkBlock 1 0 0 0 2 567 27 = true := by decide +kernel
private theorem palette_1_2_22 : checkBlock 1 0 0 0 2 594 27 = true := by decide +kernel
private theorem palette_1_2_23 : checkBlock 1 0 0 0 2 621 27 = true := by decide +kernel
private theorem palette_1_2_24 : checkBlock 1 0 0 0 2 648 27 = true := by decide +kernel
private theorem palette_1_2_25 : checkBlock 1 0 0 0 2 675 27 = true := by decide +kernel
private theorem palette_1_2_26 : checkBlock 1 0 0 0 2 702 27 = true := by decide +kernel

private theorem palette_1_2 : checkPalette 1 2 = true := by
  apply checkPalette_of_full 1 2
  apply coverOrientations 1 0 0 0 2
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_2_0
    | ⟨1,_⟩ => palette_1_2_1
    | ⟨2,_⟩ => palette_1_2_2
    | ⟨3,_⟩ => palette_1_2_3
    | ⟨4,_⟩ => palette_1_2_4
    | ⟨5,_⟩ => palette_1_2_5
    | ⟨6,_⟩ => palette_1_2_6
    | ⟨7,_⟩ => palette_1_2_7
    | ⟨8,_⟩ => palette_1_2_8
    | ⟨9,_⟩ => palette_1_2_9
    | ⟨10,_⟩ => palette_1_2_10
    | ⟨11,_⟩ => palette_1_2_11
    | ⟨12,_⟩ => palette_1_2_12
    | ⟨13,_⟩ => palette_1_2_13
    | ⟨14,_⟩ => palette_1_2_14
    | ⟨15,_⟩ => palette_1_2_15
    | ⟨16,_⟩ => palette_1_2_16
    | ⟨17,_⟩ => palette_1_2_17
    | ⟨18,_⟩ => palette_1_2_18
    | ⟨19,_⟩ => palette_1_2_19
    | ⟨20,_⟩ => palette_1_2_20
    | ⟨21,_⟩ => palette_1_2_21
    | ⟨22,_⟩ => palette_1_2_22
    | ⟨23,_⟩ => palette_1_2_23
    | ⟨24,_⟩ => palette_1_2_24
    | ⟨25,_⟩ => palette_1_2_25
    | ⟨26,_⟩ => palette_1_2_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_3_0 : checkBlock 1 0 0 0 3 0 27 = true := by decide +kernel
private theorem palette_1_3_1 : checkBlock 1 0 0 0 3 27 27 = true := by decide +kernel
private theorem palette_1_3_2 : checkBlock 1 0 0 0 3 54 27 = true := by decide +kernel
private theorem palette_1_3_3 : checkBlock 1 0 0 0 3 81 27 = true := by decide +kernel
private theorem palette_1_3_4 : checkBlock 1 0 0 0 3 108 27 = true := by decide +kernel
private theorem palette_1_3_5 : checkBlock 1 0 0 0 3 135 27 = true := by decide +kernel
private theorem palette_1_3_6 : checkBlock 1 0 0 0 3 162 27 = true := by decide +kernel
private theorem palette_1_3_7 : checkBlock 1 0 0 0 3 189 27 = true := by decide +kernel
private theorem palette_1_3_8 : checkBlock 1 0 0 0 3 216 27 = true := by decide +kernel
private theorem palette_1_3_9 : checkBlock 1 0 0 0 3 243 27 = true := by decide +kernel
private theorem palette_1_3_10 : checkBlock 1 0 0 0 3 270 27 = true := by decide +kernel
private theorem palette_1_3_11 : checkBlock 1 0 0 0 3 297 27 = true := by decide +kernel
private theorem palette_1_3_12 : checkBlock 1 0 0 0 3 324 27 = true := by decide +kernel
private theorem palette_1_3_13 : checkBlock 1 0 0 0 3 351 27 = true := by decide +kernel
private theorem palette_1_3_14 : checkBlock 1 0 0 0 3 378 27 = true := by decide +kernel
private theorem palette_1_3_15 : checkBlock 1 0 0 0 3 405 27 = true := by decide +kernel
private theorem palette_1_3_16 : checkBlock 1 0 0 0 3 432 27 = true := by decide +kernel
private theorem palette_1_3_17 : checkBlock 1 0 0 0 3 459 27 = true := by decide +kernel
private theorem palette_1_3_18 : checkBlock 1 0 0 0 3 486 27 = true := by decide +kernel
private theorem palette_1_3_19 : checkBlock 1 0 0 0 3 513 27 = true := by decide +kernel
private theorem palette_1_3_20 : checkBlock 1 0 0 0 3 540 27 = true := by decide +kernel
private theorem palette_1_3_21 : checkBlock 1 0 0 0 3 567 27 = true := by decide +kernel
private theorem palette_1_3_22 : checkBlock 1 0 0 0 3 594 27 = true := by decide +kernel
private theorem palette_1_3_23 : checkBlock 1 0 0 0 3 621 27 = true := by decide +kernel
private theorem palette_1_3_24 : checkBlock 1 0 0 0 3 648 27 = true := by decide +kernel
private theorem palette_1_3_25 : checkBlock 1 0 0 0 3 675 27 = true := by decide +kernel
private theorem palette_1_3_26 : checkBlock 1 0 0 0 3 702 27 = true := by decide +kernel

private theorem palette_1_3 : checkPalette 1 3 = true := by
  apply checkPalette_of_full 1 3
  apply coverOrientations 1 0 0 0 3
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_3_0
    | ⟨1,_⟩ => palette_1_3_1
    | ⟨2,_⟩ => palette_1_3_2
    | ⟨3,_⟩ => palette_1_3_3
    | ⟨4,_⟩ => palette_1_3_4
    | ⟨5,_⟩ => palette_1_3_5
    | ⟨6,_⟩ => palette_1_3_6
    | ⟨7,_⟩ => palette_1_3_7
    | ⟨8,_⟩ => palette_1_3_8
    | ⟨9,_⟩ => palette_1_3_9
    | ⟨10,_⟩ => palette_1_3_10
    | ⟨11,_⟩ => palette_1_3_11
    | ⟨12,_⟩ => palette_1_3_12
    | ⟨13,_⟩ => palette_1_3_13
    | ⟨14,_⟩ => palette_1_3_14
    | ⟨15,_⟩ => palette_1_3_15
    | ⟨16,_⟩ => palette_1_3_16
    | ⟨17,_⟩ => palette_1_3_17
    | ⟨18,_⟩ => palette_1_3_18
    | ⟨19,_⟩ => palette_1_3_19
    | ⟨20,_⟩ => palette_1_3_20
    | ⟨21,_⟩ => palette_1_3_21
    | ⟨22,_⟩ => palette_1_3_22
    | ⟨23,_⟩ => palette_1_3_23
    | ⟨24,_⟩ => palette_1_3_24
    | ⟨25,_⟩ => palette_1_3_25
    | ⟨26,_⟩ => palette_1_3_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_4 : checkPalette 1 4 = true := by decide +kernel
private theorem palette_1_5 : checkPalette 1 5 = true := by decide +kernel
private theorem palette_1_6_0 : checkBlock 1 0 0 1 2 0 27 = true := by decide +kernel
private theorem palette_1_6_1 : checkBlock 1 0 0 1 2 27 27 = true := by decide +kernel
private theorem palette_1_6_2 : checkBlock 1 0 0 1 2 54 27 = true := by decide +kernel
private theorem palette_1_6_3 : checkBlock 1 0 0 1 2 81 27 = true := by decide +kernel
private theorem palette_1_6_4 : checkBlock 1 0 0 1 2 108 27 = true := by decide +kernel
private theorem palette_1_6_5 : checkBlock 1 0 0 1 2 135 27 = true := by decide +kernel
private theorem palette_1_6_6 : checkBlock 1 0 0 1 2 162 27 = true := by decide +kernel
private theorem palette_1_6_7 : checkBlock 1 0 0 1 2 189 27 = true := by decide +kernel
private theorem palette_1_6_8 : checkBlock 1 0 0 1 2 216 27 = true := by decide +kernel
private theorem palette_1_6_9 : checkBlock 1 0 0 1 2 243 27 = true := by decide +kernel
private theorem palette_1_6_10 : checkBlock 1 0 0 1 2 270 27 = true := by decide +kernel
private theorem palette_1_6_11 : checkBlock 1 0 0 1 2 297 27 = true := by decide +kernel
private theorem palette_1_6_12 : checkBlock 1 0 0 1 2 324 27 = true := by decide +kernel
private theorem palette_1_6_13 : checkBlock 1 0 0 1 2 351 27 = true := by decide +kernel
private theorem palette_1_6_14 : checkBlock 1 0 0 1 2 378 27 = true := by decide +kernel
private theorem palette_1_6_15 : checkBlock 1 0 0 1 2 405 27 = true := by decide +kernel
private theorem palette_1_6_16 : checkBlock 1 0 0 1 2 432 27 = true := by decide +kernel
private theorem palette_1_6_17 : checkBlock 1 0 0 1 2 459 27 = true := by decide +kernel
private theorem palette_1_6_18 : checkBlock 1 0 0 1 2 486 27 = true := by decide +kernel
private theorem palette_1_6_19 : checkBlock 1 0 0 1 2 513 27 = true := by decide +kernel
private theorem palette_1_6_20 : checkBlock 1 0 0 1 2 540 27 = true := by decide +kernel
private theorem palette_1_6_21 : checkBlock 1 0 0 1 2 567 27 = true := by decide +kernel
private theorem palette_1_6_22 : checkBlock 1 0 0 1 2 594 27 = true := by decide +kernel
private theorem palette_1_6_23 : checkBlock 1 0 0 1 2 621 27 = true := by decide +kernel
private theorem palette_1_6_24 : checkBlock 1 0 0 1 2 648 27 = true := by decide +kernel
private theorem palette_1_6_25 : checkBlock 1 0 0 1 2 675 27 = true := by decide +kernel
private theorem palette_1_6_26 : checkBlock 1 0 0 1 2 702 27 = true := by decide +kernel

private theorem palette_1_6 : checkPalette 1 6 = true := by
  apply checkPalette_of_full 1 6
  apply coverOrientations 1 0 0 1 2
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_6_0
    | ⟨1,_⟩ => palette_1_6_1
    | ⟨2,_⟩ => palette_1_6_2
    | ⟨3,_⟩ => palette_1_6_3
    | ⟨4,_⟩ => palette_1_6_4
    | ⟨5,_⟩ => palette_1_6_5
    | ⟨6,_⟩ => palette_1_6_6
    | ⟨7,_⟩ => palette_1_6_7
    | ⟨8,_⟩ => palette_1_6_8
    | ⟨9,_⟩ => palette_1_6_9
    | ⟨10,_⟩ => palette_1_6_10
    | ⟨11,_⟩ => palette_1_6_11
    | ⟨12,_⟩ => palette_1_6_12
    | ⟨13,_⟩ => palette_1_6_13
    | ⟨14,_⟩ => palette_1_6_14
    | ⟨15,_⟩ => palette_1_6_15
    | ⟨16,_⟩ => palette_1_6_16
    | ⟨17,_⟩ => palette_1_6_17
    | ⟨18,_⟩ => palette_1_6_18
    | ⟨19,_⟩ => palette_1_6_19
    | ⟨20,_⟩ => palette_1_6_20
    | ⟨21,_⟩ => palette_1_6_21
    | ⟨22,_⟩ => palette_1_6_22
    | ⟨23,_⟩ => palette_1_6_23
    | ⟨24,_⟩ => palette_1_6_24
    | ⟨25,_⟩ => palette_1_6_25
    | ⟨26,_⟩ => palette_1_6_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_7_0 : checkBlock 1 0 0 1 3 0 27 = true := by decide +kernel
private theorem palette_1_7_1 : checkBlock 1 0 0 1 3 27 27 = true := by decide +kernel
private theorem palette_1_7_2 : checkBlock 1 0 0 1 3 54 27 = true := by decide +kernel
private theorem palette_1_7_3 : checkBlock 1 0 0 1 3 81 27 = true := by decide +kernel
private theorem palette_1_7_4 : checkBlock 1 0 0 1 3 108 27 = true := by decide +kernel
private theorem palette_1_7_5 : checkBlock 1 0 0 1 3 135 27 = true := by decide +kernel
private theorem palette_1_7_6 : checkBlock 1 0 0 1 3 162 27 = true := by decide +kernel
private theorem palette_1_7_7 : checkBlock 1 0 0 1 3 189 27 = true := by decide +kernel
private theorem palette_1_7_8 : checkBlock 1 0 0 1 3 216 27 = true := by decide +kernel
private theorem palette_1_7_9 : checkBlock 1 0 0 1 3 243 27 = true := by decide +kernel
private theorem palette_1_7_10 : checkBlock 1 0 0 1 3 270 27 = true := by decide +kernel
private theorem palette_1_7_11 : checkBlock 1 0 0 1 3 297 27 = true := by decide +kernel
private theorem palette_1_7_12 : checkBlock 1 0 0 1 3 324 27 = true := by decide +kernel
private theorem palette_1_7_13 : checkBlock 1 0 0 1 3 351 27 = true := by decide +kernel
private theorem palette_1_7_14 : checkBlock 1 0 0 1 3 378 27 = true := by decide +kernel
private theorem palette_1_7_15 : checkBlock 1 0 0 1 3 405 27 = true := by decide +kernel
private theorem palette_1_7_16 : checkBlock 1 0 0 1 3 432 27 = true := by decide +kernel
private theorem palette_1_7_17 : checkBlock 1 0 0 1 3 459 27 = true := by decide +kernel
private theorem palette_1_7_18 : checkBlock 1 0 0 1 3 486 27 = true := by decide +kernel
private theorem palette_1_7_19 : checkBlock 1 0 0 1 3 513 27 = true := by decide +kernel
private theorem palette_1_7_20 : checkBlock 1 0 0 1 3 540 27 = true := by decide +kernel
private theorem palette_1_7_21 : checkBlock 1 0 0 1 3 567 27 = true := by decide +kernel
private theorem palette_1_7_22 : checkBlock 1 0 0 1 3 594 27 = true := by decide +kernel
private theorem palette_1_7_23 : checkBlock 1 0 0 1 3 621 27 = true := by decide +kernel
private theorem palette_1_7_24 : checkBlock 1 0 0 1 3 648 27 = true := by decide +kernel
private theorem palette_1_7_25 : checkBlock 1 0 0 1 3 675 27 = true := by decide +kernel
private theorem palette_1_7_26 : checkBlock 1 0 0 1 3 702 27 = true := by decide +kernel

private theorem palette_1_7 : checkPalette 1 7 = true := by
  apply checkPalette_of_full 1 7
  apply coverOrientations 1 0 0 1 3
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_7_0
    | ⟨1,_⟩ => palette_1_7_1
    | ⟨2,_⟩ => palette_1_7_2
    | ⟨3,_⟩ => palette_1_7_3
    | ⟨4,_⟩ => palette_1_7_4
    | ⟨5,_⟩ => palette_1_7_5
    | ⟨6,_⟩ => palette_1_7_6
    | ⟨7,_⟩ => palette_1_7_7
    | ⟨8,_⟩ => palette_1_7_8
    | ⟨9,_⟩ => palette_1_7_9
    | ⟨10,_⟩ => palette_1_7_10
    | ⟨11,_⟩ => palette_1_7_11
    | ⟨12,_⟩ => palette_1_7_12
    | ⟨13,_⟩ => palette_1_7_13
    | ⟨14,_⟩ => palette_1_7_14
    | ⟨15,_⟩ => palette_1_7_15
    | ⟨16,_⟩ => palette_1_7_16
    | ⟨17,_⟩ => palette_1_7_17
    | ⟨18,_⟩ => palette_1_7_18
    | ⟨19,_⟩ => palette_1_7_19
    | ⟨20,_⟩ => palette_1_7_20
    | ⟨21,_⟩ => palette_1_7_21
    | ⟨22,_⟩ => palette_1_7_22
    | ⟨23,_⟩ => palette_1_7_23
    | ⟨24,_⟩ => palette_1_7_24
    | ⟨25,_⟩ => palette_1_7_25
    | ⟨26,_⟩ => palette_1_7_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_8 : checkPalette 1 8 = true := by decide +kernel
private theorem palette_1_9 : checkPalette 1 9 = true := by decide +kernel
private theorem palette_1_10_0 : checkBlock 1 0 0 2 2 0 27 = true := by decide +kernel
private theorem palette_1_10_1 : checkBlock 1 0 0 2 2 27 27 = true := by decide +kernel
private theorem palette_1_10_2 : checkBlock 1 0 0 2 2 54 27 = true := by decide +kernel
private theorem palette_1_10_3 : checkBlock 1 0 0 2 2 81 27 = true := by decide +kernel
private theorem palette_1_10_4 : checkBlock 1 0 0 2 2 108 27 = true := by decide +kernel
private theorem palette_1_10_5 : checkBlock 1 0 0 2 2 135 27 = true := by decide +kernel
private theorem palette_1_10_6 : checkBlock 1 0 0 2 2 162 27 = true := by decide +kernel
private theorem palette_1_10_7 : checkBlock 1 0 0 2 2 189 27 = true := by decide +kernel
private theorem palette_1_10_8 : checkBlock 1 0 0 2 2 216 27 = true := by decide +kernel
private theorem palette_1_10_9 : checkBlock 1 0 0 2 2 243 27 = true := by decide +kernel
private theorem palette_1_10_10 : checkBlock 1 0 0 2 2 270 27 = true := by decide +kernel
private theorem palette_1_10_11 : checkBlock 1 0 0 2 2 297 27 = true := by decide +kernel
private theorem palette_1_10_12 : checkBlock 1 0 0 2 2 324 27 = true := by decide +kernel
private theorem palette_1_10_13 : checkBlock 1 0 0 2 2 351 27 = true := by decide +kernel
private theorem palette_1_10_14 : checkBlock 1 0 0 2 2 378 27 = true := by decide +kernel
private theorem palette_1_10_15 : checkBlock 1 0 0 2 2 405 27 = true := by decide +kernel
private theorem palette_1_10_16 : checkBlock 1 0 0 2 2 432 27 = true := by decide +kernel
private theorem palette_1_10_17 : checkBlock 1 0 0 2 2 459 27 = true := by decide +kernel
private theorem palette_1_10_18 : checkBlock 1 0 0 2 2 486 27 = true := by decide +kernel
private theorem palette_1_10_19 : checkBlock 1 0 0 2 2 513 27 = true := by decide +kernel
private theorem palette_1_10_20 : checkBlock 1 0 0 2 2 540 27 = true := by decide +kernel
private theorem palette_1_10_21 : checkBlock 1 0 0 2 2 567 27 = true := by decide +kernel
private theorem palette_1_10_22 : checkBlock 1 0 0 2 2 594 27 = true := by decide +kernel
private theorem palette_1_10_23 : checkBlock 1 0 0 2 2 621 27 = true := by decide +kernel
private theorem palette_1_10_24 : checkBlock 1 0 0 2 2 648 27 = true := by decide +kernel
private theorem palette_1_10_25 : checkBlock 1 0 0 2 2 675 27 = true := by decide +kernel
private theorem palette_1_10_26 : checkBlock 1 0 0 2 2 702 27 = true := by decide +kernel

private theorem palette_1_10 : checkPalette 1 10 = true := by
  apply checkPalette_of_full 1 10
  apply coverOrientations 1 0 0 2 2
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_10_0
    | ⟨1,_⟩ => palette_1_10_1
    | ⟨2,_⟩ => palette_1_10_2
    | ⟨3,_⟩ => palette_1_10_3
    | ⟨4,_⟩ => palette_1_10_4
    | ⟨5,_⟩ => palette_1_10_5
    | ⟨6,_⟩ => palette_1_10_6
    | ⟨7,_⟩ => palette_1_10_7
    | ⟨8,_⟩ => palette_1_10_8
    | ⟨9,_⟩ => palette_1_10_9
    | ⟨10,_⟩ => palette_1_10_10
    | ⟨11,_⟩ => palette_1_10_11
    | ⟨12,_⟩ => palette_1_10_12
    | ⟨13,_⟩ => palette_1_10_13
    | ⟨14,_⟩ => palette_1_10_14
    | ⟨15,_⟩ => palette_1_10_15
    | ⟨16,_⟩ => palette_1_10_16
    | ⟨17,_⟩ => palette_1_10_17
    | ⟨18,_⟩ => palette_1_10_18
    | ⟨19,_⟩ => palette_1_10_19
    | ⟨20,_⟩ => palette_1_10_20
    | ⟨21,_⟩ => palette_1_10_21
    | ⟨22,_⟩ => palette_1_10_22
    | ⟨23,_⟩ => palette_1_10_23
    | ⟨24,_⟩ => palette_1_10_24
    | ⟨25,_⟩ => palette_1_10_25
    | ⟨26,_⟩ => palette_1_10_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_11_0 : checkBlock 1 0 0 2 3 0 27 = true := by decide +kernel
private theorem palette_1_11_1 : checkBlock 1 0 0 2 3 27 27 = true := by decide +kernel
private theorem palette_1_11_2 : checkBlock 1 0 0 2 3 54 27 = true := by decide +kernel
private theorem palette_1_11_3 : checkBlock 1 0 0 2 3 81 27 = true := by decide +kernel
private theorem palette_1_11_4 : checkBlock 1 0 0 2 3 108 27 = true := by decide +kernel
private theorem palette_1_11_5 : checkBlock 1 0 0 2 3 135 27 = true := by decide +kernel
private theorem palette_1_11_6 : checkBlock 1 0 0 2 3 162 27 = true := by decide +kernel
private theorem palette_1_11_7 : checkBlock 1 0 0 2 3 189 27 = true := by decide +kernel
private theorem palette_1_11_8 : checkBlock 1 0 0 2 3 216 27 = true := by decide +kernel
private theorem palette_1_11_9 : checkBlock 1 0 0 2 3 243 27 = true := by decide +kernel
private theorem palette_1_11_10 : checkBlock 1 0 0 2 3 270 27 = true := by decide +kernel
private theorem palette_1_11_11 : checkBlock 1 0 0 2 3 297 27 = true := by decide +kernel
private theorem palette_1_11_12 : checkBlock 1 0 0 2 3 324 27 = true := by decide +kernel
private theorem palette_1_11_13 : checkBlock 1 0 0 2 3 351 27 = true := by decide +kernel
private theorem palette_1_11_14 : checkBlock 1 0 0 2 3 378 27 = true := by decide +kernel
private theorem palette_1_11_15 : checkBlock 1 0 0 2 3 405 27 = true := by decide +kernel
private theorem palette_1_11_16 : checkBlock 1 0 0 2 3 432 27 = true := by decide +kernel
private theorem palette_1_11_17 : checkBlock 1 0 0 2 3 459 27 = true := by decide +kernel
private theorem palette_1_11_18 : checkBlock 1 0 0 2 3 486 27 = true := by decide +kernel
private theorem palette_1_11_19 : checkBlock 1 0 0 2 3 513 27 = true := by decide +kernel
private theorem palette_1_11_20 : checkBlock 1 0 0 2 3 540 27 = true := by decide +kernel
private theorem palette_1_11_21 : checkBlock 1 0 0 2 3 567 27 = true := by decide +kernel
private theorem palette_1_11_22 : checkBlock 1 0 0 2 3 594 27 = true := by decide +kernel
private theorem palette_1_11_23 : checkBlock 1 0 0 2 3 621 27 = true := by decide +kernel
private theorem palette_1_11_24 : checkBlock 1 0 0 2 3 648 27 = true := by decide +kernel
private theorem palette_1_11_25 : checkBlock 1 0 0 2 3 675 27 = true := by decide +kernel
private theorem palette_1_11_26 : checkBlock 1 0 0 2 3 702 27 = true := by decide +kernel

private theorem palette_1_11 : checkPalette 1 11 = true := by
  apply checkPalette_of_full 1 11
  apply coverOrientations 1 0 0 2 3
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_11_0
    | ⟨1,_⟩ => palette_1_11_1
    | ⟨2,_⟩ => palette_1_11_2
    | ⟨3,_⟩ => palette_1_11_3
    | ⟨4,_⟩ => palette_1_11_4
    | ⟨5,_⟩ => palette_1_11_5
    | ⟨6,_⟩ => palette_1_11_6
    | ⟨7,_⟩ => palette_1_11_7
    | ⟨8,_⟩ => palette_1_11_8
    | ⟨9,_⟩ => palette_1_11_9
    | ⟨10,_⟩ => palette_1_11_10
    | ⟨11,_⟩ => palette_1_11_11
    | ⟨12,_⟩ => palette_1_11_12
    | ⟨13,_⟩ => palette_1_11_13
    | ⟨14,_⟩ => palette_1_11_14
    | ⟨15,_⟩ => palette_1_11_15
    | ⟨16,_⟩ => palette_1_11_16
    | ⟨17,_⟩ => palette_1_11_17
    | ⟨18,_⟩ => palette_1_11_18
    | ⟨19,_⟩ => palette_1_11_19
    | ⟨20,_⟩ => palette_1_11_20
    | ⟨21,_⟩ => palette_1_11_21
    | ⟨22,_⟩ => palette_1_11_22
    | ⟨23,_⟩ => palette_1_11_23
    | ⟨24,_⟩ => palette_1_11_24
    | ⟨25,_⟩ => palette_1_11_25
    | ⟨26,_⟩ => palette_1_11_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_12 : checkPalette 1 12 = true := by decide +kernel
private theorem palette_1_13 : checkPalette 1 13 = true := by decide +kernel
private theorem palette_1_14 : checkPalette 1 14 = true := by decide +kernel
private theorem palette_1_15_0 : checkBlock 1 0 0 3 3 0 27 = true := by decide +kernel
private theorem palette_1_15_1 : checkBlock 1 0 0 3 3 27 27 = true := by decide +kernel
private theorem palette_1_15_2 : checkBlock 1 0 0 3 3 54 27 = true := by decide +kernel
private theorem palette_1_15_3 : checkBlock 1 0 0 3 3 81 27 = true := by decide +kernel
private theorem palette_1_15_4 : checkBlock 1 0 0 3 3 108 27 = true := by decide +kernel
private theorem palette_1_15_5 : checkBlock 1 0 0 3 3 135 27 = true := by decide +kernel
private theorem palette_1_15_6 : checkBlock 1 0 0 3 3 162 27 = true := by decide +kernel
private theorem palette_1_15_7 : checkBlock 1 0 0 3 3 189 27 = true := by decide +kernel
private theorem palette_1_15_8 : checkBlock 1 0 0 3 3 216 27 = true := by decide +kernel
private theorem palette_1_15_9 : checkBlock 1 0 0 3 3 243 27 = true := by decide +kernel
private theorem palette_1_15_10 : checkBlock 1 0 0 3 3 270 27 = true := by decide +kernel
private theorem palette_1_15_11 : checkBlock 1 0 0 3 3 297 27 = true := by decide +kernel
private theorem palette_1_15_12 : checkBlock 1 0 0 3 3 324 27 = true := by decide +kernel
private theorem palette_1_15_13 : checkBlock 1 0 0 3 3 351 27 = true := by decide +kernel
private theorem palette_1_15_14 : checkBlock 1 0 0 3 3 378 27 = true := by decide +kernel
private theorem palette_1_15_15 : checkBlock 1 0 0 3 3 405 27 = true := by decide +kernel
private theorem palette_1_15_16 : checkBlock 1 0 0 3 3 432 27 = true := by decide +kernel
private theorem palette_1_15_17 : checkBlock 1 0 0 3 3 459 27 = true := by decide +kernel
private theorem palette_1_15_18 : checkBlock 1 0 0 3 3 486 27 = true := by decide +kernel
private theorem palette_1_15_19 : checkBlock 1 0 0 3 3 513 27 = true := by decide +kernel
private theorem palette_1_15_20 : checkBlock 1 0 0 3 3 540 27 = true := by decide +kernel
private theorem palette_1_15_21 : checkBlock 1 0 0 3 3 567 27 = true := by decide +kernel
private theorem palette_1_15_22 : checkBlock 1 0 0 3 3 594 27 = true := by decide +kernel
private theorem palette_1_15_23 : checkBlock 1 0 0 3 3 621 27 = true := by decide +kernel
private theorem palette_1_15_24 : checkBlock 1 0 0 3 3 648 27 = true := by decide +kernel
private theorem palette_1_15_25 : checkBlock 1 0 0 3 3 675 27 = true := by decide +kernel
private theorem palette_1_15_26 : checkBlock 1 0 0 3 3 702 27 = true := by decide +kernel

private theorem palette_1_15 : checkPalette 1 15 = true := by
  apply checkPalette_of_full 1 15
  apply coverOrientations 1 0 0 3 3
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_15_0
    | ⟨1,_⟩ => palette_1_15_1
    | ⟨2,_⟩ => palette_1_15_2
    | ⟨3,_⟩ => palette_1_15_3
    | ⟨4,_⟩ => palette_1_15_4
    | ⟨5,_⟩ => palette_1_15_5
    | ⟨6,_⟩ => palette_1_15_6
    | ⟨7,_⟩ => palette_1_15_7
    | ⟨8,_⟩ => palette_1_15_8
    | ⟨9,_⟩ => palette_1_15_9
    | ⟨10,_⟩ => palette_1_15_10
    | ⟨11,_⟩ => palette_1_15_11
    | ⟨12,_⟩ => palette_1_15_12
    | ⟨13,_⟩ => palette_1_15_13
    | ⟨14,_⟩ => palette_1_15_14
    | ⟨15,_⟩ => palette_1_15_15
    | ⟨16,_⟩ => palette_1_15_16
    | ⟨17,_⟩ => palette_1_15_17
    | ⟨18,_⟩ => palette_1_15_18
    | ⟨19,_⟩ => palette_1_15_19
    | ⟨20,_⟩ => palette_1_15_20
    | ⟨21,_⟩ => palette_1_15_21
    | ⟨22,_⟩ => palette_1_15_22
    | ⟨23,_⟩ => palette_1_15_23
    | ⟨24,_⟩ => palette_1_15_24
    | ⟨25,_⟩ => palette_1_15_25
    | ⟨26,_⟩ => palette_1_15_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_16 : checkPalette 1 16 = true := by decide +kernel
private theorem palette_1_17 : checkPalette 1 17 = true := by decide +kernel
private theorem palette_1_18 : checkPalette 1 18 = true := by decide +kernel
private theorem palette_1_19 : checkPalette 1 19 = true := by decide +kernel
private theorem palette_1_20 : checkPalette 1 20 = true := by decide +kernel
private theorem palette_1_21 : checkPalette 1 21 = true := by decide +kernel
private theorem palette_1_22 : checkPalette 1 22 = true := by decide +kernel
private theorem palette_1_23 : checkPalette 1 23 = true := by decide +kernel
private theorem palette_1_24 : checkPalette 1 24 = true := by decide +kernel
private theorem palette_1_25 : checkPalette 1 25 = true := by decide +kernel
private theorem palette_1_26_0 : checkBlock 1 0 1 2 2 0 27 = true := by decide +kernel
private theorem palette_1_26_1 : checkBlock 1 0 1 2 2 27 27 = true := by decide +kernel
private theorem palette_1_26_2 : checkBlock 1 0 1 2 2 54 27 = true := by decide +kernel
private theorem palette_1_26_3 : checkBlock 1 0 1 2 2 81 27 = true := by decide +kernel
private theorem palette_1_26_4 : checkBlock 1 0 1 2 2 108 27 = true := by decide +kernel
private theorem palette_1_26_5 : checkBlock 1 0 1 2 2 135 27 = true := by decide +kernel
private theorem palette_1_26_6 : checkBlock 1 0 1 2 2 162 27 = true := by decide +kernel
private theorem palette_1_26_7 : checkBlock 1 0 1 2 2 189 27 = true := by decide +kernel
private theorem palette_1_26_8 : checkBlock 1 0 1 2 2 216 27 = true := by decide +kernel
private theorem palette_1_26_9 : checkBlock 1 0 1 2 2 243 27 = true := by decide +kernel
private theorem palette_1_26_10 : checkBlock 1 0 1 2 2 270 27 = true := by decide +kernel
private theorem palette_1_26_11 : checkBlock 1 0 1 2 2 297 27 = true := by decide +kernel
private theorem palette_1_26_12 : checkBlock 1 0 1 2 2 324 27 = true := by decide +kernel
private theorem palette_1_26_13 : checkBlock 1 0 1 2 2 351 27 = true := by decide +kernel
private theorem palette_1_26_14 : checkBlock 1 0 1 2 2 378 27 = true := by decide +kernel
private theorem palette_1_26_15 : checkBlock 1 0 1 2 2 405 27 = true := by decide +kernel
private theorem palette_1_26_16 : checkBlock 1 0 1 2 2 432 27 = true := by decide +kernel
private theorem palette_1_26_17 : checkBlock 1 0 1 2 2 459 27 = true := by decide +kernel
private theorem palette_1_26_18 : checkBlock 1 0 1 2 2 486 27 = true := by decide +kernel
private theorem palette_1_26_19 : checkBlock 1 0 1 2 2 513 27 = true := by decide +kernel
private theorem palette_1_26_20 : checkBlock 1 0 1 2 2 540 27 = true := by decide +kernel
private theorem palette_1_26_21 : checkBlock 1 0 1 2 2 567 27 = true := by decide +kernel
private theorem palette_1_26_22 : checkBlock 1 0 1 2 2 594 27 = true := by decide +kernel
private theorem palette_1_26_23 : checkBlock 1 0 1 2 2 621 27 = true := by decide +kernel
private theorem palette_1_26_24 : checkBlock 1 0 1 2 2 648 27 = true := by decide +kernel
private theorem palette_1_26_25 : checkBlock 1 0 1 2 2 675 27 = true := by decide +kernel
private theorem palette_1_26_26 : checkBlock 1 0 1 2 2 702 27 = true := by decide +kernel

private theorem palette_1_26 : checkPalette 1 26 = true := by
  apply checkPalette_of_full 1 26
  apply coverOrientations 1 0 1 2 2
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_26_0
    | ⟨1,_⟩ => palette_1_26_1
    | ⟨2,_⟩ => palette_1_26_2
    | ⟨3,_⟩ => palette_1_26_3
    | ⟨4,_⟩ => palette_1_26_4
    | ⟨5,_⟩ => palette_1_26_5
    | ⟨6,_⟩ => palette_1_26_6
    | ⟨7,_⟩ => palette_1_26_7
    | ⟨8,_⟩ => palette_1_26_8
    | ⟨9,_⟩ => palette_1_26_9
    | ⟨10,_⟩ => palette_1_26_10
    | ⟨11,_⟩ => palette_1_26_11
    | ⟨12,_⟩ => palette_1_26_12
    | ⟨13,_⟩ => palette_1_26_13
    | ⟨14,_⟩ => palette_1_26_14
    | ⟨15,_⟩ => palette_1_26_15
    | ⟨16,_⟩ => palette_1_26_16
    | ⟨17,_⟩ => palette_1_26_17
    | ⟨18,_⟩ => palette_1_26_18
    | ⟨19,_⟩ => palette_1_26_19
    | ⟨20,_⟩ => palette_1_26_20
    | ⟨21,_⟩ => palette_1_26_21
    | ⟨22,_⟩ => palette_1_26_22
    | ⟨23,_⟩ => palette_1_26_23
    | ⟨24,_⟩ => palette_1_26_24
    | ⟨25,_⟩ => palette_1_26_25
    | ⟨26,_⟩ => palette_1_26_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_27_0 : checkBlock 1 0 1 2 3 0 27 = true := by decide +kernel
private theorem palette_1_27_1 : checkBlock 1 0 1 2 3 27 27 = true := by decide +kernel
private theorem palette_1_27_2 : checkBlock 1 0 1 2 3 54 27 = true := by decide +kernel
private theorem palette_1_27_3 : checkBlock 1 0 1 2 3 81 27 = true := by decide +kernel
private theorem palette_1_27_4 : checkBlock 1 0 1 2 3 108 27 = true := by decide +kernel
private theorem palette_1_27_5 : checkBlock 1 0 1 2 3 135 27 = true := by decide +kernel
private theorem palette_1_27_6 : checkBlock 1 0 1 2 3 162 27 = true := by decide +kernel
private theorem palette_1_27_7 : checkBlock 1 0 1 2 3 189 27 = true := by decide +kernel
private theorem palette_1_27_8 : checkBlock 1 0 1 2 3 216 27 = true := by decide +kernel
private theorem palette_1_27_9 : checkBlock 1 0 1 2 3 243 27 = true := by decide +kernel
private theorem palette_1_27_10 : checkBlock 1 0 1 2 3 270 27 = true := by decide +kernel
private theorem palette_1_27_11 : checkBlock 1 0 1 2 3 297 27 = true := by decide +kernel
private theorem palette_1_27_12 : checkBlock 1 0 1 2 3 324 27 = true := by decide +kernel
private theorem palette_1_27_13 : checkBlock 1 0 1 2 3 351 27 = true := by decide +kernel
private theorem palette_1_27_14 : checkBlock 1 0 1 2 3 378 27 = true := by decide +kernel
private theorem palette_1_27_15 : checkBlock 1 0 1 2 3 405 27 = true := by decide +kernel
private theorem palette_1_27_16 : checkBlock 1 0 1 2 3 432 27 = true := by decide +kernel
private theorem palette_1_27_17 : checkBlock 1 0 1 2 3 459 27 = true := by decide +kernel
private theorem palette_1_27_18 : checkBlock 1 0 1 2 3 486 27 = true := by decide +kernel
private theorem palette_1_27_19 : checkBlock 1 0 1 2 3 513 27 = true := by decide +kernel
private theorem palette_1_27_20 : checkBlock 1 0 1 2 3 540 27 = true := by decide +kernel
private theorem palette_1_27_21 : checkBlock 1 0 1 2 3 567 27 = true := by decide +kernel
private theorem palette_1_27_22 : checkBlock 1 0 1 2 3 594 27 = true := by decide +kernel
private theorem palette_1_27_23 : checkBlock 1 0 1 2 3 621 27 = true := by decide +kernel
private theorem palette_1_27_24 : checkBlock 1 0 1 2 3 648 27 = true := by decide +kernel
private theorem palette_1_27_25 : checkBlock 1 0 1 2 3 675 27 = true := by decide +kernel
private theorem palette_1_27_26 : checkBlock 1 0 1 2 3 702 27 = true := by decide +kernel

private theorem palette_1_27 : checkPalette 1 27 = true := by
  apply checkPalette_of_full 1 27
  apply coverOrientations 1 0 1 2 3
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_27_0
    | ⟨1,_⟩ => palette_1_27_1
    | ⟨2,_⟩ => palette_1_27_2
    | ⟨3,_⟩ => palette_1_27_3
    | ⟨4,_⟩ => palette_1_27_4
    | ⟨5,_⟩ => palette_1_27_5
    | ⟨6,_⟩ => palette_1_27_6
    | ⟨7,_⟩ => palette_1_27_7
    | ⟨8,_⟩ => palette_1_27_8
    | ⟨9,_⟩ => palette_1_27_9
    | ⟨10,_⟩ => palette_1_27_10
    | ⟨11,_⟩ => palette_1_27_11
    | ⟨12,_⟩ => palette_1_27_12
    | ⟨13,_⟩ => palette_1_27_13
    | ⟨14,_⟩ => palette_1_27_14
    | ⟨15,_⟩ => palette_1_27_15
    | ⟨16,_⟩ => palette_1_27_16
    | ⟨17,_⟩ => palette_1_27_17
    | ⟨18,_⟩ => palette_1_27_18
    | ⟨19,_⟩ => palette_1_27_19
    | ⟨20,_⟩ => palette_1_27_20
    | ⟨21,_⟩ => palette_1_27_21
    | ⟨22,_⟩ => palette_1_27_22
    | ⟨23,_⟩ => palette_1_27_23
    | ⟨24,_⟩ => palette_1_27_24
    | ⟨25,_⟩ => palette_1_27_25
    | ⟨26,_⟩ => palette_1_27_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_28 : checkPalette 1 28 = true := by decide +kernel
private theorem palette_1_29 : checkPalette 1 29 = true := by decide +kernel
private theorem palette_1_30 : checkPalette 1 30 = true := by decide +kernel
private theorem palette_1_31_0 : checkBlock 1 0 1 3 3 0 27 = true := by decide +kernel
private theorem palette_1_31_1 : checkBlock 1 0 1 3 3 27 27 = true := by decide +kernel
private theorem palette_1_31_2 : checkBlock 1 0 1 3 3 54 27 = true := by decide +kernel
private theorem palette_1_31_3 : checkBlock 1 0 1 3 3 81 27 = true := by decide +kernel
private theorem palette_1_31_4 : checkBlock 1 0 1 3 3 108 27 = true := by decide +kernel
private theorem palette_1_31_5 : checkBlock 1 0 1 3 3 135 27 = true := by decide +kernel
private theorem palette_1_31_6 : checkBlock 1 0 1 3 3 162 27 = true := by decide +kernel
private theorem palette_1_31_7 : checkBlock 1 0 1 3 3 189 27 = true := by decide +kernel
private theorem palette_1_31_8 : checkBlock 1 0 1 3 3 216 27 = true := by decide +kernel
private theorem palette_1_31_9 : checkBlock 1 0 1 3 3 243 27 = true := by decide +kernel
private theorem palette_1_31_10 : checkBlock 1 0 1 3 3 270 27 = true := by decide +kernel
private theorem palette_1_31_11 : checkBlock 1 0 1 3 3 297 27 = true := by decide +kernel
private theorem palette_1_31_12 : checkBlock 1 0 1 3 3 324 27 = true := by decide +kernel
private theorem palette_1_31_13 : checkBlock 1 0 1 3 3 351 27 = true := by decide +kernel
private theorem palette_1_31_14 : checkBlock 1 0 1 3 3 378 27 = true := by decide +kernel
private theorem palette_1_31_15 : checkBlock 1 0 1 3 3 405 27 = true := by decide +kernel
private theorem palette_1_31_16 : checkBlock 1 0 1 3 3 432 27 = true := by decide +kernel
private theorem palette_1_31_17 : checkBlock 1 0 1 3 3 459 27 = true := by decide +kernel
private theorem palette_1_31_18 : checkBlock 1 0 1 3 3 486 27 = true := by decide +kernel
private theorem palette_1_31_19 : checkBlock 1 0 1 3 3 513 27 = true := by decide +kernel
private theorem palette_1_31_20 : checkBlock 1 0 1 3 3 540 27 = true := by decide +kernel
private theorem palette_1_31_21 : checkBlock 1 0 1 3 3 567 27 = true := by decide +kernel
private theorem palette_1_31_22 : checkBlock 1 0 1 3 3 594 27 = true := by decide +kernel
private theorem palette_1_31_23 : checkBlock 1 0 1 3 3 621 27 = true := by decide +kernel
private theorem palette_1_31_24 : checkBlock 1 0 1 3 3 648 27 = true := by decide +kernel
private theorem palette_1_31_25 : checkBlock 1 0 1 3 3 675 27 = true := by decide +kernel
private theorem palette_1_31_26 : checkBlock 1 0 1 3 3 702 27 = true := by decide +kernel

private theorem palette_1_31 : checkPalette 1 31 = true := by
  apply checkPalette_of_full 1 31
  apply coverOrientations 1 0 1 3 3
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_31_0
    | ⟨1,_⟩ => palette_1_31_1
    | ⟨2,_⟩ => palette_1_31_2
    | ⟨3,_⟩ => palette_1_31_3
    | ⟨4,_⟩ => palette_1_31_4
    | ⟨5,_⟩ => palette_1_31_5
    | ⟨6,_⟩ => palette_1_31_6
    | ⟨7,_⟩ => palette_1_31_7
    | ⟨8,_⟩ => palette_1_31_8
    | ⟨9,_⟩ => palette_1_31_9
    | ⟨10,_⟩ => palette_1_31_10
    | ⟨11,_⟩ => palette_1_31_11
    | ⟨12,_⟩ => palette_1_31_12
    | ⟨13,_⟩ => palette_1_31_13
    | ⟨14,_⟩ => palette_1_31_14
    | ⟨15,_⟩ => palette_1_31_15
    | ⟨16,_⟩ => palette_1_31_16
    | ⟨17,_⟩ => palette_1_31_17
    | ⟨18,_⟩ => palette_1_31_18
    | ⟨19,_⟩ => palette_1_31_19
    | ⟨20,_⟩ => palette_1_31_20
    | ⟨21,_⟩ => palette_1_31_21
    | ⟨22,_⟩ => palette_1_31_22
    | ⟨23,_⟩ => palette_1_31_23
    | ⟨24,_⟩ => palette_1_31_24
    | ⟨25,_⟩ => palette_1_31_25
    | ⟨26,_⟩ => palette_1_31_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_32 : checkPalette 1 32 = true := by decide +kernel
private theorem palette_1_33 : checkPalette 1 33 = true := by decide +kernel
private theorem palette_1_34 : checkPalette 1 34 = true := by decide +kernel
private theorem palette_1_35 : checkPalette 1 35 = true := by decide +kernel
private theorem palette_1_36 : checkPalette 1 36 = true := by decide +kernel
private theorem palette_1_37 : checkPalette 1 37 = true := by decide +kernel
private theorem palette_1_38 : checkPalette 1 38 = true := by decide +kernel
private theorem palette_1_39 : checkPalette 1 39 = true := by decide +kernel
private theorem palette_1_40 : checkPalette 1 40 = true := by decide +kernel
private theorem palette_1_41 : checkPalette 1 41 = true := by decide +kernel
private theorem palette_1_42_0 : checkBlock 1 0 2 2 2 0 27 = true := by decide +kernel
private theorem palette_1_42_1 : checkBlock 1 0 2 2 2 27 27 = true := by decide +kernel
private theorem palette_1_42_2 : checkBlock 1 0 2 2 2 54 27 = true := by decide +kernel
private theorem palette_1_42_3 : checkBlock 1 0 2 2 2 81 27 = true := by decide +kernel
private theorem palette_1_42_4 : checkBlock 1 0 2 2 2 108 27 = true := by decide +kernel
private theorem palette_1_42_5 : checkBlock 1 0 2 2 2 135 27 = true := by decide +kernel
private theorem palette_1_42_6 : checkBlock 1 0 2 2 2 162 27 = true := by decide +kernel
private theorem palette_1_42_7 : checkBlock 1 0 2 2 2 189 27 = true := by decide +kernel
private theorem palette_1_42_8 : checkBlock 1 0 2 2 2 216 27 = true := by decide +kernel
private theorem palette_1_42_9 : checkBlock 1 0 2 2 2 243 27 = true := by decide +kernel
private theorem palette_1_42_10 : checkBlock 1 0 2 2 2 270 27 = true := by decide +kernel
private theorem palette_1_42_11 : checkBlock 1 0 2 2 2 297 27 = true := by decide +kernel
private theorem palette_1_42_12 : checkBlock 1 0 2 2 2 324 27 = true := by decide +kernel
private theorem palette_1_42_13 : checkBlock 1 0 2 2 2 351 27 = true := by decide +kernel
private theorem palette_1_42_14 : checkBlock 1 0 2 2 2 378 27 = true := by decide +kernel
private theorem palette_1_42_15 : checkBlock 1 0 2 2 2 405 27 = true := by decide +kernel
private theorem palette_1_42_16 : checkBlock 1 0 2 2 2 432 27 = true := by decide +kernel
private theorem palette_1_42_17 : checkBlock 1 0 2 2 2 459 27 = true := by decide +kernel
private theorem palette_1_42_18 : checkBlock 1 0 2 2 2 486 27 = true := by decide +kernel
private theorem palette_1_42_19 : checkBlock 1 0 2 2 2 513 27 = true := by decide +kernel
private theorem palette_1_42_20 : checkBlock 1 0 2 2 2 540 27 = true := by decide +kernel
private theorem palette_1_42_21 : checkBlock 1 0 2 2 2 567 27 = true := by decide +kernel
private theorem palette_1_42_22 : checkBlock 1 0 2 2 2 594 27 = true := by decide +kernel
private theorem palette_1_42_23 : checkBlock 1 0 2 2 2 621 27 = true := by decide +kernel
private theorem palette_1_42_24 : checkBlock 1 0 2 2 2 648 27 = true := by decide +kernel
private theorem palette_1_42_25 : checkBlock 1 0 2 2 2 675 27 = true := by decide +kernel
private theorem palette_1_42_26 : checkBlock 1 0 2 2 2 702 27 = true := by decide +kernel

private theorem palette_1_42 : checkPalette 1 42 = true := by
  apply checkPalette_of_full 1 42
  apply coverOrientations 1 0 2 2 2
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_42_0
    | ⟨1,_⟩ => palette_1_42_1
    | ⟨2,_⟩ => palette_1_42_2
    | ⟨3,_⟩ => palette_1_42_3
    | ⟨4,_⟩ => palette_1_42_4
    | ⟨5,_⟩ => palette_1_42_5
    | ⟨6,_⟩ => palette_1_42_6
    | ⟨7,_⟩ => palette_1_42_7
    | ⟨8,_⟩ => palette_1_42_8
    | ⟨9,_⟩ => palette_1_42_9
    | ⟨10,_⟩ => palette_1_42_10
    | ⟨11,_⟩ => palette_1_42_11
    | ⟨12,_⟩ => palette_1_42_12
    | ⟨13,_⟩ => palette_1_42_13
    | ⟨14,_⟩ => palette_1_42_14
    | ⟨15,_⟩ => palette_1_42_15
    | ⟨16,_⟩ => palette_1_42_16
    | ⟨17,_⟩ => palette_1_42_17
    | ⟨18,_⟩ => palette_1_42_18
    | ⟨19,_⟩ => palette_1_42_19
    | ⟨20,_⟩ => palette_1_42_20
    | ⟨21,_⟩ => palette_1_42_21
    | ⟨22,_⟩ => palette_1_42_22
    | ⟨23,_⟩ => palette_1_42_23
    | ⟨24,_⟩ => palette_1_42_24
    | ⟨25,_⟩ => palette_1_42_25
    | ⟨26,_⟩ => palette_1_42_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_43_0 : checkBlock 1 0 2 2 3 0 27 = true := by decide +kernel
private theorem palette_1_43_1 : checkBlock 1 0 2 2 3 27 27 = true := by decide +kernel
private theorem palette_1_43_2 : checkBlock 1 0 2 2 3 54 27 = true := by decide +kernel
private theorem palette_1_43_3 : checkBlock 1 0 2 2 3 81 27 = true := by decide +kernel
private theorem palette_1_43_4 : checkBlock 1 0 2 2 3 108 27 = true := by decide +kernel
private theorem palette_1_43_5 : checkBlock 1 0 2 2 3 135 27 = true := by decide +kernel
private theorem palette_1_43_6 : checkBlock 1 0 2 2 3 162 27 = true := by decide +kernel
private theorem palette_1_43_7 : checkBlock 1 0 2 2 3 189 27 = true := by decide +kernel
private theorem palette_1_43_8 : checkBlock 1 0 2 2 3 216 27 = true := by decide +kernel
private theorem palette_1_43_9 : checkBlock 1 0 2 2 3 243 27 = true := by decide +kernel
private theorem palette_1_43_10 : checkBlock 1 0 2 2 3 270 27 = true := by decide +kernel
private theorem palette_1_43_11 : checkBlock 1 0 2 2 3 297 27 = true := by decide +kernel
private theorem palette_1_43_12 : checkBlock 1 0 2 2 3 324 27 = true := by decide +kernel
private theorem palette_1_43_13 : checkBlock 1 0 2 2 3 351 27 = true := by decide +kernel
private theorem palette_1_43_14 : checkBlock 1 0 2 2 3 378 27 = true := by decide +kernel
private theorem palette_1_43_15 : checkBlock 1 0 2 2 3 405 27 = true := by decide +kernel
private theorem palette_1_43_16 : checkBlock 1 0 2 2 3 432 27 = true := by decide +kernel
private theorem palette_1_43_17 : checkBlock 1 0 2 2 3 459 27 = true := by decide +kernel
private theorem palette_1_43_18 : checkBlock 1 0 2 2 3 486 27 = true := by decide +kernel
private theorem palette_1_43_19 : checkBlock 1 0 2 2 3 513 27 = true := by decide +kernel
private theorem palette_1_43_20 : checkBlock 1 0 2 2 3 540 27 = true := by decide +kernel
private theorem palette_1_43_21 : checkBlock 1 0 2 2 3 567 27 = true := by decide +kernel
private theorem palette_1_43_22 : checkBlock 1 0 2 2 3 594 27 = true := by decide +kernel
private theorem palette_1_43_23 : checkBlock 1 0 2 2 3 621 27 = true := by decide +kernel
private theorem palette_1_43_24 : checkBlock 1 0 2 2 3 648 27 = true := by decide +kernel
private theorem palette_1_43_25 : checkBlock 1 0 2 2 3 675 27 = true := by decide +kernel
private theorem palette_1_43_26 : checkBlock 1 0 2 2 3 702 27 = true := by decide +kernel

private theorem palette_1_43 : checkPalette 1 43 = true := by
  apply checkPalette_of_full 1 43
  apply coverOrientations 1 0 2 2 3
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_43_0
    | ⟨1,_⟩ => palette_1_43_1
    | ⟨2,_⟩ => palette_1_43_2
    | ⟨3,_⟩ => palette_1_43_3
    | ⟨4,_⟩ => palette_1_43_4
    | ⟨5,_⟩ => palette_1_43_5
    | ⟨6,_⟩ => palette_1_43_6
    | ⟨7,_⟩ => palette_1_43_7
    | ⟨8,_⟩ => palette_1_43_8
    | ⟨9,_⟩ => palette_1_43_9
    | ⟨10,_⟩ => palette_1_43_10
    | ⟨11,_⟩ => palette_1_43_11
    | ⟨12,_⟩ => palette_1_43_12
    | ⟨13,_⟩ => palette_1_43_13
    | ⟨14,_⟩ => palette_1_43_14
    | ⟨15,_⟩ => palette_1_43_15
    | ⟨16,_⟩ => palette_1_43_16
    | ⟨17,_⟩ => palette_1_43_17
    | ⟨18,_⟩ => palette_1_43_18
    | ⟨19,_⟩ => palette_1_43_19
    | ⟨20,_⟩ => palette_1_43_20
    | ⟨21,_⟩ => palette_1_43_21
    | ⟨22,_⟩ => palette_1_43_22
    | ⟨23,_⟩ => palette_1_43_23
    | ⟨24,_⟩ => palette_1_43_24
    | ⟨25,_⟩ => palette_1_43_25
    | ⟨26,_⟩ => palette_1_43_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_44 : checkPalette 1 44 = true := by decide +kernel
private theorem palette_1_45 : checkPalette 1 45 = true := by decide +kernel
private theorem palette_1_46 : checkPalette 1 46 = true := by decide +kernel
private theorem palette_1_47_0 : checkBlock 1 0 2 3 3 0 27 = true := by decide +kernel
private theorem palette_1_47_1 : checkBlock 1 0 2 3 3 27 27 = true := by decide +kernel
private theorem palette_1_47_2 : checkBlock 1 0 2 3 3 54 27 = true := by decide +kernel
private theorem palette_1_47_3 : checkBlock 1 0 2 3 3 81 27 = true := by decide +kernel
private theorem palette_1_47_4 : checkBlock 1 0 2 3 3 108 27 = true := by decide +kernel
private theorem palette_1_47_5 : checkBlock 1 0 2 3 3 135 27 = true := by decide +kernel
private theorem palette_1_47_6 : checkBlock 1 0 2 3 3 162 27 = true := by decide +kernel
private theorem palette_1_47_7 : checkBlock 1 0 2 3 3 189 27 = true := by decide +kernel
private theorem palette_1_47_8 : checkBlock 1 0 2 3 3 216 27 = true := by decide +kernel
private theorem palette_1_47_9 : checkBlock 1 0 2 3 3 243 27 = true := by decide +kernel
private theorem palette_1_47_10 : checkBlock 1 0 2 3 3 270 27 = true := by decide +kernel
private theorem palette_1_47_11 : checkBlock 1 0 2 3 3 297 27 = true := by decide +kernel
private theorem palette_1_47_12 : checkBlock 1 0 2 3 3 324 27 = true := by decide +kernel
private theorem palette_1_47_13 : checkBlock 1 0 2 3 3 351 27 = true := by decide +kernel
private theorem palette_1_47_14 : checkBlock 1 0 2 3 3 378 27 = true := by decide +kernel
private theorem palette_1_47_15 : checkBlock 1 0 2 3 3 405 27 = true := by decide +kernel
private theorem palette_1_47_16 : checkBlock 1 0 2 3 3 432 27 = true := by decide +kernel
private theorem palette_1_47_17 : checkBlock 1 0 2 3 3 459 27 = true := by decide +kernel
private theorem palette_1_47_18 : checkBlock 1 0 2 3 3 486 27 = true := by decide +kernel
private theorem palette_1_47_19 : checkBlock 1 0 2 3 3 513 27 = true := by decide +kernel
private theorem palette_1_47_20 : checkBlock 1 0 2 3 3 540 27 = true := by decide +kernel
private theorem palette_1_47_21 : checkBlock 1 0 2 3 3 567 27 = true := by decide +kernel
private theorem palette_1_47_22 : checkBlock 1 0 2 3 3 594 27 = true := by decide +kernel
private theorem palette_1_47_23 : checkBlock 1 0 2 3 3 621 27 = true := by decide +kernel
private theorem palette_1_47_24 : checkBlock 1 0 2 3 3 648 27 = true := by decide +kernel
private theorem palette_1_47_25 : checkBlock 1 0 2 3 3 675 27 = true := by decide +kernel
private theorem palette_1_47_26 : checkBlock 1 0 2 3 3 702 27 = true := by decide +kernel

private theorem palette_1_47 : checkPalette 1 47 = true := by
  apply checkPalette_of_full 1 47
  apply coverOrientations 1 0 2 3 3
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_47_0
    | ⟨1,_⟩ => palette_1_47_1
    | ⟨2,_⟩ => palette_1_47_2
    | ⟨3,_⟩ => palette_1_47_3
    | ⟨4,_⟩ => palette_1_47_4
    | ⟨5,_⟩ => palette_1_47_5
    | ⟨6,_⟩ => palette_1_47_6
    | ⟨7,_⟩ => palette_1_47_7
    | ⟨8,_⟩ => palette_1_47_8
    | ⟨9,_⟩ => palette_1_47_9
    | ⟨10,_⟩ => palette_1_47_10
    | ⟨11,_⟩ => palette_1_47_11
    | ⟨12,_⟩ => palette_1_47_12
    | ⟨13,_⟩ => palette_1_47_13
    | ⟨14,_⟩ => palette_1_47_14
    | ⟨15,_⟩ => palette_1_47_15
    | ⟨16,_⟩ => palette_1_47_16
    | ⟨17,_⟩ => palette_1_47_17
    | ⟨18,_⟩ => palette_1_47_18
    | ⟨19,_⟩ => palette_1_47_19
    | ⟨20,_⟩ => palette_1_47_20
    | ⟨21,_⟩ => palette_1_47_21
    | ⟨22,_⟩ => palette_1_47_22
    | ⟨23,_⟩ => palette_1_47_23
    | ⟨24,_⟩ => palette_1_47_24
    | ⟨25,_⟩ => palette_1_47_25
    | ⟨26,_⟩ => palette_1_47_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_48 : checkPalette 1 48 = true := by decide +kernel
private theorem palette_1_49 : checkPalette 1 49 = true := by decide +kernel
private theorem palette_1_50 : checkPalette 1 50 = true := by decide +kernel
private theorem palette_1_51 : checkPalette 1 51 = true := by decide +kernel
private theorem palette_1_52 : checkPalette 1 52 = true := by decide +kernel
private theorem palette_1_53 : checkPalette 1 53 = true := by decide +kernel
private theorem palette_1_54 : checkPalette 1 54 = true := by decide +kernel
private theorem palette_1_55 : checkPalette 1 55 = true := by decide +kernel
private theorem palette_1_56 : checkPalette 1 56 = true := by decide +kernel
private theorem palette_1_57 : checkPalette 1 57 = true := by decide +kernel
private theorem palette_1_58 : checkPalette 1 58 = true := by decide +kernel
private theorem palette_1_59 : checkPalette 1 59 = true := by decide +kernel
private theorem palette_1_60 : checkPalette 1 60 = true := by decide +kernel
private theorem palette_1_61 : checkPalette 1 61 = true := by decide +kernel
private theorem palette_1_62 : checkPalette 1 62 = true := by decide +kernel
private theorem palette_1_63_0 : checkBlock 1 0 3 3 3 0 27 = true := by decide +kernel
private theorem palette_1_63_1 : checkBlock 1 0 3 3 3 27 27 = true := by decide +kernel
private theorem palette_1_63_2 : checkBlock 1 0 3 3 3 54 27 = true := by decide +kernel
private theorem palette_1_63_3 : checkBlock 1 0 3 3 3 81 27 = true := by decide +kernel
private theorem palette_1_63_4 : checkBlock 1 0 3 3 3 108 27 = true := by decide +kernel
private theorem palette_1_63_5 : checkBlock 1 0 3 3 3 135 27 = true := by decide +kernel
private theorem palette_1_63_6 : checkBlock 1 0 3 3 3 162 27 = true := by decide +kernel
private theorem palette_1_63_7 : checkBlock 1 0 3 3 3 189 27 = true := by decide +kernel
private theorem palette_1_63_8 : checkBlock 1 0 3 3 3 216 27 = true := by decide +kernel
private theorem palette_1_63_9 : checkBlock 1 0 3 3 3 243 27 = true := by decide +kernel
private theorem palette_1_63_10 : checkBlock 1 0 3 3 3 270 27 = true := by decide +kernel
private theorem palette_1_63_11 : checkBlock 1 0 3 3 3 297 27 = true := by decide +kernel
private theorem palette_1_63_12 : checkBlock 1 0 3 3 3 324 27 = true := by decide +kernel
private theorem palette_1_63_13 : checkBlock 1 0 3 3 3 351 27 = true := by decide +kernel
private theorem palette_1_63_14 : checkBlock 1 0 3 3 3 378 27 = true := by decide +kernel
private theorem palette_1_63_15 : checkBlock 1 0 3 3 3 405 27 = true := by decide +kernel
private theorem palette_1_63_16 : checkBlock 1 0 3 3 3 432 27 = true := by decide +kernel
private theorem palette_1_63_17 : checkBlock 1 0 3 3 3 459 27 = true := by decide +kernel
private theorem palette_1_63_18 : checkBlock 1 0 3 3 3 486 27 = true := by decide +kernel
private theorem palette_1_63_19 : checkBlock 1 0 3 3 3 513 27 = true := by decide +kernel
private theorem palette_1_63_20 : checkBlock 1 0 3 3 3 540 27 = true := by decide +kernel
private theorem palette_1_63_21 : checkBlock 1 0 3 3 3 567 27 = true := by decide +kernel
private theorem palette_1_63_22 : checkBlock 1 0 3 3 3 594 27 = true := by decide +kernel
private theorem palette_1_63_23 : checkBlock 1 0 3 3 3 621 27 = true := by decide +kernel
private theorem palette_1_63_24 : checkBlock 1 0 3 3 3 648 27 = true := by decide +kernel
private theorem palette_1_63_25 : checkBlock 1 0 3 3 3 675 27 = true := by decide +kernel
private theorem palette_1_63_26 : checkBlock 1 0 3 3 3 702 27 = true := by decide +kernel

private theorem palette_1_63 : checkPalette 1 63 = true := by
  apply checkPalette_of_full 1 63
  apply coverOrientations 1 0 3 3 3
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_63_0
    | ⟨1,_⟩ => palette_1_63_1
    | ⟨2,_⟩ => palette_1_63_2
    | ⟨3,_⟩ => palette_1_63_3
    | ⟨4,_⟩ => palette_1_63_4
    | ⟨5,_⟩ => palette_1_63_5
    | ⟨6,_⟩ => palette_1_63_6
    | ⟨7,_⟩ => palette_1_63_7
    | ⟨8,_⟩ => palette_1_63_8
    | ⟨9,_⟩ => palette_1_63_9
    | ⟨10,_⟩ => palette_1_63_10
    | ⟨11,_⟩ => palette_1_63_11
    | ⟨12,_⟩ => palette_1_63_12
    | ⟨13,_⟩ => palette_1_63_13
    | ⟨14,_⟩ => palette_1_63_14
    | ⟨15,_⟩ => palette_1_63_15
    | ⟨16,_⟩ => palette_1_63_16
    | ⟨17,_⟩ => palette_1_63_17
    | ⟨18,_⟩ => palette_1_63_18
    | ⟨19,_⟩ => palette_1_63_19
    | ⟨20,_⟩ => palette_1_63_20
    | ⟨21,_⟩ => palette_1_63_21
    | ⟨22,_⟩ => palette_1_63_22
    | ⟨23,_⟩ => palette_1_63_23
    | ⟨24,_⟩ => palette_1_63_24
    | ⟨25,_⟩ => palette_1_63_25
    | ⟨26,_⟩ => palette_1_63_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_64 : checkPalette 1 64 = true := by decide +kernel
private theorem palette_1_65 : checkPalette 1 65 = true := by decide +kernel
private theorem palette_1_66 : checkPalette 1 66 = true := by decide +kernel
private theorem palette_1_67 : checkPalette 1 67 = true := by decide +kernel
private theorem palette_1_68 : checkPalette 1 68 = true := by decide +kernel
private theorem palette_1_69 : checkPalette 1 69 = true := by decide +kernel
private theorem palette_1_70 : checkPalette 1 70 = true := by decide +kernel
private theorem palette_1_71 : checkPalette 1 71 = true := by decide +kernel
private theorem palette_1_72 : checkPalette 1 72 = true := by decide +kernel
private theorem palette_1_73 : checkPalette 1 73 = true := by decide +kernel
private theorem palette_1_74 : checkPalette 1 74 = true := by decide +kernel
private theorem palette_1_75 : checkPalette 1 75 = true := by decide +kernel
private theorem palette_1_76 : checkPalette 1 76 = true := by decide +kernel
private theorem palette_1_77 : checkPalette 1 77 = true := by decide +kernel
private theorem palette_1_78 : checkPalette 1 78 = true := by decide +kernel
private theorem palette_1_79 : checkPalette 1 79 = true := by decide +kernel
private theorem palette_1_80 : checkPalette 1 80 = true := by decide +kernel
private theorem palette_1_81 : checkPalette 1 81 = true := by decide +kernel
private theorem palette_1_82 : checkPalette 1 82 = true := by decide +kernel
private theorem palette_1_83 : checkPalette 1 83 = true := by decide +kernel
private theorem palette_1_84 : checkPalette 1 84 = true := by decide +kernel
private theorem palette_1_85 : checkPalette 1 85 = true := by decide +kernel
private theorem palette_1_86 : checkPalette 1 86 = true := by decide +kernel
private theorem palette_1_87 : checkPalette 1 87 = true := by decide +kernel
private theorem palette_1_88 : checkPalette 1 88 = true := by decide +kernel
private theorem palette_1_89 : checkPalette 1 89 = true := by decide +kernel
private theorem palette_1_90 : checkPalette 1 90 = true := by decide +kernel
private theorem palette_1_91 : checkPalette 1 91 = true := by decide +kernel
private theorem palette_1_92 : checkPalette 1 92 = true := by decide +kernel
private theorem palette_1_93 : checkPalette 1 93 = true := by decide +kernel
private theorem palette_1_94 : checkPalette 1 94 = true := by decide +kernel
private theorem palette_1_95 : checkPalette 1 95 = true := by decide +kernel
private theorem palette_1_96 : checkPalette 1 96 = true := by decide +kernel
private theorem palette_1_97 : checkPalette 1 97 = true := by decide +kernel
private theorem palette_1_98 : checkPalette 1 98 = true := by decide +kernel
private theorem palette_1_99 : checkPalette 1 99 = true := by decide +kernel
private theorem palette_1_100 : checkPalette 1 100 = true := by decide +kernel
private theorem palette_1_101 : checkPalette 1 101 = true := by decide +kernel
private theorem palette_1_102 : checkPalette 1 102 = true := by decide +kernel
private theorem palette_1_103 : checkPalette 1 103 = true := by decide +kernel
private theorem palette_1_104 : checkPalette 1 104 = true := by decide +kernel
private theorem palette_1_105 : checkPalette 1 105 = true := by decide +kernel
private theorem palette_1_106_0 : checkBlock 1 1 2 2 2 0 27 = true := by decide +kernel
private theorem palette_1_106_1 : checkBlock 1 1 2 2 2 27 27 = true := by decide +kernel
private theorem palette_1_106_2 : checkBlock 1 1 2 2 2 54 27 = true := by decide +kernel
private theorem palette_1_106_3 : checkBlock 1 1 2 2 2 81 27 = true := by decide +kernel
private theorem palette_1_106_4 : checkBlock 1 1 2 2 2 108 27 = true := by decide +kernel
private theorem palette_1_106_5 : checkBlock 1 1 2 2 2 135 27 = true := by decide +kernel
private theorem palette_1_106_6 : checkBlock 1 1 2 2 2 162 27 = true := by decide +kernel
private theorem palette_1_106_7 : checkBlock 1 1 2 2 2 189 27 = true := by decide +kernel
private theorem palette_1_106_8 : checkBlock 1 1 2 2 2 216 27 = true := by decide +kernel
private theorem palette_1_106_9 : checkBlock 1 1 2 2 2 243 27 = true := by decide +kernel
private theorem palette_1_106_10 : checkBlock 1 1 2 2 2 270 27 = true := by decide +kernel
private theorem palette_1_106_11 : checkBlock 1 1 2 2 2 297 27 = true := by decide +kernel
private theorem palette_1_106_12 : checkBlock 1 1 2 2 2 324 27 = true := by decide +kernel
private theorem palette_1_106_13 : checkBlock 1 1 2 2 2 351 27 = true := by decide +kernel
private theorem palette_1_106_14 : checkBlock 1 1 2 2 2 378 27 = true := by decide +kernel
private theorem palette_1_106_15 : checkBlock 1 1 2 2 2 405 27 = true := by decide +kernel
private theorem palette_1_106_16 : checkBlock 1 1 2 2 2 432 27 = true := by decide +kernel
private theorem palette_1_106_17 : checkBlock 1 1 2 2 2 459 27 = true := by decide +kernel
private theorem palette_1_106_18 : checkBlock 1 1 2 2 2 486 27 = true := by decide +kernel
private theorem palette_1_106_19 : checkBlock 1 1 2 2 2 513 27 = true := by decide +kernel
private theorem palette_1_106_20 : checkBlock 1 1 2 2 2 540 27 = true := by decide +kernel
private theorem palette_1_106_21 : checkBlock 1 1 2 2 2 567 27 = true := by decide +kernel
private theorem palette_1_106_22 : checkBlock 1 1 2 2 2 594 27 = true := by decide +kernel
private theorem palette_1_106_23 : checkBlock 1 1 2 2 2 621 27 = true := by decide +kernel
private theorem palette_1_106_24 : checkBlock 1 1 2 2 2 648 27 = true := by decide +kernel
private theorem palette_1_106_25 : checkBlock 1 1 2 2 2 675 27 = true := by decide +kernel
private theorem palette_1_106_26 : checkBlock 1 1 2 2 2 702 27 = true := by decide +kernel

private theorem palette_1_106 : checkPalette 1 106 = true := by
  apply checkPalette_of_full 1 106
  apply coverOrientations 1 1 2 2 2
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_106_0
    | ⟨1,_⟩ => palette_1_106_1
    | ⟨2,_⟩ => palette_1_106_2
    | ⟨3,_⟩ => palette_1_106_3
    | ⟨4,_⟩ => palette_1_106_4
    | ⟨5,_⟩ => palette_1_106_5
    | ⟨6,_⟩ => palette_1_106_6
    | ⟨7,_⟩ => palette_1_106_7
    | ⟨8,_⟩ => palette_1_106_8
    | ⟨9,_⟩ => palette_1_106_9
    | ⟨10,_⟩ => palette_1_106_10
    | ⟨11,_⟩ => palette_1_106_11
    | ⟨12,_⟩ => palette_1_106_12
    | ⟨13,_⟩ => palette_1_106_13
    | ⟨14,_⟩ => palette_1_106_14
    | ⟨15,_⟩ => palette_1_106_15
    | ⟨16,_⟩ => palette_1_106_16
    | ⟨17,_⟩ => palette_1_106_17
    | ⟨18,_⟩ => palette_1_106_18
    | ⟨19,_⟩ => palette_1_106_19
    | ⟨20,_⟩ => palette_1_106_20
    | ⟨21,_⟩ => palette_1_106_21
    | ⟨22,_⟩ => palette_1_106_22
    | ⟨23,_⟩ => palette_1_106_23
    | ⟨24,_⟩ => palette_1_106_24
    | ⟨25,_⟩ => palette_1_106_25
    | ⟨26,_⟩ => palette_1_106_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_107_0 : checkBlock 1 1 2 2 3 0 27 = true := by decide +kernel
private theorem palette_1_107_1 : checkBlock 1 1 2 2 3 27 27 = true := by decide +kernel
private theorem palette_1_107_2 : checkBlock 1 1 2 2 3 54 27 = true := by decide +kernel
private theorem palette_1_107_3 : checkBlock 1 1 2 2 3 81 27 = true := by decide +kernel
private theorem palette_1_107_4 : checkBlock 1 1 2 2 3 108 27 = true := by decide +kernel
private theorem palette_1_107_5 : checkBlock 1 1 2 2 3 135 27 = true := by decide +kernel
private theorem palette_1_107_6 : checkBlock 1 1 2 2 3 162 27 = true := by decide +kernel
private theorem palette_1_107_7 : checkBlock 1 1 2 2 3 189 27 = true := by decide +kernel
private theorem palette_1_107_8 : checkBlock 1 1 2 2 3 216 27 = true := by decide +kernel
private theorem palette_1_107_9 : checkBlock 1 1 2 2 3 243 27 = true := by decide +kernel
private theorem palette_1_107_10 : checkBlock 1 1 2 2 3 270 27 = true := by decide +kernel
private theorem palette_1_107_11 : checkBlock 1 1 2 2 3 297 27 = true := by decide +kernel
private theorem palette_1_107_12 : checkBlock 1 1 2 2 3 324 27 = true := by decide +kernel
private theorem palette_1_107_13 : checkBlock 1 1 2 2 3 351 27 = true := by decide +kernel
private theorem palette_1_107_14 : checkBlock 1 1 2 2 3 378 27 = true := by decide +kernel
private theorem palette_1_107_15 : checkBlock 1 1 2 2 3 405 27 = true := by decide +kernel
private theorem palette_1_107_16 : checkBlock 1 1 2 2 3 432 27 = true := by decide +kernel
private theorem palette_1_107_17 : checkBlock 1 1 2 2 3 459 27 = true := by decide +kernel
private theorem palette_1_107_18 : checkBlock 1 1 2 2 3 486 27 = true := by decide +kernel
private theorem palette_1_107_19 : checkBlock 1 1 2 2 3 513 27 = true := by decide +kernel
private theorem palette_1_107_20 : checkBlock 1 1 2 2 3 540 27 = true := by decide +kernel
private theorem palette_1_107_21 : checkBlock 1 1 2 2 3 567 27 = true := by decide +kernel
private theorem palette_1_107_22 : checkBlock 1 1 2 2 3 594 27 = true := by decide +kernel
private theorem palette_1_107_23 : checkBlock 1 1 2 2 3 621 27 = true := by decide +kernel
private theorem palette_1_107_24 : checkBlock 1 1 2 2 3 648 27 = true := by decide +kernel
private theorem palette_1_107_25 : checkBlock 1 1 2 2 3 675 27 = true := by decide +kernel
private theorem palette_1_107_26 : checkBlock 1 1 2 2 3 702 27 = true := by decide +kernel

private theorem palette_1_107 : checkPalette 1 107 = true := by
  apply checkPalette_of_full 1 107
  apply coverOrientations 1 1 2 2 3
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_107_0
    | ⟨1,_⟩ => palette_1_107_1
    | ⟨2,_⟩ => palette_1_107_2
    | ⟨3,_⟩ => palette_1_107_3
    | ⟨4,_⟩ => palette_1_107_4
    | ⟨5,_⟩ => palette_1_107_5
    | ⟨6,_⟩ => palette_1_107_6
    | ⟨7,_⟩ => palette_1_107_7
    | ⟨8,_⟩ => palette_1_107_8
    | ⟨9,_⟩ => palette_1_107_9
    | ⟨10,_⟩ => palette_1_107_10
    | ⟨11,_⟩ => palette_1_107_11
    | ⟨12,_⟩ => palette_1_107_12
    | ⟨13,_⟩ => palette_1_107_13
    | ⟨14,_⟩ => palette_1_107_14
    | ⟨15,_⟩ => palette_1_107_15
    | ⟨16,_⟩ => palette_1_107_16
    | ⟨17,_⟩ => palette_1_107_17
    | ⟨18,_⟩ => palette_1_107_18
    | ⟨19,_⟩ => palette_1_107_19
    | ⟨20,_⟩ => palette_1_107_20
    | ⟨21,_⟩ => palette_1_107_21
    | ⟨22,_⟩ => palette_1_107_22
    | ⟨23,_⟩ => palette_1_107_23
    | ⟨24,_⟩ => palette_1_107_24
    | ⟨25,_⟩ => palette_1_107_25
    | ⟨26,_⟩ => palette_1_107_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_108 : checkPalette 1 108 = true := by decide +kernel
private theorem palette_1_109 : checkPalette 1 109 = true := by decide +kernel
private theorem palette_1_110 : checkPalette 1 110 = true := by decide +kernel
private theorem palette_1_111_0 : checkBlock 1 1 2 3 3 0 27 = true := by decide +kernel
private theorem palette_1_111_1 : checkBlock 1 1 2 3 3 27 27 = true := by decide +kernel
private theorem palette_1_111_2 : checkBlock 1 1 2 3 3 54 27 = true := by decide +kernel
private theorem palette_1_111_3 : checkBlock 1 1 2 3 3 81 27 = true := by decide +kernel
private theorem palette_1_111_4 : checkBlock 1 1 2 3 3 108 27 = true := by decide +kernel
private theorem palette_1_111_5 : checkBlock 1 1 2 3 3 135 27 = true := by decide +kernel
private theorem palette_1_111_6 : checkBlock 1 1 2 3 3 162 27 = true := by decide +kernel
private theorem palette_1_111_7 : checkBlock 1 1 2 3 3 189 27 = true := by decide +kernel
private theorem palette_1_111_8 : checkBlock 1 1 2 3 3 216 27 = true := by decide +kernel
private theorem palette_1_111_9 : checkBlock 1 1 2 3 3 243 27 = true := by decide +kernel
private theorem palette_1_111_10 : checkBlock 1 1 2 3 3 270 27 = true := by decide +kernel
private theorem palette_1_111_11 : checkBlock 1 1 2 3 3 297 27 = true := by decide +kernel
private theorem palette_1_111_12 : checkBlock 1 1 2 3 3 324 27 = true := by decide +kernel
private theorem palette_1_111_13 : checkBlock 1 1 2 3 3 351 27 = true := by decide +kernel
private theorem palette_1_111_14 : checkBlock 1 1 2 3 3 378 27 = true := by decide +kernel
private theorem palette_1_111_15 : checkBlock 1 1 2 3 3 405 27 = true := by decide +kernel
private theorem palette_1_111_16 : checkBlock 1 1 2 3 3 432 27 = true := by decide +kernel
private theorem palette_1_111_17 : checkBlock 1 1 2 3 3 459 27 = true := by decide +kernel
private theorem palette_1_111_18 : checkBlock 1 1 2 3 3 486 27 = true := by decide +kernel
private theorem palette_1_111_19 : checkBlock 1 1 2 3 3 513 27 = true := by decide +kernel
private theorem palette_1_111_20 : checkBlock 1 1 2 3 3 540 27 = true := by decide +kernel
private theorem palette_1_111_21 : checkBlock 1 1 2 3 3 567 27 = true := by decide +kernel
private theorem palette_1_111_22 : checkBlock 1 1 2 3 3 594 27 = true := by decide +kernel
private theorem palette_1_111_23 : checkBlock 1 1 2 3 3 621 27 = true := by decide +kernel
private theorem palette_1_111_24 : checkBlock 1 1 2 3 3 648 27 = true := by decide +kernel
private theorem palette_1_111_25 : checkBlock 1 1 2 3 3 675 27 = true := by decide +kernel
private theorem palette_1_111_26 : checkBlock 1 1 2 3 3 702 27 = true := by decide +kernel

private theorem palette_1_111 : checkPalette 1 111 = true := by
  apply checkPalette_of_full 1 111
  apply coverOrientations 1 1 2 3 3
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_111_0
    | ⟨1,_⟩ => palette_1_111_1
    | ⟨2,_⟩ => palette_1_111_2
    | ⟨3,_⟩ => palette_1_111_3
    | ⟨4,_⟩ => palette_1_111_4
    | ⟨5,_⟩ => palette_1_111_5
    | ⟨6,_⟩ => palette_1_111_6
    | ⟨7,_⟩ => palette_1_111_7
    | ⟨8,_⟩ => palette_1_111_8
    | ⟨9,_⟩ => palette_1_111_9
    | ⟨10,_⟩ => palette_1_111_10
    | ⟨11,_⟩ => palette_1_111_11
    | ⟨12,_⟩ => palette_1_111_12
    | ⟨13,_⟩ => palette_1_111_13
    | ⟨14,_⟩ => palette_1_111_14
    | ⟨15,_⟩ => palette_1_111_15
    | ⟨16,_⟩ => palette_1_111_16
    | ⟨17,_⟩ => palette_1_111_17
    | ⟨18,_⟩ => palette_1_111_18
    | ⟨19,_⟩ => palette_1_111_19
    | ⟨20,_⟩ => palette_1_111_20
    | ⟨21,_⟩ => palette_1_111_21
    | ⟨22,_⟩ => palette_1_111_22
    | ⟨23,_⟩ => palette_1_111_23
    | ⟨24,_⟩ => palette_1_111_24
    | ⟨25,_⟩ => palette_1_111_25
    | ⟨26,_⟩ => palette_1_111_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_112 : checkPalette 1 112 = true := by decide +kernel
private theorem palette_1_113 : checkPalette 1 113 = true := by decide +kernel
private theorem palette_1_114 : checkPalette 1 114 = true := by decide +kernel
private theorem palette_1_115 : checkPalette 1 115 = true := by decide +kernel
private theorem palette_1_116 : checkPalette 1 116 = true := by decide +kernel
private theorem palette_1_117 : checkPalette 1 117 = true := by decide +kernel
private theorem palette_1_118 : checkPalette 1 118 = true := by decide +kernel
private theorem palette_1_119 : checkPalette 1 119 = true := by decide +kernel
private theorem palette_1_120 : checkPalette 1 120 = true := by decide +kernel
private theorem palette_1_121 : checkPalette 1 121 = true := by decide +kernel
private theorem palette_1_122 : checkPalette 1 122 = true := by decide +kernel
private theorem palette_1_123 : checkPalette 1 123 = true := by decide +kernel
private theorem palette_1_124 : checkPalette 1 124 = true := by decide +kernel
private theorem palette_1_125 : checkPalette 1 125 = true := by decide +kernel
private theorem palette_1_126 : checkPalette 1 126 = true := by decide +kernel
private theorem palette_1_127_0 : checkBlock 1 1 3 3 3 0 27 = true := by decide +kernel
private theorem palette_1_127_1 : checkBlock 1 1 3 3 3 27 27 = true := by decide +kernel
private theorem palette_1_127_2 : checkBlock 1 1 3 3 3 54 27 = true := by decide +kernel
private theorem palette_1_127_3 : checkBlock 1 1 3 3 3 81 27 = true := by decide +kernel
private theorem palette_1_127_4 : checkBlock 1 1 3 3 3 108 27 = true := by decide +kernel
private theorem palette_1_127_5 : checkBlock 1 1 3 3 3 135 27 = true := by decide +kernel
private theorem palette_1_127_6 : checkBlock 1 1 3 3 3 162 27 = true := by decide +kernel
private theorem palette_1_127_7 : checkBlock 1 1 3 3 3 189 27 = true := by decide +kernel
private theorem palette_1_127_8 : checkBlock 1 1 3 3 3 216 27 = true := by decide +kernel
private theorem palette_1_127_9 : checkBlock 1 1 3 3 3 243 27 = true := by decide +kernel
private theorem palette_1_127_10 : checkBlock 1 1 3 3 3 270 27 = true := by decide +kernel
private theorem palette_1_127_11 : checkBlock 1 1 3 3 3 297 27 = true := by decide +kernel
private theorem palette_1_127_12 : checkBlock 1 1 3 3 3 324 27 = true := by decide +kernel
private theorem palette_1_127_13 : checkBlock 1 1 3 3 3 351 27 = true := by decide +kernel
private theorem palette_1_127_14 : checkBlock 1 1 3 3 3 378 27 = true := by decide +kernel
private theorem palette_1_127_15 : checkBlock 1 1 3 3 3 405 27 = true := by decide +kernel
private theorem palette_1_127_16 : checkBlock 1 1 3 3 3 432 27 = true := by decide +kernel
private theorem palette_1_127_17 : checkBlock 1 1 3 3 3 459 27 = true := by decide +kernel
private theorem palette_1_127_18 : checkBlock 1 1 3 3 3 486 27 = true := by decide +kernel
private theorem palette_1_127_19 : checkBlock 1 1 3 3 3 513 27 = true := by decide +kernel
private theorem palette_1_127_20 : checkBlock 1 1 3 3 3 540 27 = true := by decide +kernel
private theorem palette_1_127_21 : checkBlock 1 1 3 3 3 567 27 = true := by decide +kernel
private theorem palette_1_127_22 : checkBlock 1 1 3 3 3 594 27 = true := by decide +kernel
private theorem palette_1_127_23 : checkBlock 1 1 3 3 3 621 27 = true := by decide +kernel
private theorem palette_1_127_24 : checkBlock 1 1 3 3 3 648 27 = true := by decide +kernel
private theorem palette_1_127_25 : checkBlock 1 1 3 3 3 675 27 = true := by decide +kernel
private theorem palette_1_127_26 : checkBlock 1 1 3 3 3 702 27 = true := by decide +kernel

private theorem palette_1_127 : checkPalette 1 127 = true := by
  apply checkPalette_of_full 1 127
  apply coverOrientations 1 1 3 3 3
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_127_0
    | ⟨1,_⟩ => palette_1_127_1
    | ⟨2,_⟩ => palette_1_127_2
    | ⟨3,_⟩ => palette_1_127_3
    | ⟨4,_⟩ => palette_1_127_4
    | ⟨5,_⟩ => palette_1_127_5
    | ⟨6,_⟩ => palette_1_127_6
    | ⟨7,_⟩ => palette_1_127_7
    | ⟨8,_⟩ => palette_1_127_8
    | ⟨9,_⟩ => palette_1_127_9
    | ⟨10,_⟩ => palette_1_127_10
    | ⟨11,_⟩ => palette_1_127_11
    | ⟨12,_⟩ => palette_1_127_12
    | ⟨13,_⟩ => palette_1_127_13
    | ⟨14,_⟩ => palette_1_127_14
    | ⟨15,_⟩ => palette_1_127_15
    | ⟨16,_⟩ => palette_1_127_16
    | ⟨17,_⟩ => palette_1_127_17
    | ⟨18,_⟩ => palette_1_127_18
    | ⟨19,_⟩ => palette_1_127_19
    | ⟨20,_⟩ => palette_1_127_20
    | ⟨21,_⟩ => palette_1_127_21
    | ⟨22,_⟩ => palette_1_127_22
    | ⟨23,_⟩ => palette_1_127_23
    | ⟨24,_⟩ => palette_1_127_24
    | ⟨25,_⟩ => palette_1_127_25
    | ⟨26,_⟩ => palette_1_127_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_128 : checkPalette 1 128 = true := by decide +kernel
private theorem palette_1_129 : checkPalette 1 129 = true := by decide +kernel
private theorem palette_1_130 : checkPalette 1 130 = true := by decide +kernel
private theorem palette_1_131 : checkPalette 1 131 = true := by decide +kernel
private theorem palette_1_132 : checkPalette 1 132 = true := by decide +kernel
private theorem palette_1_133 : checkPalette 1 133 = true := by decide +kernel
private theorem palette_1_134 : checkPalette 1 134 = true := by decide +kernel
private theorem palette_1_135 : checkPalette 1 135 = true := by decide +kernel
private theorem palette_1_136 : checkPalette 1 136 = true := by decide +kernel
private theorem palette_1_137 : checkPalette 1 137 = true := by decide +kernel
private theorem palette_1_138 : checkPalette 1 138 = true := by decide +kernel
private theorem palette_1_139 : checkPalette 1 139 = true := by decide +kernel
private theorem palette_1_140 : checkPalette 1 140 = true := by decide +kernel
private theorem palette_1_141 : checkPalette 1 141 = true := by decide +kernel
private theorem palette_1_142 : checkPalette 1 142 = true := by decide +kernel
private theorem palette_1_143 : checkPalette 1 143 = true := by decide +kernel
private theorem palette_1_144 : checkPalette 1 144 = true := by decide +kernel
private theorem palette_1_145 : checkPalette 1 145 = true := by decide +kernel
private theorem palette_1_146 : checkPalette 1 146 = true := by decide +kernel
private theorem palette_1_147 : checkPalette 1 147 = true := by decide +kernel
private theorem palette_1_148 : checkPalette 1 148 = true := by decide +kernel
private theorem palette_1_149 : checkPalette 1 149 = true := by decide +kernel
private theorem palette_1_150 : checkPalette 1 150 = true := by decide +kernel
private theorem palette_1_151 : checkPalette 1 151 = true := by decide +kernel
private theorem palette_1_152 : checkPalette 1 152 = true := by decide +kernel
private theorem palette_1_153 : checkPalette 1 153 = true := by decide +kernel
private theorem palette_1_154 : checkPalette 1 154 = true := by decide +kernel
private theorem palette_1_155 : checkPalette 1 155 = true := by decide +kernel
private theorem palette_1_156 : checkPalette 1 156 = true := by decide +kernel
private theorem palette_1_157 : checkPalette 1 157 = true := by decide +kernel
private theorem palette_1_158 : checkPalette 1 158 = true := by decide +kernel
private theorem palette_1_159 : checkPalette 1 159 = true := by decide +kernel
private theorem palette_1_160 : checkPalette 1 160 = true := by decide +kernel
private theorem palette_1_161 : checkPalette 1 161 = true := by decide +kernel
private theorem palette_1_162 : checkPalette 1 162 = true := by decide +kernel
private theorem palette_1_163 : checkPalette 1 163 = true := by decide +kernel
private theorem palette_1_164 : checkPalette 1 164 = true := by decide +kernel
private theorem palette_1_165 : checkPalette 1 165 = true := by decide +kernel
private theorem palette_1_166 : checkPalette 1 166 = true := by decide +kernel
private theorem palette_1_167 : checkPalette 1 167 = true := by decide +kernel
private theorem palette_1_168 : checkPalette 1 168 = true := by decide +kernel
private theorem palette_1_169 : checkPalette 1 169 = true := by decide +kernel
private theorem palette_1_170_0 : checkBlock 1 2 2 2 2 0 27 = true := by decide +kernel
private theorem palette_1_170_1 : checkBlock 1 2 2 2 2 27 27 = true := by decide +kernel
private theorem palette_1_170_2 : checkBlock 1 2 2 2 2 54 27 = true := by decide +kernel
private theorem palette_1_170_3 : checkBlock 1 2 2 2 2 81 27 = true := by decide +kernel
private theorem palette_1_170_4 : checkBlock 1 2 2 2 2 108 27 = true := by decide +kernel
private theorem palette_1_170_5 : checkBlock 1 2 2 2 2 135 27 = true := by decide +kernel
private theorem palette_1_170_6 : checkBlock 1 2 2 2 2 162 27 = true := by decide +kernel
private theorem palette_1_170_7 : checkBlock 1 2 2 2 2 189 27 = true := by decide +kernel
private theorem palette_1_170_8 : checkBlock 1 2 2 2 2 216 27 = true := by decide +kernel
private theorem palette_1_170_9 : checkBlock 1 2 2 2 2 243 27 = true := by decide +kernel
private theorem palette_1_170_10 : checkBlock 1 2 2 2 2 270 27 = true := by decide +kernel
private theorem palette_1_170_11 : checkBlock 1 2 2 2 2 297 27 = true := by decide +kernel
private theorem palette_1_170_12 : checkBlock 1 2 2 2 2 324 27 = true := by decide +kernel
private theorem palette_1_170_13 : checkBlock 1 2 2 2 2 351 27 = true := by decide +kernel
private theorem palette_1_170_14 : checkBlock 1 2 2 2 2 378 27 = true := by decide +kernel
private theorem palette_1_170_15 : checkBlock 1 2 2 2 2 405 27 = true := by decide +kernel
private theorem palette_1_170_16 : checkBlock 1 2 2 2 2 432 27 = true := by decide +kernel
private theorem palette_1_170_17 : checkBlock 1 2 2 2 2 459 27 = true := by decide +kernel
private theorem palette_1_170_18 : checkBlock 1 2 2 2 2 486 27 = true := by decide +kernel
private theorem palette_1_170_19 : checkBlock 1 2 2 2 2 513 27 = true := by decide +kernel
private theorem palette_1_170_20 : checkBlock 1 2 2 2 2 540 27 = true := by decide +kernel
private theorem palette_1_170_21 : checkBlock 1 2 2 2 2 567 27 = true := by decide +kernel
private theorem palette_1_170_22 : checkBlock 1 2 2 2 2 594 27 = true := by decide +kernel
private theorem palette_1_170_23 : checkBlock 1 2 2 2 2 621 27 = true := by decide +kernel
private theorem palette_1_170_24 : checkBlock 1 2 2 2 2 648 27 = true := by decide +kernel
private theorem palette_1_170_25 : checkBlock 1 2 2 2 2 675 27 = true := by decide +kernel
private theorem palette_1_170_26 : checkBlock 1 2 2 2 2 702 27 = true := by decide +kernel

private theorem palette_1_170 : checkPalette 1 170 = true := by
  apply checkPalette_of_full 1 170
  apply coverOrientations 1 2 2 2 2
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_170_0
    | ⟨1,_⟩ => palette_1_170_1
    | ⟨2,_⟩ => palette_1_170_2
    | ⟨3,_⟩ => palette_1_170_3
    | ⟨4,_⟩ => palette_1_170_4
    | ⟨5,_⟩ => palette_1_170_5
    | ⟨6,_⟩ => palette_1_170_6
    | ⟨7,_⟩ => palette_1_170_7
    | ⟨8,_⟩ => palette_1_170_8
    | ⟨9,_⟩ => palette_1_170_9
    | ⟨10,_⟩ => palette_1_170_10
    | ⟨11,_⟩ => palette_1_170_11
    | ⟨12,_⟩ => palette_1_170_12
    | ⟨13,_⟩ => palette_1_170_13
    | ⟨14,_⟩ => palette_1_170_14
    | ⟨15,_⟩ => palette_1_170_15
    | ⟨16,_⟩ => palette_1_170_16
    | ⟨17,_⟩ => palette_1_170_17
    | ⟨18,_⟩ => palette_1_170_18
    | ⟨19,_⟩ => palette_1_170_19
    | ⟨20,_⟩ => palette_1_170_20
    | ⟨21,_⟩ => palette_1_170_21
    | ⟨22,_⟩ => palette_1_170_22
    | ⟨23,_⟩ => palette_1_170_23
    | ⟨24,_⟩ => palette_1_170_24
    | ⟨25,_⟩ => palette_1_170_25
    | ⟨26,_⟩ => palette_1_170_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_171_0 : checkBlock 1 2 2 2 3 0 27 = true := by decide +kernel
private theorem palette_1_171_1 : checkBlock 1 2 2 2 3 27 27 = true := by decide +kernel
private theorem palette_1_171_2 : checkBlock 1 2 2 2 3 54 27 = true := by decide +kernel
private theorem palette_1_171_3 : checkBlock 1 2 2 2 3 81 27 = true := by decide +kernel
private theorem palette_1_171_4 : checkBlock 1 2 2 2 3 108 27 = true := by decide +kernel
private theorem palette_1_171_5 : checkBlock 1 2 2 2 3 135 27 = true := by decide +kernel
private theorem palette_1_171_6 : checkBlock 1 2 2 2 3 162 27 = true := by decide +kernel
private theorem palette_1_171_7 : checkBlock 1 2 2 2 3 189 27 = true := by decide +kernel
private theorem palette_1_171_8 : checkBlock 1 2 2 2 3 216 27 = true := by decide +kernel
private theorem palette_1_171_9 : checkBlock 1 2 2 2 3 243 27 = true := by decide +kernel
private theorem palette_1_171_10 : checkBlock 1 2 2 2 3 270 27 = true := by decide +kernel
private theorem palette_1_171_11 : checkBlock 1 2 2 2 3 297 27 = true := by decide +kernel
private theorem palette_1_171_12 : checkBlock 1 2 2 2 3 324 27 = true := by decide +kernel
private theorem palette_1_171_13 : checkBlock 1 2 2 2 3 351 27 = true := by decide +kernel
private theorem palette_1_171_14 : checkBlock 1 2 2 2 3 378 27 = true := by decide +kernel
private theorem palette_1_171_15 : checkBlock 1 2 2 2 3 405 27 = true := by decide +kernel
private theorem palette_1_171_16 : checkBlock 1 2 2 2 3 432 27 = true := by decide +kernel
private theorem palette_1_171_17 : checkBlock 1 2 2 2 3 459 27 = true := by decide +kernel
private theorem palette_1_171_18 : checkBlock 1 2 2 2 3 486 27 = true := by decide +kernel
private theorem palette_1_171_19 : checkBlock 1 2 2 2 3 513 27 = true := by decide +kernel
private theorem palette_1_171_20 : checkBlock 1 2 2 2 3 540 27 = true := by decide +kernel
private theorem palette_1_171_21 : checkBlock 1 2 2 2 3 567 27 = true := by decide +kernel
private theorem palette_1_171_22 : checkBlock 1 2 2 2 3 594 27 = true := by decide +kernel
private theorem palette_1_171_23 : checkBlock 1 2 2 2 3 621 27 = true := by decide +kernel
private theorem palette_1_171_24 : checkBlock 1 2 2 2 3 648 27 = true := by decide +kernel
private theorem palette_1_171_25 : checkBlock 1 2 2 2 3 675 27 = true := by decide +kernel
private theorem palette_1_171_26 : checkBlock 1 2 2 2 3 702 27 = true := by decide +kernel

private theorem palette_1_171 : checkPalette 1 171 = true := by
  apply checkPalette_of_full 1 171
  apply coverOrientations 1 2 2 2 3
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_171_0
    | ⟨1,_⟩ => palette_1_171_1
    | ⟨2,_⟩ => palette_1_171_2
    | ⟨3,_⟩ => palette_1_171_3
    | ⟨4,_⟩ => palette_1_171_4
    | ⟨5,_⟩ => palette_1_171_5
    | ⟨6,_⟩ => palette_1_171_6
    | ⟨7,_⟩ => palette_1_171_7
    | ⟨8,_⟩ => palette_1_171_8
    | ⟨9,_⟩ => palette_1_171_9
    | ⟨10,_⟩ => palette_1_171_10
    | ⟨11,_⟩ => palette_1_171_11
    | ⟨12,_⟩ => palette_1_171_12
    | ⟨13,_⟩ => palette_1_171_13
    | ⟨14,_⟩ => palette_1_171_14
    | ⟨15,_⟩ => palette_1_171_15
    | ⟨16,_⟩ => palette_1_171_16
    | ⟨17,_⟩ => palette_1_171_17
    | ⟨18,_⟩ => palette_1_171_18
    | ⟨19,_⟩ => palette_1_171_19
    | ⟨20,_⟩ => palette_1_171_20
    | ⟨21,_⟩ => palette_1_171_21
    | ⟨22,_⟩ => palette_1_171_22
    | ⟨23,_⟩ => palette_1_171_23
    | ⟨24,_⟩ => palette_1_171_24
    | ⟨25,_⟩ => palette_1_171_25
    | ⟨26,_⟩ => palette_1_171_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_172 : checkPalette 1 172 = true := by decide +kernel
private theorem palette_1_173 : checkPalette 1 173 = true := by decide +kernel
private theorem palette_1_174 : checkPalette 1 174 = true := by decide +kernel
private theorem palette_1_175_0 : checkBlock 1 2 2 3 3 0 27 = true := by decide +kernel
private theorem palette_1_175_1 : checkBlock 1 2 2 3 3 27 27 = true := by decide +kernel
private theorem palette_1_175_2 : checkBlock 1 2 2 3 3 54 27 = true := by decide +kernel
private theorem palette_1_175_3 : checkBlock 1 2 2 3 3 81 27 = true := by decide +kernel
private theorem palette_1_175_4 : checkBlock 1 2 2 3 3 108 27 = true := by decide +kernel
private theorem palette_1_175_5 : checkBlock 1 2 2 3 3 135 27 = true := by decide +kernel
private theorem palette_1_175_6 : checkBlock 1 2 2 3 3 162 27 = true := by decide +kernel
private theorem palette_1_175_7 : checkBlock 1 2 2 3 3 189 27 = true := by decide +kernel
private theorem palette_1_175_8 : checkBlock 1 2 2 3 3 216 27 = true := by decide +kernel
private theorem palette_1_175_9 : checkBlock 1 2 2 3 3 243 27 = true := by decide +kernel
private theorem palette_1_175_10 : checkBlock 1 2 2 3 3 270 27 = true := by decide +kernel
private theorem palette_1_175_11 : checkBlock 1 2 2 3 3 297 27 = true := by decide +kernel
private theorem palette_1_175_12 : checkBlock 1 2 2 3 3 324 27 = true := by decide +kernel
private theorem palette_1_175_13 : checkBlock 1 2 2 3 3 351 27 = true := by decide +kernel
private theorem palette_1_175_14 : checkBlock 1 2 2 3 3 378 27 = true := by decide +kernel
private theorem palette_1_175_15 : checkBlock 1 2 2 3 3 405 27 = true := by decide +kernel
private theorem palette_1_175_16 : checkBlock 1 2 2 3 3 432 27 = true := by decide +kernel
private theorem palette_1_175_17 : checkBlock 1 2 2 3 3 459 27 = true := by decide +kernel
private theorem palette_1_175_18 : checkBlock 1 2 2 3 3 486 27 = true := by decide +kernel
private theorem palette_1_175_19 : checkBlock 1 2 2 3 3 513 27 = true := by decide +kernel
private theorem palette_1_175_20 : checkBlock 1 2 2 3 3 540 27 = true := by decide +kernel
private theorem palette_1_175_21 : checkBlock 1 2 2 3 3 567 27 = true := by decide +kernel
private theorem palette_1_175_22 : checkBlock 1 2 2 3 3 594 27 = true := by decide +kernel
private theorem palette_1_175_23 : checkBlock 1 2 2 3 3 621 27 = true := by decide +kernel
private theorem palette_1_175_24 : checkBlock 1 2 2 3 3 648 27 = true := by decide +kernel
private theorem palette_1_175_25 : checkBlock 1 2 2 3 3 675 27 = true := by decide +kernel
private theorem palette_1_175_26 : checkBlock 1 2 2 3 3 702 27 = true := by decide +kernel

private theorem palette_1_175 : checkPalette 1 175 = true := by
  apply checkPalette_of_full 1 175
  apply coverOrientations 1 2 2 3 3
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_175_0
    | ⟨1,_⟩ => palette_1_175_1
    | ⟨2,_⟩ => palette_1_175_2
    | ⟨3,_⟩ => palette_1_175_3
    | ⟨4,_⟩ => palette_1_175_4
    | ⟨5,_⟩ => palette_1_175_5
    | ⟨6,_⟩ => palette_1_175_6
    | ⟨7,_⟩ => palette_1_175_7
    | ⟨8,_⟩ => palette_1_175_8
    | ⟨9,_⟩ => palette_1_175_9
    | ⟨10,_⟩ => palette_1_175_10
    | ⟨11,_⟩ => palette_1_175_11
    | ⟨12,_⟩ => palette_1_175_12
    | ⟨13,_⟩ => palette_1_175_13
    | ⟨14,_⟩ => palette_1_175_14
    | ⟨15,_⟩ => palette_1_175_15
    | ⟨16,_⟩ => palette_1_175_16
    | ⟨17,_⟩ => palette_1_175_17
    | ⟨18,_⟩ => palette_1_175_18
    | ⟨19,_⟩ => palette_1_175_19
    | ⟨20,_⟩ => palette_1_175_20
    | ⟨21,_⟩ => palette_1_175_21
    | ⟨22,_⟩ => palette_1_175_22
    | ⟨23,_⟩ => palette_1_175_23
    | ⟨24,_⟩ => palette_1_175_24
    | ⟨25,_⟩ => palette_1_175_25
    | ⟨26,_⟩ => palette_1_175_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_176 : checkPalette 1 176 = true := by decide +kernel
private theorem palette_1_177 : checkPalette 1 177 = true := by decide +kernel
private theorem palette_1_178 : checkPalette 1 178 = true := by decide +kernel
private theorem palette_1_179 : checkPalette 1 179 = true := by decide +kernel
private theorem palette_1_180 : checkPalette 1 180 = true := by decide +kernel
private theorem palette_1_181 : checkPalette 1 181 = true := by decide +kernel
private theorem palette_1_182 : checkPalette 1 182 = true := by decide +kernel
private theorem palette_1_183 : checkPalette 1 183 = true := by decide +kernel
private theorem palette_1_184 : checkPalette 1 184 = true := by decide +kernel
private theorem palette_1_185 : checkPalette 1 185 = true := by decide +kernel
private theorem palette_1_186 : checkPalette 1 186 = true := by decide +kernel
private theorem palette_1_187 : checkPalette 1 187 = true := by decide +kernel
private theorem palette_1_188 : checkPalette 1 188 = true := by decide +kernel
private theorem palette_1_189 : checkPalette 1 189 = true := by decide +kernel
private theorem palette_1_190 : checkPalette 1 190 = true := by decide +kernel
private theorem palette_1_191_0 : checkBlock 1 2 3 3 3 0 27 = true := by decide +kernel
private theorem palette_1_191_1 : checkBlock 1 2 3 3 3 27 27 = true := by decide +kernel
private theorem palette_1_191_2 : checkBlock 1 2 3 3 3 54 27 = true := by decide +kernel
private theorem palette_1_191_3 : checkBlock 1 2 3 3 3 81 27 = true := by decide +kernel
private theorem palette_1_191_4 : checkBlock 1 2 3 3 3 108 27 = true := by decide +kernel
private theorem palette_1_191_5 : checkBlock 1 2 3 3 3 135 27 = true := by decide +kernel
private theorem palette_1_191_6 : checkBlock 1 2 3 3 3 162 27 = true := by decide +kernel
private theorem palette_1_191_7 : checkBlock 1 2 3 3 3 189 27 = true := by decide +kernel
private theorem palette_1_191_8 : checkBlock 1 2 3 3 3 216 27 = true := by decide +kernel
private theorem palette_1_191_9 : checkBlock 1 2 3 3 3 243 27 = true := by decide +kernel
private theorem palette_1_191_10 : checkBlock 1 2 3 3 3 270 27 = true := by decide +kernel
private theorem palette_1_191_11 : checkBlock 1 2 3 3 3 297 27 = true := by decide +kernel
private theorem palette_1_191_12 : checkBlock 1 2 3 3 3 324 27 = true := by decide +kernel
private theorem palette_1_191_13 : checkBlock 1 2 3 3 3 351 27 = true := by decide +kernel
private theorem palette_1_191_14 : checkBlock 1 2 3 3 3 378 27 = true := by decide +kernel
private theorem palette_1_191_15 : checkBlock 1 2 3 3 3 405 27 = true := by decide +kernel
private theorem palette_1_191_16 : checkBlock 1 2 3 3 3 432 27 = true := by decide +kernel
private theorem palette_1_191_17 : checkBlock 1 2 3 3 3 459 27 = true := by decide +kernel
private theorem palette_1_191_18 : checkBlock 1 2 3 3 3 486 27 = true := by decide +kernel
private theorem palette_1_191_19 : checkBlock 1 2 3 3 3 513 27 = true := by decide +kernel
private theorem palette_1_191_20 : checkBlock 1 2 3 3 3 540 27 = true := by decide +kernel
private theorem palette_1_191_21 : checkBlock 1 2 3 3 3 567 27 = true := by decide +kernel
private theorem palette_1_191_22 : checkBlock 1 2 3 3 3 594 27 = true := by decide +kernel
private theorem palette_1_191_23 : checkBlock 1 2 3 3 3 621 27 = true := by decide +kernel
private theorem palette_1_191_24 : checkBlock 1 2 3 3 3 648 27 = true := by decide +kernel
private theorem palette_1_191_25 : checkBlock 1 2 3 3 3 675 27 = true := by decide +kernel
private theorem palette_1_191_26 : checkBlock 1 2 3 3 3 702 27 = true := by decide +kernel

private theorem palette_1_191 : checkPalette 1 191 = true := by
  apply checkPalette_of_full 1 191
  apply coverOrientations 1 2 3 3 3
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_191_0
    | ⟨1,_⟩ => palette_1_191_1
    | ⟨2,_⟩ => palette_1_191_2
    | ⟨3,_⟩ => palette_1_191_3
    | ⟨4,_⟩ => palette_1_191_4
    | ⟨5,_⟩ => palette_1_191_5
    | ⟨6,_⟩ => palette_1_191_6
    | ⟨7,_⟩ => palette_1_191_7
    | ⟨8,_⟩ => palette_1_191_8
    | ⟨9,_⟩ => palette_1_191_9
    | ⟨10,_⟩ => palette_1_191_10
    | ⟨11,_⟩ => palette_1_191_11
    | ⟨12,_⟩ => palette_1_191_12
    | ⟨13,_⟩ => palette_1_191_13
    | ⟨14,_⟩ => palette_1_191_14
    | ⟨15,_⟩ => palette_1_191_15
    | ⟨16,_⟩ => palette_1_191_16
    | ⟨17,_⟩ => palette_1_191_17
    | ⟨18,_⟩ => palette_1_191_18
    | ⟨19,_⟩ => palette_1_191_19
    | ⟨20,_⟩ => palette_1_191_20
    | ⟨21,_⟩ => palette_1_191_21
    | ⟨22,_⟩ => palette_1_191_22
    | ⟨23,_⟩ => palette_1_191_23
    | ⟨24,_⟩ => palette_1_191_24
    | ⟨25,_⟩ => palette_1_191_25
    | ⟨26,_⟩ => palette_1_191_26
    | ⟨n+27,h⟩ => by omega

private theorem palette_1_192 : checkPalette 1 192 = true := by decide +kernel
private theorem palette_1_193 : checkPalette 1 193 = true := by decide +kernel
private theorem palette_1_194 : checkPalette 1 194 = true := by decide +kernel
private theorem palette_1_195 : checkPalette 1 195 = true := by decide +kernel
private theorem palette_1_196 : checkPalette 1 196 = true := by decide +kernel
private theorem palette_1_197 : checkPalette 1 197 = true := by decide +kernel
private theorem palette_1_198 : checkPalette 1 198 = true := by decide +kernel
private theorem palette_1_199 : checkPalette 1 199 = true := by decide +kernel
private theorem palette_1_200 : checkPalette 1 200 = true := by decide +kernel
private theorem palette_1_201 : checkPalette 1 201 = true := by decide +kernel
private theorem palette_1_202 : checkPalette 1 202 = true := by decide +kernel
private theorem palette_1_203 : checkPalette 1 203 = true := by decide +kernel
private theorem palette_1_204 : checkPalette 1 204 = true := by decide +kernel
private theorem palette_1_205 : checkPalette 1 205 = true := by decide +kernel
private theorem palette_1_206 : checkPalette 1 206 = true := by decide +kernel
private theorem palette_1_207 : checkPalette 1 207 = true := by decide +kernel
private theorem palette_1_208 : checkPalette 1 208 = true := by decide +kernel
private theorem palette_1_209 : checkPalette 1 209 = true := by decide +kernel
private theorem palette_1_210 : checkPalette 1 210 = true := by decide +kernel
private theorem palette_1_211 : checkPalette 1 211 = true := by decide +kernel
private theorem palette_1_212 : checkPalette 1 212 = true := by decide +kernel
private theorem palette_1_213 : checkPalette 1 213 = true := by decide +kernel
private theorem palette_1_214 : checkPalette 1 214 = true := by decide +kernel
private theorem palette_1_215 : checkPalette 1 215 = true := by decide +kernel
private theorem palette_1_216 : checkPalette 1 216 = true := by decide +kernel
private theorem palette_1_217 : checkPalette 1 217 = true := by decide +kernel
private theorem palette_1_218 : checkPalette 1 218 = true := by decide +kernel
private theorem palette_1_219 : checkPalette 1 219 = true := by decide +kernel
private theorem palette_1_220 : checkPalette 1 220 = true := by decide +kernel
private theorem palette_1_221 : checkPalette 1 221 = true := by decide +kernel
private theorem palette_1_222 : checkPalette 1 222 = true := by decide +kernel
private theorem palette_1_223 : checkPalette 1 223 = true := by decide +kernel
private theorem palette_1_224 : checkPalette 1 224 = true := by decide +kernel
private theorem palette_1_225 : checkPalette 1 225 = true := by decide +kernel
private theorem palette_1_226 : checkPalette 1 226 = true := by decide +kernel
private theorem palette_1_227 : checkPalette 1 227 = true := by decide +kernel
private theorem palette_1_228 : checkPalette 1 228 = true := by decide +kernel
private theorem palette_1_229 : checkPalette 1 229 = true := by decide +kernel
private theorem palette_1_230 : checkPalette 1 230 = true := by decide +kernel
private theorem palette_1_231 : checkPalette 1 231 = true := by decide +kernel
private theorem palette_1_232 : checkPalette 1 232 = true := by decide +kernel
private theorem palette_1_233 : checkPalette 1 233 = true := by decide +kernel
private theorem palette_1_234 : checkPalette 1 234 = true := by decide +kernel
private theorem palette_1_235 : checkPalette 1 235 = true := by decide +kernel
private theorem palette_1_236 : checkPalette 1 236 = true := by decide +kernel
private theorem palette_1_237 : checkPalette 1 237 = true := by decide +kernel
private theorem palette_1_238 : checkPalette 1 238 = true := by decide +kernel
private theorem palette_1_239 : checkPalette 1 239 = true := by decide +kernel
private theorem palette_1_240 : checkPalette 1 240 = true := by decide +kernel
private theorem palette_1_241 : checkPalette 1 241 = true := by decide +kernel
private theorem palette_1_242 : checkPalette 1 242 = true := by decide +kernel
private theorem palette_1_243 : checkPalette 1 243 = true := by decide +kernel
private theorem palette_1_244 : checkPalette 1 244 = true := by decide +kernel
private theorem palette_1_245 : checkPalette 1 245 = true := by decide +kernel
private theorem palette_1_246 : checkPalette 1 246 = true := by decide +kernel
private theorem palette_1_247 : checkPalette 1 247 = true := by decide +kernel
private theorem palette_1_248 : checkPalette 1 248 = true := by decide +kernel
private theorem palette_1_249 : checkPalette 1 249 = true := by decide +kernel
private theorem palette_1_250 : checkPalette 1 250 = true := by decide +kernel
private theorem palette_1_251 : checkPalette 1 251 = true := by decide +kernel
private theorem palette_1_252 : checkPalette 1 252 = true := by decide +kernel
private theorem palette_1_253 : checkPalette 1 253 = true := by decide +kernel
private theorem palette_1_254 : checkPalette 1 254 = true := by decide +kernel
private theorem palette_1_255_0 : checkBlock 1 3 3 3 3 0 27 = true := by decide +kernel
private theorem palette_1_255_1 : checkBlock 1 3 3 3 3 27 27 = true := by decide +kernel
private theorem palette_1_255_2 : checkBlock 1 3 3 3 3 54 27 = true := by decide +kernel
private theorem palette_1_255_3 : checkBlock 1 3 3 3 3 81 27 = true := by decide +kernel
private theorem palette_1_255_4 : checkBlock 1 3 3 3 3 108 27 = true := by decide +kernel
private theorem palette_1_255_5 : checkBlock 1 3 3 3 3 135 27 = true := by decide +kernel
private theorem palette_1_255_6 : checkBlock 1 3 3 3 3 162 27 = true := by decide +kernel
private theorem palette_1_255_7 : checkBlock 1 3 3 3 3 189 27 = true := by decide +kernel
private theorem palette_1_255_8 : checkBlock 1 3 3 3 3 216 27 = true := by decide +kernel
private theorem palette_1_255_9 : checkBlock 1 3 3 3 3 243 27 = true := by decide +kernel
private theorem palette_1_255_10 : checkBlock 1 3 3 3 3 270 27 = true := by decide +kernel
private theorem palette_1_255_11 : checkBlock 1 3 3 3 3 297 27 = true := by decide +kernel
private theorem palette_1_255_12 : checkBlock 1 3 3 3 3 324 27 = true := by decide +kernel
private theorem palette_1_255_13 : checkBlock 1 3 3 3 3 351 27 = true := by decide +kernel
private theorem palette_1_255_14 : checkBlock 1 3 3 3 3 378 27 = true := by decide +kernel
private theorem palette_1_255_15 : checkBlock 1 3 3 3 3 405 27 = true := by decide +kernel
private theorem palette_1_255_16 : checkBlock 1 3 3 3 3 432 27 = true := by decide +kernel
private theorem palette_1_255_17 : checkBlock 1 3 3 3 3 459 27 = true := by decide +kernel
private theorem palette_1_255_18 : checkBlock 1 3 3 3 3 486 27 = true := by decide +kernel
private theorem palette_1_255_19 : checkBlock 1 3 3 3 3 513 27 = true := by decide +kernel
private theorem palette_1_255_20 : checkBlock 1 3 3 3 3 540 27 = true := by decide +kernel
private theorem palette_1_255_21 : checkBlock 1 3 3 3 3 567 27 = true := by decide +kernel
private theorem palette_1_255_22 : checkBlock 1 3 3 3 3 594 27 = true := by decide +kernel
private theorem palette_1_255_23 : checkBlock 1 3 3 3 3 621 27 = true := by decide +kernel
private theorem palette_1_255_24 : checkBlock 1 3 3 3 3 648 27 = true := by decide +kernel
private theorem palette_1_255_25 : checkBlock 1 3 3 3 3 675 27 = true := by decide +kernel
private theorem palette_1_255_26 : checkBlock 1 3 3 3 3 702 27 = true := by decide +kernel

private theorem palette_1_255 : checkPalette 1 255 = true := by
  apply checkPalette_of_full 1 255
  apply coverOrientations 1 3 3 3 3
  intro i
  exact match i with
    | ⟨0,_⟩ => palette_1_255_0
    | ⟨1,_⟩ => palette_1_255_1
    | ⟨2,_⟩ => palette_1_255_2
    | ⟨3,_⟩ => palette_1_255_3
    | ⟨4,_⟩ => palette_1_255_4
    | ⟨5,_⟩ => palette_1_255_5
    | ⟨6,_⟩ => palette_1_255_6
    | ⟨7,_⟩ => palette_1_255_7
    | ⟨8,_⟩ => palette_1_255_8
    | ⟨9,_⟩ => palette_1_255_9
    | ⟨10,_⟩ => palette_1_255_10
    | ⟨11,_⟩ => palette_1_255_11
    | ⟨12,_⟩ => palette_1_255_12
    | ⟨13,_⟩ => palette_1_255_13
    | ⟨14,_⟩ => palette_1_255_14
    | ⟨15,_⟩ => palette_1_255_15
    | ⟨16,_⟩ => palette_1_255_16
    | ⟨17,_⟩ => palette_1_255_17
    | ⟨18,_⟩ => palette_1_255_18
    | ⟨19,_⟩ => palette_1_255_19
    | ⟨20,_⟩ => palette_1_255_20
    | ⟨21,_⟩ => palette_1_255_21
    | ⟨22,_⟩ => palette_1_255_22
    | ⟨23,_⟩ => palette_1_255_23
    | ⟨24,_⟩ => palette_1_255_24
    | ⟨25,_⟩ => palette_1_255_25
    | ⟨26,_⟩ => palette_1_255_26
    | ⟨n+27,h⟩ => by omega

private theorem paletteAll1 : ∀ p : Fin 256, checkPalette 1 p.val = true
  | ⟨0,_⟩ => palette_1_0
  | ⟨1,_⟩ => palette_1_1
  | ⟨2,_⟩ => palette_1_2
  | ⟨3,_⟩ => palette_1_3
  | ⟨4,_⟩ => palette_1_4
  | ⟨5,_⟩ => palette_1_5
  | ⟨6,_⟩ => palette_1_6
  | ⟨7,_⟩ => palette_1_7
  | ⟨8,_⟩ => palette_1_8
  | ⟨9,_⟩ => palette_1_9
  | ⟨10,_⟩ => palette_1_10
  | ⟨11,_⟩ => palette_1_11
  | ⟨12,_⟩ => palette_1_12
  | ⟨13,_⟩ => palette_1_13
  | ⟨14,_⟩ => palette_1_14
  | ⟨15,_⟩ => palette_1_15
  | ⟨16,_⟩ => palette_1_16
  | ⟨17,_⟩ => palette_1_17
  | ⟨18,_⟩ => palette_1_18
  | ⟨19,_⟩ => palette_1_19
  | ⟨20,_⟩ => palette_1_20
  | ⟨21,_⟩ => palette_1_21
  | ⟨22,_⟩ => palette_1_22
  | ⟨23,_⟩ => palette_1_23
  | ⟨24,_⟩ => palette_1_24
  | ⟨25,_⟩ => palette_1_25
  | ⟨26,_⟩ => palette_1_26
  | ⟨27,_⟩ => palette_1_27
  | ⟨28,_⟩ => palette_1_28
  | ⟨29,_⟩ => palette_1_29
  | ⟨30,_⟩ => palette_1_30
  | ⟨31,_⟩ => palette_1_31
  | ⟨32,_⟩ => palette_1_32
  | ⟨33,_⟩ => palette_1_33
  | ⟨34,_⟩ => palette_1_34
  | ⟨35,_⟩ => palette_1_35
  | ⟨36,_⟩ => palette_1_36
  | ⟨37,_⟩ => palette_1_37
  | ⟨38,_⟩ => palette_1_38
  | ⟨39,_⟩ => palette_1_39
  | ⟨40,_⟩ => palette_1_40
  | ⟨41,_⟩ => palette_1_41
  | ⟨42,_⟩ => palette_1_42
  | ⟨43,_⟩ => palette_1_43
  | ⟨44,_⟩ => palette_1_44
  | ⟨45,_⟩ => palette_1_45
  | ⟨46,_⟩ => palette_1_46
  | ⟨47,_⟩ => palette_1_47
  | ⟨48,_⟩ => palette_1_48
  | ⟨49,_⟩ => palette_1_49
  | ⟨50,_⟩ => palette_1_50
  | ⟨51,_⟩ => palette_1_51
  | ⟨52,_⟩ => palette_1_52
  | ⟨53,_⟩ => palette_1_53
  | ⟨54,_⟩ => palette_1_54
  | ⟨55,_⟩ => palette_1_55
  | ⟨56,_⟩ => palette_1_56
  | ⟨57,_⟩ => palette_1_57
  | ⟨58,_⟩ => palette_1_58
  | ⟨59,_⟩ => palette_1_59
  | ⟨60,_⟩ => palette_1_60
  | ⟨61,_⟩ => palette_1_61
  | ⟨62,_⟩ => palette_1_62
  | ⟨63,_⟩ => palette_1_63
  | ⟨64,_⟩ => palette_1_64
  | ⟨65,_⟩ => palette_1_65
  | ⟨66,_⟩ => palette_1_66
  | ⟨67,_⟩ => palette_1_67
  | ⟨68,_⟩ => palette_1_68
  | ⟨69,_⟩ => palette_1_69
  | ⟨70,_⟩ => palette_1_70
  | ⟨71,_⟩ => palette_1_71
  | ⟨72,_⟩ => palette_1_72
  | ⟨73,_⟩ => palette_1_73
  | ⟨74,_⟩ => palette_1_74
  | ⟨75,_⟩ => palette_1_75
  | ⟨76,_⟩ => palette_1_76
  | ⟨77,_⟩ => palette_1_77
  | ⟨78,_⟩ => palette_1_78
  | ⟨79,_⟩ => palette_1_79
  | ⟨80,_⟩ => palette_1_80
  | ⟨81,_⟩ => palette_1_81
  | ⟨82,_⟩ => palette_1_82
  | ⟨83,_⟩ => palette_1_83
  | ⟨84,_⟩ => palette_1_84
  | ⟨85,_⟩ => palette_1_85
  | ⟨86,_⟩ => palette_1_86
  | ⟨87,_⟩ => palette_1_87
  | ⟨88,_⟩ => palette_1_88
  | ⟨89,_⟩ => palette_1_89
  | ⟨90,_⟩ => palette_1_90
  | ⟨91,_⟩ => palette_1_91
  | ⟨92,_⟩ => palette_1_92
  | ⟨93,_⟩ => palette_1_93
  | ⟨94,_⟩ => palette_1_94
  | ⟨95,_⟩ => palette_1_95
  | ⟨96,_⟩ => palette_1_96
  | ⟨97,_⟩ => palette_1_97
  | ⟨98,_⟩ => palette_1_98
  | ⟨99,_⟩ => palette_1_99
  | ⟨100,_⟩ => palette_1_100
  | ⟨101,_⟩ => palette_1_101
  | ⟨102,_⟩ => palette_1_102
  | ⟨103,_⟩ => palette_1_103
  | ⟨104,_⟩ => palette_1_104
  | ⟨105,_⟩ => palette_1_105
  | ⟨106,_⟩ => palette_1_106
  | ⟨107,_⟩ => palette_1_107
  | ⟨108,_⟩ => palette_1_108
  | ⟨109,_⟩ => palette_1_109
  | ⟨110,_⟩ => palette_1_110
  | ⟨111,_⟩ => palette_1_111
  | ⟨112,_⟩ => palette_1_112
  | ⟨113,_⟩ => palette_1_113
  | ⟨114,_⟩ => palette_1_114
  | ⟨115,_⟩ => palette_1_115
  | ⟨116,_⟩ => palette_1_116
  | ⟨117,_⟩ => palette_1_117
  | ⟨118,_⟩ => palette_1_118
  | ⟨119,_⟩ => palette_1_119
  | ⟨120,_⟩ => palette_1_120
  | ⟨121,_⟩ => palette_1_121
  | ⟨122,_⟩ => palette_1_122
  | ⟨123,_⟩ => palette_1_123
  | ⟨124,_⟩ => palette_1_124
  | ⟨125,_⟩ => palette_1_125
  | ⟨126,_⟩ => palette_1_126
  | ⟨127,_⟩ => palette_1_127
  | ⟨128,_⟩ => palette_1_128
  | ⟨129,_⟩ => palette_1_129
  | ⟨130,_⟩ => palette_1_130
  | ⟨131,_⟩ => palette_1_131
  | ⟨132,_⟩ => palette_1_132
  | ⟨133,_⟩ => palette_1_133
  | ⟨134,_⟩ => palette_1_134
  | ⟨135,_⟩ => palette_1_135
  | ⟨136,_⟩ => palette_1_136
  | ⟨137,_⟩ => palette_1_137
  | ⟨138,_⟩ => palette_1_138
  | ⟨139,_⟩ => palette_1_139
  | ⟨140,_⟩ => palette_1_140
  | ⟨141,_⟩ => palette_1_141
  | ⟨142,_⟩ => palette_1_142
  | ⟨143,_⟩ => palette_1_143
  | ⟨144,_⟩ => palette_1_144
  | ⟨145,_⟩ => palette_1_145
  | ⟨146,_⟩ => palette_1_146
  | ⟨147,_⟩ => palette_1_147
  | ⟨148,_⟩ => palette_1_148
  | ⟨149,_⟩ => palette_1_149
  | ⟨150,_⟩ => palette_1_150
  | ⟨151,_⟩ => palette_1_151
  | ⟨152,_⟩ => palette_1_152
  | ⟨153,_⟩ => palette_1_153
  | ⟨154,_⟩ => palette_1_154
  | ⟨155,_⟩ => palette_1_155
  | ⟨156,_⟩ => palette_1_156
  | ⟨157,_⟩ => palette_1_157
  | ⟨158,_⟩ => palette_1_158
  | ⟨159,_⟩ => palette_1_159
  | ⟨160,_⟩ => palette_1_160
  | ⟨161,_⟩ => palette_1_161
  | ⟨162,_⟩ => palette_1_162
  | ⟨163,_⟩ => palette_1_163
  | ⟨164,_⟩ => palette_1_164
  | ⟨165,_⟩ => palette_1_165
  | ⟨166,_⟩ => palette_1_166
  | ⟨167,_⟩ => palette_1_167
  | ⟨168,_⟩ => palette_1_168
  | ⟨169,_⟩ => palette_1_169
  | ⟨170,_⟩ => palette_1_170
  | ⟨171,_⟩ => palette_1_171
  | ⟨172,_⟩ => palette_1_172
  | ⟨173,_⟩ => palette_1_173
  | ⟨174,_⟩ => palette_1_174
  | ⟨175,_⟩ => palette_1_175
  | ⟨176,_⟩ => palette_1_176
  | ⟨177,_⟩ => palette_1_177
  | ⟨178,_⟩ => palette_1_178
  | ⟨179,_⟩ => palette_1_179
  | ⟨180,_⟩ => palette_1_180
  | ⟨181,_⟩ => palette_1_181
  | ⟨182,_⟩ => palette_1_182
  | ⟨183,_⟩ => palette_1_183
  | ⟨184,_⟩ => palette_1_184
  | ⟨185,_⟩ => palette_1_185
  | ⟨186,_⟩ => palette_1_186
  | ⟨187,_⟩ => palette_1_187
  | ⟨188,_⟩ => palette_1_188
  | ⟨189,_⟩ => palette_1_189
  | ⟨190,_⟩ => palette_1_190
  | ⟨191,_⟩ => palette_1_191
  | ⟨192,_⟩ => palette_1_192
  | ⟨193,_⟩ => palette_1_193
  | ⟨194,_⟩ => palette_1_194
  | ⟨195,_⟩ => palette_1_195
  | ⟨196,_⟩ => palette_1_196
  | ⟨197,_⟩ => palette_1_197
  | ⟨198,_⟩ => palette_1_198
  | ⟨199,_⟩ => palette_1_199
  | ⟨200,_⟩ => palette_1_200
  | ⟨201,_⟩ => palette_1_201
  | ⟨202,_⟩ => palette_1_202
  | ⟨203,_⟩ => palette_1_203
  | ⟨204,_⟩ => palette_1_204
  | ⟨205,_⟩ => palette_1_205
  | ⟨206,_⟩ => palette_1_206
  | ⟨207,_⟩ => palette_1_207
  | ⟨208,_⟩ => palette_1_208
  | ⟨209,_⟩ => palette_1_209
  | ⟨210,_⟩ => palette_1_210
  | ⟨211,_⟩ => palette_1_211
  | ⟨212,_⟩ => palette_1_212
  | ⟨213,_⟩ => palette_1_213
  | ⟨214,_⟩ => palette_1_214
  | ⟨215,_⟩ => palette_1_215
  | ⟨216,_⟩ => palette_1_216
  | ⟨217,_⟩ => palette_1_217
  | ⟨218,_⟩ => palette_1_218
  | ⟨219,_⟩ => palette_1_219
  | ⟨220,_⟩ => palette_1_220
  | ⟨221,_⟩ => palette_1_221
  | ⟨222,_⟩ => palette_1_222
  | ⟨223,_⟩ => palette_1_223
  | ⟨224,_⟩ => palette_1_224
  | ⟨225,_⟩ => palette_1_225
  | ⟨226,_⟩ => palette_1_226
  | ⟨227,_⟩ => palette_1_227
  | ⟨228,_⟩ => palette_1_228
  | ⟨229,_⟩ => palette_1_229
  | ⟨230,_⟩ => palette_1_230
  | ⟨231,_⟩ => palette_1_231
  | ⟨232,_⟩ => palette_1_232
  | ⟨233,_⟩ => palette_1_233
  | ⟨234,_⟩ => palette_1_234
  | ⟨235,_⟩ => palette_1_235
  | ⟨236,_⟩ => palette_1_236
  | ⟨237,_⟩ => palette_1_237
  | ⟨238,_⟩ => palette_1_238
  | ⟨239,_⟩ => palette_1_239
  | ⟨240,_⟩ => palette_1_240
  | ⟨241,_⟩ => palette_1_241
  | ⟨242,_⟩ => palette_1_242
  | ⟨243,_⟩ => palette_1_243
  | ⟨244,_⟩ => palette_1_244
  | ⟨245,_⟩ => palette_1_245
  | ⟨246,_⟩ => palette_1_246
  | ⟨247,_⟩ => palette_1_247
  | ⟨248,_⟩ => palette_1_248
  | ⟨249,_⟩ => palette_1_249
  | ⟨250,_⟩ => palette_1_250
  | ⟨251,_⟩ => palette_1_251
  | ⟨252,_⟩ => palette_1_252
  | ⟨253,_⟩ => palette_1_253
  | ⟨254,_⟩ => palette_1_254
  | ⟨255,_⟩ => palette_1_255
  | ⟨n+256,h⟩ => by omega

theorem pass_1 (b : Fin 16) : checkPaletteBlock 1 b.val = true :=
  coverPalettes 1 paletteAll1 b

end CH.CompromiseEleven.Flags
