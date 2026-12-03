import checkpoints.compromise_seventeen_20261202.split.n51_d17_h18_r7_table

namespace CH.CompromiseGeneric.Cases.n51_d17_h18_r7
open BudgetTable Four

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem p0_0 : FullFour.checkBlock cachedScore 0 0 0 0 0 27 = true := by decide +kernel
private theorem p0_1 : FullFour.checkBlock cachedScore 0 0 0 0 27 27 = true := by decide +kernel
private theorem p0_2 : FullFour.checkBlock cachedScore 0 0 0 0 54 27 = true := by decide +kernel
private theorem p0_3 : FullFour.checkBlock cachedScore 0 0 0 0 81 27 = true := by decide +kernel
private theorem p0_4 : FullFour.checkBlock cachedScore 0 0 0 0 108 27 = true := by decide +kernel
private theorem p0_5 : FullFour.checkBlock cachedScore 0 0 0 0 135 27 = true := by decide +kernel
private theorem p0_6 : FullFour.checkBlock cachedScore 0 0 0 0 162 27 = true := by decide +kernel
private theorem p0_7 : FullFour.checkBlock cachedScore 0 0 0 0 189 27 = true := by decide +kernel
private theorem p0_8 : FullFour.checkBlock cachedScore 0 0 0 0 216 27 = true := by decide +kernel
private theorem p0_9 : FullFour.checkBlock cachedScore 0 0 0 0 243 27 = true := by decide +kernel
private theorem p0_10 : FullFour.checkBlock cachedScore 0 0 0 0 270 27 = true := by decide +kernel
private theorem p0_11 : FullFour.checkBlock cachedScore 0 0 0 0 297 27 = true := by decide +kernel
private theorem p0_12 : FullFour.checkBlock cachedScore 0 0 0 0 324 27 = true := by decide +kernel
private theorem p0_13 : FullFour.checkBlock cachedScore 0 0 0 0 351 27 = true := by decide +kernel
private theorem p0_14 : FullFour.checkBlock cachedScore 0 0 0 0 378 27 = true := by decide +kernel
private theorem p0_15 : FullFour.checkBlock cachedScore 0 0 0 0 405 27 = true := by decide +kernel
private theorem p0_16 : FullFour.checkBlock cachedScore 0 0 0 0 432 27 = true := by decide +kernel
private theorem p0_17 : FullFour.checkBlock cachedScore 0 0 0 0 459 27 = true := by decide +kernel
private theorem p0_18 : FullFour.checkBlock cachedScore 0 0 0 0 486 27 = true := by decide +kernel
private theorem p0_19 : FullFour.checkBlock cachedScore 0 0 0 0 513 27 = true := by decide +kernel
private theorem p0_20 : FullFour.checkBlock cachedScore 0 0 0 0 540 27 = true := by decide +kernel
private theorem p0_21 : FullFour.checkBlock cachedScore 0 0 0 0 567 27 = true := by decide +kernel
private theorem p0_22 : FullFour.checkBlock cachedScore 0 0 0 0 594 27 = true := by decide +kernel
private theorem p0_23 : FullFour.checkBlock cachedScore 0 0 0 0 621 27 = true := by decide +kernel
private theorem p0_24 : FullFour.checkBlock cachedScore 0 0 0 0 648 27 = true := by decide +kernel
private theorem p0_25 : FullFour.checkBlock cachedScore 0 0 0 0 675 27 = true := by decide +kernel
private theorem p0_26 : FullFour.checkBlock cachedScore 0 0 0 0 702 27 = true := by decide +kernel

private theorem p0 : FullFour.checkPalette cachedScore (admit shape) 0 = true := by
  apply FullFour.palette_of_full _ _ 0
  apply FullFour.coverOrientations cachedScore 0 0 0 0
  intro i
  exact match i with
    | ⟨0,_⟩ => p0_0
    | ⟨1,_⟩ => p0_1
    | ⟨2,_⟩ => p0_2
    | ⟨3,_⟩ => p0_3
    | ⟨4,_⟩ => p0_4
    | ⟨5,_⟩ => p0_5
    | ⟨6,_⟩ => p0_6
    | ⟨7,_⟩ => p0_7
    | ⟨8,_⟩ => p0_8
    | ⟨9,_⟩ => p0_9
    | ⟨10,_⟩ => p0_10
    | ⟨11,_⟩ => p0_11
    | ⟨12,_⟩ => p0_12
    | ⟨13,_⟩ => p0_13
    | ⟨14,_⟩ => p0_14
    | ⟨15,_⟩ => p0_15
    | ⟨16,_⟩ => p0_16
    | ⟨17,_⟩ => p0_17
    | ⟨18,_⟩ => p0_18
    | ⟨19,_⟩ => p0_19
    | ⟨20,_⟩ => p0_20
    | ⟨21,_⟩ => p0_21
    | ⟨22,_⟩ => p0_22
    | ⟨23,_⟩ => p0_23
    | ⟨24,_⟩ => p0_24
    | ⟨25,_⟩ => p0_25
    | ⟨26,_⟩ => p0_26
    | ⟨n+27,h⟩ => by omega

private theorem p1_0 : FullFour.checkBlock cachedScore 0 0 0 1 0 27 = true := by decide +kernel
private theorem p1_1 : FullFour.checkBlock cachedScore 0 0 0 1 27 27 = true := by decide +kernel
private theorem p1_2 : FullFour.checkBlock cachedScore 0 0 0 1 54 27 = true := by decide +kernel
private theorem p1_3 : FullFour.checkBlock cachedScore 0 0 0 1 81 27 = true := by decide +kernel
private theorem p1_4 : FullFour.checkBlock cachedScore 0 0 0 1 108 27 = true := by decide +kernel
private theorem p1_5 : FullFour.checkBlock cachedScore 0 0 0 1 135 27 = true := by decide +kernel
private theorem p1_6 : FullFour.checkBlock cachedScore 0 0 0 1 162 27 = true := by decide +kernel
private theorem p1_7 : FullFour.checkBlock cachedScore 0 0 0 1 189 27 = true := by decide +kernel
private theorem p1_8 : FullFour.checkBlock cachedScore 0 0 0 1 216 27 = true := by decide +kernel
private theorem p1_9 : FullFour.checkBlock cachedScore 0 0 0 1 243 27 = true := by decide +kernel
private theorem p1_10 : FullFour.checkBlock cachedScore 0 0 0 1 270 27 = true := by decide +kernel
private theorem p1_11 : FullFour.checkBlock cachedScore 0 0 0 1 297 27 = true := by decide +kernel
private theorem p1_12 : FullFour.checkBlock cachedScore 0 0 0 1 324 27 = true := by decide +kernel
private theorem p1_13 : FullFour.checkBlock cachedScore 0 0 0 1 351 27 = true := by decide +kernel
private theorem p1_14 : FullFour.checkBlock cachedScore 0 0 0 1 378 27 = true := by decide +kernel
private theorem p1_15 : FullFour.checkBlock cachedScore 0 0 0 1 405 27 = true := by decide +kernel
private theorem p1_16 : FullFour.checkBlock cachedScore 0 0 0 1 432 27 = true := by decide +kernel
private theorem p1_17 : FullFour.checkBlock cachedScore 0 0 0 1 459 27 = true := by decide +kernel
private theorem p1_18 : FullFour.checkBlock cachedScore 0 0 0 1 486 27 = true := by decide +kernel
private theorem p1_19 : FullFour.checkBlock cachedScore 0 0 0 1 513 27 = true := by decide +kernel
private theorem p1_20 : FullFour.checkBlock cachedScore 0 0 0 1 540 27 = true := by decide +kernel
private theorem p1_21 : FullFour.checkBlock cachedScore 0 0 0 1 567 27 = true := by decide +kernel
private theorem p1_22 : FullFour.checkBlock cachedScore 0 0 0 1 594 27 = true := by decide +kernel
private theorem p1_23 : FullFour.checkBlock cachedScore 0 0 0 1 621 27 = true := by decide +kernel
private theorem p1_24 : FullFour.checkBlock cachedScore 0 0 0 1 648 27 = true := by decide +kernel
private theorem p1_25 : FullFour.checkBlock cachedScore 0 0 0 1 675 27 = true := by decide +kernel
private theorem p1_26 : FullFour.checkBlock cachedScore 0 0 0 1 702 27 = true := by decide +kernel

private theorem p1 : FullFour.checkPalette cachedScore (admit shape) 1 = true := by
  apply FullFour.palette_of_full _ _ 1
  apply FullFour.coverOrientations cachedScore 0 0 0 1
  intro i
  exact match i with
    | ⟨0,_⟩ => p1_0
    | ⟨1,_⟩ => p1_1
    | ⟨2,_⟩ => p1_2
    | ⟨3,_⟩ => p1_3
    | ⟨4,_⟩ => p1_4
    | ⟨5,_⟩ => p1_5
    | ⟨6,_⟩ => p1_6
    | ⟨7,_⟩ => p1_7
    | ⟨8,_⟩ => p1_8
    | ⟨9,_⟩ => p1_9
    | ⟨10,_⟩ => p1_10
    | ⟨11,_⟩ => p1_11
    | ⟨12,_⟩ => p1_12
    | ⟨13,_⟩ => p1_13
    | ⟨14,_⟩ => p1_14
    | ⟨15,_⟩ => p1_15
    | ⟨16,_⟩ => p1_16
    | ⟨17,_⟩ => p1_17
    | ⟨18,_⟩ => p1_18
    | ⟨19,_⟩ => p1_19
    | ⟨20,_⟩ => p1_20
    | ⟨21,_⟩ => p1_21
    | ⟨22,_⟩ => p1_22
    | ⟨23,_⟩ => p1_23
    | ⟨24,_⟩ => p1_24
    | ⟨25,_⟩ => p1_25
    | ⟨26,_⟩ => p1_26
    | ⟨n+27,h⟩ => by omega

private theorem p2_0 : FullFour.checkBlock cachedScore 0 0 0 2 0 27 = true := by decide +kernel
private theorem p2_1 : FullFour.checkBlock cachedScore 0 0 0 2 27 27 = true := by decide +kernel
private theorem p2_2 : FullFour.checkBlock cachedScore 0 0 0 2 54 27 = true := by decide +kernel
private theorem p2_3 : FullFour.checkBlock cachedScore 0 0 0 2 81 27 = true := by decide +kernel
private theorem p2_4 : FullFour.checkBlock cachedScore 0 0 0 2 108 27 = true := by decide +kernel
private theorem p2_5 : FullFour.checkBlock cachedScore 0 0 0 2 135 27 = true := by decide +kernel
private theorem p2_6 : FullFour.checkBlock cachedScore 0 0 0 2 162 27 = true := by decide +kernel
private theorem p2_7 : FullFour.checkBlock cachedScore 0 0 0 2 189 27 = true := by decide +kernel
private theorem p2_8 : FullFour.checkBlock cachedScore 0 0 0 2 216 27 = true := by decide +kernel
private theorem p2_9 : FullFour.checkBlock cachedScore 0 0 0 2 243 27 = true := by decide +kernel
private theorem p2_10 : FullFour.checkBlock cachedScore 0 0 0 2 270 27 = true := by decide +kernel
private theorem p2_11 : FullFour.checkBlock cachedScore 0 0 0 2 297 27 = true := by decide +kernel
private theorem p2_12 : FullFour.checkBlock cachedScore 0 0 0 2 324 27 = true := by decide +kernel
private theorem p2_13 : FullFour.checkBlock cachedScore 0 0 0 2 351 27 = true := by decide +kernel
private theorem p2_14 : FullFour.checkBlock cachedScore 0 0 0 2 378 27 = true := by decide +kernel
private theorem p2_15 : FullFour.checkBlock cachedScore 0 0 0 2 405 27 = true := by decide +kernel
private theorem p2_16 : FullFour.checkBlock cachedScore 0 0 0 2 432 27 = true := by decide +kernel
private theorem p2_17 : FullFour.checkBlock cachedScore 0 0 0 2 459 27 = true := by decide +kernel
private theorem p2_18 : FullFour.checkBlock cachedScore 0 0 0 2 486 27 = true := by decide +kernel
private theorem p2_19 : FullFour.checkBlock cachedScore 0 0 0 2 513 27 = true := by decide +kernel
private theorem p2_20 : FullFour.checkBlock cachedScore 0 0 0 2 540 27 = true := by decide +kernel
private theorem p2_21 : FullFour.checkBlock cachedScore 0 0 0 2 567 27 = true := by decide +kernel
private theorem p2_22 : FullFour.checkBlock cachedScore 0 0 0 2 594 27 = true := by decide +kernel
private theorem p2_23 : FullFour.checkBlock cachedScore 0 0 0 2 621 27 = true := by decide +kernel
private theorem p2_24 : FullFour.checkBlock cachedScore 0 0 0 2 648 27 = true := by decide +kernel
private theorem p2_25 : FullFour.checkBlock cachedScore 0 0 0 2 675 27 = true := by decide +kernel
private theorem p2_26 : FullFour.checkBlock cachedScore 0 0 0 2 702 27 = true := by decide +kernel

private theorem p2 : FullFour.checkPalette cachedScore (admit shape) 2 = true := by
  apply FullFour.palette_of_full _ _ 2
  apply FullFour.coverOrientations cachedScore 0 0 0 2
  intro i
  exact match i with
    | ⟨0,_⟩ => p2_0
    | ⟨1,_⟩ => p2_1
    | ⟨2,_⟩ => p2_2
    | ⟨3,_⟩ => p2_3
    | ⟨4,_⟩ => p2_4
    | ⟨5,_⟩ => p2_5
    | ⟨6,_⟩ => p2_6
    | ⟨7,_⟩ => p2_7
    | ⟨8,_⟩ => p2_8
    | ⟨9,_⟩ => p2_9
    | ⟨10,_⟩ => p2_10
    | ⟨11,_⟩ => p2_11
    | ⟨12,_⟩ => p2_12
    | ⟨13,_⟩ => p2_13
    | ⟨14,_⟩ => p2_14
    | ⟨15,_⟩ => p2_15
    | ⟨16,_⟩ => p2_16
    | ⟨17,_⟩ => p2_17
    | ⟨18,_⟩ => p2_18
    | ⟨19,_⟩ => p2_19
    | ⟨20,_⟩ => p2_20
    | ⟨21,_⟩ => p2_21
    | ⟨22,_⟩ => p2_22
    | ⟨23,_⟩ => p2_23
    | ⟨24,_⟩ => p2_24
    | ⟨25,_⟩ => p2_25
    | ⟨26,_⟩ => p2_26
    | ⟨n+27,h⟩ => by omega

private theorem p3_0 : FullFour.checkBlock cachedScore 0 0 0 3 0 27 = true := by decide +kernel
private theorem p3_1 : FullFour.checkBlock cachedScore 0 0 0 3 27 27 = true := by decide +kernel
private theorem p3_2 : FullFour.checkBlock cachedScore 0 0 0 3 54 27 = true := by decide +kernel
private theorem p3_3 : FullFour.checkBlock cachedScore 0 0 0 3 81 27 = true := by decide +kernel
private theorem p3_4 : FullFour.checkBlock cachedScore 0 0 0 3 108 27 = true := by decide +kernel
private theorem p3_5 : FullFour.checkBlock cachedScore 0 0 0 3 135 27 = true := by decide +kernel
private theorem p3_6 : FullFour.checkBlock cachedScore 0 0 0 3 162 27 = true := by decide +kernel
private theorem p3_7 : FullFour.checkBlock cachedScore 0 0 0 3 189 27 = true := by decide +kernel
private theorem p3_8 : FullFour.checkBlock cachedScore 0 0 0 3 216 27 = true := by decide +kernel
private theorem p3_9 : FullFour.checkBlock cachedScore 0 0 0 3 243 27 = true := by decide +kernel
private theorem p3_10 : FullFour.checkBlock cachedScore 0 0 0 3 270 27 = true := by decide +kernel
private theorem p3_11 : FullFour.checkBlock cachedScore 0 0 0 3 297 27 = true := by decide +kernel
private theorem p3_12 : FullFour.checkBlock cachedScore 0 0 0 3 324 27 = true := by decide +kernel
private theorem p3_13 : FullFour.checkBlock cachedScore 0 0 0 3 351 27 = true := by decide +kernel
private theorem p3_14 : FullFour.checkBlock cachedScore 0 0 0 3 378 27 = true := by decide +kernel
private theorem p3_15 : FullFour.checkBlock cachedScore 0 0 0 3 405 27 = true := by decide +kernel
private theorem p3_16 : FullFour.checkBlock cachedScore 0 0 0 3 432 27 = true := by decide +kernel
private theorem p3_17 : FullFour.checkBlock cachedScore 0 0 0 3 459 27 = true := by decide +kernel
private theorem p3_18 : FullFour.checkBlock cachedScore 0 0 0 3 486 27 = true := by decide +kernel
private theorem p3_19 : FullFour.checkBlock cachedScore 0 0 0 3 513 27 = true := by decide +kernel
private theorem p3_20 : FullFour.checkBlock cachedScore 0 0 0 3 540 27 = true := by decide +kernel
private theorem p3_21 : FullFour.checkBlock cachedScore 0 0 0 3 567 27 = true := by decide +kernel
private theorem p3_22 : FullFour.checkBlock cachedScore 0 0 0 3 594 27 = true := by decide +kernel
private theorem p3_23 : FullFour.checkBlock cachedScore 0 0 0 3 621 27 = true := by decide +kernel
private theorem p3_24 : FullFour.checkBlock cachedScore 0 0 0 3 648 27 = true := by decide +kernel
private theorem p3_25 : FullFour.checkBlock cachedScore 0 0 0 3 675 27 = true := by decide +kernel
private theorem p3_26 : FullFour.checkBlock cachedScore 0 0 0 3 702 27 = true := by decide +kernel

private theorem p3 : FullFour.checkPalette cachedScore (admit shape) 3 = true := by
  apply FullFour.palette_of_full _ _ 3
  apply FullFour.coverOrientations cachedScore 0 0 0 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p3_0
    | ⟨1,_⟩ => p3_1
    | ⟨2,_⟩ => p3_2
    | ⟨3,_⟩ => p3_3
    | ⟨4,_⟩ => p3_4
    | ⟨5,_⟩ => p3_5
    | ⟨6,_⟩ => p3_6
    | ⟨7,_⟩ => p3_7
    | ⟨8,_⟩ => p3_8
    | ⟨9,_⟩ => p3_9
    | ⟨10,_⟩ => p3_10
    | ⟨11,_⟩ => p3_11
    | ⟨12,_⟩ => p3_12
    | ⟨13,_⟩ => p3_13
    | ⟨14,_⟩ => p3_14
    | ⟨15,_⟩ => p3_15
    | ⟨16,_⟩ => p3_16
    | ⟨17,_⟩ => p3_17
    | ⟨18,_⟩ => p3_18
    | ⟨19,_⟩ => p3_19
    | ⟨20,_⟩ => p3_20
    | ⟨21,_⟩ => p3_21
    | ⟨22,_⟩ => p3_22
    | ⟨23,_⟩ => p3_23
    | ⟨24,_⟩ => p3_24
    | ⟨25,_⟩ => p3_25
    | ⟨26,_⟩ => p3_26
    | ⟨n+27,h⟩ => by omega

private theorem p4 : FullFour.checkPalette cachedScore (admit shape) 4 = true := by decide +kernel
private theorem p5_0 : FullFour.checkBlock cachedScore 0 0 1 1 0 27 = true := by decide +kernel
private theorem p5_1 : FullFour.checkBlock cachedScore 0 0 1 1 27 27 = true := by decide +kernel
private theorem p5_2 : FullFour.checkBlock cachedScore 0 0 1 1 54 27 = true := by decide +kernel
private theorem p5_3 : FullFour.checkBlock cachedScore 0 0 1 1 81 27 = true := by decide +kernel
private theorem p5_4 : FullFour.checkBlock cachedScore 0 0 1 1 108 27 = true := by decide +kernel
private theorem p5_5 : FullFour.checkBlock cachedScore 0 0 1 1 135 27 = true := by decide +kernel
private theorem p5_6 : FullFour.checkBlock cachedScore 0 0 1 1 162 27 = true := by decide +kernel
private theorem p5_7 : FullFour.checkBlock cachedScore 0 0 1 1 189 27 = true := by decide +kernel
private theorem p5_8 : FullFour.checkBlock cachedScore 0 0 1 1 216 27 = true := by decide +kernel
private theorem p5_9 : FullFour.checkBlock cachedScore 0 0 1 1 243 27 = true := by decide +kernel
private theorem p5_10 : FullFour.checkBlock cachedScore 0 0 1 1 270 27 = true := by decide +kernel
private theorem p5_11 : FullFour.checkBlock cachedScore 0 0 1 1 297 27 = true := by decide +kernel
private theorem p5_12 : FullFour.checkBlock cachedScore 0 0 1 1 324 27 = true := by decide +kernel
private theorem p5_13 : FullFour.checkBlock cachedScore 0 0 1 1 351 27 = true := by decide +kernel
private theorem p5_14 : FullFour.checkBlock cachedScore 0 0 1 1 378 27 = true := by decide +kernel
private theorem p5_15 : FullFour.checkBlock cachedScore 0 0 1 1 405 27 = true := by decide +kernel
private theorem p5_16 : FullFour.checkBlock cachedScore 0 0 1 1 432 27 = true := by decide +kernel
private theorem p5_17 : FullFour.checkBlock cachedScore 0 0 1 1 459 27 = true := by decide +kernel
private theorem p5_18 : FullFour.checkBlock cachedScore 0 0 1 1 486 27 = true := by decide +kernel
private theorem p5_19 : FullFour.checkBlock cachedScore 0 0 1 1 513 27 = true := by decide +kernel
private theorem p5_20 : FullFour.checkBlock cachedScore 0 0 1 1 540 27 = true := by decide +kernel
private theorem p5_21 : FullFour.checkBlock cachedScore 0 0 1 1 567 27 = true := by decide +kernel
private theorem p5_22 : FullFour.checkBlock cachedScore 0 0 1 1 594 27 = true := by decide +kernel
private theorem p5_23 : FullFour.checkBlock cachedScore 0 0 1 1 621 27 = true := by decide +kernel
private theorem p5_24 : FullFour.checkBlock cachedScore 0 0 1 1 648 27 = true := by decide +kernel
private theorem p5_25 : FullFour.checkBlock cachedScore 0 0 1 1 675 27 = true := by decide +kernel
private theorem p5_26 : FullFour.checkBlock cachedScore 0 0 1 1 702 27 = true := by decide +kernel

private theorem p5 : FullFour.checkPalette cachedScore (admit shape) 5 = true := by
  apply FullFour.palette_of_full _ _ 5
  apply FullFour.coverOrientations cachedScore 0 0 1 1
  intro i
  exact match i with
    | ⟨0,_⟩ => p5_0
    | ⟨1,_⟩ => p5_1
    | ⟨2,_⟩ => p5_2
    | ⟨3,_⟩ => p5_3
    | ⟨4,_⟩ => p5_4
    | ⟨5,_⟩ => p5_5
    | ⟨6,_⟩ => p5_6
    | ⟨7,_⟩ => p5_7
    | ⟨8,_⟩ => p5_8
    | ⟨9,_⟩ => p5_9
    | ⟨10,_⟩ => p5_10
    | ⟨11,_⟩ => p5_11
    | ⟨12,_⟩ => p5_12
    | ⟨13,_⟩ => p5_13
    | ⟨14,_⟩ => p5_14
    | ⟨15,_⟩ => p5_15
    | ⟨16,_⟩ => p5_16
    | ⟨17,_⟩ => p5_17
    | ⟨18,_⟩ => p5_18
    | ⟨19,_⟩ => p5_19
    | ⟨20,_⟩ => p5_20
    | ⟨21,_⟩ => p5_21
    | ⟨22,_⟩ => p5_22
    | ⟨23,_⟩ => p5_23
    | ⟨24,_⟩ => p5_24
    | ⟨25,_⟩ => p5_25
    | ⟨26,_⟩ => p5_26
    | ⟨n+27,h⟩ => by omega

private theorem p6_0 : FullFour.checkBlock cachedScore 0 0 1 2 0 27 = true := by decide +kernel
private theorem p6_1 : FullFour.checkBlock cachedScore 0 0 1 2 27 27 = true := by decide +kernel
private theorem p6_2 : FullFour.checkBlock cachedScore 0 0 1 2 54 27 = true := by decide +kernel
private theorem p6_3 : FullFour.checkBlock cachedScore 0 0 1 2 81 27 = true := by decide +kernel
private theorem p6_4 : FullFour.checkBlock cachedScore 0 0 1 2 108 27 = true := by decide +kernel
private theorem p6_5 : FullFour.checkBlock cachedScore 0 0 1 2 135 27 = true := by decide +kernel
private theorem p6_6 : FullFour.checkBlock cachedScore 0 0 1 2 162 27 = true := by decide +kernel
private theorem p6_7 : FullFour.checkBlock cachedScore 0 0 1 2 189 27 = true := by decide +kernel
private theorem p6_8 : FullFour.checkBlock cachedScore 0 0 1 2 216 27 = true := by decide +kernel
private theorem p6_9 : FullFour.checkBlock cachedScore 0 0 1 2 243 27 = true := by decide +kernel
private theorem p6_10 : FullFour.checkBlock cachedScore 0 0 1 2 270 27 = true := by decide +kernel
private theorem p6_11 : FullFour.checkBlock cachedScore 0 0 1 2 297 27 = true := by decide +kernel
private theorem p6_12 : FullFour.checkBlock cachedScore 0 0 1 2 324 27 = true := by decide +kernel
private theorem p6_13 : FullFour.checkBlock cachedScore 0 0 1 2 351 27 = true := by decide +kernel
private theorem p6_14 : FullFour.checkBlock cachedScore 0 0 1 2 378 27 = true := by decide +kernel
private theorem p6_15 : FullFour.checkBlock cachedScore 0 0 1 2 405 27 = true := by decide +kernel
private theorem p6_16 : FullFour.checkBlock cachedScore 0 0 1 2 432 27 = true := by decide +kernel
private theorem p6_17 : FullFour.checkBlock cachedScore 0 0 1 2 459 27 = true := by decide +kernel
private theorem p6_18 : FullFour.checkBlock cachedScore 0 0 1 2 486 27 = true := by decide +kernel
private theorem p6_19 : FullFour.checkBlock cachedScore 0 0 1 2 513 27 = true := by decide +kernel
private theorem p6_20 : FullFour.checkBlock cachedScore 0 0 1 2 540 27 = true := by decide +kernel
private theorem p6_21 : FullFour.checkBlock cachedScore 0 0 1 2 567 27 = true := by decide +kernel
private theorem p6_22 : FullFour.checkBlock cachedScore 0 0 1 2 594 27 = true := by decide +kernel
private theorem p6_23 : FullFour.checkBlock cachedScore 0 0 1 2 621 27 = true := by decide +kernel
private theorem p6_24 : FullFour.checkBlock cachedScore 0 0 1 2 648 27 = true := by decide +kernel
private theorem p6_25 : FullFour.checkBlock cachedScore 0 0 1 2 675 27 = true := by decide +kernel
private theorem p6_26 : FullFour.checkBlock cachedScore 0 0 1 2 702 27 = true := by decide +kernel

private theorem p6 : FullFour.checkPalette cachedScore (admit shape) 6 = true := by
  apply FullFour.palette_of_full _ _ 6
  apply FullFour.coverOrientations cachedScore 0 0 1 2
  intro i
  exact match i with
    | ⟨0,_⟩ => p6_0
    | ⟨1,_⟩ => p6_1
    | ⟨2,_⟩ => p6_2
    | ⟨3,_⟩ => p6_3
    | ⟨4,_⟩ => p6_4
    | ⟨5,_⟩ => p6_5
    | ⟨6,_⟩ => p6_6
    | ⟨7,_⟩ => p6_7
    | ⟨8,_⟩ => p6_8
    | ⟨9,_⟩ => p6_9
    | ⟨10,_⟩ => p6_10
    | ⟨11,_⟩ => p6_11
    | ⟨12,_⟩ => p6_12
    | ⟨13,_⟩ => p6_13
    | ⟨14,_⟩ => p6_14
    | ⟨15,_⟩ => p6_15
    | ⟨16,_⟩ => p6_16
    | ⟨17,_⟩ => p6_17
    | ⟨18,_⟩ => p6_18
    | ⟨19,_⟩ => p6_19
    | ⟨20,_⟩ => p6_20
    | ⟨21,_⟩ => p6_21
    | ⟨22,_⟩ => p6_22
    | ⟨23,_⟩ => p6_23
    | ⟨24,_⟩ => p6_24
    | ⟨25,_⟩ => p6_25
    | ⟨26,_⟩ => p6_26
    | ⟨n+27,h⟩ => by omega

private theorem p7_0 : FullFour.checkBlock cachedScore 0 0 1 3 0 27 = true := by decide +kernel
private theorem p7_1 : FullFour.checkBlock cachedScore 0 0 1 3 27 27 = true := by decide +kernel
private theorem p7_2 : FullFour.checkBlock cachedScore 0 0 1 3 54 27 = true := by decide +kernel
private theorem p7_3 : FullFour.checkBlock cachedScore 0 0 1 3 81 27 = true := by decide +kernel
private theorem p7_4 : FullFour.checkBlock cachedScore 0 0 1 3 108 27 = true := by decide +kernel
private theorem p7_5 : FullFour.checkBlock cachedScore 0 0 1 3 135 27 = true := by decide +kernel
private theorem p7_6 : FullFour.checkBlock cachedScore 0 0 1 3 162 27 = true := by decide +kernel
private theorem p7_7 : FullFour.checkBlock cachedScore 0 0 1 3 189 27 = true := by decide +kernel
private theorem p7_8 : FullFour.checkBlock cachedScore 0 0 1 3 216 27 = true := by decide +kernel
private theorem p7_9 : FullFour.checkBlock cachedScore 0 0 1 3 243 27 = true := by decide +kernel
private theorem p7_10 : FullFour.checkBlock cachedScore 0 0 1 3 270 27 = true := by decide +kernel
private theorem p7_11 : FullFour.checkBlock cachedScore 0 0 1 3 297 27 = true := by decide +kernel
private theorem p7_12 : FullFour.checkBlock cachedScore 0 0 1 3 324 27 = true := by decide +kernel
private theorem p7_13 : FullFour.checkBlock cachedScore 0 0 1 3 351 27 = true := by decide +kernel
private theorem p7_14 : FullFour.checkBlock cachedScore 0 0 1 3 378 27 = true := by decide +kernel
private theorem p7_15 : FullFour.checkBlock cachedScore 0 0 1 3 405 27 = true := by decide +kernel
private theorem p7_16 : FullFour.checkBlock cachedScore 0 0 1 3 432 27 = true := by decide +kernel
private theorem p7_17 : FullFour.checkBlock cachedScore 0 0 1 3 459 27 = true := by decide +kernel
private theorem p7_18 : FullFour.checkBlock cachedScore 0 0 1 3 486 27 = true := by decide +kernel
private theorem p7_19 : FullFour.checkBlock cachedScore 0 0 1 3 513 27 = true := by decide +kernel
private theorem p7_20 : FullFour.checkBlock cachedScore 0 0 1 3 540 27 = true := by decide +kernel
private theorem p7_21 : FullFour.checkBlock cachedScore 0 0 1 3 567 27 = true := by decide +kernel
private theorem p7_22 : FullFour.checkBlock cachedScore 0 0 1 3 594 27 = true := by decide +kernel
private theorem p7_23 : FullFour.checkBlock cachedScore 0 0 1 3 621 27 = true := by decide +kernel
private theorem p7_24 : FullFour.checkBlock cachedScore 0 0 1 3 648 27 = true := by decide +kernel
private theorem p7_25 : FullFour.checkBlock cachedScore 0 0 1 3 675 27 = true := by decide +kernel
private theorem p7_26 : FullFour.checkBlock cachedScore 0 0 1 3 702 27 = true := by decide +kernel

private theorem p7 : FullFour.checkPalette cachedScore (admit shape) 7 = true := by
  apply FullFour.palette_of_full _ _ 7
  apply FullFour.coverOrientations cachedScore 0 0 1 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p7_0
    | ⟨1,_⟩ => p7_1
    | ⟨2,_⟩ => p7_2
    | ⟨3,_⟩ => p7_3
    | ⟨4,_⟩ => p7_4
    | ⟨5,_⟩ => p7_5
    | ⟨6,_⟩ => p7_6
    | ⟨7,_⟩ => p7_7
    | ⟨8,_⟩ => p7_8
    | ⟨9,_⟩ => p7_9
    | ⟨10,_⟩ => p7_10
    | ⟨11,_⟩ => p7_11
    | ⟨12,_⟩ => p7_12
    | ⟨13,_⟩ => p7_13
    | ⟨14,_⟩ => p7_14
    | ⟨15,_⟩ => p7_15
    | ⟨16,_⟩ => p7_16
    | ⟨17,_⟩ => p7_17
    | ⟨18,_⟩ => p7_18
    | ⟨19,_⟩ => p7_19
    | ⟨20,_⟩ => p7_20
    | ⟨21,_⟩ => p7_21
    | ⟨22,_⟩ => p7_22
    | ⟨23,_⟩ => p7_23
    | ⟨24,_⟩ => p7_24
    | ⟨25,_⟩ => p7_25
    | ⟨26,_⟩ => p7_26
    | ⟨n+27,h⟩ => by omega

private theorem p8 : FullFour.checkPalette cachedScore (admit shape) 8 = true := by decide +kernel
private theorem p9 : FullFour.checkPalette cachedScore (admit shape) 9 = true := by decide +kernel
private theorem p10_0 : FullFour.checkBlock cachedScore 0 0 2 2 0 27 = true := by decide +kernel
private theorem p10_1 : FullFour.checkBlock cachedScore 0 0 2 2 27 27 = true := by decide +kernel
private theorem p10_2 : FullFour.checkBlock cachedScore 0 0 2 2 54 27 = true := by decide +kernel
private theorem p10_3 : FullFour.checkBlock cachedScore 0 0 2 2 81 27 = true := by decide +kernel
private theorem p10_4 : FullFour.checkBlock cachedScore 0 0 2 2 108 27 = true := by decide +kernel
private theorem p10_5 : FullFour.checkBlock cachedScore 0 0 2 2 135 27 = true := by decide +kernel
private theorem p10_6 : FullFour.checkBlock cachedScore 0 0 2 2 162 27 = true := by decide +kernel
private theorem p10_7 : FullFour.checkBlock cachedScore 0 0 2 2 189 27 = true := by decide +kernel
private theorem p10_8 : FullFour.checkBlock cachedScore 0 0 2 2 216 27 = true := by decide +kernel
private theorem p10_9 : FullFour.checkBlock cachedScore 0 0 2 2 243 27 = true := by decide +kernel
private theorem p10_10 : FullFour.checkBlock cachedScore 0 0 2 2 270 27 = true := by decide +kernel
private theorem p10_11 : FullFour.checkBlock cachedScore 0 0 2 2 297 27 = true := by decide +kernel
private theorem p10_12 : FullFour.checkBlock cachedScore 0 0 2 2 324 27 = true := by decide +kernel
private theorem p10_13 : FullFour.checkBlock cachedScore 0 0 2 2 351 27 = true := by decide +kernel
private theorem p10_14 : FullFour.checkBlock cachedScore 0 0 2 2 378 27 = true := by decide +kernel
private theorem p10_15 : FullFour.checkBlock cachedScore 0 0 2 2 405 27 = true := by decide +kernel
private theorem p10_16 : FullFour.checkBlock cachedScore 0 0 2 2 432 27 = true := by decide +kernel
private theorem p10_17 : FullFour.checkBlock cachedScore 0 0 2 2 459 27 = true := by decide +kernel
private theorem p10_18 : FullFour.checkBlock cachedScore 0 0 2 2 486 27 = true := by decide +kernel
private theorem p10_19 : FullFour.checkBlock cachedScore 0 0 2 2 513 27 = true := by decide +kernel
private theorem p10_20 : FullFour.checkBlock cachedScore 0 0 2 2 540 27 = true := by decide +kernel
private theorem p10_21 : FullFour.checkBlock cachedScore 0 0 2 2 567 27 = true := by decide +kernel
private theorem p10_22 : FullFour.checkBlock cachedScore 0 0 2 2 594 27 = true := by decide +kernel
private theorem p10_23 : FullFour.checkBlock cachedScore 0 0 2 2 621 27 = true := by decide +kernel
private theorem p10_24 : FullFour.checkBlock cachedScore 0 0 2 2 648 27 = true := by decide +kernel
private theorem p10_25 : FullFour.checkBlock cachedScore 0 0 2 2 675 27 = true := by decide +kernel
private theorem p10_26 : FullFour.checkBlock cachedScore 0 0 2 2 702 27 = true := by decide +kernel

private theorem p10 : FullFour.checkPalette cachedScore (admit shape) 10 = true := by
  apply FullFour.palette_of_full _ _ 10
  apply FullFour.coverOrientations cachedScore 0 0 2 2
  intro i
  exact match i with
    | ⟨0,_⟩ => p10_0
    | ⟨1,_⟩ => p10_1
    | ⟨2,_⟩ => p10_2
    | ⟨3,_⟩ => p10_3
    | ⟨4,_⟩ => p10_4
    | ⟨5,_⟩ => p10_5
    | ⟨6,_⟩ => p10_6
    | ⟨7,_⟩ => p10_7
    | ⟨8,_⟩ => p10_8
    | ⟨9,_⟩ => p10_9
    | ⟨10,_⟩ => p10_10
    | ⟨11,_⟩ => p10_11
    | ⟨12,_⟩ => p10_12
    | ⟨13,_⟩ => p10_13
    | ⟨14,_⟩ => p10_14
    | ⟨15,_⟩ => p10_15
    | ⟨16,_⟩ => p10_16
    | ⟨17,_⟩ => p10_17
    | ⟨18,_⟩ => p10_18
    | ⟨19,_⟩ => p10_19
    | ⟨20,_⟩ => p10_20
    | ⟨21,_⟩ => p10_21
    | ⟨22,_⟩ => p10_22
    | ⟨23,_⟩ => p10_23
    | ⟨24,_⟩ => p10_24
    | ⟨25,_⟩ => p10_25
    | ⟨26,_⟩ => p10_26
    | ⟨n+27,h⟩ => by omega

private theorem p11_0 : FullFour.checkBlock cachedScore 0 0 2 3 0 27 = true := by decide +kernel
private theorem p11_1 : FullFour.checkBlock cachedScore 0 0 2 3 27 27 = true := by decide +kernel
private theorem p11_2 : FullFour.checkBlock cachedScore 0 0 2 3 54 27 = true := by decide +kernel
private theorem p11_3 : FullFour.checkBlock cachedScore 0 0 2 3 81 27 = true := by decide +kernel
private theorem p11_4 : FullFour.checkBlock cachedScore 0 0 2 3 108 27 = true := by decide +kernel
private theorem p11_5 : FullFour.checkBlock cachedScore 0 0 2 3 135 27 = true := by decide +kernel
private theorem p11_6 : FullFour.checkBlock cachedScore 0 0 2 3 162 27 = true := by decide +kernel
private theorem p11_7 : FullFour.checkBlock cachedScore 0 0 2 3 189 27 = true := by decide +kernel
private theorem p11_8 : FullFour.checkBlock cachedScore 0 0 2 3 216 27 = true := by decide +kernel
private theorem p11_9 : FullFour.checkBlock cachedScore 0 0 2 3 243 27 = true := by decide +kernel
private theorem p11_10 : FullFour.checkBlock cachedScore 0 0 2 3 270 27 = true := by decide +kernel
private theorem p11_11 : FullFour.checkBlock cachedScore 0 0 2 3 297 27 = true := by decide +kernel
private theorem p11_12 : FullFour.checkBlock cachedScore 0 0 2 3 324 27 = true := by decide +kernel
private theorem p11_13 : FullFour.checkBlock cachedScore 0 0 2 3 351 27 = true := by decide +kernel
private theorem p11_14 : FullFour.checkBlock cachedScore 0 0 2 3 378 27 = true := by decide +kernel
private theorem p11_15 : FullFour.checkBlock cachedScore 0 0 2 3 405 27 = true := by decide +kernel
private theorem p11_16 : FullFour.checkBlock cachedScore 0 0 2 3 432 27 = true := by decide +kernel
private theorem p11_17 : FullFour.checkBlock cachedScore 0 0 2 3 459 27 = true := by decide +kernel
private theorem p11_18 : FullFour.checkBlock cachedScore 0 0 2 3 486 27 = true := by decide +kernel
private theorem p11_19 : FullFour.checkBlock cachedScore 0 0 2 3 513 27 = true := by decide +kernel
private theorem p11_20 : FullFour.checkBlock cachedScore 0 0 2 3 540 27 = true := by decide +kernel
private theorem p11_21 : FullFour.checkBlock cachedScore 0 0 2 3 567 27 = true := by decide +kernel
private theorem p11_22 : FullFour.checkBlock cachedScore 0 0 2 3 594 27 = true := by decide +kernel
private theorem p11_23 : FullFour.checkBlock cachedScore 0 0 2 3 621 27 = true := by decide +kernel
private theorem p11_24 : FullFour.checkBlock cachedScore 0 0 2 3 648 27 = true := by decide +kernel
private theorem p11_25 : FullFour.checkBlock cachedScore 0 0 2 3 675 27 = true := by decide +kernel
private theorem p11_26 : FullFour.checkBlock cachedScore 0 0 2 3 702 27 = true := by decide +kernel

private theorem p11 : FullFour.checkPalette cachedScore (admit shape) 11 = true := by
  apply FullFour.palette_of_full _ _ 11
  apply FullFour.coverOrientations cachedScore 0 0 2 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p11_0
    | ⟨1,_⟩ => p11_1
    | ⟨2,_⟩ => p11_2
    | ⟨3,_⟩ => p11_3
    | ⟨4,_⟩ => p11_4
    | ⟨5,_⟩ => p11_5
    | ⟨6,_⟩ => p11_6
    | ⟨7,_⟩ => p11_7
    | ⟨8,_⟩ => p11_8
    | ⟨9,_⟩ => p11_9
    | ⟨10,_⟩ => p11_10
    | ⟨11,_⟩ => p11_11
    | ⟨12,_⟩ => p11_12
    | ⟨13,_⟩ => p11_13
    | ⟨14,_⟩ => p11_14
    | ⟨15,_⟩ => p11_15
    | ⟨16,_⟩ => p11_16
    | ⟨17,_⟩ => p11_17
    | ⟨18,_⟩ => p11_18
    | ⟨19,_⟩ => p11_19
    | ⟨20,_⟩ => p11_20
    | ⟨21,_⟩ => p11_21
    | ⟨22,_⟩ => p11_22
    | ⟨23,_⟩ => p11_23
    | ⟨24,_⟩ => p11_24
    | ⟨25,_⟩ => p11_25
    | ⟨26,_⟩ => p11_26
    | ⟨n+27,h⟩ => by omega

private theorem p12 : FullFour.checkPalette cachedScore (admit shape) 12 = true := by decide +kernel
private theorem p13 : FullFour.checkPalette cachedScore (admit shape) 13 = true := by decide +kernel
private theorem p14 : FullFour.checkPalette cachedScore (admit shape) 14 = true := by decide +kernel
private theorem p15_0 : FullFour.checkBlock cachedScore 0 0 3 3 0 27 = true := by decide +kernel
private theorem p15_1 : FullFour.checkBlock cachedScore 0 0 3 3 27 27 = true := by decide +kernel
private theorem p15_2 : FullFour.checkBlock cachedScore 0 0 3 3 54 27 = true := by decide +kernel
private theorem p15_3 : FullFour.checkBlock cachedScore 0 0 3 3 81 27 = true := by decide +kernel
private theorem p15_4 : FullFour.checkBlock cachedScore 0 0 3 3 108 27 = true := by decide +kernel
private theorem p15_5 : FullFour.checkBlock cachedScore 0 0 3 3 135 27 = true := by decide +kernel
private theorem p15_6 : FullFour.checkBlock cachedScore 0 0 3 3 162 27 = true := by decide +kernel
private theorem p15_7 : FullFour.checkBlock cachedScore 0 0 3 3 189 27 = true := by decide +kernel
private theorem p15_8 : FullFour.checkBlock cachedScore 0 0 3 3 216 27 = true := by decide +kernel
private theorem p15_9 : FullFour.checkBlock cachedScore 0 0 3 3 243 27 = true := by decide +kernel
private theorem p15_10 : FullFour.checkBlock cachedScore 0 0 3 3 270 27 = true := by decide +kernel
private theorem p15_11 : FullFour.checkBlock cachedScore 0 0 3 3 297 27 = true := by decide +kernel
private theorem p15_12 : FullFour.checkBlock cachedScore 0 0 3 3 324 27 = true := by decide +kernel
private theorem p15_13 : FullFour.checkBlock cachedScore 0 0 3 3 351 27 = true := by decide +kernel
private theorem p15_14 : FullFour.checkBlock cachedScore 0 0 3 3 378 27 = true := by decide +kernel
private theorem p15_15 : FullFour.checkBlock cachedScore 0 0 3 3 405 27 = true := by decide +kernel
private theorem p15_16 : FullFour.checkBlock cachedScore 0 0 3 3 432 27 = true := by decide +kernel
private theorem p15_17 : FullFour.checkBlock cachedScore 0 0 3 3 459 27 = true := by decide +kernel
private theorem p15_18 : FullFour.checkBlock cachedScore 0 0 3 3 486 27 = true := by decide +kernel
private theorem p15_19 : FullFour.checkBlock cachedScore 0 0 3 3 513 27 = true := by decide +kernel
private theorem p15_20 : FullFour.checkBlock cachedScore 0 0 3 3 540 27 = true := by decide +kernel
private theorem p15_21 : FullFour.checkBlock cachedScore 0 0 3 3 567 27 = true := by decide +kernel
private theorem p15_22 : FullFour.checkBlock cachedScore 0 0 3 3 594 27 = true := by decide +kernel
private theorem p15_23 : FullFour.checkBlock cachedScore 0 0 3 3 621 27 = true := by decide +kernel
private theorem p15_24 : FullFour.checkBlock cachedScore 0 0 3 3 648 27 = true := by decide +kernel
private theorem p15_25 : FullFour.checkBlock cachedScore 0 0 3 3 675 27 = true := by decide +kernel
private theorem p15_26 : FullFour.checkBlock cachedScore 0 0 3 3 702 27 = true := by decide +kernel

private theorem p15 : FullFour.checkPalette cachedScore (admit shape) 15 = true := by
  apply FullFour.palette_of_full _ _ 15
  apply FullFour.coverOrientations cachedScore 0 0 3 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p15_0
    | ⟨1,_⟩ => p15_1
    | ⟨2,_⟩ => p15_2
    | ⟨3,_⟩ => p15_3
    | ⟨4,_⟩ => p15_4
    | ⟨5,_⟩ => p15_5
    | ⟨6,_⟩ => p15_6
    | ⟨7,_⟩ => p15_7
    | ⟨8,_⟩ => p15_8
    | ⟨9,_⟩ => p15_9
    | ⟨10,_⟩ => p15_10
    | ⟨11,_⟩ => p15_11
    | ⟨12,_⟩ => p15_12
    | ⟨13,_⟩ => p15_13
    | ⟨14,_⟩ => p15_14
    | ⟨15,_⟩ => p15_15
    | ⟨16,_⟩ => p15_16
    | ⟨17,_⟩ => p15_17
    | ⟨18,_⟩ => p15_18
    | ⟨19,_⟩ => p15_19
    | ⟨20,_⟩ => p15_20
    | ⟨21,_⟩ => p15_21
    | ⟨22,_⟩ => p15_22
    | ⟨23,_⟩ => p15_23
    | ⟨24,_⟩ => p15_24
    | ⟨25,_⟩ => p15_25
    | ⟨26,_⟩ => p15_26
    | ⟨n+27,h⟩ => by omega

private theorem p16 : FullFour.checkPalette cachedScore (admit shape) 16 = true := by decide +kernel
private theorem p17 : FullFour.checkPalette cachedScore (admit shape) 17 = true := by decide +kernel
private theorem p18 : FullFour.checkPalette cachedScore (admit shape) 18 = true := by decide +kernel
private theorem p19 : FullFour.checkPalette cachedScore (admit shape) 19 = true := by decide +kernel
private theorem p20 : FullFour.checkPalette cachedScore (admit shape) 20 = true := by decide +kernel
private theorem p21_0 : FullFour.checkBlock cachedScore 0 1 1 1 0 27 = true := by decide +kernel
private theorem p21_1 : FullFour.checkBlock cachedScore 0 1 1 1 27 27 = true := by decide +kernel
private theorem p21_2 : FullFour.checkBlock cachedScore 0 1 1 1 54 27 = true := by decide +kernel
private theorem p21_3 : FullFour.checkBlock cachedScore 0 1 1 1 81 27 = true := by decide +kernel
private theorem p21_4 : FullFour.checkBlock cachedScore 0 1 1 1 108 27 = true := by decide +kernel
private theorem p21_5 : FullFour.checkBlock cachedScore 0 1 1 1 135 27 = true := by decide +kernel
private theorem p21_6 : FullFour.checkBlock cachedScore 0 1 1 1 162 27 = true := by decide +kernel
private theorem p21_7 : FullFour.checkBlock cachedScore 0 1 1 1 189 27 = true := by decide +kernel
private theorem p21_8 : FullFour.checkBlock cachedScore 0 1 1 1 216 27 = true := by decide +kernel
private theorem p21_9 : FullFour.checkBlock cachedScore 0 1 1 1 243 27 = true := by decide +kernel
private theorem p21_10 : FullFour.checkBlock cachedScore 0 1 1 1 270 27 = true := by decide +kernel
private theorem p21_11 : FullFour.checkBlock cachedScore 0 1 1 1 297 27 = true := by decide +kernel
private theorem p21_12 : FullFour.checkBlock cachedScore 0 1 1 1 324 27 = true := by decide +kernel
private theorem p21_13 : FullFour.checkBlock cachedScore 0 1 1 1 351 27 = true := by decide +kernel
private theorem p21_14 : FullFour.checkBlock cachedScore 0 1 1 1 378 27 = true := by decide +kernel
private theorem p21_15 : FullFour.checkBlock cachedScore 0 1 1 1 405 27 = true := by decide +kernel
private theorem p21_16 : FullFour.checkBlock cachedScore 0 1 1 1 432 27 = true := by decide +kernel
private theorem p21_17 : FullFour.checkBlock cachedScore 0 1 1 1 459 27 = true := by decide +kernel
private theorem p21_18 : FullFour.checkBlock cachedScore 0 1 1 1 486 27 = true := by decide +kernel
private theorem p21_19 : FullFour.checkBlock cachedScore 0 1 1 1 513 27 = true := by decide +kernel
private theorem p21_20 : FullFour.checkBlock cachedScore 0 1 1 1 540 27 = true := by decide +kernel
private theorem p21_21 : FullFour.checkBlock cachedScore 0 1 1 1 567 27 = true := by decide +kernel
private theorem p21_22 : FullFour.checkBlock cachedScore 0 1 1 1 594 27 = true := by decide +kernel
private theorem p21_23 : FullFour.checkBlock cachedScore 0 1 1 1 621 27 = true := by decide +kernel
private theorem p21_24 : FullFour.checkBlock cachedScore 0 1 1 1 648 27 = true := by decide +kernel
private theorem p21_25 : FullFour.checkBlock cachedScore 0 1 1 1 675 27 = true := by decide +kernel
private theorem p21_26 : FullFour.checkBlock cachedScore 0 1 1 1 702 27 = true := by decide +kernel

private theorem p21 : FullFour.checkPalette cachedScore (admit shape) 21 = true := by
  apply FullFour.palette_of_full _ _ 21
  apply FullFour.coverOrientations cachedScore 0 1 1 1
  intro i
  exact match i with
    | ⟨0,_⟩ => p21_0
    | ⟨1,_⟩ => p21_1
    | ⟨2,_⟩ => p21_2
    | ⟨3,_⟩ => p21_3
    | ⟨4,_⟩ => p21_4
    | ⟨5,_⟩ => p21_5
    | ⟨6,_⟩ => p21_6
    | ⟨7,_⟩ => p21_7
    | ⟨8,_⟩ => p21_8
    | ⟨9,_⟩ => p21_9
    | ⟨10,_⟩ => p21_10
    | ⟨11,_⟩ => p21_11
    | ⟨12,_⟩ => p21_12
    | ⟨13,_⟩ => p21_13
    | ⟨14,_⟩ => p21_14
    | ⟨15,_⟩ => p21_15
    | ⟨16,_⟩ => p21_16
    | ⟨17,_⟩ => p21_17
    | ⟨18,_⟩ => p21_18
    | ⟨19,_⟩ => p21_19
    | ⟨20,_⟩ => p21_20
    | ⟨21,_⟩ => p21_21
    | ⟨22,_⟩ => p21_22
    | ⟨23,_⟩ => p21_23
    | ⟨24,_⟩ => p21_24
    | ⟨25,_⟩ => p21_25
    | ⟨26,_⟩ => p21_26
    | ⟨n+27,h⟩ => by omega

private theorem p22_0 : FullFour.checkBlock cachedScore 0 1 1 2 0 27 = true := by decide +kernel
private theorem p22_1 : FullFour.checkBlock cachedScore 0 1 1 2 27 27 = true := by decide +kernel
private theorem p22_2 : FullFour.checkBlock cachedScore 0 1 1 2 54 27 = true := by decide +kernel
private theorem p22_3 : FullFour.checkBlock cachedScore 0 1 1 2 81 27 = true := by decide +kernel
private theorem p22_4 : FullFour.checkBlock cachedScore 0 1 1 2 108 27 = true := by decide +kernel
private theorem p22_5 : FullFour.checkBlock cachedScore 0 1 1 2 135 27 = true := by decide +kernel
private theorem p22_6 : FullFour.checkBlock cachedScore 0 1 1 2 162 27 = true := by decide +kernel
private theorem p22_7 : FullFour.checkBlock cachedScore 0 1 1 2 189 27 = true := by decide +kernel
private theorem p22_8 : FullFour.checkBlock cachedScore 0 1 1 2 216 27 = true := by decide +kernel
private theorem p22_9 : FullFour.checkBlock cachedScore 0 1 1 2 243 27 = true := by decide +kernel
private theorem p22_10 : FullFour.checkBlock cachedScore 0 1 1 2 270 27 = true := by decide +kernel
private theorem p22_11 : FullFour.checkBlock cachedScore 0 1 1 2 297 27 = true := by decide +kernel
private theorem p22_12 : FullFour.checkBlock cachedScore 0 1 1 2 324 27 = true := by decide +kernel
private theorem p22_13 : FullFour.checkBlock cachedScore 0 1 1 2 351 27 = true := by decide +kernel
private theorem p22_14 : FullFour.checkBlock cachedScore 0 1 1 2 378 27 = true := by decide +kernel
private theorem p22_15 : FullFour.checkBlock cachedScore 0 1 1 2 405 27 = true := by decide +kernel
private theorem p22_16 : FullFour.checkBlock cachedScore 0 1 1 2 432 27 = true := by decide +kernel
private theorem p22_17 : FullFour.checkBlock cachedScore 0 1 1 2 459 27 = true := by decide +kernel
private theorem p22_18 : FullFour.checkBlock cachedScore 0 1 1 2 486 27 = true := by decide +kernel
private theorem p22_19 : FullFour.checkBlock cachedScore 0 1 1 2 513 27 = true := by decide +kernel
private theorem p22_20 : FullFour.checkBlock cachedScore 0 1 1 2 540 27 = true := by decide +kernel
private theorem p22_21 : FullFour.checkBlock cachedScore 0 1 1 2 567 27 = true := by decide +kernel
private theorem p22_22 : FullFour.checkBlock cachedScore 0 1 1 2 594 27 = true := by decide +kernel
private theorem p22_23 : FullFour.checkBlock cachedScore 0 1 1 2 621 27 = true := by decide +kernel
private theorem p22_24 : FullFour.checkBlock cachedScore 0 1 1 2 648 27 = true := by decide +kernel
private theorem p22_25 : FullFour.checkBlock cachedScore 0 1 1 2 675 27 = true := by decide +kernel
private theorem p22_26 : FullFour.checkBlock cachedScore 0 1 1 2 702 27 = true := by decide +kernel

private theorem p22 : FullFour.checkPalette cachedScore (admit shape) 22 = true := by
  apply FullFour.palette_of_full _ _ 22
  apply FullFour.coverOrientations cachedScore 0 1 1 2
  intro i
  exact match i with
    | ⟨0,_⟩ => p22_0
    | ⟨1,_⟩ => p22_1
    | ⟨2,_⟩ => p22_2
    | ⟨3,_⟩ => p22_3
    | ⟨4,_⟩ => p22_4
    | ⟨5,_⟩ => p22_5
    | ⟨6,_⟩ => p22_6
    | ⟨7,_⟩ => p22_7
    | ⟨8,_⟩ => p22_8
    | ⟨9,_⟩ => p22_9
    | ⟨10,_⟩ => p22_10
    | ⟨11,_⟩ => p22_11
    | ⟨12,_⟩ => p22_12
    | ⟨13,_⟩ => p22_13
    | ⟨14,_⟩ => p22_14
    | ⟨15,_⟩ => p22_15
    | ⟨16,_⟩ => p22_16
    | ⟨17,_⟩ => p22_17
    | ⟨18,_⟩ => p22_18
    | ⟨19,_⟩ => p22_19
    | ⟨20,_⟩ => p22_20
    | ⟨21,_⟩ => p22_21
    | ⟨22,_⟩ => p22_22
    | ⟨23,_⟩ => p22_23
    | ⟨24,_⟩ => p22_24
    | ⟨25,_⟩ => p22_25
    | ⟨26,_⟩ => p22_26
    | ⟨n+27,h⟩ => by omega

private theorem p23_0 : FullFour.checkBlock cachedScore 0 1 1 3 0 27 = true := by decide +kernel
private theorem p23_1 : FullFour.checkBlock cachedScore 0 1 1 3 27 27 = true := by decide +kernel
private theorem p23_2 : FullFour.checkBlock cachedScore 0 1 1 3 54 27 = true := by decide +kernel
private theorem p23_3 : FullFour.checkBlock cachedScore 0 1 1 3 81 27 = true := by decide +kernel
private theorem p23_4 : FullFour.checkBlock cachedScore 0 1 1 3 108 27 = true := by decide +kernel
private theorem p23_5 : FullFour.checkBlock cachedScore 0 1 1 3 135 27 = true := by decide +kernel
private theorem p23_6 : FullFour.checkBlock cachedScore 0 1 1 3 162 27 = true := by decide +kernel
private theorem p23_7 : FullFour.checkBlock cachedScore 0 1 1 3 189 27 = true := by decide +kernel
private theorem p23_8 : FullFour.checkBlock cachedScore 0 1 1 3 216 27 = true := by decide +kernel
private theorem p23_9 : FullFour.checkBlock cachedScore 0 1 1 3 243 27 = true := by decide +kernel
private theorem p23_10 : FullFour.checkBlock cachedScore 0 1 1 3 270 27 = true := by decide +kernel
private theorem p23_11 : FullFour.checkBlock cachedScore 0 1 1 3 297 27 = true := by decide +kernel
private theorem p23_12 : FullFour.checkBlock cachedScore 0 1 1 3 324 27 = true := by decide +kernel
private theorem p23_13 : FullFour.checkBlock cachedScore 0 1 1 3 351 27 = true := by decide +kernel
private theorem p23_14 : FullFour.checkBlock cachedScore 0 1 1 3 378 27 = true := by decide +kernel
private theorem p23_15 : FullFour.checkBlock cachedScore 0 1 1 3 405 27 = true := by decide +kernel
private theorem p23_16 : FullFour.checkBlock cachedScore 0 1 1 3 432 27 = true := by decide +kernel
private theorem p23_17 : FullFour.checkBlock cachedScore 0 1 1 3 459 27 = true := by decide +kernel
private theorem p23_18 : FullFour.checkBlock cachedScore 0 1 1 3 486 27 = true := by decide +kernel
private theorem p23_19 : FullFour.checkBlock cachedScore 0 1 1 3 513 27 = true := by decide +kernel
private theorem p23_20 : FullFour.checkBlock cachedScore 0 1 1 3 540 27 = true := by decide +kernel
private theorem p23_21 : FullFour.checkBlock cachedScore 0 1 1 3 567 27 = true := by decide +kernel
private theorem p23_22 : FullFour.checkBlock cachedScore 0 1 1 3 594 27 = true := by decide +kernel
private theorem p23_23 : FullFour.checkBlock cachedScore 0 1 1 3 621 27 = true := by decide +kernel
private theorem p23_24 : FullFour.checkBlock cachedScore 0 1 1 3 648 27 = true := by decide +kernel
private theorem p23_25 : FullFour.checkBlock cachedScore 0 1 1 3 675 27 = true := by decide +kernel
private theorem p23_26 : FullFour.checkBlock cachedScore 0 1 1 3 702 27 = true := by decide +kernel

private theorem p23 : FullFour.checkPalette cachedScore (admit shape) 23 = true := by
  apply FullFour.palette_of_full _ _ 23
  apply FullFour.coverOrientations cachedScore 0 1 1 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p23_0
    | ⟨1,_⟩ => p23_1
    | ⟨2,_⟩ => p23_2
    | ⟨3,_⟩ => p23_3
    | ⟨4,_⟩ => p23_4
    | ⟨5,_⟩ => p23_5
    | ⟨6,_⟩ => p23_6
    | ⟨7,_⟩ => p23_7
    | ⟨8,_⟩ => p23_8
    | ⟨9,_⟩ => p23_9
    | ⟨10,_⟩ => p23_10
    | ⟨11,_⟩ => p23_11
    | ⟨12,_⟩ => p23_12
    | ⟨13,_⟩ => p23_13
    | ⟨14,_⟩ => p23_14
    | ⟨15,_⟩ => p23_15
    | ⟨16,_⟩ => p23_16
    | ⟨17,_⟩ => p23_17
    | ⟨18,_⟩ => p23_18
    | ⟨19,_⟩ => p23_19
    | ⟨20,_⟩ => p23_20
    | ⟨21,_⟩ => p23_21
    | ⟨22,_⟩ => p23_22
    | ⟨23,_⟩ => p23_23
    | ⟨24,_⟩ => p23_24
    | ⟨25,_⟩ => p23_25
    | ⟨26,_⟩ => p23_26
    | ⟨n+27,h⟩ => by omega

private theorem p24 : FullFour.checkPalette cachedScore (admit shape) 24 = true := by decide +kernel
private theorem p25 : FullFour.checkPalette cachedScore (admit shape) 25 = true := by decide +kernel
private theorem p26_0 : FullFour.checkBlock cachedScore 0 1 2 2 0 27 = true := by decide +kernel
private theorem p26_1 : FullFour.checkBlock cachedScore 0 1 2 2 27 27 = true := by decide +kernel
private theorem p26_2 : FullFour.checkBlock cachedScore 0 1 2 2 54 27 = true := by decide +kernel
private theorem p26_3 : FullFour.checkBlock cachedScore 0 1 2 2 81 27 = true := by decide +kernel
private theorem p26_4 : FullFour.checkBlock cachedScore 0 1 2 2 108 27 = true := by decide +kernel
private theorem p26_5 : FullFour.checkBlock cachedScore 0 1 2 2 135 27 = true := by decide +kernel
private theorem p26_6 : FullFour.checkBlock cachedScore 0 1 2 2 162 27 = true := by decide +kernel
private theorem p26_7 : FullFour.checkBlock cachedScore 0 1 2 2 189 27 = true := by decide +kernel
private theorem p26_8 : FullFour.checkBlock cachedScore 0 1 2 2 216 27 = true := by decide +kernel
private theorem p26_9 : FullFour.checkBlock cachedScore 0 1 2 2 243 27 = true := by decide +kernel
private theorem p26_10 : FullFour.checkBlock cachedScore 0 1 2 2 270 27 = true := by decide +kernel
private theorem p26_11 : FullFour.checkBlock cachedScore 0 1 2 2 297 27 = true := by decide +kernel
private theorem p26_12 : FullFour.checkBlock cachedScore 0 1 2 2 324 27 = true := by decide +kernel
private theorem p26_13 : FullFour.checkBlock cachedScore 0 1 2 2 351 27 = true := by decide +kernel
private theorem p26_14 : FullFour.checkBlock cachedScore 0 1 2 2 378 27 = true := by decide +kernel
private theorem p26_15 : FullFour.checkBlock cachedScore 0 1 2 2 405 27 = true := by decide +kernel
private theorem p26_16 : FullFour.checkBlock cachedScore 0 1 2 2 432 27 = true := by decide +kernel
private theorem p26_17 : FullFour.checkBlock cachedScore 0 1 2 2 459 27 = true := by decide +kernel
private theorem p26_18 : FullFour.checkBlock cachedScore 0 1 2 2 486 27 = true := by decide +kernel
private theorem p26_19 : FullFour.checkBlock cachedScore 0 1 2 2 513 27 = true := by decide +kernel
private theorem p26_20 : FullFour.checkBlock cachedScore 0 1 2 2 540 27 = true := by decide +kernel
private theorem p26_21 : FullFour.checkBlock cachedScore 0 1 2 2 567 27 = true := by decide +kernel
private theorem p26_22 : FullFour.checkBlock cachedScore 0 1 2 2 594 27 = true := by decide +kernel
private theorem p26_23 : FullFour.checkBlock cachedScore 0 1 2 2 621 27 = true := by decide +kernel
private theorem p26_24 : FullFour.checkBlock cachedScore 0 1 2 2 648 27 = true := by decide +kernel
private theorem p26_25 : FullFour.checkBlock cachedScore 0 1 2 2 675 27 = true := by decide +kernel
private theorem p26_26 : FullFour.checkBlock cachedScore 0 1 2 2 702 27 = true := by decide +kernel

private theorem p26 : FullFour.checkPalette cachedScore (admit shape) 26 = true := by
  apply FullFour.palette_of_full _ _ 26
  apply FullFour.coverOrientations cachedScore 0 1 2 2
  intro i
  exact match i with
    | ⟨0,_⟩ => p26_0
    | ⟨1,_⟩ => p26_1
    | ⟨2,_⟩ => p26_2
    | ⟨3,_⟩ => p26_3
    | ⟨4,_⟩ => p26_4
    | ⟨5,_⟩ => p26_5
    | ⟨6,_⟩ => p26_6
    | ⟨7,_⟩ => p26_7
    | ⟨8,_⟩ => p26_8
    | ⟨9,_⟩ => p26_9
    | ⟨10,_⟩ => p26_10
    | ⟨11,_⟩ => p26_11
    | ⟨12,_⟩ => p26_12
    | ⟨13,_⟩ => p26_13
    | ⟨14,_⟩ => p26_14
    | ⟨15,_⟩ => p26_15
    | ⟨16,_⟩ => p26_16
    | ⟨17,_⟩ => p26_17
    | ⟨18,_⟩ => p26_18
    | ⟨19,_⟩ => p26_19
    | ⟨20,_⟩ => p26_20
    | ⟨21,_⟩ => p26_21
    | ⟨22,_⟩ => p26_22
    | ⟨23,_⟩ => p26_23
    | ⟨24,_⟩ => p26_24
    | ⟨25,_⟩ => p26_25
    | ⟨26,_⟩ => p26_26
    | ⟨n+27,h⟩ => by omega

private theorem p27_0 : FullFour.checkBlock cachedScore 0 1 2 3 0 27 = true := by decide +kernel
private theorem p27_1 : FullFour.checkBlock cachedScore 0 1 2 3 27 27 = true := by decide +kernel
private theorem p27_2 : FullFour.checkBlock cachedScore 0 1 2 3 54 27 = true := by decide +kernel
private theorem p27_3 : FullFour.checkBlock cachedScore 0 1 2 3 81 27 = true := by decide +kernel
private theorem p27_4 : FullFour.checkBlock cachedScore 0 1 2 3 108 27 = true := by decide +kernel
private theorem p27_5 : FullFour.checkBlock cachedScore 0 1 2 3 135 27 = true := by decide +kernel
private theorem p27_6 : FullFour.checkBlock cachedScore 0 1 2 3 162 27 = true := by decide +kernel
private theorem p27_7 : FullFour.checkBlock cachedScore 0 1 2 3 189 27 = true := by decide +kernel
private theorem p27_8 : FullFour.checkBlock cachedScore 0 1 2 3 216 27 = true := by decide +kernel
private theorem p27_9 : FullFour.checkBlock cachedScore 0 1 2 3 243 27 = true := by decide +kernel
private theorem p27_10 : FullFour.checkBlock cachedScore 0 1 2 3 270 27 = true := by decide +kernel
private theorem p27_11 : FullFour.checkBlock cachedScore 0 1 2 3 297 27 = true := by decide +kernel
private theorem p27_12 : FullFour.checkBlock cachedScore 0 1 2 3 324 27 = true := by decide +kernel
private theorem p27_13 : FullFour.checkBlock cachedScore 0 1 2 3 351 27 = true := by decide +kernel
private theorem p27_14 : FullFour.checkBlock cachedScore 0 1 2 3 378 27 = true := by decide +kernel
private theorem p27_15 : FullFour.checkBlock cachedScore 0 1 2 3 405 27 = true := by decide +kernel
private theorem p27_16 : FullFour.checkBlock cachedScore 0 1 2 3 432 27 = true := by decide +kernel
private theorem p27_17 : FullFour.checkBlock cachedScore 0 1 2 3 459 27 = true := by decide +kernel
private theorem p27_18 : FullFour.checkBlock cachedScore 0 1 2 3 486 27 = true := by decide +kernel
private theorem p27_19 : FullFour.checkBlock cachedScore 0 1 2 3 513 27 = true := by decide +kernel
private theorem p27_20 : FullFour.checkBlock cachedScore 0 1 2 3 540 27 = true := by decide +kernel
private theorem p27_21 : FullFour.checkBlock cachedScore 0 1 2 3 567 27 = true := by decide +kernel
private theorem p27_22 : FullFour.checkBlock cachedScore 0 1 2 3 594 27 = true := by decide +kernel
private theorem p27_23 : FullFour.checkBlock cachedScore 0 1 2 3 621 27 = true := by decide +kernel
private theorem p27_24 : FullFour.checkBlock cachedScore 0 1 2 3 648 27 = true := by decide +kernel
private theorem p27_25 : FullFour.checkBlock cachedScore 0 1 2 3 675 27 = true := by decide +kernel
private theorem p27_26 : FullFour.checkBlock cachedScore 0 1 2 3 702 27 = true := by decide +kernel

private theorem p27 : FullFour.checkPalette cachedScore (admit shape) 27 = true := by
  apply FullFour.palette_of_full _ _ 27
  apply FullFour.coverOrientations cachedScore 0 1 2 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p27_0
    | ⟨1,_⟩ => p27_1
    | ⟨2,_⟩ => p27_2
    | ⟨3,_⟩ => p27_3
    | ⟨4,_⟩ => p27_4
    | ⟨5,_⟩ => p27_5
    | ⟨6,_⟩ => p27_6
    | ⟨7,_⟩ => p27_7
    | ⟨8,_⟩ => p27_8
    | ⟨9,_⟩ => p27_9
    | ⟨10,_⟩ => p27_10
    | ⟨11,_⟩ => p27_11
    | ⟨12,_⟩ => p27_12
    | ⟨13,_⟩ => p27_13
    | ⟨14,_⟩ => p27_14
    | ⟨15,_⟩ => p27_15
    | ⟨16,_⟩ => p27_16
    | ⟨17,_⟩ => p27_17
    | ⟨18,_⟩ => p27_18
    | ⟨19,_⟩ => p27_19
    | ⟨20,_⟩ => p27_20
    | ⟨21,_⟩ => p27_21
    | ⟨22,_⟩ => p27_22
    | ⟨23,_⟩ => p27_23
    | ⟨24,_⟩ => p27_24
    | ⟨25,_⟩ => p27_25
    | ⟨26,_⟩ => p27_26
    | ⟨n+27,h⟩ => by omega

private theorem p28 : FullFour.checkPalette cachedScore (admit shape) 28 = true := by decide +kernel
private theorem p29 : FullFour.checkPalette cachedScore (admit shape) 29 = true := by decide +kernel
private theorem p30 : FullFour.checkPalette cachedScore (admit shape) 30 = true := by decide +kernel
private theorem p31_0 : FullFour.checkBlock cachedScore 0 1 3 3 0 27 = true := by decide +kernel
private theorem p31_1 : FullFour.checkBlock cachedScore 0 1 3 3 27 27 = true := by decide +kernel
private theorem p31_2 : FullFour.checkBlock cachedScore 0 1 3 3 54 27 = true := by decide +kernel
private theorem p31_3 : FullFour.checkBlock cachedScore 0 1 3 3 81 27 = true := by decide +kernel
private theorem p31_4 : FullFour.checkBlock cachedScore 0 1 3 3 108 27 = true := by decide +kernel
private theorem p31_5 : FullFour.checkBlock cachedScore 0 1 3 3 135 27 = true := by decide +kernel
private theorem p31_6 : FullFour.checkBlock cachedScore 0 1 3 3 162 27 = true := by decide +kernel
private theorem p31_7 : FullFour.checkBlock cachedScore 0 1 3 3 189 27 = true := by decide +kernel
private theorem p31_8 : FullFour.checkBlock cachedScore 0 1 3 3 216 27 = true := by decide +kernel
private theorem p31_9 : FullFour.checkBlock cachedScore 0 1 3 3 243 27 = true := by decide +kernel
private theorem p31_10 : FullFour.checkBlock cachedScore 0 1 3 3 270 27 = true := by decide +kernel
private theorem p31_11 : FullFour.checkBlock cachedScore 0 1 3 3 297 27 = true := by decide +kernel
private theorem p31_12 : FullFour.checkBlock cachedScore 0 1 3 3 324 27 = true := by decide +kernel
private theorem p31_13 : FullFour.checkBlock cachedScore 0 1 3 3 351 27 = true := by decide +kernel
private theorem p31_14 : FullFour.checkBlock cachedScore 0 1 3 3 378 27 = true := by decide +kernel
private theorem p31_15 : FullFour.checkBlock cachedScore 0 1 3 3 405 27 = true := by decide +kernel
private theorem p31_16 : FullFour.checkBlock cachedScore 0 1 3 3 432 27 = true := by decide +kernel
private theorem p31_17 : FullFour.checkBlock cachedScore 0 1 3 3 459 27 = true := by decide +kernel
private theorem p31_18 : FullFour.checkBlock cachedScore 0 1 3 3 486 27 = true := by decide +kernel
private theorem p31_19 : FullFour.checkBlock cachedScore 0 1 3 3 513 27 = true := by decide +kernel
private theorem p31_20 : FullFour.checkBlock cachedScore 0 1 3 3 540 27 = true := by decide +kernel
private theorem p31_21 : FullFour.checkBlock cachedScore 0 1 3 3 567 27 = true := by decide +kernel
private theorem p31_22 : FullFour.checkBlock cachedScore 0 1 3 3 594 27 = true := by decide +kernel
private theorem p31_23 : FullFour.checkBlock cachedScore 0 1 3 3 621 27 = true := by decide +kernel
private theorem p31_24 : FullFour.checkBlock cachedScore 0 1 3 3 648 27 = true := by decide +kernel
private theorem p31_25 : FullFour.checkBlock cachedScore 0 1 3 3 675 27 = true := by decide +kernel
private theorem p31_26 : FullFour.checkBlock cachedScore 0 1 3 3 702 27 = true := by decide +kernel

private theorem p31 : FullFour.checkPalette cachedScore (admit shape) 31 = true := by
  apply FullFour.palette_of_full _ _ 31
  apply FullFour.coverOrientations cachedScore 0 1 3 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p31_0
    | ⟨1,_⟩ => p31_1
    | ⟨2,_⟩ => p31_2
    | ⟨3,_⟩ => p31_3
    | ⟨4,_⟩ => p31_4
    | ⟨5,_⟩ => p31_5
    | ⟨6,_⟩ => p31_6
    | ⟨7,_⟩ => p31_7
    | ⟨8,_⟩ => p31_8
    | ⟨9,_⟩ => p31_9
    | ⟨10,_⟩ => p31_10
    | ⟨11,_⟩ => p31_11
    | ⟨12,_⟩ => p31_12
    | ⟨13,_⟩ => p31_13
    | ⟨14,_⟩ => p31_14
    | ⟨15,_⟩ => p31_15
    | ⟨16,_⟩ => p31_16
    | ⟨17,_⟩ => p31_17
    | ⟨18,_⟩ => p31_18
    | ⟨19,_⟩ => p31_19
    | ⟨20,_⟩ => p31_20
    | ⟨21,_⟩ => p31_21
    | ⟨22,_⟩ => p31_22
    | ⟨23,_⟩ => p31_23
    | ⟨24,_⟩ => p31_24
    | ⟨25,_⟩ => p31_25
    | ⟨26,_⟩ => p31_26
    | ⟨n+27,h⟩ => by omega

private theorem p32 : FullFour.checkPalette cachedScore (admit shape) 32 = true := by decide +kernel
private theorem p33 : FullFour.checkPalette cachedScore (admit shape) 33 = true := by decide +kernel
private theorem p34 : FullFour.checkPalette cachedScore (admit shape) 34 = true := by decide +kernel
private theorem p35 : FullFour.checkPalette cachedScore (admit shape) 35 = true := by decide +kernel
private theorem p36 : FullFour.checkPalette cachedScore (admit shape) 36 = true := by decide +kernel
private theorem p37 : FullFour.checkPalette cachedScore (admit shape) 37 = true := by decide +kernel
private theorem p38 : FullFour.checkPalette cachedScore (admit shape) 38 = true := by decide +kernel
private theorem p39 : FullFour.checkPalette cachedScore (admit shape) 39 = true := by decide +kernel
private theorem p40 : FullFour.checkPalette cachedScore (admit shape) 40 = true := by decide +kernel
private theorem p41 : FullFour.checkPalette cachedScore (admit shape) 41 = true := by decide +kernel
private theorem p42_0 : FullFour.checkBlock cachedScore 0 2 2 2 0 27 = true := by decide +kernel
private theorem p42_1 : FullFour.checkBlock cachedScore 0 2 2 2 27 27 = true := by decide +kernel
private theorem p42_2 : FullFour.checkBlock cachedScore 0 2 2 2 54 27 = true := by decide +kernel
private theorem p42_3 : FullFour.checkBlock cachedScore 0 2 2 2 81 27 = true := by decide +kernel
private theorem p42_4 : FullFour.checkBlock cachedScore 0 2 2 2 108 27 = true := by decide +kernel
private theorem p42_5 : FullFour.checkBlock cachedScore 0 2 2 2 135 27 = true := by decide +kernel
private theorem p42_6 : FullFour.checkBlock cachedScore 0 2 2 2 162 27 = true := by decide +kernel
private theorem p42_7 : FullFour.checkBlock cachedScore 0 2 2 2 189 27 = true := by decide +kernel
private theorem p42_8 : FullFour.checkBlock cachedScore 0 2 2 2 216 27 = true := by decide +kernel
private theorem p42_9 : FullFour.checkBlock cachedScore 0 2 2 2 243 27 = true := by decide +kernel
private theorem p42_10 : FullFour.checkBlock cachedScore 0 2 2 2 270 27 = true := by decide +kernel
private theorem p42_11 : FullFour.checkBlock cachedScore 0 2 2 2 297 27 = true := by decide +kernel
private theorem p42_12 : FullFour.checkBlock cachedScore 0 2 2 2 324 27 = true := by decide +kernel
private theorem p42_13 : FullFour.checkBlock cachedScore 0 2 2 2 351 27 = true := by decide +kernel
private theorem p42_14 : FullFour.checkBlock cachedScore 0 2 2 2 378 27 = true := by decide +kernel
private theorem p42_15 : FullFour.checkBlock cachedScore 0 2 2 2 405 27 = true := by decide +kernel
private theorem p42_16 : FullFour.checkBlock cachedScore 0 2 2 2 432 27 = true := by decide +kernel
private theorem p42_17 : FullFour.checkBlock cachedScore 0 2 2 2 459 27 = true := by decide +kernel
private theorem p42_18 : FullFour.checkBlock cachedScore 0 2 2 2 486 27 = true := by decide +kernel
private theorem p42_19 : FullFour.checkBlock cachedScore 0 2 2 2 513 27 = true := by decide +kernel
private theorem p42_20 : FullFour.checkBlock cachedScore 0 2 2 2 540 27 = true := by decide +kernel
private theorem p42_21 : FullFour.checkBlock cachedScore 0 2 2 2 567 27 = true := by decide +kernel
private theorem p42_22 : FullFour.checkBlock cachedScore 0 2 2 2 594 27 = true := by decide +kernel
private theorem p42_23 : FullFour.checkBlock cachedScore 0 2 2 2 621 27 = true := by decide +kernel
private theorem p42_24 : FullFour.checkBlock cachedScore 0 2 2 2 648 27 = true := by decide +kernel
private theorem p42_25 : FullFour.checkBlock cachedScore 0 2 2 2 675 27 = true := by decide +kernel
private theorem p42_26 : FullFour.checkBlock cachedScore 0 2 2 2 702 27 = true := by decide +kernel

private theorem p42 : FullFour.checkPalette cachedScore (admit shape) 42 = true := by
  apply FullFour.palette_of_full _ _ 42
  apply FullFour.coverOrientations cachedScore 0 2 2 2
  intro i
  exact match i with
    | ⟨0,_⟩ => p42_0
    | ⟨1,_⟩ => p42_1
    | ⟨2,_⟩ => p42_2
    | ⟨3,_⟩ => p42_3
    | ⟨4,_⟩ => p42_4
    | ⟨5,_⟩ => p42_5
    | ⟨6,_⟩ => p42_6
    | ⟨7,_⟩ => p42_7
    | ⟨8,_⟩ => p42_8
    | ⟨9,_⟩ => p42_9
    | ⟨10,_⟩ => p42_10
    | ⟨11,_⟩ => p42_11
    | ⟨12,_⟩ => p42_12
    | ⟨13,_⟩ => p42_13
    | ⟨14,_⟩ => p42_14
    | ⟨15,_⟩ => p42_15
    | ⟨16,_⟩ => p42_16
    | ⟨17,_⟩ => p42_17
    | ⟨18,_⟩ => p42_18
    | ⟨19,_⟩ => p42_19
    | ⟨20,_⟩ => p42_20
    | ⟨21,_⟩ => p42_21
    | ⟨22,_⟩ => p42_22
    | ⟨23,_⟩ => p42_23
    | ⟨24,_⟩ => p42_24
    | ⟨25,_⟩ => p42_25
    | ⟨26,_⟩ => p42_26
    | ⟨n+27,h⟩ => by omega

private theorem p43_0 : FullFour.checkBlock cachedScore 0 2 2 3 0 27 = true := by decide +kernel
private theorem p43_1 : FullFour.checkBlock cachedScore 0 2 2 3 27 27 = true := by decide +kernel
private theorem p43_2 : FullFour.checkBlock cachedScore 0 2 2 3 54 27 = true := by decide +kernel
private theorem p43_3 : FullFour.checkBlock cachedScore 0 2 2 3 81 27 = true := by decide +kernel
private theorem p43_4 : FullFour.checkBlock cachedScore 0 2 2 3 108 27 = true := by decide +kernel
private theorem p43_5 : FullFour.checkBlock cachedScore 0 2 2 3 135 27 = true := by decide +kernel
private theorem p43_6 : FullFour.checkBlock cachedScore 0 2 2 3 162 27 = true := by decide +kernel
private theorem p43_7 : FullFour.checkBlock cachedScore 0 2 2 3 189 27 = true := by decide +kernel
private theorem p43_8 : FullFour.checkBlock cachedScore 0 2 2 3 216 27 = true := by decide +kernel
private theorem p43_9 : FullFour.checkBlock cachedScore 0 2 2 3 243 27 = true := by decide +kernel
private theorem p43_10 : FullFour.checkBlock cachedScore 0 2 2 3 270 27 = true := by decide +kernel
private theorem p43_11 : FullFour.checkBlock cachedScore 0 2 2 3 297 27 = true := by decide +kernel
private theorem p43_12 : FullFour.checkBlock cachedScore 0 2 2 3 324 27 = true := by decide +kernel
private theorem p43_13 : FullFour.checkBlock cachedScore 0 2 2 3 351 27 = true := by decide +kernel
private theorem p43_14 : FullFour.checkBlock cachedScore 0 2 2 3 378 27 = true := by decide +kernel
private theorem p43_15 : FullFour.checkBlock cachedScore 0 2 2 3 405 27 = true := by decide +kernel
private theorem p43_16 : FullFour.checkBlock cachedScore 0 2 2 3 432 27 = true := by decide +kernel
private theorem p43_17 : FullFour.checkBlock cachedScore 0 2 2 3 459 27 = true := by decide +kernel
private theorem p43_18 : FullFour.checkBlock cachedScore 0 2 2 3 486 27 = true := by decide +kernel
private theorem p43_19 : FullFour.checkBlock cachedScore 0 2 2 3 513 27 = true := by decide +kernel
private theorem p43_20 : FullFour.checkBlock cachedScore 0 2 2 3 540 27 = true := by decide +kernel
private theorem p43_21 : FullFour.checkBlock cachedScore 0 2 2 3 567 27 = true := by decide +kernel
private theorem p43_22 : FullFour.checkBlock cachedScore 0 2 2 3 594 27 = true := by decide +kernel
private theorem p43_23 : FullFour.checkBlock cachedScore 0 2 2 3 621 27 = true := by decide +kernel
private theorem p43_24 : FullFour.checkBlock cachedScore 0 2 2 3 648 27 = true := by decide +kernel
private theorem p43_25 : FullFour.checkBlock cachedScore 0 2 2 3 675 27 = true := by decide +kernel
private theorem p43_26 : FullFour.checkBlock cachedScore 0 2 2 3 702 27 = true := by decide +kernel

private theorem p43 : FullFour.checkPalette cachedScore (admit shape) 43 = true := by
  apply FullFour.palette_of_full _ _ 43
  apply FullFour.coverOrientations cachedScore 0 2 2 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p43_0
    | ⟨1,_⟩ => p43_1
    | ⟨2,_⟩ => p43_2
    | ⟨3,_⟩ => p43_3
    | ⟨4,_⟩ => p43_4
    | ⟨5,_⟩ => p43_5
    | ⟨6,_⟩ => p43_6
    | ⟨7,_⟩ => p43_7
    | ⟨8,_⟩ => p43_8
    | ⟨9,_⟩ => p43_9
    | ⟨10,_⟩ => p43_10
    | ⟨11,_⟩ => p43_11
    | ⟨12,_⟩ => p43_12
    | ⟨13,_⟩ => p43_13
    | ⟨14,_⟩ => p43_14
    | ⟨15,_⟩ => p43_15
    | ⟨16,_⟩ => p43_16
    | ⟨17,_⟩ => p43_17
    | ⟨18,_⟩ => p43_18
    | ⟨19,_⟩ => p43_19
    | ⟨20,_⟩ => p43_20
    | ⟨21,_⟩ => p43_21
    | ⟨22,_⟩ => p43_22
    | ⟨23,_⟩ => p43_23
    | ⟨24,_⟩ => p43_24
    | ⟨25,_⟩ => p43_25
    | ⟨26,_⟩ => p43_26
    | ⟨n+27,h⟩ => by omega

private theorem p44 : FullFour.checkPalette cachedScore (admit shape) 44 = true := by decide +kernel
private theorem p45 : FullFour.checkPalette cachedScore (admit shape) 45 = true := by decide +kernel
private theorem p46 : FullFour.checkPalette cachedScore (admit shape) 46 = true := by decide +kernel
private theorem p47_0 : FullFour.checkBlock cachedScore 0 2 3 3 0 27 = true := by decide +kernel
private theorem p47_1 : FullFour.checkBlock cachedScore 0 2 3 3 27 27 = true := by decide +kernel
private theorem p47_2 : FullFour.checkBlock cachedScore 0 2 3 3 54 27 = true := by decide +kernel
private theorem p47_3 : FullFour.checkBlock cachedScore 0 2 3 3 81 27 = true := by decide +kernel
private theorem p47_4 : FullFour.checkBlock cachedScore 0 2 3 3 108 27 = true := by decide +kernel
private theorem p47_5 : FullFour.checkBlock cachedScore 0 2 3 3 135 27 = true := by decide +kernel
private theorem p47_6 : FullFour.checkBlock cachedScore 0 2 3 3 162 27 = true := by decide +kernel
private theorem p47_7 : FullFour.checkBlock cachedScore 0 2 3 3 189 27 = true := by decide +kernel
private theorem p47_8 : FullFour.checkBlock cachedScore 0 2 3 3 216 27 = true := by decide +kernel
private theorem p47_9 : FullFour.checkBlock cachedScore 0 2 3 3 243 27 = true := by decide +kernel
private theorem p47_10 : FullFour.checkBlock cachedScore 0 2 3 3 270 27 = true := by decide +kernel
private theorem p47_11 : FullFour.checkBlock cachedScore 0 2 3 3 297 27 = true := by decide +kernel
private theorem p47_12 : FullFour.checkBlock cachedScore 0 2 3 3 324 27 = true := by decide +kernel
private theorem p47_13 : FullFour.checkBlock cachedScore 0 2 3 3 351 27 = true := by decide +kernel
private theorem p47_14 : FullFour.checkBlock cachedScore 0 2 3 3 378 27 = true := by decide +kernel
private theorem p47_15 : FullFour.checkBlock cachedScore 0 2 3 3 405 27 = true := by decide +kernel
private theorem p47_16 : FullFour.checkBlock cachedScore 0 2 3 3 432 27 = true := by decide +kernel
private theorem p47_17 : FullFour.checkBlock cachedScore 0 2 3 3 459 27 = true := by decide +kernel
private theorem p47_18 : FullFour.checkBlock cachedScore 0 2 3 3 486 27 = true := by decide +kernel
private theorem p47_19 : FullFour.checkBlock cachedScore 0 2 3 3 513 27 = true := by decide +kernel
private theorem p47_20 : FullFour.checkBlock cachedScore 0 2 3 3 540 27 = true := by decide +kernel
private theorem p47_21 : FullFour.checkBlock cachedScore 0 2 3 3 567 27 = true := by decide +kernel
private theorem p47_22 : FullFour.checkBlock cachedScore 0 2 3 3 594 27 = true := by decide +kernel
private theorem p47_23 : FullFour.checkBlock cachedScore 0 2 3 3 621 27 = true := by decide +kernel
private theorem p47_24 : FullFour.checkBlock cachedScore 0 2 3 3 648 27 = true := by decide +kernel
private theorem p47_25 : FullFour.checkBlock cachedScore 0 2 3 3 675 27 = true := by decide +kernel
private theorem p47_26 : FullFour.checkBlock cachedScore 0 2 3 3 702 27 = true := by decide +kernel

private theorem p47 : FullFour.checkPalette cachedScore (admit shape) 47 = true := by
  apply FullFour.palette_of_full _ _ 47
  apply FullFour.coverOrientations cachedScore 0 2 3 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p47_0
    | ⟨1,_⟩ => p47_1
    | ⟨2,_⟩ => p47_2
    | ⟨3,_⟩ => p47_3
    | ⟨4,_⟩ => p47_4
    | ⟨5,_⟩ => p47_5
    | ⟨6,_⟩ => p47_6
    | ⟨7,_⟩ => p47_7
    | ⟨8,_⟩ => p47_8
    | ⟨9,_⟩ => p47_9
    | ⟨10,_⟩ => p47_10
    | ⟨11,_⟩ => p47_11
    | ⟨12,_⟩ => p47_12
    | ⟨13,_⟩ => p47_13
    | ⟨14,_⟩ => p47_14
    | ⟨15,_⟩ => p47_15
    | ⟨16,_⟩ => p47_16
    | ⟨17,_⟩ => p47_17
    | ⟨18,_⟩ => p47_18
    | ⟨19,_⟩ => p47_19
    | ⟨20,_⟩ => p47_20
    | ⟨21,_⟩ => p47_21
    | ⟨22,_⟩ => p47_22
    | ⟨23,_⟩ => p47_23
    | ⟨24,_⟩ => p47_24
    | ⟨25,_⟩ => p47_25
    | ⟨26,_⟩ => p47_26
    | ⟨n+27,h⟩ => by omega

private theorem p48 : FullFour.checkPalette cachedScore (admit shape) 48 = true := by decide +kernel
private theorem p49 : FullFour.checkPalette cachedScore (admit shape) 49 = true := by decide +kernel
private theorem p50 : FullFour.checkPalette cachedScore (admit shape) 50 = true := by decide +kernel
private theorem p51 : FullFour.checkPalette cachedScore (admit shape) 51 = true := by decide +kernel
private theorem p52 : FullFour.checkPalette cachedScore (admit shape) 52 = true := by decide +kernel
private theorem p53 : FullFour.checkPalette cachedScore (admit shape) 53 = true := by decide +kernel
private theorem p54 : FullFour.checkPalette cachedScore (admit shape) 54 = true := by decide +kernel
private theorem p55 : FullFour.checkPalette cachedScore (admit shape) 55 = true := by decide +kernel
private theorem p56 : FullFour.checkPalette cachedScore (admit shape) 56 = true := by decide +kernel
private theorem p57 : FullFour.checkPalette cachedScore (admit shape) 57 = true := by decide +kernel
private theorem p58 : FullFour.checkPalette cachedScore (admit shape) 58 = true := by decide +kernel
private theorem p59 : FullFour.checkPalette cachedScore (admit shape) 59 = true := by decide +kernel
private theorem p60 : FullFour.checkPalette cachedScore (admit shape) 60 = true := by decide +kernel
private theorem p61 : FullFour.checkPalette cachedScore (admit shape) 61 = true := by decide +kernel
private theorem p62 : FullFour.checkPalette cachedScore (admit shape) 62 = true := by decide +kernel
private theorem p63_0 : FullFour.checkBlock cachedScore 0 3 3 3 0 27 = true := by decide +kernel
private theorem p63_1 : FullFour.checkBlock cachedScore 0 3 3 3 27 27 = true := by decide +kernel
private theorem p63_2 : FullFour.checkBlock cachedScore 0 3 3 3 54 27 = true := by decide +kernel
private theorem p63_3 : FullFour.checkBlock cachedScore 0 3 3 3 81 27 = true := by decide +kernel
private theorem p63_4 : FullFour.checkBlock cachedScore 0 3 3 3 108 27 = true := by decide +kernel
private theorem p63_5 : FullFour.checkBlock cachedScore 0 3 3 3 135 27 = true := by decide +kernel
private theorem p63_6 : FullFour.checkBlock cachedScore 0 3 3 3 162 27 = true := by decide +kernel
private theorem p63_7 : FullFour.checkBlock cachedScore 0 3 3 3 189 27 = true := by decide +kernel
private theorem p63_8 : FullFour.checkBlock cachedScore 0 3 3 3 216 27 = true := by decide +kernel
private theorem p63_9 : FullFour.checkBlock cachedScore 0 3 3 3 243 27 = true := by decide +kernel
private theorem p63_10 : FullFour.checkBlock cachedScore 0 3 3 3 270 27 = true := by decide +kernel
private theorem p63_11 : FullFour.checkBlock cachedScore 0 3 3 3 297 27 = true := by decide +kernel
private theorem p63_12 : FullFour.checkBlock cachedScore 0 3 3 3 324 27 = true := by decide +kernel
private theorem p63_13 : FullFour.checkBlock cachedScore 0 3 3 3 351 27 = true := by decide +kernel
private theorem p63_14 : FullFour.checkBlock cachedScore 0 3 3 3 378 27 = true := by decide +kernel
private theorem p63_15 : FullFour.checkBlock cachedScore 0 3 3 3 405 27 = true := by decide +kernel
private theorem p63_16 : FullFour.checkBlock cachedScore 0 3 3 3 432 27 = true := by decide +kernel
private theorem p63_17 : FullFour.checkBlock cachedScore 0 3 3 3 459 27 = true := by decide +kernel
private theorem p63_18 : FullFour.checkBlock cachedScore 0 3 3 3 486 27 = true := by decide +kernel
private theorem p63_19 : FullFour.checkBlock cachedScore 0 3 3 3 513 27 = true := by decide +kernel
private theorem p63_20 : FullFour.checkBlock cachedScore 0 3 3 3 540 27 = true := by decide +kernel
private theorem p63_21 : FullFour.checkBlock cachedScore 0 3 3 3 567 27 = true := by decide +kernel
private theorem p63_22 : FullFour.checkBlock cachedScore 0 3 3 3 594 27 = true := by decide +kernel
private theorem p63_23 : FullFour.checkBlock cachedScore 0 3 3 3 621 27 = true := by decide +kernel
private theorem p63_24 : FullFour.checkBlock cachedScore 0 3 3 3 648 27 = true := by decide +kernel
private theorem p63_25 : FullFour.checkBlock cachedScore 0 3 3 3 675 27 = true := by decide +kernel
private theorem p63_26 : FullFour.checkBlock cachedScore 0 3 3 3 702 27 = true := by decide +kernel

private theorem p63 : FullFour.checkPalette cachedScore (admit shape) 63 = true := by
  apply FullFour.palette_of_full _ _ 63
  apply FullFour.coverOrientations cachedScore 0 3 3 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p63_0
    | ⟨1,_⟩ => p63_1
    | ⟨2,_⟩ => p63_2
    | ⟨3,_⟩ => p63_3
    | ⟨4,_⟩ => p63_4
    | ⟨5,_⟩ => p63_5
    | ⟨6,_⟩ => p63_6
    | ⟨7,_⟩ => p63_7
    | ⟨8,_⟩ => p63_8
    | ⟨9,_⟩ => p63_9
    | ⟨10,_⟩ => p63_10
    | ⟨11,_⟩ => p63_11
    | ⟨12,_⟩ => p63_12
    | ⟨13,_⟩ => p63_13
    | ⟨14,_⟩ => p63_14
    | ⟨15,_⟩ => p63_15
    | ⟨16,_⟩ => p63_16
    | ⟨17,_⟩ => p63_17
    | ⟨18,_⟩ => p63_18
    | ⟨19,_⟩ => p63_19
    | ⟨20,_⟩ => p63_20
    | ⟨21,_⟩ => p63_21
    | ⟨22,_⟩ => p63_22
    | ⟨23,_⟩ => p63_23
    | ⟨24,_⟩ => p63_24
    | ⟨25,_⟩ => p63_25
    | ⟨26,_⟩ => p63_26
    | ⟨n+27,h⟩ => by omega

private theorem p64 : FullFour.checkPalette cachedScore (admit shape) 64 = true := by decide +kernel
private theorem p65 : FullFour.checkPalette cachedScore (admit shape) 65 = true := by decide +kernel
private theorem p66 : FullFour.checkPalette cachedScore (admit shape) 66 = true := by decide +kernel
private theorem p67 : FullFour.checkPalette cachedScore (admit shape) 67 = true := by decide +kernel
private theorem p68 : FullFour.checkPalette cachedScore (admit shape) 68 = true := by decide +kernel
private theorem p69 : FullFour.checkPalette cachedScore (admit shape) 69 = true := by decide +kernel
private theorem p70 : FullFour.checkPalette cachedScore (admit shape) 70 = true := by decide +kernel
private theorem p71 : FullFour.checkPalette cachedScore (admit shape) 71 = true := by decide +kernel
private theorem p72 : FullFour.checkPalette cachedScore (admit shape) 72 = true := by decide +kernel
private theorem p73 : FullFour.checkPalette cachedScore (admit shape) 73 = true := by decide +kernel
private theorem p74 : FullFour.checkPalette cachedScore (admit shape) 74 = true := by decide +kernel
private theorem p75 : FullFour.checkPalette cachedScore (admit shape) 75 = true := by decide +kernel
private theorem p76 : FullFour.checkPalette cachedScore (admit shape) 76 = true := by decide +kernel
private theorem p77 : FullFour.checkPalette cachedScore (admit shape) 77 = true := by decide +kernel
private theorem p78 : FullFour.checkPalette cachedScore (admit shape) 78 = true := by decide +kernel
private theorem p79 : FullFour.checkPalette cachedScore (admit shape) 79 = true := by decide +kernel
private theorem p80 : FullFour.checkPalette cachedScore (admit shape) 80 = true := by decide +kernel
private theorem p81 : FullFour.checkPalette cachedScore (admit shape) 81 = true := by decide +kernel
private theorem p82 : FullFour.checkPalette cachedScore (admit shape) 82 = true := by decide +kernel
private theorem p83 : FullFour.checkPalette cachedScore (admit shape) 83 = true := by decide +kernel
private theorem p84 : FullFour.checkPalette cachedScore (admit shape) 84 = true := by decide +kernel
private theorem p85_0 : FullFour.checkBlock cachedScore 1 1 1 1 0 27 = true := by decide +kernel
private theorem p85_1 : FullFour.checkBlock cachedScore 1 1 1 1 27 27 = true := by decide +kernel
private theorem p85_2 : FullFour.checkBlock cachedScore 1 1 1 1 54 27 = true := by decide +kernel
private theorem p85_3 : FullFour.checkBlock cachedScore 1 1 1 1 81 27 = true := by decide +kernel
private theorem p85_4 : FullFour.checkBlock cachedScore 1 1 1 1 108 27 = true := by decide +kernel
private theorem p85_5 : FullFour.checkBlock cachedScore 1 1 1 1 135 27 = true := by decide +kernel
private theorem p85_6 : FullFour.checkBlock cachedScore 1 1 1 1 162 27 = true := by decide +kernel
private theorem p85_7 : FullFour.checkBlock cachedScore 1 1 1 1 189 27 = true := by decide +kernel
private theorem p85_8 : FullFour.checkBlock cachedScore 1 1 1 1 216 27 = true := by decide +kernel
private theorem p85_9 : FullFour.checkBlock cachedScore 1 1 1 1 243 27 = true := by decide +kernel
private theorem p85_10 : FullFour.checkBlock cachedScore 1 1 1 1 270 27 = true := by decide +kernel
private theorem p85_11 : FullFour.checkBlock cachedScore 1 1 1 1 297 27 = true := by decide +kernel
private theorem p85_12 : FullFour.checkBlock cachedScore 1 1 1 1 324 27 = true := by decide +kernel
private theorem p85_13 : FullFour.checkBlock cachedScore 1 1 1 1 351 27 = true := by decide +kernel
private theorem p85_14 : FullFour.checkBlock cachedScore 1 1 1 1 378 27 = true := by decide +kernel
private theorem p85_15 : FullFour.checkBlock cachedScore 1 1 1 1 405 27 = true := by decide +kernel
private theorem p85_16 : FullFour.checkBlock cachedScore 1 1 1 1 432 27 = true := by decide +kernel
private theorem p85_17 : FullFour.checkBlock cachedScore 1 1 1 1 459 27 = true := by decide +kernel
private theorem p85_18 : FullFour.checkBlock cachedScore 1 1 1 1 486 27 = true := by decide +kernel
private theorem p85_19 : FullFour.checkBlock cachedScore 1 1 1 1 513 27 = true := by decide +kernel
private theorem p85_20 : FullFour.checkBlock cachedScore 1 1 1 1 540 27 = true := by decide +kernel
private theorem p85_21 : FullFour.checkBlock cachedScore 1 1 1 1 567 27 = true := by decide +kernel
private theorem p85_22 : FullFour.checkBlock cachedScore 1 1 1 1 594 27 = true := by decide +kernel
private theorem p85_23 : FullFour.checkBlock cachedScore 1 1 1 1 621 27 = true := by decide +kernel
private theorem p85_24 : FullFour.checkBlock cachedScore 1 1 1 1 648 27 = true := by decide +kernel
private theorem p85_25 : FullFour.checkBlock cachedScore 1 1 1 1 675 27 = true := by decide +kernel
private theorem p85_26 : FullFour.checkBlock cachedScore 1 1 1 1 702 27 = true := by decide +kernel

private theorem p85 : FullFour.checkPalette cachedScore (admit shape) 85 = true := by
  apply FullFour.palette_of_full _ _ 85
  apply FullFour.coverOrientations cachedScore 1 1 1 1
  intro i
  exact match i with
    | ⟨0,_⟩ => p85_0
    | ⟨1,_⟩ => p85_1
    | ⟨2,_⟩ => p85_2
    | ⟨3,_⟩ => p85_3
    | ⟨4,_⟩ => p85_4
    | ⟨5,_⟩ => p85_5
    | ⟨6,_⟩ => p85_6
    | ⟨7,_⟩ => p85_7
    | ⟨8,_⟩ => p85_8
    | ⟨9,_⟩ => p85_9
    | ⟨10,_⟩ => p85_10
    | ⟨11,_⟩ => p85_11
    | ⟨12,_⟩ => p85_12
    | ⟨13,_⟩ => p85_13
    | ⟨14,_⟩ => p85_14
    | ⟨15,_⟩ => p85_15
    | ⟨16,_⟩ => p85_16
    | ⟨17,_⟩ => p85_17
    | ⟨18,_⟩ => p85_18
    | ⟨19,_⟩ => p85_19
    | ⟨20,_⟩ => p85_20
    | ⟨21,_⟩ => p85_21
    | ⟨22,_⟩ => p85_22
    | ⟨23,_⟩ => p85_23
    | ⟨24,_⟩ => p85_24
    | ⟨25,_⟩ => p85_25
    | ⟨26,_⟩ => p85_26
    | ⟨n+27,h⟩ => by omega

private theorem p86_0 : FullFour.checkBlock cachedScore 1 1 1 2 0 27 = true := by decide +kernel
private theorem p86_1 : FullFour.checkBlock cachedScore 1 1 1 2 27 27 = true := by decide +kernel
private theorem p86_2 : FullFour.checkBlock cachedScore 1 1 1 2 54 27 = true := by decide +kernel
private theorem p86_3 : FullFour.checkBlock cachedScore 1 1 1 2 81 27 = true := by decide +kernel
private theorem p86_4 : FullFour.checkBlock cachedScore 1 1 1 2 108 27 = true := by decide +kernel
private theorem p86_5 : FullFour.checkBlock cachedScore 1 1 1 2 135 27 = true := by decide +kernel
private theorem p86_6 : FullFour.checkBlock cachedScore 1 1 1 2 162 27 = true := by decide +kernel
private theorem p86_7 : FullFour.checkBlock cachedScore 1 1 1 2 189 27 = true := by decide +kernel
private theorem p86_8 : FullFour.checkBlock cachedScore 1 1 1 2 216 27 = true := by decide +kernel
private theorem p86_9 : FullFour.checkBlock cachedScore 1 1 1 2 243 27 = true := by decide +kernel
private theorem p86_10 : FullFour.checkBlock cachedScore 1 1 1 2 270 27 = true := by decide +kernel
private theorem p86_11 : FullFour.checkBlock cachedScore 1 1 1 2 297 27 = true := by decide +kernel
private theorem p86_12 : FullFour.checkBlock cachedScore 1 1 1 2 324 27 = true := by decide +kernel
private theorem p86_13 : FullFour.checkBlock cachedScore 1 1 1 2 351 27 = true := by decide +kernel
private theorem p86_14 : FullFour.checkBlock cachedScore 1 1 1 2 378 27 = true := by decide +kernel
private theorem p86_15 : FullFour.checkBlock cachedScore 1 1 1 2 405 27 = true := by decide +kernel
private theorem p86_16 : FullFour.checkBlock cachedScore 1 1 1 2 432 27 = true := by decide +kernel
private theorem p86_17 : FullFour.checkBlock cachedScore 1 1 1 2 459 27 = true := by decide +kernel
private theorem p86_18 : FullFour.checkBlock cachedScore 1 1 1 2 486 27 = true := by decide +kernel
private theorem p86_19 : FullFour.checkBlock cachedScore 1 1 1 2 513 27 = true := by decide +kernel
private theorem p86_20 : FullFour.checkBlock cachedScore 1 1 1 2 540 27 = true := by decide +kernel
private theorem p86_21 : FullFour.checkBlock cachedScore 1 1 1 2 567 27 = true := by decide +kernel
private theorem p86_22 : FullFour.checkBlock cachedScore 1 1 1 2 594 27 = true := by decide +kernel
private theorem p86_23 : FullFour.checkBlock cachedScore 1 1 1 2 621 27 = true := by decide +kernel
private theorem p86_24 : FullFour.checkBlock cachedScore 1 1 1 2 648 27 = true := by decide +kernel
private theorem p86_25 : FullFour.checkBlock cachedScore 1 1 1 2 675 27 = true := by decide +kernel
private theorem p86_26 : FullFour.checkBlock cachedScore 1 1 1 2 702 27 = true := by decide +kernel

private theorem p86 : FullFour.checkPalette cachedScore (admit shape) 86 = true := by
  apply FullFour.palette_of_full _ _ 86
  apply FullFour.coverOrientations cachedScore 1 1 1 2
  intro i
  exact match i with
    | ⟨0,_⟩ => p86_0
    | ⟨1,_⟩ => p86_1
    | ⟨2,_⟩ => p86_2
    | ⟨3,_⟩ => p86_3
    | ⟨4,_⟩ => p86_4
    | ⟨5,_⟩ => p86_5
    | ⟨6,_⟩ => p86_6
    | ⟨7,_⟩ => p86_7
    | ⟨8,_⟩ => p86_8
    | ⟨9,_⟩ => p86_9
    | ⟨10,_⟩ => p86_10
    | ⟨11,_⟩ => p86_11
    | ⟨12,_⟩ => p86_12
    | ⟨13,_⟩ => p86_13
    | ⟨14,_⟩ => p86_14
    | ⟨15,_⟩ => p86_15
    | ⟨16,_⟩ => p86_16
    | ⟨17,_⟩ => p86_17
    | ⟨18,_⟩ => p86_18
    | ⟨19,_⟩ => p86_19
    | ⟨20,_⟩ => p86_20
    | ⟨21,_⟩ => p86_21
    | ⟨22,_⟩ => p86_22
    | ⟨23,_⟩ => p86_23
    | ⟨24,_⟩ => p86_24
    | ⟨25,_⟩ => p86_25
    | ⟨26,_⟩ => p86_26
    | ⟨n+27,h⟩ => by omega

private theorem p87_0 : FullFour.checkBlock cachedScore 1 1 1 3 0 27 = true := by decide +kernel
private theorem p87_1 : FullFour.checkBlock cachedScore 1 1 1 3 27 27 = true := by decide +kernel
private theorem p87_2 : FullFour.checkBlock cachedScore 1 1 1 3 54 27 = true := by decide +kernel
private theorem p87_3 : FullFour.checkBlock cachedScore 1 1 1 3 81 27 = true := by decide +kernel
private theorem p87_4 : FullFour.checkBlock cachedScore 1 1 1 3 108 27 = true := by decide +kernel
private theorem p87_5 : FullFour.checkBlock cachedScore 1 1 1 3 135 27 = true := by decide +kernel
private theorem p87_6 : FullFour.checkBlock cachedScore 1 1 1 3 162 27 = true := by decide +kernel
private theorem p87_7 : FullFour.checkBlock cachedScore 1 1 1 3 189 27 = true := by decide +kernel
private theorem p87_8 : FullFour.checkBlock cachedScore 1 1 1 3 216 27 = true := by decide +kernel
private theorem p87_9 : FullFour.checkBlock cachedScore 1 1 1 3 243 27 = true := by decide +kernel
private theorem p87_10 : FullFour.checkBlock cachedScore 1 1 1 3 270 27 = true := by decide +kernel
private theorem p87_11 : FullFour.checkBlock cachedScore 1 1 1 3 297 27 = true := by decide +kernel
private theorem p87_12 : FullFour.checkBlock cachedScore 1 1 1 3 324 27 = true := by decide +kernel
private theorem p87_13 : FullFour.checkBlock cachedScore 1 1 1 3 351 27 = true := by decide +kernel
private theorem p87_14 : FullFour.checkBlock cachedScore 1 1 1 3 378 27 = true := by decide +kernel
private theorem p87_15 : FullFour.checkBlock cachedScore 1 1 1 3 405 27 = true := by decide +kernel
private theorem p87_16 : FullFour.checkBlock cachedScore 1 1 1 3 432 27 = true := by decide +kernel
private theorem p87_17 : FullFour.checkBlock cachedScore 1 1 1 3 459 27 = true := by decide +kernel
private theorem p87_18 : FullFour.checkBlock cachedScore 1 1 1 3 486 27 = true := by decide +kernel
private theorem p87_19 : FullFour.checkBlock cachedScore 1 1 1 3 513 27 = true := by decide +kernel
private theorem p87_20 : FullFour.checkBlock cachedScore 1 1 1 3 540 27 = true := by decide +kernel
private theorem p87_21 : FullFour.checkBlock cachedScore 1 1 1 3 567 27 = true := by decide +kernel
private theorem p87_22 : FullFour.checkBlock cachedScore 1 1 1 3 594 27 = true := by decide +kernel
private theorem p87_23 : FullFour.checkBlock cachedScore 1 1 1 3 621 27 = true := by decide +kernel
private theorem p87_24 : FullFour.checkBlock cachedScore 1 1 1 3 648 27 = true := by decide +kernel
private theorem p87_25 : FullFour.checkBlock cachedScore 1 1 1 3 675 27 = true := by decide +kernel
private theorem p87_26 : FullFour.checkBlock cachedScore 1 1 1 3 702 27 = true := by decide +kernel

private theorem p87 : FullFour.checkPalette cachedScore (admit shape) 87 = true := by
  apply FullFour.palette_of_full _ _ 87
  apply FullFour.coverOrientations cachedScore 1 1 1 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p87_0
    | ⟨1,_⟩ => p87_1
    | ⟨2,_⟩ => p87_2
    | ⟨3,_⟩ => p87_3
    | ⟨4,_⟩ => p87_4
    | ⟨5,_⟩ => p87_5
    | ⟨6,_⟩ => p87_6
    | ⟨7,_⟩ => p87_7
    | ⟨8,_⟩ => p87_8
    | ⟨9,_⟩ => p87_9
    | ⟨10,_⟩ => p87_10
    | ⟨11,_⟩ => p87_11
    | ⟨12,_⟩ => p87_12
    | ⟨13,_⟩ => p87_13
    | ⟨14,_⟩ => p87_14
    | ⟨15,_⟩ => p87_15
    | ⟨16,_⟩ => p87_16
    | ⟨17,_⟩ => p87_17
    | ⟨18,_⟩ => p87_18
    | ⟨19,_⟩ => p87_19
    | ⟨20,_⟩ => p87_20
    | ⟨21,_⟩ => p87_21
    | ⟨22,_⟩ => p87_22
    | ⟨23,_⟩ => p87_23
    | ⟨24,_⟩ => p87_24
    | ⟨25,_⟩ => p87_25
    | ⟨26,_⟩ => p87_26
    | ⟨n+27,h⟩ => by omega

private theorem p88 : FullFour.checkPalette cachedScore (admit shape) 88 = true := by decide +kernel
private theorem p89 : FullFour.checkPalette cachedScore (admit shape) 89 = true := by decide +kernel
private theorem p90_0 : FullFour.checkBlock cachedScore 1 1 2 2 0 27 = true := by decide +kernel
private theorem p90_1 : FullFour.checkBlock cachedScore 1 1 2 2 27 27 = true := by decide +kernel
private theorem p90_2 : FullFour.checkBlock cachedScore 1 1 2 2 54 27 = true := by decide +kernel
private theorem p90_3 : FullFour.checkBlock cachedScore 1 1 2 2 81 27 = true := by decide +kernel
private theorem p90_4 : FullFour.checkBlock cachedScore 1 1 2 2 108 27 = true := by decide +kernel
private theorem p90_5 : FullFour.checkBlock cachedScore 1 1 2 2 135 27 = true := by decide +kernel
private theorem p90_6 : FullFour.checkBlock cachedScore 1 1 2 2 162 27 = true := by decide +kernel
private theorem p90_7 : FullFour.checkBlock cachedScore 1 1 2 2 189 27 = true := by decide +kernel
private theorem p90_8 : FullFour.checkBlock cachedScore 1 1 2 2 216 27 = true := by decide +kernel
private theorem p90_9 : FullFour.checkBlock cachedScore 1 1 2 2 243 27 = true := by decide +kernel
private theorem p90_10 : FullFour.checkBlock cachedScore 1 1 2 2 270 27 = true := by decide +kernel
private theorem p90_11 : FullFour.checkBlock cachedScore 1 1 2 2 297 27 = true := by decide +kernel
private theorem p90_12 : FullFour.checkBlock cachedScore 1 1 2 2 324 27 = true := by decide +kernel
private theorem p90_13 : FullFour.checkBlock cachedScore 1 1 2 2 351 27 = true := by decide +kernel
private theorem p90_14 : FullFour.checkBlock cachedScore 1 1 2 2 378 27 = true := by decide +kernel
private theorem p90_15 : FullFour.checkBlock cachedScore 1 1 2 2 405 27 = true := by decide +kernel
private theorem p90_16 : FullFour.checkBlock cachedScore 1 1 2 2 432 27 = true := by decide +kernel
private theorem p90_17 : FullFour.checkBlock cachedScore 1 1 2 2 459 27 = true := by decide +kernel
private theorem p90_18 : FullFour.checkBlock cachedScore 1 1 2 2 486 27 = true := by decide +kernel
private theorem p90_19 : FullFour.checkBlock cachedScore 1 1 2 2 513 27 = true := by decide +kernel
private theorem p90_20 : FullFour.checkBlock cachedScore 1 1 2 2 540 27 = true := by decide +kernel
private theorem p90_21 : FullFour.checkBlock cachedScore 1 1 2 2 567 27 = true := by decide +kernel
private theorem p90_22 : FullFour.checkBlock cachedScore 1 1 2 2 594 27 = true := by decide +kernel
private theorem p90_23 : FullFour.checkBlock cachedScore 1 1 2 2 621 27 = true := by decide +kernel
private theorem p90_24 : FullFour.checkBlock cachedScore 1 1 2 2 648 27 = true := by decide +kernel
private theorem p90_25 : FullFour.checkBlock cachedScore 1 1 2 2 675 27 = true := by decide +kernel
private theorem p90_26 : FullFour.checkBlock cachedScore 1 1 2 2 702 27 = true := by decide +kernel

private theorem p90 : FullFour.checkPalette cachedScore (admit shape) 90 = true := by
  apply FullFour.palette_of_full _ _ 90
  apply FullFour.coverOrientations cachedScore 1 1 2 2
  intro i
  exact match i with
    | ⟨0,_⟩ => p90_0
    | ⟨1,_⟩ => p90_1
    | ⟨2,_⟩ => p90_2
    | ⟨3,_⟩ => p90_3
    | ⟨4,_⟩ => p90_4
    | ⟨5,_⟩ => p90_5
    | ⟨6,_⟩ => p90_6
    | ⟨7,_⟩ => p90_7
    | ⟨8,_⟩ => p90_8
    | ⟨9,_⟩ => p90_9
    | ⟨10,_⟩ => p90_10
    | ⟨11,_⟩ => p90_11
    | ⟨12,_⟩ => p90_12
    | ⟨13,_⟩ => p90_13
    | ⟨14,_⟩ => p90_14
    | ⟨15,_⟩ => p90_15
    | ⟨16,_⟩ => p90_16
    | ⟨17,_⟩ => p90_17
    | ⟨18,_⟩ => p90_18
    | ⟨19,_⟩ => p90_19
    | ⟨20,_⟩ => p90_20
    | ⟨21,_⟩ => p90_21
    | ⟨22,_⟩ => p90_22
    | ⟨23,_⟩ => p90_23
    | ⟨24,_⟩ => p90_24
    | ⟨25,_⟩ => p90_25
    | ⟨26,_⟩ => p90_26
    | ⟨n+27,h⟩ => by omega

private theorem p91_0 : FullFour.checkBlock cachedScore 1 1 2 3 0 27 = true := by decide +kernel
private theorem p91_1 : FullFour.checkBlock cachedScore 1 1 2 3 27 27 = true := by decide +kernel
private theorem p91_2 : FullFour.checkBlock cachedScore 1 1 2 3 54 27 = true := by decide +kernel
private theorem p91_3 : FullFour.checkBlock cachedScore 1 1 2 3 81 27 = true := by decide +kernel
private theorem p91_4 : FullFour.checkBlock cachedScore 1 1 2 3 108 27 = true := by decide +kernel
private theorem p91_5 : FullFour.checkBlock cachedScore 1 1 2 3 135 27 = true := by decide +kernel
private theorem p91_6 : FullFour.checkBlock cachedScore 1 1 2 3 162 27 = true := by decide +kernel
private theorem p91_7 : FullFour.checkBlock cachedScore 1 1 2 3 189 27 = true := by decide +kernel
private theorem p91_8 : FullFour.checkBlock cachedScore 1 1 2 3 216 27 = true := by decide +kernel
private theorem p91_9 : FullFour.checkBlock cachedScore 1 1 2 3 243 27 = true := by decide +kernel
private theorem p91_10 : FullFour.checkBlock cachedScore 1 1 2 3 270 27 = true := by decide +kernel
private theorem p91_11 : FullFour.checkBlock cachedScore 1 1 2 3 297 27 = true := by decide +kernel
private theorem p91_12 : FullFour.checkBlock cachedScore 1 1 2 3 324 27 = true := by decide +kernel
private theorem p91_13 : FullFour.checkBlock cachedScore 1 1 2 3 351 27 = true := by decide +kernel
private theorem p91_14 : FullFour.checkBlock cachedScore 1 1 2 3 378 27 = true := by decide +kernel
private theorem p91_15 : FullFour.checkBlock cachedScore 1 1 2 3 405 27 = true := by decide +kernel
private theorem p91_16 : FullFour.checkBlock cachedScore 1 1 2 3 432 27 = true := by decide +kernel
private theorem p91_17 : FullFour.checkBlock cachedScore 1 1 2 3 459 27 = true := by decide +kernel
private theorem p91_18 : FullFour.checkBlock cachedScore 1 1 2 3 486 27 = true := by decide +kernel
private theorem p91_19 : FullFour.checkBlock cachedScore 1 1 2 3 513 27 = true := by decide +kernel
private theorem p91_20 : FullFour.checkBlock cachedScore 1 1 2 3 540 27 = true := by decide +kernel
private theorem p91_21 : FullFour.checkBlock cachedScore 1 1 2 3 567 27 = true := by decide +kernel
private theorem p91_22 : FullFour.checkBlock cachedScore 1 1 2 3 594 27 = true := by decide +kernel
private theorem p91_23 : FullFour.checkBlock cachedScore 1 1 2 3 621 27 = true := by decide +kernel
private theorem p91_24 : FullFour.checkBlock cachedScore 1 1 2 3 648 27 = true := by decide +kernel
private theorem p91_25 : FullFour.checkBlock cachedScore 1 1 2 3 675 27 = true := by decide +kernel
private theorem p91_26 : FullFour.checkBlock cachedScore 1 1 2 3 702 27 = true := by decide +kernel

private theorem p91 : FullFour.checkPalette cachedScore (admit shape) 91 = true := by
  apply FullFour.palette_of_full _ _ 91
  apply FullFour.coverOrientations cachedScore 1 1 2 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p91_0
    | ⟨1,_⟩ => p91_1
    | ⟨2,_⟩ => p91_2
    | ⟨3,_⟩ => p91_3
    | ⟨4,_⟩ => p91_4
    | ⟨5,_⟩ => p91_5
    | ⟨6,_⟩ => p91_6
    | ⟨7,_⟩ => p91_7
    | ⟨8,_⟩ => p91_8
    | ⟨9,_⟩ => p91_9
    | ⟨10,_⟩ => p91_10
    | ⟨11,_⟩ => p91_11
    | ⟨12,_⟩ => p91_12
    | ⟨13,_⟩ => p91_13
    | ⟨14,_⟩ => p91_14
    | ⟨15,_⟩ => p91_15
    | ⟨16,_⟩ => p91_16
    | ⟨17,_⟩ => p91_17
    | ⟨18,_⟩ => p91_18
    | ⟨19,_⟩ => p91_19
    | ⟨20,_⟩ => p91_20
    | ⟨21,_⟩ => p91_21
    | ⟨22,_⟩ => p91_22
    | ⟨23,_⟩ => p91_23
    | ⟨24,_⟩ => p91_24
    | ⟨25,_⟩ => p91_25
    | ⟨26,_⟩ => p91_26
    | ⟨n+27,h⟩ => by omega

private theorem p92 : FullFour.checkPalette cachedScore (admit shape) 92 = true := by decide +kernel
private theorem p93 : FullFour.checkPalette cachedScore (admit shape) 93 = true := by decide +kernel
private theorem p94 : FullFour.checkPalette cachedScore (admit shape) 94 = true := by decide +kernel
private theorem p95_0 : FullFour.checkBlock cachedScore 1 1 3 3 0 27 = true := by decide +kernel
private theorem p95_1 : FullFour.checkBlock cachedScore 1 1 3 3 27 27 = true := by decide +kernel
private theorem p95_2 : FullFour.checkBlock cachedScore 1 1 3 3 54 27 = true := by decide +kernel
private theorem p95_3 : FullFour.checkBlock cachedScore 1 1 3 3 81 27 = true := by decide +kernel
private theorem p95_4 : FullFour.checkBlock cachedScore 1 1 3 3 108 27 = true := by decide +kernel
private theorem p95_5 : FullFour.checkBlock cachedScore 1 1 3 3 135 27 = true := by decide +kernel
private theorem p95_6 : FullFour.checkBlock cachedScore 1 1 3 3 162 27 = true := by decide +kernel
private theorem p95_7 : FullFour.checkBlock cachedScore 1 1 3 3 189 27 = true := by decide +kernel
private theorem p95_8 : FullFour.checkBlock cachedScore 1 1 3 3 216 27 = true := by decide +kernel
private theorem p95_9 : FullFour.checkBlock cachedScore 1 1 3 3 243 27 = true := by decide +kernel
private theorem p95_10 : FullFour.checkBlock cachedScore 1 1 3 3 270 27 = true := by decide +kernel
private theorem p95_11 : FullFour.checkBlock cachedScore 1 1 3 3 297 27 = true := by decide +kernel
private theorem p95_12 : FullFour.checkBlock cachedScore 1 1 3 3 324 27 = true := by decide +kernel
private theorem p95_13 : FullFour.checkBlock cachedScore 1 1 3 3 351 27 = true := by decide +kernel
private theorem p95_14 : FullFour.checkBlock cachedScore 1 1 3 3 378 27 = true := by decide +kernel
private theorem p95_15 : FullFour.checkBlock cachedScore 1 1 3 3 405 27 = true := by decide +kernel
private theorem p95_16 : FullFour.checkBlock cachedScore 1 1 3 3 432 27 = true := by decide +kernel
private theorem p95_17 : FullFour.checkBlock cachedScore 1 1 3 3 459 27 = true := by decide +kernel
private theorem p95_18 : FullFour.checkBlock cachedScore 1 1 3 3 486 27 = true := by decide +kernel
private theorem p95_19 : FullFour.checkBlock cachedScore 1 1 3 3 513 27 = true := by decide +kernel
private theorem p95_20 : FullFour.checkBlock cachedScore 1 1 3 3 540 27 = true := by decide +kernel
private theorem p95_21 : FullFour.checkBlock cachedScore 1 1 3 3 567 27 = true := by decide +kernel
private theorem p95_22 : FullFour.checkBlock cachedScore 1 1 3 3 594 27 = true := by decide +kernel
private theorem p95_23 : FullFour.checkBlock cachedScore 1 1 3 3 621 27 = true := by decide +kernel
private theorem p95_24 : FullFour.checkBlock cachedScore 1 1 3 3 648 27 = true := by decide +kernel
private theorem p95_25 : FullFour.checkBlock cachedScore 1 1 3 3 675 27 = true := by decide +kernel
private theorem p95_26 : FullFour.checkBlock cachedScore 1 1 3 3 702 27 = true := by decide +kernel

private theorem p95 : FullFour.checkPalette cachedScore (admit shape) 95 = true := by
  apply FullFour.palette_of_full _ _ 95
  apply FullFour.coverOrientations cachedScore 1 1 3 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p95_0
    | ⟨1,_⟩ => p95_1
    | ⟨2,_⟩ => p95_2
    | ⟨3,_⟩ => p95_3
    | ⟨4,_⟩ => p95_4
    | ⟨5,_⟩ => p95_5
    | ⟨6,_⟩ => p95_6
    | ⟨7,_⟩ => p95_7
    | ⟨8,_⟩ => p95_8
    | ⟨9,_⟩ => p95_9
    | ⟨10,_⟩ => p95_10
    | ⟨11,_⟩ => p95_11
    | ⟨12,_⟩ => p95_12
    | ⟨13,_⟩ => p95_13
    | ⟨14,_⟩ => p95_14
    | ⟨15,_⟩ => p95_15
    | ⟨16,_⟩ => p95_16
    | ⟨17,_⟩ => p95_17
    | ⟨18,_⟩ => p95_18
    | ⟨19,_⟩ => p95_19
    | ⟨20,_⟩ => p95_20
    | ⟨21,_⟩ => p95_21
    | ⟨22,_⟩ => p95_22
    | ⟨23,_⟩ => p95_23
    | ⟨24,_⟩ => p95_24
    | ⟨25,_⟩ => p95_25
    | ⟨26,_⟩ => p95_26
    | ⟨n+27,h⟩ => by omega

private theorem p96 : FullFour.checkPalette cachedScore (admit shape) 96 = true := by decide +kernel
private theorem p97 : FullFour.checkPalette cachedScore (admit shape) 97 = true := by decide +kernel
private theorem p98 : FullFour.checkPalette cachedScore (admit shape) 98 = true := by decide +kernel
private theorem p99 : FullFour.checkPalette cachedScore (admit shape) 99 = true := by decide +kernel
private theorem p100 : FullFour.checkPalette cachedScore (admit shape) 100 = true := by decide +kernel
private theorem p101 : FullFour.checkPalette cachedScore (admit shape) 101 = true := by decide +kernel
private theorem p102 : FullFour.checkPalette cachedScore (admit shape) 102 = true := by decide +kernel
private theorem p103 : FullFour.checkPalette cachedScore (admit shape) 103 = true := by decide +kernel
private theorem p104 : FullFour.checkPalette cachedScore (admit shape) 104 = true := by decide +kernel
private theorem p105 : FullFour.checkPalette cachedScore (admit shape) 105 = true := by decide +kernel
private theorem p106_0 : FullFour.checkBlock cachedScore 1 2 2 2 0 27 = true := by decide +kernel
private theorem p106_1 : FullFour.checkBlock cachedScore 1 2 2 2 27 27 = true := by decide +kernel
private theorem p106_2 : FullFour.checkBlock cachedScore 1 2 2 2 54 27 = true := by decide +kernel
private theorem p106_3 : FullFour.checkBlock cachedScore 1 2 2 2 81 27 = true := by decide +kernel
private theorem p106_4 : FullFour.checkBlock cachedScore 1 2 2 2 108 27 = true := by decide +kernel
private theorem p106_5 : FullFour.checkBlock cachedScore 1 2 2 2 135 27 = true := by decide +kernel
private theorem p106_6 : FullFour.checkBlock cachedScore 1 2 2 2 162 27 = true := by decide +kernel
private theorem p106_7 : FullFour.checkBlock cachedScore 1 2 2 2 189 27 = true := by decide +kernel
private theorem p106_8 : FullFour.checkBlock cachedScore 1 2 2 2 216 27 = true := by decide +kernel
private theorem p106_9 : FullFour.checkBlock cachedScore 1 2 2 2 243 27 = true := by decide +kernel
private theorem p106_10 : FullFour.checkBlock cachedScore 1 2 2 2 270 27 = true := by decide +kernel
private theorem p106_11 : FullFour.checkBlock cachedScore 1 2 2 2 297 27 = true := by decide +kernel
private theorem p106_12 : FullFour.checkBlock cachedScore 1 2 2 2 324 27 = true := by decide +kernel
private theorem p106_13 : FullFour.checkBlock cachedScore 1 2 2 2 351 27 = true := by decide +kernel
private theorem p106_14 : FullFour.checkBlock cachedScore 1 2 2 2 378 27 = true := by decide +kernel
private theorem p106_15 : FullFour.checkBlock cachedScore 1 2 2 2 405 27 = true := by decide +kernel
private theorem p106_16 : FullFour.checkBlock cachedScore 1 2 2 2 432 27 = true := by decide +kernel
private theorem p106_17 : FullFour.checkBlock cachedScore 1 2 2 2 459 27 = true := by decide +kernel
private theorem p106_18 : FullFour.checkBlock cachedScore 1 2 2 2 486 27 = true := by decide +kernel
private theorem p106_19 : FullFour.checkBlock cachedScore 1 2 2 2 513 27 = true := by decide +kernel
private theorem p106_20 : FullFour.checkBlock cachedScore 1 2 2 2 540 27 = true := by decide +kernel
private theorem p106_21 : FullFour.checkBlock cachedScore 1 2 2 2 567 27 = true := by decide +kernel
private theorem p106_22 : FullFour.checkBlock cachedScore 1 2 2 2 594 27 = true := by decide +kernel
private theorem p106_23 : FullFour.checkBlock cachedScore 1 2 2 2 621 27 = true := by decide +kernel
private theorem p106_24 : FullFour.checkBlock cachedScore 1 2 2 2 648 27 = true := by decide +kernel
private theorem p106_25 : FullFour.checkBlock cachedScore 1 2 2 2 675 27 = true := by decide +kernel
private theorem p106_26 : FullFour.checkBlock cachedScore 1 2 2 2 702 27 = true := by decide +kernel

private theorem p106 : FullFour.checkPalette cachedScore (admit shape) 106 = true := by
  apply FullFour.palette_of_full _ _ 106
  apply FullFour.coverOrientations cachedScore 1 2 2 2
  intro i
  exact match i with
    | ⟨0,_⟩ => p106_0
    | ⟨1,_⟩ => p106_1
    | ⟨2,_⟩ => p106_2
    | ⟨3,_⟩ => p106_3
    | ⟨4,_⟩ => p106_4
    | ⟨5,_⟩ => p106_5
    | ⟨6,_⟩ => p106_6
    | ⟨7,_⟩ => p106_7
    | ⟨8,_⟩ => p106_8
    | ⟨9,_⟩ => p106_9
    | ⟨10,_⟩ => p106_10
    | ⟨11,_⟩ => p106_11
    | ⟨12,_⟩ => p106_12
    | ⟨13,_⟩ => p106_13
    | ⟨14,_⟩ => p106_14
    | ⟨15,_⟩ => p106_15
    | ⟨16,_⟩ => p106_16
    | ⟨17,_⟩ => p106_17
    | ⟨18,_⟩ => p106_18
    | ⟨19,_⟩ => p106_19
    | ⟨20,_⟩ => p106_20
    | ⟨21,_⟩ => p106_21
    | ⟨22,_⟩ => p106_22
    | ⟨23,_⟩ => p106_23
    | ⟨24,_⟩ => p106_24
    | ⟨25,_⟩ => p106_25
    | ⟨26,_⟩ => p106_26
    | ⟨n+27,h⟩ => by omega

private theorem p107_0 : FullFour.checkBlock cachedScore 1 2 2 3 0 27 = true := by decide +kernel
private theorem p107_1 : FullFour.checkBlock cachedScore 1 2 2 3 27 27 = true := by decide +kernel
private theorem p107_2 : FullFour.checkBlock cachedScore 1 2 2 3 54 27 = true := by decide +kernel
private theorem p107_3 : FullFour.checkBlock cachedScore 1 2 2 3 81 27 = true := by decide +kernel
private theorem p107_4 : FullFour.checkBlock cachedScore 1 2 2 3 108 27 = true := by decide +kernel
private theorem p107_5 : FullFour.checkBlock cachedScore 1 2 2 3 135 27 = true := by decide +kernel
private theorem p107_6 : FullFour.checkBlock cachedScore 1 2 2 3 162 27 = true := by decide +kernel
private theorem p107_7 : FullFour.checkBlock cachedScore 1 2 2 3 189 27 = true := by decide +kernel
private theorem p107_8 : FullFour.checkBlock cachedScore 1 2 2 3 216 27 = true := by decide +kernel
private theorem p107_9 : FullFour.checkBlock cachedScore 1 2 2 3 243 27 = true := by decide +kernel
private theorem p107_10 : FullFour.checkBlock cachedScore 1 2 2 3 270 27 = true := by decide +kernel
private theorem p107_11 : FullFour.checkBlock cachedScore 1 2 2 3 297 27 = true := by decide +kernel
private theorem p107_12 : FullFour.checkBlock cachedScore 1 2 2 3 324 27 = true := by decide +kernel
private theorem p107_13 : FullFour.checkBlock cachedScore 1 2 2 3 351 27 = true := by decide +kernel
private theorem p107_14 : FullFour.checkBlock cachedScore 1 2 2 3 378 27 = true := by decide +kernel
private theorem p107_15 : FullFour.checkBlock cachedScore 1 2 2 3 405 27 = true := by decide +kernel
private theorem p107_16 : FullFour.checkBlock cachedScore 1 2 2 3 432 27 = true := by decide +kernel
private theorem p107_17 : FullFour.checkBlock cachedScore 1 2 2 3 459 27 = true := by decide +kernel
private theorem p107_18 : FullFour.checkBlock cachedScore 1 2 2 3 486 27 = true := by decide +kernel
private theorem p107_19 : FullFour.checkBlock cachedScore 1 2 2 3 513 27 = true := by decide +kernel
private theorem p107_20 : FullFour.checkBlock cachedScore 1 2 2 3 540 27 = true := by decide +kernel
private theorem p107_21 : FullFour.checkBlock cachedScore 1 2 2 3 567 27 = true := by decide +kernel
private theorem p107_22 : FullFour.checkBlock cachedScore 1 2 2 3 594 27 = true := by decide +kernel
private theorem p107_23 : FullFour.checkBlock cachedScore 1 2 2 3 621 27 = true := by decide +kernel
private theorem p107_24 : FullFour.checkBlock cachedScore 1 2 2 3 648 27 = true := by decide +kernel
private theorem p107_25 : FullFour.checkBlock cachedScore 1 2 2 3 675 27 = true := by decide +kernel
private theorem p107_26 : FullFour.checkBlock cachedScore 1 2 2 3 702 27 = true := by decide +kernel

private theorem p107 : FullFour.checkPalette cachedScore (admit shape) 107 = true := by
  apply FullFour.palette_of_full _ _ 107
  apply FullFour.coverOrientations cachedScore 1 2 2 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p107_0
    | ⟨1,_⟩ => p107_1
    | ⟨2,_⟩ => p107_2
    | ⟨3,_⟩ => p107_3
    | ⟨4,_⟩ => p107_4
    | ⟨5,_⟩ => p107_5
    | ⟨6,_⟩ => p107_6
    | ⟨7,_⟩ => p107_7
    | ⟨8,_⟩ => p107_8
    | ⟨9,_⟩ => p107_9
    | ⟨10,_⟩ => p107_10
    | ⟨11,_⟩ => p107_11
    | ⟨12,_⟩ => p107_12
    | ⟨13,_⟩ => p107_13
    | ⟨14,_⟩ => p107_14
    | ⟨15,_⟩ => p107_15
    | ⟨16,_⟩ => p107_16
    | ⟨17,_⟩ => p107_17
    | ⟨18,_⟩ => p107_18
    | ⟨19,_⟩ => p107_19
    | ⟨20,_⟩ => p107_20
    | ⟨21,_⟩ => p107_21
    | ⟨22,_⟩ => p107_22
    | ⟨23,_⟩ => p107_23
    | ⟨24,_⟩ => p107_24
    | ⟨25,_⟩ => p107_25
    | ⟨26,_⟩ => p107_26
    | ⟨n+27,h⟩ => by omega

private theorem p108 : FullFour.checkPalette cachedScore (admit shape) 108 = true := by decide +kernel
private theorem p109 : FullFour.checkPalette cachedScore (admit shape) 109 = true := by decide +kernel
private theorem p110 : FullFour.checkPalette cachedScore (admit shape) 110 = true := by decide +kernel
private theorem p111_0 : FullFour.checkBlock cachedScore 1 2 3 3 0 27 = true := by decide +kernel
private theorem p111_1 : FullFour.checkBlock cachedScore 1 2 3 3 27 27 = true := by decide +kernel
private theorem p111_2 : FullFour.checkBlock cachedScore 1 2 3 3 54 27 = true := by decide +kernel
private theorem p111_3 : FullFour.checkBlock cachedScore 1 2 3 3 81 27 = true := by decide +kernel
private theorem p111_4 : FullFour.checkBlock cachedScore 1 2 3 3 108 27 = true := by decide +kernel
private theorem p111_5 : FullFour.checkBlock cachedScore 1 2 3 3 135 27 = true := by decide +kernel
private theorem p111_6 : FullFour.checkBlock cachedScore 1 2 3 3 162 27 = true := by decide +kernel
private theorem p111_7 : FullFour.checkBlock cachedScore 1 2 3 3 189 27 = true := by decide +kernel
private theorem p111_8 : FullFour.checkBlock cachedScore 1 2 3 3 216 27 = true := by decide +kernel
private theorem p111_9 : FullFour.checkBlock cachedScore 1 2 3 3 243 27 = true := by decide +kernel
private theorem p111_10 : FullFour.checkBlock cachedScore 1 2 3 3 270 27 = true := by decide +kernel
private theorem p111_11 : FullFour.checkBlock cachedScore 1 2 3 3 297 27 = true := by decide +kernel
private theorem p111_12 : FullFour.checkBlock cachedScore 1 2 3 3 324 27 = true := by decide +kernel
private theorem p111_13 : FullFour.checkBlock cachedScore 1 2 3 3 351 27 = true := by decide +kernel
private theorem p111_14 : FullFour.checkBlock cachedScore 1 2 3 3 378 27 = true := by decide +kernel
private theorem p111_15 : FullFour.checkBlock cachedScore 1 2 3 3 405 27 = true := by decide +kernel
private theorem p111_16 : FullFour.checkBlock cachedScore 1 2 3 3 432 27 = true := by decide +kernel
private theorem p111_17 : FullFour.checkBlock cachedScore 1 2 3 3 459 27 = true := by decide +kernel
private theorem p111_18 : FullFour.checkBlock cachedScore 1 2 3 3 486 27 = true := by decide +kernel
private theorem p111_19 : FullFour.checkBlock cachedScore 1 2 3 3 513 27 = true := by decide +kernel
private theorem p111_20 : FullFour.checkBlock cachedScore 1 2 3 3 540 27 = true := by decide +kernel
private theorem p111_21 : FullFour.checkBlock cachedScore 1 2 3 3 567 27 = true := by decide +kernel
private theorem p111_22 : FullFour.checkBlock cachedScore 1 2 3 3 594 27 = true := by decide +kernel
private theorem p111_23 : FullFour.checkBlock cachedScore 1 2 3 3 621 27 = true := by decide +kernel
private theorem p111_24 : FullFour.checkBlock cachedScore 1 2 3 3 648 27 = true := by decide +kernel
private theorem p111_25 : FullFour.checkBlock cachedScore 1 2 3 3 675 27 = true := by decide +kernel
private theorem p111_26 : FullFour.checkBlock cachedScore 1 2 3 3 702 27 = true := by decide +kernel

private theorem p111 : FullFour.checkPalette cachedScore (admit shape) 111 = true := by
  apply FullFour.palette_of_full _ _ 111
  apply FullFour.coverOrientations cachedScore 1 2 3 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p111_0
    | ⟨1,_⟩ => p111_1
    | ⟨2,_⟩ => p111_2
    | ⟨3,_⟩ => p111_3
    | ⟨4,_⟩ => p111_4
    | ⟨5,_⟩ => p111_5
    | ⟨6,_⟩ => p111_6
    | ⟨7,_⟩ => p111_7
    | ⟨8,_⟩ => p111_8
    | ⟨9,_⟩ => p111_9
    | ⟨10,_⟩ => p111_10
    | ⟨11,_⟩ => p111_11
    | ⟨12,_⟩ => p111_12
    | ⟨13,_⟩ => p111_13
    | ⟨14,_⟩ => p111_14
    | ⟨15,_⟩ => p111_15
    | ⟨16,_⟩ => p111_16
    | ⟨17,_⟩ => p111_17
    | ⟨18,_⟩ => p111_18
    | ⟨19,_⟩ => p111_19
    | ⟨20,_⟩ => p111_20
    | ⟨21,_⟩ => p111_21
    | ⟨22,_⟩ => p111_22
    | ⟨23,_⟩ => p111_23
    | ⟨24,_⟩ => p111_24
    | ⟨25,_⟩ => p111_25
    | ⟨26,_⟩ => p111_26
    | ⟨n+27,h⟩ => by omega

private theorem p112 : FullFour.checkPalette cachedScore (admit shape) 112 = true := by decide +kernel
private theorem p113 : FullFour.checkPalette cachedScore (admit shape) 113 = true := by decide +kernel
private theorem p114 : FullFour.checkPalette cachedScore (admit shape) 114 = true := by decide +kernel
private theorem p115 : FullFour.checkPalette cachedScore (admit shape) 115 = true := by decide +kernel
private theorem p116 : FullFour.checkPalette cachedScore (admit shape) 116 = true := by decide +kernel
private theorem p117 : FullFour.checkPalette cachedScore (admit shape) 117 = true := by decide +kernel
private theorem p118 : FullFour.checkPalette cachedScore (admit shape) 118 = true := by decide +kernel
private theorem p119 : FullFour.checkPalette cachedScore (admit shape) 119 = true := by decide +kernel
private theorem p120 : FullFour.checkPalette cachedScore (admit shape) 120 = true := by decide +kernel
private theorem p121 : FullFour.checkPalette cachedScore (admit shape) 121 = true := by decide +kernel
private theorem p122 : FullFour.checkPalette cachedScore (admit shape) 122 = true := by decide +kernel
private theorem p123 : FullFour.checkPalette cachedScore (admit shape) 123 = true := by decide +kernel
private theorem p124 : FullFour.checkPalette cachedScore (admit shape) 124 = true := by decide +kernel
private theorem p125 : FullFour.checkPalette cachedScore (admit shape) 125 = true := by decide +kernel
private theorem p126 : FullFour.checkPalette cachedScore (admit shape) 126 = true := by decide +kernel
private theorem p127_0 : FullFour.checkBlock cachedScore 1 3 3 3 0 27 = true := by decide +kernel
private theorem p127_1 : FullFour.checkBlock cachedScore 1 3 3 3 27 27 = true := by decide +kernel
private theorem p127_2 : FullFour.checkBlock cachedScore 1 3 3 3 54 27 = true := by decide +kernel
private theorem p127_3 : FullFour.checkBlock cachedScore 1 3 3 3 81 27 = true := by decide +kernel
private theorem p127_4 : FullFour.checkBlock cachedScore 1 3 3 3 108 27 = true := by decide +kernel
private theorem p127_5 : FullFour.checkBlock cachedScore 1 3 3 3 135 27 = true := by decide +kernel
private theorem p127_6 : FullFour.checkBlock cachedScore 1 3 3 3 162 27 = true := by decide +kernel
private theorem p127_7 : FullFour.checkBlock cachedScore 1 3 3 3 189 27 = true := by decide +kernel
private theorem p127_8 : FullFour.checkBlock cachedScore 1 3 3 3 216 27 = true := by decide +kernel
private theorem p127_9 : FullFour.checkBlock cachedScore 1 3 3 3 243 27 = true := by decide +kernel
private theorem p127_10 : FullFour.checkBlock cachedScore 1 3 3 3 270 27 = true := by decide +kernel
private theorem p127_11 : FullFour.checkBlock cachedScore 1 3 3 3 297 27 = true := by decide +kernel
private theorem p127_12 : FullFour.checkBlock cachedScore 1 3 3 3 324 27 = true := by decide +kernel
private theorem p127_13 : FullFour.checkBlock cachedScore 1 3 3 3 351 27 = true := by decide +kernel
private theorem p127_14 : FullFour.checkBlock cachedScore 1 3 3 3 378 27 = true := by decide +kernel
private theorem p127_15 : FullFour.checkBlock cachedScore 1 3 3 3 405 27 = true := by decide +kernel
private theorem p127_16 : FullFour.checkBlock cachedScore 1 3 3 3 432 27 = true := by decide +kernel
private theorem p127_17 : FullFour.checkBlock cachedScore 1 3 3 3 459 27 = true := by decide +kernel
private theorem p127_18 : FullFour.checkBlock cachedScore 1 3 3 3 486 27 = true := by decide +kernel
private theorem p127_19 : FullFour.checkBlock cachedScore 1 3 3 3 513 27 = true := by decide +kernel
private theorem p127_20 : FullFour.checkBlock cachedScore 1 3 3 3 540 27 = true := by decide +kernel
private theorem p127_21 : FullFour.checkBlock cachedScore 1 3 3 3 567 27 = true := by decide +kernel
private theorem p127_22 : FullFour.checkBlock cachedScore 1 3 3 3 594 27 = true := by decide +kernel
private theorem p127_23 : FullFour.checkBlock cachedScore 1 3 3 3 621 27 = true := by decide +kernel
private theorem p127_24 : FullFour.checkBlock cachedScore 1 3 3 3 648 27 = true := by decide +kernel
private theorem p127_25 : FullFour.checkBlock cachedScore 1 3 3 3 675 27 = true := by decide +kernel
private theorem p127_26 : FullFour.checkBlock cachedScore 1 3 3 3 702 27 = true := by decide +kernel

private theorem p127 : FullFour.checkPalette cachedScore (admit shape) 127 = true := by
  apply FullFour.palette_of_full _ _ 127
  apply FullFour.coverOrientations cachedScore 1 3 3 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p127_0
    | ⟨1,_⟩ => p127_1
    | ⟨2,_⟩ => p127_2
    | ⟨3,_⟩ => p127_3
    | ⟨4,_⟩ => p127_4
    | ⟨5,_⟩ => p127_5
    | ⟨6,_⟩ => p127_6
    | ⟨7,_⟩ => p127_7
    | ⟨8,_⟩ => p127_8
    | ⟨9,_⟩ => p127_9
    | ⟨10,_⟩ => p127_10
    | ⟨11,_⟩ => p127_11
    | ⟨12,_⟩ => p127_12
    | ⟨13,_⟩ => p127_13
    | ⟨14,_⟩ => p127_14
    | ⟨15,_⟩ => p127_15
    | ⟨16,_⟩ => p127_16
    | ⟨17,_⟩ => p127_17
    | ⟨18,_⟩ => p127_18
    | ⟨19,_⟩ => p127_19
    | ⟨20,_⟩ => p127_20
    | ⟨21,_⟩ => p127_21
    | ⟨22,_⟩ => p127_22
    | ⟨23,_⟩ => p127_23
    | ⟨24,_⟩ => p127_24
    | ⟨25,_⟩ => p127_25
    | ⟨26,_⟩ => p127_26
    | ⟨n+27,h⟩ => by omega

private theorem p128 : FullFour.checkPalette cachedScore (admit shape) 128 = true := by decide +kernel
private theorem p129 : FullFour.checkPalette cachedScore (admit shape) 129 = true := by decide +kernel
private theorem p130 : FullFour.checkPalette cachedScore (admit shape) 130 = true := by decide +kernel
private theorem p131 : FullFour.checkPalette cachedScore (admit shape) 131 = true := by decide +kernel
private theorem p132 : FullFour.checkPalette cachedScore (admit shape) 132 = true := by decide +kernel
private theorem p133 : FullFour.checkPalette cachedScore (admit shape) 133 = true := by decide +kernel
private theorem p134 : FullFour.checkPalette cachedScore (admit shape) 134 = true := by decide +kernel
private theorem p135 : FullFour.checkPalette cachedScore (admit shape) 135 = true := by decide +kernel
private theorem p136 : FullFour.checkPalette cachedScore (admit shape) 136 = true := by decide +kernel
private theorem p137 : FullFour.checkPalette cachedScore (admit shape) 137 = true := by decide +kernel
private theorem p138 : FullFour.checkPalette cachedScore (admit shape) 138 = true := by decide +kernel
private theorem p139 : FullFour.checkPalette cachedScore (admit shape) 139 = true := by decide +kernel
private theorem p140 : FullFour.checkPalette cachedScore (admit shape) 140 = true := by decide +kernel
private theorem p141 : FullFour.checkPalette cachedScore (admit shape) 141 = true := by decide +kernel
private theorem p142 : FullFour.checkPalette cachedScore (admit shape) 142 = true := by decide +kernel
private theorem p143 : FullFour.checkPalette cachedScore (admit shape) 143 = true := by decide +kernel
private theorem p144 : FullFour.checkPalette cachedScore (admit shape) 144 = true := by decide +kernel
private theorem p145 : FullFour.checkPalette cachedScore (admit shape) 145 = true := by decide +kernel
private theorem p146 : FullFour.checkPalette cachedScore (admit shape) 146 = true := by decide +kernel
private theorem p147 : FullFour.checkPalette cachedScore (admit shape) 147 = true := by decide +kernel
private theorem p148 : FullFour.checkPalette cachedScore (admit shape) 148 = true := by decide +kernel
private theorem p149 : FullFour.checkPalette cachedScore (admit shape) 149 = true := by decide +kernel
private theorem p150 : FullFour.checkPalette cachedScore (admit shape) 150 = true := by decide +kernel
private theorem p151 : FullFour.checkPalette cachedScore (admit shape) 151 = true := by decide +kernel
private theorem p152 : FullFour.checkPalette cachedScore (admit shape) 152 = true := by decide +kernel
private theorem p153 : FullFour.checkPalette cachedScore (admit shape) 153 = true := by decide +kernel
private theorem p154 : FullFour.checkPalette cachedScore (admit shape) 154 = true := by decide +kernel
private theorem p155 : FullFour.checkPalette cachedScore (admit shape) 155 = true := by decide +kernel
private theorem p156 : FullFour.checkPalette cachedScore (admit shape) 156 = true := by decide +kernel
private theorem p157 : FullFour.checkPalette cachedScore (admit shape) 157 = true := by decide +kernel
private theorem p158 : FullFour.checkPalette cachedScore (admit shape) 158 = true := by decide +kernel
private theorem p159 : FullFour.checkPalette cachedScore (admit shape) 159 = true := by decide +kernel
private theorem p160 : FullFour.checkPalette cachedScore (admit shape) 160 = true := by decide +kernel
private theorem p161 : FullFour.checkPalette cachedScore (admit shape) 161 = true := by decide +kernel
private theorem p162 : FullFour.checkPalette cachedScore (admit shape) 162 = true := by decide +kernel
private theorem p163 : FullFour.checkPalette cachedScore (admit shape) 163 = true := by decide +kernel
private theorem p164 : FullFour.checkPalette cachedScore (admit shape) 164 = true := by decide +kernel
private theorem p165 : FullFour.checkPalette cachedScore (admit shape) 165 = true := by decide +kernel
private theorem p166 : FullFour.checkPalette cachedScore (admit shape) 166 = true := by decide +kernel
private theorem p167 : FullFour.checkPalette cachedScore (admit shape) 167 = true := by decide +kernel
private theorem p168 : FullFour.checkPalette cachedScore (admit shape) 168 = true := by decide +kernel
private theorem p169 : FullFour.checkPalette cachedScore (admit shape) 169 = true := by decide +kernel
private theorem p170_0 : FullFour.checkBlock cachedScore 2 2 2 2 0 27 = true := by decide +kernel
private theorem p170_1 : FullFour.checkBlock cachedScore 2 2 2 2 27 27 = true := by decide +kernel
private theorem p170_2 : FullFour.checkBlock cachedScore 2 2 2 2 54 27 = true := by decide +kernel
private theorem p170_3 : FullFour.checkBlock cachedScore 2 2 2 2 81 27 = true := by decide +kernel
private theorem p170_4 : FullFour.checkBlock cachedScore 2 2 2 2 108 27 = true := by decide +kernel
private theorem p170_5 : FullFour.checkBlock cachedScore 2 2 2 2 135 27 = true := by decide +kernel
private theorem p170_6 : FullFour.checkBlock cachedScore 2 2 2 2 162 27 = true := by decide +kernel
private theorem p170_7 : FullFour.checkBlock cachedScore 2 2 2 2 189 27 = true := by decide +kernel
private theorem p170_8 : FullFour.checkBlock cachedScore 2 2 2 2 216 27 = true := by decide +kernel
private theorem p170_9 : FullFour.checkBlock cachedScore 2 2 2 2 243 27 = true := by decide +kernel
private theorem p170_10 : FullFour.checkBlock cachedScore 2 2 2 2 270 27 = true := by decide +kernel
private theorem p170_11 : FullFour.checkBlock cachedScore 2 2 2 2 297 27 = true := by decide +kernel
private theorem p170_12 : FullFour.checkBlock cachedScore 2 2 2 2 324 27 = true := by decide +kernel
private theorem p170_13 : FullFour.checkBlock cachedScore 2 2 2 2 351 27 = true := by decide +kernel
private theorem p170_14 : FullFour.checkBlock cachedScore 2 2 2 2 378 27 = true := by decide +kernel
private theorem p170_15 : FullFour.checkBlock cachedScore 2 2 2 2 405 27 = true := by decide +kernel
private theorem p170_16 : FullFour.checkBlock cachedScore 2 2 2 2 432 27 = true := by decide +kernel
private theorem p170_17 : FullFour.checkBlock cachedScore 2 2 2 2 459 27 = true := by decide +kernel
private theorem p170_18 : FullFour.checkBlock cachedScore 2 2 2 2 486 27 = true := by decide +kernel
private theorem p170_19 : FullFour.checkBlock cachedScore 2 2 2 2 513 27 = true := by decide +kernel
private theorem p170_20 : FullFour.checkBlock cachedScore 2 2 2 2 540 27 = true := by decide +kernel
private theorem p170_21 : FullFour.checkBlock cachedScore 2 2 2 2 567 27 = true := by decide +kernel
private theorem p170_22 : FullFour.checkBlock cachedScore 2 2 2 2 594 27 = true := by decide +kernel
private theorem p170_23 : FullFour.checkBlock cachedScore 2 2 2 2 621 27 = true := by decide +kernel
private theorem p170_24 : FullFour.checkBlock cachedScore 2 2 2 2 648 27 = true := by decide +kernel
private theorem p170_25 : FullFour.checkBlock cachedScore 2 2 2 2 675 27 = true := by decide +kernel
private theorem p170_26 : FullFour.checkBlock cachedScore 2 2 2 2 702 27 = true := by decide +kernel

private theorem p170 : FullFour.checkPalette cachedScore (admit shape) 170 = true := by
  apply FullFour.palette_of_full _ _ 170
  apply FullFour.coverOrientations cachedScore 2 2 2 2
  intro i
  exact match i with
    | ⟨0,_⟩ => p170_0
    | ⟨1,_⟩ => p170_1
    | ⟨2,_⟩ => p170_2
    | ⟨3,_⟩ => p170_3
    | ⟨4,_⟩ => p170_4
    | ⟨5,_⟩ => p170_5
    | ⟨6,_⟩ => p170_6
    | ⟨7,_⟩ => p170_7
    | ⟨8,_⟩ => p170_8
    | ⟨9,_⟩ => p170_9
    | ⟨10,_⟩ => p170_10
    | ⟨11,_⟩ => p170_11
    | ⟨12,_⟩ => p170_12
    | ⟨13,_⟩ => p170_13
    | ⟨14,_⟩ => p170_14
    | ⟨15,_⟩ => p170_15
    | ⟨16,_⟩ => p170_16
    | ⟨17,_⟩ => p170_17
    | ⟨18,_⟩ => p170_18
    | ⟨19,_⟩ => p170_19
    | ⟨20,_⟩ => p170_20
    | ⟨21,_⟩ => p170_21
    | ⟨22,_⟩ => p170_22
    | ⟨23,_⟩ => p170_23
    | ⟨24,_⟩ => p170_24
    | ⟨25,_⟩ => p170_25
    | ⟨26,_⟩ => p170_26
    | ⟨n+27,h⟩ => by omega

private theorem p171_0 : FullFour.checkBlock cachedScore 2 2 2 3 0 27 = true := by decide +kernel
private theorem p171_1 : FullFour.checkBlock cachedScore 2 2 2 3 27 27 = true := by decide +kernel
private theorem p171_2 : FullFour.checkBlock cachedScore 2 2 2 3 54 27 = true := by decide +kernel
private theorem p171_3 : FullFour.checkBlock cachedScore 2 2 2 3 81 27 = true := by decide +kernel
private theorem p171_4 : FullFour.checkBlock cachedScore 2 2 2 3 108 27 = true := by decide +kernel
private theorem p171_5 : FullFour.checkBlock cachedScore 2 2 2 3 135 27 = true := by decide +kernel
private theorem p171_6 : FullFour.checkBlock cachedScore 2 2 2 3 162 27 = true := by decide +kernel
private theorem p171_7 : FullFour.checkBlock cachedScore 2 2 2 3 189 27 = true := by decide +kernel
private theorem p171_8 : FullFour.checkBlock cachedScore 2 2 2 3 216 27 = true := by decide +kernel
private theorem p171_9 : FullFour.checkBlock cachedScore 2 2 2 3 243 27 = true := by decide +kernel
private theorem p171_10 : FullFour.checkBlock cachedScore 2 2 2 3 270 27 = true := by decide +kernel
private theorem p171_11 : FullFour.checkBlock cachedScore 2 2 2 3 297 27 = true := by decide +kernel
private theorem p171_12 : FullFour.checkBlock cachedScore 2 2 2 3 324 27 = true := by decide +kernel
private theorem p171_13 : FullFour.checkBlock cachedScore 2 2 2 3 351 27 = true := by decide +kernel
private theorem p171_14 : FullFour.checkBlock cachedScore 2 2 2 3 378 27 = true := by decide +kernel
private theorem p171_15 : FullFour.checkBlock cachedScore 2 2 2 3 405 27 = true := by decide +kernel
private theorem p171_16 : FullFour.checkBlock cachedScore 2 2 2 3 432 27 = true := by decide +kernel
private theorem p171_17 : FullFour.checkBlock cachedScore 2 2 2 3 459 27 = true := by decide +kernel
private theorem p171_18 : FullFour.checkBlock cachedScore 2 2 2 3 486 27 = true := by decide +kernel
private theorem p171_19 : FullFour.checkBlock cachedScore 2 2 2 3 513 27 = true := by decide +kernel
private theorem p171_20 : FullFour.checkBlock cachedScore 2 2 2 3 540 27 = true := by decide +kernel
private theorem p171_21 : FullFour.checkBlock cachedScore 2 2 2 3 567 27 = true := by decide +kernel
private theorem p171_22 : FullFour.checkBlock cachedScore 2 2 2 3 594 27 = true := by decide +kernel
private theorem p171_23 : FullFour.checkBlock cachedScore 2 2 2 3 621 27 = true := by decide +kernel
private theorem p171_24 : FullFour.checkBlock cachedScore 2 2 2 3 648 27 = true := by decide +kernel
private theorem p171_25 : FullFour.checkBlock cachedScore 2 2 2 3 675 27 = true := by decide +kernel
private theorem p171_26 : FullFour.checkBlock cachedScore 2 2 2 3 702 27 = true := by decide +kernel

private theorem p171 : FullFour.checkPalette cachedScore (admit shape) 171 = true := by
  apply FullFour.palette_of_full _ _ 171
  apply FullFour.coverOrientations cachedScore 2 2 2 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p171_0
    | ⟨1,_⟩ => p171_1
    | ⟨2,_⟩ => p171_2
    | ⟨3,_⟩ => p171_3
    | ⟨4,_⟩ => p171_4
    | ⟨5,_⟩ => p171_5
    | ⟨6,_⟩ => p171_6
    | ⟨7,_⟩ => p171_7
    | ⟨8,_⟩ => p171_8
    | ⟨9,_⟩ => p171_9
    | ⟨10,_⟩ => p171_10
    | ⟨11,_⟩ => p171_11
    | ⟨12,_⟩ => p171_12
    | ⟨13,_⟩ => p171_13
    | ⟨14,_⟩ => p171_14
    | ⟨15,_⟩ => p171_15
    | ⟨16,_⟩ => p171_16
    | ⟨17,_⟩ => p171_17
    | ⟨18,_⟩ => p171_18
    | ⟨19,_⟩ => p171_19
    | ⟨20,_⟩ => p171_20
    | ⟨21,_⟩ => p171_21
    | ⟨22,_⟩ => p171_22
    | ⟨23,_⟩ => p171_23
    | ⟨24,_⟩ => p171_24
    | ⟨25,_⟩ => p171_25
    | ⟨26,_⟩ => p171_26
    | ⟨n+27,h⟩ => by omega

private theorem p172 : FullFour.checkPalette cachedScore (admit shape) 172 = true := by decide +kernel
private theorem p173 : FullFour.checkPalette cachedScore (admit shape) 173 = true := by decide +kernel
private theorem p174 : FullFour.checkPalette cachedScore (admit shape) 174 = true := by decide +kernel
private theorem p175_0 : FullFour.checkBlock cachedScore 2 2 3 3 0 27 = true := by decide +kernel
private theorem p175_1 : FullFour.checkBlock cachedScore 2 2 3 3 27 27 = true := by decide +kernel
private theorem p175_2 : FullFour.checkBlock cachedScore 2 2 3 3 54 27 = true := by decide +kernel
private theorem p175_3 : FullFour.checkBlock cachedScore 2 2 3 3 81 27 = true := by decide +kernel
private theorem p175_4 : FullFour.checkBlock cachedScore 2 2 3 3 108 27 = true := by decide +kernel
private theorem p175_5 : FullFour.checkBlock cachedScore 2 2 3 3 135 27 = true := by decide +kernel
private theorem p175_6 : FullFour.checkBlock cachedScore 2 2 3 3 162 27 = true := by decide +kernel
private theorem p175_7 : FullFour.checkBlock cachedScore 2 2 3 3 189 27 = true := by decide +kernel
private theorem p175_8 : FullFour.checkBlock cachedScore 2 2 3 3 216 27 = true := by decide +kernel
private theorem p175_9 : FullFour.checkBlock cachedScore 2 2 3 3 243 27 = true := by decide +kernel
private theorem p175_10 : FullFour.checkBlock cachedScore 2 2 3 3 270 27 = true := by decide +kernel
private theorem p175_11 : FullFour.checkBlock cachedScore 2 2 3 3 297 27 = true := by decide +kernel
private theorem p175_12 : FullFour.checkBlock cachedScore 2 2 3 3 324 27 = true := by decide +kernel
private theorem p175_13 : FullFour.checkBlock cachedScore 2 2 3 3 351 27 = true := by decide +kernel
private theorem p175_14 : FullFour.checkBlock cachedScore 2 2 3 3 378 27 = true := by decide +kernel
private theorem p175_15 : FullFour.checkBlock cachedScore 2 2 3 3 405 27 = true := by decide +kernel
private theorem p175_16 : FullFour.checkBlock cachedScore 2 2 3 3 432 27 = true := by decide +kernel
private theorem p175_17 : FullFour.checkBlock cachedScore 2 2 3 3 459 27 = true := by decide +kernel
private theorem p175_18 : FullFour.checkBlock cachedScore 2 2 3 3 486 27 = true := by decide +kernel
private theorem p175_19 : FullFour.checkBlock cachedScore 2 2 3 3 513 27 = true := by decide +kernel
private theorem p175_20 : FullFour.checkBlock cachedScore 2 2 3 3 540 27 = true := by decide +kernel
private theorem p175_21 : FullFour.checkBlock cachedScore 2 2 3 3 567 27 = true := by decide +kernel
private theorem p175_22 : FullFour.checkBlock cachedScore 2 2 3 3 594 27 = true := by decide +kernel
private theorem p175_23 : FullFour.checkBlock cachedScore 2 2 3 3 621 27 = true := by decide +kernel
private theorem p175_24 : FullFour.checkBlock cachedScore 2 2 3 3 648 27 = true := by decide +kernel
private theorem p175_25 : FullFour.checkBlock cachedScore 2 2 3 3 675 27 = true := by decide +kernel
private theorem p175_26 : FullFour.checkBlock cachedScore 2 2 3 3 702 27 = true := by decide +kernel

private theorem p175 : FullFour.checkPalette cachedScore (admit shape) 175 = true := by
  apply FullFour.palette_of_full _ _ 175
  apply FullFour.coverOrientations cachedScore 2 2 3 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p175_0
    | ⟨1,_⟩ => p175_1
    | ⟨2,_⟩ => p175_2
    | ⟨3,_⟩ => p175_3
    | ⟨4,_⟩ => p175_4
    | ⟨5,_⟩ => p175_5
    | ⟨6,_⟩ => p175_6
    | ⟨7,_⟩ => p175_7
    | ⟨8,_⟩ => p175_8
    | ⟨9,_⟩ => p175_9
    | ⟨10,_⟩ => p175_10
    | ⟨11,_⟩ => p175_11
    | ⟨12,_⟩ => p175_12
    | ⟨13,_⟩ => p175_13
    | ⟨14,_⟩ => p175_14
    | ⟨15,_⟩ => p175_15
    | ⟨16,_⟩ => p175_16
    | ⟨17,_⟩ => p175_17
    | ⟨18,_⟩ => p175_18
    | ⟨19,_⟩ => p175_19
    | ⟨20,_⟩ => p175_20
    | ⟨21,_⟩ => p175_21
    | ⟨22,_⟩ => p175_22
    | ⟨23,_⟩ => p175_23
    | ⟨24,_⟩ => p175_24
    | ⟨25,_⟩ => p175_25
    | ⟨26,_⟩ => p175_26
    | ⟨n+27,h⟩ => by omega

private theorem p176 : FullFour.checkPalette cachedScore (admit shape) 176 = true := by decide +kernel
private theorem p177 : FullFour.checkPalette cachedScore (admit shape) 177 = true := by decide +kernel
private theorem p178 : FullFour.checkPalette cachedScore (admit shape) 178 = true := by decide +kernel
private theorem p179 : FullFour.checkPalette cachedScore (admit shape) 179 = true := by decide +kernel
private theorem p180 : FullFour.checkPalette cachedScore (admit shape) 180 = true := by decide +kernel
private theorem p181 : FullFour.checkPalette cachedScore (admit shape) 181 = true := by decide +kernel
private theorem p182 : FullFour.checkPalette cachedScore (admit shape) 182 = true := by decide +kernel
private theorem p183 : FullFour.checkPalette cachedScore (admit shape) 183 = true := by decide +kernel
private theorem p184 : FullFour.checkPalette cachedScore (admit shape) 184 = true := by decide +kernel
private theorem p185 : FullFour.checkPalette cachedScore (admit shape) 185 = true := by decide +kernel
private theorem p186 : FullFour.checkPalette cachedScore (admit shape) 186 = true := by decide +kernel
private theorem p187 : FullFour.checkPalette cachedScore (admit shape) 187 = true := by decide +kernel
private theorem p188 : FullFour.checkPalette cachedScore (admit shape) 188 = true := by decide +kernel
private theorem p189 : FullFour.checkPalette cachedScore (admit shape) 189 = true := by decide +kernel
private theorem p190 : FullFour.checkPalette cachedScore (admit shape) 190 = true := by decide +kernel
private theorem p191_0 : FullFour.checkBlock cachedScore 2 3 3 3 0 27 = true := by decide +kernel
private theorem p191_1 : FullFour.checkBlock cachedScore 2 3 3 3 27 27 = true := by decide +kernel
private theorem p191_2 : FullFour.checkBlock cachedScore 2 3 3 3 54 27 = true := by decide +kernel
private theorem p191_3 : FullFour.checkBlock cachedScore 2 3 3 3 81 27 = true := by decide +kernel
private theorem p191_4 : FullFour.checkBlock cachedScore 2 3 3 3 108 27 = true := by decide +kernel
private theorem p191_5 : FullFour.checkBlock cachedScore 2 3 3 3 135 27 = true := by decide +kernel
private theorem p191_6 : FullFour.checkBlock cachedScore 2 3 3 3 162 27 = true := by decide +kernel
private theorem p191_7 : FullFour.checkBlock cachedScore 2 3 3 3 189 27 = true := by decide +kernel
private theorem p191_8 : FullFour.checkBlock cachedScore 2 3 3 3 216 27 = true := by decide +kernel
private theorem p191_9 : FullFour.checkBlock cachedScore 2 3 3 3 243 27 = true := by decide +kernel
private theorem p191_10 : FullFour.checkBlock cachedScore 2 3 3 3 270 27 = true := by decide +kernel
private theorem p191_11 : FullFour.checkBlock cachedScore 2 3 3 3 297 27 = true := by decide +kernel
private theorem p191_12 : FullFour.checkBlock cachedScore 2 3 3 3 324 27 = true := by decide +kernel
private theorem p191_13 : FullFour.checkBlock cachedScore 2 3 3 3 351 27 = true := by decide +kernel
private theorem p191_14 : FullFour.checkBlock cachedScore 2 3 3 3 378 27 = true := by decide +kernel
private theorem p191_15 : FullFour.checkBlock cachedScore 2 3 3 3 405 27 = true := by decide +kernel
private theorem p191_16 : FullFour.checkBlock cachedScore 2 3 3 3 432 27 = true := by decide +kernel
private theorem p191_17 : FullFour.checkBlock cachedScore 2 3 3 3 459 27 = true := by decide +kernel
private theorem p191_18 : FullFour.checkBlock cachedScore 2 3 3 3 486 27 = true := by decide +kernel
private theorem p191_19 : FullFour.checkBlock cachedScore 2 3 3 3 513 27 = true := by decide +kernel
private theorem p191_20 : FullFour.checkBlock cachedScore 2 3 3 3 540 27 = true := by decide +kernel
private theorem p191_21 : FullFour.checkBlock cachedScore 2 3 3 3 567 27 = true := by decide +kernel
private theorem p191_22 : FullFour.checkBlock cachedScore 2 3 3 3 594 27 = true := by decide +kernel
private theorem p191_23 : FullFour.checkBlock cachedScore 2 3 3 3 621 27 = true := by decide +kernel
private theorem p191_24 : FullFour.checkBlock cachedScore 2 3 3 3 648 27 = true := by decide +kernel
private theorem p191_25 : FullFour.checkBlock cachedScore 2 3 3 3 675 27 = true := by decide +kernel
private theorem p191_26 : FullFour.checkBlock cachedScore 2 3 3 3 702 27 = true := by decide +kernel

private theorem p191 : FullFour.checkPalette cachedScore (admit shape) 191 = true := by
  apply FullFour.palette_of_full _ _ 191
  apply FullFour.coverOrientations cachedScore 2 3 3 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p191_0
    | ⟨1,_⟩ => p191_1
    | ⟨2,_⟩ => p191_2
    | ⟨3,_⟩ => p191_3
    | ⟨4,_⟩ => p191_4
    | ⟨5,_⟩ => p191_5
    | ⟨6,_⟩ => p191_6
    | ⟨7,_⟩ => p191_7
    | ⟨8,_⟩ => p191_8
    | ⟨9,_⟩ => p191_9
    | ⟨10,_⟩ => p191_10
    | ⟨11,_⟩ => p191_11
    | ⟨12,_⟩ => p191_12
    | ⟨13,_⟩ => p191_13
    | ⟨14,_⟩ => p191_14
    | ⟨15,_⟩ => p191_15
    | ⟨16,_⟩ => p191_16
    | ⟨17,_⟩ => p191_17
    | ⟨18,_⟩ => p191_18
    | ⟨19,_⟩ => p191_19
    | ⟨20,_⟩ => p191_20
    | ⟨21,_⟩ => p191_21
    | ⟨22,_⟩ => p191_22
    | ⟨23,_⟩ => p191_23
    | ⟨24,_⟩ => p191_24
    | ⟨25,_⟩ => p191_25
    | ⟨26,_⟩ => p191_26
    | ⟨n+27,h⟩ => by omega

private theorem p192 : FullFour.checkPalette cachedScore (admit shape) 192 = true := by decide +kernel
private theorem p193 : FullFour.checkPalette cachedScore (admit shape) 193 = true := by decide +kernel
private theorem p194 : FullFour.checkPalette cachedScore (admit shape) 194 = true := by decide +kernel
private theorem p195 : FullFour.checkPalette cachedScore (admit shape) 195 = true := by decide +kernel
private theorem p196 : FullFour.checkPalette cachedScore (admit shape) 196 = true := by decide +kernel
private theorem p197 : FullFour.checkPalette cachedScore (admit shape) 197 = true := by decide +kernel
private theorem p198 : FullFour.checkPalette cachedScore (admit shape) 198 = true := by decide +kernel
private theorem p199 : FullFour.checkPalette cachedScore (admit shape) 199 = true := by decide +kernel
private theorem p200 : FullFour.checkPalette cachedScore (admit shape) 200 = true := by decide +kernel
private theorem p201 : FullFour.checkPalette cachedScore (admit shape) 201 = true := by decide +kernel
private theorem p202 : FullFour.checkPalette cachedScore (admit shape) 202 = true := by decide +kernel
private theorem p203 : FullFour.checkPalette cachedScore (admit shape) 203 = true := by decide +kernel
private theorem p204 : FullFour.checkPalette cachedScore (admit shape) 204 = true := by decide +kernel
private theorem p205 : FullFour.checkPalette cachedScore (admit shape) 205 = true := by decide +kernel
private theorem p206 : FullFour.checkPalette cachedScore (admit shape) 206 = true := by decide +kernel
private theorem p207 : FullFour.checkPalette cachedScore (admit shape) 207 = true := by decide +kernel
private theorem p208 : FullFour.checkPalette cachedScore (admit shape) 208 = true := by decide +kernel
private theorem p209 : FullFour.checkPalette cachedScore (admit shape) 209 = true := by decide +kernel
private theorem p210 : FullFour.checkPalette cachedScore (admit shape) 210 = true := by decide +kernel
private theorem p211 : FullFour.checkPalette cachedScore (admit shape) 211 = true := by decide +kernel
private theorem p212 : FullFour.checkPalette cachedScore (admit shape) 212 = true := by decide +kernel
private theorem p213 : FullFour.checkPalette cachedScore (admit shape) 213 = true := by decide +kernel
private theorem p214 : FullFour.checkPalette cachedScore (admit shape) 214 = true := by decide +kernel
private theorem p215 : FullFour.checkPalette cachedScore (admit shape) 215 = true := by decide +kernel
private theorem p216 : FullFour.checkPalette cachedScore (admit shape) 216 = true := by decide +kernel
private theorem p217 : FullFour.checkPalette cachedScore (admit shape) 217 = true := by decide +kernel
private theorem p218 : FullFour.checkPalette cachedScore (admit shape) 218 = true := by decide +kernel
private theorem p219 : FullFour.checkPalette cachedScore (admit shape) 219 = true := by decide +kernel
private theorem p220 : FullFour.checkPalette cachedScore (admit shape) 220 = true := by decide +kernel
private theorem p221 : FullFour.checkPalette cachedScore (admit shape) 221 = true := by decide +kernel
private theorem p222 : FullFour.checkPalette cachedScore (admit shape) 222 = true := by decide +kernel
private theorem p223 : FullFour.checkPalette cachedScore (admit shape) 223 = true := by decide +kernel
private theorem p224 : FullFour.checkPalette cachedScore (admit shape) 224 = true := by decide +kernel
private theorem p225 : FullFour.checkPalette cachedScore (admit shape) 225 = true := by decide +kernel
private theorem p226 : FullFour.checkPalette cachedScore (admit shape) 226 = true := by decide +kernel
private theorem p227 : FullFour.checkPalette cachedScore (admit shape) 227 = true := by decide +kernel
private theorem p228 : FullFour.checkPalette cachedScore (admit shape) 228 = true := by decide +kernel
private theorem p229 : FullFour.checkPalette cachedScore (admit shape) 229 = true := by decide +kernel
private theorem p230 : FullFour.checkPalette cachedScore (admit shape) 230 = true := by decide +kernel
private theorem p231 : FullFour.checkPalette cachedScore (admit shape) 231 = true := by decide +kernel
private theorem p232 : FullFour.checkPalette cachedScore (admit shape) 232 = true := by decide +kernel
private theorem p233 : FullFour.checkPalette cachedScore (admit shape) 233 = true := by decide +kernel
private theorem p234 : FullFour.checkPalette cachedScore (admit shape) 234 = true := by decide +kernel
private theorem p235 : FullFour.checkPalette cachedScore (admit shape) 235 = true := by decide +kernel
private theorem p236 : FullFour.checkPalette cachedScore (admit shape) 236 = true := by decide +kernel
private theorem p237 : FullFour.checkPalette cachedScore (admit shape) 237 = true := by decide +kernel
private theorem p238 : FullFour.checkPalette cachedScore (admit shape) 238 = true := by decide +kernel
private theorem p239 : FullFour.checkPalette cachedScore (admit shape) 239 = true := by decide +kernel
private theorem p240 : FullFour.checkPalette cachedScore (admit shape) 240 = true := by decide +kernel
private theorem p241 : FullFour.checkPalette cachedScore (admit shape) 241 = true := by decide +kernel
private theorem p242 : FullFour.checkPalette cachedScore (admit shape) 242 = true := by decide +kernel
private theorem p243 : FullFour.checkPalette cachedScore (admit shape) 243 = true := by decide +kernel
private theorem p244 : FullFour.checkPalette cachedScore (admit shape) 244 = true := by decide +kernel
private theorem p245 : FullFour.checkPalette cachedScore (admit shape) 245 = true := by decide +kernel
private theorem p246 : FullFour.checkPalette cachedScore (admit shape) 246 = true := by decide +kernel
private theorem p247 : FullFour.checkPalette cachedScore (admit shape) 247 = true := by decide +kernel
private theorem p248 : FullFour.checkPalette cachedScore (admit shape) 248 = true := by decide +kernel
private theorem p249 : FullFour.checkPalette cachedScore (admit shape) 249 = true := by decide +kernel
private theorem p250 : FullFour.checkPalette cachedScore (admit shape) 250 = true := by decide +kernel
private theorem p251 : FullFour.checkPalette cachedScore (admit shape) 251 = true := by decide +kernel
private theorem p252 : FullFour.checkPalette cachedScore (admit shape) 252 = true := by decide +kernel
private theorem p253 : FullFour.checkPalette cachedScore (admit shape) 253 = true := by decide +kernel
private theorem p254 : FullFour.checkPalette cachedScore (admit shape) 254 = true := by decide +kernel
private theorem p255_0 : FullFour.checkBlock cachedScore 3 3 3 3 0 27 = true := by decide +kernel
private theorem p255_1 : FullFour.checkBlock cachedScore 3 3 3 3 27 27 = true := by decide +kernel
private theorem p255_2 : FullFour.checkBlock cachedScore 3 3 3 3 54 27 = true := by decide +kernel
private theorem p255_3 : FullFour.checkBlock cachedScore 3 3 3 3 81 27 = true := by decide +kernel
private theorem p255_4 : FullFour.checkBlock cachedScore 3 3 3 3 108 27 = true := by decide +kernel
private theorem p255_5 : FullFour.checkBlock cachedScore 3 3 3 3 135 27 = true := by decide +kernel
private theorem p255_6 : FullFour.checkBlock cachedScore 3 3 3 3 162 27 = true := by decide +kernel
private theorem p255_7 : FullFour.checkBlock cachedScore 3 3 3 3 189 27 = true := by decide +kernel
private theorem p255_8 : FullFour.checkBlock cachedScore 3 3 3 3 216 27 = true := by decide +kernel
private theorem p255_9 : FullFour.checkBlock cachedScore 3 3 3 3 243 27 = true := by decide +kernel
private theorem p255_10 : FullFour.checkBlock cachedScore 3 3 3 3 270 27 = true := by decide +kernel
private theorem p255_11 : FullFour.checkBlock cachedScore 3 3 3 3 297 27 = true := by decide +kernel
private theorem p255_12 : FullFour.checkBlock cachedScore 3 3 3 3 324 27 = true := by decide +kernel
private theorem p255_13 : FullFour.checkBlock cachedScore 3 3 3 3 351 27 = true := by decide +kernel
private theorem p255_14 : FullFour.checkBlock cachedScore 3 3 3 3 378 27 = true := by decide +kernel
private theorem p255_15 : FullFour.checkBlock cachedScore 3 3 3 3 405 27 = true := by decide +kernel
private theorem p255_16 : FullFour.checkBlock cachedScore 3 3 3 3 432 27 = true := by decide +kernel
private theorem p255_17 : FullFour.checkBlock cachedScore 3 3 3 3 459 27 = true := by decide +kernel
private theorem p255_18 : FullFour.checkBlock cachedScore 3 3 3 3 486 27 = true := by decide +kernel
private theorem p255_19 : FullFour.checkBlock cachedScore 3 3 3 3 513 27 = true := by decide +kernel
private theorem p255_20 : FullFour.checkBlock cachedScore 3 3 3 3 540 27 = true := by decide +kernel
private theorem p255_21 : FullFour.checkBlock cachedScore 3 3 3 3 567 27 = true := by decide +kernel
private theorem p255_22 : FullFour.checkBlock cachedScore 3 3 3 3 594 27 = true := by decide +kernel
private theorem p255_23 : FullFour.checkBlock cachedScore 3 3 3 3 621 27 = true := by decide +kernel
private theorem p255_24 : FullFour.checkBlock cachedScore 3 3 3 3 648 27 = true := by decide +kernel
private theorem p255_25 : FullFour.checkBlock cachedScore 3 3 3 3 675 27 = true := by decide +kernel
private theorem p255_26 : FullFour.checkBlock cachedScore 3 3 3 3 702 27 = true := by decide +kernel

private theorem p255 : FullFour.checkPalette cachedScore (admit shape) 255 = true := by
  apply FullFour.palette_of_full _ _ 255
  apply FullFour.coverOrientations cachedScore 3 3 3 3
  intro i
  exact match i with
    | ⟨0,_⟩ => p255_0
    | ⟨1,_⟩ => p255_1
    | ⟨2,_⟩ => p255_2
    | ⟨3,_⟩ => p255_3
    | ⟨4,_⟩ => p255_4
    | ⟨5,_⟩ => p255_5
    | ⟨6,_⟩ => p255_6
    | ⟨7,_⟩ => p255_7
    | ⟨8,_⟩ => p255_8
    | ⟨9,_⟩ => p255_9
    | ⟨10,_⟩ => p255_10
    | ⟨11,_⟩ => p255_11
    | ⟨12,_⟩ => p255_12
    | ⟨13,_⟩ => p255_13
    | ⟨14,_⟩ => p255_14
    | ⟨15,_⟩ => p255_15
    | ⟨16,_⟩ => p255_16
    | ⟨17,_⟩ => p255_17
    | ⟨18,_⟩ => p255_18
    | ⟨19,_⟩ => p255_19
    | ⟨20,_⟩ => p255_20
    | ⟨21,_⟩ => p255_21
    | ⟨22,_⟩ => p255_22
    | ⟨23,_⟩ => p255_23
    | ⟨24,_⟩ => p255_24
    | ⟨25,_⟩ => p255_25
    | ⟨26,_⟩ => p255_26
    | ⟨n+27,h⟩ => by omega


private theorem checkedCached : ∀ p : Fin 256, FullFour.checkPalette cachedScore (admit shape) p.val = true
  | ⟨0,_⟩ => p0
  | ⟨1,_⟩ => p1
  | ⟨2,_⟩ => p2
  | ⟨3,_⟩ => p3
  | ⟨4,_⟩ => p4
  | ⟨5,_⟩ => p5
  | ⟨6,_⟩ => p6
  | ⟨7,_⟩ => p7
  | ⟨8,_⟩ => p8
  | ⟨9,_⟩ => p9
  | ⟨10,_⟩ => p10
  | ⟨11,_⟩ => p11
  | ⟨12,_⟩ => p12
  | ⟨13,_⟩ => p13
  | ⟨14,_⟩ => p14
  | ⟨15,_⟩ => p15
  | ⟨16,_⟩ => p16
  | ⟨17,_⟩ => p17
  | ⟨18,_⟩ => p18
  | ⟨19,_⟩ => p19
  | ⟨20,_⟩ => p20
  | ⟨21,_⟩ => p21
  | ⟨22,_⟩ => p22
  | ⟨23,_⟩ => p23
  | ⟨24,_⟩ => p24
  | ⟨25,_⟩ => p25
  | ⟨26,_⟩ => p26
  | ⟨27,_⟩ => p27
  | ⟨28,_⟩ => p28
  | ⟨29,_⟩ => p29
  | ⟨30,_⟩ => p30
  | ⟨31,_⟩ => p31
  | ⟨32,_⟩ => p32
  | ⟨33,_⟩ => p33
  | ⟨34,_⟩ => p34
  | ⟨35,_⟩ => p35
  | ⟨36,_⟩ => p36
  | ⟨37,_⟩ => p37
  | ⟨38,_⟩ => p38
  | ⟨39,_⟩ => p39
  | ⟨40,_⟩ => p40
  | ⟨41,_⟩ => p41
  | ⟨42,_⟩ => p42
  | ⟨43,_⟩ => p43
  | ⟨44,_⟩ => p44
  | ⟨45,_⟩ => p45
  | ⟨46,_⟩ => p46
  | ⟨47,_⟩ => p47
  | ⟨48,_⟩ => p48
  | ⟨49,_⟩ => p49
  | ⟨50,_⟩ => p50
  | ⟨51,_⟩ => p51
  | ⟨52,_⟩ => p52
  | ⟨53,_⟩ => p53
  | ⟨54,_⟩ => p54
  | ⟨55,_⟩ => p55
  | ⟨56,_⟩ => p56
  | ⟨57,_⟩ => p57
  | ⟨58,_⟩ => p58
  | ⟨59,_⟩ => p59
  | ⟨60,_⟩ => p60
  | ⟨61,_⟩ => p61
  | ⟨62,_⟩ => p62
  | ⟨63,_⟩ => p63
  | ⟨64,_⟩ => p64
  | ⟨65,_⟩ => p65
  | ⟨66,_⟩ => p66
  | ⟨67,_⟩ => p67
  | ⟨68,_⟩ => p68
  | ⟨69,_⟩ => p69
  | ⟨70,_⟩ => p70
  | ⟨71,_⟩ => p71
  | ⟨72,_⟩ => p72
  | ⟨73,_⟩ => p73
  | ⟨74,_⟩ => p74
  | ⟨75,_⟩ => p75
  | ⟨76,_⟩ => p76
  | ⟨77,_⟩ => p77
  | ⟨78,_⟩ => p78
  | ⟨79,_⟩ => p79
  | ⟨80,_⟩ => p80
  | ⟨81,_⟩ => p81
  | ⟨82,_⟩ => p82
  | ⟨83,_⟩ => p83
  | ⟨84,_⟩ => p84
  | ⟨85,_⟩ => p85
  | ⟨86,_⟩ => p86
  | ⟨87,_⟩ => p87
  | ⟨88,_⟩ => p88
  | ⟨89,_⟩ => p89
  | ⟨90,_⟩ => p90
  | ⟨91,_⟩ => p91
  | ⟨92,_⟩ => p92
  | ⟨93,_⟩ => p93
  | ⟨94,_⟩ => p94
  | ⟨95,_⟩ => p95
  | ⟨96,_⟩ => p96
  | ⟨97,_⟩ => p97
  | ⟨98,_⟩ => p98
  | ⟨99,_⟩ => p99
  | ⟨100,_⟩ => p100
  | ⟨101,_⟩ => p101
  | ⟨102,_⟩ => p102
  | ⟨103,_⟩ => p103
  | ⟨104,_⟩ => p104
  | ⟨105,_⟩ => p105
  | ⟨106,_⟩ => p106
  | ⟨107,_⟩ => p107
  | ⟨108,_⟩ => p108
  | ⟨109,_⟩ => p109
  | ⟨110,_⟩ => p110
  | ⟨111,_⟩ => p111
  | ⟨112,_⟩ => p112
  | ⟨113,_⟩ => p113
  | ⟨114,_⟩ => p114
  | ⟨115,_⟩ => p115
  | ⟨116,_⟩ => p116
  | ⟨117,_⟩ => p117
  | ⟨118,_⟩ => p118
  | ⟨119,_⟩ => p119
  | ⟨120,_⟩ => p120
  | ⟨121,_⟩ => p121
  | ⟨122,_⟩ => p122
  | ⟨123,_⟩ => p123
  | ⟨124,_⟩ => p124
  | ⟨125,_⟩ => p125
  | ⟨126,_⟩ => p126
  | ⟨127,_⟩ => p127
  | ⟨128,_⟩ => p128
  | ⟨129,_⟩ => p129
  | ⟨130,_⟩ => p130
  | ⟨131,_⟩ => p131
  | ⟨132,_⟩ => p132
  | ⟨133,_⟩ => p133
  | ⟨134,_⟩ => p134
  | ⟨135,_⟩ => p135
  | ⟨136,_⟩ => p136
  | ⟨137,_⟩ => p137
  | ⟨138,_⟩ => p138
  | ⟨139,_⟩ => p139
  | ⟨140,_⟩ => p140
  | ⟨141,_⟩ => p141
  | ⟨142,_⟩ => p142
  | ⟨143,_⟩ => p143
  | ⟨144,_⟩ => p144
  | ⟨145,_⟩ => p145
  | ⟨146,_⟩ => p146
  | ⟨147,_⟩ => p147
  | ⟨148,_⟩ => p148
  | ⟨149,_⟩ => p149
  | ⟨150,_⟩ => p150
  | ⟨151,_⟩ => p151
  | ⟨152,_⟩ => p152
  | ⟨153,_⟩ => p153
  | ⟨154,_⟩ => p154
  | ⟨155,_⟩ => p155
  | ⟨156,_⟩ => p156
  | ⟨157,_⟩ => p157
  | ⟨158,_⟩ => p158
  | ⟨159,_⟩ => p159
  | ⟨160,_⟩ => p160
  | ⟨161,_⟩ => p161
  | ⟨162,_⟩ => p162
  | ⟨163,_⟩ => p163
  | ⟨164,_⟩ => p164
  | ⟨165,_⟩ => p165
  | ⟨166,_⟩ => p166
  | ⟨167,_⟩ => p167
  | ⟨168,_⟩ => p168
  | ⟨169,_⟩ => p169
  | ⟨170,_⟩ => p170
  | ⟨171,_⟩ => p171
  | ⟨172,_⟩ => p172
  | ⟨173,_⟩ => p173
  | ⟨174,_⟩ => p174
  | ⟨175,_⟩ => p175
  | ⟨176,_⟩ => p176
  | ⟨177,_⟩ => p177
  | ⟨178,_⟩ => p178
  | ⟨179,_⟩ => p179
  | ⟨180,_⟩ => p180
  | ⟨181,_⟩ => p181
  | ⟨182,_⟩ => p182
  | ⟨183,_⟩ => p183
  | ⟨184,_⟩ => p184
  | ⟨185,_⟩ => p185
  | ⟨186,_⟩ => p186
  | ⟨187,_⟩ => p187
  | ⟨188,_⟩ => p188
  | ⟨189,_⟩ => p189
  | ⟨190,_⟩ => p190
  | ⟨191,_⟩ => p191
  | ⟨192,_⟩ => p192
  | ⟨193,_⟩ => p193
  | ⟨194,_⟩ => p194
  | ⟨195,_⟩ => p195
  | ⟨196,_⟩ => p196
  | ⟨197,_⟩ => p197
  | ⟨198,_⟩ => p198
  | ⟨199,_⟩ => p199
  | ⟨200,_⟩ => p200
  | ⟨201,_⟩ => p201
  | ⟨202,_⟩ => p202
  | ⟨203,_⟩ => p203
  | ⟨204,_⟩ => p204
  | ⟨205,_⟩ => p205
  | ⟨206,_⟩ => p206
  | ⟨207,_⟩ => p207
  | ⟨208,_⟩ => p208
  | ⟨209,_⟩ => p209
  | ⟨210,_⟩ => p210
  | ⟨211,_⟩ => p211
  | ⟨212,_⟩ => p212
  | ⟨213,_⟩ => p213
  | ⟨214,_⟩ => p214
  | ⟨215,_⟩ => p215
  | ⟨216,_⟩ => p216
  | ⟨217,_⟩ => p217
  | ⟨218,_⟩ => p218
  | ⟨219,_⟩ => p219
  | ⟨220,_⟩ => p220
  | ⟨221,_⟩ => p221
  | ⟨222,_⟩ => p222
  | ⟨223,_⟩ => p223
  | ⟨224,_⟩ => p224
  | ⟨225,_⟩ => p225
  | ⟨226,_⟩ => p226
  | ⟨227,_⟩ => p227
  | ⟨228,_⟩ => p228
  | ⟨229,_⟩ => p229
  | ⟨230,_⟩ => p230
  | ⟨231,_⟩ => p231
  | ⟨232,_⟩ => p232
  | ⟨233,_⟩ => p233
  | ⟨234,_⟩ => p234
  | ⟨235,_⟩ => p235
  | ⟨236,_⟩ => p236
  | ⟨237,_⟩ => p237
  | ⟨238,_⟩ => p238
  | ⟨239,_⟩ => p239
  | ⟨240,_⟩ => p240
  | ⟨241,_⟩ => p241
  | ⟨242,_⟩ => p242
  | ⟨243,_⟩ => p243
  | ⟨244,_⟩ => p244
  | ⟨245,_⟩ => p245
  | ⟨246,_⟩ => p246
  | ⟨247,_⟩ => p247
  | ⟨248,_⟩ => p248
  | ⟨249,_⟩ => p249
  | ⟨250,_⟩ => p250
  | ⟨251,_⟩ => p251
  | ⟨252,_⟩ => p252
  | ⟨253,_⟩ => p253
  | ⟨254,_⟩ => p254
  | ⟨255,_⟩ => p255
  | ⟨n+256,h⟩ => by omega

theorem checked : ∀ p : Fin 256, FullFour.checkPalette score (admit shape) p.val = true := by
  simpa only [cachedScore_eq] using checkedCached

end CH.CompromiseGeneric.Cases.n51_d17_h18_r7
