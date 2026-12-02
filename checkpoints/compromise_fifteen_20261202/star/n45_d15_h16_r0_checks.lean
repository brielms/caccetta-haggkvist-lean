import checkpoints.compromise_fifteen_20261202.star.n45_d15_h16_r0_table

namespace CH.CompromiseGeneric.Cases.n45_d15_h16_r0
open BudgetTable Four

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem p0_0 : FullFour.checkBlock cachedStar 0 0 0 0 0 27 = true := by decide +kernel
private theorem p0_1 : FullFour.checkBlock cachedStar 0 0 0 0 27 27 = true := by decide +kernel
private theorem p0_2 : FullFour.checkBlock cachedStar 0 0 0 0 54 27 = true := by decide +kernel
private theorem p0_3 : FullFour.checkBlock cachedStar 0 0 0 0 81 27 = true := by decide +kernel
private theorem p0_4 : FullFour.checkBlock cachedStar 0 0 0 0 108 27 = true := by decide +kernel
private theorem p0_5 : FullFour.checkBlock cachedStar 0 0 0 0 135 27 = true := by decide +kernel
private theorem p0_6 : FullFour.checkBlock cachedStar 0 0 0 0 162 27 = true := by decide +kernel
private theorem p0_7 : FullFour.checkBlock cachedStar 0 0 0 0 189 27 = true := by decide +kernel
private theorem p0_8 : FullFour.checkBlock cachedStar 0 0 0 0 216 27 = true := by decide +kernel
private theorem p0_9 : FullFour.checkBlock cachedStar 0 0 0 0 243 27 = true := by decide +kernel
private theorem p0_10 : FullFour.checkBlock cachedStar 0 0 0 0 270 27 = true := by decide +kernel
private theorem p0_11 : FullFour.checkBlock cachedStar 0 0 0 0 297 27 = true := by decide +kernel
private theorem p0_12 : FullFour.checkBlock cachedStar 0 0 0 0 324 27 = true := by decide +kernel
private theorem p0_13 : FullFour.checkBlock cachedStar 0 0 0 0 351 27 = true := by decide +kernel
private theorem p0_14 : FullFour.checkBlock cachedStar 0 0 0 0 378 27 = true := by decide +kernel
private theorem p0_15 : FullFour.checkBlock cachedStar 0 0 0 0 405 27 = true := by decide +kernel
private theorem p0_16 : FullFour.checkBlock cachedStar 0 0 0 0 432 27 = true := by decide +kernel
private theorem p0_17 : FullFour.checkBlock cachedStar 0 0 0 0 459 27 = true := by decide +kernel
private theorem p0_18 : FullFour.checkBlock cachedStar 0 0 0 0 486 27 = true := by decide +kernel
private theorem p0_19 : FullFour.checkBlock cachedStar 0 0 0 0 513 27 = true := by decide +kernel
private theorem p0_20 : FullFour.checkBlock cachedStar 0 0 0 0 540 27 = true := by decide +kernel
private theorem p0_21 : FullFour.checkBlock cachedStar 0 0 0 0 567 27 = true := by decide +kernel
private theorem p0_22 : FullFour.checkBlock cachedStar 0 0 0 0 594 27 = true := by decide +kernel
private theorem p0_23 : FullFour.checkBlock cachedStar 0 0 0 0 621 27 = true := by decide +kernel
private theorem p0_24 : FullFour.checkBlock cachedStar 0 0 0 0 648 27 = true := by decide +kernel
private theorem p0_25 : FullFour.checkBlock cachedStar 0 0 0 0 675 27 = true := by decide +kernel
private theorem p0_26 : FullFour.checkBlock cachedStar 0 0 0 0 702 27 = true := by decide +kernel

private theorem p0 : FullFour.checkPalette cachedStar (admit shape) 0 = true := by
  apply FullFour.palette_of_full _ _ 0
  apply FullFour.coverOrientations cachedStar 0 0 0 0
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

private theorem p1 : FullFour.checkPalette cachedStar (admit shape) 1 = true := by decide +kernel
private theorem p2_0 : FullFour.checkBlock cachedStar 0 0 0 2 0 27 = true := by decide +kernel
private theorem p2_1 : FullFour.checkBlock cachedStar 0 0 0 2 27 27 = true := by decide +kernel
private theorem p2_2 : FullFour.checkBlock cachedStar 0 0 0 2 54 27 = true := by decide +kernel
private theorem p2_3 : FullFour.checkBlock cachedStar 0 0 0 2 81 27 = true := by decide +kernel
private theorem p2_4 : FullFour.checkBlock cachedStar 0 0 0 2 108 27 = true := by decide +kernel
private theorem p2_5 : FullFour.checkBlock cachedStar 0 0 0 2 135 27 = true := by decide +kernel
private theorem p2_6 : FullFour.checkBlock cachedStar 0 0 0 2 162 27 = true := by decide +kernel
private theorem p2_7 : FullFour.checkBlock cachedStar 0 0 0 2 189 27 = true := by decide +kernel
private theorem p2_8 : FullFour.checkBlock cachedStar 0 0 0 2 216 27 = true := by decide +kernel
private theorem p2_9 : FullFour.checkBlock cachedStar 0 0 0 2 243 27 = true := by decide +kernel
private theorem p2_10 : FullFour.checkBlock cachedStar 0 0 0 2 270 27 = true := by decide +kernel
private theorem p2_11 : FullFour.checkBlock cachedStar 0 0 0 2 297 27 = true := by decide +kernel
private theorem p2_12 : FullFour.checkBlock cachedStar 0 0 0 2 324 27 = true := by decide +kernel
private theorem p2_13 : FullFour.checkBlock cachedStar 0 0 0 2 351 27 = true := by decide +kernel
private theorem p2_14 : FullFour.checkBlock cachedStar 0 0 0 2 378 27 = true := by decide +kernel
private theorem p2_15 : FullFour.checkBlock cachedStar 0 0 0 2 405 27 = true := by decide +kernel
private theorem p2_16 : FullFour.checkBlock cachedStar 0 0 0 2 432 27 = true := by decide +kernel
private theorem p2_17 : FullFour.checkBlock cachedStar 0 0 0 2 459 27 = true := by decide +kernel
private theorem p2_18 : FullFour.checkBlock cachedStar 0 0 0 2 486 27 = true := by decide +kernel
private theorem p2_19 : FullFour.checkBlock cachedStar 0 0 0 2 513 27 = true := by decide +kernel
private theorem p2_20 : FullFour.checkBlock cachedStar 0 0 0 2 540 27 = true := by decide +kernel
private theorem p2_21 : FullFour.checkBlock cachedStar 0 0 0 2 567 27 = true := by decide +kernel
private theorem p2_22 : FullFour.checkBlock cachedStar 0 0 0 2 594 27 = true := by decide +kernel
private theorem p2_23 : FullFour.checkBlock cachedStar 0 0 0 2 621 27 = true := by decide +kernel
private theorem p2_24 : FullFour.checkBlock cachedStar 0 0 0 2 648 27 = true := by decide +kernel
private theorem p2_25 : FullFour.checkBlock cachedStar 0 0 0 2 675 27 = true := by decide +kernel
private theorem p2_26 : FullFour.checkBlock cachedStar 0 0 0 2 702 27 = true := by decide +kernel

private theorem p2 : FullFour.checkPalette cachedStar (admit shape) 2 = true := by
  apply FullFour.palette_of_full _ _ 2
  apply FullFour.coverOrientations cachedStar 0 0 0 2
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

private theorem p3_0 : FullFour.checkBlock cachedStar 0 0 0 3 0 27 = true := by decide +kernel
private theorem p3_1 : FullFour.checkBlock cachedStar 0 0 0 3 27 27 = true := by decide +kernel
private theorem p3_2 : FullFour.checkBlock cachedStar 0 0 0 3 54 27 = true := by decide +kernel
private theorem p3_3 : FullFour.checkBlock cachedStar 0 0 0 3 81 27 = true := by decide +kernel
private theorem p3_4 : FullFour.checkBlock cachedStar 0 0 0 3 108 27 = true := by decide +kernel
private theorem p3_5 : FullFour.checkBlock cachedStar 0 0 0 3 135 27 = true := by decide +kernel
private theorem p3_6 : FullFour.checkBlock cachedStar 0 0 0 3 162 27 = true := by decide +kernel
private theorem p3_7 : FullFour.checkBlock cachedStar 0 0 0 3 189 27 = true := by decide +kernel
private theorem p3_8 : FullFour.checkBlock cachedStar 0 0 0 3 216 27 = true := by decide +kernel
private theorem p3_9 : FullFour.checkBlock cachedStar 0 0 0 3 243 27 = true := by decide +kernel
private theorem p3_10 : FullFour.checkBlock cachedStar 0 0 0 3 270 27 = true := by decide +kernel
private theorem p3_11 : FullFour.checkBlock cachedStar 0 0 0 3 297 27 = true := by decide +kernel
private theorem p3_12 : FullFour.checkBlock cachedStar 0 0 0 3 324 27 = true := by decide +kernel
private theorem p3_13 : FullFour.checkBlock cachedStar 0 0 0 3 351 27 = true := by decide +kernel
private theorem p3_14 : FullFour.checkBlock cachedStar 0 0 0 3 378 27 = true := by decide +kernel
private theorem p3_15 : FullFour.checkBlock cachedStar 0 0 0 3 405 27 = true := by decide +kernel
private theorem p3_16 : FullFour.checkBlock cachedStar 0 0 0 3 432 27 = true := by decide +kernel
private theorem p3_17 : FullFour.checkBlock cachedStar 0 0 0 3 459 27 = true := by decide +kernel
private theorem p3_18 : FullFour.checkBlock cachedStar 0 0 0 3 486 27 = true := by decide +kernel
private theorem p3_19 : FullFour.checkBlock cachedStar 0 0 0 3 513 27 = true := by decide +kernel
private theorem p3_20 : FullFour.checkBlock cachedStar 0 0 0 3 540 27 = true := by decide +kernel
private theorem p3_21 : FullFour.checkBlock cachedStar 0 0 0 3 567 27 = true := by decide +kernel
private theorem p3_22 : FullFour.checkBlock cachedStar 0 0 0 3 594 27 = true := by decide +kernel
private theorem p3_23 : FullFour.checkBlock cachedStar 0 0 0 3 621 27 = true := by decide +kernel
private theorem p3_24 : FullFour.checkBlock cachedStar 0 0 0 3 648 27 = true := by decide +kernel
private theorem p3_25 : FullFour.checkBlock cachedStar 0 0 0 3 675 27 = true := by decide +kernel
private theorem p3_26 : FullFour.checkBlock cachedStar 0 0 0 3 702 27 = true := by decide +kernel

private theorem p3 : FullFour.checkPalette cachedStar (admit shape) 3 = true := by
  apply FullFour.palette_of_full _ _ 3
  apply FullFour.coverOrientations cachedStar 0 0 0 3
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

private theorem p4 : FullFour.checkPalette cachedStar (admit shape) 4 = true := by decide +kernel
private theorem p5 : FullFour.checkPalette cachedStar (admit shape) 5 = true := by decide +kernel
private theorem p6 : FullFour.checkPalette cachedStar (admit shape) 6 = true := by decide +kernel
private theorem p7 : FullFour.checkPalette cachedStar (admit shape) 7 = true := by decide +kernel
private theorem p8 : FullFour.checkPalette cachedStar (admit shape) 8 = true := by decide +kernel
private theorem p9 : FullFour.checkPalette cachedStar (admit shape) 9 = true := by decide +kernel
private theorem p10_0 : FullFour.checkBlock cachedStar 0 0 2 2 0 27 = true := by decide +kernel
private theorem p10_1 : FullFour.checkBlock cachedStar 0 0 2 2 27 27 = true := by decide +kernel
private theorem p10_2 : FullFour.checkBlock cachedStar 0 0 2 2 54 27 = true := by decide +kernel
private theorem p10_3 : FullFour.checkBlock cachedStar 0 0 2 2 81 27 = true := by decide +kernel
private theorem p10_4 : FullFour.checkBlock cachedStar 0 0 2 2 108 27 = true := by decide +kernel
private theorem p10_5 : FullFour.checkBlock cachedStar 0 0 2 2 135 27 = true := by decide +kernel
private theorem p10_6 : FullFour.checkBlock cachedStar 0 0 2 2 162 27 = true := by decide +kernel
private theorem p10_7 : FullFour.checkBlock cachedStar 0 0 2 2 189 27 = true := by decide +kernel
private theorem p10_8 : FullFour.checkBlock cachedStar 0 0 2 2 216 27 = true := by decide +kernel
private theorem p10_9 : FullFour.checkBlock cachedStar 0 0 2 2 243 27 = true := by decide +kernel
private theorem p10_10 : FullFour.checkBlock cachedStar 0 0 2 2 270 27 = true := by decide +kernel
private theorem p10_11 : FullFour.checkBlock cachedStar 0 0 2 2 297 27 = true := by decide +kernel
private theorem p10_12 : FullFour.checkBlock cachedStar 0 0 2 2 324 27 = true := by decide +kernel
private theorem p10_13 : FullFour.checkBlock cachedStar 0 0 2 2 351 27 = true := by decide +kernel
private theorem p10_14 : FullFour.checkBlock cachedStar 0 0 2 2 378 27 = true := by decide +kernel
private theorem p10_15 : FullFour.checkBlock cachedStar 0 0 2 2 405 27 = true := by decide +kernel
private theorem p10_16 : FullFour.checkBlock cachedStar 0 0 2 2 432 27 = true := by decide +kernel
private theorem p10_17 : FullFour.checkBlock cachedStar 0 0 2 2 459 27 = true := by decide +kernel
private theorem p10_18 : FullFour.checkBlock cachedStar 0 0 2 2 486 27 = true := by decide +kernel
private theorem p10_19 : FullFour.checkBlock cachedStar 0 0 2 2 513 27 = true := by decide +kernel
private theorem p10_20 : FullFour.checkBlock cachedStar 0 0 2 2 540 27 = true := by decide +kernel
private theorem p10_21 : FullFour.checkBlock cachedStar 0 0 2 2 567 27 = true := by decide +kernel
private theorem p10_22 : FullFour.checkBlock cachedStar 0 0 2 2 594 27 = true := by decide +kernel
private theorem p10_23 : FullFour.checkBlock cachedStar 0 0 2 2 621 27 = true := by decide +kernel
private theorem p10_24 : FullFour.checkBlock cachedStar 0 0 2 2 648 27 = true := by decide +kernel
private theorem p10_25 : FullFour.checkBlock cachedStar 0 0 2 2 675 27 = true := by decide +kernel
private theorem p10_26 : FullFour.checkBlock cachedStar 0 0 2 2 702 27 = true := by decide +kernel

private theorem p10 : FullFour.checkPalette cachedStar (admit shape) 10 = true := by
  apply FullFour.palette_of_full _ _ 10
  apply FullFour.coverOrientations cachedStar 0 0 2 2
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

private theorem p11_0 : FullFour.checkBlock cachedStar 0 0 2 3 0 27 = true := by decide +kernel
private theorem p11_1 : FullFour.checkBlock cachedStar 0 0 2 3 27 27 = true := by decide +kernel
private theorem p11_2 : FullFour.checkBlock cachedStar 0 0 2 3 54 27 = true := by decide +kernel
private theorem p11_3 : FullFour.checkBlock cachedStar 0 0 2 3 81 27 = true := by decide +kernel
private theorem p11_4 : FullFour.checkBlock cachedStar 0 0 2 3 108 27 = true := by decide +kernel
private theorem p11_5 : FullFour.checkBlock cachedStar 0 0 2 3 135 27 = true := by decide +kernel
private theorem p11_6 : FullFour.checkBlock cachedStar 0 0 2 3 162 27 = true := by decide +kernel
private theorem p11_7 : FullFour.checkBlock cachedStar 0 0 2 3 189 27 = true := by decide +kernel
private theorem p11_8 : FullFour.checkBlock cachedStar 0 0 2 3 216 27 = true := by decide +kernel
private theorem p11_9 : FullFour.checkBlock cachedStar 0 0 2 3 243 27 = true := by decide +kernel
private theorem p11_10 : FullFour.checkBlock cachedStar 0 0 2 3 270 27 = true := by decide +kernel
private theorem p11_11 : FullFour.checkBlock cachedStar 0 0 2 3 297 27 = true := by decide +kernel
private theorem p11_12 : FullFour.checkBlock cachedStar 0 0 2 3 324 27 = true := by decide +kernel
private theorem p11_13 : FullFour.checkBlock cachedStar 0 0 2 3 351 27 = true := by decide +kernel
private theorem p11_14 : FullFour.checkBlock cachedStar 0 0 2 3 378 27 = true := by decide +kernel
private theorem p11_15 : FullFour.checkBlock cachedStar 0 0 2 3 405 27 = true := by decide +kernel
private theorem p11_16 : FullFour.checkBlock cachedStar 0 0 2 3 432 27 = true := by decide +kernel
private theorem p11_17 : FullFour.checkBlock cachedStar 0 0 2 3 459 27 = true := by decide +kernel
private theorem p11_18 : FullFour.checkBlock cachedStar 0 0 2 3 486 27 = true := by decide +kernel
private theorem p11_19 : FullFour.checkBlock cachedStar 0 0 2 3 513 27 = true := by decide +kernel
private theorem p11_20 : FullFour.checkBlock cachedStar 0 0 2 3 540 27 = true := by decide +kernel
private theorem p11_21 : FullFour.checkBlock cachedStar 0 0 2 3 567 27 = true := by decide +kernel
private theorem p11_22 : FullFour.checkBlock cachedStar 0 0 2 3 594 27 = true := by decide +kernel
private theorem p11_23 : FullFour.checkBlock cachedStar 0 0 2 3 621 27 = true := by decide +kernel
private theorem p11_24 : FullFour.checkBlock cachedStar 0 0 2 3 648 27 = true := by decide +kernel
private theorem p11_25 : FullFour.checkBlock cachedStar 0 0 2 3 675 27 = true := by decide +kernel
private theorem p11_26 : FullFour.checkBlock cachedStar 0 0 2 3 702 27 = true := by decide +kernel

private theorem p11 : FullFour.checkPalette cachedStar (admit shape) 11 = true := by
  apply FullFour.palette_of_full _ _ 11
  apply FullFour.coverOrientations cachedStar 0 0 2 3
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

private theorem p12 : FullFour.checkPalette cachedStar (admit shape) 12 = true := by decide +kernel
private theorem p13 : FullFour.checkPalette cachedStar (admit shape) 13 = true := by decide +kernel
private theorem p14 : FullFour.checkPalette cachedStar (admit shape) 14 = true := by decide +kernel
private theorem p15_0 : FullFour.checkBlock cachedStar 0 0 3 3 0 27 = true := by decide +kernel
private theorem p15_1 : FullFour.checkBlock cachedStar 0 0 3 3 27 27 = true := by decide +kernel
private theorem p15_2 : FullFour.checkBlock cachedStar 0 0 3 3 54 27 = true := by decide +kernel
private theorem p15_3 : FullFour.checkBlock cachedStar 0 0 3 3 81 27 = true := by decide +kernel
private theorem p15_4 : FullFour.checkBlock cachedStar 0 0 3 3 108 27 = true := by decide +kernel
private theorem p15_5 : FullFour.checkBlock cachedStar 0 0 3 3 135 27 = true := by decide +kernel
private theorem p15_6 : FullFour.checkBlock cachedStar 0 0 3 3 162 27 = true := by decide +kernel
private theorem p15_7 : FullFour.checkBlock cachedStar 0 0 3 3 189 27 = true := by decide +kernel
private theorem p15_8 : FullFour.checkBlock cachedStar 0 0 3 3 216 27 = true := by decide +kernel
private theorem p15_9 : FullFour.checkBlock cachedStar 0 0 3 3 243 27 = true := by decide +kernel
private theorem p15_10 : FullFour.checkBlock cachedStar 0 0 3 3 270 27 = true := by decide +kernel
private theorem p15_11 : FullFour.checkBlock cachedStar 0 0 3 3 297 27 = true := by decide +kernel
private theorem p15_12 : FullFour.checkBlock cachedStar 0 0 3 3 324 27 = true := by decide +kernel
private theorem p15_13 : FullFour.checkBlock cachedStar 0 0 3 3 351 27 = true := by decide +kernel
private theorem p15_14 : FullFour.checkBlock cachedStar 0 0 3 3 378 27 = true := by decide +kernel
private theorem p15_15 : FullFour.checkBlock cachedStar 0 0 3 3 405 27 = true := by decide +kernel
private theorem p15_16 : FullFour.checkBlock cachedStar 0 0 3 3 432 27 = true := by decide +kernel
private theorem p15_17 : FullFour.checkBlock cachedStar 0 0 3 3 459 27 = true := by decide +kernel
private theorem p15_18 : FullFour.checkBlock cachedStar 0 0 3 3 486 27 = true := by decide +kernel
private theorem p15_19 : FullFour.checkBlock cachedStar 0 0 3 3 513 27 = true := by decide +kernel
private theorem p15_20 : FullFour.checkBlock cachedStar 0 0 3 3 540 27 = true := by decide +kernel
private theorem p15_21 : FullFour.checkBlock cachedStar 0 0 3 3 567 27 = true := by decide +kernel
private theorem p15_22 : FullFour.checkBlock cachedStar 0 0 3 3 594 27 = true := by decide +kernel
private theorem p15_23 : FullFour.checkBlock cachedStar 0 0 3 3 621 27 = true := by decide +kernel
private theorem p15_24 : FullFour.checkBlock cachedStar 0 0 3 3 648 27 = true := by decide +kernel
private theorem p15_25 : FullFour.checkBlock cachedStar 0 0 3 3 675 27 = true := by decide +kernel
private theorem p15_26 : FullFour.checkBlock cachedStar 0 0 3 3 702 27 = true := by decide +kernel

private theorem p15 : FullFour.checkPalette cachedStar (admit shape) 15 = true := by
  apply FullFour.palette_of_full _ _ 15
  apply FullFour.coverOrientations cachedStar 0 0 3 3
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

private theorem p16 : FullFour.checkPalette cachedStar (admit shape) 16 = true := by decide +kernel
private theorem p17 : FullFour.checkPalette cachedStar (admit shape) 17 = true := by decide +kernel
private theorem p18 : FullFour.checkPalette cachedStar (admit shape) 18 = true := by decide +kernel
private theorem p19 : FullFour.checkPalette cachedStar (admit shape) 19 = true := by decide +kernel
private theorem p20 : FullFour.checkPalette cachedStar (admit shape) 20 = true := by decide +kernel
private theorem p21 : FullFour.checkPalette cachedStar (admit shape) 21 = true := by decide +kernel
private theorem p22 : FullFour.checkPalette cachedStar (admit shape) 22 = true := by decide +kernel
private theorem p23 : FullFour.checkPalette cachedStar (admit shape) 23 = true := by decide +kernel
private theorem p24 : FullFour.checkPalette cachedStar (admit shape) 24 = true := by decide +kernel
private theorem p25 : FullFour.checkPalette cachedStar (admit shape) 25 = true := by decide +kernel
private theorem p26 : FullFour.checkPalette cachedStar (admit shape) 26 = true := by decide +kernel
private theorem p27 : FullFour.checkPalette cachedStar (admit shape) 27 = true := by decide +kernel
private theorem p28 : FullFour.checkPalette cachedStar (admit shape) 28 = true := by decide +kernel
private theorem p29 : FullFour.checkPalette cachedStar (admit shape) 29 = true := by decide +kernel
private theorem p30 : FullFour.checkPalette cachedStar (admit shape) 30 = true := by decide +kernel
private theorem p31 : FullFour.checkPalette cachedStar (admit shape) 31 = true := by decide +kernel
private theorem p32 : FullFour.checkPalette cachedStar (admit shape) 32 = true := by decide +kernel
private theorem p33 : FullFour.checkPalette cachedStar (admit shape) 33 = true := by decide +kernel
private theorem p34 : FullFour.checkPalette cachedStar (admit shape) 34 = true := by decide +kernel
private theorem p35 : FullFour.checkPalette cachedStar (admit shape) 35 = true := by decide +kernel
private theorem p36 : FullFour.checkPalette cachedStar (admit shape) 36 = true := by decide +kernel
private theorem p37 : FullFour.checkPalette cachedStar (admit shape) 37 = true := by decide +kernel
private theorem p38 : FullFour.checkPalette cachedStar (admit shape) 38 = true := by decide +kernel
private theorem p39 : FullFour.checkPalette cachedStar (admit shape) 39 = true := by decide +kernel
private theorem p40 : FullFour.checkPalette cachedStar (admit shape) 40 = true := by decide +kernel
private theorem p41 : FullFour.checkPalette cachedStar (admit shape) 41 = true := by decide +kernel
private theorem p42_0 : FullFour.checkBlock cachedStar 0 2 2 2 0 27 = true := by decide +kernel
private theorem p42_1 : FullFour.checkBlock cachedStar 0 2 2 2 27 27 = true := by decide +kernel
private theorem p42_2 : FullFour.checkBlock cachedStar 0 2 2 2 54 27 = true := by decide +kernel
private theorem p42_3 : FullFour.checkBlock cachedStar 0 2 2 2 81 27 = true := by decide +kernel
private theorem p42_4 : FullFour.checkBlock cachedStar 0 2 2 2 108 27 = true := by decide +kernel
private theorem p42_5 : FullFour.checkBlock cachedStar 0 2 2 2 135 27 = true := by decide +kernel
private theorem p42_6 : FullFour.checkBlock cachedStar 0 2 2 2 162 27 = true := by decide +kernel
private theorem p42_7 : FullFour.checkBlock cachedStar 0 2 2 2 189 27 = true := by decide +kernel
private theorem p42_8 : FullFour.checkBlock cachedStar 0 2 2 2 216 27 = true := by decide +kernel
private theorem p42_9 : FullFour.checkBlock cachedStar 0 2 2 2 243 27 = true := by decide +kernel
private theorem p42_10 : FullFour.checkBlock cachedStar 0 2 2 2 270 27 = true := by decide +kernel
private theorem p42_11 : FullFour.checkBlock cachedStar 0 2 2 2 297 27 = true := by decide +kernel
private theorem p42_12 : FullFour.checkBlock cachedStar 0 2 2 2 324 27 = true := by decide +kernel
private theorem p42_13 : FullFour.checkBlock cachedStar 0 2 2 2 351 27 = true := by decide +kernel
private theorem p42_14 : FullFour.checkBlock cachedStar 0 2 2 2 378 27 = true := by decide +kernel
private theorem p42_15 : FullFour.checkBlock cachedStar 0 2 2 2 405 27 = true := by decide +kernel
private theorem p42_16 : FullFour.checkBlock cachedStar 0 2 2 2 432 27 = true := by decide +kernel
private theorem p42_17 : FullFour.checkBlock cachedStar 0 2 2 2 459 27 = true := by decide +kernel
private theorem p42_18 : FullFour.checkBlock cachedStar 0 2 2 2 486 27 = true := by decide +kernel
private theorem p42_19 : FullFour.checkBlock cachedStar 0 2 2 2 513 27 = true := by decide +kernel
private theorem p42_20 : FullFour.checkBlock cachedStar 0 2 2 2 540 27 = true := by decide +kernel
private theorem p42_21 : FullFour.checkBlock cachedStar 0 2 2 2 567 27 = true := by decide +kernel
private theorem p42_22 : FullFour.checkBlock cachedStar 0 2 2 2 594 27 = true := by decide +kernel
private theorem p42_23 : FullFour.checkBlock cachedStar 0 2 2 2 621 27 = true := by decide +kernel
private theorem p42_24 : FullFour.checkBlock cachedStar 0 2 2 2 648 27 = true := by decide +kernel
private theorem p42_25 : FullFour.checkBlock cachedStar 0 2 2 2 675 27 = true := by decide +kernel
private theorem p42_26 : FullFour.checkBlock cachedStar 0 2 2 2 702 27 = true := by decide +kernel

private theorem p42 : FullFour.checkPalette cachedStar (admit shape) 42 = true := by
  apply FullFour.palette_of_full _ _ 42
  apply FullFour.coverOrientations cachedStar 0 2 2 2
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

private theorem p43_0 : FullFour.checkBlock cachedStar 0 2 2 3 0 27 = true := by decide +kernel
private theorem p43_1 : FullFour.checkBlock cachedStar 0 2 2 3 27 27 = true := by decide +kernel
private theorem p43_2 : FullFour.checkBlock cachedStar 0 2 2 3 54 27 = true := by decide +kernel
private theorem p43_3 : FullFour.checkBlock cachedStar 0 2 2 3 81 27 = true := by decide +kernel
private theorem p43_4 : FullFour.checkBlock cachedStar 0 2 2 3 108 27 = true := by decide +kernel
private theorem p43_5 : FullFour.checkBlock cachedStar 0 2 2 3 135 27 = true := by decide +kernel
private theorem p43_6 : FullFour.checkBlock cachedStar 0 2 2 3 162 27 = true := by decide +kernel
private theorem p43_7 : FullFour.checkBlock cachedStar 0 2 2 3 189 27 = true := by decide +kernel
private theorem p43_8 : FullFour.checkBlock cachedStar 0 2 2 3 216 27 = true := by decide +kernel
private theorem p43_9 : FullFour.checkBlock cachedStar 0 2 2 3 243 27 = true := by decide +kernel
private theorem p43_10 : FullFour.checkBlock cachedStar 0 2 2 3 270 27 = true := by decide +kernel
private theorem p43_11 : FullFour.checkBlock cachedStar 0 2 2 3 297 27 = true := by decide +kernel
private theorem p43_12 : FullFour.checkBlock cachedStar 0 2 2 3 324 27 = true := by decide +kernel
private theorem p43_13 : FullFour.checkBlock cachedStar 0 2 2 3 351 27 = true := by decide +kernel
private theorem p43_14 : FullFour.checkBlock cachedStar 0 2 2 3 378 27 = true := by decide +kernel
private theorem p43_15 : FullFour.checkBlock cachedStar 0 2 2 3 405 27 = true := by decide +kernel
private theorem p43_16 : FullFour.checkBlock cachedStar 0 2 2 3 432 27 = true := by decide +kernel
private theorem p43_17 : FullFour.checkBlock cachedStar 0 2 2 3 459 27 = true := by decide +kernel
private theorem p43_18 : FullFour.checkBlock cachedStar 0 2 2 3 486 27 = true := by decide +kernel
private theorem p43_19 : FullFour.checkBlock cachedStar 0 2 2 3 513 27 = true := by decide +kernel
private theorem p43_20 : FullFour.checkBlock cachedStar 0 2 2 3 540 27 = true := by decide +kernel
private theorem p43_21 : FullFour.checkBlock cachedStar 0 2 2 3 567 27 = true := by decide +kernel
private theorem p43_22 : FullFour.checkBlock cachedStar 0 2 2 3 594 27 = true := by decide +kernel
private theorem p43_23 : FullFour.checkBlock cachedStar 0 2 2 3 621 27 = true := by decide +kernel
private theorem p43_24 : FullFour.checkBlock cachedStar 0 2 2 3 648 27 = true := by decide +kernel
private theorem p43_25 : FullFour.checkBlock cachedStar 0 2 2 3 675 27 = true := by decide +kernel
private theorem p43_26 : FullFour.checkBlock cachedStar 0 2 2 3 702 27 = true := by decide +kernel

private theorem p43 : FullFour.checkPalette cachedStar (admit shape) 43 = true := by
  apply FullFour.palette_of_full _ _ 43
  apply FullFour.coverOrientations cachedStar 0 2 2 3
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

private theorem p44 : FullFour.checkPalette cachedStar (admit shape) 44 = true := by decide +kernel
private theorem p45 : FullFour.checkPalette cachedStar (admit shape) 45 = true := by decide +kernel
private theorem p46 : FullFour.checkPalette cachedStar (admit shape) 46 = true := by decide +kernel
private theorem p47_0 : FullFour.checkBlock cachedStar 0 2 3 3 0 27 = true := by decide +kernel
private theorem p47_1 : FullFour.checkBlock cachedStar 0 2 3 3 27 27 = true := by decide +kernel
private theorem p47_2 : FullFour.checkBlock cachedStar 0 2 3 3 54 27 = true := by decide +kernel
private theorem p47_3 : FullFour.checkBlock cachedStar 0 2 3 3 81 27 = true := by decide +kernel
private theorem p47_4 : FullFour.checkBlock cachedStar 0 2 3 3 108 27 = true := by decide +kernel
private theorem p47_5 : FullFour.checkBlock cachedStar 0 2 3 3 135 27 = true := by decide +kernel
private theorem p47_6 : FullFour.checkBlock cachedStar 0 2 3 3 162 27 = true := by decide +kernel
private theorem p47_7 : FullFour.checkBlock cachedStar 0 2 3 3 189 27 = true := by decide +kernel
private theorem p47_8 : FullFour.checkBlock cachedStar 0 2 3 3 216 27 = true := by decide +kernel
private theorem p47_9 : FullFour.checkBlock cachedStar 0 2 3 3 243 27 = true := by decide +kernel
private theorem p47_10 : FullFour.checkBlock cachedStar 0 2 3 3 270 27 = true := by decide +kernel
private theorem p47_11 : FullFour.checkBlock cachedStar 0 2 3 3 297 27 = true := by decide +kernel
private theorem p47_12 : FullFour.checkBlock cachedStar 0 2 3 3 324 27 = true := by decide +kernel
private theorem p47_13 : FullFour.checkBlock cachedStar 0 2 3 3 351 27 = true := by decide +kernel
private theorem p47_14 : FullFour.checkBlock cachedStar 0 2 3 3 378 27 = true := by decide +kernel
private theorem p47_15 : FullFour.checkBlock cachedStar 0 2 3 3 405 27 = true := by decide +kernel
private theorem p47_16 : FullFour.checkBlock cachedStar 0 2 3 3 432 27 = true := by decide +kernel
private theorem p47_17 : FullFour.checkBlock cachedStar 0 2 3 3 459 27 = true := by decide +kernel
private theorem p47_18 : FullFour.checkBlock cachedStar 0 2 3 3 486 27 = true := by decide +kernel
private theorem p47_19 : FullFour.checkBlock cachedStar 0 2 3 3 513 27 = true := by decide +kernel
private theorem p47_20 : FullFour.checkBlock cachedStar 0 2 3 3 540 27 = true := by decide +kernel
private theorem p47_21 : FullFour.checkBlock cachedStar 0 2 3 3 567 27 = true := by decide +kernel
private theorem p47_22 : FullFour.checkBlock cachedStar 0 2 3 3 594 27 = true := by decide +kernel
private theorem p47_23 : FullFour.checkBlock cachedStar 0 2 3 3 621 27 = true := by decide +kernel
private theorem p47_24 : FullFour.checkBlock cachedStar 0 2 3 3 648 27 = true := by decide +kernel
private theorem p47_25 : FullFour.checkBlock cachedStar 0 2 3 3 675 27 = true := by decide +kernel
private theorem p47_26 : FullFour.checkBlock cachedStar 0 2 3 3 702 27 = true := by decide +kernel

private theorem p47 : FullFour.checkPalette cachedStar (admit shape) 47 = true := by
  apply FullFour.palette_of_full _ _ 47
  apply FullFour.coverOrientations cachedStar 0 2 3 3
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

private theorem p48 : FullFour.checkPalette cachedStar (admit shape) 48 = true := by decide +kernel
private theorem p49 : FullFour.checkPalette cachedStar (admit shape) 49 = true := by decide +kernel
private theorem p50 : FullFour.checkPalette cachedStar (admit shape) 50 = true := by decide +kernel
private theorem p51 : FullFour.checkPalette cachedStar (admit shape) 51 = true := by decide +kernel
private theorem p52 : FullFour.checkPalette cachedStar (admit shape) 52 = true := by decide +kernel
private theorem p53 : FullFour.checkPalette cachedStar (admit shape) 53 = true := by decide +kernel
private theorem p54 : FullFour.checkPalette cachedStar (admit shape) 54 = true := by decide +kernel
private theorem p55 : FullFour.checkPalette cachedStar (admit shape) 55 = true := by decide +kernel
private theorem p56 : FullFour.checkPalette cachedStar (admit shape) 56 = true := by decide +kernel
private theorem p57 : FullFour.checkPalette cachedStar (admit shape) 57 = true := by decide +kernel
private theorem p58 : FullFour.checkPalette cachedStar (admit shape) 58 = true := by decide +kernel
private theorem p59 : FullFour.checkPalette cachedStar (admit shape) 59 = true := by decide +kernel
private theorem p60 : FullFour.checkPalette cachedStar (admit shape) 60 = true := by decide +kernel
private theorem p61 : FullFour.checkPalette cachedStar (admit shape) 61 = true := by decide +kernel
private theorem p62 : FullFour.checkPalette cachedStar (admit shape) 62 = true := by decide +kernel
private theorem p63_0 : FullFour.checkBlock cachedStar 0 3 3 3 0 27 = true := by decide +kernel
private theorem p63_1 : FullFour.checkBlock cachedStar 0 3 3 3 27 27 = true := by decide +kernel
private theorem p63_2 : FullFour.checkBlock cachedStar 0 3 3 3 54 27 = true := by decide +kernel
private theorem p63_3 : FullFour.checkBlock cachedStar 0 3 3 3 81 27 = true := by decide +kernel
private theorem p63_4 : FullFour.checkBlock cachedStar 0 3 3 3 108 27 = true := by decide +kernel
private theorem p63_5 : FullFour.checkBlock cachedStar 0 3 3 3 135 27 = true := by decide +kernel
private theorem p63_6 : FullFour.checkBlock cachedStar 0 3 3 3 162 27 = true := by decide +kernel
private theorem p63_7 : FullFour.checkBlock cachedStar 0 3 3 3 189 27 = true := by decide +kernel
private theorem p63_8 : FullFour.checkBlock cachedStar 0 3 3 3 216 27 = true := by decide +kernel
private theorem p63_9 : FullFour.checkBlock cachedStar 0 3 3 3 243 27 = true := by decide +kernel
private theorem p63_10 : FullFour.checkBlock cachedStar 0 3 3 3 270 27 = true := by decide +kernel
private theorem p63_11 : FullFour.checkBlock cachedStar 0 3 3 3 297 27 = true := by decide +kernel
private theorem p63_12 : FullFour.checkBlock cachedStar 0 3 3 3 324 27 = true := by decide +kernel
private theorem p63_13 : FullFour.checkBlock cachedStar 0 3 3 3 351 27 = true := by decide +kernel
private theorem p63_14 : FullFour.checkBlock cachedStar 0 3 3 3 378 27 = true := by decide +kernel
private theorem p63_15 : FullFour.checkBlock cachedStar 0 3 3 3 405 27 = true := by decide +kernel
private theorem p63_16 : FullFour.checkBlock cachedStar 0 3 3 3 432 27 = true := by decide +kernel
private theorem p63_17 : FullFour.checkBlock cachedStar 0 3 3 3 459 27 = true := by decide +kernel
private theorem p63_18 : FullFour.checkBlock cachedStar 0 3 3 3 486 27 = true := by decide +kernel
private theorem p63_19 : FullFour.checkBlock cachedStar 0 3 3 3 513 27 = true := by decide +kernel
private theorem p63_20 : FullFour.checkBlock cachedStar 0 3 3 3 540 27 = true := by decide +kernel
private theorem p63_21 : FullFour.checkBlock cachedStar 0 3 3 3 567 27 = true := by decide +kernel
private theorem p63_22 : FullFour.checkBlock cachedStar 0 3 3 3 594 27 = true := by decide +kernel
private theorem p63_23 : FullFour.checkBlock cachedStar 0 3 3 3 621 27 = true := by decide +kernel
private theorem p63_24 : FullFour.checkBlock cachedStar 0 3 3 3 648 27 = true := by decide +kernel
private theorem p63_25 : FullFour.checkBlock cachedStar 0 3 3 3 675 27 = true := by decide +kernel
private theorem p63_26 : FullFour.checkBlock cachedStar 0 3 3 3 702 27 = true := by decide +kernel

private theorem p63 : FullFour.checkPalette cachedStar (admit shape) 63 = true := by
  apply FullFour.palette_of_full _ _ 63
  apply FullFour.coverOrientations cachedStar 0 3 3 3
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

private theorem p64 : FullFour.checkPalette cachedStar (admit shape) 64 = true := by decide +kernel
private theorem p65 : FullFour.checkPalette cachedStar (admit shape) 65 = true := by decide +kernel
private theorem p66 : FullFour.checkPalette cachedStar (admit shape) 66 = true := by decide +kernel
private theorem p67 : FullFour.checkPalette cachedStar (admit shape) 67 = true := by decide +kernel
private theorem p68 : FullFour.checkPalette cachedStar (admit shape) 68 = true := by decide +kernel
private theorem p69 : FullFour.checkPalette cachedStar (admit shape) 69 = true := by decide +kernel
private theorem p70 : FullFour.checkPalette cachedStar (admit shape) 70 = true := by decide +kernel
private theorem p71 : FullFour.checkPalette cachedStar (admit shape) 71 = true := by decide +kernel
private theorem p72 : FullFour.checkPalette cachedStar (admit shape) 72 = true := by decide +kernel
private theorem p73 : FullFour.checkPalette cachedStar (admit shape) 73 = true := by decide +kernel
private theorem p74 : FullFour.checkPalette cachedStar (admit shape) 74 = true := by decide +kernel
private theorem p75 : FullFour.checkPalette cachedStar (admit shape) 75 = true := by decide +kernel
private theorem p76 : FullFour.checkPalette cachedStar (admit shape) 76 = true := by decide +kernel
private theorem p77 : FullFour.checkPalette cachedStar (admit shape) 77 = true := by decide +kernel
private theorem p78 : FullFour.checkPalette cachedStar (admit shape) 78 = true := by decide +kernel
private theorem p79 : FullFour.checkPalette cachedStar (admit shape) 79 = true := by decide +kernel
private theorem p80 : FullFour.checkPalette cachedStar (admit shape) 80 = true := by decide +kernel
private theorem p81 : FullFour.checkPalette cachedStar (admit shape) 81 = true := by decide +kernel
private theorem p82 : FullFour.checkPalette cachedStar (admit shape) 82 = true := by decide +kernel
private theorem p83 : FullFour.checkPalette cachedStar (admit shape) 83 = true := by decide +kernel
private theorem p84 : FullFour.checkPalette cachedStar (admit shape) 84 = true := by decide +kernel
private theorem p85 : FullFour.checkPalette cachedStar (admit shape) 85 = true := by decide +kernel
private theorem p86 : FullFour.checkPalette cachedStar (admit shape) 86 = true := by decide +kernel
private theorem p87 : FullFour.checkPalette cachedStar (admit shape) 87 = true := by decide +kernel
private theorem p88 : FullFour.checkPalette cachedStar (admit shape) 88 = true := by decide +kernel
private theorem p89 : FullFour.checkPalette cachedStar (admit shape) 89 = true := by decide +kernel
private theorem p90 : FullFour.checkPalette cachedStar (admit shape) 90 = true := by decide +kernel
private theorem p91 : FullFour.checkPalette cachedStar (admit shape) 91 = true := by decide +kernel
private theorem p92 : FullFour.checkPalette cachedStar (admit shape) 92 = true := by decide +kernel
private theorem p93 : FullFour.checkPalette cachedStar (admit shape) 93 = true := by decide +kernel
private theorem p94 : FullFour.checkPalette cachedStar (admit shape) 94 = true := by decide +kernel
private theorem p95 : FullFour.checkPalette cachedStar (admit shape) 95 = true := by decide +kernel
private theorem p96 : FullFour.checkPalette cachedStar (admit shape) 96 = true := by decide +kernel
private theorem p97 : FullFour.checkPalette cachedStar (admit shape) 97 = true := by decide +kernel
private theorem p98 : FullFour.checkPalette cachedStar (admit shape) 98 = true := by decide +kernel
private theorem p99 : FullFour.checkPalette cachedStar (admit shape) 99 = true := by decide +kernel
private theorem p100 : FullFour.checkPalette cachedStar (admit shape) 100 = true := by decide +kernel
private theorem p101 : FullFour.checkPalette cachedStar (admit shape) 101 = true := by decide +kernel
private theorem p102 : FullFour.checkPalette cachedStar (admit shape) 102 = true := by decide +kernel
private theorem p103 : FullFour.checkPalette cachedStar (admit shape) 103 = true := by decide +kernel
private theorem p104 : FullFour.checkPalette cachedStar (admit shape) 104 = true := by decide +kernel
private theorem p105 : FullFour.checkPalette cachedStar (admit shape) 105 = true := by decide +kernel
private theorem p106 : FullFour.checkPalette cachedStar (admit shape) 106 = true := by decide +kernel
private theorem p107 : FullFour.checkPalette cachedStar (admit shape) 107 = true := by decide +kernel
private theorem p108 : FullFour.checkPalette cachedStar (admit shape) 108 = true := by decide +kernel
private theorem p109 : FullFour.checkPalette cachedStar (admit shape) 109 = true := by decide +kernel
private theorem p110 : FullFour.checkPalette cachedStar (admit shape) 110 = true := by decide +kernel
private theorem p111 : FullFour.checkPalette cachedStar (admit shape) 111 = true := by decide +kernel
private theorem p112 : FullFour.checkPalette cachedStar (admit shape) 112 = true := by decide +kernel
private theorem p113 : FullFour.checkPalette cachedStar (admit shape) 113 = true := by decide +kernel
private theorem p114 : FullFour.checkPalette cachedStar (admit shape) 114 = true := by decide +kernel
private theorem p115 : FullFour.checkPalette cachedStar (admit shape) 115 = true := by decide +kernel
private theorem p116 : FullFour.checkPalette cachedStar (admit shape) 116 = true := by decide +kernel
private theorem p117 : FullFour.checkPalette cachedStar (admit shape) 117 = true := by decide +kernel
private theorem p118 : FullFour.checkPalette cachedStar (admit shape) 118 = true := by decide +kernel
private theorem p119 : FullFour.checkPalette cachedStar (admit shape) 119 = true := by decide +kernel
private theorem p120 : FullFour.checkPalette cachedStar (admit shape) 120 = true := by decide +kernel
private theorem p121 : FullFour.checkPalette cachedStar (admit shape) 121 = true := by decide +kernel
private theorem p122 : FullFour.checkPalette cachedStar (admit shape) 122 = true := by decide +kernel
private theorem p123 : FullFour.checkPalette cachedStar (admit shape) 123 = true := by decide +kernel
private theorem p124 : FullFour.checkPalette cachedStar (admit shape) 124 = true := by decide +kernel
private theorem p125 : FullFour.checkPalette cachedStar (admit shape) 125 = true := by decide +kernel
private theorem p126 : FullFour.checkPalette cachedStar (admit shape) 126 = true := by decide +kernel
private theorem p127 : FullFour.checkPalette cachedStar (admit shape) 127 = true := by decide +kernel
private theorem p128 : FullFour.checkPalette cachedStar (admit shape) 128 = true := by decide +kernel
private theorem p129 : FullFour.checkPalette cachedStar (admit shape) 129 = true := by decide +kernel
private theorem p130 : FullFour.checkPalette cachedStar (admit shape) 130 = true := by decide +kernel
private theorem p131 : FullFour.checkPalette cachedStar (admit shape) 131 = true := by decide +kernel
private theorem p132 : FullFour.checkPalette cachedStar (admit shape) 132 = true := by decide +kernel
private theorem p133 : FullFour.checkPalette cachedStar (admit shape) 133 = true := by decide +kernel
private theorem p134 : FullFour.checkPalette cachedStar (admit shape) 134 = true := by decide +kernel
private theorem p135 : FullFour.checkPalette cachedStar (admit shape) 135 = true := by decide +kernel
private theorem p136 : FullFour.checkPalette cachedStar (admit shape) 136 = true := by decide +kernel
private theorem p137 : FullFour.checkPalette cachedStar (admit shape) 137 = true := by decide +kernel
private theorem p138 : FullFour.checkPalette cachedStar (admit shape) 138 = true := by decide +kernel
private theorem p139 : FullFour.checkPalette cachedStar (admit shape) 139 = true := by decide +kernel
private theorem p140 : FullFour.checkPalette cachedStar (admit shape) 140 = true := by decide +kernel
private theorem p141 : FullFour.checkPalette cachedStar (admit shape) 141 = true := by decide +kernel
private theorem p142 : FullFour.checkPalette cachedStar (admit shape) 142 = true := by decide +kernel
private theorem p143 : FullFour.checkPalette cachedStar (admit shape) 143 = true := by decide +kernel
private theorem p144 : FullFour.checkPalette cachedStar (admit shape) 144 = true := by decide +kernel
private theorem p145 : FullFour.checkPalette cachedStar (admit shape) 145 = true := by decide +kernel
private theorem p146 : FullFour.checkPalette cachedStar (admit shape) 146 = true := by decide +kernel
private theorem p147 : FullFour.checkPalette cachedStar (admit shape) 147 = true := by decide +kernel
private theorem p148 : FullFour.checkPalette cachedStar (admit shape) 148 = true := by decide +kernel
private theorem p149 : FullFour.checkPalette cachedStar (admit shape) 149 = true := by decide +kernel
private theorem p150 : FullFour.checkPalette cachedStar (admit shape) 150 = true := by decide +kernel
private theorem p151 : FullFour.checkPalette cachedStar (admit shape) 151 = true := by decide +kernel
private theorem p152 : FullFour.checkPalette cachedStar (admit shape) 152 = true := by decide +kernel
private theorem p153 : FullFour.checkPalette cachedStar (admit shape) 153 = true := by decide +kernel
private theorem p154 : FullFour.checkPalette cachedStar (admit shape) 154 = true := by decide +kernel
private theorem p155 : FullFour.checkPalette cachedStar (admit shape) 155 = true := by decide +kernel
private theorem p156 : FullFour.checkPalette cachedStar (admit shape) 156 = true := by decide +kernel
private theorem p157 : FullFour.checkPalette cachedStar (admit shape) 157 = true := by decide +kernel
private theorem p158 : FullFour.checkPalette cachedStar (admit shape) 158 = true := by decide +kernel
private theorem p159 : FullFour.checkPalette cachedStar (admit shape) 159 = true := by decide +kernel
private theorem p160 : FullFour.checkPalette cachedStar (admit shape) 160 = true := by decide +kernel
private theorem p161 : FullFour.checkPalette cachedStar (admit shape) 161 = true := by decide +kernel
private theorem p162 : FullFour.checkPalette cachedStar (admit shape) 162 = true := by decide +kernel
private theorem p163 : FullFour.checkPalette cachedStar (admit shape) 163 = true := by decide +kernel
private theorem p164 : FullFour.checkPalette cachedStar (admit shape) 164 = true := by decide +kernel
private theorem p165 : FullFour.checkPalette cachedStar (admit shape) 165 = true := by decide +kernel
private theorem p166 : FullFour.checkPalette cachedStar (admit shape) 166 = true := by decide +kernel
private theorem p167 : FullFour.checkPalette cachedStar (admit shape) 167 = true := by decide +kernel
private theorem p168 : FullFour.checkPalette cachedStar (admit shape) 168 = true := by decide +kernel
private theorem p169 : FullFour.checkPalette cachedStar (admit shape) 169 = true := by decide +kernel
private theorem p170_0 : FullFour.checkBlock cachedStar 2 2 2 2 0 27 = true := by decide +kernel
private theorem p170_1 : FullFour.checkBlock cachedStar 2 2 2 2 27 27 = true := by decide +kernel
private theorem p170_2 : FullFour.checkBlock cachedStar 2 2 2 2 54 27 = true := by decide +kernel
private theorem p170_3 : FullFour.checkBlock cachedStar 2 2 2 2 81 27 = true := by decide +kernel
private theorem p170_4 : FullFour.checkBlock cachedStar 2 2 2 2 108 27 = true := by decide +kernel
private theorem p170_5 : FullFour.checkBlock cachedStar 2 2 2 2 135 27 = true := by decide +kernel
private theorem p170_6 : FullFour.checkBlock cachedStar 2 2 2 2 162 27 = true := by decide +kernel
private theorem p170_7 : FullFour.checkBlock cachedStar 2 2 2 2 189 27 = true := by decide +kernel
private theorem p170_8 : FullFour.checkBlock cachedStar 2 2 2 2 216 27 = true := by decide +kernel
private theorem p170_9 : FullFour.checkBlock cachedStar 2 2 2 2 243 27 = true := by decide +kernel
private theorem p170_10 : FullFour.checkBlock cachedStar 2 2 2 2 270 27 = true := by decide +kernel
private theorem p170_11 : FullFour.checkBlock cachedStar 2 2 2 2 297 27 = true := by decide +kernel
private theorem p170_12 : FullFour.checkBlock cachedStar 2 2 2 2 324 27 = true := by decide +kernel
private theorem p170_13 : FullFour.checkBlock cachedStar 2 2 2 2 351 27 = true := by decide +kernel
private theorem p170_14 : FullFour.checkBlock cachedStar 2 2 2 2 378 27 = true := by decide +kernel
private theorem p170_15 : FullFour.checkBlock cachedStar 2 2 2 2 405 27 = true := by decide +kernel
private theorem p170_16 : FullFour.checkBlock cachedStar 2 2 2 2 432 27 = true := by decide +kernel
private theorem p170_17 : FullFour.checkBlock cachedStar 2 2 2 2 459 27 = true := by decide +kernel
private theorem p170_18 : FullFour.checkBlock cachedStar 2 2 2 2 486 27 = true := by decide +kernel
private theorem p170_19 : FullFour.checkBlock cachedStar 2 2 2 2 513 27 = true := by decide +kernel
private theorem p170_20 : FullFour.checkBlock cachedStar 2 2 2 2 540 27 = true := by decide +kernel
private theorem p170_21 : FullFour.checkBlock cachedStar 2 2 2 2 567 27 = true := by decide +kernel
private theorem p170_22 : FullFour.checkBlock cachedStar 2 2 2 2 594 27 = true := by decide +kernel
private theorem p170_23 : FullFour.checkBlock cachedStar 2 2 2 2 621 27 = true := by decide +kernel
private theorem p170_24 : FullFour.checkBlock cachedStar 2 2 2 2 648 27 = true := by decide +kernel
private theorem p170_25 : FullFour.checkBlock cachedStar 2 2 2 2 675 27 = true := by decide +kernel
private theorem p170_26 : FullFour.checkBlock cachedStar 2 2 2 2 702 27 = true := by decide +kernel

private theorem p170 : FullFour.checkPalette cachedStar (admit shape) 170 = true := by
  apply FullFour.palette_of_full _ _ 170
  apply FullFour.coverOrientations cachedStar 2 2 2 2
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

private theorem p171_0 : FullFour.checkBlock cachedStar 2 2 2 3 0 27 = true := by decide +kernel
private theorem p171_1 : FullFour.checkBlock cachedStar 2 2 2 3 27 27 = true := by decide +kernel
private theorem p171_2 : FullFour.checkBlock cachedStar 2 2 2 3 54 27 = true := by decide +kernel
private theorem p171_3 : FullFour.checkBlock cachedStar 2 2 2 3 81 27 = true := by decide +kernel
private theorem p171_4 : FullFour.checkBlock cachedStar 2 2 2 3 108 27 = true := by decide +kernel
private theorem p171_5 : FullFour.checkBlock cachedStar 2 2 2 3 135 27 = true := by decide +kernel
private theorem p171_6 : FullFour.checkBlock cachedStar 2 2 2 3 162 27 = true := by decide +kernel
private theorem p171_7 : FullFour.checkBlock cachedStar 2 2 2 3 189 27 = true := by decide +kernel
private theorem p171_8 : FullFour.checkBlock cachedStar 2 2 2 3 216 27 = true := by decide +kernel
private theorem p171_9 : FullFour.checkBlock cachedStar 2 2 2 3 243 27 = true := by decide +kernel
private theorem p171_10 : FullFour.checkBlock cachedStar 2 2 2 3 270 27 = true := by decide +kernel
private theorem p171_11 : FullFour.checkBlock cachedStar 2 2 2 3 297 27 = true := by decide +kernel
private theorem p171_12 : FullFour.checkBlock cachedStar 2 2 2 3 324 27 = true := by decide +kernel
private theorem p171_13 : FullFour.checkBlock cachedStar 2 2 2 3 351 27 = true := by decide +kernel
private theorem p171_14 : FullFour.checkBlock cachedStar 2 2 2 3 378 27 = true := by decide +kernel
private theorem p171_15 : FullFour.checkBlock cachedStar 2 2 2 3 405 27 = true := by decide +kernel
private theorem p171_16 : FullFour.checkBlock cachedStar 2 2 2 3 432 27 = true := by decide +kernel
private theorem p171_17 : FullFour.checkBlock cachedStar 2 2 2 3 459 27 = true := by decide +kernel
private theorem p171_18 : FullFour.checkBlock cachedStar 2 2 2 3 486 27 = true := by decide +kernel
private theorem p171_19 : FullFour.checkBlock cachedStar 2 2 2 3 513 27 = true := by decide +kernel
private theorem p171_20 : FullFour.checkBlock cachedStar 2 2 2 3 540 27 = true := by decide +kernel
private theorem p171_21 : FullFour.checkBlock cachedStar 2 2 2 3 567 27 = true := by decide +kernel
private theorem p171_22 : FullFour.checkBlock cachedStar 2 2 2 3 594 27 = true := by decide +kernel
private theorem p171_23 : FullFour.checkBlock cachedStar 2 2 2 3 621 27 = true := by decide +kernel
private theorem p171_24 : FullFour.checkBlock cachedStar 2 2 2 3 648 27 = true := by decide +kernel
private theorem p171_25 : FullFour.checkBlock cachedStar 2 2 2 3 675 27 = true := by decide +kernel
private theorem p171_26 : FullFour.checkBlock cachedStar 2 2 2 3 702 27 = true := by decide +kernel

private theorem p171 : FullFour.checkPalette cachedStar (admit shape) 171 = true := by
  apply FullFour.palette_of_full _ _ 171
  apply FullFour.coverOrientations cachedStar 2 2 2 3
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

private theorem p172 : FullFour.checkPalette cachedStar (admit shape) 172 = true := by decide +kernel
private theorem p173 : FullFour.checkPalette cachedStar (admit shape) 173 = true := by decide +kernel
private theorem p174 : FullFour.checkPalette cachedStar (admit shape) 174 = true := by decide +kernel
private theorem p175_0 : FullFour.checkBlock cachedStar 2 2 3 3 0 27 = true := by decide +kernel
private theorem p175_1 : FullFour.checkBlock cachedStar 2 2 3 3 27 27 = true := by decide +kernel
private theorem p175_2 : FullFour.checkBlock cachedStar 2 2 3 3 54 27 = true := by decide +kernel
private theorem p175_3 : FullFour.checkBlock cachedStar 2 2 3 3 81 27 = true := by decide +kernel
private theorem p175_4 : FullFour.checkBlock cachedStar 2 2 3 3 108 27 = true := by decide +kernel
private theorem p175_5 : FullFour.checkBlock cachedStar 2 2 3 3 135 27 = true := by decide +kernel
private theorem p175_6 : FullFour.checkBlock cachedStar 2 2 3 3 162 27 = true := by decide +kernel
private theorem p175_7 : FullFour.checkBlock cachedStar 2 2 3 3 189 27 = true := by decide +kernel
private theorem p175_8 : FullFour.checkBlock cachedStar 2 2 3 3 216 27 = true := by decide +kernel
private theorem p175_9 : FullFour.checkBlock cachedStar 2 2 3 3 243 27 = true := by decide +kernel
private theorem p175_10 : FullFour.checkBlock cachedStar 2 2 3 3 270 27 = true := by decide +kernel
private theorem p175_11 : FullFour.checkBlock cachedStar 2 2 3 3 297 27 = true := by decide +kernel
private theorem p175_12 : FullFour.checkBlock cachedStar 2 2 3 3 324 27 = true := by decide +kernel
private theorem p175_13 : FullFour.checkBlock cachedStar 2 2 3 3 351 27 = true := by decide +kernel
private theorem p175_14 : FullFour.checkBlock cachedStar 2 2 3 3 378 27 = true := by decide +kernel
private theorem p175_15 : FullFour.checkBlock cachedStar 2 2 3 3 405 27 = true := by decide +kernel
private theorem p175_16 : FullFour.checkBlock cachedStar 2 2 3 3 432 27 = true := by decide +kernel
private theorem p175_17 : FullFour.checkBlock cachedStar 2 2 3 3 459 27 = true := by decide +kernel
private theorem p175_18 : FullFour.checkBlock cachedStar 2 2 3 3 486 27 = true := by decide +kernel
private theorem p175_19 : FullFour.checkBlock cachedStar 2 2 3 3 513 27 = true := by decide +kernel
private theorem p175_20 : FullFour.checkBlock cachedStar 2 2 3 3 540 27 = true := by decide +kernel
private theorem p175_21 : FullFour.checkBlock cachedStar 2 2 3 3 567 27 = true := by decide +kernel
private theorem p175_22 : FullFour.checkBlock cachedStar 2 2 3 3 594 27 = true := by decide +kernel
private theorem p175_23 : FullFour.checkBlock cachedStar 2 2 3 3 621 27 = true := by decide +kernel
private theorem p175_24 : FullFour.checkBlock cachedStar 2 2 3 3 648 27 = true := by decide +kernel
private theorem p175_25 : FullFour.checkBlock cachedStar 2 2 3 3 675 27 = true := by decide +kernel
private theorem p175_26 : FullFour.checkBlock cachedStar 2 2 3 3 702 27 = true := by decide +kernel

private theorem p175 : FullFour.checkPalette cachedStar (admit shape) 175 = true := by
  apply FullFour.palette_of_full _ _ 175
  apply FullFour.coverOrientations cachedStar 2 2 3 3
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

private theorem p176 : FullFour.checkPalette cachedStar (admit shape) 176 = true := by decide +kernel
private theorem p177 : FullFour.checkPalette cachedStar (admit shape) 177 = true := by decide +kernel
private theorem p178 : FullFour.checkPalette cachedStar (admit shape) 178 = true := by decide +kernel
private theorem p179 : FullFour.checkPalette cachedStar (admit shape) 179 = true := by decide +kernel
private theorem p180 : FullFour.checkPalette cachedStar (admit shape) 180 = true := by decide +kernel
private theorem p181 : FullFour.checkPalette cachedStar (admit shape) 181 = true := by decide +kernel
private theorem p182 : FullFour.checkPalette cachedStar (admit shape) 182 = true := by decide +kernel
private theorem p183 : FullFour.checkPalette cachedStar (admit shape) 183 = true := by decide +kernel
private theorem p184 : FullFour.checkPalette cachedStar (admit shape) 184 = true := by decide +kernel
private theorem p185 : FullFour.checkPalette cachedStar (admit shape) 185 = true := by decide +kernel
private theorem p186 : FullFour.checkPalette cachedStar (admit shape) 186 = true := by decide +kernel
private theorem p187 : FullFour.checkPalette cachedStar (admit shape) 187 = true := by decide +kernel
private theorem p188 : FullFour.checkPalette cachedStar (admit shape) 188 = true := by decide +kernel
private theorem p189 : FullFour.checkPalette cachedStar (admit shape) 189 = true := by decide +kernel
private theorem p190 : FullFour.checkPalette cachedStar (admit shape) 190 = true := by decide +kernel
private theorem p191_0 : FullFour.checkBlock cachedStar 2 3 3 3 0 27 = true := by decide +kernel
private theorem p191_1 : FullFour.checkBlock cachedStar 2 3 3 3 27 27 = true := by decide +kernel
private theorem p191_2 : FullFour.checkBlock cachedStar 2 3 3 3 54 27 = true := by decide +kernel
private theorem p191_3 : FullFour.checkBlock cachedStar 2 3 3 3 81 27 = true := by decide +kernel
private theorem p191_4 : FullFour.checkBlock cachedStar 2 3 3 3 108 27 = true := by decide +kernel
private theorem p191_5 : FullFour.checkBlock cachedStar 2 3 3 3 135 27 = true := by decide +kernel
private theorem p191_6 : FullFour.checkBlock cachedStar 2 3 3 3 162 27 = true := by decide +kernel
private theorem p191_7 : FullFour.checkBlock cachedStar 2 3 3 3 189 27 = true := by decide +kernel
private theorem p191_8 : FullFour.checkBlock cachedStar 2 3 3 3 216 27 = true := by decide +kernel
private theorem p191_9 : FullFour.checkBlock cachedStar 2 3 3 3 243 27 = true := by decide +kernel
private theorem p191_10 : FullFour.checkBlock cachedStar 2 3 3 3 270 27 = true := by decide +kernel
private theorem p191_11 : FullFour.checkBlock cachedStar 2 3 3 3 297 27 = true := by decide +kernel
private theorem p191_12 : FullFour.checkBlock cachedStar 2 3 3 3 324 27 = true := by decide +kernel
private theorem p191_13 : FullFour.checkBlock cachedStar 2 3 3 3 351 27 = true := by decide +kernel
private theorem p191_14 : FullFour.checkBlock cachedStar 2 3 3 3 378 27 = true := by decide +kernel
private theorem p191_15 : FullFour.checkBlock cachedStar 2 3 3 3 405 27 = true := by decide +kernel
private theorem p191_16 : FullFour.checkBlock cachedStar 2 3 3 3 432 27 = true := by decide +kernel
private theorem p191_17 : FullFour.checkBlock cachedStar 2 3 3 3 459 27 = true := by decide +kernel
private theorem p191_18 : FullFour.checkBlock cachedStar 2 3 3 3 486 27 = true := by decide +kernel
private theorem p191_19 : FullFour.checkBlock cachedStar 2 3 3 3 513 27 = true := by decide +kernel
private theorem p191_20 : FullFour.checkBlock cachedStar 2 3 3 3 540 27 = true := by decide +kernel
private theorem p191_21 : FullFour.checkBlock cachedStar 2 3 3 3 567 27 = true := by decide +kernel
private theorem p191_22 : FullFour.checkBlock cachedStar 2 3 3 3 594 27 = true := by decide +kernel
private theorem p191_23 : FullFour.checkBlock cachedStar 2 3 3 3 621 27 = true := by decide +kernel
private theorem p191_24 : FullFour.checkBlock cachedStar 2 3 3 3 648 27 = true := by decide +kernel
private theorem p191_25 : FullFour.checkBlock cachedStar 2 3 3 3 675 27 = true := by decide +kernel
private theorem p191_26 : FullFour.checkBlock cachedStar 2 3 3 3 702 27 = true := by decide +kernel

private theorem p191 : FullFour.checkPalette cachedStar (admit shape) 191 = true := by
  apply FullFour.palette_of_full _ _ 191
  apply FullFour.coverOrientations cachedStar 2 3 3 3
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

private theorem p192 : FullFour.checkPalette cachedStar (admit shape) 192 = true := by decide +kernel
private theorem p193 : FullFour.checkPalette cachedStar (admit shape) 193 = true := by decide +kernel
private theorem p194 : FullFour.checkPalette cachedStar (admit shape) 194 = true := by decide +kernel
private theorem p195 : FullFour.checkPalette cachedStar (admit shape) 195 = true := by decide +kernel
private theorem p196 : FullFour.checkPalette cachedStar (admit shape) 196 = true := by decide +kernel
private theorem p197 : FullFour.checkPalette cachedStar (admit shape) 197 = true := by decide +kernel
private theorem p198 : FullFour.checkPalette cachedStar (admit shape) 198 = true := by decide +kernel
private theorem p199 : FullFour.checkPalette cachedStar (admit shape) 199 = true := by decide +kernel
private theorem p200 : FullFour.checkPalette cachedStar (admit shape) 200 = true := by decide +kernel
private theorem p201 : FullFour.checkPalette cachedStar (admit shape) 201 = true := by decide +kernel
private theorem p202 : FullFour.checkPalette cachedStar (admit shape) 202 = true := by decide +kernel
private theorem p203 : FullFour.checkPalette cachedStar (admit shape) 203 = true := by decide +kernel
private theorem p204 : FullFour.checkPalette cachedStar (admit shape) 204 = true := by decide +kernel
private theorem p205 : FullFour.checkPalette cachedStar (admit shape) 205 = true := by decide +kernel
private theorem p206 : FullFour.checkPalette cachedStar (admit shape) 206 = true := by decide +kernel
private theorem p207 : FullFour.checkPalette cachedStar (admit shape) 207 = true := by decide +kernel
private theorem p208 : FullFour.checkPalette cachedStar (admit shape) 208 = true := by decide +kernel
private theorem p209 : FullFour.checkPalette cachedStar (admit shape) 209 = true := by decide +kernel
private theorem p210 : FullFour.checkPalette cachedStar (admit shape) 210 = true := by decide +kernel
private theorem p211 : FullFour.checkPalette cachedStar (admit shape) 211 = true := by decide +kernel
private theorem p212 : FullFour.checkPalette cachedStar (admit shape) 212 = true := by decide +kernel
private theorem p213 : FullFour.checkPalette cachedStar (admit shape) 213 = true := by decide +kernel
private theorem p214 : FullFour.checkPalette cachedStar (admit shape) 214 = true := by decide +kernel
private theorem p215 : FullFour.checkPalette cachedStar (admit shape) 215 = true := by decide +kernel
private theorem p216 : FullFour.checkPalette cachedStar (admit shape) 216 = true := by decide +kernel
private theorem p217 : FullFour.checkPalette cachedStar (admit shape) 217 = true := by decide +kernel
private theorem p218 : FullFour.checkPalette cachedStar (admit shape) 218 = true := by decide +kernel
private theorem p219 : FullFour.checkPalette cachedStar (admit shape) 219 = true := by decide +kernel
private theorem p220 : FullFour.checkPalette cachedStar (admit shape) 220 = true := by decide +kernel
private theorem p221 : FullFour.checkPalette cachedStar (admit shape) 221 = true := by decide +kernel
private theorem p222 : FullFour.checkPalette cachedStar (admit shape) 222 = true := by decide +kernel
private theorem p223 : FullFour.checkPalette cachedStar (admit shape) 223 = true := by decide +kernel
private theorem p224 : FullFour.checkPalette cachedStar (admit shape) 224 = true := by decide +kernel
private theorem p225 : FullFour.checkPalette cachedStar (admit shape) 225 = true := by decide +kernel
private theorem p226 : FullFour.checkPalette cachedStar (admit shape) 226 = true := by decide +kernel
private theorem p227 : FullFour.checkPalette cachedStar (admit shape) 227 = true := by decide +kernel
private theorem p228 : FullFour.checkPalette cachedStar (admit shape) 228 = true := by decide +kernel
private theorem p229 : FullFour.checkPalette cachedStar (admit shape) 229 = true := by decide +kernel
private theorem p230 : FullFour.checkPalette cachedStar (admit shape) 230 = true := by decide +kernel
private theorem p231 : FullFour.checkPalette cachedStar (admit shape) 231 = true := by decide +kernel
private theorem p232 : FullFour.checkPalette cachedStar (admit shape) 232 = true := by decide +kernel
private theorem p233 : FullFour.checkPalette cachedStar (admit shape) 233 = true := by decide +kernel
private theorem p234 : FullFour.checkPalette cachedStar (admit shape) 234 = true := by decide +kernel
private theorem p235 : FullFour.checkPalette cachedStar (admit shape) 235 = true := by decide +kernel
private theorem p236 : FullFour.checkPalette cachedStar (admit shape) 236 = true := by decide +kernel
private theorem p237 : FullFour.checkPalette cachedStar (admit shape) 237 = true := by decide +kernel
private theorem p238 : FullFour.checkPalette cachedStar (admit shape) 238 = true := by decide +kernel
private theorem p239 : FullFour.checkPalette cachedStar (admit shape) 239 = true := by decide +kernel
private theorem p240 : FullFour.checkPalette cachedStar (admit shape) 240 = true := by decide +kernel
private theorem p241 : FullFour.checkPalette cachedStar (admit shape) 241 = true := by decide +kernel
private theorem p242 : FullFour.checkPalette cachedStar (admit shape) 242 = true := by decide +kernel
private theorem p243 : FullFour.checkPalette cachedStar (admit shape) 243 = true := by decide +kernel
private theorem p244 : FullFour.checkPalette cachedStar (admit shape) 244 = true := by decide +kernel
private theorem p245 : FullFour.checkPalette cachedStar (admit shape) 245 = true := by decide +kernel
private theorem p246 : FullFour.checkPalette cachedStar (admit shape) 246 = true := by decide +kernel
private theorem p247 : FullFour.checkPalette cachedStar (admit shape) 247 = true := by decide +kernel
private theorem p248 : FullFour.checkPalette cachedStar (admit shape) 248 = true := by decide +kernel
private theorem p249 : FullFour.checkPalette cachedStar (admit shape) 249 = true := by decide +kernel
private theorem p250 : FullFour.checkPalette cachedStar (admit shape) 250 = true := by decide +kernel
private theorem p251 : FullFour.checkPalette cachedStar (admit shape) 251 = true := by decide +kernel
private theorem p252 : FullFour.checkPalette cachedStar (admit shape) 252 = true := by decide +kernel
private theorem p253 : FullFour.checkPalette cachedStar (admit shape) 253 = true := by decide +kernel
private theorem p254 : FullFour.checkPalette cachedStar (admit shape) 254 = true := by decide +kernel
private theorem p255_0 : FullFour.checkBlock cachedStar 3 3 3 3 0 27 = true := by decide +kernel
private theorem p255_1 : FullFour.checkBlock cachedStar 3 3 3 3 27 27 = true := by decide +kernel
private theorem p255_2 : FullFour.checkBlock cachedStar 3 3 3 3 54 27 = true := by decide +kernel
private theorem p255_3 : FullFour.checkBlock cachedStar 3 3 3 3 81 27 = true := by decide +kernel
private theorem p255_4 : FullFour.checkBlock cachedStar 3 3 3 3 108 27 = true := by decide +kernel
private theorem p255_5 : FullFour.checkBlock cachedStar 3 3 3 3 135 27 = true := by decide +kernel
private theorem p255_6 : FullFour.checkBlock cachedStar 3 3 3 3 162 27 = true := by decide +kernel
private theorem p255_7 : FullFour.checkBlock cachedStar 3 3 3 3 189 27 = true := by decide +kernel
private theorem p255_8 : FullFour.checkBlock cachedStar 3 3 3 3 216 27 = true := by decide +kernel
private theorem p255_9 : FullFour.checkBlock cachedStar 3 3 3 3 243 27 = true := by decide +kernel
private theorem p255_10 : FullFour.checkBlock cachedStar 3 3 3 3 270 27 = true := by decide +kernel
private theorem p255_11 : FullFour.checkBlock cachedStar 3 3 3 3 297 27 = true := by decide +kernel
private theorem p255_12 : FullFour.checkBlock cachedStar 3 3 3 3 324 27 = true := by decide +kernel
private theorem p255_13 : FullFour.checkBlock cachedStar 3 3 3 3 351 27 = true := by decide +kernel
private theorem p255_14 : FullFour.checkBlock cachedStar 3 3 3 3 378 27 = true := by decide +kernel
private theorem p255_15 : FullFour.checkBlock cachedStar 3 3 3 3 405 27 = true := by decide +kernel
private theorem p255_16 : FullFour.checkBlock cachedStar 3 3 3 3 432 27 = true := by decide +kernel
private theorem p255_17 : FullFour.checkBlock cachedStar 3 3 3 3 459 27 = true := by decide +kernel
private theorem p255_18 : FullFour.checkBlock cachedStar 3 3 3 3 486 27 = true := by decide +kernel
private theorem p255_19 : FullFour.checkBlock cachedStar 3 3 3 3 513 27 = true := by decide +kernel
private theorem p255_20 : FullFour.checkBlock cachedStar 3 3 3 3 540 27 = true := by decide +kernel
private theorem p255_21 : FullFour.checkBlock cachedStar 3 3 3 3 567 27 = true := by decide +kernel
private theorem p255_22 : FullFour.checkBlock cachedStar 3 3 3 3 594 27 = true := by decide +kernel
private theorem p255_23 : FullFour.checkBlock cachedStar 3 3 3 3 621 27 = true := by decide +kernel
private theorem p255_24 : FullFour.checkBlock cachedStar 3 3 3 3 648 27 = true := by decide +kernel
private theorem p255_25 : FullFour.checkBlock cachedStar 3 3 3 3 675 27 = true := by decide +kernel
private theorem p255_26 : FullFour.checkBlock cachedStar 3 3 3 3 702 27 = true := by decide +kernel

private theorem p255 : FullFour.checkPalette cachedStar (admit shape) 255 = true := by
  apply FullFour.palette_of_full _ _ 255
  apply FullFour.coverOrientations cachedStar 3 3 3 3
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


private theorem checkedCached : ∀ p : Fin 256, FullFour.checkPalette cachedStar (admit shape) p.val = true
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

theorem checked : ∀ p : Fin 256, FullFour.checkPalette starNet (admit shape) p.val = true := by
  simpa only [cachedStar_eq] using checkedCached

end CH.CompromiseGeneric.Cases.n45_d15_h16_r0
