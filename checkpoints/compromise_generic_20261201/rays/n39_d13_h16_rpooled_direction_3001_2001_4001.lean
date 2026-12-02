import checkpoints.compromise_generic_20261201.rays.n39_d13_h16_rpooled_gram

namespace CH.CompromiseGeneric.Rays.d13_h16_step3_4
open BudgetTable Four PairMoment

def direction_3001_2001_4001 := netSlope 3001 2001 4001 weights cachedGram

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem p0_0 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 0 27 = true := by decide +kernel
private theorem p0_1 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 27 27 = true := by decide +kernel
private theorem p0_2 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 54 27 = true := by decide +kernel
private theorem p0_3 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 81 27 = true := by decide +kernel
private theorem p0_4 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 108 27 = true := by decide +kernel
private theorem p0_5 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 135 27 = true := by decide +kernel
private theorem p0_6 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 162 27 = true := by decide +kernel
private theorem p0_7 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 189 27 = true := by decide +kernel
private theorem p0_8 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 216 27 = true := by decide +kernel
private theorem p0_9 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 243 27 = true := by decide +kernel
private theorem p0_10 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 270 27 = true := by decide +kernel
private theorem p0_11 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 297 27 = true := by decide +kernel
private theorem p0_12 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 324 27 = true := by decide +kernel
private theorem p0_13 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 351 27 = true := by decide +kernel
private theorem p0_14 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 378 27 = true := by decide +kernel
private theorem p0_15 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 405 27 = true := by decide +kernel
private theorem p0_16 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 432 27 = true := by decide +kernel
private theorem p0_17 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 459 27 = true := by decide +kernel
private theorem p0_18 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 486 27 = true := by decide +kernel
private theorem p0_19 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 513 27 = true := by decide +kernel
private theorem p0_20 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 540 27 = true := by decide +kernel
private theorem p0_21 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 567 27 = true := by decide +kernel
private theorem p0_22 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 594 27 = true := by decide +kernel
private theorem p0_23 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 621 27 = true := by decide +kernel
private theorem p0_24 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 648 27 = true := by decide +kernel
private theorem p0_25 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 675 27 = true := by decide +kernel
private theorem p0_26 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 0 702 27 = true := by decide +kernel

private theorem p0 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 0 = true := by
  apply FullFour.palette_of_full _ _ 0
  apply FullFour.coverOrientations direction_3001_2001_4001 0 0 0 0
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

private theorem p1_0 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 0 27 = true := by decide +kernel
private theorem p1_1 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 27 27 = true := by decide +kernel
private theorem p1_2 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 54 27 = true := by decide +kernel
private theorem p1_3 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 81 27 = true := by decide +kernel
private theorem p1_4 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 108 27 = true := by decide +kernel
private theorem p1_5 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 135 27 = true := by decide +kernel
private theorem p1_6 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 162 27 = true := by decide +kernel
private theorem p1_7 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 189 27 = true := by decide +kernel
private theorem p1_8 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 216 27 = true := by decide +kernel
private theorem p1_9 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 243 27 = true := by decide +kernel
private theorem p1_10 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 270 27 = true := by decide +kernel
private theorem p1_11 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 297 27 = true := by decide +kernel
private theorem p1_12 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 324 27 = true := by decide +kernel
private theorem p1_13 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 351 27 = true := by decide +kernel
private theorem p1_14 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 378 27 = true := by decide +kernel
private theorem p1_15 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 405 27 = true := by decide +kernel
private theorem p1_16 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 432 27 = true := by decide +kernel
private theorem p1_17 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 459 27 = true := by decide +kernel
private theorem p1_18 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 486 27 = true := by decide +kernel
private theorem p1_19 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 513 27 = true := by decide +kernel
private theorem p1_20 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 540 27 = true := by decide +kernel
private theorem p1_21 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 567 27 = true := by decide +kernel
private theorem p1_22 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 594 27 = true := by decide +kernel
private theorem p1_23 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 621 27 = true := by decide +kernel
private theorem p1_24 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 648 27 = true := by decide +kernel
private theorem p1_25 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 675 27 = true := by decide +kernel
private theorem p1_26 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 1 702 27 = true := by decide +kernel

private theorem p1 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 1 = true := by
  apply FullFour.palette_of_full _ _ 1
  apply FullFour.coverOrientations direction_3001_2001_4001 0 0 0 1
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

private theorem p2 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 2 = true := by decide +kernel
private theorem p3_0 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 0 27 = true := by decide +kernel
private theorem p3_1 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 27 27 = true := by decide +kernel
private theorem p3_2 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 54 27 = true := by decide +kernel
private theorem p3_3 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 81 27 = true := by decide +kernel
private theorem p3_4 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 108 27 = true := by decide +kernel
private theorem p3_5 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 135 27 = true := by decide +kernel
private theorem p3_6 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 162 27 = true := by decide +kernel
private theorem p3_7 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 189 27 = true := by decide +kernel
private theorem p3_8 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 216 27 = true := by decide +kernel
private theorem p3_9 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 243 27 = true := by decide +kernel
private theorem p3_10 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 270 27 = true := by decide +kernel
private theorem p3_11 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 297 27 = true := by decide +kernel
private theorem p3_12 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 324 27 = true := by decide +kernel
private theorem p3_13 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 351 27 = true := by decide +kernel
private theorem p3_14 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 378 27 = true := by decide +kernel
private theorem p3_15 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 405 27 = true := by decide +kernel
private theorem p3_16 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 432 27 = true := by decide +kernel
private theorem p3_17 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 459 27 = true := by decide +kernel
private theorem p3_18 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 486 27 = true := by decide +kernel
private theorem p3_19 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 513 27 = true := by decide +kernel
private theorem p3_20 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 540 27 = true := by decide +kernel
private theorem p3_21 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 567 27 = true := by decide +kernel
private theorem p3_22 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 594 27 = true := by decide +kernel
private theorem p3_23 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 621 27 = true := by decide +kernel
private theorem p3_24 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 648 27 = true := by decide +kernel
private theorem p3_25 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 675 27 = true := by decide +kernel
private theorem p3_26 : FullFour.checkBlock direction_3001_2001_4001 0 0 0 3 702 27 = true := by decide +kernel

private theorem p3 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 3 = true := by
  apply FullFour.palette_of_full _ _ 3
  apply FullFour.coverOrientations direction_3001_2001_4001 0 0 0 3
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

private theorem p4 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 4 = true := by decide +kernel
private theorem p5_0 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 0 27 = true := by decide +kernel
private theorem p5_1 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 27 27 = true := by decide +kernel
private theorem p5_2 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 54 27 = true := by decide +kernel
private theorem p5_3 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 81 27 = true := by decide +kernel
private theorem p5_4 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 108 27 = true := by decide +kernel
private theorem p5_5 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 135 27 = true := by decide +kernel
private theorem p5_6 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 162 27 = true := by decide +kernel
private theorem p5_7 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 189 27 = true := by decide +kernel
private theorem p5_8 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 216 27 = true := by decide +kernel
private theorem p5_9 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 243 27 = true := by decide +kernel
private theorem p5_10 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 270 27 = true := by decide +kernel
private theorem p5_11 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 297 27 = true := by decide +kernel
private theorem p5_12 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 324 27 = true := by decide +kernel
private theorem p5_13 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 351 27 = true := by decide +kernel
private theorem p5_14 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 378 27 = true := by decide +kernel
private theorem p5_15 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 405 27 = true := by decide +kernel
private theorem p5_16 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 432 27 = true := by decide +kernel
private theorem p5_17 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 459 27 = true := by decide +kernel
private theorem p5_18 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 486 27 = true := by decide +kernel
private theorem p5_19 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 513 27 = true := by decide +kernel
private theorem p5_20 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 540 27 = true := by decide +kernel
private theorem p5_21 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 567 27 = true := by decide +kernel
private theorem p5_22 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 594 27 = true := by decide +kernel
private theorem p5_23 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 621 27 = true := by decide +kernel
private theorem p5_24 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 648 27 = true := by decide +kernel
private theorem p5_25 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 675 27 = true := by decide +kernel
private theorem p5_26 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 1 702 27 = true := by decide +kernel

private theorem p5 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 5 = true := by
  apply FullFour.palette_of_full _ _ 5
  apply FullFour.coverOrientations direction_3001_2001_4001 0 0 1 1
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

private theorem p6 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 6 = true := by decide +kernel
private theorem p7_0 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 0 27 = true := by decide +kernel
private theorem p7_1 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 27 27 = true := by decide +kernel
private theorem p7_2 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 54 27 = true := by decide +kernel
private theorem p7_3 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 81 27 = true := by decide +kernel
private theorem p7_4 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 108 27 = true := by decide +kernel
private theorem p7_5 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 135 27 = true := by decide +kernel
private theorem p7_6 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 162 27 = true := by decide +kernel
private theorem p7_7 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 189 27 = true := by decide +kernel
private theorem p7_8 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 216 27 = true := by decide +kernel
private theorem p7_9 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 243 27 = true := by decide +kernel
private theorem p7_10 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 270 27 = true := by decide +kernel
private theorem p7_11 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 297 27 = true := by decide +kernel
private theorem p7_12 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 324 27 = true := by decide +kernel
private theorem p7_13 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 351 27 = true := by decide +kernel
private theorem p7_14 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 378 27 = true := by decide +kernel
private theorem p7_15 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 405 27 = true := by decide +kernel
private theorem p7_16 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 432 27 = true := by decide +kernel
private theorem p7_17 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 459 27 = true := by decide +kernel
private theorem p7_18 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 486 27 = true := by decide +kernel
private theorem p7_19 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 513 27 = true := by decide +kernel
private theorem p7_20 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 540 27 = true := by decide +kernel
private theorem p7_21 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 567 27 = true := by decide +kernel
private theorem p7_22 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 594 27 = true := by decide +kernel
private theorem p7_23 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 621 27 = true := by decide +kernel
private theorem p7_24 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 648 27 = true := by decide +kernel
private theorem p7_25 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 675 27 = true := by decide +kernel
private theorem p7_26 : FullFour.checkBlock direction_3001_2001_4001 0 0 1 3 702 27 = true := by decide +kernel

private theorem p7 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 7 = true := by
  apply FullFour.palette_of_full _ _ 7
  apply FullFour.coverOrientations direction_3001_2001_4001 0 0 1 3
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

private theorem p8 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 8 = true := by decide +kernel
private theorem p9 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 9 = true := by decide +kernel
private theorem p10 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 10 = true := by decide +kernel
private theorem p11 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 11 = true := by decide +kernel
private theorem p12 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 12 = true := by decide +kernel
private theorem p13 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 13 = true := by decide +kernel
private theorem p14 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 14 = true := by decide +kernel
private theorem p15_0 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 0 27 = true := by decide +kernel
private theorem p15_1 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 27 27 = true := by decide +kernel
private theorem p15_2 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 54 27 = true := by decide +kernel
private theorem p15_3 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 81 27 = true := by decide +kernel
private theorem p15_4 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 108 27 = true := by decide +kernel
private theorem p15_5 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 135 27 = true := by decide +kernel
private theorem p15_6 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 162 27 = true := by decide +kernel
private theorem p15_7 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 189 27 = true := by decide +kernel
private theorem p15_8 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 216 27 = true := by decide +kernel
private theorem p15_9 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 243 27 = true := by decide +kernel
private theorem p15_10 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 270 27 = true := by decide +kernel
private theorem p15_11 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 297 27 = true := by decide +kernel
private theorem p15_12 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 324 27 = true := by decide +kernel
private theorem p15_13 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 351 27 = true := by decide +kernel
private theorem p15_14 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 378 27 = true := by decide +kernel
private theorem p15_15 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 405 27 = true := by decide +kernel
private theorem p15_16 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 432 27 = true := by decide +kernel
private theorem p15_17 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 459 27 = true := by decide +kernel
private theorem p15_18 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 486 27 = true := by decide +kernel
private theorem p15_19 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 513 27 = true := by decide +kernel
private theorem p15_20 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 540 27 = true := by decide +kernel
private theorem p15_21 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 567 27 = true := by decide +kernel
private theorem p15_22 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 594 27 = true := by decide +kernel
private theorem p15_23 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 621 27 = true := by decide +kernel
private theorem p15_24 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 648 27 = true := by decide +kernel
private theorem p15_25 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 675 27 = true := by decide +kernel
private theorem p15_26 : FullFour.checkBlock direction_3001_2001_4001 0 0 3 3 702 27 = true := by decide +kernel

private theorem p15 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 15 = true := by
  apply FullFour.palette_of_full _ _ 15
  apply FullFour.coverOrientations direction_3001_2001_4001 0 0 3 3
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

private theorem p16 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 16 = true := by decide +kernel
private theorem p17 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 17 = true := by decide +kernel
private theorem p18 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 18 = true := by decide +kernel
private theorem p19 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 19 = true := by decide +kernel
private theorem p20 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 20 = true := by decide +kernel
private theorem p21_0 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 0 27 = true := by decide +kernel
private theorem p21_1 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 27 27 = true := by decide +kernel
private theorem p21_2 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 54 27 = true := by decide +kernel
private theorem p21_3 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 81 27 = true := by decide +kernel
private theorem p21_4 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 108 27 = true := by decide +kernel
private theorem p21_5 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 135 27 = true := by decide +kernel
private theorem p21_6 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 162 27 = true := by decide +kernel
private theorem p21_7 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 189 27 = true := by decide +kernel
private theorem p21_8 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 216 27 = true := by decide +kernel
private theorem p21_9 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 243 27 = true := by decide +kernel
private theorem p21_10 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 270 27 = true := by decide +kernel
private theorem p21_11 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 297 27 = true := by decide +kernel
private theorem p21_12 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 324 27 = true := by decide +kernel
private theorem p21_13 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 351 27 = true := by decide +kernel
private theorem p21_14 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 378 27 = true := by decide +kernel
private theorem p21_15 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 405 27 = true := by decide +kernel
private theorem p21_16 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 432 27 = true := by decide +kernel
private theorem p21_17 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 459 27 = true := by decide +kernel
private theorem p21_18 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 486 27 = true := by decide +kernel
private theorem p21_19 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 513 27 = true := by decide +kernel
private theorem p21_20 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 540 27 = true := by decide +kernel
private theorem p21_21 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 567 27 = true := by decide +kernel
private theorem p21_22 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 594 27 = true := by decide +kernel
private theorem p21_23 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 621 27 = true := by decide +kernel
private theorem p21_24 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 648 27 = true := by decide +kernel
private theorem p21_25 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 675 27 = true := by decide +kernel
private theorem p21_26 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 1 702 27 = true := by decide +kernel

private theorem p21 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 21 = true := by
  apply FullFour.palette_of_full _ _ 21
  apply FullFour.coverOrientations direction_3001_2001_4001 0 1 1 1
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

private theorem p22 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 22 = true := by decide +kernel
private theorem p23_0 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 0 27 = true := by decide +kernel
private theorem p23_1 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 27 27 = true := by decide +kernel
private theorem p23_2 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 54 27 = true := by decide +kernel
private theorem p23_3 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 81 27 = true := by decide +kernel
private theorem p23_4 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 108 27 = true := by decide +kernel
private theorem p23_5 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 135 27 = true := by decide +kernel
private theorem p23_6 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 162 27 = true := by decide +kernel
private theorem p23_7 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 189 27 = true := by decide +kernel
private theorem p23_8 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 216 27 = true := by decide +kernel
private theorem p23_9 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 243 27 = true := by decide +kernel
private theorem p23_10 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 270 27 = true := by decide +kernel
private theorem p23_11 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 297 27 = true := by decide +kernel
private theorem p23_12 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 324 27 = true := by decide +kernel
private theorem p23_13 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 351 27 = true := by decide +kernel
private theorem p23_14 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 378 27 = true := by decide +kernel
private theorem p23_15 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 405 27 = true := by decide +kernel
private theorem p23_16 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 432 27 = true := by decide +kernel
private theorem p23_17 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 459 27 = true := by decide +kernel
private theorem p23_18 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 486 27 = true := by decide +kernel
private theorem p23_19 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 513 27 = true := by decide +kernel
private theorem p23_20 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 540 27 = true := by decide +kernel
private theorem p23_21 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 567 27 = true := by decide +kernel
private theorem p23_22 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 594 27 = true := by decide +kernel
private theorem p23_23 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 621 27 = true := by decide +kernel
private theorem p23_24 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 648 27 = true := by decide +kernel
private theorem p23_25 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 675 27 = true := by decide +kernel
private theorem p23_26 : FullFour.checkBlock direction_3001_2001_4001 0 1 1 3 702 27 = true := by decide +kernel

private theorem p23 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 23 = true := by
  apply FullFour.palette_of_full _ _ 23
  apply FullFour.coverOrientations direction_3001_2001_4001 0 1 1 3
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

private theorem p24 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 24 = true := by decide +kernel
private theorem p25 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 25 = true := by decide +kernel
private theorem p26 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 26 = true := by decide +kernel
private theorem p27 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 27 = true := by decide +kernel
private theorem p28 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 28 = true := by decide +kernel
private theorem p29 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 29 = true := by decide +kernel
private theorem p30 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 30 = true := by decide +kernel
private theorem p31_0 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 0 27 = true := by decide +kernel
private theorem p31_1 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 27 27 = true := by decide +kernel
private theorem p31_2 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 54 27 = true := by decide +kernel
private theorem p31_3 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 81 27 = true := by decide +kernel
private theorem p31_4 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 108 27 = true := by decide +kernel
private theorem p31_5 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 135 27 = true := by decide +kernel
private theorem p31_6 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 162 27 = true := by decide +kernel
private theorem p31_7 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 189 27 = true := by decide +kernel
private theorem p31_8 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 216 27 = true := by decide +kernel
private theorem p31_9 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 243 27 = true := by decide +kernel
private theorem p31_10 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 270 27 = true := by decide +kernel
private theorem p31_11 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 297 27 = true := by decide +kernel
private theorem p31_12 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 324 27 = true := by decide +kernel
private theorem p31_13 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 351 27 = true := by decide +kernel
private theorem p31_14 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 378 27 = true := by decide +kernel
private theorem p31_15 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 405 27 = true := by decide +kernel
private theorem p31_16 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 432 27 = true := by decide +kernel
private theorem p31_17 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 459 27 = true := by decide +kernel
private theorem p31_18 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 486 27 = true := by decide +kernel
private theorem p31_19 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 513 27 = true := by decide +kernel
private theorem p31_20 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 540 27 = true := by decide +kernel
private theorem p31_21 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 567 27 = true := by decide +kernel
private theorem p31_22 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 594 27 = true := by decide +kernel
private theorem p31_23 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 621 27 = true := by decide +kernel
private theorem p31_24 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 648 27 = true := by decide +kernel
private theorem p31_25 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 675 27 = true := by decide +kernel
private theorem p31_26 : FullFour.checkBlock direction_3001_2001_4001 0 1 3 3 702 27 = true := by decide +kernel

private theorem p31 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 31 = true := by
  apply FullFour.palette_of_full _ _ 31
  apply FullFour.coverOrientations direction_3001_2001_4001 0 1 3 3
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

private theorem p32 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 32 = true := by decide +kernel
private theorem p33 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 33 = true := by decide +kernel
private theorem p34 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 34 = true := by decide +kernel
private theorem p35 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 35 = true := by decide +kernel
private theorem p36 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 36 = true := by decide +kernel
private theorem p37 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 37 = true := by decide +kernel
private theorem p38 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 38 = true := by decide +kernel
private theorem p39 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 39 = true := by decide +kernel
private theorem p40 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 40 = true := by decide +kernel
private theorem p41 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 41 = true := by decide +kernel
private theorem p42 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 42 = true := by decide +kernel
private theorem p43 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 43 = true := by decide +kernel
private theorem p44 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 44 = true := by decide +kernel
private theorem p45 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 45 = true := by decide +kernel
private theorem p46 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 46 = true := by decide +kernel
private theorem p47 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 47 = true := by decide +kernel
private theorem p48 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 48 = true := by decide +kernel
private theorem p49 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 49 = true := by decide +kernel
private theorem p50 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 50 = true := by decide +kernel
private theorem p51 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 51 = true := by decide +kernel
private theorem p52 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 52 = true := by decide +kernel
private theorem p53 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 53 = true := by decide +kernel
private theorem p54 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 54 = true := by decide +kernel
private theorem p55 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 55 = true := by decide +kernel
private theorem p56 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 56 = true := by decide +kernel
private theorem p57 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 57 = true := by decide +kernel
private theorem p58 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 58 = true := by decide +kernel
private theorem p59 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 59 = true := by decide +kernel
private theorem p60 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 60 = true := by decide +kernel
private theorem p61 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 61 = true := by decide +kernel
private theorem p62 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 62 = true := by decide +kernel
private theorem p63_0 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 0 27 = true := by decide +kernel
private theorem p63_1 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 27 27 = true := by decide +kernel
private theorem p63_2 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 54 27 = true := by decide +kernel
private theorem p63_3 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 81 27 = true := by decide +kernel
private theorem p63_4 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 108 27 = true := by decide +kernel
private theorem p63_5 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 135 27 = true := by decide +kernel
private theorem p63_6 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 162 27 = true := by decide +kernel
private theorem p63_7 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 189 27 = true := by decide +kernel
private theorem p63_8 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 216 27 = true := by decide +kernel
private theorem p63_9 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 243 27 = true := by decide +kernel
private theorem p63_10 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 270 27 = true := by decide +kernel
private theorem p63_11 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 297 27 = true := by decide +kernel
private theorem p63_12 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 324 27 = true := by decide +kernel
private theorem p63_13 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 351 27 = true := by decide +kernel
private theorem p63_14 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 378 27 = true := by decide +kernel
private theorem p63_15 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 405 27 = true := by decide +kernel
private theorem p63_16 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 432 27 = true := by decide +kernel
private theorem p63_17 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 459 27 = true := by decide +kernel
private theorem p63_18 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 486 27 = true := by decide +kernel
private theorem p63_19 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 513 27 = true := by decide +kernel
private theorem p63_20 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 540 27 = true := by decide +kernel
private theorem p63_21 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 567 27 = true := by decide +kernel
private theorem p63_22 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 594 27 = true := by decide +kernel
private theorem p63_23 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 621 27 = true := by decide +kernel
private theorem p63_24 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 648 27 = true := by decide +kernel
private theorem p63_25 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 675 27 = true := by decide +kernel
private theorem p63_26 : FullFour.checkBlock direction_3001_2001_4001 0 3 3 3 702 27 = true := by decide +kernel

private theorem p63 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 63 = true := by
  apply FullFour.palette_of_full _ _ 63
  apply FullFour.coverOrientations direction_3001_2001_4001 0 3 3 3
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

private theorem p64 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 64 = true := by decide +kernel
private theorem p65 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 65 = true := by decide +kernel
private theorem p66 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 66 = true := by decide +kernel
private theorem p67 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 67 = true := by decide +kernel
private theorem p68 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 68 = true := by decide +kernel
private theorem p69 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 69 = true := by decide +kernel
private theorem p70 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 70 = true := by decide +kernel
private theorem p71 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 71 = true := by decide +kernel
private theorem p72 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 72 = true := by decide +kernel
private theorem p73 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 73 = true := by decide +kernel
private theorem p74 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 74 = true := by decide +kernel
private theorem p75 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 75 = true := by decide +kernel
private theorem p76 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 76 = true := by decide +kernel
private theorem p77 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 77 = true := by decide +kernel
private theorem p78 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 78 = true := by decide +kernel
private theorem p79 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 79 = true := by decide +kernel
private theorem p80 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 80 = true := by decide +kernel
private theorem p81 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 81 = true := by decide +kernel
private theorem p82 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 82 = true := by decide +kernel
private theorem p83 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 83 = true := by decide +kernel
private theorem p84 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 84 = true := by decide +kernel
private theorem p85_0 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 0 27 = true := by decide +kernel
private theorem p85_1 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 27 27 = true := by decide +kernel
private theorem p85_2 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 54 27 = true := by decide +kernel
private theorem p85_3 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 81 27 = true := by decide +kernel
private theorem p85_4 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 108 27 = true := by decide +kernel
private theorem p85_5 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 135 27 = true := by decide +kernel
private theorem p85_6 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 162 27 = true := by decide +kernel
private theorem p85_7 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 189 27 = true := by decide +kernel
private theorem p85_8 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 216 27 = true := by decide +kernel
private theorem p85_9 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 243 27 = true := by decide +kernel
private theorem p85_10 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 270 27 = true := by decide +kernel
private theorem p85_11 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 297 27 = true := by decide +kernel
private theorem p85_12 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 324 27 = true := by decide +kernel
private theorem p85_13 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 351 27 = true := by decide +kernel
private theorem p85_14 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 378 27 = true := by decide +kernel
private theorem p85_15 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 405 27 = true := by decide +kernel
private theorem p85_16 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 432 27 = true := by decide +kernel
private theorem p85_17 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 459 27 = true := by decide +kernel
private theorem p85_18 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 486 27 = true := by decide +kernel
private theorem p85_19 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 513 27 = true := by decide +kernel
private theorem p85_20 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 540 27 = true := by decide +kernel
private theorem p85_21 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 567 27 = true := by decide +kernel
private theorem p85_22 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 594 27 = true := by decide +kernel
private theorem p85_23 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 621 27 = true := by decide +kernel
private theorem p85_24 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 648 27 = true := by decide +kernel
private theorem p85_25 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 675 27 = true := by decide +kernel
private theorem p85_26 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 1 702 27 = true := by decide +kernel

private theorem p85 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 85 = true := by
  apply FullFour.palette_of_full _ _ 85
  apply FullFour.coverOrientations direction_3001_2001_4001 1 1 1 1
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

private theorem p86 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 86 = true := by decide +kernel
private theorem p87_0 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 0 27 = true := by decide +kernel
private theorem p87_1 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 27 27 = true := by decide +kernel
private theorem p87_2 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 54 27 = true := by decide +kernel
private theorem p87_3 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 81 27 = true := by decide +kernel
private theorem p87_4 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 108 27 = true := by decide +kernel
private theorem p87_5 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 135 27 = true := by decide +kernel
private theorem p87_6 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 162 27 = true := by decide +kernel
private theorem p87_7 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 189 27 = true := by decide +kernel
private theorem p87_8 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 216 27 = true := by decide +kernel
private theorem p87_9 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 243 27 = true := by decide +kernel
private theorem p87_10 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 270 27 = true := by decide +kernel
private theorem p87_11 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 297 27 = true := by decide +kernel
private theorem p87_12 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 324 27 = true := by decide +kernel
private theorem p87_13 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 351 27 = true := by decide +kernel
private theorem p87_14 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 378 27 = true := by decide +kernel
private theorem p87_15 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 405 27 = true := by decide +kernel
private theorem p87_16 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 432 27 = true := by decide +kernel
private theorem p87_17 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 459 27 = true := by decide +kernel
private theorem p87_18 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 486 27 = true := by decide +kernel
private theorem p87_19 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 513 27 = true := by decide +kernel
private theorem p87_20 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 540 27 = true := by decide +kernel
private theorem p87_21 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 567 27 = true := by decide +kernel
private theorem p87_22 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 594 27 = true := by decide +kernel
private theorem p87_23 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 621 27 = true := by decide +kernel
private theorem p87_24 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 648 27 = true := by decide +kernel
private theorem p87_25 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 675 27 = true := by decide +kernel
private theorem p87_26 : FullFour.checkBlock direction_3001_2001_4001 1 1 1 3 702 27 = true := by decide +kernel

private theorem p87 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 87 = true := by
  apply FullFour.palette_of_full _ _ 87
  apply FullFour.coverOrientations direction_3001_2001_4001 1 1 1 3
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

private theorem p88 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 88 = true := by decide +kernel
private theorem p89 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 89 = true := by decide +kernel
private theorem p90 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 90 = true := by decide +kernel
private theorem p91 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 91 = true := by decide +kernel
private theorem p92 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 92 = true := by decide +kernel
private theorem p93 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 93 = true := by decide +kernel
private theorem p94 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 94 = true := by decide +kernel
private theorem p95_0 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 0 27 = true := by decide +kernel
private theorem p95_1 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 27 27 = true := by decide +kernel
private theorem p95_2 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 54 27 = true := by decide +kernel
private theorem p95_3 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 81 27 = true := by decide +kernel
private theorem p95_4 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 108 27 = true := by decide +kernel
private theorem p95_5 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 135 27 = true := by decide +kernel
private theorem p95_6 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 162 27 = true := by decide +kernel
private theorem p95_7 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 189 27 = true := by decide +kernel
private theorem p95_8 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 216 27 = true := by decide +kernel
private theorem p95_9 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 243 27 = true := by decide +kernel
private theorem p95_10 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 270 27 = true := by decide +kernel
private theorem p95_11 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 297 27 = true := by decide +kernel
private theorem p95_12 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 324 27 = true := by decide +kernel
private theorem p95_13 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 351 27 = true := by decide +kernel
private theorem p95_14 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 378 27 = true := by decide +kernel
private theorem p95_15 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 405 27 = true := by decide +kernel
private theorem p95_16 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 432 27 = true := by decide +kernel
private theorem p95_17 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 459 27 = true := by decide +kernel
private theorem p95_18 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 486 27 = true := by decide +kernel
private theorem p95_19 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 513 27 = true := by decide +kernel
private theorem p95_20 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 540 27 = true := by decide +kernel
private theorem p95_21 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 567 27 = true := by decide +kernel
private theorem p95_22 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 594 27 = true := by decide +kernel
private theorem p95_23 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 621 27 = true := by decide +kernel
private theorem p95_24 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 648 27 = true := by decide +kernel
private theorem p95_25 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 675 27 = true := by decide +kernel
private theorem p95_26 : FullFour.checkBlock direction_3001_2001_4001 1 1 3 3 702 27 = true := by decide +kernel

private theorem p95 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 95 = true := by
  apply FullFour.palette_of_full _ _ 95
  apply FullFour.coverOrientations direction_3001_2001_4001 1 1 3 3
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

private theorem p96 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 96 = true := by decide +kernel
private theorem p97 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 97 = true := by decide +kernel
private theorem p98 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 98 = true := by decide +kernel
private theorem p99 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 99 = true := by decide +kernel
private theorem p100 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 100 = true := by decide +kernel
private theorem p101 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 101 = true := by decide +kernel
private theorem p102 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 102 = true := by decide +kernel
private theorem p103 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 103 = true := by decide +kernel
private theorem p104 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 104 = true := by decide +kernel
private theorem p105 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 105 = true := by decide +kernel
private theorem p106 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 106 = true := by decide +kernel
private theorem p107 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 107 = true := by decide +kernel
private theorem p108 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 108 = true := by decide +kernel
private theorem p109 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 109 = true := by decide +kernel
private theorem p110 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 110 = true := by decide +kernel
private theorem p111 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 111 = true := by decide +kernel
private theorem p112 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 112 = true := by decide +kernel
private theorem p113 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 113 = true := by decide +kernel
private theorem p114 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 114 = true := by decide +kernel
private theorem p115 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 115 = true := by decide +kernel
private theorem p116 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 116 = true := by decide +kernel
private theorem p117 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 117 = true := by decide +kernel
private theorem p118 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 118 = true := by decide +kernel
private theorem p119 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 119 = true := by decide +kernel
private theorem p120 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 120 = true := by decide +kernel
private theorem p121 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 121 = true := by decide +kernel
private theorem p122 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 122 = true := by decide +kernel
private theorem p123 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 123 = true := by decide +kernel
private theorem p124 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 124 = true := by decide +kernel
private theorem p125 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 125 = true := by decide +kernel
private theorem p126 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 126 = true := by decide +kernel
private theorem p127_0 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 0 27 = true := by decide +kernel
private theorem p127_1 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 27 27 = true := by decide +kernel
private theorem p127_2 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 54 27 = true := by decide +kernel
private theorem p127_3 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 81 27 = true := by decide +kernel
private theorem p127_4 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 108 27 = true := by decide +kernel
private theorem p127_5 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 135 27 = true := by decide +kernel
private theorem p127_6 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 162 27 = true := by decide +kernel
private theorem p127_7 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 189 27 = true := by decide +kernel
private theorem p127_8 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 216 27 = true := by decide +kernel
private theorem p127_9 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 243 27 = true := by decide +kernel
private theorem p127_10 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 270 27 = true := by decide +kernel
private theorem p127_11 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 297 27 = true := by decide +kernel
private theorem p127_12 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 324 27 = true := by decide +kernel
private theorem p127_13 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 351 27 = true := by decide +kernel
private theorem p127_14 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 378 27 = true := by decide +kernel
private theorem p127_15 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 405 27 = true := by decide +kernel
private theorem p127_16 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 432 27 = true := by decide +kernel
private theorem p127_17 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 459 27 = true := by decide +kernel
private theorem p127_18 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 486 27 = true := by decide +kernel
private theorem p127_19 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 513 27 = true := by decide +kernel
private theorem p127_20 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 540 27 = true := by decide +kernel
private theorem p127_21 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 567 27 = true := by decide +kernel
private theorem p127_22 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 594 27 = true := by decide +kernel
private theorem p127_23 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 621 27 = true := by decide +kernel
private theorem p127_24 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 648 27 = true := by decide +kernel
private theorem p127_25 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 675 27 = true := by decide +kernel
private theorem p127_26 : FullFour.checkBlock direction_3001_2001_4001 1 3 3 3 702 27 = true := by decide +kernel

private theorem p127 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 127 = true := by
  apply FullFour.palette_of_full _ _ 127
  apply FullFour.coverOrientations direction_3001_2001_4001 1 3 3 3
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

private theorem p128 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 128 = true := by decide +kernel
private theorem p129 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 129 = true := by decide +kernel
private theorem p130 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 130 = true := by decide +kernel
private theorem p131 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 131 = true := by decide +kernel
private theorem p132 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 132 = true := by decide +kernel
private theorem p133 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 133 = true := by decide +kernel
private theorem p134 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 134 = true := by decide +kernel
private theorem p135 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 135 = true := by decide +kernel
private theorem p136 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 136 = true := by decide +kernel
private theorem p137 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 137 = true := by decide +kernel
private theorem p138 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 138 = true := by decide +kernel
private theorem p139 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 139 = true := by decide +kernel
private theorem p140 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 140 = true := by decide +kernel
private theorem p141 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 141 = true := by decide +kernel
private theorem p142 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 142 = true := by decide +kernel
private theorem p143 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 143 = true := by decide +kernel
private theorem p144 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 144 = true := by decide +kernel
private theorem p145 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 145 = true := by decide +kernel
private theorem p146 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 146 = true := by decide +kernel
private theorem p147 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 147 = true := by decide +kernel
private theorem p148 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 148 = true := by decide +kernel
private theorem p149 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 149 = true := by decide +kernel
private theorem p150 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 150 = true := by decide +kernel
private theorem p151 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 151 = true := by decide +kernel
private theorem p152 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 152 = true := by decide +kernel
private theorem p153 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 153 = true := by decide +kernel
private theorem p154 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 154 = true := by decide +kernel
private theorem p155 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 155 = true := by decide +kernel
private theorem p156 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 156 = true := by decide +kernel
private theorem p157 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 157 = true := by decide +kernel
private theorem p158 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 158 = true := by decide +kernel
private theorem p159 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 159 = true := by decide +kernel
private theorem p160 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 160 = true := by decide +kernel
private theorem p161 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 161 = true := by decide +kernel
private theorem p162 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 162 = true := by decide +kernel
private theorem p163 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 163 = true := by decide +kernel
private theorem p164 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 164 = true := by decide +kernel
private theorem p165 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 165 = true := by decide +kernel
private theorem p166 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 166 = true := by decide +kernel
private theorem p167 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 167 = true := by decide +kernel
private theorem p168 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 168 = true := by decide +kernel
private theorem p169 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 169 = true := by decide +kernel
private theorem p170 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 170 = true := by decide +kernel
private theorem p171 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 171 = true := by decide +kernel
private theorem p172 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 172 = true := by decide +kernel
private theorem p173 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 173 = true := by decide +kernel
private theorem p174 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 174 = true := by decide +kernel
private theorem p175 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 175 = true := by decide +kernel
private theorem p176 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 176 = true := by decide +kernel
private theorem p177 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 177 = true := by decide +kernel
private theorem p178 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 178 = true := by decide +kernel
private theorem p179 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 179 = true := by decide +kernel
private theorem p180 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 180 = true := by decide +kernel
private theorem p181 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 181 = true := by decide +kernel
private theorem p182 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 182 = true := by decide +kernel
private theorem p183 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 183 = true := by decide +kernel
private theorem p184 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 184 = true := by decide +kernel
private theorem p185 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 185 = true := by decide +kernel
private theorem p186 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 186 = true := by decide +kernel
private theorem p187 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 187 = true := by decide +kernel
private theorem p188 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 188 = true := by decide +kernel
private theorem p189 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 189 = true := by decide +kernel
private theorem p190 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 190 = true := by decide +kernel
private theorem p191 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 191 = true := by decide +kernel
private theorem p192 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 192 = true := by decide +kernel
private theorem p193 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 193 = true := by decide +kernel
private theorem p194 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 194 = true := by decide +kernel
private theorem p195 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 195 = true := by decide +kernel
private theorem p196 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 196 = true := by decide +kernel
private theorem p197 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 197 = true := by decide +kernel
private theorem p198 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 198 = true := by decide +kernel
private theorem p199 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 199 = true := by decide +kernel
private theorem p200 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 200 = true := by decide +kernel
private theorem p201 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 201 = true := by decide +kernel
private theorem p202 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 202 = true := by decide +kernel
private theorem p203 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 203 = true := by decide +kernel
private theorem p204 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 204 = true := by decide +kernel
private theorem p205 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 205 = true := by decide +kernel
private theorem p206 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 206 = true := by decide +kernel
private theorem p207 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 207 = true := by decide +kernel
private theorem p208 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 208 = true := by decide +kernel
private theorem p209 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 209 = true := by decide +kernel
private theorem p210 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 210 = true := by decide +kernel
private theorem p211 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 211 = true := by decide +kernel
private theorem p212 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 212 = true := by decide +kernel
private theorem p213 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 213 = true := by decide +kernel
private theorem p214 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 214 = true := by decide +kernel
private theorem p215 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 215 = true := by decide +kernel
private theorem p216 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 216 = true := by decide +kernel
private theorem p217 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 217 = true := by decide +kernel
private theorem p218 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 218 = true := by decide +kernel
private theorem p219 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 219 = true := by decide +kernel
private theorem p220 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 220 = true := by decide +kernel
private theorem p221 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 221 = true := by decide +kernel
private theorem p222 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 222 = true := by decide +kernel
private theorem p223 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 223 = true := by decide +kernel
private theorem p224 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 224 = true := by decide +kernel
private theorem p225 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 225 = true := by decide +kernel
private theorem p226 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 226 = true := by decide +kernel
private theorem p227 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 227 = true := by decide +kernel
private theorem p228 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 228 = true := by decide +kernel
private theorem p229 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 229 = true := by decide +kernel
private theorem p230 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 230 = true := by decide +kernel
private theorem p231 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 231 = true := by decide +kernel
private theorem p232 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 232 = true := by decide +kernel
private theorem p233 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 233 = true := by decide +kernel
private theorem p234 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 234 = true := by decide +kernel
private theorem p235 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 235 = true := by decide +kernel
private theorem p236 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 236 = true := by decide +kernel
private theorem p237 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 237 = true := by decide +kernel
private theorem p238 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 238 = true := by decide +kernel
private theorem p239 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 239 = true := by decide +kernel
private theorem p240 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 240 = true := by decide +kernel
private theorem p241 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 241 = true := by decide +kernel
private theorem p242 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 242 = true := by decide +kernel
private theorem p243 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 243 = true := by decide +kernel
private theorem p244 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 244 = true := by decide +kernel
private theorem p245 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 245 = true := by decide +kernel
private theorem p246 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 246 = true := by decide +kernel
private theorem p247 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 247 = true := by decide +kernel
private theorem p248 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 248 = true := by decide +kernel
private theorem p249 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 249 = true := by decide +kernel
private theorem p250 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 250 = true := by decide +kernel
private theorem p251 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 251 = true := by decide +kernel
private theorem p252 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 252 = true := by decide +kernel
private theorem p253 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 253 = true := by decide +kernel
private theorem p254 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 254 = true := by decide +kernel
private theorem p255_0 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 0 27 = true := by decide +kernel
private theorem p255_1 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 27 27 = true := by decide +kernel
private theorem p255_2 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 54 27 = true := by decide +kernel
private theorem p255_3 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 81 27 = true := by decide +kernel
private theorem p255_4 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 108 27 = true := by decide +kernel
private theorem p255_5 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 135 27 = true := by decide +kernel
private theorem p255_6 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 162 27 = true := by decide +kernel
private theorem p255_7 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 189 27 = true := by decide +kernel
private theorem p255_8 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 216 27 = true := by decide +kernel
private theorem p255_9 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 243 27 = true := by decide +kernel
private theorem p255_10 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 270 27 = true := by decide +kernel
private theorem p255_11 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 297 27 = true := by decide +kernel
private theorem p255_12 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 324 27 = true := by decide +kernel
private theorem p255_13 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 351 27 = true := by decide +kernel
private theorem p255_14 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 378 27 = true := by decide +kernel
private theorem p255_15 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 405 27 = true := by decide +kernel
private theorem p255_16 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 432 27 = true := by decide +kernel
private theorem p255_17 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 459 27 = true := by decide +kernel
private theorem p255_18 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 486 27 = true := by decide +kernel
private theorem p255_19 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 513 27 = true := by decide +kernel
private theorem p255_20 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 540 27 = true := by decide +kernel
private theorem p255_21 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 567 27 = true := by decide +kernel
private theorem p255_22 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 594 27 = true := by decide +kernel
private theorem p255_23 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 621 27 = true := by decide +kernel
private theorem p255_24 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 648 27 = true := by decide +kernel
private theorem p255_25 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 675 27 = true := by decide +kernel
private theorem p255_26 : FullFour.checkBlock direction_3001_2001_4001 3 3 3 3 702 27 = true := by decide +kernel

private theorem p255 : FullFour.checkPalette direction_3001_2001_4001 (admit shape) 255 = true := by
  apply FullFour.palette_of_full _ _ 255
  apply FullFour.coverOrientations direction_3001_2001_4001 3 3 3 3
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


theorem checked_direction_3001_2001_4001 : ∀ p : Fin 256, FullFour.checkPalette direction_3001_2001_4001 (admit shape) p.val = true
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

end CH.CompromiseGeneric.Rays.d13_h16_step3_4
