import checkpoints.compromise_fifteen_20261202.star.n45_d15_h16_r0_weights

namespace CH.CompromiseGeneric.Cases.n45_d15_h16_r0
open StarSampling

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem s0_0 : ∀ v w : Fin 17, stateCheck 15 16 13 3 0 0 v.val w.val starWeights = true := by decide +kernel
private theorem s0_1 : ∀ v w : Fin 17, stateCheck 15 16 13 3 0 1 v.val w.val starWeights = true := by decide +kernel
private theorem s0_2 : ∀ v w : Fin 17, stateCheck 15 16 13 3 0 2 v.val w.val starWeights = true := by decide +kernel
private theorem s0_3 : ∀ v w : Fin 17, stateCheck 15 16 13 3 0 3 v.val w.val starWeights = true := by decide +kernel
private theorem s0_4 : ∀ v w : Fin 17, stateCheck 15 16 13 3 0 4 v.val w.val starWeights = true := by decide +kernel
private theorem s0_5 : ∀ v w : Fin 17, stateCheck 15 16 13 3 0 5 v.val w.val starWeights = true := by decide +kernel
private theorem s0_6 : ∀ v w : Fin 17, stateCheck 15 16 13 3 0 6 v.val w.val starWeights = true := by decide +kernel
private theorem s0_7 : ∀ v w : Fin 17, stateCheck 15 16 13 3 0 7 v.val w.val starWeights = true := by decide +kernel
private theorem s0_8 : ∀ v w : Fin 17, stateCheck 15 16 13 3 0 8 v.val w.val starWeights = true := by decide +kernel
private theorem s0_9 : ∀ v w : Fin 17, stateCheck 15 16 13 3 0 9 v.val w.val starWeights = true := by decide +kernel
private theorem s0_10 : ∀ v w : Fin 17, stateCheck 15 16 13 3 0 10 v.val w.val starWeights = true := by decide +kernel
private theorem s0_11 : ∀ v w : Fin 17, stateCheck 15 16 13 3 0 11 v.val w.val starWeights = true := by decide +kernel
private theorem s0_12 : ∀ v w : Fin 17, stateCheck 15 16 13 3 0 12 v.val w.val starWeights = true := by decide +kernel
private theorem s0_13 : ∀ v w : Fin 17, stateCheck 15 16 13 3 0 13 v.val w.val starWeights = true := by decide +kernel
private theorem s0_14 : ∀ v w : Fin 17, stateCheck 15 16 13 3 0 14 v.val w.val starWeights = true := by decide +kernel
private theorem s0_15 : ∀ v w : Fin 17, stateCheck 15 16 13 3 0 15 v.val w.val starWeights = true := by decide +kernel
private theorem s0_16 : ∀ v w : Fin 17, stateCheck 15 16 13 3 0 16 v.val w.val starWeights = true := by decide +kernel
private theorem s0 : ∀ y v w : Fin 17, stateCheck 15 16 13 3 0 y.val v.val w.val starWeights = true
  | ⟨0,_⟩ => s0_0
  | ⟨1,_⟩ => s0_1
  | ⟨2,_⟩ => s0_2
  | ⟨3,_⟩ => s0_3
  | ⟨4,_⟩ => s0_4
  | ⟨5,_⟩ => s0_5
  | ⟨6,_⟩ => s0_6
  | ⟨7,_⟩ => s0_7
  | ⟨8,_⟩ => s0_8
  | ⟨9,_⟩ => s0_9
  | ⟨10,_⟩ => s0_10
  | ⟨11,_⟩ => s0_11
  | ⟨12,_⟩ => s0_12
  | ⟨13,_⟩ => s0_13
  | ⟨14,_⟩ => s0_14
  | ⟨15,_⟩ => s0_15
  | ⟨16,_⟩ => s0_16
  | ⟨v+17,bad⟩ => by omega
private theorem s1_0 : ∀ v w : Fin 17, stateCheck 15 16 13 3 1 0 v.val w.val starWeights = true := by decide +kernel
private theorem s1_1 : ∀ v w : Fin 17, stateCheck 15 16 13 3 1 1 v.val w.val starWeights = true := by decide +kernel
private theorem s1_2 : ∀ v w : Fin 17, stateCheck 15 16 13 3 1 2 v.val w.val starWeights = true := by decide +kernel
private theorem s1_3 : ∀ v w : Fin 17, stateCheck 15 16 13 3 1 3 v.val w.val starWeights = true := by decide +kernel
private theorem s1_4 : ∀ v w : Fin 17, stateCheck 15 16 13 3 1 4 v.val w.val starWeights = true := by decide +kernel
private theorem s1_5 : ∀ v w : Fin 17, stateCheck 15 16 13 3 1 5 v.val w.val starWeights = true := by decide +kernel
private theorem s1_6 : ∀ v w : Fin 17, stateCheck 15 16 13 3 1 6 v.val w.val starWeights = true := by decide +kernel
private theorem s1_7 : ∀ v w : Fin 17, stateCheck 15 16 13 3 1 7 v.val w.val starWeights = true := by decide +kernel
private theorem s1_8 : ∀ v w : Fin 17, stateCheck 15 16 13 3 1 8 v.val w.val starWeights = true := by decide +kernel
private theorem s1_9 : ∀ v w : Fin 17, stateCheck 15 16 13 3 1 9 v.val w.val starWeights = true := by decide +kernel
private theorem s1_10 : ∀ v w : Fin 17, stateCheck 15 16 13 3 1 10 v.val w.val starWeights = true := by decide +kernel
private theorem s1_11 : ∀ v w : Fin 17, stateCheck 15 16 13 3 1 11 v.val w.val starWeights = true := by decide +kernel
private theorem s1_12 : ∀ v w : Fin 17, stateCheck 15 16 13 3 1 12 v.val w.val starWeights = true := by decide +kernel
private theorem s1_13 : ∀ v w : Fin 17, stateCheck 15 16 13 3 1 13 v.val w.val starWeights = true := by decide +kernel
private theorem s1_14 : ∀ v w : Fin 17, stateCheck 15 16 13 3 1 14 v.val w.val starWeights = true := by decide +kernel
private theorem s1_15 : ∀ v w : Fin 17, stateCheck 15 16 13 3 1 15 v.val w.val starWeights = true := by decide +kernel
private theorem s1_16 : ∀ v w : Fin 17, stateCheck 15 16 13 3 1 16 v.val w.val starWeights = true := by decide +kernel
private theorem s1 : ∀ y v w : Fin 17, stateCheck 15 16 13 3 1 y.val v.val w.val starWeights = true
  | ⟨0,_⟩ => s1_0
  | ⟨1,_⟩ => s1_1
  | ⟨2,_⟩ => s1_2
  | ⟨3,_⟩ => s1_3
  | ⟨4,_⟩ => s1_4
  | ⟨5,_⟩ => s1_5
  | ⟨6,_⟩ => s1_6
  | ⟨7,_⟩ => s1_7
  | ⟨8,_⟩ => s1_8
  | ⟨9,_⟩ => s1_9
  | ⟨10,_⟩ => s1_10
  | ⟨11,_⟩ => s1_11
  | ⟨12,_⟩ => s1_12
  | ⟨13,_⟩ => s1_13
  | ⟨14,_⟩ => s1_14
  | ⟨15,_⟩ => s1_15
  | ⟨16,_⟩ => s1_16
  | ⟨v+17,bad⟩ => by omega
private theorem s2_0 : ∀ v w : Fin 17, stateCheck 15 16 13 3 2 0 v.val w.val starWeights = true := by decide +kernel
private theorem s2_1 : ∀ v w : Fin 17, stateCheck 15 16 13 3 2 1 v.val w.val starWeights = true := by decide +kernel
private theorem s2_2 : ∀ v w : Fin 17, stateCheck 15 16 13 3 2 2 v.val w.val starWeights = true := by decide +kernel
private theorem s2_3 : ∀ v w : Fin 17, stateCheck 15 16 13 3 2 3 v.val w.val starWeights = true := by decide +kernel
private theorem s2_4 : ∀ v w : Fin 17, stateCheck 15 16 13 3 2 4 v.val w.val starWeights = true := by decide +kernel
private theorem s2_5 : ∀ v w : Fin 17, stateCheck 15 16 13 3 2 5 v.val w.val starWeights = true := by decide +kernel
private theorem s2_6 : ∀ v w : Fin 17, stateCheck 15 16 13 3 2 6 v.val w.val starWeights = true := by decide +kernel
private theorem s2_7 : ∀ v w : Fin 17, stateCheck 15 16 13 3 2 7 v.val w.val starWeights = true := by decide +kernel
private theorem s2_8 : ∀ v w : Fin 17, stateCheck 15 16 13 3 2 8 v.val w.val starWeights = true := by decide +kernel
private theorem s2_9 : ∀ v w : Fin 17, stateCheck 15 16 13 3 2 9 v.val w.val starWeights = true := by decide +kernel
private theorem s2_10 : ∀ v w : Fin 17, stateCheck 15 16 13 3 2 10 v.val w.val starWeights = true := by decide +kernel
private theorem s2_11 : ∀ v w : Fin 17, stateCheck 15 16 13 3 2 11 v.val w.val starWeights = true := by decide +kernel
private theorem s2_12 : ∀ v w : Fin 17, stateCheck 15 16 13 3 2 12 v.val w.val starWeights = true := by decide +kernel
private theorem s2_13 : ∀ v w : Fin 17, stateCheck 15 16 13 3 2 13 v.val w.val starWeights = true := by decide +kernel
private theorem s2_14 : ∀ v w : Fin 17, stateCheck 15 16 13 3 2 14 v.val w.val starWeights = true := by decide +kernel
private theorem s2_15 : ∀ v w : Fin 17, stateCheck 15 16 13 3 2 15 v.val w.val starWeights = true := by decide +kernel
private theorem s2_16 : ∀ v w : Fin 17, stateCheck 15 16 13 3 2 16 v.val w.val starWeights = true := by decide +kernel
private theorem s2 : ∀ y v w : Fin 17, stateCheck 15 16 13 3 2 y.val v.val w.val starWeights = true
  | ⟨0,_⟩ => s2_0
  | ⟨1,_⟩ => s2_1
  | ⟨2,_⟩ => s2_2
  | ⟨3,_⟩ => s2_3
  | ⟨4,_⟩ => s2_4
  | ⟨5,_⟩ => s2_5
  | ⟨6,_⟩ => s2_6
  | ⟨7,_⟩ => s2_7
  | ⟨8,_⟩ => s2_8
  | ⟨9,_⟩ => s2_9
  | ⟨10,_⟩ => s2_10
  | ⟨11,_⟩ => s2_11
  | ⟨12,_⟩ => s2_12
  | ⟨13,_⟩ => s2_13
  | ⟨14,_⟩ => s2_14
  | ⟨15,_⟩ => s2_15
  | ⟨16,_⟩ => s2_16
  | ⟨v+17,bad⟩ => by omega
private theorem s3_0 : ∀ v w : Fin 17, stateCheck 15 16 13 3 3 0 v.val w.val starWeights = true := by decide +kernel
private theorem s3_1 : ∀ v w : Fin 17, stateCheck 15 16 13 3 3 1 v.val w.val starWeights = true := by decide +kernel
private theorem s3_2 : ∀ v w : Fin 17, stateCheck 15 16 13 3 3 2 v.val w.val starWeights = true := by decide +kernel
private theorem s3_3 : ∀ v w : Fin 17, stateCheck 15 16 13 3 3 3 v.val w.val starWeights = true := by decide +kernel
private theorem s3_4 : ∀ v w : Fin 17, stateCheck 15 16 13 3 3 4 v.val w.val starWeights = true := by decide +kernel
private theorem s3_5 : ∀ v w : Fin 17, stateCheck 15 16 13 3 3 5 v.val w.val starWeights = true := by decide +kernel
private theorem s3_6 : ∀ v w : Fin 17, stateCheck 15 16 13 3 3 6 v.val w.val starWeights = true := by decide +kernel
private theorem s3_7 : ∀ v w : Fin 17, stateCheck 15 16 13 3 3 7 v.val w.val starWeights = true := by decide +kernel
private theorem s3_8 : ∀ v w : Fin 17, stateCheck 15 16 13 3 3 8 v.val w.val starWeights = true := by decide +kernel
private theorem s3_9 : ∀ v w : Fin 17, stateCheck 15 16 13 3 3 9 v.val w.val starWeights = true := by decide +kernel
private theorem s3_10 : ∀ v w : Fin 17, stateCheck 15 16 13 3 3 10 v.val w.val starWeights = true := by decide +kernel
private theorem s3_11 : ∀ v w : Fin 17, stateCheck 15 16 13 3 3 11 v.val w.val starWeights = true := by decide +kernel
private theorem s3_12 : ∀ v w : Fin 17, stateCheck 15 16 13 3 3 12 v.val w.val starWeights = true := by decide +kernel
private theorem s3_13 : ∀ v w : Fin 17, stateCheck 15 16 13 3 3 13 v.val w.val starWeights = true := by decide +kernel
private theorem s3_14 : ∀ v w : Fin 17, stateCheck 15 16 13 3 3 14 v.val w.val starWeights = true := by decide +kernel
private theorem s3_15 : ∀ v w : Fin 17, stateCheck 15 16 13 3 3 15 v.val w.val starWeights = true := by decide +kernel
private theorem s3_16 : ∀ v w : Fin 17, stateCheck 15 16 13 3 3 16 v.val w.val starWeights = true := by decide +kernel
private theorem s3 : ∀ y v w : Fin 17, stateCheck 15 16 13 3 3 y.val v.val w.val starWeights = true
  | ⟨0,_⟩ => s3_0
  | ⟨1,_⟩ => s3_1
  | ⟨2,_⟩ => s3_2
  | ⟨3,_⟩ => s3_3
  | ⟨4,_⟩ => s3_4
  | ⟨5,_⟩ => s3_5
  | ⟨6,_⟩ => s3_6
  | ⟨7,_⟩ => s3_7
  | ⟨8,_⟩ => s3_8
  | ⟨9,_⟩ => s3_9
  | ⟨10,_⟩ => s3_10
  | ⟨11,_⟩ => s3_11
  | ⟨12,_⟩ => s3_12
  | ⟨13,_⟩ => s3_13
  | ⟨14,_⟩ => s3_14
  | ⟨15,_⟩ => s3_15
  | ⟨16,_⟩ => s3_16
  | ⟨v+17,bad⟩ => by omega
private theorem s4_0 : ∀ v w : Fin 17, stateCheck 15 16 13 3 4 0 v.val w.val starWeights = true := by decide +kernel
private theorem s4_1 : ∀ v w : Fin 17, stateCheck 15 16 13 3 4 1 v.val w.val starWeights = true := by decide +kernel
private theorem s4_2 : ∀ v w : Fin 17, stateCheck 15 16 13 3 4 2 v.val w.val starWeights = true := by decide +kernel
private theorem s4_3 : ∀ v w : Fin 17, stateCheck 15 16 13 3 4 3 v.val w.val starWeights = true := by decide +kernel
private theorem s4_4 : ∀ v w : Fin 17, stateCheck 15 16 13 3 4 4 v.val w.val starWeights = true := by decide +kernel
private theorem s4_5 : ∀ v w : Fin 17, stateCheck 15 16 13 3 4 5 v.val w.val starWeights = true := by decide +kernel
private theorem s4_6 : ∀ v w : Fin 17, stateCheck 15 16 13 3 4 6 v.val w.val starWeights = true := by decide +kernel
private theorem s4_7 : ∀ v w : Fin 17, stateCheck 15 16 13 3 4 7 v.val w.val starWeights = true := by decide +kernel
private theorem s4_8 : ∀ v w : Fin 17, stateCheck 15 16 13 3 4 8 v.val w.val starWeights = true := by decide +kernel
private theorem s4_9 : ∀ v w : Fin 17, stateCheck 15 16 13 3 4 9 v.val w.val starWeights = true := by decide +kernel
private theorem s4_10 : ∀ v w : Fin 17, stateCheck 15 16 13 3 4 10 v.val w.val starWeights = true := by decide +kernel
private theorem s4_11 : ∀ v w : Fin 17, stateCheck 15 16 13 3 4 11 v.val w.val starWeights = true := by decide +kernel
private theorem s4_12 : ∀ v w : Fin 17, stateCheck 15 16 13 3 4 12 v.val w.val starWeights = true := by decide +kernel
private theorem s4_13 : ∀ v w : Fin 17, stateCheck 15 16 13 3 4 13 v.val w.val starWeights = true := by decide +kernel
private theorem s4_14 : ∀ v w : Fin 17, stateCheck 15 16 13 3 4 14 v.val w.val starWeights = true := by decide +kernel
private theorem s4_15 : ∀ v w : Fin 17, stateCheck 15 16 13 3 4 15 v.val w.val starWeights = true := by decide +kernel
private theorem s4_16 : ∀ v w : Fin 17, stateCheck 15 16 13 3 4 16 v.val w.val starWeights = true := by decide +kernel
private theorem s4 : ∀ y v w : Fin 17, stateCheck 15 16 13 3 4 y.val v.val w.val starWeights = true
  | ⟨0,_⟩ => s4_0
  | ⟨1,_⟩ => s4_1
  | ⟨2,_⟩ => s4_2
  | ⟨3,_⟩ => s4_3
  | ⟨4,_⟩ => s4_4
  | ⟨5,_⟩ => s4_5
  | ⟨6,_⟩ => s4_6
  | ⟨7,_⟩ => s4_7
  | ⟨8,_⟩ => s4_8
  | ⟨9,_⟩ => s4_9
  | ⟨10,_⟩ => s4_10
  | ⟨11,_⟩ => s4_11
  | ⟨12,_⟩ => s4_12
  | ⟨13,_⟩ => s4_13
  | ⟨14,_⟩ => s4_14
  | ⟨15,_⟩ => s4_15
  | ⟨16,_⟩ => s4_16
  | ⟨v+17,bad⟩ => by omega
private theorem s5_0 : ∀ v w : Fin 17, stateCheck 15 16 13 3 5 0 v.val w.val starWeights = true := by decide +kernel
private theorem s5_1 : ∀ v w : Fin 17, stateCheck 15 16 13 3 5 1 v.val w.val starWeights = true := by decide +kernel
private theorem s5_2 : ∀ v w : Fin 17, stateCheck 15 16 13 3 5 2 v.val w.val starWeights = true := by decide +kernel
private theorem s5_3 : ∀ v w : Fin 17, stateCheck 15 16 13 3 5 3 v.val w.val starWeights = true := by decide +kernel
private theorem s5_4 : ∀ v w : Fin 17, stateCheck 15 16 13 3 5 4 v.val w.val starWeights = true := by decide +kernel
private theorem s5_5 : ∀ v w : Fin 17, stateCheck 15 16 13 3 5 5 v.val w.val starWeights = true := by decide +kernel
private theorem s5_6 : ∀ v w : Fin 17, stateCheck 15 16 13 3 5 6 v.val w.val starWeights = true := by decide +kernel
private theorem s5_7 : ∀ v w : Fin 17, stateCheck 15 16 13 3 5 7 v.val w.val starWeights = true := by decide +kernel
private theorem s5_8 : ∀ v w : Fin 17, stateCheck 15 16 13 3 5 8 v.val w.val starWeights = true := by decide +kernel
private theorem s5_9 : ∀ v w : Fin 17, stateCheck 15 16 13 3 5 9 v.val w.val starWeights = true := by decide +kernel
private theorem s5_10 : ∀ v w : Fin 17, stateCheck 15 16 13 3 5 10 v.val w.val starWeights = true := by decide +kernel
private theorem s5_11 : ∀ v w : Fin 17, stateCheck 15 16 13 3 5 11 v.val w.val starWeights = true := by decide +kernel
private theorem s5_12 : ∀ v w : Fin 17, stateCheck 15 16 13 3 5 12 v.val w.val starWeights = true := by decide +kernel
private theorem s5_13 : ∀ v w : Fin 17, stateCheck 15 16 13 3 5 13 v.val w.val starWeights = true := by decide +kernel
private theorem s5_14 : ∀ v w : Fin 17, stateCheck 15 16 13 3 5 14 v.val w.val starWeights = true := by decide +kernel
private theorem s5_15 : ∀ v w : Fin 17, stateCheck 15 16 13 3 5 15 v.val w.val starWeights = true := by decide +kernel
private theorem s5_16 : ∀ v w : Fin 17, stateCheck 15 16 13 3 5 16 v.val w.val starWeights = true := by decide +kernel
private theorem s5 : ∀ y v w : Fin 17, stateCheck 15 16 13 3 5 y.val v.val w.val starWeights = true
  | ⟨0,_⟩ => s5_0
  | ⟨1,_⟩ => s5_1
  | ⟨2,_⟩ => s5_2
  | ⟨3,_⟩ => s5_3
  | ⟨4,_⟩ => s5_4
  | ⟨5,_⟩ => s5_5
  | ⟨6,_⟩ => s5_6
  | ⟨7,_⟩ => s5_7
  | ⟨8,_⟩ => s5_8
  | ⟨9,_⟩ => s5_9
  | ⟨10,_⟩ => s5_10
  | ⟨11,_⟩ => s5_11
  | ⟨12,_⟩ => s5_12
  | ⟨13,_⟩ => s5_13
  | ⟨14,_⟩ => s5_14
  | ⟨15,_⟩ => s5_15
  | ⟨16,_⟩ => s5_16
  | ⟨v+17,bad⟩ => by omega
private theorem s6_0 : ∀ v w : Fin 17, stateCheck 15 16 13 3 6 0 v.val w.val starWeights = true := by decide +kernel
private theorem s6_1 : ∀ v w : Fin 17, stateCheck 15 16 13 3 6 1 v.val w.val starWeights = true := by decide +kernel
private theorem s6_2 : ∀ v w : Fin 17, stateCheck 15 16 13 3 6 2 v.val w.val starWeights = true := by decide +kernel
private theorem s6_3 : ∀ v w : Fin 17, stateCheck 15 16 13 3 6 3 v.val w.val starWeights = true := by decide +kernel
private theorem s6_4 : ∀ v w : Fin 17, stateCheck 15 16 13 3 6 4 v.val w.val starWeights = true := by decide +kernel
private theorem s6_5 : ∀ v w : Fin 17, stateCheck 15 16 13 3 6 5 v.val w.val starWeights = true := by decide +kernel
private theorem s6_6 : ∀ v w : Fin 17, stateCheck 15 16 13 3 6 6 v.val w.val starWeights = true := by decide +kernel
private theorem s6_7 : ∀ v w : Fin 17, stateCheck 15 16 13 3 6 7 v.val w.val starWeights = true := by decide +kernel
private theorem s6_8 : ∀ v w : Fin 17, stateCheck 15 16 13 3 6 8 v.val w.val starWeights = true := by decide +kernel
private theorem s6_9 : ∀ v w : Fin 17, stateCheck 15 16 13 3 6 9 v.val w.val starWeights = true := by decide +kernel
private theorem s6_10 : ∀ v w : Fin 17, stateCheck 15 16 13 3 6 10 v.val w.val starWeights = true := by decide +kernel
private theorem s6_11 : ∀ v w : Fin 17, stateCheck 15 16 13 3 6 11 v.val w.val starWeights = true := by decide +kernel
private theorem s6_12 : ∀ v w : Fin 17, stateCheck 15 16 13 3 6 12 v.val w.val starWeights = true := by decide +kernel
private theorem s6_13 : ∀ v w : Fin 17, stateCheck 15 16 13 3 6 13 v.val w.val starWeights = true := by decide +kernel
private theorem s6_14 : ∀ v w : Fin 17, stateCheck 15 16 13 3 6 14 v.val w.val starWeights = true := by decide +kernel
private theorem s6_15 : ∀ v w : Fin 17, stateCheck 15 16 13 3 6 15 v.val w.val starWeights = true := by decide +kernel
private theorem s6_16 : ∀ v w : Fin 17, stateCheck 15 16 13 3 6 16 v.val w.val starWeights = true := by decide +kernel
private theorem s6 : ∀ y v w : Fin 17, stateCheck 15 16 13 3 6 y.val v.val w.val starWeights = true
  | ⟨0,_⟩ => s6_0
  | ⟨1,_⟩ => s6_1
  | ⟨2,_⟩ => s6_2
  | ⟨3,_⟩ => s6_3
  | ⟨4,_⟩ => s6_4
  | ⟨5,_⟩ => s6_5
  | ⟨6,_⟩ => s6_6
  | ⟨7,_⟩ => s6_7
  | ⟨8,_⟩ => s6_8
  | ⟨9,_⟩ => s6_9
  | ⟨10,_⟩ => s6_10
  | ⟨11,_⟩ => s6_11
  | ⟨12,_⟩ => s6_12
  | ⟨13,_⟩ => s6_13
  | ⟨14,_⟩ => s6_14
  | ⟨15,_⟩ => s6_15
  | ⟨16,_⟩ => s6_16
  | ⟨v+17,bad⟩ => by omega
private theorem s7_0 : ∀ v w : Fin 17, stateCheck 15 16 13 3 7 0 v.val w.val starWeights = true := by decide +kernel
private theorem s7_1 : ∀ v w : Fin 17, stateCheck 15 16 13 3 7 1 v.val w.val starWeights = true := by decide +kernel
private theorem s7_2 : ∀ v w : Fin 17, stateCheck 15 16 13 3 7 2 v.val w.val starWeights = true := by decide +kernel
private theorem s7_3 : ∀ v w : Fin 17, stateCheck 15 16 13 3 7 3 v.val w.val starWeights = true := by decide +kernel
private theorem s7_4 : ∀ v w : Fin 17, stateCheck 15 16 13 3 7 4 v.val w.val starWeights = true := by decide +kernel
private theorem s7_5 : ∀ v w : Fin 17, stateCheck 15 16 13 3 7 5 v.val w.val starWeights = true := by decide +kernel
private theorem s7_6 : ∀ v w : Fin 17, stateCheck 15 16 13 3 7 6 v.val w.val starWeights = true := by decide +kernel
private theorem s7_7 : ∀ v w : Fin 17, stateCheck 15 16 13 3 7 7 v.val w.val starWeights = true := by decide +kernel
private theorem s7_8 : ∀ v w : Fin 17, stateCheck 15 16 13 3 7 8 v.val w.val starWeights = true := by decide +kernel
private theorem s7_9 : ∀ v w : Fin 17, stateCheck 15 16 13 3 7 9 v.val w.val starWeights = true := by decide +kernel
private theorem s7_10 : ∀ v w : Fin 17, stateCheck 15 16 13 3 7 10 v.val w.val starWeights = true := by decide +kernel
private theorem s7_11 : ∀ v w : Fin 17, stateCheck 15 16 13 3 7 11 v.val w.val starWeights = true := by decide +kernel
private theorem s7_12 : ∀ v w : Fin 17, stateCheck 15 16 13 3 7 12 v.val w.val starWeights = true := by decide +kernel
private theorem s7_13 : ∀ v w : Fin 17, stateCheck 15 16 13 3 7 13 v.val w.val starWeights = true := by decide +kernel
private theorem s7_14 : ∀ v w : Fin 17, stateCheck 15 16 13 3 7 14 v.val w.val starWeights = true := by decide +kernel
private theorem s7_15 : ∀ v w : Fin 17, stateCheck 15 16 13 3 7 15 v.val w.val starWeights = true := by decide +kernel
private theorem s7_16 : ∀ v w : Fin 17, stateCheck 15 16 13 3 7 16 v.val w.val starWeights = true := by decide +kernel
private theorem s7 : ∀ y v w : Fin 17, stateCheck 15 16 13 3 7 y.val v.val w.val starWeights = true
  | ⟨0,_⟩ => s7_0
  | ⟨1,_⟩ => s7_1
  | ⟨2,_⟩ => s7_2
  | ⟨3,_⟩ => s7_3
  | ⟨4,_⟩ => s7_4
  | ⟨5,_⟩ => s7_5
  | ⟨6,_⟩ => s7_6
  | ⟨7,_⟩ => s7_7
  | ⟨8,_⟩ => s7_8
  | ⟨9,_⟩ => s7_9
  | ⟨10,_⟩ => s7_10
  | ⟨11,_⟩ => s7_11
  | ⟨12,_⟩ => s7_12
  | ⟨13,_⟩ => s7_13
  | ⟨14,_⟩ => s7_14
  | ⟨15,_⟩ => s7_15
  | ⟨16,_⟩ => s7_16
  | ⟨v+17,bad⟩ => by omega
private theorem s8_0 : ∀ v w : Fin 17, stateCheck 15 16 13 3 8 0 v.val w.val starWeights = true := by decide +kernel
private theorem s8_1 : ∀ v w : Fin 17, stateCheck 15 16 13 3 8 1 v.val w.val starWeights = true := by decide +kernel
private theorem s8_2 : ∀ v w : Fin 17, stateCheck 15 16 13 3 8 2 v.val w.val starWeights = true := by decide +kernel
private theorem s8_3 : ∀ v w : Fin 17, stateCheck 15 16 13 3 8 3 v.val w.val starWeights = true := by decide +kernel
private theorem s8_4 : ∀ v w : Fin 17, stateCheck 15 16 13 3 8 4 v.val w.val starWeights = true := by decide +kernel
private theorem s8_5 : ∀ v w : Fin 17, stateCheck 15 16 13 3 8 5 v.val w.val starWeights = true := by decide +kernel
private theorem s8_6 : ∀ v w : Fin 17, stateCheck 15 16 13 3 8 6 v.val w.val starWeights = true := by decide +kernel
private theorem s8_7 : ∀ v w : Fin 17, stateCheck 15 16 13 3 8 7 v.val w.val starWeights = true := by decide +kernel
private theorem s8_8 : ∀ v w : Fin 17, stateCheck 15 16 13 3 8 8 v.val w.val starWeights = true := by decide +kernel
private theorem s8_9 : ∀ v w : Fin 17, stateCheck 15 16 13 3 8 9 v.val w.val starWeights = true := by decide +kernel
private theorem s8_10 : ∀ v w : Fin 17, stateCheck 15 16 13 3 8 10 v.val w.val starWeights = true := by decide +kernel
private theorem s8_11 : ∀ v w : Fin 17, stateCheck 15 16 13 3 8 11 v.val w.val starWeights = true := by decide +kernel
private theorem s8_12 : ∀ v w : Fin 17, stateCheck 15 16 13 3 8 12 v.val w.val starWeights = true := by decide +kernel
private theorem s8_13 : ∀ v w : Fin 17, stateCheck 15 16 13 3 8 13 v.val w.val starWeights = true := by decide +kernel
private theorem s8_14 : ∀ v w : Fin 17, stateCheck 15 16 13 3 8 14 v.val w.val starWeights = true := by decide +kernel
private theorem s8_15 : ∀ v w : Fin 17, stateCheck 15 16 13 3 8 15 v.val w.val starWeights = true := by decide +kernel
private theorem s8_16 : ∀ v w : Fin 17, stateCheck 15 16 13 3 8 16 v.val w.val starWeights = true := by decide +kernel
private theorem s8 : ∀ y v w : Fin 17, stateCheck 15 16 13 3 8 y.val v.val w.val starWeights = true
  | ⟨0,_⟩ => s8_0
  | ⟨1,_⟩ => s8_1
  | ⟨2,_⟩ => s8_2
  | ⟨3,_⟩ => s8_3
  | ⟨4,_⟩ => s8_4
  | ⟨5,_⟩ => s8_5
  | ⟨6,_⟩ => s8_6
  | ⟨7,_⟩ => s8_7
  | ⟨8,_⟩ => s8_8
  | ⟨9,_⟩ => s8_9
  | ⟨10,_⟩ => s8_10
  | ⟨11,_⟩ => s8_11
  | ⟨12,_⟩ => s8_12
  | ⟨13,_⟩ => s8_13
  | ⟨14,_⟩ => s8_14
  | ⟨15,_⟩ => s8_15
  | ⟨16,_⟩ => s8_16
  | ⟨v+17,bad⟩ => by omega
private theorem s9_0 : ∀ v w : Fin 17, stateCheck 15 16 13 3 9 0 v.val w.val starWeights = true := by decide +kernel
private theorem s9_1 : ∀ v w : Fin 17, stateCheck 15 16 13 3 9 1 v.val w.val starWeights = true := by decide +kernel
private theorem s9_2 : ∀ v w : Fin 17, stateCheck 15 16 13 3 9 2 v.val w.val starWeights = true := by decide +kernel
private theorem s9_3 : ∀ v w : Fin 17, stateCheck 15 16 13 3 9 3 v.val w.val starWeights = true := by decide +kernel
private theorem s9_4 : ∀ v w : Fin 17, stateCheck 15 16 13 3 9 4 v.val w.val starWeights = true := by decide +kernel
private theorem s9_5 : ∀ v w : Fin 17, stateCheck 15 16 13 3 9 5 v.val w.val starWeights = true := by decide +kernel
private theorem s9_6 : ∀ v w : Fin 17, stateCheck 15 16 13 3 9 6 v.val w.val starWeights = true := by decide +kernel
private theorem s9_7 : ∀ v w : Fin 17, stateCheck 15 16 13 3 9 7 v.val w.val starWeights = true := by decide +kernel
private theorem s9_8 : ∀ v w : Fin 17, stateCheck 15 16 13 3 9 8 v.val w.val starWeights = true := by decide +kernel
private theorem s9_9 : ∀ v w : Fin 17, stateCheck 15 16 13 3 9 9 v.val w.val starWeights = true := by decide +kernel
private theorem s9_10 : ∀ v w : Fin 17, stateCheck 15 16 13 3 9 10 v.val w.val starWeights = true := by decide +kernel
private theorem s9_11 : ∀ v w : Fin 17, stateCheck 15 16 13 3 9 11 v.val w.val starWeights = true := by decide +kernel
private theorem s9_12 : ∀ v w : Fin 17, stateCheck 15 16 13 3 9 12 v.val w.val starWeights = true := by decide +kernel
private theorem s9_13 : ∀ v w : Fin 17, stateCheck 15 16 13 3 9 13 v.val w.val starWeights = true := by decide +kernel
private theorem s9_14 : ∀ v w : Fin 17, stateCheck 15 16 13 3 9 14 v.val w.val starWeights = true := by decide +kernel
private theorem s9_15 : ∀ v w : Fin 17, stateCheck 15 16 13 3 9 15 v.val w.val starWeights = true := by decide +kernel
private theorem s9_16 : ∀ v w : Fin 17, stateCheck 15 16 13 3 9 16 v.val w.val starWeights = true := by decide +kernel
private theorem s9 : ∀ y v w : Fin 17, stateCheck 15 16 13 3 9 y.val v.val w.val starWeights = true
  | ⟨0,_⟩ => s9_0
  | ⟨1,_⟩ => s9_1
  | ⟨2,_⟩ => s9_2
  | ⟨3,_⟩ => s9_3
  | ⟨4,_⟩ => s9_4
  | ⟨5,_⟩ => s9_5
  | ⟨6,_⟩ => s9_6
  | ⟨7,_⟩ => s9_7
  | ⟨8,_⟩ => s9_8
  | ⟨9,_⟩ => s9_9
  | ⟨10,_⟩ => s9_10
  | ⟨11,_⟩ => s9_11
  | ⟨12,_⟩ => s9_12
  | ⟨13,_⟩ => s9_13
  | ⟨14,_⟩ => s9_14
  | ⟨15,_⟩ => s9_15
  | ⟨16,_⟩ => s9_16
  | ⟨v+17,bad⟩ => by omega
private theorem s10_0 : ∀ v w : Fin 17, stateCheck 15 16 13 3 10 0 v.val w.val starWeights = true := by decide +kernel
private theorem s10_1 : ∀ v w : Fin 17, stateCheck 15 16 13 3 10 1 v.val w.val starWeights = true := by decide +kernel
private theorem s10_2 : ∀ v w : Fin 17, stateCheck 15 16 13 3 10 2 v.val w.val starWeights = true := by decide +kernel
private theorem s10_3 : ∀ v w : Fin 17, stateCheck 15 16 13 3 10 3 v.val w.val starWeights = true := by decide +kernel
private theorem s10_4 : ∀ v w : Fin 17, stateCheck 15 16 13 3 10 4 v.val w.val starWeights = true := by decide +kernel
private theorem s10_5 : ∀ v w : Fin 17, stateCheck 15 16 13 3 10 5 v.val w.val starWeights = true := by decide +kernel
private theorem s10_6 : ∀ v w : Fin 17, stateCheck 15 16 13 3 10 6 v.val w.val starWeights = true := by decide +kernel
private theorem s10_7 : ∀ v w : Fin 17, stateCheck 15 16 13 3 10 7 v.val w.val starWeights = true := by decide +kernel
private theorem s10_8 : ∀ v w : Fin 17, stateCheck 15 16 13 3 10 8 v.val w.val starWeights = true := by decide +kernel
private theorem s10_9 : ∀ v w : Fin 17, stateCheck 15 16 13 3 10 9 v.val w.val starWeights = true := by decide +kernel
private theorem s10_10 : ∀ v w : Fin 17, stateCheck 15 16 13 3 10 10 v.val w.val starWeights = true := by decide +kernel
private theorem s10_11 : ∀ v w : Fin 17, stateCheck 15 16 13 3 10 11 v.val w.val starWeights = true := by decide +kernel
private theorem s10_12 : ∀ v w : Fin 17, stateCheck 15 16 13 3 10 12 v.val w.val starWeights = true := by decide +kernel
private theorem s10_13 : ∀ v w : Fin 17, stateCheck 15 16 13 3 10 13 v.val w.val starWeights = true := by decide +kernel
private theorem s10_14 : ∀ v w : Fin 17, stateCheck 15 16 13 3 10 14 v.val w.val starWeights = true := by decide +kernel
private theorem s10_15 : ∀ v w : Fin 17, stateCheck 15 16 13 3 10 15 v.val w.val starWeights = true := by decide +kernel
private theorem s10_16 : ∀ v w : Fin 17, stateCheck 15 16 13 3 10 16 v.val w.val starWeights = true := by decide +kernel
private theorem s10 : ∀ y v w : Fin 17, stateCheck 15 16 13 3 10 y.val v.val w.val starWeights = true
  | ⟨0,_⟩ => s10_0
  | ⟨1,_⟩ => s10_1
  | ⟨2,_⟩ => s10_2
  | ⟨3,_⟩ => s10_3
  | ⟨4,_⟩ => s10_4
  | ⟨5,_⟩ => s10_5
  | ⟨6,_⟩ => s10_6
  | ⟨7,_⟩ => s10_7
  | ⟨8,_⟩ => s10_8
  | ⟨9,_⟩ => s10_9
  | ⟨10,_⟩ => s10_10
  | ⟨11,_⟩ => s10_11
  | ⟨12,_⟩ => s10_12
  | ⟨13,_⟩ => s10_13
  | ⟨14,_⟩ => s10_14
  | ⟨15,_⟩ => s10_15
  | ⟨16,_⟩ => s10_16
  | ⟨v+17,bad⟩ => by omega
private theorem s11_0 : ∀ v w : Fin 17, stateCheck 15 16 13 3 11 0 v.val w.val starWeights = true := by decide +kernel
private theorem s11_1 : ∀ v w : Fin 17, stateCheck 15 16 13 3 11 1 v.val w.val starWeights = true := by decide +kernel
private theorem s11_2 : ∀ v w : Fin 17, stateCheck 15 16 13 3 11 2 v.val w.val starWeights = true := by decide +kernel
private theorem s11_3 : ∀ v w : Fin 17, stateCheck 15 16 13 3 11 3 v.val w.val starWeights = true := by decide +kernel
private theorem s11_4 : ∀ v w : Fin 17, stateCheck 15 16 13 3 11 4 v.val w.val starWeights = true := by decide +kernel
private theorem s11_5 : ∀ v w : Fin 17, stateCheck 15 16 13 3 11 5 v.val w.val starWeights = true := by decide +kernel
private theorem s11_6 : ∀ v w : Fin 17, stateCheck 15 16 13 3 11 6 v.val w.val starWeights = true := by decide +kernel
private theorem s11_7 : ∀ v w : Fin 17, stateCheck 15 16 13 3 11 7 v.val w.val starWeights = true := by decide +kernel
private theorem s11_8 : ∀ v w : Fin 17, stateCheck 15 16 13 3 11 8 v.val w.val starWeights = true := by decide +kernel
private theorem s11_9 : ∀ v w : Fin 17, stateCheck 15 16 13 3 11 9 v.val w.val starWeights = true := by decide +kernel
private theorem s11_10 : ∀ v w : Fin 17, stateCheck 15 16 13 3 11 10 v.val w.val starWeights = true := by decide +kernel
private theorem s11_11 : ∀ v w : Fin 17, stateCheck 15 16 13 3 11 11 v.val w.val starWeights = true := by decide +kernel
private theorem s11_12 : ∀ v w : Fin 17, stateCheck 15 16 13 3 11 12 v.val w.val starWeights = true := by decide +kernel
private theorem s11_13 : ∀ v w : Fin 17, stateCheck 15 16 13 3 11 13 v.val w.val starWeights = true := by decide +kernel
private theorem s11_14 : ∀ v w : Fin 17, stateCheck 15 16 13 3 11 14 v.val w.val starWeights = true := by decide +kernel
private theorem s11_15 : ∀ v w : Fin 17, stateCheck 15 16 13 3 11 15 v.val w.val starWeights = true := by decide +kernel
private theorem s11_16 : ∀ v w : Fin 17, stateCheck 15 16 13 3 11 16 v.val w.val starWeights = true := by decide +kernel
private theorem s11 : ∀ y v w : Fin 17, stateCheck 15 16 13 3 11 y.val v.val w.val starWeights = true
  | ⟨0,_⟩ => s11_0
  | ⟨1,_⟩ => s11_1
  | ⟨2,_⟩ => s11_2
  | ⟨3,_⟩ => s11_3
  | ⟨4,_⟩ => s11_4
  | ⟨5,_⟩ => s11_5
  | ⟨6,_⟩ => s11_6
  | ⟨7,_⟩ => s11_7
  | ⟨8,_⟩ => s11_8
  | ⟨9,_⟩ => s11_9
  | ⟨10,_⟩ => s11_10
  | ⟨11,_⟩ => s11_11
  | ⟨12,_⟩ => s11_12
  | ⟨13,_⟩ => s11_13
  | ⟨14,_⟩ => s11_14
  | ⟨15,_⟩ => s11_15
  | ⟨16,_⟩ => s11_16
  | ⟨v+17,bad⟩ => by omega
private theorem s12_0 : ∀ v w : Fin 17, stateCheck 15 16 13 3 12 0 v.val w.val starWeights = true := by decide +kernel
private theorem s12_1 : ∀ v w : Fin 17, stateCheck 15 16 13 3 12 1 v.val w.val starWeights = true := by decide +kernel
private theorem s12_2 : ∀ v w : Fin 17, stateCheck 15 16 13 3 12 2 v.val w.val starWeights = true := by decide +kernel
private theorem s12_3 : ∀ v w : Fin 17, stateCheck 15 16 13 3 12 3 v.val w.val starWeights = true := by decide +kernel
private theorem s12_4 : ∀ v w : Fin 17, stateCheck 15 16 13 3 12 4 v.val w.val starWeights = true := by decide +kernel
private theorem s12_5 : ∀ v w : Fin 17, stateCheck 15 16 13 3 12 5 v.val w.val starWeights = true := by decide +kernel
private theorem s12_6 : ∀ v w : Fin 17, stateCheck 15 16 13 3 12 6 v.val w.val starWeights = true := by decide +kernel
private theorem s12_7 : ∀ v w : Fin 17, stateCheck 15 16 13 3 12 7 v.val w.val starWeights = true := by decide +kernel
private theorem s12_8 : ∀ v w : Fin 17, stateCheck 15 16 13 3 12 8 v.val w.val starWeights = true := by decide +kernel
private theorem s12_9 : ∀ v w : Fin 17, stateCheck 15 16 13 3 12 9 v.val w.val starWeights = true := by decide +kernel
private theorem s12_10 : ∀ v w : Fin 17, stateCheck 15 16 13 3 12 10 v.val w.val starWeights = true := by decide +kernel
private theorem s12_11 : ∀ v w : Fin 17, stateCheck 15 16 13 3 12 11 v.val w.val starWeights = true := by decide +kernel
private theorem s12_12 : ∀ v w : Fin 17, stateCheck 15 16 13 3 12 12 v.val w.val starWeights = true := by decide +kernel
private theorem s12_13 : ∀ v w : Fin 17, stateCheck 15 16 13 3 12 13 v.val w.val starWeights = true := by decide +kernel
private theorem s12_14 : ∀ v w : Fin 17, stateCheck 15 16 13 3 12 14 v.val w.val starWeights = true := by decide +kernel
private theorem s12_15 : ∀ v w : Fin 17, stateCheck 15 16 13 3 12 15 v.val w.val starWeights = true := by decide +kernel
private theorem s12_16 : ∀ v w : Fin 17, stateCheck 15 16 13 3 12 16 v.val w.val starWeights = true := by decide +kernel
private theorem s12 : ∀ y v w : Fin 17, stateCheck 15 16 13 3 12 y.val v.val w.val starWeights = true
  | ⟨0,_⟩ => s12_0
  | ⟨1,_⟩ => s12_1
  | ⟨2,_⟩ => s12_2
  | ⟨3,_⟩ => s12_3
  | ⟨4,_⟩ => s12_4
  | ⟨5,_⟩ => s12_5
  | ⟨6,_⟩ => s12_6
  | ⟨7,_⟩ => s12_7
  | ⟨8,_⟩ => s12_8
  | ⟨9,_⟩ => s12_9
  | ⟨10,_⟩ => s12_10
  | ⟨11,_⟩ => s12_11
  | ⟨12,_⟩ => s12_12
  | ⟨13,_⟩ => s12_13
  | ⟨14,_⟩ => s12_14
  | ⟨15,_⟩ => s12_15
  | ⟨16,_⟩ => s12_16
  | ⟨v+17,bad⟩ => by omega
private theorem s13_0 : ∀ v w : Fin 17, stateCheck 15 16 13 3 13 0 v.val w.val starWeights = true := by decide +kernel
private theorem s13_1 : ∀ v w : Fin 17, stateCheck 15 16 13 3 13 1 v.val w.val starWeights = true := by decide +kernel
private theorem s13_2 : ∀ v w : Fin 17, stateCheck 15 16 13 3 13 2 v.val w.val starWeights = true := by decide +kernel
private theorem s13_3 : ∀ v w : Fin 17, stateCheck 15 16 13 3 13 3 v.val w.val starWeights = true := by decide +kernel
private theorem s13_4 : ∀ v w : Fin 17, stateCheck 15 16 13 3 13 4 v.val w.val starWeights = true := by decide +kernel
private theorem s13_5 : ∀ v w : Fin 17, stateCheck 15 16 13 3 13 5 v.val w.val starWeights = true := by decide +kernel
private theorem s13_6 : ∀ v w : Fin 17, stateCheck 15 16 13 3 13 6 v.val w.val starWeights = true := by decide +kernel
private theorem s13_7 : ∀ v w : Fin 17, stateCheck 15 16 13 3 13 7 v.val w.val starWeights = true := by decide +kernel
private theorem s13_8 : ∀ v w : Fin 17, stateCheck 15 16 13 3 13 8 v.val w.val starWeights = true := by decide +kernel
private theorem s13_9 : ∀ v w : Fin 17, stateCheck 15 16 13 3 13 9 v.val w.val starWeights = true := by decide +kernel
private theorem s13_10 : ∀ v w : Fin 17, stateCheck 15 16 13 3 13 10 v.val w.val starWeights = true := by decide +kernel
private theorem s13_11 : ∀ v w : Fin 17, stateCheck 15 16 13 3 13 11 v.val w.val starWeights = true := by decide +kernel
private theorem s13_12 : ∀ v w : Fin 17, stateCheck 15 16 13 3 13 12 v.val w.val starWeights = true := by decide +kernel
private theorem s13_13 : ∀ v w : Fin 17, stateCheck 15 16 13 3 13 13 v.val w.val starWeights = true := by decide +kernel
private theorem s13_14 : ∀ v w : Fin 17, stateCheck 15 16 13 3 13 14 v.val w.val starWeights = true := by decide +kernel
private theorem s13_15 : ∀ v w : Fin 17, stateCheck 15 16 13 3 13 15 v.val w.val starWeights = true := by decide +kernel
private theorem s13_16 : ∀ v w : Fin 17, stateCheck 15 16 13 3 13 16 v.val w.val starWeights = true := by decide +kernel
private theorem s13 : ∀ y v w : Fin 17, stateCheck 15 16 13 3 13 y.val v.val w.val starWeights = true
  | ⟨0,_⟩ => s13_0
  | ⟨1,_⟩ => s13_1
  | ⟨2,_⟩ => s13_2
  | ⟨3,_⟩ => s13_3
  | ⟨4,_⟩ => s13_4
  | ⟨5,_⟩ => s13_5
  | ⟨6,_⟩ => s13_6
  | ⟨7,_⟩ => s13_7
  | ⟨8,_⟩ => s13_8
  | ⟨9,_⟩ => s13_9
  | ⟨10,_⟩ => s13_10
  | ⟨11,_⟩ => s13_11
  | ⟨12,_⟩ => s13_12
  | ⟨13,_⟩ => s13_13
  | ⟨14,_⟩ => s13_14
  | ⟨15,_⟩ => s13_15
  | ⟨16,_⟩ => s13_16
  | ⟨v+17,bad⟩ => by omega
private theorem s14_0 : ∀ v w : Fin 17, stateCheck 15 16 13 3 14 0 v.val w.val starWeights = true := by decide +kernel
private theorem s14_1 : ∀ v w : Fin 17, stateCheck 15 16 13 3 14 1 v.val w.val starWeights = true := by decide +kernel
private theorem s14_2 : ∀ v w : Fin 17, stateCheck 15 16 13 3 14 2 v.val w.val starWeights = true := by decide +kernel
private theorem s14_3 : ∀ v w : Fin 17, stateCheck 15 16 13 3 14 3 v.val w.val starWeights = true := by decide +kernel
private theorem s14_4 : ∀ v w : Fin 17, stateCheck 15 16 13 3 14 4 v.val w.val starWeights = true := by decide +kernel
private theorem s14_5 : ∀ v w : Fin 17, stateCheck 15 16 13 3 14 5 v.val w.val starWeights = true := by decide +kernel
private theorem s14_6 : ∀ v w : Fin 17, stateCheck 15 16 13 3 14 6 v.val w.val starWeights = true := by decide +kernel
private theorem s14_7 : ∀ v w : Fin 17, stateCheck 15 16 13 3 14 7 v.val w.val starWeights = true := by decide +kernel
private theorem s14_8 : ∀ v w : Fin 17, stateCheck 15 16 13 3 14 8 v.val w.val starWeights = true := by decide +kernel
private theorem s14_9 : ∀ v w : Fin 17, stateCheck 15 16 13 3 14 9 v.val w.val starWeights = true := by decide +kernel
private theorem s14_10 : ∀ v w : Fin 17, stateCheck 15 16 13 3 14 10 v.val w.val starWeights = true := by decide +kernel
private theorem s14_11 : ∀ v w : Fin 17, stateCheck 15 16 13 3 14 11 v.val w.val starWeights = true := by decide +kernel
private theorem s14_12 : ∀ v w : Fin 17, stateCheck 15 16 13 3 14 12 v.val w.val starWeights = true := by decide +kernel
private theorem s14_13 : ∀ v w : Fin 17, stateCheck 15 16 13 3 14 13 v.val w.val starWeights = true := by decide +kernel
private theorem s14_14 : ∀ v w : Fin 17, stateCheck 15 16 13 3 14 14 v.val w.val starWeights = true := by decide +kernel
private theorem s14_15 : ∀ v w : Fin 17, stateCheck 15 16 13 3 14 15 v.val w.val starWeights = true := by decide +kernel
private theorem s14_16 : ∀ v w : Fin 17, stateCheck 15 16 13 3 14 16 v.val w.val starWeights = true := by decide +kernel
private theorem s14 : ∀ y v w : Fin 17, stateCheck 15 16 13 3 14 y.val v.val w.val starWeights = true
  | ⟨0,_⟩ => s14_0
  | ⟨1,_⟩ => s14_1
  | ⟨2,_⟩ => s14_2
  | ⟨3,_⟩ => s14_3
  | ⟨4,_⟩ => s14_4
  | ⟨5,_⟩ => s14_5
  | ⟨6,_⟩ => s14_6
  | ⟨7,_⟩ => s14_7
  | ⟨8,_⟩ => s14_8
  | ⟨9,_⟩ => s14_9
  | ⟨10,_⟩ => s14_10
  | ⟨11,_⟩ => s14_11
  | ⟨12,_⟩ => s14_12
  | ⟨13,_⟩ => s14_13
  | ⟨14,_⟩ => s14_14
  | ⟨15,_⟩ => s14_15
  | ⟨16,_⟩ => s14_16
  | ⟨v+17,bad⟩ => by omega
private theorem s15_0 : ∀ v w : Fin 17, stateCheck 15 16 13 3 15 0 v.val w.val starWeights = true := by decide +kernel
private theorem s15_1 : ∀ v w : Fin 17, stateCheck 15 16 13 3 15 1 v.val w.val starWeights = true := by decide +kernel
private theorem s15_2 : ∀ v w : Fin 17, stateCheck 15 16 13 3 15 2 v.val w.val starWeights = true := by decide +kernel
private theorem s15_3 : ∀ v w : Fin 17, stateCheck 15 16 13 3 15 3 v.val w.val starWeights = true := by decide +kernel
private theorem s15_4 : ∀ v w : Fin 17, stateCheck 15 16 13 3 15 4 v.val w.val starWeights = true := by decide +kernel
private theorem s15_5 : ∀ v w : Fin 17, stateCheck 15 16 13 3 15 5 v.val w.val starWeights = true := by decide +kernel
private theorem s15_6 : ∀ v w : Fin 17, stateCheck 15 16 13 3 15 6 v.val w.val starWeights = true := by decide +kernel
private theorem s15_7 : ∀ v w : Fin 17, stateCheck 15 16 13 3 15 7 v.val w.val starWeights = true := by decide +kernel
private theorem s15_8 : ∀ v w : Fin 17, stateCheck 15 16 13 3 15 8 v.val w.val starWeights = true := by decide +kernel
private theorem s15_9 : ∀ v w : Fin 17, stateCheck 15 16 13 3 15 9 v.val w.val starWeights = true := by decide +kernel
private theorem s15_10 : ∀ v w : Fin 17, stateCheck 15 16 13 3 15 10 v.val w.val starWeights = true := by decide +kernel
private theorem s15_11 : ∀ v w : Fin 17, stateCheck 15 16 13 3 15 11 v.val w.val starWeights = true := by decide +kernel
private theorem s15_12 : ∀ v w : Fin 17, stateCheck 15 16 13 3 15 12 v.val w.val starWeights = true := by decide +kernel
private theorem s15_13 : ∀ v w : Fin 17, stateCheck 15 16 13 3 15 13 v.val w.val starWeights = true := by decide +kernel
private theorem s15_14 : ∀ v w : Fin 17, stateCheck 15 16 13 3 15 14 v.val w.val starWeights = true := by decide +kernel
private theorem s15_15 : ∀ v w : Fin 17, stateCheck 15 16 13 3 15 15 v.val w.val starWeights = true := by decide +kernel
private theorem s15_16 : ∀ v w : Fin 17, stateCheck 15 16 13 3 15 16 v.val w.val starWeights = true := by decide +kernel
private theorem s15 : ∀ y v w : Fin 17, stateCheck 15 16 13 3 15 y.val v.val w.val starWeights = true
  | ⟨0,_⟩ => s15_0
  | ⟨1,_⟩ => s15_1
  | ⟨2,_⟩ => s15_2
  | ⟨3,_⟩ => s15_3
  | ⟨4,_⟩ => s15_4
  | ⟨5,_⟩ => s15_5
  | ⟨6,_⟩ => s15_6
  | ⟨7,_⟩ => s15_7
  | ⟨8,_⟩ => s15_8
  | ⟨9,_⟩ => s15_9
  | ⟨10,_⟩ => s15_10
  | ⟨11,_⟩ => s15_11
  | ⟨12,_⟩ => s15_12
  | ⟨13,_⟩ => s15_13
  | ⟨14,_⟩ => s15_14
  | ⟨15,_⟩ => s15_15
  | ⟨16,_⟩ => s15_16
  | ⟨v+17,bad⟩ => by omega
private theorem s16_0 : ∀ v w : Fin 17, stateCheck 15 16 13 3 16 0 v.val w.val starWeights = true := by decide +kernel
private theorem s16_1 : ∀ v w : Fin 17, stateCheck 15 16 13 3 16 1 v.val w.val starWeights = true := by decide +kernel
private theorem s16_2 : ∀ v w : Fin 17, stateCheck 15 16 13 3 16 2 v.val w.val starWeights = true := by decide +kernel
private theorem s16_3 : ∀ v w : Fin 17, stateCheck 15 16 13 3 16 3 v.val w.val starWeights = true := by decide +kernel
private theorem s16_4 : ∀ v w : Fin 17, stateCheck 15 16 13 3 16 4 v.val w.val starWeights = true := by decide +kernel
private theorem s16_5 : ∀ v w : Fin 17, stateCheck 15 16 13 3 16 5 v.val w.val starWeights = true := by decide +kernel
private theorem s16_6 : ∀ v w : Fin 17, stateCheck 15 16 13 3 16 6 v.val w.val starWeights = true := by decide +kernel
private theorem s16_7 : ∀ v w : Fin 17, stateCheck 15 16 13 3 16 7 v.val w.val starWeights = true := by decide +kernel
private theorem s16_8 : ∀ v w : Fin 17, stateCheck 15 16 13 3 16 8 v.val w.val starWeights = true := by decide +kernel
private theorem s16_9 : ∀ v w : Fin 17, stateCheck 15 16 13 3 16 9 v.val w.val starWeights = true := by decide +kernel
private theorem s16_10 : ∀ v w : Fin 17, stateCheck 15 16 13 3 16 10 v.val w.val starWeights = true := by decide +kernel
private theorem s16_11 : ∀ v w : Fin 17, stateCheck 15 16 13 3 16 11 v.val w.val starWeights = true := by decide +kernel
private theorem s16_12 : ∀ v w : Fin 17, stateCheck 15 16 13 3 16 12 v.val w.val starWeights = true := by decide +kernel
private theorem s16_13 : ∀ v w : Fin 17, stateCheck 15 16 13 3 16 13 v.val w.val starWeights = true := by decide +kernel
private theorem s16_14 : ∀ v w : Fin 17, stateCheck 15 16 13 3 16 14 v.val w.val starWeights = true := by decide +kernel
private theorem s16_15 : ∀ v w : Fin 17, stateCheck 15 16 13 3 16 15 v.val w.val starWeights = true := by decide +kernel
private theorem s16_16 : ∀ v w : Fin 17, stateCheck 15 16 13 3 16 16 v.val w.val starWeights = true := by decide +kernel
private theorem s16 : ∀ y v w : Fin 17, stateCheck 15 16 13 3 16 y.val v.val w.val starWeights = true
  | ⟨0,_⟩ => s16_0
  | ⟨1,_⟩ => s16_1
  | ⟨2,_⟩ => s16_2
  | ⟨3,_⟩ => s16_3
  | ⟨4,_⟩ => s16_4
  | ⟨5,_⟩ => s16_5
  | ⟨6,_⟩ => s16_6
  | ⟨7,_⟩ => s16_7
  | ⟨8,_⟩ => s16_8
  | ⟨9,_⟩ => s16_9
  | ⟨10,_⟩ => s16_10
  | ⟨11,_⟩ => s16_11
  | ⟨12,_⟩ => s16_12
  | ⟨13,_⟩ => s16_13
  | ⟨14,_⟩ => s16_14
  | ⟨15,_⟩ => s16_15
  | ⟨16,_⟩ => s16_16
  | ⟨v+17,bad⟩ => by omega
theorem states3 : ∀ x y v w : Fin 17, stateCheck 15 16 13 3 x.val y.val v.val w.val starWeights = true
  | ⟨0,_⟩ => s0
  | ⟨1,_⟩ => s1
  | ⟨2,_⟩ => s2
  | ⟨3,_⟩ => s3
  | ⟨4,_⟩ => s4
  | ⟨5,_⟩ => s5
  | ⟨6,_⟩ => s6
  | ⟨7,_⟩ => s7
  | ⟨8,_⟩ => s8
  | ⟨9,_⟩ => s9
  | ⟨10,_⟩ => s10
  | ⟨11,_⟩ => s11
  | ⟨12,_⟩ => s12
  | ⟨13,_⟩ => s13
  | ⟨14,_⟩ => s14
  | ⟨15,_⟩ => s15
  | ⟨16,_⟩ => s16
  | ⟨v+17,bad⟩ => by omega

end CH.CompromiseGeneric.Cases.n45_d15_h16_r0
