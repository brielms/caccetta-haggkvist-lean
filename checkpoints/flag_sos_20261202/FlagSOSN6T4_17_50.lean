import checkpoints.flag_sos_20261202.TriangleAmplification
import checkpoints.flag_sos_20261202.FlagSOSN6T4_17_50Eval_0
import checkpoints.flag_sos_20261202.FlagSOSN6T4_17_50Eval_1
import checkpoints.flag_sos_20261202.FlagSOSN6T4_17_50Eval_2
import checkpoints.flag_sos_20261202.FlagSOSN6T4_17_50Eval_3

/-!
# Exact Finite-`n` Integer Sum-of-Squares Proof for `q = 3` (`α = 17/50 = 0.34000`)

Active-set `N = 6` (`t = 2` + `11` active `t = 4` blocks, total rank `144`).
Proves that every finite loopless digraph on `n ≥ 1` vertices with minimum
out-degree `r` satisfying `17 * n ≤ 50 * r` contains a directed cycle
of length at most `3`.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace LeanCH.FlagSOS

open Finset

private theorem hN6_t0 : 0 + 3 + 3 = 6 := rfl
private theorem hN6_t2 : 2 + 2 + 2 = 6 := rfl
private theorem hN6_t4 : 4 + 1 + 1 = 6 := rfl

private def w0Fun (col : BinTree Int) (K : FinDigraph 3) : Int :=
  col.get (code3T0H K 0 1 2)

private def w2Fun0 (col : BinTree Int) (K : FinDigraph 4) : Int :=
  if edgeTritH K 0 1 == 2 then col.get (c5Fl0Tree.get (code5T2H K 0 1 2 3)) else 0

private def w2Fun1 (col : BinTree Int) (K : FinDigraph 4) : Int :=
  if edgeTritH K 0 1 == 0 then col.get (c5Fl1Tree.get (code5T2H K 0 1 2 3)) else 0

private def w4Fun (targetC6 : Nat) (col : BinTree Int) (K : FinDigraph 5) : Int :=
  if code6T4H K 0 1 2 3 == targetC6 then col.get (trit4H K 0 1 2 3 4) else 0

private def y6Fun (K : FinDigraph 4) : Int :=
  Y_T4_17_50_Tree.get (code4H K 0 1 2 3)

private def F6_sos0 (H : FinDigraph 6) : Int :=
  w0Fun V0_T4_17_50_0 (subLeft hN6_t0 H) * w0Fun V0_T4_17_50_0 (subRight hN6_t0 H)

private def F6_sos2 (H : FinDigraph 6) : Int :=
  w2Fun0 V1_T4_17_50_0 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_0 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_1 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_1 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_2 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_2 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_3 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_3 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_4 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_4 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_5 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_5 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_6 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_6 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_7 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_7 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_8 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_8 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_9 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_9 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_10 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_10 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_11 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_11 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_12 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_12 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_13 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_13 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_14 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_14 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_15 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_15 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_16 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_16 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_17 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_17 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_18 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_18 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_19 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_19 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_20 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_20 (subRight hN6_t2 H) +
  w2Fun0 V1_T4_17_50_21 (subLeft hN6_t2 H) * w2Fun0 V1_T4_17_50_21 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_0 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_0 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_1 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_1 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_2 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_2 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_3 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_3 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_4 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_4 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_5 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_5 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_6 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_6 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_7 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_7 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_8 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_8 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_9 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_9 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_10 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_10 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_11 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_11 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_12 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_12 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_13 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_13 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_14 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_14 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_15 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_15 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_16 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_16 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_17 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_17 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_18 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_18 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_19 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_19 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_20 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_20 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_21 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_21 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_22 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_22 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_23 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_23 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_24 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_24 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_25 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_25 (subRight hN6_t2 H) +
  w2Fun1 V2_T4_17_50_26 (subLeft hN6_t2 H) * w2Fun1 V2_T4_17_50_26 (subRight hN6_t2 H)

private def F6_sos4 (H : FinDigraph 6) : Int :=
  w4Fun 674 V4_T4_17_50_0_0 (subLeft hN6_t4 H) * w4Fun 674 V4_T4_17_50_0_0 (subRight hN6_t4 H) +
  w4Fun 674 V4_T4_17_50_0_1 (subLeft hN6_t4 H) * w4Fun 674 V4_T4_17_50_0_1 (subRight hN6_t4 H) +
  w4Fun 674 V4_T4_17_50_0_2 (subLeft hN6_t4 H) * w4Fun 674 V4_T4_17_50_0_2 (subRight hN6_t4 H) +
  w4Fun 674 V4_T4_17_50_0_3 (subLeft hN6_t4 H) * w4Fun 674 V4_T4_17_50_0_3 (subRight hN6_t4 H) +
  w4Fun 674 V4_T4_17_50_0_4 (subLeft hN6_t4 H) * w4Fun 674 V4_T4_17_50_0_4 (subRight hN6_t4 H) +
  w4Fun 674 V4_T4_17_50_0_5 (subLeft hN6_t4 H) * w4Fun 674 V4_T4_17_50_0_5 (subRight hN6_t4 H) +
  w4Fun 674 V4_T4_17_50_0_6 (subLeft hN6_t4 H) * w4Fun 674 V4_T4_17_50_0_6 (subRight hN6_t4 H) +
  w4Fun 263 V4_T4_17_50_1_0 (subLeft hN6_t4 H) * w4Fun 263 V4_T4_17_50_1_0 (subRight hN6_t4 H) +
  w4Fun 263 V4_T4_17_50_1_1 (subLeft hN6_t4 H) * w4Fun 263 V4_T4_17_50_1_1 (subRight hN6_t4 H) +
  w4Fun 263 V4_T4_17_50_1_2 (subLeft hN6_t4 H) * w4Fun 263 V4_T4_17_50_1_2 (subRight hN6_t4 H) +
  w4Fun 263 V4_T4_17_50_1_3 (subLeft hN6_t4 H) * w4Fun 263 V4_T4_17_50_1_3 (subRight hN6_t4 H) +
  w4Fun 263 V4_T4_17_50_1_4 (subLeft hN6_t4 H) * w4Fun 263 V4_T4_17_50_1_4 (subRight hN6_t4 H) +
  w4Fun 263 V4_T4_17_50_1_5 (subLeft hN6_t4 H) * w4Fun 263 V4_T4_17_50_1_5 (subRight hN6_t4 H) +
  w4Fun 263 V4_T4_17_50_1_6 (subLeft hN6_t4 H) * w4Fun 263 V4_T4_17_50_1_6 (subRight hN6_t4 H) +
  w4Fun 263 V4_T4_17_50_1_7 (subLeft hN6_t4 H) * w4Fun 263 V4_T4_17_50_1_7 (subRight hN6_t4 H) +
  w4Fun 263 V4_T4_17_50_1_8 (subLeft hN6_t4 H) * w4Fun 263 V4_T4_17_50_1_8 (subRight hN6_t4 H) +
  w4Fun 537 V4_T4_17_50_2_0 (subLeft hN6_t4 H) * w4Fun 537 V4_T4_17_50_2_0 (subRight hN6_t4 H) +
  w4Fun 537 V4_T4_17_50_2_1 (subLeft hN6_t4 H) * w4Fun 537 V4_T4_17_50_2_1 (subRight hN6_t4 H) +
  w4Fun 537 V4_T4_17_50_2_2 (subLeft hN6_t4 H) * w4Fun 537 V4_T4_17_50_2_2 (subRight hN6_t4 H) +
  w4Fun 537 V4_T4_17_50_2_3 (subLeft hN6_t4 H) * w4Fun 537 V4_T4_17_50_2_3 (subRight hN6_t4 H) +
  w4Fun 537 V4_T4_17_50_2_4 (subLeft hN6_t4 H) * w4Fun 537 V4_T4_17_50_2_4 (subRight hN6_t4 H) +
  w4Fun 537 V4_T4_17_50_2_5 (subLeft hN6_t4 H) * w4Fun 537 V4_T4_17_50_2_5 (subRight hN6_t4 H) +
  w4Fun 537 V4_T4_17_50_2_6 (subLeft hN6_t4 H) * w4Fun 537 V4_T4_17_50_2_6 (subRight hN6_t4 H) +
  w4Fun 537 V4_T4_17_50_2_7 (subLeft hN6_t4 H) * w4Fun 537 V4_T4_17_50_2_7 (subRight hN6_t4 H) +
  w4Fun 537 V4_T4_17_50_2_8 (subLeft hN6_t4 H) * w4Fun 537 V4_T4_17_50_2_8 (subRight hN6_t4 H) +
  w4Fun 537 V4_T4_17_50_2_9 (subLeft hN6_t4 H) * w4Fun 537 V4_T4_17_50_2_9 (subRight hN6_t4 H) +
  w4Fun 537 V4_T4_17_50_2_10 (subLeft hN6_t4 H) * w4Fun 537 V4_T4_17_50_2_10 (subRight hN6_t4 H) +
  w4Fun 654 V4_T4_17_50_3_0 (subLeft hN6_t4 H) * w4Fun 654 V4_T4_17_50_3_0 (subRight hN6_t4 H) +
  w4Fun 654 V4_T4_17_50_3_1 (subLeft hN6_t4 H) * w4Fun 654 V4_T4_17_50_3_1 (subRight hN6_t4 H) +
  w4Fun 654 V4_T4_17_50_3_2 (subLeft hN6_t4 H) * w4Fun 654 V4_T4_17_50_3_2 (subRight hN6_t4 H) +
  w4Fun 654 V4_T4_17_50_3_3 (subLeft hN6_t4 H) * w4Fun 654 V4_T4_17_50_3_3 (subRight hN6_t4 H) +
  w4Fun 654 V4_T4_17_50_3_4 (subLeft hN6_t4 H) * w4Fun 654 V4_T4_17_50_3_4 (subRight hN6_t4 H) +
  w4Fun 654 V4_T4_17_50_3_5 (subLeft hN6_t4 H) * w4Fun 654 V4_T4_17_50_3_5 (subRight hN6_t4 H) +
  w4Fun 654 V4_T4_17_50_3_6 (subLeft hN6_t4 H) * w4Fun 654 V4_T4_17_50_3_6 (subRight hN6_t4 H) +
  w4Fun 654 V4_T4_17_50_3_7 (subLeft hN6_t4 H) * w4Fun 654 V4_T4_17_50_3_7 (subRight hN6_t4 H) +
  w4Fun 654 V4_T4_17_50_3_8 (subLeft hN6_t4 H) * w4Fun 654 V4_T4_17_50_3_8 (subRight hN6_t4 H) +
  w4Fun 654 V4_T4_17_50_3_9 (subLeft hN6_t4 H) * w4Fun 654 V4_T4_17_50_3_9 (subRight hN6_t4 H) +
  w4Fun 168 V4_T4_17_50_4_0 (subLeft hN6_t4 H) * w4Fun 168 V4_T4_17_50_4_0 (subRight hN6_t4 H) +
  w4Fun 168 V4_T4_17_50_4_1 (subLeft hN6_t4 H) * w4Fun 168 V4_T4_17_50_4_1 (subRight hN6_t4 H) +
  w4Fun 168 V4_T4_17_50_4_2 (subLeft hN6_t4 H) * w4Fun 168 V4_T4_17_50_4_2 (subRight hN6_t4 H) +
  w4Fun 168 V4_T4_17_50_4_3 (subLeft hN6_t4 H) * w4Fun 168 V4_T4_17_50_4_3 (subRight hN6_t4 H) +
  w4Fun 168 V4_T4_17_50_4_4 (subLeft hN6_t4 H) * w4Fun 168 V4_T4_17_50_4_4 (subRight hN6_t4 H) +
  w4Fun 573 V4_T4_17_50_5_0 (subLeft hN6_t4 H) * w4Fun 573 V4_T4_17_50_5_0 (subRight hN6_t4 H) +
  w4Fun 573 V4_T4_17_50_5_1 (subLeft hN6_t4 H) * w4Fun 573 V4_T4_17_50_5_1 (subRight hN6_t4 H) +
  w4Fun 573 V4_T4_17_50_5_2 (subLeft hN6_t4 H) * w4Fun 573 V4_T4_17_50_5_2 (subRight hN6_t4 H) +
  w4Fun 573 V4_T4_17_50_5_3 (subLeft hN6_t4 H) * w4Fun 573 V4_T4_17_50_5_3 (subRight hN6_t4 H) +
  w4Fun 573 V4_T4_17_50_5_4 (subLeft hN6_t4 H) * w4Fun 573 V4_T4_17_50_5_4 (subRight hN6_t4 H) +
  w4Fun 573 V4_T4_17_50_5_5 (subLeft hN6_t4 H) * w4Fun 573 V4_T4_17_50_5_5 (subRight hN6_t4 H) +
  w4Fun 477 V4_T4_17_50_6_0 (subLeft hN6_t4 H) * w4Fun 477 V4_T4_17_50_6_0 (subRight hN6_t4 H) +
  w4Fun 477 V4_T4_17_50_6_1 (subLeft hN6_t4 H) * w4Fun 477 V4_T4_17_50_6_1 (subRight hN6_t4 H) +
  w4Fun 477 V4_T4_17_50_6_2 (subLeft hN6_t4 H) * w4Fun 477 V4_T4_17_50_6_2 (subRight hN6_t4 H) +
  w4Fun 477 V4_T4_17_50_6_3 (subLeft hN6_t4 H) * w4Fun 477 V4_T4_17_50_6_3 (subRight hN6_t4 H) +
  w4Fun 477 V4_T4_17_50_6_4 (subLeft hN6_t4 H) * w4Fun 477 V4_T4_17_50_6_4 (subRight hN6_t4 H) +
  w4Fun 477 V4_T4_17_50_6_5 (subLeft hN6_t4 H) * w4Fun 477 V4_T4_17_50_6_5 (subRight hN6_t4 H) +
  w4Fun 477 V4_T4_17_50_6_6 (subLeft hN6_t4 H) * w4Fun 477 V4_T4_17_50_6_6 (subRight hN6_t4 H) +
  w4Fun 477 V4_T4_17_50_6_7 (subLeft hN6_t4 H) * w4Fun 477 V4_T4_17_50_6_7 (subRight hN6_t4 H) +
  w4Fun 477 V4_T4_17_50_6_8 (subLeft hN6_t4 H) * w4Fun 477 V4_T4_17_50_6_8 (subRight hN6_t4 H) +
  w4Fun 477 V4_T4_17_50_6_9 (subLeft hN6_t4 H) * w4Fun 477 V4_T4_17_50_6_9 (subRight hN6_t4 H) +
  w4Fun 477 V4_T4_17_50_6_10 (subLeft hN6_t4 H) * w4Fun 477 V4_T4_17_50_6_10 (subRight hN6_t4 H) +
  w4Fun 423 V4_T4_17_50_7_0 (subLeft hN6_t4 H) * w4Fun 423 V4_T4_17_50_7_0 (subRight hN6_t4 H) +
  w4Fun 423 V4_T4_17_50_7_1 (subLeft hN6_t4 H) * w4Fun 423 V4_T4_17_50_7_1 (subRight hN6_t4 H) +
  w4Fun 423 V4_T4_17_50_7_2 (subLeft hN6_t4 H) * w4Fun 423 V4_T4_17_50_7_2 (subRight hN6_t4 H) +
  w4Fun 423 V4_T4_17_50_7_3 (subLeft hN6_t4 H) * w4Fun 423 V4_T4_17_50_7_3 (subRight hN6_t4 H) +
  w4Fun 648 V4_T4_17_50_8_0 (subLeft hN6_t4 H) * w4Fun 648 V4_T4_17_50_8_0 (subRight hN6_t4 H) +
  w4Fun 648 V4_T4_17_50_8_1 (subLeft hN6_t4 H) * w4Fun 648 V4_T4_17_50_8_1 (subRight hN6_t4 H) +
  w4Fun 648 V4_T4_17_50_8_2 (subLeft hN6_t4 H) * w4Fun 648 V4_T4_17_50_8_2 (subRight hN6_t4 H) +
  w4Fun 648 V4_T4_17_50_8_3 (subLeft hN6_t4 H) * w4Fun 648 V4_T4_17_50_8_3 (subRight hN6_t4 H) +
  w4Fun 648 V4_T4_17_50_8_4 (subLeft hN6_t4 H) * w4Fun 648 V4_T4_17_50_8_4 (subRight hN6_t4 H) +
  w4Fun 648 V4_T4_17_50_8_5 (subLeft hN6_t4 H) * w4Fun 648 V4_T4_17_50_8_5 (subRight hN6_t4 H) +
  w4Fun 648 V4_T4_17_50_8_6 (subLeft hN6_t4 H) * w4Fun 648 V4_T4_17_50_8_6 (subRight hN6_t4 H) +
  w4Fun 486 V4_T4_17_50_9_0 (subLeft hN6_t4 H) * w4Fun 486 V4_T4_17_50_9_0 (subRight hN6_t4 H) +
  w4Fun 486 V4_T4_17_50_9_1 (subLeft hN6_t4 H) * w4Fun 486 V4_T4_17_50_9_1 (subRight hN6_t4 H) +
  w4Fun 486 V4_T4_17_50_9_2 (subLeft hN6_t4 H) * w4Fun 486 V4_T4_17_50_9_2 (subRight hN6_t4 H) +
  w4Fun 486 V4_T4_17_50_9_3 (subLeft hN6_t4 H) * w4Fun 486 V4_T4_17_50_9_3 (subRight hN6_t4 H) +
  w4Fun 486 V4_T4_17_50_9_4 (subLeft hN6_t4 H) * w4Fun 486 V4_T4_17_50_9_4 (subRight hN6_t4 H) +
  w4Fun 486 V4_T4_17_50_9_5 (subLeft hN6_t4 H) * w4Fun 486 V4_T4_17_50_9_5 (subRight hN6_t4 H) +
  w4Fun 0 V4_T4_17_50_10_0 (subLeft hN6_t4 H) * w4Fun 0 V4_T4_17_50_10_0 (subRight hN6_t4 H) +
  w4Fun 0 V4_T4_17_50_10_1 (subLeft hN6_t4 H) * w4Fun 0 V4_T4_17_50_10_1 (subRight hN6_t4 H) +
  w4Fun 0 V4_T4_17_50_10_2 (subLeft hN6_t4 H) * w4Fun 0 V4_T4_17_50_10_2 (subRight hN6_t4 H) +
  w4Fun 0 V4_T4_17_50_10_3 (subLeft hN6_t4 H) * w4Fun 0 V4_T4_17_50_10_3 (subRight hN6_t4 H) +
  w4Fun 0 V4_T4_17_50_10_4 (subLeft hN6_t4 H) * w4Fun 0 V4_T4_17_50_10_4 (subRight hN6_t4 H) +
  w4Fun 0 V4_T4_17_50_10_5 (subLeft hN6_t4 H) * w4Fun 0 V4_T4_17_50_10_5 (subRight hN6_t4 H) +
  w4Fun 0 V4_T4_17_50_10_6 (subLeft hN6_t4 H) * w4Fun 0 V4_T4_17_50_10_6 (subRight hN6_t4 H) +
  w4Fun 0 V4_T4_17_50_10_7 (subLeft hN6_t4 H) * w4Fun 0 V4_T4_17_50_10_7 (subRight hN6_t4 H) +
  w4Fun 0 V4_T4_17_50_10_8 (subLeft hN6_t4 H) * w4Fun 0 V4_T4_17_50_10_8 (subRight hN6_t4 H) +
  w4Fun 0 V4_T4_17_50_10_9 (subLeft hN6_t4 H) * w4Fun 0 V4_T4_17_50_10_9 (subRight hN6_t4 H) +
  w4Fun 0 V4_T4_17_50_10_10 (subLeft hN6_t4 H) * w4Fun 0 V4_T4_17_50_10_10 (subRight hN6_t4 H) +
  w4Fun 0 V4_T4_17_50_10_11 (subLeft hN6_t4 H) * w4Fun 0 V4_T4_17_50_10_11 (subRight hN6_t4 H) +
  w4Fun 0 V4_T4_17_50_10_12 (subLeft hN6_t4 H) * w4Fun 0 V4_T4_17_50_10_12 (subRight hN6_t4 H) +
  w4Fun 0 V4_T4_17_50_10_13 (subLeft hN6_t4 H) * w4Fun 0 V4_T4_17_50_10_13 (subRight hN6_t4 H) +
  w4Fun 0 V4_T4_17_50_10_14 (subLeft hN6_t4 H) * w4Fun 0 V4_T4_17_50_10_14 (subRight hN6_t4 H) +
  w4Fun 0 V4_T4_17_50_10_15 (subLeft hN6_t4 H) * w4Fun 0 V4_T4_17_50_10_15 (subRight hN6_t4 H) +
  w4Fun 0 V4_T4_17_50_10_16 (subLeft hN6_t4 H) * w4Fun 0 V4_T4_17_50_10_16 (subRight hN6_t4 H) +
  w4Fun 0 V4_T4_17_50_10_17 (subLeft hN6_t4 H) * w4Fun 0 V4_T4_17_50_10_17 (subRight hN6_t4 H)

private def F6_out (H : FinDigraph 6) : Int :=
  y6Fun (sub4of6 H) * (50 * (if H.adj 0 4 = true then 1 else 0) - 17)

private def F6_total (H : FinDigraph 6) : Int :=
  50 * F6_sos0 H + 50 * F6_sos2 H + 50 * F6_sos4 H + F6_out H

private lemma F6_sos2_eq (H : FinDigraph 6) :
    F6_sos2 H = evalQ2_T4_17_50 (edgeTritH H 0 1) (code5T2H H 0 1 2 3) (code5T2H H 0 1 4 5) := by
  have hcL := code5T2H_lt H 0 1 2 3
  have hcR := code5T2H_lt H 0 1 4 5
  have hf0L := (c5Fl_spec hcL).1; have hf0R := (c5Fl_spec hcR).1
  have hf1L := (c5Fl_spec hcL).2.1; have hf1R := (c5Fl_spec hcR).2.1
  unfold F6_sos2 w2Fun0 w2Fun1 evalQ2_T4_17_50
  change (if edgeTritH H 0 1 == 2 then V1_T4_17_50_0.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_0.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_1.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_1.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_2.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_2.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_3.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_3.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_4.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_4.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_5.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_5.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_6.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_6.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_7.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_7.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_8.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_8.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_9.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_9.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_10.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_10.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_11.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_11.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_12.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_12.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_13.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_13.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_14.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_14.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_15.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_15.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_16.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_16.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_17.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_17.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_18.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_18.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_19.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_19.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_20.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_20.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1_T4_17_50_21.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1_T4_17_50_21.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_0.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_0.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_1.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_1.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_2.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_2.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_3.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_3.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_4.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_4.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_5.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_5.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_6.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_6.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_7.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_7.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_8.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_8.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_9.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_9.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_10.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_10.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_11.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_11.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_12.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_12.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_13.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_13.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_14.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_14.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_15.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_15.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_16.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_16.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_17.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_17.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_18.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_18.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_19.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_19.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_20.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_20.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_21.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_21.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_22.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_22.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_23.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_23.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_24.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_24.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_25.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_25.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2_T4_17_50_26.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2_T4_17_50_26.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) = _
  generalize edgeTritH H 0 1 = et
  generalize c5Fl0Tree.get (code5T2H H 0 1 2 3) = f0L at hf0L ⊢
  generalize c5Fl0Tree.get (code5T2H H 0 1 4 5) = f0R at hf0R ⊢
  generalize c5Fl1Tree.get (code5T2H H 0 1 2 3) = f1L at hf1L ⊢
  generalize c5Fl1Tree.get (code5T2H H 0 1 4 5) = f1R at hf1R ⊢
  by_cases h2 : et = 2
  · rw [h2]; simp only [beq_self_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true, mul_zero, add_zero]; exact (Q1_T4_17_50_spec hf0L hf0R).1
  · by_cases h0 : et = 0
    · rw [h0]; simp only [beq_self_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true, mul_zero, add_zero, zero_add]; exact (Q2_T4_17_50_spec hf1L hf1R).1
    · simp only [beq_iff_eq, h2, h0, ↓reduceIte, mul_zero, add_zero]

private lemma code6T4H_lt (H : FinDigraph 6) (r0 r1 r2 r3 : Fin 6) : code6T4H H r0 r1 r2 r3 < 729 := by
  unfold code6T4H
  have h1 := edgeTritH_lt H r0 r1; have h2 := edgeTritH_lt H r0 r2; have h3 := edgeTritH_lt H r0 r3
  have h4 := edgeTritH_lt H r1 r2; have h5 := edgeTritH_lt H r1 r3; have h6 := edgeTritH_lt H r2 r3
  omega

private lemma F6_sos4_eq (H : FinDigraph 6) :
    F6_sos4 H = evalT4_T4_17_50 (code6T4H H 0 1 2 3) (trit4H H 0 1 2 3 4) (trit4H H 0 1 2 3 5) := by
  have hc := code6T4H_lt H 0 1 2 3
  have hsp := t4Id_T4_17_50_spec hc
  unfold F6_sos4 w4Fun evalT4_T4_17_50
  change (if code6T4H H 0 1 2 3 == 674 then V4_T4_17_50_0_0.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 674 then V4_T4_17_50_0_0.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 674 then V4_T4_17_50_0_1.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 674 then V4_T4_17_50_0_1.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 674 then V4_T4_17_50_0_2.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 674 then V4_T4_17_50_0_2.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 674 then V4_T4_17_50_0_3.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 674 then V4_T4_17_50_0_3.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 674 then V4_T4_17_50_0_4.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 674 then V4_T4_17_50_0_4.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 674 then V4_T4_17_50_0_5.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 674 then V4_T4_17_50_0_5.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 674 then V4_T4_17_50_0_6.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 674 then V4_T4_17_50_0_6.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 263 then V4_T4_17_50_1_0.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 263 then V4_T4_17_50_1_0.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 263 then V4_T4_17_50_1_1.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 263 then V4_T4_17_50_1_1.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 263 then V4_T4_17_50_1_2.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 263 then V4_T4_17_50_1_2.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 263 then V4_T4_17_50_1_3.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 263 then V4_T4_17_50_1_3.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 263 then V4_T4_17_50_1_4.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 263 then V4_T4_17_50_1_4.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 263 then V4_T4_17_50_1_5.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 263 then V4_T4_17_50_1_5.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 263 then V4_T4_17_50_1_6.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 263 then V4_T4_17_50_1_6.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 263 then V4_T4_17_50_1_7.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 263 then V4_T4_17_50_1_7.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 263 then V4_T4_17_50_1_8.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 263 then V4_T4_17_50_1_8.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_0.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_0.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_1.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_1.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_2.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_2.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_3.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_3.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_4.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_4.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_5.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_5.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_6.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_6.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_7.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_7.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_8.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_8.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_9.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_9.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_10.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 537 then V4_T4_17_50_2_10.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_0.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_0.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_1.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_1.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_2.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_2.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_3.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_3.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_4.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_4.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_5.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_5.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_6.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_6.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_7.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_7.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_8.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_8.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_9.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 654 then V4_T4_17_50_3_9.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 168 then V4_T4_17_50_4_0.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 168 then V4_T4_17_50_4_0.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 168 then V4_T4_17_50_4_1.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 168 then V4_T4_17_50_4_1.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 168 then V4_T4_17_50_4_2.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 168 then V4_T4_17_50_4_2.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 168 then V4_T4_17_50_4_3.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 168 then V4_T4_17_50_4_3.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 168 then V4_T4_17_50_4_4.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 168 then V4_T4_17_50_4_4.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 573 then V4_T4_17_50_5_0.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 573 then V4_T4_17_50_5_0.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 573 then V4_T4_17_50_5_1.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 573 then V4_T4_17_50_5_1.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 573 then V4_T4_17_50_5_2.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 573 then V4_T4_17_50_5_2.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 573 then V4_T4_17_50_5_3.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 573 then V4_T4_17_50_5_3.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 573 then V4_T4_17_50_5_4.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 573 then V4_T4_17_50_5_4.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 573 then V4_T4_17_50_5_5.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 573 then V4_T4_17_50_5_5.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_0.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_0.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_1.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_1.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_2.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_2.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_3.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_3.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_4.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_4.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_5.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_5.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_6.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_6.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_7.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_7.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_8.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_8.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_9.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_9.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_10.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 477 then V4_T4_17_50_6_10.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 423 then V4_T4_17_50_7_0.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 423 then V4_T4_17_50_7_0.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 423 then V4_T4_17_50_7_1.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 423 then V4_T4_17_50_7_1.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 423 then V4_T4_17_50_7_2.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 423 then V4_T4_17_50_7_2.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 423 then V4_T4_17_50_7_3.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 423 then V4_T4_17_50_7_3.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 648 then V4_T4_17_50_8_0.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 648 then V4_T4_17_50_8_0.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 648 then V4_T4_17_50_8_1.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 648 then V4_T4_17_50_8_1.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 648 then V4_T4_17_50_8_2.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 648 then V4_T4_17_50_8_2.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 648 then V4_T4_17_50_8_3.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 648 then V4_T4_17_50_8_3.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 648 then V4_T4_17_50_8_4.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 648 then V4_T4_17_50_8_4.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 648 then V4_T4_17_50_8_5.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 648 then V4_T4_17_50_8_5.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 648 then V4_T4_17_50_8_6.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 648 then V4_T4_17_50_8_6.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 486 then V4_T4_17_50_9_0.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 486 then V4_T4_17_50_9_0.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 486 then V4_T4_17_50_9_1.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 486 then V4_T4_17_50_9_1.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 486 then V4_T4_17_50_9_2.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 486 then V4_T4_17_50_9_2.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 486 then V4_T4_17_50_9_3.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 486 then V4_T4_17_50_9_3.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 486 then V4_T4_17_50_9_4.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 486 then V4_T4_17_50_9_4.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 486 then V4_T4_17_50_9_5.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 486 then V4_T4_17_50_9_5.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_0.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_0.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_1.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_1.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_2.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_2.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_3.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_3.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_4.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_4.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_5.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_5.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_6.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_6.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_7.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_7.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_8.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_8.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_9.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_9.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_10.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_10.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_11.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_11.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_12.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_12.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_13.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_13.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_14.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_14.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_15.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_15.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_16.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_16.get (trit4H H 0 1 2 3 5) else 0) + (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_17.get (trit4H H 0 1 2 3 4) else 0) * (if code6T4H H 0 1 2 3 == 0 then V4_T4_17_50_10_17.get (trit4H H 0 1 2 3 5) else 0) = _
  generalize code6T4H H 0 1 2 3 = c6 at hc hsp ⊢
  generalize trit4H H 0 1 2 3 4 = f1
  generalize trit4H H 0 1 2 3 5 = f2
  cases htid : t4Id_T4_17_50_Tree.get c6 with
  | zero =>
    have hne0 : c6 ≠ 674 := fun heq => by have := (hsp.1).2 heq; rw [htid] at this; omega
    have hne1 : c6 ≠ 263 := fun heq => by have := (hsp.2.1).2 heq; rw [htid] at this; omega
    have hne2 : c6 ≠ 537 := fun heq => by have := (hsp.2.2.1).2 heq; rw [htid] at this; omega
    have hne3 : c6 ≠ 654 := fun heq => by have := (hsp.2.2.2.1).2 heq; rw [htid] at this; omega
    have hne4 : c6 ≠ 168 := fun heq => by have := (hsp.2.2.2.2.1).2 heq; rw [htid] at this; omega
    have hne5 : c6 ≠ 573 := fun heq => by have := (hsp.2.2.2.2.2.1).2 heq; rw [htid] at this; omega
    have hne6 : c6 ≠ 477 := fun heq => by have := (hsp.2.2.2.2.2.2.1).2 heq; rw [htid] at this; omega
    have hne7 : c6 ≠ 423 := fun heq => by have := (hsp.2.2.2.2.2.2.2.1).2 heq; rw [htid] at this; omega
    have hne8 : c6 ≠ 648 := fun heq => by have := (hsp.2.2.2.2.2.2.2.2.1).2 heq; rw [htid] at this; omega
    have hne9 : c6 ≠ 486 := fun heq => by have := (hsp.2.2.2.2.2.2.2.2.2.1).2 heq; rw [htid] at this; omega
    have hne10 : c6 ≠ 0 := fun heq => by have := (hsp.2.2.2.2.2.2.2.2.2.2).2 heq; rw [htid] at this; omega
    simp only [beq_iff_eq, hne0, hne1, hne2, hne3, hne4, hne5, hne6, hne7, hne8, hne9, hne10, ↓reduceIte, mul_zero, add_zero]
  | succ m =>
    match m with
    | 0 =>
      have hce : c6 = 674 := (hsp.1).1 htid
      rw [hce]; unfold dotT4_T4_17_50_0; simp only [beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, zero_add]
    | 1 =>
      have hce : c6 = 263 := (hsp.2.1).1 htid
      rw [hce]; unfold dotT4_T4_17_50_1; simp only [beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, zero_add]
    | 2 =>
      have hce : c6 = 537 := (hsp.2.2.1).1 htid
      rw [hce]; unfold dotT4_T4_17_50_2; simp only [beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, zero_add]
    | 3 =>
      have hce : c6 = 654 := (hsp.2.2.2.1).1 htid
      rw [hce]; unfold dotT4_T4_17_50_3; simp only [beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, zero_add]
    | 4 =>
      have hce : c6 = 168 := (hsp.2.2.2.2.1).1 htid
      rw [hce]; unfold dotT4_T4_17_50_4; simp only [beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, zero_add]
    | 5 =>
      have hce : c6 = 573 := (hsp.2.2.2.2.2.1).1 htid
      rw [hce]; unfold dotT4_T4_17_50_5; simp only [beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, zero_add]
    | 6 =>
      have hce : c6 = 477 := (hsp.2.2.2.2.2.2.1).1 htid
      rw [hce]; unfold dotT4_T4_17_50_6; simp only [beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, zero_add]
    | 7 =>
      have hce : c6 = 423 := (hsp.2.2.2.2.2.2.2.1).1 htid
      rw [hce]; unfold dotT4_T4_17_50_7; simp only [beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, zero_add]
    | 8 =>
      have hce : c6 = 648 := (hsp.2.2.2.2.2.2.2.2.1).1 htid
      rw [hce]; unfold dotT4_T4_17_50_8; simp only [beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, zero_add]
    | 9 =>
      have hce : c6 = 486 := (hsp.2.2.2.2.2.2.2.2.2.1).1 htid
      rw [hce]; unfold dotT4_T4_17_50_9; simp only [beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, zero_add]
    | 10 =>
      have hce : c6 = 0 := (hsp.2.2.2.2.2.2.2.2.2.2).1 htid
      rw [hce]; unfold dotT4_T4_17_50_10; simp only [beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, zero_add]
    | m' + 11 =>
      have hne0 : c6 ≠ 674 := fun heq => by have := (hsp.1).2 heq; rw [htid] at this; omega
      have hne1 : c6 ≠ 263 := fun heq => by have := (hsp.2.1).2 heq; rw [htid] at this; omega
      have hne2 : c6 ≠ 537 := fun heq => by have := (hsp.2.2.1).2 heq; rw [htid] at this; omega
      have hne3 : c6 ≠ 654 := fun heq => by have := (hsp.2.2.2.1).2 heq; rw [htid] at this; omega
      have hne4 : c6 ≠ 168 := fun heq => by have := (hsp.2.2.2.2.1).2 heq; rw [htid] at this; omega
      have hne5 : c6 ≠ 573 := fun heq => by have := (hsp.2.2.2.2.2.1).2 heq; rw [htid] at this; omega
      have hne6 : c6 ≠ 477 := fun heq => by have := (hsp.2.2.2.2.2.2.1).2 heq; rw [htid] at this; omega
      have hne7 : c6 ≠ 423 := fun heq => by have := (hsp.2.2.2.2.2.2.2.1).2 heq; rw [htid] at this; omega
      have hne8 : c6 ≠ 648 := fun heq => by have := (hsp.2.2.2.2.2.2.2.2.1).2 heq; rw [htid] at this; omega
      have hne9 : c6 ≠ 486 := fun heq => by have := (hsp.2.2.2.2.2.2.2.2.2.1).2 heq; rw [htid] at this; omega
      have hne10 : c6 ≠ 0 := fun heq => by have := (hsp.2.2.2.2.2.2.2.2.2.2).2 heq; rw [htid] at this; omega
      simp only [beq_iff_eq, hne0, hne1, hne2, hne3, hne4, hne5, hne6, hne7, hne8, hne9, hne10, ↓reduceIte, mul_zero, add_zero]

private lemma sum_F6_sos0_nonneg {n : Nat} (G : CH.Digraph) :
    0 ≤ ∑ τ : Fin 6 → Fin n, F6_sos0 (induced G τ) := by
  unfold F6_sos0
  exact sum_sos_nonneg (n := n) hN6_t0 G (w0Fun V0_T4_17_50_0)

private lemma sum_F6_sos2_nonneg {n : Nat} (G : CH.Digraph) :
    0 ≤ ∑ τ : Fin 6 → Fin n, F6_sos2 (induced G τ) := by
  unfold F6_sos2; simp only [Finset.sum_add_distrib]
  have h1_0 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_0)
  have h1_1 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_1)
  have h1_2 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_2)
  have h1_3 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_3)
  have h1_4 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_4)
  have h1_5 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_5)
  have h1_6 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_6)
  have h1_7 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_7)
  have h1_8 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_8)
  have h1_9 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_9)
  have h1_10 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_10)
  have h1_11 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_11)
  have h1_12 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_12)
  have h1_13 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_13)
  have h1_14 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_14)
  have h1_15 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_15)
  have h1_16 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_16)
  have h1_17 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_17)
  have h1_18 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_18)
  have h1_19 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_19)
  have h1_20 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_20)
  have h1_21 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun0 V1_T4_17_50_21)
  have h2_0 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_0)
  have h2_1 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_1)
  have h2_2 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_2)
  have h2_3 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_3)
  have h2_4 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_4)
  have h2_5 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_5)
  have h2_6 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_6)
  have h2_7 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_7)
  have h2_8 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_8)
  have h2_9 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_9)
  have h2_10 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_10)
  have h2_11 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_11)
  have h2_12 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_12)
  have h2_13 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_13)
  have h2_14 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_14)
  have h2_15 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_15)
  have h2_16 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_16)
  have h2_17 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_17)
  have h2_18 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_18)
  have h2_19 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_19)
  have h2_20 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_20)
  have h2_21 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_21)
  have h2_22 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_22)
  have h2_23 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_23)
  have h2_24 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_24)
  have h2_25 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_25)
  have h2_26 := sum_sos_nonneg (n := n) hN6_t2 G (w2Fun1 V2_T4_17_50_26)
  linarith

private lemma sum_F6_sos4_nonneg {n : Nat} (G : CH.Digraph) :
    0 ≤ ∑ τ : Fin 6 → Fin n, F6_sos4 (induced G τ) := by
  unfold F6_sos4; simp only [Finset.sum_add_distrib]
  have h4_0_0 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 674 V4_T4_17_50_0_0)
  have h4_0_1 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 674 V4_T4_17_50_0_1)
  have h4_0_2 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 674 V4_T4_17_50_0_2)
  have h4_0_3 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 674 V4_T4_17_50_0_3)
  have h4_0_4 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 674 V4_T4_17_50_0_4)
  have h4_0_5 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 674 V4_T4_17_50_0_5)
  have h4_0_6 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 674 V4_T4_17_50_0_6)
  have h4_1_0 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 263 V4_T4_17_50_1_0)
  have h4_1_1 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 263 V4_T4_17_50_1_1)
  have h4_1_2 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 263 V4_T4_17_50_1_2)
  have h4_1_3 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 263 V4_T4_17_50_1_3)
  have h4_1_4 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 263 V4_T4_17_50_1_4)
  have h4_1_5 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 263 V4_T4_17_50_1_5)
  have h4_1_6 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 263 V4_T4_17_50_1_6)
  have h4_1_7 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 263 V4_T4_17_50_1_7)
  have h4_1_8 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 263 V4_T4_17_50_1_8)
  have h4_2_0 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 537 V4_T4_17_50_2_0)
  have h4_2_1 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 537 V4_T4_17_50_2_1)
  have h4_2_2 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 537 V4_T4_17_50_2_2)
  have h4_2_3 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 537 V4_T4_17_50_2_3)
  have h4_2_4 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 537 V4_T4_17_50_2_4)
  have h4_2_5 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 537 V4_T4_17_50_2_5)
  have h4_2_6 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 537 V4_T4_17_50_2_6)
  have h4_2_7 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 537 V4_T4_17_50_2_7)
  have h4_2_8 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 537 V4_T4_17_50_2_8)
  have h4_2_9 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 537 V4_T4_17_50_2_9)
  have h4_2_10 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 537 V4_T4_17_50_2_10)
  have h4_3_0 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 654 V4_T4_17_50_3_0)
  have h4_3_1 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 654 V4_T4_17_50_3_1)
  have h4_3_2 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 654 V4_T4_17_50_3_2)
  have h4_3_3 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 654 V4_T4_17_50_3_3)
  have h4_3_4 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 654 V4_T4_17_50_3_4)
  have h4_3_5 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 654 V4_T4_17_50_3_5)
  have h4_3_6 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 654 V4_T4_17_50_3_6)
  have h4_3_7 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 654 V4_T4_17_50_3_7)
  have h4_3_8 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 654 V4_T4_17_50_3_8)
  have h4_3_9 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 654 V4_T4_17_50_3_9)
  have h4_4_0 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 168 V4_T4_17_50_4_0)
  have h4_4_1 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 168 V4_T4_17_50_4_1)
  have h4_4_2 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 168 V4_T4_17_50_4_2)
  have h4_4_3 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 168 V4_T4_17_50_4_3)
  have h4_4_4 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 168 V4_T4_17_50_4_4)
  have h4_5_0 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 573 V4_T4_17_50_5_0)
  have h4_5_1 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 573 V4_T4_17_50_5_1)
  have h4_5_2 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 573 V4_T4_17_50_5_2)
  have h4_5_3 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 573 V4_T4_17_50_5_3)
  have h4_5_4 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 573 V4_T4_17_50_5_4)
  have h4_5_5 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 573 V4_T4_17_50_5_5)
  have h4_6_0 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 477 V4_T4_17_50_6_0)
  have h4_6_1 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 477 V4_T4_17_50_6_1)
  have h4_6_2 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 477 V4_T4_17_50_6_2)
  have h4_6_3 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 477 V4_T4_17_50_6_3)
  have h4_6_4 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 477 V4_T4_17_50_6_4)
  have h4_6_5 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 477 V4_T4_17_50_6_5)
  have h4_6_6 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 477 V4_T4_17_50_6_6)
  have h4_6_7 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 477 V4_T4_17_50_6_7)
  have h4_6_8 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 477 V4_T4_17_50_6_8)
  have h4_6_9 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 477 V4_T4_17_50_6_9)
  have h4_6_10 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 477 V4_T4_17_50_6_10)
  have h4_7_0 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 423 V4_T4_17_50_7_0)
  have h4_7_1 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 423 V4_T4_17_50_7_1)
  have h4_7_2 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 423 V4_T4_17_50_7_2)
  have h4_7_3 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 423 V4_T4_17_50_7_3)
  have h4_8_0 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 648 V4_T4_17_50_8_0)
  have h4_8_1 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 648 V4_T4_17_50_8_1)
  have h4_8_2 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 648 V4_T4_17_50_8_2)
  have h4_8_3 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 648 V4_T4_17_50_8_3)
  have h4_8_4 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 648 V4_T4_17_50_8_4)
  have h4_8_5 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 648 V4_T4_17_50_8_5)
  have h4_8_6 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 648 V4_T4_17_50_8_6)
  have h4_9_0 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 486 V4_T4_17_50_9_0)
  have h4_9_1 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 486 V4_T4_17_50_9_1)
  have h4_9_2 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 486 V4_T4_17_50_9_2)
  have h4_9_3 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 486 V4_T4_17_50_9_3)
  have h4_9_4 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 486 V4_T4_17_50_9_4)
  have h4_9_5 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 486 V4_T4_17_50_9_5)
  have h4_10_0 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 0 V4_T4_17_50_10_0)
  have h4_10_1 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 0 V4_T4_17_50_10_1)
  have h4_10_2 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 0 V4_T4_17_50_10_2)
  have h4_10_3 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 0 V4_T4_17_50_10_3)
  have h4_10_4 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 0 V4_T4_17_50_10_4)
  have h4_10_5 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 0 V4_T4_17_50_10_5)
  have h4_10_6 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 0 V4_T4_17_50_10_6)
  have h4_10_7 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 0 V4_T4_17_50_10_7)
  have h4_10_8 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 0 V4_T4_17_50_10_8)
  have h4_10_9 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 0 V4_T4_17_50_10_9)
  have h4_10_10 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 0 V4_T4_17_50_10_10)
  have h4_10_11 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 0 V4_T4_17_50_10_11)
  have h4_10_12 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 0 V4_T4_17_50_10_12)
  have h4_10_13 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 0 V4_T4_17_50_10_13)
  have h4_10_14 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 0 V4_T4_17_50_10_14)
  have h4_10_15 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 0 V4_T4_17_50_10_15)
  have h4_10_16 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 0 V4_T4_17_50_10_16)
  have h4_10_17 := sum_sos_nonneg (n := n) hN6_t4 G (w4Fun 0 V4_T4_17_50_10_17)
  linarith

private lemma sum_F6_total_nonneg {n : Nat} (G : CH.Digraph)
    (hreg : ∀ v : Fin n, (50 : Int) * (outDeg G n v : Int) = (17 : Int) * (n : Int)) :
    0 ≤ ∑ τ : Fin 6 → Fin n, F6_total (induced G τ) := by
  unfold F6_total; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 := sum_F6_sos0_nonneg (n := n) G
  have h2 := sum_F6_sos2_nonneg (n := n) G
  have h4 := sum_F6_sos4_nonneg (n := n) G
  have hout : ∑ τ : Fin 6 → Fin n, F6_out (induced G τ) = 0 := sum_out6_eq_zero_of_regular G 17 50 y6Fun hreg
  linarith

private lemma evalQ2_T4_17_50_symm {et cL cR : Nat} (hL : cL < 243) (hR : cR < 243) :
    evalQ2_T4_17_50 et cR cL = evalQ2_T4_17_50 et cL cR := by
  unfold evalQ2_T4_17_50; split_ifs
  · exact (Q1_T4_17_50_spec (c5Fl_spec hL).1 (c5Fl_spec hR).1).2
  · exact (Q2_T4_17_50_spec (c5Fl_spec hL).2.1 (c5Fl_spec hR).2.1).2
  · rfl

private lemma evalQ2_T4_17_50_swapL {et cL cR : Nat} (hL : cL < 243) :
    evalQ2_T4_17_50 et (swapAB_5 cL) cR = evalQ2_T4_17_50 et cL cR := by
  unfold evalQ2_T4_17_50; rw [(c5Fl_spec hL).2.2.1, (c5Fl_spec hL).2.2.2]
private lemma evalQ2_T4_17_50_swapR {et cL cR : Nat} (hR : cR < 243) :
    evalQ2_T4_17_50 et cL (swapAB_5 cR) = evalQ2_T4_17_50 et cL cR := by
  unfold evalQ2_T4_17_50; rw [(c5Fl_spec hR).2.2.1, (c5Fl_spec hR).2.2.2]

private def sumFast0 (H : FinDigraph 6) : Int :=
  ∑ i : Fin 10, let (a, b, c, d, e, f) := splits10 i; dotV0_T4_17_50 (code3T0H H a b c) (code3T0H H d e f)
private def sumFast2 (H : FinDigraph 6) : Int :=
  ∑ i : Fin 90, let (r0, r1, a, b, c, d) := parts90 i; evalQ2_T4_17_50 (edgeTritH H r0 r1) (code5T2H H r0 r1 a b) (code5T2H H r0 r1 c d)
private def sumFast4 (H : FinDigraph 6) : Int :=
  ∑ i : Fin 360, let (r0, r1, r2, r3, u, w) := quads360 i; evalT4_T4_17_50 (code6T4H H r0 r1 r2 r3) (trit4H H r0 r1 r2 r3 u) (trit4H H r0 r1 r2 r3 w)
private def sumFastY (H : FinDigraph 6) : Int :=
  ∑ i : Fin 120, let (r, a, b, c, z, _) := pairs120 i; Y_T4_17_50_Tree.get (code4H H r a b c) * (50 * (if H.adj r z = true then 1 else 0) - 17)
private def evalFast6 (H : FinDigraph 6) : Int :=
  36 * 50 * sumFast0 H + 4 * 50 * sumFast2 H + 50 * sumFast4 H + 3 * sumFastY H

private lemma permute_edgeTritH6 (H : FinDigraph 6) (σ : Equiv.Perm (Fin 6)) (u v : Fin 6) : edgeTritH (H.permute σ) u v = edgeTritH H (σ u) (σ v) := rfl
private lemma permute_code3T0H6 (H : FinDigraph 6) (σ : Equiv.Perm (Fin 6)) (a b c : Fin 6) : code3T0H (H.permute σ) a b c = code3T0H H (σ a) (σ b) (σ c) := rfl
private lemma permute_code5T2H6 (H : FinDigraph 6) (σ : Equiv.Perm (Fin 6)) (r0 r1 a b : Fin 6) : code5T2H (H.permute σ) r0 r1 a b = code5T2H H (σ r0) (σ r1) (σ a) (σ b) := rfl
private lemma permute_code6T4H6 (H : FinDigraph 6) (σ : Equiv.Perm (Fin 6)) (r0 r1 r2 r3 : Fin 6) : code6T4H (H.permute σ) r0 r1 r2 r3 = code6T4H H (σ r0) (σ r1) (σ r2) (σ r3) := rfl
private lemma permute_trit4H6 (H : FinDigraph 6) (σ : Equiv.Perm (Fin 6)) (r0 r1 r2 r3 u : Fin 6) : trit4H (H.permute σ) r0 r1 r2 r3 u = trit4H H (σ r0) (σ r1) (σ r2) (σ r3) (σ u) := rfl

private lemma dotV0_T4_17_50_perm3 (H : FinDigraph 6) (h : H.TriFree) (a b c : Fin 6) (s : Fin 6) :
    let (x0, x1, x2) := perm3Tup a b c s
    V0_T4_17_50_0.get (code3T0H H x0 x1 x2) = V0_T4_17_50_0.get (code3T0H H a b c) := by
  rcases s with ⟨sv, hsv⟩
  interval_cases sv
  · exact rfl
  · dsimp only [perm3Tup]
    exact (by rw [code3T0H_swap12 h a b c, V0_T4_17_50_0_swap12 (code3T0H_lt H a b c)])
  · dsimp only [perm3Tup]
    exact (by rw [code3T0H_swap01 h a b c, V0_T4_17_50_0_swap01 (code3T0H_lt H a b c)])
  · dsimp only [perm3Tup]
    exact (by rw [code3T0H_swap12 h b a c, V0_T4_17_50_0_swap12 (code3T0H_lt H b a c), code3T0H_swap01 h a b c, V0_T4_17_50_0_swap01 (code3T0H_lt H a b c)])
  · dsimp only [perm3Tup]
    exact (by rw [code3T0H_swap01 h a c b, V0_T4_17_50_0_swap01 (code3T0H_lt H a c b), code3T0H_swap12 h a b c, V0_T4_17_50_0_swap12 (code3T0H_lt H a b c)])
  · dsimp only [perm3Tup]
    exact (by rw [code3T0H_swap12 h c a b, V0_T4_17_50_0_swap12 (code3T0H_lt H c a b), code3T0H_swap01 h a c b, V0_T4_17_50_0_swap01 (code3T0H_lt H a c b), code3T0H_swap12 h a b c, V0_T4_17_50_0_swap12 (code3T0H_lt H a b c)])

private lemma symmetrize_F6_sos0 (H : FinDigraph 6) (h : H.TriFree) : symmetrize F6_sos0 H = 72 * sumFast0 H := by
  unfold symmetrize sumFast0
  rw [← Fintype.sum_equiv (Equiv.ofBijective mkPerm10 mkPerm10_bij) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hterm : ∀ (sw : Bool), (∑ x : Fin 6 × Fin 6, F6_sos0 (H.permute (mkPerm10 (i, sw, x)))) =
      36 * (let (a, b, c, d, e, f) := splits10 i; dotV0_T4_17_50 (code3T0H H a b c) (code3T0H H d e f)) := by
    intro sw
    have hconst : ∀ x : Fin 6 × Fin 6, F6_sos0 (H.permute (mkPerm10 (i, sw, x))) =
        (let (a, b, c, d, e, f) := splits10 i; dotV0_T4_17_50 (code3T0H H a b c) (code3T0H H d e f)) := by
      intro ⟨s1, s2⟩
      unfold F6_sos0 w0Fun dotV0_T4_17_50
      simp only [mkPerm10, raw10, tup6ToFun, subLeft, subRight, leftIdx, rightIdx, FinDigraph.permute, Equiv.ofBijective_apply]
      rcases splits10 i with ⟨a, b, c, d, e, f⟩
      have hp1 := dotV0_T4_17_50_perm3 H h a b c s1
      have hp2 := dotV0_T4_17_50_perm3 H h d e f s2
      rcases h1 : perm3Tup a b c s1 with ⟨x0, x1, x2⟩
      rcases h2 : perm3Tup d e f s2 with ⟨y0, y1, y2⟩
      rw [h1] at hp1; rw [h2] at hp2
      dsimp only at hp1 hp2 ⊢
      cases sw <;> simp only [↓reduceIte, Bool.false_eq_true]
      · change V0_T4_17_50_0.get (code3T0H H x0 x1 x2) * V0_T4_17_50_0.get (code3T0H H y0 y1 y2) = _; rw [hp1, hp2]
      · change V0_T4_17_50_0.get (code3T0H H y0 y1 y2) * V0_T4_17_50_0.get (code3T0H H x0 x1 x2) = _; rw [hp1, hp2]; ring
    rw [Finset.sum_congr rfl (fun x _ => hconst x), Finset.sum_const, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  simp only [Equiv.ofBijective_apply]
  rw [hterm true, hterm false]; ring

private lemma symmetrize_F6_sos2 (H : FinDigraph 6) (h : H.TriFree) : symmetrize F6_sos2 H = 8 * sumFast2 H := by
  unfold symmetrize sumFast2
  rw [← Fintype.sum_equiv (Equiv.ofBijective mkPerm90 mkPerm90_bij) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, F6_sos2_eq, permute_edgeTritH6, permute_code5T2H6, Equiv.ofBijective_apply, mkPerm90, raw90, tup6ToFun]
  rcases hpi : parts90 i with ⟨r0, r1, a, b, c, d⟩
  simp only [↓reduceIte, Bool.false_eq_true]
  have hL := code5T2H_lt H r0 r1 a b; have hR := code5T2H_lt H r0 r1 c d
  have hLs := code5T2H_swapAB h r0 r1 a b; have hRs := code5T2H_swapAB h r0 r1 c d
  have h1 : evalQ2_T4_17_50 (edgeTritH H r0 r1) (code5T2H H r0 r1 b a) (code5T2H H r0 r1 c d) = evalQ2_T4_17_50 (edgeTritH H r0 r1) (code5T2H H r0 r1 a b) (code5T2H H r0 r1 c d) := by rw [hLs, evalQ2_T4_17_50_swapL hL]
  have h2 : evalQ2_T4_17_50 (edgeTritH H r0 r1) (code5T2H H r0 r1 a b) (code5T2H H r0 r1 d c) = evalQ2_T4_17_50 (edgeTritH H r0 r1) (code5T2H H r0 r1 a b) (code5T2H H r0 r1 c d) := by rw [hRs, evalQ2_T4_17_50_swapR hR]
  have h3 : evalQ2_T4_17_50 (edgeTritH H r0 r1) (code5T2H H r0 r1 b a) (code5T2H H r0 r1 d c) = evalQ2_T4_17_50 (edgeTritH H r0 r1) (code5T2H H r0 r1 a b) (code5T2H H r0 r1 c d) := by rw [hLs, evalQ2_T4_17_50_swapL hL, h2]
  have h4 : evalQ2_T4_17_50 (edgeTritH H r0 r1) (code5T2H H r0 r1 c d) (code5T2H H r0 r1 a b) = evalQ2_T4_17_50 (edgeTritH H r0 r1) (code5T2H H r0 r1 a b) (code5T2H H r0 r1 c d) := evalQ2_T4_17_50_symm hL hR
  have h5 : evalQ2_T4_17_50 (edgeTritH H r0 r1) (code5T2H H r0 r1 d c) (code5T2H H r0 r1 a b) = evalQ2_T4_17_50 (edgeTritH H r0 r1) (code5T2H H r0 r1 a b) (code5T2H H r0 r1 c d) := by rw [hRs, evalQ2_T4_17_50_swapL hR, h4]
  have h6 : evalQ2_T4_17_50 (edgeTritH H r0 r1) (code5T2H H r0 r1 c d) (code5T2H H r0 r1 b a) = evalQ2_T4_17_50 (edgeTritH H r0 r1) (code5T2H H r0 r1 a b) (code5T2H H r0 r1 c d) := by rw [hLs, evalQ2_T4_17_50_swapR hL, h4]
  have h7 : evalQ2_T4_17_50 (edgeTritH H r0 r1) (code5T2H H r0 r1 d c) (code5T2H H r0 r1 b a) = evalQ2_T4_17_50 (edgeTritH H r0 r1) (code5T2H H r0 r1 a b) (code5T2H H r0 r1 c d) := by rw [hRs, evalQ2_T4_17_50_swapL hR, h6]
  rw [h1, h2, h3, h4, h5, h6, h7]; ring

private lemma symmetrize_F6_sos4 (H : FinDigraph 6) : symmetrize F6_sos4 H = 2 * sumFast4 H := by
  rw [symmetrize_t4_collapse F6_sos4 (fun H' i => by
    simp only [F6_sos4_eq, permute_code6T4H6, permute_trit4H6, mkPerm360, Equiv.ofBijective_apply, raw360, tup6ToFun]
    rcases quads360 i with ⟨r0, r1, r2, r3, u, w⟩
    simp only [↓reduceIte, Bool.false_eq_true]; exact evalT4_T4_17_50_symm _ _ _)]
  congr 1; unfold sumFast4
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [F6_sos4_eq, permute_code6T4H6, permute_trit4H6, mkPerm360, Equiv.ofBijective_apply, raw360, tup6ToFun]
  rcases quads360 i with ⟨r0, r1, r2, r3, u, w⟩; rfl

private lemma sum_fin6_t4 (f : Fin 6 → Int) : ∑ s : Fin 6, f s = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) = _; ring

private lemma symmetrize_F6_out (H : FinDigraph 6) (h : H.TriFree) : symmetrize F6_out H = 6 * sumFastY H := by
  unfold symmetrize sumFastY
  rw [← Fintype.sum_equiv (Equiv.ofBijective mkPerm120 mkPerm120_bij) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sum_fin6_t4]; unfold F6_out y6Fun sub4of6
  simp only [FinDigraph.permute, Equiv.ofBijective_apply, mkPerm120, raw120, tup6ToFun]
  rcases hpi : pairs120 i with ⟨r, a, b, c, z, u⟩
  have h_acb : Y_T4_17_50_Tree.get (code4H H r a c b) = Y_T4_17_50_Tree.get (code4H H r a b c) := by rw [code4H_swap23 h r a b c]; exact Y_T4_17_50_swap23 (code4H_lt H r a b c)
  have h_bac : Y_T4_17_50_Tree.get (code4H H r b a c) = Y_T4_17_50_Tree.get (code4H H r a b c) := by rw [code4H_swap12 h r a b c]; exact Y_T4_17_50_swap12 (code4H_lt H r a b c)
  have h_bca : Y_T4_17_50_Tree.get (code4H H r b c a) = Y_T4_17_50_Tree.get (code4H H r a b c) := by rw [code4H_swap23 h r b a c, Y_T4_17_50_swap23 (code4H_lt H r b a c), h_bac]
  have h_cab : Y_T4_17_50_Tree.get (code4H H r c a b) = Y_T4_17_50_Tree.get (code4H H r a b c) := by rw [code4H_swap12 h r a c b, Y_T4_17_50_swap12 (code4H_lt H r a c b), h_acb]
  have h_cba : Y_T4_17_50_Tree.get (code4H H r c b a) = Y_T4_17_50_Tree.get (code4H H r a b c) := by rw [code4H_swap23 h r c a b, Y_T4_17_50_swap23 (code4H_lt H r c a b), h_cab]
  change Y_T4_17_50_Tree.get (code4H H r a b c) * _ + Y_T4_17_50_Tree.get (code4H H r a c b) * _ + Y_T4_17_50_Tree.get (code4H H r b a c) * _ + Y_T4_17_50_Tree.get (code4H H r b c a) * _ + Y_T4_17_50_Tree.get (code4H H r c a b) * _ + Y_T4_17_50_Tree.get (code4H H r c b a) * _ = 6 * (Y_T4_17_50_Tree.get (code4H H r a b c) * _)
  rw [h_acb, h_bac, h_bca, h_cab, h_cba]; ring

private lemma symmetrize_F6_total (H : FinDigraph 6) (h : H.TriFree) : symmetrize F6_total H = 2 * evalFast6 H := by
  have hsplit : symmetrize F6_total H = 50 * symmetrize F6_sos0 H + 50 * symmetrize F6_sos2 H + 50 * symmetrize F6_sos4 H + symmetrize F6_out H := by
    unfold symmetrize F6_total; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit, symmetrize_F6_sos0 H h, symmetrize_F6_sos2 H h, symmetrize_F6_sos4 H, symmetrize_F6_out H h]; unfold evalFast6; ring

private lemma evalFast6_ofMask (m : Nat) : evalFast6 (ofMask 6 m) = evalFast6_T4_17_50_Mask m := by
  unfold evalFast6 evalFast6_T4_17_50_Mask sumFast0 sumFast2 sumFast4 sumFastY splits10 parts90 quads360 pairs120
  rw [sumNatAux6_eq_fin, sumNatAux6_eq_fin, sum360_eq, sumNatAux6_eq_fin]
  have hs0 : (∑ i : Fin 10, let (a, b, c, d, e, f) := splits10Tree.get i.val;
        dotV0_T4_17_50 (code3T0H (ofMask 6 m) a b c) (code3T0H (ofMask 6 m) d e f)) =
      ∑ i : Fin 10, let (a, b, c, d, e, f) := splits10Tree.get i.val;
        dotV0_T4_17_50 (code3T0Mask m a b c) (code3T0Mask m d e f) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rcases splits10Tree.get i.val with ⟨a, b, c, d, e, f⟩; rfl
  have hs2 : (∑ i : Fin 90, let (r0, r1, a, b, c, d) := parts90Tree.get i.val;
        evalQ2_T4_17_50 (edgeTritH (ofMask 6 m) r0 r1) (code5T2H (ofMask 6 m) r0 r1 a b) (code5T2H (ofMask 6 m) r0 r1 c d)) =
      ∑ i : Fin 90, let (r0, r1, a, b, c, d) := parts90Tree.get i.val;
        let et := maskEdgeTrit6 m r0.val r1.val;
        if et == 1 then 0 else evalQ2_T4_17_50 et (maskCode5T2 m r0.val r1.val a.val b.val) (maskCode5T2 m r0.val r1.val c.val d.val) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rcases parts90Tree.get i.val with ⟨r0, r1, a, b, c, d⟩; dsimp only
    by_cases h1 : maskEdgeTrit6 m r0.val r1.val = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte]; change evalQ2_T4_17_50 (maskEdgeTrit6 m r0.val r1.val) _ _ = 0; simp [evalQ2_T4_17_50, h1]
    · simp [h1]; rfl
  have hs4 : (∑ i : Fin 360, let (r0, r1, r2, r3, u, w) := quads360Tree.get i.val;
        evalT4_T4_17_50 (code6T4H (ofMask 6 m) r0 r1 r2 r3) (trit4H (ofMask 6 m) r0 r1 r2 r3 u) (trit4H (ofMask 6 m) r0 r1 r2 r3 w)) =
      ∑ i : Fin 360, let (r0, r1, r2, r3, u, w) := quads360Tree.get i.val;
        let c6 := code6T4Mask m r0 r1 r2 r3;
        if t4Id_T4_17_50_Tree.get c6 == 0 then 0 else evalT4_T4_17_50 c6 (trit4Mask m r0 r1 r2 r3 u) (trit4Mask m r0 r1 r2 r3 w) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rcases quads360Tree.get i.val with ⟨r0, r1, r2, r3, u, w⟩; dsimp only
    rw [code6T4H_ofMask, trit4H_ofMask, trit4H_ofMask]
    by_cases h0 : t4Id_T4_17_50_Tree.get (code6T4Mask m r0 r1 r2 r3) = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, evalT4_T4_17_50]
    · simp [h0]
  rw [hs0, hs2, hs4]; rfl

private lemma evalFast6_canon6_neg (idx : Nat) (hidx : idx < 6583) :
    evalFast6 (ofMask 6 (canon6Tree.get idx)) < 0 := by
  rw [evalFast6_ofMask]
  by_cases h0 : idx < 1650
  · exact evalFast6_T4_17_50_Mask_part0 idx (by omega) h0
  · by_cases h1 : idx < 3300
    · exact evalFast6_T4_17_50_Mask_part1 idx (by omega) h1
    · by_cases h2 : idx < 4950
      · exact evalFast6_T4_17_50_Mask_part2 idx (by omega) h2
      · exact evalFast6_T4_17_50_Mask_part3 idx (by omega) hidx

theorem symmetrize_F6_t4_neg (H : FinDigraph 6) (h : H.TriFree) : symmetrize F6_total H < 0 := by
  obtain ⟨idx, hidx, π, hπ⟩ := triFree6_isomorphic_to_canon H h
  rw [← symmetrize_permute F6_total H π, hπ]
  have htf' : (ofMask 6 (canon6Tree.get idx)).TriFree := by rw [← hπ]; exact h.permute π
  rw [symmetrize_F6_total _ htf']
  have hneg := evalFast6_canon6_neg idx hidx
  linarith

/-- **Exact finite-`n` triangle bound `α = 17/50 = 0.34000`.**
Every loopless digraph on `n ≥ 1` vertices with minimum out-degree `r` satisfying
`17 * n ≤ 50 * r` contains a directed cycle of length at most `3`. -/
theorem triangle_17_50 {n r : Nat} (G : CH.Digraph)
    (hn : 0 < n) (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : 17 * n ≤ 50 * r) :
    CH.HasDirectedCycleAtMost G n 3 := by
  by_contra hno3
  obtain ⟨G', hloop', hno3', hreg'⟩ :=
    exists_out_regular_blowup (by omega : 0 < 50) hbound hloop hno3 hdeg
  have hn' : 0 < 50 * n := by omega
  exact false_of_sum_nonneg_of_symmetrize_neg hn' hloop' hno3' F6_total
    (sum_F6_total_nonneg G' hreg') symmetrize_F6_t4_neg

/-- The strict six-vertex certificate also bounds the order minus one. -/
theorem triangle_17_50_pred {n r : ℕ} (G : CH.Digraph) (hn : 0 < n) (hr : 0 < r)
    (loops : CH.Loopless G n) (degree : CH.MinOutdegreeAtLeast G n r)
    (ratio : 17 * (n - 1) ≤ 50 * r) : CH.HasDirectedCycleAtMost G n 3 := by
  by_cases h : 1 < n
  · apply triangle_pred_of_flag (p := 17) (q := 50) (by decide) (by decide)
      (fun H => 50 * F6_sos0 H + 50 * F6_sos2 H + 50 * F6_sos4 H)
      (fun H => y6Fun (sub4of6 H)) (fun H => if H.adj 0 4 = true then 1 else 0)
      ?_ ?_ symmetrize_F6_t4_neg G h loops degree ratio
    · intro v D
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith [sum_F6_sos0_nonneg (n := v) D, sum_F6_sos2_nonneg (n := v) D,
        sum_F6_sos4_nonneg (n := v) D]
    · intro v D a b reg
      exact sum_out6_eq_zero_of_regular D a b y6Fun reg
  · exact triangle_17_50 G hn loops degree (by omega)

end LeanCH.FlagSOS

/-- info: 'LeanCH.FlagSOS.triangle_17_50_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.FlagSOS.triangle_17_50_pred
