import checkpoints.flag_sos_20261202.FlagSOSN6Eval_0
import checkpoints.flag_sos_20261202.FlagSOSN6Eval_1
import checkpoints.flag_sos_20261202.FlagSOSN6Eval_2
import checkpoints.flag_sos_20261202.FlagSOSN6Eval_3

/-!
# Exact Finite-`n` Integer Sum-of-Squares Proof for `q = 3` (`α = 171/500 = 0.3420`)

Proves that every finite loopless digraph on `n ≥ 1` vertices with minimum
out-degree `r` satisfying `171 * n ≤ 500 * r` contains a directed cycle
of length at most `3` (improving Hladký–Král'–Norin `0.3465` by `0.0045` = `34.2%`
of the remaining gap to `1/3`, and automatically closing `(q=3, r=11, n=32)`,
`(q=3, r=12, n=35)`, and `(q=3, r=13, n=38)` for all finite `n ≥ 1`).
-/

namespace LeanCH.FlagSOS

open Finset

private theorem hN6_2 : 2 + 2 + 2 = 6 := rfl

private def w2Fun0 (col : BinTree Int) (K : FinDigraph 4) : Int :=
  if edgeTritH K 0 1 == 2 then col.get (c5Fl0Tree.get (code5T2H K 0 1 2 3)) else 0

private def w2Fun1 (col : BinTree Int) (K : FinDigraph 4) : Int :=
  if edgeTritH K 0 1 == 0 then col.get (c5Fl1Tree.get (code5T2H K 0 1 2 3)) else 0

private def y6Fun (K : FinDigraph 4) : Int :=
  Y6Tree.get (code4H K 0 1 2 3)

private def F6_sos2 (H : FinDigraph 6) : Int :=
  w2Fun0 V1N6Col_0 (subLeft hN6_2 H) * w2Fun0 V1N6Col_0 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_1 (subLeft hN6_2 H) * w2Fun0 V1N6Col_1 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_2 (subLeft hN6_2 H) * w2Fun0 V1N6Col_2 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_3 (subLeft hN6_2 H) * w2Fun0 V1N6Col_3 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_4 (subLeft hN6_2 H) * w2Fun0 V1N6Col_4 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_5 (subLeft hN6_2 H) * w2Fun0 V1N6Col_5 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_6 (subLeft hN6_2 H) * w2Fun0 V1N6Col_6 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_7 (subLeft hN6_2 H) * w2Fun0 V1N6Col_7 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_8 (subLeft hN6_2 H) * w2Fun0 V1N6Col_8 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_9 (subLeft hN6_2 H) * w2Fun0 V1N6Col_9 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_10 (subLeft hN6_2 H) * w2Fun0 V1N6Col_10 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_11 (subLeft hN6_2 H) * w2Fun0 V1N6Col_11 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_12 (subLeft hN6_2 H) * w2Fun0 V1N6Col_12 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_13 (subLeft hN6_2 H) * w2Fun0 V1N6Col_13 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_14 (subLeft hN6_2 H) * w2Fun0 V1N6Col_14 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_15 (subLeft hN6_2 H) * w2Fun0 V1N6Col_15 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_16 (subLeft hN6_2 H) * w2Fun0 V1N6Col_16 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_17 (subLeft hN6_2 H) * w2Fun0 V1N6Col_17 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_18 (subLeft hN6_2 H) * w2Fun0 V1N6Col_18 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_19 (subLeft hN6_2 H) * w2Fun0 V1N6Col_19 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_20 (subLeft hN6_2 H) * w2Fun0 V1N6Col_20 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_21 (subLeft hN6_2 H) * w2Fun0 V1N6Col_21 (subRight hN6_2 H) +
  w2Fun0 V1N6Col_22 (subLeft hN6_2 H) * w2Fun0 V1N6Col_22 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_0 (subLeft hN6_2 H) * w2Fun1 V2N6Col_0 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_1 (subLeft hN6_2 H) * w2Fun1 V2N6Col_1 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_2 (subLeft hN6_2 H) * w2Fun1 V2N6Col_2 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_3 (subLeft hN6_2 H) * w2Fun1 V2N6Col_3 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_4 (subLeft hN6_2 H) * w2Fun1 V2N6Col_4 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_5 (subLeft hN6_2 H) * w2Fun1 V2N6Col_5 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_6 (subLeft hN6_2 H) * w2Fun1 V2N6Col_6 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_7 (subLeft hN6_2 H) * w2Fun1 V2N6Col_7 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_8 (subLeft hN6_2 H) * w2Fun1 V2N6Col_8 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_9 (subLeft hN6_2 H) * w2Fun1 V2N6Col_9 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_10 (subLeft hN6_2 H) * w2Fun1 V2N6Col_10 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_11 (subLeft hN6_2 H) * w2Fun1 V2N6Col_11 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_12 (subLeft hN6_2 H) * w2Fun1 V2N6Col_12 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_13 (subLeft hN6_2 H) * w2Fun1 V2N6Col_13 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_14 (subLeft hN6_2 H) * w2Fun1 V2N6Col_14 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_15 (subLeft hN6_2 H) * w2Fun1 V2N6Col_15 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_16 (subLeft hN6_2 H) * w2Fun1 V2N6Col_16 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_17 (subLeft hN6_2 H) * w2Fun1 V2N6Col_17 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_18 (subLeft hN6_2 H) * w2Fun1 V2N6Col_18 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_19 (subLeft hN6_2 H) * w2Fun1 V2N6Col_19 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_20 (subLeft hN6_2 H) * w2Fun1 V2N6Col_20 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_21 (subLeft hN6_2 H) * w2Fun1 V2N6Col_21 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_22 (subLeft hN6_2 H) * w2Fun1 V2N6Col_22 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_23 (subLeft hN6_2 H) * w2Fun1 V2N6Col_23 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_24 (subLeft hN6_2 H) * w2Fun1 V2N6Col_24 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_25 (subLeft hN6_2 H) * w2Fun1 V2N6Col_25 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_26 (subLeft hN6_2 H) * w2Fun1 V2N6Col_26 (subRight hN6_2 H) +
  w2Fun1 V2N6Col_27 (subLeft hN6_2 H) * w2Fun1 V2N6Col_27 (subRight hN6_2 H)

private def F6_out (H : FinDigraph 6) : Int :=
  y6Fun (sub4of6 H) * (500 * (if H.adj 0 4 = true then 1 else 0) - 171)

private def F6_total (H : FinDigraph 6) : Int :=
  500 * F6_sos2 H + F6_out H

private lemma F6_sos2_eq (H : FinDigraph 6) :
    F6_sos2 H = evalQ2N6 (edgeTritH H 0 1) (code5T2H H 0 1 2 3) (code5T2H H 0 1 4 5) := by
  have hcL := code5T2H_lt H 0 1 2 3
  have hcR := code5T2H_lt H 0 1 4 5
  have hf0L := (c5Fl_spec hcL).1; have hf0R := (c5Fl_spec hcR).1
  have hf1L := (c5Fl_spec hcL).2.1; have hf1R := (c5Fl_spec hcR).2.1
  unfold F6_sos2 w2Fun0 w2Fun1 evalQ2N6
  change (if edgeTritH H 0 1 == 2 then V1N6Col_0.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_0.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_1.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_1.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_2.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_2.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_3.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_3.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_4.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_4.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_5.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_5.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_6.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_6.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_7.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_7.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_8.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_8.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_9.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_9.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_10.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_10.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_11.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_11.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_12.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_12.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_13.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_13.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_14.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_14.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_15.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_15.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_16.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_16.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_17.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_17.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_18.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_18.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_19.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_19.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_20.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_20.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_21.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_21.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 2 then V1N6Col_22.get (c5Fl0Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 2 then V1N6Col_22.get (c5Fl0Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_0.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_0.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_1.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_1.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_2.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_2.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_3.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_3.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_4.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_4.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_5.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_5.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_6.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_6.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_7.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_7.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_8.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_8.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_9.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_9.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_10.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_10.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_11.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_11.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_12.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_12.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_13.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_13.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_14.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_14.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_15.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_15.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_16.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_16.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_17.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_17.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_18.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_18.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_19.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_19.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_20.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_20.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_21.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_21.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_22.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_22.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_23.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_23.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_24.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_24.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_25.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_25.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_26.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_26.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) + (if edgeTritH H 0 1 == 0 then V2N6Col_27.get (c5Fl1Tree.get (code5T2H H 0 1 2 3)) else 0) * (if edgeTritH H 0 1 == 0 then V2N6Col_27.get (c5Fl1Tree.get (code5T2H H 0 1 4 5)) else 0) = _
  generalize edgeTritH H 0 1 = et
  generalize c5Fl0Tree.get (code5T2H H 0 1 2 3) = f0L at hf0L ⊢
  generalize c5Fl0Tree.get (code5T2H H 0 1 4 5) = f0R at hf0R ⊢
  generalize c5Fl1Tree.get (code5T2H H 0 1 2 3) = f1L at hf1L ⊢
  generalize c5Fl1Tree.get (code5T2H H 0 1 4 5) = f1R at hf1R ⊢
  by_cases h2 : et = 2
  · rw [h2]; simp only [beq_self_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true, mul_zero, add_zero]
    exact (Q1N6_spec hf0L hf0R).1
  · by_cases h0 : et = 0
    · rw [h0]; simp only [beq_self_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true, mul_zero, add_zero, zero_add]
      exact (Q2N6_spec hf1L hf1R).1
    · simp only [beq_iff_eq, h2, h0, ↓reduceIte, mul_zero, add_zero]

private lemma sum_F6_sos2_nonneg {n : Nat} (G : CH.Digraph) :
    0 ≤ ∑ τ : Fin 6 → Fin n, F6_sos2 (induced G τ) := by
  unfold F6_sos2
  simp only [Finset.sum_add_distrib]
  have h1_0 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_0)
  have h1_1 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_1)
  have h1_2 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_2)
  have h1_3 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_3)
  have h1_4 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_4)
  have h1_5 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_5)
  have h1_6 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_6)
  have h1_7 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_7)
  have h1_8 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_8)
  have h1_9 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_9)
  have h1_10 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_10)
  have h1_11 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_11)
  have h1_12 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_12)
  have h1_13 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_13)
  have h1_14 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_14)
  have h1_15 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_15)
  have h1_16 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_16)
  have h1_17 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_17)
  have h1_18 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_18)
  have h1_19 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_19)
  have h1_20 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_20)
  have h1_21 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_21)
  have h1_22 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun0 V1N6Col_22)
  have h2_0 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_0)
  have h2_1 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_1)
  have h2_2 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_2)
  have h2_3 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_3)
  have h2_4 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_4)
  have h2_5 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_5)
  have h2_6 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_6)
  have h2_7 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_7)
  have h2_8 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_8)
  have h2_9 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_9)
  have h2_10 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_10)
  have h2_11 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_11)
  have h2_12 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_12)
  have h2_13 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_13)
  have h2_14 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_14)
  have h2_15 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_15)
  have h2_16 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_16)
  have h2_17 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_17)
  have h2_18 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_18)
  have h2_19 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_19)
  have h2_20 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_20)
  have h2_21 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_21)
  have h2_22 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_22)
  have h2_23 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_23)
  have h2_24 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_24)
  have h2_25 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_25)
  have h2_26 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_26)
  have h2_27 := sum_sos_nonneg (n := n) hN6_2 G (w2Fun1 V2N6Col_27)
  linarith

private lemma sum_F6_total_nonneg {n : Nat} (G : CH.Digraph)
    (hreg : ∀ v : Fin n, (500 : Int) * (outDeg G n v : Int) = (171 : Int) * (n : Int)) :
    0 ≤ ∑ τ : Fin 6 → Fin n, F6_total (induced G τ) := by
  unfold F6_total
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 := sum_F6_sos2_nonneg (n := n) G
  have hout : ∑ τ : Fin 6 → Fin n, F6_out (induced G τ) = 0 :=
    sum_out6_eq_zero_of_regular G 171 500 y6Fun hreg
  linarith

private lemma evalQ2N6_symm {et cL cR : Nat} (hL : cL < 243) (hR : cR < 243) :
    evalQ2N6 et cR cL = evalQ2N6 et cL cR := by
  unfold evalQ2N6
  split_ifs
  · exact (Q1N6_spec (c5Fl_spec hL).1 (c5Fl_spec hR).1).2
  · exact (Q2N6_spec (c5Fl_spec hL).2.1 (c5Fl_spec hR).2.1).2
  · rfl

private lemma evalQ2N6_swapL {et cL cR : Nat} (hL : cL < 243) :
    evalQ2N6 et (swapAB_5 cL) cR = evalQ2N6 et cL cR := by
  unfold evalQ2N6
  rw [(c5Fl_spec hL).2.2.1, (c5Fl_spec hL).2.2.2]

private lemma evalQ2N6_swapR {et cL cR : Nat} (hR : cR < 243) :
    evalQ2N6 et cL (swapAB_5 cR) = evalQ2N6 et cL cR := by
  unfold evalQ2N6
  rw [(c5Fl_spec hR).2.2.1, (c5Fl_spec hR).2.2.2]

private def sumFast2N6 (H : FinDigraph 6) : Int :=
  ∑ i : Fin 90,
    let (r0, r1, a, b, c, d) := parts90 i
    evalQ2N6 (edgeTritH H r0 r1) (code5T2H H r0 r1 a b) (code5T2H H r0 r1 c d)

private def sumFastYN6 (H : FinDigraph 6) : Int :=
  ∑ i : Fin 120,
    let (r, a, b, c, z, _) := pairs120 i
    Y6Tree.get (code4H H r a b c) * (500 * (if H.adj r z = true then 1 else 0) - 171)

private def evalFast6 (H : FinDigraph 6) : Int :=
  4 * 500 * sumFast2N6 H + 3 * sumFastYN6 H

private lemma permute_edgeTritH6 (H : FinDigraph 6) (σ : Equiv.Perm (Fin 6)) (u v : Fin 6) :
    edgeTritH (H.permute σ) u v = edgeTritH H (σ u) (σ v) := rfl
private lemma permute_code5T2H6 (H : FinDigraph 6) (σ : Equiv.Perm (Fin 6)) (r0 r1 a b : Fin 6) :
    code5T2H (H.permute σ) r0 r1 a b = code5T2H H (σ r0) (σ r1) (σ a) (σ b) := rfl

private lemma symmetrize_F6_sos2 (H : FinDigraph 6) (h : H.TriFree) :
    symmetrize F6_sos2 H = 8 * sumFast2N6 H := by
  unfold symmetrize sumFast2N6
  rw [← Fintype.sum_equiv (Equiv.ofBijective mkPerm90 mkPerm90_bij) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, F6_sos2_eq, permute_edgeTritH6, permute_code5T2H6,
             Equiv.ofBijective_apply, mkPerm90, raw90, tup6ToFun]
  rcases hpi : parts90 i with ⟨r0, r1, a, b, c, d⟩
  simp only [↓reduceIte, Bool.false_eq_true]
  have hL := code5T2H_lt H r0 r1 a b; have hR := code5T2H_lt H r0 r1 c d
  have hLs := code5T2H_swapAB h r0 r1 a b; have hRs := code5T2H_swapAB h r0 r1 c d
  have h1 : evalQ2N6 (edgeTritH H r0 r1) (code5T2H H r0 r1 b a) (code5T2H H r0 r1 c d) = evalQ2N6 (edgeTritH H r0 r1) (code5T2H H r0 r1 a b) (code5T2H H r0 r1 c d) := by
    rw [hLs, evalQ2N6_swapL hL]
  have h2 : evalQ2N6 (edgeTritH H r0 r1) (code5T2H H r0 r1 a b) (code5T2H H r0 r1 d c) = evalQ2N6 (edgeTritH H r0 r1) (code5T2H H r0 r1 a b) (code5T2H H r0 r1 c d) := by
    rw [hRs, evalQ2N6_swapR hR]
  have h3 : evalQ2N6 (edgeTritH H r0 r1) (code5T2H H r0 r1 b a) (code5T2H H r0 r1 d c) = evalQ2N6 (edgeTritH H r0 r1) (code5T2H H r0 r1 a b) (code5T2H H r0 r1 c d) := by
    rw [hLs, evalQ2N6_swapL hL, h2]
  have h4 : evalQ2N6 (edgeTritH H r0 r1) (code5T2H H r0 r1 c d) (code5T2H H r0 r1 a b) = evalQ2N6 (edgeTritH H r0 r1) (code5T2H H r0 r1 a b) (code5T2H H r0 r1 c d) := evalQ2N6_symm hL hR
  have h5 : evalQ2N6 (edgeTritH H r0 r1) (code5T2H H r0 r1 d c) (code5T2H H r0 r1 a b) = evalQ2N6 (edgeTritH H r0 r1) (code5T2H H r0 r1 a b) (code5T2H H r0 r1 c d) := by
    rw [hRs, evalQ2N6_swapL hR, h4]
  have h6 : evalQ2N6 (edgeTritH H r0 r1) (code5T2H H r0 r1 c d) (code5T2H H r0 r1 b a) = evalQ2N6 (edgeTritH H r0 r1) (code5T2H H r0 r1 a b) (code5T2H H r0 r1 c d) := by
    rw [hLs, evalQ2N6_swapR hL, h4]
  have h7 : evalQ2N6 (edgeTritH H r0 r1) (code5T2H H r0 r1 d c) (code5T2H H r0 r1 b a) = evalQ2N6 (edgeTritH H r0 r1) (code5T2H H r0 r1 a b) (code5T2H H r0 r1 c d) := by
    rw [hRs, evalQ2N6_swapL hR, h6]
  rw [h1, h2, h3, h4, h5, h6, h7]; ring

private lemma sum_fin6_n6 (f : Fin 6 → Int) :
    ∑ s : Fin 6, f s = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) = _; ring

private lemma symmetrize_F6_out (H : FinDigraph 6) (h : H.TriFree) :
    symmetrize F6_out H = 6 * sumFastYN6 H := by
  unfold symmetrize sumFastYN6
  rw [← Fintype.sum_equiv (Equiv.ofBijective mkPerm120 mkPerm120_bij) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sum_fin6_n6]
  unfold F6_out y6Fun sub4of6
  simp only [FinDigraph.permute, Equiv.ofBijective_apply, mkPerm120, raw120, tup6ToFun]
  rcases hpi : pairs120 i with ⟨r, a, b, c, z, u⟩
  have h_acb : Y6Tree.get (code4H H r a c b) = Y6Tree.get (code4H H r a b c) := by
    rw [code4H_swap23 h r a b c]; exact Y6_swap23 (code4H_lt H r a b c)
  have h_bac : Y6Tree.get (code4H H r b a c) = Y6Tree.get (code4H H r a b c) := by
    rw [code4H_swap12 h r a b c]; exact Y6_swap12 (code4H_lt H r a b c)
  have h_bca : Y6Tree.get (code4H H r b c a) = Y6Tree.get (code4H H r a b c) := by
    rw [code4H_swap23 h r b a c, Y6_swap23 (code4H_lt H r b a c), h_bac]
  have h_cab : Y6Tree.get (code4H H r c a b) = Y6Tree.get (code4H H r a b c) := by
    rw [code4H_swap12 h r a c b, Y6_swap12 (code4H_lt H r a c b), h_acb]
  have h_cba : Y6Tree.get (code4H H r c b a) = Y6Tree.get (code4H H r a b c) := by
    rw [code4H_swap23 h r c a b, Y6_swap23 (code4H_lt H r c a b), h_cab]
  change Y6Tree.get (code4H H r a b c) * _ + Y6Tree.get (code4H H r a c b) * _ +
         Y6Tree.get (code4H H r b a c) * _ + Y6Tree.get (code4H H r b c a) * _ +
         Y6Tree.get (code4H H r c a b) * _ + Y6Tree.get (code4H H r c b a) * _ =
         6 * (Y6Tree.get (code4H H r a b c) * _)
  rw [h_acb, h_bac, h_bca, h_cab, h_cba]; ring

private lemma symmetrize_F6_total (H : FinDigraph 6) (h : H.TriFree) :
    symmetrize F6_total H = 2 * evalFast6 H := by
  have hsplit : symmetrize F6_total H =
      500 * symmetrize F6_sos2 H + symmetrize F6_out H := by
    unfold symmetrize F6_total
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit, symmetrize_F6_sos2 H h, symmetrize_F6_out H h]
  unfold evalFast6; ring

private lemma evalFast6_ofMask (m : Nat) : evalFast6 (ofMask 6 m) = evalFast6Mask m := by
  unfold evalFast6 evalFast6Mask sumFast2N6 sumFastYN6 parts90 pairs120
  rw [sumNatAux6_eq_fin, sumNatAux6_eq_fin]
  congr 1
  · congr 1; refine Finset.sum_congr rfl (fun i _ => ?_)
    rcases parts90Tree.get i.val with ⟨r0, r1, a, b, c, d⟩
    dsimp only
    by_cases h1 : maskEdgeTrit6 m r0.val r1.val = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte]
      change evalQ2N6 (maskEdgeTrit6 m r0.val r1.val) _ _ = 0
      simp [evalQ2N6, h1]
    · simp [h1]; rfl

private lemma evalFast6_canon6_neg (idx : Nat) (hidx : idx < 6583) :
    evalFast6 (ofMask 6 (canon6Tree.get idx)) < 0 := by
  rw [evalFast6_ofMask]
  by_cases h0 : idx < 1650
  · exact evalFast6Mask_part0 idx (by omega) h0
  · by_cases h1 : idx < 3300
    · exact evalFast6Mask_part1 idx (by omega) h1
    · by_cases h2 : idx < 4950
      · exact evalFast6Mask_part2 idx (by omega) h2
      · exact evalFast6Mask_part3 idx (by omega) hidx

/-- Every triangle-free `FinDigraph 6` has strictly negative `symmetrize F6_total`. -/
theorem symmetrize_F6_total_neg (H : FinDigraph 6) (h : H.TriFree) :
    symmetrize F6_total H < 0 := by
  obtain ⟨idx, hidx, π, hπ⟩ := triFree6_isomorphic_to_canon H h
  rw [← symmetrize_permute F6_total H π, hπ]
  have htf' : (ofMask 6 (canon6Tree.get idx)).TriFree := by
    rw [← hπ]; exact h.permute π
  rw [symmetrize_F6_total _ htf']
  have hneg := evalFast6_canon6_neg idx hidx
  linarith

/-- **Exact finite-`n` triangle bound `α = 171/500 = 0.3420`.**
Every loopless digraph on `n ≥ 1` vertices with minimum out-degree `r` satisfying
`171 * n ≤ 500 * r` contains a directed cycle of length at most `3`. -/
theorem triangle_171_500 {n r : Nat} (G : CH.Digraph)
    (hn : 0 < n) (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : 171 * n ≤ 500 * r) :
    CH.HasDirectedCycleAtMost G n 3 := by
  by_contra hno3
  obtain ⟨G', hloop', hno3', hreg'⟩ :=
    exists_out_regular_blowup (by omega : 0 < 500) hbound hloop hno3 hdeg
  have hn' : 0 < 500 * n := by omega
  exact false_of_sum_nonneg_of_symmetrize_neg hn' hloop' hno3' F6_total
    (sum_F6_total_nonneg G' hreg') symmetrize_F6_total_neg

end LeanCH.FlagSOS
