import checkpoints.compromise_generic_20261201.rays.n39_d13_h16_rpooled_table
import checkpoints.compromise_generic_20261201.cg_SlopeScore

namespace CH.CompromiseGeneric.Rays.d13_h16_step3_4
open PairMoment

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def g0_0 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (30940 : Int) else default) else (if code == 1 then (-21229 : Int) else default)) else (if code < 3 then (if code == 2 then (-22172 : Int) else default) else (if code < 4 then (if code == 3 then (-21229 : Int) else default) else (if code == 4 then (576 : Int) else default)))) else (if code < 8 then (if code < 6 then (if code == 5 then (44056 : Int) else default) else (if code < 7 then (if code == 6 then (-22172 : Int) else default) else (if code == 7 then (44056 : Int) else default))) else (if code < 9 then (if code == 8 then (-3693 : Int) else default) else (if code < 10 then (if code == 9 then (3117 : Int) else default) else (if code == 10 then (8768 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (288 : Int) else default) else (if code == 12 then (8768 : Int) else default)) else (if code < 14 then (if code == 13 then (-24922 : Int) else default) else (if code < 15 then (if code == 14 then (1519 : Int) else default) else (if code == 15 then (288 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (1519 : Int) else default) else (if code < 27 then (if code == 17 then (-1519 : Int) else default) else (if code == 27 then (-6018 : Int) else default))) else (if code < 33 then (if code == 29 then (8192 : Int) else default) else (if code < 35 then (if code == 33 then (8192 : Int) else default) else (if code == 35 then (-2541 : Int) else default)))))

private def g0_1 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-21229 : Int) else default) else (if code == 1 then (23621 : Int) else default)) else (if code < 3 then (if code == 2 then (21300 : Int) else default) else (if code < 4 then (if code == 3 then (10565 : Int) else default) else (if code == 4 then (-576 : Int) else default)))) else (if code < 8 then (if code < 6 then (if code == 5 then (-42092 : Int) else default) else (if code < 7 then (if code == 6 then (14772 : Int) else default) else (if code == 7 then (-38828 : Int) else default))) else (if code < 9 then (if code == 8 then (10707 : Int) else default) else (if code < 10 then (if code == 9 then (-7793 : Int) else default) else (if code == 10 then (-7163 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (-288 : Int) else default) else (if code == 12 then (-3899 : Int) else default)) else (if code < 14 then (if code == 13 then (23124 : Int) else default) else (if code < 15 then (if code == 14 then (5009 : Int) else default) else (if code == 15 then (-288 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (-8047 : Int) else default) else (if code < 27 then (if code == 17 then (1519 : Int) else default) else (if code == 27 then (2781 : Int) else default))) else (if code < 33 then (if code == 29 then (-9851 : Int) else default) else (if code < 35 then (if code == 33 then (-59 : Int) else default) else (if code == 35 then (-2135 : Int) else default)))))

private def g0_2 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-22172 : Int) else default) else (if code == 1 then (21300 : Int) else default)) else (if code < 3 then (if code == 2 then (21986 : Int) else default) else (if code < 4 then (if code == 3 then (14772 : Int) else default) else (if code == 4 then (-288 : Int) else default)))) else (if code < 8 then (if code < 6 then (if code == 5 then (-46056 : Int) else default) else (if code < 7 then (if code == 6 then (18722 : Int) else default) else (if code == 7 then (-44424 : Int) else default))) else (if code < 9 then (if code == 8 then (14400 : Int) else default) else (if code < 10 then (if code == 9 then (-11774 : Int) else default) else (if code == 10 then (-4972 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (-144 : Int) else default) else (if code == 12 then (-3340 : Int) else default)) else (if code < 14 then (if code == 13 then (27760 : Int) else default) else (if code < 15 then (if code == 14 then (658 : Int) else default) else (if code == 15 then (-144 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (-5870 : Int) else default) else (if code < 27 then (if code == 17 then (2606 : Int) else default) else (if code == 27 then (-912 : Int) else default))) else (if code < 33 then (if code == 29 then (-6316 : Int) else default) else (if code < 35 then (if code == 33 then (-1420 : Int) else default) else (if code == 35 then (2134 : Int) else default)))))

private def g0_3 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-21229 : Int) else default) else (if code == 1 then (10565 : Int) else default)) else (if code < 3 then (if code == 2 then (14772 : Int) else default) else (if code < 4 then (if code == 3 then (23621 : Int) else default) else (if code == 4 then (-576 : Int) else default)))) else (if code < 8 then (if code < 6 then (if code == 5 then (-38828 : Int) else default) else (if code < 7 then (if code == 6 then (21300 : Int) else default) else (if code == 7 then (-42092 : Int) else default))) else (if code < 9 then (if code == 8 then (10707 : Int) else default) else (if code < 10 then (if code == 9 then (-7793 : Int) else default) else (if code == 10 then (-3899 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (-288 : Int) else default) else (if code == 12 then (-7163 : Int) else default)) else (if code < 14 then (if code == 13 then (23124 : Int) else default) else (if code < 15 then (if code == 14 then (-8047 : Int) else default) else (if code == 15 then (-288 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (5009 : Int) else default) else (if code < 27 then (if code == 17 then (1519 : Int) else default) else (if code == 27 then (2781 : Int) else default))) else (if code < 33 then (if code == 29 then (-59 : Int) else default) else (if code < 35 then (if code == 33 then (-9851 : Int) else default) else (if code == 35 then (-2135 : Int) else default)))))

private def g0_4 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (576 : Int) else default) else (if code == 1 then (-576 : Int) else default)) else (if code < 3 then (if code == 2 then (-288 : Int) else default) else (if code < 4 then (if code == 3 then (-576 : Int) else default) else (if code == 4 then (576 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (288 : Int) else default) else (if code == 6 then (-288 : Int) else default)) else (if code < 9 then (if code == 7 then (288 : Int) else default) else (if code < 10 then (if code == 9 then (-576 : Int) else default) else (if code == 10 then (288 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (288 : Int) else default) else (if code == 12 then (288 : Int) else default)) else (if code < 14 then (if code == 13 then (-576 : Int) else default) else (if code < 15 then (if code == 14 then (288 : Int) else default) else (if code == 15 then (288 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (288 : Int) else default) else (if code == 17 then (-288 : Int) else default)) else (if code < 33 then (if code == 29 then (-288 : Int) else default) else (if code < 35 then (if code == 33 then (-288 : Int) else default) else (if code == 35 then (1152 : Int) else default)))))

private def g0_5 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (44056 : Int) else default) else (if code == 1 then (-42092 : Int) else default)) else (if code < 3 then (if code == 2 then (-46056 : Int) else default) else (if code < 4 then (if code == 3 then (-38828 : Int) else default) else (if code == 4 then (288 : Int) else default)))) else (if code < 8 then (if code < 6 then (if code == 5 then (109448 : Int) else default) else (if code < 7 then (if code == 6 then (-44424 : Int) else default) else (if code == 7 then (108632 : Int) else default))) else (if code < 9 then (if code == 8 then (-42828 : Int) else default) else (if code < 10 then (if code == 9 then (33188 : Int) else default) else (if code == 10 then (8576 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (144 : Int) else default) else (if code == 12 then (7760 : Int) else default)) else (if code < 14 then (if code == 13 then (-64584 : Int) else default) else (if code < 15 then (if code == 14 then (3436 : Int) else default) else (if code == 15 then (144 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (6700 : Int) else default) else (if code < 27 then (if code == 17 then (-5068 : Int) else default) else (if code == 27 then (1824 : Int) else default))) else (if code < 33 then (if code == 29 then (9104 : Int) else default) else (if code < 35 then (if code == 33 then (6656 : Int) else default) else (if code == 35 then (4508 : Int) else default)))))

private def g0_6 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-22172 : Int) else default) else (if code == 1 then (14772 : Int) else default)) else (if code < 3 then (if code == 2 then (18722 : Int) else default) else (if code < 4 then (if code == 3 then (21300 : Int) else default) else (if code == 4 then (-288 : Int) else default)))) else (if code < 8 then (if code < 6 then (if code == 5 then (-44424 : Int) else default) else (if code < 7 then (if code == 6 then (21986 : Int) else default) else (if code == 7 then (-46056 : Int) else default))) else (if code < 9 then (if code == 8 then (14400 : Int) else default) else (if code < 10 then (if code == 9 then (-11774 : Int) else default) else (if code == 10 then (-3340 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (-144 : Int) else default) else (if code == 12 then (-4972 : Int) else default)) else (if code < 14 then (if code == 13 then (27760 : Int) else default) else (if code < 15 then (if code == 14 then (-5870 : Int) else default) else (if code == 15 then (-144 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (658 : Int) else default) else (if code < 27 then (if code == 17 then (2606 : Int) else default) else (if code == 27 then (-912 : Int) else default))) else (if code < 33 then (if code == 29 then (-1420 : Int) else default) else (if code < 35 then (if code == 33 then (-6316 : Int) else default) else (if code == 35 then (2134 : Int) else default)))))

private def g0_7 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (44056 : Int) else default) else (if code == 1 then (-38828 : Int) else default)) else (if code < 3 then (if code == 2 then (-44424 : Int) else default) else (if code < 4 then (if code == 3 then (-42092 : Int) else default) else (if code == 4 then (288 : Int) else default)))) else (if code < 8 then (if code < 6 then (if code == 5 then (108632 : Int) else default) else (if code < 7 then (if code == 6 then (-46056 : Int) else default) else (if code == 7 then (109448 : Int) else default))) else (if code < 9 then (if code == 8 then (-42828 : Int) else default) else (if code < 10 then (if code == 9 then (33188 : Int) else default) else (if code == 10 then (7760 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (144 : Int) else default) else (if code == 12 then (8576 : Int) else default)) else (if code < 14 then (if code == 13 then (-64584 : Int) else default) else (if code < 15 then (if code == 14 then (6700 : Int) else default) else (if code == 15 then (144 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (3436 : Int) else default) else (if code < 27 then (if code == 17 then (-5068 : Int) else default) else (if code == 27 then (1824 : Int) else default))) else (if code < 33 then (if code == 29 then (6656 : Int) else default) else (if code < 35 then (if code == 33 then (9104 : Int) else default) else (if code == 35 then (4508 : Int) else default)))))

private def g0_8 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-3693 : Int) else default) else (if code == 1 then (10707 : Int) else default)) else (if code < 3 then (if code == 2 then (14400 : Int) else default) else (if code == 3 then (10707 : Int) else default))) else (if code < 7 then (if code < 6 then (if code == 5 then (-42828 : Int) else default) else (if code == 6 then (14400 : Int) else default)) else (if code < 8 then (if code == 7 then (-42828 : Int) else default) else (if code < 9 then (if code == 8 then (32121 : Int) else default) else (if code == 9 then (-25107 : Int) else default))))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (3693 : Int) else default) else (if code == 12 then (3693 : Int) else default)) else (if code < 14 then (if code == 13 then (28800 : Int) else default) else (if code < 16 then (if code == 14 then (-3693 : Int) else default) else (if code == 16 then (-3693 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (3693 : Int) else default) else (if code == 27 then (-11079 : Int) else default)) else (if code < 33 then (if code == 29 then (3693 : Int) else default) else (if code < 35 then (if code == 33 then (3693 : Int) else default) else (if code == 35 then (-2949 : Int) else default)))))

private def g0_9 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (3117 : Int) else default) else (if code == 1 then (-7793 : Int) else default)) else (if code < 3 then (if code == 2 then (-11774 : Int) else default) else (if code < 4 then (if code == 3 then (-7793 : Int) else default) else (if code == 4 then (-576 : Int) else default)))) else (if code < 8 then (if code < 6 then (if code == 5 then (33188 : Int) else default) else (if code < 7 then (if code == 6 then (-11774 : Int) else default) else (if code == 7 then (33188 : Int) else default))) else (if code < 9 then (if code == 8 then (-25107 : Int) else default) else (if code < 10 then (if code == 9 then (21007 : Int) else default) else (if code == 10 then (-3981 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (-288 : Int) else default) else (if code == 12 then (-3981 : Int) else default)) else (if code < 14 then (if code == 13 then (-23548 : Int) else default) else (if code < 15 then (if code == 14 then (3405 : Int) else default) else (if code == 15 then (-288 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (3405 : Int) else default) else (if code < 27 then (if code == 17 then (-3405 : Int) else default) else (if code == 27 then (11079 : Int) else default))) else (if code < 33 then (if code == 29 then (-3405 : Int) else default) else (if code < 35 then (if code == 33 then (-3405 : Int) else default) else (if code == 35 then (-2879 : Int) else default)))))

private def g0_10 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (8768 : Int) else default) else (if code == 1 then (-7163 : Int) else default)) else (if code < 3 then (if code == 2 then (-4972 : Int) else default) else (if code < 4 then (if code == 3 then (-3899 : Int) else default) else (if code == 4 then (288 : Int) else default)))) else (if code < 8 then (if code < 6 then (if code == 5 then (8576 : Int) else default) else (if code < 7 then (if code == 6 then (-3340 : Int) else default) else (if code == 7 then (7760 : Int) else default))) else (if code < 9 then (if code == 8 then (3693 : Int) else default) else (if code < 10 then (if code == 9 then (-3981 : Int) else default) else (if code == 10 then (5020 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (144 : Int) else default) else (if code == 12 then (4204 : Int) else default)) else (if code < 14 then (if code == 13 then (-1838 : Int) else default) else (if code < 15 then (if code == 14 then (-2719 : Int) else default) else (if code == 15 then (144 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (545 : Int) else default) else (if code < 27 then (if code == 17 then (1087 : Int) else default) else (if code == 27 then (-6930 : Int) else default))) else (if code < 33 then (if code == 29 then (5548 : Int) else default) else (if code < 35 then (if code == 33 then (3100 : Int) else default) else (if code == 35 then (4269 : Int) else default)))))

private def g0_11 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (288 : Int) else default) else (if code == 1 then (-288 : Int) else default)) else (if code < 3 then (if code == 2 then (-144 : Int) else default) else (if code < 4 then (if code == 3 then (-288 : Int) else default) else (if code == 4 then (288 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (144 : Int) else default) else (if code == 6 then (-144 : Int) else default)) else (if code < 9 then (if code == 7 then (144 : Int) else default) else (if code < 10 then (if code == 9 then (-288 : Int) else default) else (if code == 10 then (144 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (144 : Int) else default) else (if code == 12 then (144 : Int) else default)) else (if code < 14 then (if code == 13 then (-288 : Int) else default) else (if code < 15 then (if code == 14 then (144 : Int) else default) else (if code == 15 then (144 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (144 : Int) else default) else (if code == 17 then (-144 : Int) else default)) else (if code < 33 then (if code == 29 then (-144 : Int) else default) else (if code < 35 then (if code == 33 then (-144 : Int) else default) else (if code == 35 then (576 : Int) else default)))))

private def g0_12 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (8768 : Int) else default) else (if code == 1 then (-3899 : Int) else default)) else (if code < 3 then (if code == 2 then (-3340 : Int) else default) else (if code < 4 then (if code == 3 then (-7163 : Int) else default) else (if code == 4 then (288 : Int) else default)))) else (if code < 8 then (if code < 6 then (if code == 5 then (7760 : Int) else default) else (if code < 7 then (if code == 6 then (-4972 : Int) else default) else (if code == 7 then (8576 : Int) else default))) else (if code < 9 then (if code == 8 then (3693 : Int) else default) else (if code < 10 then (if code == 9 then (-3981 : Int) else default) else (if code == 10 then (4204 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (144 : Int) else default) else (if code == 12 then (5020 : Int) else default)) else (if code < 14 then (if code == 13 then (-1838 : Int) else default) else (if code < 15 then (if code == 14 then (545 : Int) else default) else (if code == 15 then (144 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (-2719 : Int) else default) else (if code < 27 then (if code == 17 then (1087 : Int) else default) else (if code == 27 then (-6930 : Int) else default))) else (if code < 33 then (if code == 29 then (3100 : Int) else default) else (if code < 35 then (if code == 33 then (5548 : Int) else default) else (if code == 35 then (4269 : Int) else default)))))

private def g0_13 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-24922 : Int) else default) else (if code == 1 then (23124 : Int) else default)) else (if code < 3 then (if code == 2 then (27760 : Int) else default) else (if code < 4 then (if code == 3 then (23124 : Int) else default) else (if code == 4 then (-576 : Int) else default)))) else (if code < 8 then (if code < 6 then (if code == 5 then (-64584 : Int) else default) else (if code < 7 then (if code == 6 then (27760 : Int) else default) else (if code == 7 then (-64584 : Int) else default))) else (if code < 9 then (if code == 8 then (28800 : Int) else default) else (if code < 10 then (if code == 9 then (-23548 : Int) else default) else (if code == 10 then (-1838 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (-288 : Int) else default) else (if code == 12 then (-1838 : Int) else default)) else (if code < 14 then (if code == 13 then (42572 : Int) else default) else (if code < 15 then (if code == 14 then (-5212 : Int) else default) else (if code == 15 then (-288 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (-5212 : Int) else default) else (if code < 27 then (if code == 17 then (5212 : Int) else default) else (if code == 27 then (-8298 : Int) else default))) else (if code < 33 then (if code == 29 then (-1262 : Int) else default) else (if code < 35 then (if code == 33 then (-1262 : Int) else default) else (if code == 35 then (4268 : Int) else default)))))

private def g0_14 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (1519 : Int) else default) else (if code == 1 then (5009 : Int) else default)) else (if code < 3 then (if code == 2 then (658 : Int) else default) else (if code < 4 then (if code == 3 then (-8047 : Int) else default) else (if code == 4 then (288 : Int) else default)))) else (if code < 8 then (if code < 6 then (if code == 5 then (3436 : Int) else default) else (if code < 7 then (if code == 6 then (-5870 : Int) else default) else (if code == 7 then (6700 : Int) else default))) else (if code < 9 then (if code == 8 then (-3693 : Int) else default) else (if code < 10 then (if code == 9 then (3405 : Int) else default) else (if code == 10 then (-2719 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (144 : Int) else default) else (if code == 12 then (545 : Int) else default)) else (if code < 14 then (if code == 13 then (-5212 : Int) else default) else (if code < 15 then (if code == 14 then (7903 : Int) else default) else (if code == 15 then (144 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (-5153 : Int) else default) else (if code < 27 then (if code == 17 then (-1375 : Int) else default) else (if code == 27 then (3693 : Int) else default))) else (if code < 33 then (if code == 29 then (-6271 : Int) else default) else (if code < 35 then (if code == 33 then (3521 : Int) else default) else (if code == 35 then (-3117 : Int) else default)))))

private def g0_15 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (288 : Int) else default) else (if code == 1 then (-288 : Int) else default)) else (if code < 3 then (if code == 2 then (-144 : Int) else default) else (if code < 4 then (if code == 3 then (-288 : Int) else default) else (if code == 4 then (288 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (144 : Int) else default) else (if code == 6 then (-144 : Int) else default)) else (if code < 9 then (if code == 7 then (144 : Int) else default) else (if code < 10 then (if code == 9 then (-288 : Int) else default) else (if code == 10 then (144 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (144 : Int) else default) else (if code == 12 then (144 : Int) else default)) else (if code < 14 then (if code == 13 then (-288 : Int) else default) else (if code < 15 then (if code == 14 then (144 : Int) else default) else (if code == 15 then (144 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (144 : Int) else default) else (if code == 17 then (-144 : Int) else default)) else (if code < 33 then (if code == 29 then (-144 : Int) else default) else (if code < 35 then (if code == 33 then (-144 : Int) else default) else (if code == 35 then (576 : Int) else default)))))

private def g0_16 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (1519 : Int) else default) else (if code == 1 then (-8047 : Int) else default)) else (if code < 3 then (if code == 2 then (-5870 : Int) else default) else (if code < 4 then (if code == 3 then (5009 : Int) else default) else (if code == 4 then (288 : Int) else default)))) else (if code < 8 then (if code < 6 then (if code == 5 then (6700 : Int) else default) else (if code < 7 then (if code == 6 then (658 : Int) else default) else (if code == 7 then (3436 : Int) else default))) else (if code < 9 then (if code == 8 then (-3693 : Int) else default) else (if code < 10 then (if code == 9 then (3405 : Int) else default) else (if code == 10 then (545 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (144 : Int) else default) else (if code == 12 then (-2719 : Int) else default)) else (if code < 14 then (if code == 13 then (-5212 : Int) else default) else (if code < 15 then (if code == 14 then (-5153 : Int) else default) else (if code == 15 then (144 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (7903 : Int) else default) else (if code < 27 then (if code == 17 then (-1375 : Int) else default) else (if code == 27 then (3693 : Int) else default))) else (if code < 33 then (if code == 29 then (3521 : Int) else default) else (if code < 35 then (if code == 33 then (-6271 : Int) else default) else (if code == 35 then (-3117 : Int) else default)))))

private def g0_17 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-1519 : Int) else default) else (if code == 1 then (1519 : Int) else default)) else (if code < 3 then (if code == 2 then (2606 : Int) else default) else (if code < 4 then (if code == 3 then (1519 : Int) else default) else (if code == 4 then (-288 : Int) else default)))) else (if code < 8 then (if code < 6 then (if code == 5 then (-5068 : Int) else default) else (if code < 7 then (if code == 6 then (2606 : Int) else default) else (if code == 7 then (-5068 : Int) else default))) else (if code < 9 then (if code == 8 then (3693 : Int) else default) else (if code < 10 then (if code == 9 then (-3405 : Int) else default) else (if code == 10 then (1087 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (-144 : Int) else default) else (if code == 12 then (1087 : Int) else default)) else (if code < 14 then (if code == 13 then (5212 : Int) else default) else (if code < 15 then (if code == 14 then (-1375 : Int) else default) else (if code == 15 then (-144 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (-1375 : Int) else default) else (if code < 27 then (if code == 17 then (1375 : Int) else default) else (if code == 27 then (-3693 : Int) else default))) else (if code < 33 then (if code == 29 then (1375 : Int) else default) else (if code < 35 then (if code == 33 then (1375 : Int) else default) else (if code == 35 then (3117 : Int) else default)))))

private def g0_27 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-6018 : Int) else default) else (if code == 1 then (2781 : Int) else default)) else (if code < 3 then (if code == 2 then (-912 : Int) else default) else (if code == 3 then (2781 : Int) else default))) else (if code < 7 then (if code < 6 then (if code == 5 then (1824 : Int) else default) else (if code == 6 then (-912 : Int) else default)) else (if code < 8 then (if code == 7 then (1824 : Int) else default) else (if code < 9 then (if code == 8 then (-11079 : Int) else default) else (if code == 9 then (11079 : Int) else default))))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-6930 : Int) else default) else (if code == 12 then (-6930 : Int) else default)) else (if code < 14 then (if code == 13 then (-8298 : Int) else default) else (if code < 16 then (if code == 14 then (3693 : Int) else default) else (if code == 16 then (3693 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (-3693 : Int) else default) else (if code == 27 then (14316 : Int) else default)) else (if code < 33 then (if code == 29 then (-6930 : Int) else default) else (if code < 35 then (if code == 33 then (-6930 : Int) else default) else (if code == 35 then (-11079 : Int) else default)))))

private def g0_29 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (8192 : Int) else default) else (if code == 1 then (-9851 : Int) else default)) else (if code < 3 then (if code == 2 then (-6316 : Int) else default) else (if code < 4 then (if code == 3 then (-59 : Int) else default) else (if code == 4 then (-288 : Int) else default)))) else (if code < 8 then (if code < 6 then (if code == 5 then (9104 : Int) else default) else (if code < 7 then (if code == 6 then (-1420 : Int) else default) else (if code == 7 then (6656 : Int) else default))) else (if code < 9 then (if code == 8 then (3693 : Int) else default) else (if code < 10 then (if code == 9 then (-3405 : Int) else default) else (if code == 10 then (5548 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (-144 : Int) else default) else (if code == 12 then (3100 : Int) else default)) else (if code < 14 then (if code == 13 then (-1262 : Int) else default) else (if code < 15 then (if code == 14 then (-6271 : Int) else default) else (if code == 15 then (-144 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (3521 : Int) else default) else (if code < 27 then (if code == 17 then (1375 : Int) else default) else (if code == 27 then (-6930 : Int) else default))) else (if code < 33 then (if code == 29 then (8284 : Int) else default) else (if code < 35 then (if code == 33 then (940 : Int) else default) else (if code == 35 then (3117 : Int) else default)))))

private def g0_33 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (8192 : Int) else default) else (if code == 1 then (-59 : Int) else default)) else (if code < 3 then (if code == 2 then (-1420 : Int) else default) else (if code < 4 then (if code == 3 then (-9851 : Int) else default) else (if code == 4 then (-288 : Int) else default)))) else (if code < 8 then (if code < 6 then (if code == 5 then (6656 : Int) else default) else (if code < 7 then (if code == 6 then (-6316 : Int) else default) else (if code == 7 then (9104 : Int) else default))) else (if code < 9 then (if code == 8 then (3693 : Int) else default) else (if code < 10 then (if code == 9 then (-3405 : Int) else default) else (if code == 10 then (3100 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (-144 : Int) else default) else (if code == 12 then (5548 : Int) else default)) else (if code < 14 then (if code == 13 then (-1262 : Int) else default) else (if code < 15 then (if code == 14 then (3521 : Int) else default) else (if code == 15 then (-144 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (-6271 : Int) else default) else (if code < 27 then (if code == 17 then (1375 : Int) else default) else (if code == 27 then (-6930 : Int) else default))) else (if code < 33 then (if code == 29 then (940 : Int) else default) else (if code < 35 then (if code == 33 then (8284 : Int) else default) else (if code == 35 then (3117 : Int) else default)))))

private def g0_35 (code : Nat) : Int :=
  if code < 11 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-2541 : Int) else default) else (if code == 1 then (-2135 : Int) else default)) else (if code < 3 then (if code == 2 then (2134 : Int) else default) else (if code < 4 then (if code == 3 then (-2135 : Int) else default) else (if code == 4 then (1152 : Int) else default)))) else (if code < 8 then (if code < 6 then (if code == 5 then (4508 : Int) else default) else (if code < 7 then (if code == 6 then (2134 : Int) else default) else (if code == 7 then (4508 : Int) else default))) else (if code < 9 then (if code == 8 then (-2949 : Int) else default) else (if code < 10 then (if code == 9 then (-2879 : Int) else default) else (if code == 10 then (4269 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 11 then (576 : Int) else default) else (if code == 12 then (4269 : Int) else default)) else (if code < 14 then (if code == 13 then (4268 : Int) else default) else (if code < 15 then (if code == 14 then (-3117 : Int) else default) else (if code == 15 then (576 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code == 16 then (-3117 : Int) else default) else (if code < 27 then (if code == 17 then (3117 : Int) else default) else (if code == 27 then (-11079 : Int) else default))) else (if code < 33 then (if code == 29 then (3117 : Int) else default) else (if code < 35 then (if code == 33 then (3117 : Int) else default) else (if code == 35 then (22735 : Int) else default)))))

private def pair0 (x y : Nat) : Int := match x with
  | 0 => g0_0 y
  | 1 => g0_1 y
  | 2 => g0_2 y
  | 3 => g0_3 y
  | 4 => g0_4 y
  | 5 => g0_5 y
  | 6 => g0_6 y
  | 7 => g0_7 y
  | 8 => g0_8 y
  | 9 => g0_9 y
  | 10 => g0_10 y
  | 11 => g0_11 y
  | 12 => g0_12 y
  | 13 => g0_13 y
  | 14 => g0_14 y
  | 15 => g0_15 y
  | 16 => g0_16 y
  | 17 => g0_17 y
  | 27 => g0_27 y
  | 29 => g0_29 y
  | 33 => g0_33 y
  | 35 => g0_35 y
  | _ => 0

private def g1_0 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (190 : Int) else default) else (if code == 1 then (760 : Int) else default)) else (if code < 3 then (if code == 2 then (-380 : Int) else default) else (if code == 3 then (-190 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (190 : Int) else default) else (if code == 6 then (-570 : Int) else default)) else (if code < 9 then (if code == 8 then (190 : Int) else default) else (if code == 9 then (190 : Int) else default)))) else (if code < 15 then (if code < 13 then (if code < 12 then (if code == 10 then (-190 : Int) else default) else (if code == 12 then (380 : Int) else default)) else (if code < 14 then (if code == 13 then (-380 : Int) else default) else (if code == 14 then (190 : Int) else default))) else (if code < 27 then (if code < 17 then (if code == 15 then (-190 : Int) else default) else (if code == 17 then (190 : Int) else default)) else (if code < 33 then (if code == 27 then (380 : Int) else default) else (if code < 35 then (if code == 33 then (190 : Int) else default) else (if code == 35 then (-190 : Int) else default)))))

private def g1_1 (code : Nat) : Int :=
  if code < 10 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (760 : Int) else default) else (if code == 1 then (7278 : Int) else default)) else (if code < 3 then (if code == 2 then (-2734 : Int) else default) else (if code == 3 then (172 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (-1306 : Int) else default) else (if code == 5 then (3486 : Int) else default)) else (if code < 8 then (if code == 6 then (-7618 : Int) else default) else (if code < 9 then (if code == 8 then (2272 : Int) else default) else (if code == 9 then (3318 : Int) else default))))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-1264 : Int) else default) else (if code == 12 then (1726 : Int) else default)) else (if code < 14 then (if code == 13 then (-2528 : Int) else default) else (if code < 15 then (if code == 14 then (2104 : Int) else default) else (if code == 15 then (-592 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (760 : Int) else default) else (if code == 27 then (2268 : Int) else default)) else (if code < 33 then (if code == 29 then (2802 : Int) else default) else (if code < 35 then (if code == 33 then (-248 : Int) else default) else (if code == 35 then (-1882 : Int) else default)))))

private def g1_2 (code : Nat) : Int :=
  if code < 10 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (-380 : Int) else default) else (if code == 1 then (-2734 : Int) else default)) else (if code < 3 then (if code == 2 then (1338 : Int) else default) else (if code == 3 then (-328 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (448 : Int) else default) else (if code == 5 then (-1276 : Int) else default)) else (if code < 8 then (if code == 6 then (2932 : Int) else default) else (if code < 9 then (if code == 8 then (-698 : Int) else default) else (if code == 9 then (-1406 : Int) else default))))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-10 : Int) else default) else (if code == 12 then (-630 : Int) else default)) else (if code < 14 then (if code == 13 then (1468 : Int) else default) else (if code < 15 then (if code == 14 then (-828 : Int) else default) else (if code == 15 then (510 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (-380 : Int) else default) else (if code == 27 then (-1728 : Int) else default)) else (if code < 33 then (if code == 29 then (-896 : Int) else default) else (if code < 35 then (if code == 33 then (328 : Int) else default) else (if code == 35 then (1088 : Int) else default)))))

private def g1_3 (code : Nat) : Int :=
  if code < 10 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (-190 : Int) else default) else (if code == 1 then (172 : Int) else default)) else (if code < 3 then (if code == 2 then (-328 : Int) else default) else (if code == 3 then (1462 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (-524 : Int) else default) else (if code == 5 then (630 : Int) else default)) else (if code < 8 then (if code == 6 then (-1298 : Int) else default) else (if code < 9 then (if code == 8 then (-78 : Int) else default) else (if code == 9 then (966 : Int) else default))))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (1198 : Int) else default) else (if code == 12 then (-792 : Int) else default)) else (if code < 14 then (if code == 13 then (-740 : Int) else default) else (if code < 15 then (if code == 14 then (258 : Int) else default) else (if code == 15 then (-146 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (-190 : Int) else default) else (if code == 27 then (1260 : Int) else default)) else (if code < 33 then (if code == 29 then (668 : Int) else default) else (if code < 35 then (if code == 33 then (-1310 : Int) else default) else (if code == 35 then (-702 : Int) else default)))))

private def g1_4 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-1306 : Int) else default) else (if code == 2 then (448 : Int) else default)) else (if code < 4 then (if code == 3 then (-524 : Int) else default) else (if code == 4 then (467 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-877 : Int) else default) else (if code == 6 then (1811 : Int) else default)) else (if code < 9 then (if code == 8 then (-429 : Int) else default) else (if code == 9 then (-896 : Int) else default)))) else (if code < 15 then (if code < 13 then (if code < 12 then (if code == 10 then (-57 : Int) else default) else (if code == 12 then (38 : Int) else default)) else (if code < 14 then (if code == 13 then (486 : Int) else default) else (if code == 14 then (-448 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 15 then (19 : Int) else default) else (if code == 27 then (-486 : Int) else default)) else (if code < 33 then (if code == 29 then (-839 : Int) else default) else (if code < 35 then (if code == 33 then (486 : Int) else default) else (if code == 35 then (429 : Int) else default)))))

private def g1_5 (code : Nat) : Int :=
  if code < 10 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (190 : Int) else default) else (if code == 1 then (3486 : Int) else default)) else (if code < 3 then (if code == 2 then (-1276 : Int) else default) else (if code == 3 then (630 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (-877 : Int) else default) else (if code == 5 then (2001 : Int) else default)) else (if code < 8 then (if code == 6 then (-4135 : Int) else default) else (if code < 9 then (if code == 8 then (1105 : Int) else default) else (if code == 9 then (1982 : Int) else default))))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-247 : Int) else default) else (if code == 12 then (418 : Int) else default)) else (if code < 14 then (if code == 13 then (-1238 : Int) else default) else (if code < 15 then (if code == 14 then (1086 : Int) else default) else (if code == 15 then (-171 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (190 : Int) else default) else (if code == 27 then (1238 : Int) else default)) else (if code < 33 then (if code == 29 then (1849 : Int) else default) else (if code < 35 then (if code == 33 then (-668 : Int) else default) else (if code == 35 then (-1105 : Int) else default)))))

private def g1_6 (code : Nat) : Int :=
  if code < 10 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (-570 : Int) else default) else (if code == 1 then (-7618 : Int) else default)) else (if code < 3 then (if code == 2 then (2932 : Int) else default) else (if code == 3 then (-1298 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (1811 : Int) else default) else (if code == 5 then (-4135 : Int) else default)) else (if code < 8 then (if code == 6 then (8897 : Int) else default) else (if code < 9 then (if code == 8 then (-2343 : Int) else default) else (if code == 9 then (-4154 : Int) else default))))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (513 : Int) else default) else (if code == 12 then (-1102 : Int) else default)) else (if code < 14 then (if code == 13 then (2970 : Int) else default) else (if code < 15 then (if code == 14 then (-2362 : Int) else default) else (if code == 15 then (589 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (-570 : Int) else default) else (if code == 27 then (-2970 : Int) else default)) else (if code < 33 then (if code == 29 then (-3527 : Int) else default) else (if code < 35 then (if code == 33 then (1260 : Int) else default) else (if code == 35 then (2343 : Int) else default)))))

private def g1_8 (code : Nat) : Int :=
  if code < 10 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (190 : Int) else default) else (if code == 1 then (2272 : Int) else default)) else (if code < 3 then (if code == 2 then (-698 : Int) else default) else (if code == 3 then (-78 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (-429 : Int) else default) else (if code == 5 then (1105 : Int) else default)) else (if code < 8 then (if code == 6 then (-2343 : Int) else default) else (if code < 9 then (if code == 8 then (787 : Int) else default) else (if code == 9 then (956 : Int) else default))))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-637 : Int) else default) else (if code == 12 then (548 : Int) else default)) else (if code < 14 then (if code == 13 then (-530 : Int) else default) else (if code < 15 then (if code == 14 then (638 : Int) else default) else (if code == 15 then (-41 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (190 : Int) else default) else (if code == 27 then (270 : Int) else default)) else (if code < 33 then (if code == 29 then (953 : Int) else default) else (if code < 35 then (if code == 33 then (40 : Int) else default) else (if code == 35 then (-397 : Int) else default)))))

private def g1_9 (code : Nat) : Int :=
  if code < 10 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (190 : Int) else default) else (if code == 1 then (3318 : Int) else default)) else (if code < 3 then (if code == 2 then (-1406 : Int) else default) else (if code == 3 then (966 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (-896 : Int) else default) else (if code == 5 then (1982 : Int) else default)) else (if code < 8 then (if code == 6 then (-4154 : Int) else default) else (if code < 9 then (if code == 8 then (956 : Int) else default) else (if code == 9 then (2112 : Int) else default))))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (200 : Int) else default) else (if code == 12 then (250 : Int) else default)) else (if code < 14 then (if code == 13 then (-1536 : Int) else default) else (if code < 15 then (if code == 14 then (1086 : Int) else default) else (if code == 15 then (-320 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (190 : Int) else default) else (if code == 27 then (1796 : Int) else default)) else (if code < 33 then (if code == 29 then (1792 : Int) else default) else (if code < 35 then (if code == 33 then (-966 : Int) else default) else (if code == 35 then (-1346 : Int) else default)))))

private def g1_10 (code : Nat) : Int :=
  if code < 10 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (-190 : Int) else default) else (if code == 1 then (-1264 : Int) else default)) else (if code < 3 then (if code == 2 then (-10 : Int) else default) else (if code == 3 then (1198 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (-57 : Int) else default) else (if code == 5 then (-247 : Int) else default)) else (if code < 8 then (if code == 6 then (513 : Int) else default) else (if code < 9 then (if code == 8 then (-637 : Int) else default) else (if code == 9 then (200 : Int) else default))))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (1531 : Int) else default) else (if code == 12 then (-884 : Int) else default)) else (if code < 14 then (if code == 13 then (-514 : Int) else default) else (if code < 15 then (if code == 14 then (-190 : Int) else default) else (if code == 15 then (-257 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (-190 : Int) else default) else (if code == 27 then (1294 : Int) else default)) else (if code < 33 then (if code == 29 then (-171 : Int) else default) else (if code < 35 then (if code == 33 then (-1084 : Int) else default) else (if code == 35 then (-533 : Int) else default)))))

private def g1_12 (code : Nat) : Int :=
  if code < 10 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (380 : Int) else default) else (if code == 1 then (1726 : Int) else default)) else (if code < 3 then (if code == 2 then (-630 : Int) else default) else (if code == 3 then (-792 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (38 : Int) else default) else (if code == 5 then (418 : Int) else default)) else (if code < 8 then (if code == 6 then (-1102 : Int) else default) else (if code < 9 then (if code == 8 then (548 : Int) else default) else (if code == 9 then (250 : Int) else default))))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-884 : Int) else default) else (if code == 12 then (966 : Int) else default)) else (if code < 14 then (if code == 13 then (-424 : Int) else default) else (if code < 15 then (if code == 14 then (380 : Int) else default) else (if code == 15 then (-212 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (380 : Int) else default) else (if code == 27 then (164 : Int) else default)) else (if code < 33 then (if code == 29 then (114 : Int) else default) else (if code < 35 then (if code == 33 then (716 : Int) else default) else (if code == 35 then (-158 : Int) else default)))))

private def g1_13 (code : Nat) : Int :=
  if code < 10 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (-380 : Int) else default) else (if code == 1 then (-2528 : Int) else default)) else (if code < 3 then (if code == 2 then (1468 : Int) else default) else (if code == 3 then (-740 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (486 : Int) else default) else (if code == 5 then (-1238 : Int) else default)) else (if code < 8 then (if code == 6 then (2970 : Int) else default) else (if code < 9 then (if code == 8 then (-530 : Int) else default) else (if code == 9 then (-1536 : Int) else default))))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-514 : Int) else default) else (if code == 12 then (-424 : Int) else default)) else (if code < 14 then (if code == 13 then (1804 : Int) else default) else (if code < 15 then (if code == 14 then (-828 : Int) else default) else (if code == 15 then (678 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (-380 : Int) else default) else (if code == 27 then (-2324 : Int) else default)) else (if code < 33 then (if code == 29 then (-782 : Int) else default) else (if code < 35 then (if code == 33 then (664 : Int) else default) else (if code == 35 then (1310 : Int) else default)))))

private def g1_14 (code : Nat) : Int :=
  if code < 10 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (190 : Int) else default) else (if code == 1 then (2104 : Int) else default)) else (if code < 3 then (if code == 2 then (-828 : Int) else default) else (if code == 3 then (258 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (-448 : Int) else default) else (if code == 5 then (1086 : Int) else default)) else (if code < 8 then (if code == 6 then (-2362 : Int) else default) else (if code < 9 then (if code == 8 then (638 : Int) else default) else (if code == 9 then (1086 : Int) else default))))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-190 : Int) else default) else (if code == 12 then (380 : Int) else default)) else (if code < 14 then (if code == 13 then (-828 : Int) else default) else (if code < 15 then (if code == 14 then (638 : Int) else default) else (if code == 15 then (-190 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (190 : Int) else default) else (if code == 27 then (828 : Int) else default)) else (if code < 33 then (if code == 29 then (896 : Int) else default) else (if code < 35 then (if code == 33 then (-258 : Int) else default) else (if code == 35 then (-638 : Int) else default)))))

private def g1_15 (code : Nat) : Int :=
  if code < 10 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (-190 : Int) else default) else (if code == 1 then (-592 : Int) else default)) else (if code < 3 then (if code == 2 then (510 : Int) else default) else (if code == 3 then (-146 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (19 : Int) else default) else (if code == 5 then (-171 : Int) else default)) else (if code < 8 then (if code == 6 then (589 : Int) else default) else (if code < 9 then (if code == 8 then (-41 : Int) else default) else (if code == 9 then (-320 : Int) else default))))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-257 : Int) else default) else (if code == 12 then (-212 : Int) else default)) else (if code < 14 then (if code == 13 then (678 : Int) else default) else (if code < 15 then (if code == 14 then (-190 : Int) else default) else (if code == 15 then (339 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (-190 : Int) else default) else (if code == 27 then (-938 : Int) else default)) else (if code < 33 then (if code == 29 then (57 : Int) else default) else (if code < 35 then (if code == 33 then (108 : Int) else default) else (if code == 35 then (431 : Int) else default)))))

private def g1_17 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (190 : Int) else default) else (if code == 1 then (760 : Int) else default)) else (if code < 3 then (if code == 2 then (-380 : Int) else default) else (if code == 3 then (-190 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (190 : Int) else default) else (if code == 6 then (-570 : Int) else default)) else (if code < 9 then (if code == 8 then (190 : Int) else default) else (if code == 9 then (190 : Int) else default)))) else (if code < 15 then (if code < 13 then (if code < 12 then (if code == 10 then (-190 : Int) else default) else (if code == 12 then (380 : Int) else default)) else (if code < 14 then (if code == 13 then (-380 : Int) else default) else (if code == 14 then (190 : Int) else default))) else (if code < 27 then (if code < 17 then (if code == 15 then (-190 : Int) else default) else (if code == 17 then (190 : Int) else default)) else (if code < 33 then (if code == 27 then (380 : Int) else default) else (if code < 35 then (if code == 33 then (190 : Int) else default) else (if code == 35 then (-190 : Int) else default)))))

private def g1_27 (code : Nat) : Int :=
  if code < 10 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (380 : Int) else default) else (if code == 1 then (2268 : Int) else default)) else (if code < 3 then (if code == 2 then (-1728 : Int) else default) else (if code == 3 then (1260 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (-486 : Int) else default) else (if code == 5 then (1238 : Int) else default)) else (if code < 8 then (if code == 6 then (-2970 : Int) else default) else (if code < 9 then (if code == 8 then (270 : Int) else default) else (if code == 9 then (1796 : Int) else default))))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (1294 : Int) else default) else (if code == 12 then (164 : Int) else default)) else (if code < 14 then (if code == 13 then (-2324 : Int) else default) else (if code < 15 then (if code == 14 then (828 : Int) else default) else (if code == 15 then (-938 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (380 : Int) else default) else (if code == 27 then (3364 : Int) else default)) else (if code < 33 then (if code == 29 then (782 : Int) else default) else (if code < 35 then (if code == 33 then (-1184 : Int) else default) else (if code == 35 then (-1830 : Int) else default)))))

private def g1_29 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (2802 : Int) else default) else (if code == 2 then (-896 : Int) else default)) else (if code < 4 then (if code == 3 then (668 : Int) else default) else (if code == 4 then (-839 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (1849 : Int) else default) else (if code == 6 then (-3527 : Int) else default)) else (if code < 9 then (if code == 8 then (953 : Int) else default) else (if code == 9 then (1792 : Int) else default)))) else (if code < 15 then (if code < 13 then (if code < 12 then (if code == 10 then (-171 : Int) else default) else (if code == 12 then (114 : Int) else default)) else (if code < 14 then (if code == 13 then (-782 : Int) else default) else (if code == 14 then (896 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 15 then (57 : Int) else default) else (if code == 27 then (782 : Int) else default)) else (if code < 33 then (if code == 29 then (1963 : Int) else default) else (if code < 35 then (if code == 33 then (-782 : Int) else default) else (if code == 35 then (-953 : Int) else default)))))

private def g1_33 (code : Nat) : Int :=
  if code < 10 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (190 : Int) else default) else (if code == 1 then (-248 : Int) else default)) else (if code < 3 then (if code == 2 then (328 : Int) else default) else (if code == 3 then (-1310 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (486 : Int) else default) else (if code == 5 then (-668 : Int) else default)) else (if code < 8 then (if code == 6 then (1260 : Int) else default) else (if code < 9 then (if code == 8 then (40 : Int) else default) else (if code == 9 then (-966 : Int) else default))))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-1084 : Int) else default) else (if code == 12 then (716 : Int) else default)) else (if code < 14 then (if code == 13 then (664 : Int) else default) else (if code < 15 then (if code == 14 then (-258 : Int) else default) else (if code == 15 then (108 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (190 : Int) else default) else (if code == 27 then (-1184 : Int) else default)) else (if code < 33 then (if code == 29 then (-782 : Int) else default) else (if code < 35 then (if code == 33 then (1234 : Int) else default) else (if code == 35 then (740 : Int) else default)))))

private def g1_35 (code : Nat) : Int :=
  if code < 10 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (-190 : Int) else default) else (if code == 1 then (-1882 : Int) else default)) else (if code < 3 then (if code == 2 then (1088 : Int) else default) else (if code == 3 then (-702 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (429 : Int) else default) else (if code == 5 then (-1105 : Int) else default)) else (if code < 8 then (if code == 6 then (2343 : Int) else default) else (if code < 9 then (if code == 8 then (-397 : Int) else default) else (if code == 9 then (-1346 : Int) else default))))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-533 : Int) else default) else (if code == 12 then (-158 : Int) else default)) else (if code < 14 then (if code == 13 then (1310 : Int) else default) else (if code < 15 then (if code == 14 then (-638 : Int) else default) else (if code == 15 then (431 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (-190 : Int) else default) else (if code == 27 then (-1830 : Int) else default)) else (if code < 33 then (if code == 29 then (-953 : Int) else default) else (if code < 35 then (if code == 33 then (740 : Int) else default) else (if code == 35 then (1177 : Int) else default)))))

private def pair1 (x y : Nat) : Int := match x with
  | 0 => g1_0 y
  | 1 => g1_1 y
  | 2 => g1_2 y
  | 3 => g1_3 y
  | 4 => g1_4 y
  | 5 => g1_5 y
  | 6 => g1_6 y
  | 8 => g1_8 y
  | 9 => g1_9 y
  | 10 => g1_10 y
  | 12 => g1_12 y
  | 13 => g1_13 y
  | 14 => g1_14 y
  | 15 => g1_15 y
  | 17 => g1_17 y
  | 27 => g1_27 y
  | 29 => g1_29 y
  | 33 => g1_33 y
  | 35 => g1_35 y
  | _ => 0

private def g3_0 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (6861 : Int) else default) else (if code == 2 then (10623 : Int) else default)) else (if code < 5 then (if code == 3 then (-4611 : Int) else default) else (if code == 5 then (-13998 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 6 then (-4611 : Int) else default) else (if code == 9 then (-6198 : Int) else default)) else (if code < 11 then (if code == 10 then (-2637 : Int) else default) else (if code == 11 then (-5736 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 14 then (if code == 12 then (-2913 : Int) else default) else (if code == 14 then (17760 : Int) else default)) else (if code < 28 then (if code == 27 then (-6675 : Int) else default) else (if code == 28 then (-25194 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (-4500 : Int) else default) else (if code == 33 then (-2361 : Int) else default)) else (if code < 35 then (if code == 34 then (23220 : Int) else default) else (if code == 35 then (1125 : Int) else default))))

private def g3_2 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (10623 : Int) else default) else (if code == 2 then (23487 : Int) else default)) else (if code < 5 then (if code == 3 then (-11653 : Int) else default) else (if code == 5 then (-24517 : Int) else default))) else (if code < 9 then (if code < 8 then (if code == 6 then (-11653 : Int) else default) else (if code == 8 then (1030 : Int) else default)) else (if code < 10 then (if code == 9 then (-2728 : Int) else default) else (if code < 11 then (if code == 10 then (-10804 : Int) else default) else (if code == 11 then (-13713 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-12015 : Int) else default) else (if code == 13 then (-1030 : Int) else default)) else (if code < 16 then (if code == 14 then (36351 : Int) else default) else (if code == 16 then (1030 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-13549 : Int) else default) else (if code == 28 then (-50732 : Int) else default)) else (if code < 33 then (if code == 29 then (-2060 : Int) else default) else (if code < 34 then (if code == 33 then (-13713 : Int) else default) else (if code == 34 then (46793 : Int) else default)))))

private def g3_3 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-4611 : Int) else default) else (if code == 2 then (-11653 : Int) else default)) else (if code < 5 then (if code == 3 then (7376 : Int) else default) else (if code == 5 then (8278 : Int) else default))) else (if code < 9 then (if code < 8 then (if code == 6 then (6861 : Int) else default) else (if code == 8 then (-515 : Int) else default)) else (if code < 10 then (if code == 9 then (-1257 : Int) else default) else (if code < 11 then (if code == 10 then (6622 : Int) else default) else (if code == 11 then (6251 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (5678 : Int) else default) else (if code == 13 then (515 : Int) else default)) else (if code < 16 then (if code == 14 then (-14805 : Int) else default) else (if code < 27 then (if code == 16 then (-515 : Int) else default) else (if code == 27 then (9630 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (22754 : Int) else default) else (if code == 29 then (-3985 : Int) else default)) else (if code < 34 then (if code == 33 then (9626 : Int) else default) else (if code < 35 then (if code == 34 then (-22000 : Int) else default) else (if code == 35 then (1125 : Int) else default)))))

private def g3_5 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-13998 : Int) else default) else (if code == 2 then (-24517 : Int) else default)) else (if code < 5 then (if code == 3 then (8278 : Int) else default) else (if code == 5 then (36702 : Int) else default))) else (if code < 9 then (if code < 8 then (if code == 6 then (9308 : Int) else default) else (if code == 8 then (-1030 : Int) else default)) else (if code < 10 then (if code == 9 then (14168 : Int) else default) else (if code < 11 then (if code == 10 then (6114 : Int) else default) else (if code == 11 then (15773 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (10700 : Int) else default) else (if code == 13 then (1030 : Int) else default)) else (if code < 16 then (if code == 14 then (-46191 : Int) else default) else (if code < 27 then (if code == 16 then (-1030 : Int) else default) else (if code == 27 then (4739 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (61602 : Int) else default) else (if code == 29 then (16590 : Int) else default)) else (if code < 34 then (if code == 33 then (5648 : Int) else default) else (if code < 35 then (if code == 34 then (-53258 : Int) else default) else (if code == 35 then (-3375 : Int) else default)))))

private def g3_6 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-4611 : Int) else default) else (if code == 2 then (-11653 : Int) else default)) else (if code < 5 then (if code == 3 then (6861 : Int) else default) else (if code == 5 then (9308 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 6 then (7891 : Int) else default) else (if code == 9 then (-4862 : Int) else default)) else (if code < 11 then (if code == 10 then (9197 : Int) else default) else (if code == 11 then (7796 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 14 then (if code == 12 then (7223 : Int) else default) else (if code == 14 then (-16350 : Int) else default)) else (if code < 28 then (if code == 27 then (9115 : Int) else default) else (if code == 28 then (24814 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (-3470 : Int) else default) else (if code == 33 then (11171 : Int) else default)) else (if code < 35 then (if code == 34 then (-24060 : Int) else default) else (if code == 35 then (1125 : Int) else default))))

private def g3_8 (code : Nat) : Int :=
  if code < 13 then (if code < 9 then (if code < 5 then (if code < 3 then (if code == 2 then (1030 : Int) else default) else (if code == 3 then (-515 : Int) else default)) else (if code < 8 then (if code == 5 then (-1030 : Int) else default) else (if code == 8 then (515 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-1545 : Int) else default) else (if code == 10 then (515 : Int) else default)) else (if code < 12 then (if code == 11 then (-515 : Int) else default) else (if code == 12 then (-515 : Int) else default)))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-515 : Int) else default) else (if code == 14 then (1545 : Int) else default)) else (if code < 27 then (if code == 16 then (515 : Int) else default) else (if code == 27 then (1545 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-2060 : Int) else default) else (if code == 29 then (-515 : Int) else default)) else (if code < 34 then (if code == 33 then (-515 : Int) else default) else (if code == 34 then (1030 : Int) else default))))

private def g3_9 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-6198 : Int) else default) else (if code == 2 then (-2728 : Int) else default)) else (if code < 5 then (if code == 3 then (-1257 : Int) else default) else (if code == 5 then (14168 : Int) else default))) else (if code < 9 then (if code < 8 then (if code == 6 then (-4862 : Int) else default) else (if code == 8 then (-1545 : Int) else default)) else (if code < 10 then (if code == 9 then (30151 : Int) else default) else (if code < 11 then (if code == 10 then (-14665 : Int) else default) else (if code == 11 then (-877 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-8773 : Int) else default) else (if code == 13 then (1545 : Int) else default)) else (if code < 16 then (if code == 14 then (-9153 : Int) else default) else (if code < 27 then (if code == 16 then (-1545 : Int) else default) else (if code == 27 then (-11213 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (13732 : Int) else default) else (if code == 29 then (17485 : Int) else default)) else (if code < 34 then (if code == 33 then (-14377 : Int) else default) else (if code < 35 then (if code == 34 then (-6504 : Int) else default) else (if code == 35 then (-4500 : Int) else default)))))

private def g3_10 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-2637 : Int) else default) else (if code == 2 then (-10804 : Int) else default)) else (if code < 5 then (if code == 3 then (6622 : Int) else default) else (if code == 5 then (6114 : Int) else default))) else (if code < 9 then (if code < 8 then (if code == 6 then (9197 : Int) else default) else (if code == 8 then (515 : Int) else default)) else (if code < 10 then (if code == 9 then (-14665 : Int) else default) else (if code < 11 then (if code == 10 then (14022 : Int) else default) else (if code == 11 then (8492 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (10742 : Int) else default) else (if code == 13 then (-515 : Int) else default)) else (if code < 16 then (if code == 14 then (-14796 : Int) else default) else (if code < 27 then (if code == 16 then (515 : Int) else default) else (if code == 27 then (11699 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (21228 : Int) else default) else (if code == 29 then (-7455 : Int) else default)) else (if code < 34 then (if code == 33 then (15242 : Int) else default) else (if code < 35 then (if code == 34 then (-22448 : Int) else default) else (if code == 35 then (2250 : Int) else default)))))

private def g3_11 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-5736 : Int) else default) else (if code == 2 then (-13713 : Int) else default)) else (if code < 5 then (if code == 3 then (6251 : Int) else default) else (if code == 5 then (15773 : Int) else default))) else (if code < 9 then (if code < 8 then (if code == 6 then (7796 : Int) else default) else (if code == 8 then (-515 : Int) else default)) else (if code < 10 then (if code == 9 then (-877 : Int) else default) else (if code < 11 then (if code == 10 then (8492 : Int) else default) else (if code == 11 then (10371 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (8673 : Int) else default) else (if code == 13 then (515 : Int) else default)) else (if code < 16 then (if code == 14 then (-23235 : Int) else default) else (if code == 16 then (-515 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (3260 : Int) else default) else (if code == 28 then (33244 : Int) else default)) else (if code < 33 then (if code == 29 then (2575 : Int) else default) else (if code < 34 then (if code == 33 then (10371 : Int) else default) else (if code == 34 then (-29305 : Int) else default)))))

private def g3_12 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-2913 : Int) else default) else (if code == 2 then (-12015 : Int) else default)) else (if code < 5 then (if code == 3 then (5678 : Int) else default) else (if code == 5 then (10700 : Int) else default))) else (if code < 9 then (if code < 8 then (if code == 6 then (7223 : Int) else default) else (if code == 8 then (-515 : Int) else default)) else (if code < 10 then (if code == 9 then (-8773 : Int) else default) else (if code < 11 then (if code == 10 then (10742 : Int) else default) else (if code == 11 then (8673 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (11496 : Int) else default) else (if code == 13 then (515 : Int) else default)) else (if code < 16 then (if code == 14 then (-19287 : Int) else default) else (if code < 27 then (if code == 16 then (-515 : Int) else default) else (if code == 27 then (7208 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (24202 : Int) else default) else (if code == 29 then (-1925 : Int) else default)) else (if code < 34 then (if code == 33 then (12048 : Int) else default) else (if code < 35 then (if code == 34 then (-23086 : Int) else default) else (if code == 35 then (1125 : Int) else default)))))

private def g3_13 (code : Nat) : Int :=
  if code < 13 then (if code < 9 then (if code < 5 then (if code < 3 then (if code == 2 then (-1030 : Int) else default) else (if code == 3 then (515 : Int) else default)) else (if code < 8 then (if code == 5 then (1030 : Int) else default) else (if code == 8 then (-515 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (1545 : Int) else default) else (if code == 10 then (-515 : Int) else default)) else (if code < 12 then (if code == 11 then (515 : Int) else default) else (if code == 12 then (515 : Int) else default)))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (515 : Int) else default) else (if code == 14 then (-1545 : Int) else default)) else (if code < 27 then (if code == 16 then (-515 : Int) else default) else (if code == 27 then (-1545 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (2060 : Int) else default) else (if code == 29 then (515 : Int) else default)) else (if code < 34 then (if code == 33 then (515 : Int) else default) else (if code == 34 then (-1030 : Int) else default))))

private def g3_14 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (17760 : Int) else default) else (if code == 2 then (36351 : Int) else default)) else (if code < 5 then (if code == 3 then (-14805 : Int) else default) else (if code == 5 then (-46191 : Int) else default))) else (if code < 9 then (if code < 8 then (if code == 6 then (-16350 : Int) else default) else (if code == 8 then (1545 : Int) else default)) else (if code < 10 then (if code == 9 then (-9153 : Int) else default) else (if code < 11 then (if code == 10 then (-14796 : Int) else default) else (if code == 11 then (-23235 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-19287 : Int) else default) else (if code == 13 then (-1545 : Int) else default)) else (if code < 16 then (if code == 14 then (63237 : Int) else default) else (if code < 27 then (if code == 16 then (1545 : Int) else default) else (if code == 27 then (-13158 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-85080 : Int) else default) else (if code == 29 then (-13635 : Int) else default)) else (if code < 34 then (if code == 33 then (-16485 : Int) else default) else (if code < 35 then (if code == 34 then (75801 : Int) else default) else (if code == 35 then (2250 : Int) else default)))))

private def g3_16 (code : Nat) : Int :=
  if code < 13 then (if code < 9 then (if code < 5 then (if code < 3 then (if code == 2 then (1030 : Int) else default) else (if code == 3 then (-515 : Int) else default)) else (if code < 8 then (if code == 5 then (-1030 : Int) else default) else (if code == 8 then (515 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-1545 : Int) else default) else (if code == 10 then (515 : Int) else default)) else (if code < 12 then (if code == 11 then (-515 : Int) else default) else (if code == 12 then (-515 : Int) else default)))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-515 : Int) else default) else (if code == 14 then (1545 : Int) else default)) else (if code < 27 then (if code == 16 then (515 : Int) else default) else (if code == 27 then (1545 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-2060 : Int) else default) else (if code == 29 then (-515 : Int) else default)) else (if code < 34 then (if code == 33 then (-515 : Int) else default) else (if code == 34 then (1030 : Int) else default))))

private def g3_27 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-6675 : Int) else default) else (if code == 2 then (-13549 : Int) else default)) else (if code < 5 then (if code == 3 then (9630 : Int) else default) else (if code == 5 then (4739 : Int) else default))) else (if code < 9 then (if code < 8 then (if code == 6 then (9115 : Int) else default) else (if code == 8 then (1545 : Int) else default)) else (if code < 10 then (if code == 9 then (-11213 : Int) else default) else (if code < 11 then (if code == 10 then (11699 : Int) else default) else (if code == 11 then (3260 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (7208 : Int) else default) else (if code == 13 then (-1545 : Int) else default)) else (if code < 16 then (if code == 14 then (-13158 : Int) else default) else (if code < 27 then (if code == 16 then (1545 : Int) else default) else (if code == 27 then (33652 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (16780 : Int) else default) else (if code == 29 then (-12605 : Int) else default)) else (if code < 34 then (if code == 33 then (10010 : Int) else default) else (if code < 35 then (if code == 34 then (-25029 : Int) else default) else (if code == 35 then (2250 : Int) else default)))))

private def g3_28 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-25194 : Int) else default) else (if code == 2 then (-50732 : Int) else default)) else (if code < 5 then (if code == 3 then (22754 : Int) else default) else (if code == 5 then (61602 : Int) else default))) else (if code < 9 then (if code < 8 then (if code == 6 then (24814 : Int) else default) else (if code == 8 then (-2060 : Int) else default)) else (if code < 10 then (if code == 9 then (13732 : Int) else default) else (if code < 11 then (if code == 10 then (21228 : Int) else default) else (if code == 11 then (33244 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (24202 : Int) else default) else (if code == 13 then (2060 : Int) else default)) else (if code < 16 then (if code == 14 then (-85080 : Int) else default) else (if code < 27 then (if code == 16 then (-2060 : Int) else default) else (if code == 27 then (16780 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (120996 : Int) else default) else (if code == 29 then (15180 : Int) else default)) else (if code < 34 then (if code == 33 then (26494 : Int) else default) else (if code < 35 then (if code == 34 then (-107110 : Int) else default) else (if code == 35 then (-2250 : Int) else default)))))

private def g3_29 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-4500 : Int) else default) else (if code == 2 then (-2060 : Int) else default)) else (if code < 5 then (if code == 3 then (-3985 : Int) else default) else (if code == 5 then (16590 : Int) else default))) else (if code < 9 then (if code < 8 then (if code == 6 then (-3470 : Int) else default) else (if code == 8 then (-515 : Int) else default)) else (if code < 10 then (if code == 9 then (17485 : Int) else default) else (if code < 11 then (if code == 10 then (-7455 : Int) else default) else (if code == 11 then (2575 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-1925 : Int) else default) else (if code == 13 then (515 : Int) else default)) else (if code < 16 then (if code == 14 then (-13635 : Int) else default) else (if code < 27 then (if code == 16 then (-515 : Int) else default) else (if code == 27 then (-12605 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (15180 : Int) else default) else (if code == 29 then (19545 : Int) else default)) else (if code < 34 then (if code == 33 then (-10925 : Int) else default) else (if code < 35 then (if code == 34 then (-8620 : Int) else default) else (if code == 35 then (-4500 : Int) else default)))))

private def g3_33 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-2361 : Int) else default) else (if code == 2 then (-13713 : Int) else default)) else (if code < 5 then (if code == 3 then (9626 : Int) else default) else (if code == 5 then (5648 : Int) else default))) else (if code < 9 then (if code < 8 then (if code == 6 then (11171 : Int) else default) else (if code == 8 then (-515 : Int) else default)) else (if code < 10 then (if code == 9 then (-14377 : Int) else default) else (if code < 11 then (if code == 10 then (15242 : Int) else default) else (if code == 11 then (10371 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (12048 : Int) else default) else (if code == 13 then (515 : Int) else default)) else (if code < 16 then (if code == 14 then (-16485 : Int) else default) else (if code < 27 then (if code == 16 then (-515 : Int) else default) else (if code == 27 then (10010 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (26494 : Int) else default) else (if code == 29 then (-10925 : Int) else default)) else (if code < 34 then (if code == 33 then (20496 : Int) else default) else (if code < 35 then (if code == 34 then (-25930 : Int) else default) else (if code == 35 then (3375 : Int) else default)))))

private def g3_34 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (23220 : Int) else default) else (if code == 2 then (46793 : Int) else default)) else (if code < 5 then (if code == 3 then (-22000 : Int) else default) else (if code == 5 then (-53258 : Int) else default))) else (if code < 9 then (if code < 8 then (if code == 6 then (-24060 : Int) else default) else (if code == 8 then (1030 : Int) else default)) else (if code < 10 then (if code == 9 then (-6504 : Int) else default) else (if code < 11 then (if code == 10 then (-22448 : Int) else default) else (if code == 11 then (-29305 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-23086 : Int) else default) else (if code == 13 then (-1030 : Int) else default)) else (if code < 16 then (if code == 14 then (75801 : Int) else default) else (if code < 27 then (if code == 16 then (1030 : Int) else default) else (if code == 27 then (-25029 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-107110 : Int) else default) else (if code == 29 then (-8620 : Int) else default)) else (if code < 34 then (if code == 33 then (-25930 : Int) else default) else (if code < 35 then (if code == 34 then (98288 : Int) else default) else (if code == 35 then (1125 : Int) else default)))))

private def g3_35 (code : Nat) : Int :=
  if code < 14 then (if code < 6 then (if code < 3 then (if code == 0 then (1125 : Int) else default) else (if code < 5 then (if code == 3 then (1125 : Int) else default) else (if code == 5 then (-3375 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 6 then (1125 : Int) else default) else (if code == 9 then (-4500 : Int) else default)) else (if code < 12 then (if code == 10 then (2250 : Int) else default) else (if code == 12 then (1125 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 14 then (2250 : Int) else default) else (if code < 28 then (if code == 27 then (2250 : Int) else default) else (if code == 28 then (-2250 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (-4500 : Int) else default) else (if code == 33 then (3375 : Int) else default)) else (if code < 35 then (if code == 34 then (1125 : Int) else default) else (if code == 35 then (1125 : Int) else default))))

private def pair3 (x y : Nat) : Int := match x with
  | 0 => g3_0 y
  | 2 => g3_2 y
  | 3 => g3_3 y
  | 5 => g3_5 y
  | 6 => g3_6 y
  | 8 => g3_8 y
  | 9 => g3_9 y
  | 10 => g3_10 y
  | 11 => g3_11 y
  | 12 => g3_12 y
  | 13 => g3_13 y
  | 14 => g3_14 y
  | 16 => g3_16 y
  | 27 => g3_27 y
  | 28 => g3_28 y
  | 29 => g3_29 y
  | 33 => g3_33 y
  | 34 => g3_34 y
  | 35 => g3_35 y
  | _ => 0

private def g4_0 (code : Nat) : Int :=
  if code < 10 then (if code < 6 then (if code < 2 then (if code == 0 then (412 : Int) else default) else (if code < 5 then (if code == 2 then (824 : Int) else default) else (if code == 5 then (-824 : Int) else default))) else (if code < 8 then (if code == 6 then (1236 : Int) else default) else (if code < 9 then (if code == 8 then (-1648 : Int) else default) else (if code == 9 then (-412 : Int) else default)))) else (if code < 14 then (if code < 12 then (if code == 10 then (-412 : Int) else default) else (if code < 13 then (if code == 12 then (-1236 : Int) else default) else (if code == 13 then (1648 : Int) else default))) else (if code < 28 then (if code < 27 then (if code == 14 then (824 : Int) else default) else (if code == 27 then (412 : Int) else default)) else (if code < 33 then (if code == 28 then (-824 : Int) else default) else (if code == 33 then (1236 : Int) else default))))

private def g4_2 (code : Nat) : Int :=
  if code < 10 then (if code < 6 then (if code < 2 then (if code == 0 then (824 : Int) else default) else (if code < 5 then (if code == 2 then (1648 : Int) else default) else (if code == 5 then (-1648 : Int) else default))) else (if code < 8 then (if code == 6 then (2472 : Int) else default) else (if code < 9 then (if code == 8 then (-3296 : Int) else default) else (if code == 9 then (-824 : Int) else default)))) else (if code < 14 then (if code < 12 then (if code == 10 then (-824 : Int) else default) else (if code < 13 then (if code == 12 then (-2472 : Int) else default) else (if code == 13 then (3296 : Int) else default))) else (if code < 28 then (if code < 27 then (if code == 14 then (1648 : Int) else default) else (if code == 27 then (824 : Int) else default)) else (if code < 33 then (if code == 28 then (-1648 : Int) else default) else (if code == 33 then (2472 : Int) else default))))

private def g4_5 (code : Nat) : Int :=
  if code < 10 then (if code < 6 then (if code < 2 then (if code == 0 then (-824 : Int) else default) else (if code < 5 then (if code == 2 then (-1648 : Int) else default) else (if code == 5 then (1648 : Int) else default))) else (if code < 8 then (if code == 6 then (-2472 : Int) else default) else (if code < 9 then (if code == 8 then (3296 : Int) else default) else (if code == 9 then (824 : Int) else default)))) else (if code < 14 then (if code < 12 then (if code == 10 then (824 : Int) else default) else (if code < 13 then (if code == 12 then (2472 : Int) else default) else (if code == 13 then (-3296 : Int) else default))) else (if code < 28 then (if code < 27 then (if code == 14 then (-1648 : Int) else default) else (if code == 27 then (-824 : Int) else default)) else (if code < 33 then (if code == 28 then (1648 : Int) else default) else (if code == 33 then (-2472 : Int) else default))))

private def g4_6 (code : Nat) : Int :=
  if code < 10 then (if code < 6 then (if code < 2 then (if code == 0 then (1236 : Int) else default) else (if code < 5 then (if code == 2 then (2472 : Int) else default) else (if code == 5 then (-2472 : Int) else default))) else (if code < 8 then (if code == 6 then (3708 : Int) else default) else (if code < 9 then (if code == 8 then (-4944 : Int) else default) else (if code == 9 then (-1236 : Int) else default)))) else (if code < 14 then (if code < 12 then (if code == 10 then (-1236 : Int) else default) else (if code < 13 then (if code == 12 then (-3708 : Int) else default) else (if code == 13 then (4944 : Int) else default))) else (if code < 28 then (if code < 27 then (if code == 14 then (2472 : Int) else default) else (if code == 27 then (1236 : Int) else default)) else (if code < 33 then (if code == 28 then (-2472 : Int) else default) else (if code == 33 then (3708 : Int) else default))))

private def g4_8 (code : Nat) : Int :=
  if code < 10 then (if code < 6 then (if code < 2 then (if code == 0 then (-1648 : Int) else default) else (if code < 5 then (if code == 2 then (-3296 : Int) else default) else (if code == 5 then (3296 : Int) else default))) else (if code < 8 then (if code == 6 then (-4944 : Int) else default) else (if code < 9 then (if code == 8 then (6592 : Int) else default) else (if code == 9 then (1648 : Int) else default)))) else (if code < 14 then (if code < 12 then (if code == 10 then (1648 : Int) else default) else (if code < 13 then (if code == 12 then (4944 : Int) else default) else (if code == 13 then (-6592 : Int) else default))) else (if code < 28 then (if code < 27 then (if code == 14 then (-3296 : Int) else default) else (if code == 27 then (-1648 : Int) else default)) else (if code < 33 then (if code == 28 then (3296 : Int) else default) else (if code == 33 then (-4944 : Int) else default))))

private def g4_9 (code : Nat) : Int :=
  if code < 10 then (if code < 6 then (if code < 2 then (if code == 0 then (-412 : Int) else default) else (if code < 5 then (if code == 2 then (-824 : Int) else default) else (if code == 5 then (824 : Int) else default))) else (if code < 8 then (if code == 6 then (-1236 : Int) else default) else (if code < 9 then (if code == 8 then (1648 : Int) else default) else (if code == 9 then (412 : Int) else default)))) else (if code < 14 then (if code < 12 then (if code == 10 then (412 : Int) else default) else (if code < 13 then (if code == 12 then (1236 : Int) else default) else (if code == 13 then (-1648 : Int) else default))) else (if code < 28 then (if code < 27 then (if code == 14 then (-824 : Int) else default) else (if code == 27 then (-412 : Int) else default)) else (if code < 33 then (if code == 28 then (824 : Int) else default) else (if code == 33 then (-1236 : Int) else default))))

private def g4_10 (code : Nat) : Int :=
  if code < 10 then (if code < 6 then (if code < 2 then (if code == 0 then (-412 : Int) else default) else (if code < 5 then (if code == 2 then (-824 : Int) else default) else (if code == 5 then (824 : Int) else default))) else (if code < 8 then (if code == 6 then (-1236 : Int) else default) else (if code < 9 then (if code == 8 then (1648 : Int) else default) else (if code == 9 then (412 : Int) else default)))) else (if code < 14 then (if code < 12 then (if code == 10 then (412 : Int) else default) else (if code < 13 then (if code == 12 then (1236 : Int) else default) else (if code == 13 then (-1648 : Int) else default))) else (if code < 28 then (if code < 27 then (if code == 14 then (-824 : Int) else default) else (if code == 27 then (-412 : Int) else default)) else (if code < 33 then (if code == 28 then (824 : Int) else default) else (if code == 33 then (-1236 : Int) else default))))

private def g4_12 (code : Nat) : Int :=
  if code < 10 then (if code < 6 then (if code < 2 then (if code == 0 then (-1236 : Int) else default) else (if code < 5 then (if code == 2 then (-2472 : Int) else default) else (if code == 5 then (2472 : Int) else default))) else (if code < 8 then (if code == 6 then (-3708 : Int) else default) else (if code < 9 then (if code == 8 then (4944 : Int) else default) else (if code == 9 then (1236 : Int) else default)))) else (if code < 14 then (if code < 12 then (if code == 10 then (1236 : Int) else default) else (if code < 13 then (if code == 12 then (3708 : Int) else default) else (if code == 13 then (-4944 : Int) else default))) else (if code < 28 then (if code < 27 then (if code == 14 then (-2472 : Int) else default) else (if code == 27 then (-1236 : Int) else default)) else (if code < 33 then (if code == 28 then (2472 : Int) else default) else (if code == 33 then (-3708 : Int) else default))))

private def g4_13 (code : Nat) : Int :=
  if code < 10 then (if code < 6 then (if code < 2 then (if code == 0 then (1648 : Int) else default) else (if code < 5 then (if code == 2 then (3296 : Int) else default) else (if code == 5 then (-3296 : Int) else default))) else (if code < 8 then (if code == 6 then (4944 : Int) else default) else (if code < 9 then (if code == 8 then (-6592 : Int) else default) else (if code == 9 then (-1648 : Int) else default)))) else (if code < 14 then (if code < 12 then (if code == 10 then (-1648 : Int) else default) else (if code < 13 then (if code == 12 then (-4944 : Int) else default) else (if code == 13 then (6592 : Int) else default))) else (if code < 28 then (if code < 27 then (if code == 14 then (3296 : Int) else default) else (if code == 27 then (1648 : Int) else default)) else (if code < 33 then (if code == 28 then (-3296 : Int) else default) else (if code == 33 then (4944 : Int) else default))))

private def g4_14 (code : Nat) : Int :=
  if code < 10 then (if code < 6 then (if code < 2 then (if code == 0 then (824 : Int) else default) else (if code < 5 then (if code == 2 then (1648 : Int) else default) else (if code == 5 then (-1648 : Int) else default))) else (if code < 8 then (if code == 6 then (2472 : Int) else default) else (if code < 9 then (if code == 8 then (-3296 : Int) else default) else (if code == 9 then (-824 : Int) else default)))) else (if code < 14 then (if code < 12 then (if code == 10 then (-824 : Int) else default) else (if code < 13 then (if code == 12 then (-2472 : Int) else default) else (if code == 13 then (3296 : Int) else default))) else (if code < 28 then (if code < 27 then (if code == 14 then (1648 : Int) else default) else (if code == 27 then (824 : Int) else default)) else (if code < 33 then (if code == 28 then (-1648 : Int) else default) else (if code == 33 then (2472 : Int) else default))))

private def g4_27 (code : Nat) : Int :=
  if code < 10 then (if code < 6 then (if code < 2 then (if code == 0 then (412 : Int) else default) else (if code < 5 then (if code == 2 then (824 : Int) else default) else (if code == 5 then (-824 : Int) else default))) else (if code < 8 then (if code == 6 then (1236 : Int) else default) else (if code < 9 then (if code == 8 then (-1648 : Int) else default) else (if code == 9 then (-412 : Int) else default)))) else (if code < 14 then (if code < 12 then (if code == 10 then (-412 : Int) else default) else (if code < 13 then (if code == 12 then (-1236 : Int) else default) else (if code == 13 then (1648 : Int) else default))) else (if code < 28 then (if code < 27 then (if code == 14 then (824 : Int) else default) else (if code == 27 then (412 : Int) else default)) else (if code < 33 then (if code == 28 then (-824 : Int) else default) else (if code == 33 then (1236 : Int) else default))))

private def g4_28 (code : Nat) : Int :=
  if code < 10 then (if code < 6 then (if code < 2 then (if code == 0 then (-824 : Int) else default) else (if code < 5 then (if code == 2 then (-1648 : Int) else default) else (if code == 5 then (1648 : Int) else default))) else (if code < 8 then (if code == 6 then (-2472 : Int) else default) else (if code < 9 then (if code == 8 then (3296 : Int) else default) else (if code == 9 then (824 : Int) else default)))) else (if code < 14 then (if code < 12 then (if code == 10 then (824 : Int) else default) else (if code < 13 then (if code == 12 then (2472 : Int) else default) else (if code == 13 then (-3296 : Int) else default))) else (if code < 28 then (if code < 27 then (if code == 14 then (-1648 : Int) else default) else (if code == 27 then (-824 : Int) else default)) else (if code < 33 then (if code == 28 then (1648 : Int) else default) else (if code == 33 then (-2472 : Int) else default))))

private def g4_33 (code : Nat) : Int :=
  if code < 10 then (if code < 6 then (if code < 2 then (if code == 0 then (1236 : Int) else default) else (if code < 5 then (if code == 2 then (2472 : Int) else default) else (if code == 5 then (-2472 : Int) else default))) else (if code < 8 then (if code == 6 then (3708 : Int) else default) else (if code < 9 then (if code == 8 then (-4944 : Int) else default) else (if code == 9 then (-1236 : Int) else default)))) else (if code < 14 then (if code < 12 then (if code == 10 then (-1236 : Int) else default) else (if code < 13 then (if code == 12 then (-3708 : Int) else default) else (if code == 13 then (4944 : Int) else default))) else (if code < 28 then (if code < 27 then (if code == 14 then (2472 : Int) else default) else (if code == 27 then (1236 : Int) else default)) else (if code < 33 then (if code == 28 then (-2472 : Int) else default) else (if code == 33 then (3708 : Int) else default))))

private def pair4 (x y : Nat) : Int := match x with
  | 0 => g4_0 y
  | 2 => g4_2 y
  | 5 => g4_5 y
  | 6 => g4_6 y
  | 8 => g4_8 y
  | 9 => g4_9 y
  | 10 => g4_10 y
  | 12 => g4_12 y
  | 13 => g4_13 y
  | 14 => g4_14 y
  | 27 => g4_27 y
  | 28 => g4_28 y
  | 33 => g4_33 y
  | _ => 0

private def g5_0 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (6195 : Int) else default) else (if code == 1 then (5567 : Int) else default)) else (if code < 3 then (if code == 2 then (628 : Int) else default) else (if code < 4 then (if code == 3 then (5286 : Int) else default) else (if code == 4 then (-5481 : Int) else default)))) else (if code < 8 then (if code < 7 then (if code == 6 then (-390 : Int) else default) else (if code == 7 then (12043 : Int) else default)) else (if code < 9 then (if code == 8 then (-12086 : Int) else default) else (if code < 10 then (if code == 9 then (23372 : Int) else default) else (if code == 10 then (-17329 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (-5610 : Int) else default) else (if code == 12 then (6195 : Int) else default)) else (if code < 15 then (if code == 13 then (5957 : Int) else default) else (if code < 17 then (if code == 15 then (5762 : Int) else default) else (if code == 17 then (-6390 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-5395 : Int) else default) else (if code < 29 then (if code == 28 then (17352 : Int) else default) else (if code == 29 then (-6238 : Int) else default))) else (if code < 34 then (if code == 33 then (17286 : Int) else default) else (if code < 35 then (if code == 34 then (-6347 : Int) else default) else (if code == 35 then (-5134 : Int) else default)))))

private def g5_1 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (5567 : Int) else default) else (if code == 1 then (43971 : Int) else default)) else (if code < 3 then (if code == 2 then (-27470 : Int) else default) else (if code < 4 then (if code == 3 then (-15936 : Int) else default) else (if code == 4 then (-27265 : Int) else default)))) else (if code < 8 then (if code < 7 then (if code == 6 then (390 : Int) else default) else (if code == 7 then (-9979 : Int) else default)) else (if code < 9 then (if code == 8 then (36864 : Int) else default) else (if code < 10 then (if code == 9 then (28990 : Int) else default) else (if code == 10 then (-71811 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (-6152 : Int) else default) else (if code == 12 then (-10919 : Int) else default)) else (if code < 15 then (if code == 13 then (65449 : Int) else default) else (if code < 17 then (if code == 15 then (5762 : Int) else default) else (if code == 17 then (-5372 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (10969 : Int) else default) else (if code < 29 then (if code == 28 then (-27060 : Int) else default) else (if code == 29 then (-10974 : Int) else default))) else (if code < 34 then (if code == 33 then (17286 : Int) else default) else (if code < 35 then (if code == 34 then (32837 : Int) else default) else (if code == 35 then (-27850 : Int) else default)))))

private def g5_2 (code : Nat) : Int :=
  if code < 10 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (628 : Int) else default) else (if code == 1 then (-27470 : Int) else default)) else (if code < 3 then (if code == 2 then (30958 : Int) else default) else (if code == 3 then (18446 : Int) else default))) else (if code < 7 then (if code < 6 then (if code == 4 then (18500 : Int) else default) else (if code == 6 then (-1034 : Int) else default)) else (if code < 8 then (if code == 7 then (18738 : Int) else default) else (if code < 9 then (if code == 8 then (-48272 : Int) else default) else (if code == 9 then (13812 : Int) else default))))) else (if code < 27 then (if code < 12 then (if code < 11 then (if code == 10 then (35390 : Int) else default) else (if code == 11 then (-474 : Int) else default)) else (if code < 13 then (if code == 12 then (-15602 : Int) else default) else (if code < 17 then (if code == 13 then (-20716 : Int) else default) else (if code == 17 then (-1018 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (-33526 : Int) else default) else (if code == 28 then (14302 : Int) else default)) else (if code < 34 then (if code == 29 then (34676 : Int) else default) else (if code < 35 then (if code == 34 then (-27996 : Int) else default) else (if code == 35 then (20448 : Int) else default)))))

private def g5_3 (code : Nat) : Int :=
  if code < 12 then (if code < 7 then (if code < 2 then (if code < 1 then (if code == 0 then (5286 : Int) else default) else (if code == 1 then (-15936 : Int) else default)) else (if code < 3 then (if code == 2 then (18446 : Int) else default) else (if code < 4 then (if code == 3 then (20254 : Int) else default) else (if code == 4 then (6826 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 7 then (23636 : Int) else default) else (if code == 8 then (-42082 : Int) else default)) else (if code < 10 then (if code == 9 then (24226 : Int) else default) else (if code < 11 then (if code == 10 then (13046 : Int) else default) else (if code == 11 then (-5286 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 13 then (if code == 12 then (5456 : Int) else default) else (if code == 13 then (-21488 : Int) else default)) else (if code < 17 then (if code == 15 then (5762 : Int) else default) else (if code < 27 then (if code == 17 then (-5286 : Int) else default) else (if code == 27 then (-23812 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (37806 : Int) else default) else (if code == 29 then (8560 : Int) else default)) else (if code < 34 then (if code == 33 then (17286 : Int) else default) else (if code < 35 then (if code == 34 then (-27460 : Int) else default) else (if code == 35 then (7302 : Int) else default)))))

private def g5_4 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-5481 : Int) else default) else (if code == 1 then (-27265 : Int) else default)) else (if code < 3 then (if code == 2 then (18500 : Int) else default) else (if code < 4 then (if code == 3 then (6826 : Int) else default) else (if code == 4 then (21465 : Int) else default)))) else (if code < 8 then (if code < 7 then (if code == 6 then (898 : Int) else default) else (if code == 7 then (4655 : Int) else default)) else (if code < 9 then (if code == 8 then (-24248 : Int) else default) else (if code < 10 then (if code == 9 then (-19640 : Int) else default) else (if code == 10 then (46471 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (6928 : Int) else default) else (if code == 12 then (-4803 : Int) else default)) else (if code < 15 then (if code == 13 then (-34731 : Int) else default) else (if code < 17 then (if code == 15 then (-5762 : Int) else default) else (if code == 17 then (5676 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-5863 : Int) else default) else (if code < 29 then (if code == 28 then (106 : Int) else default) else (if code == 29 then (17672 : Int) else default))) else (if code < 34 then (if code == 33 then (-17286 : Int) else default) else (if code < 35 then (if code == 34 then (-15859 : Int) else default) else (if code == 35 then (18372 : Int) else default)))))

private def g5_6 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-390 : Int) else default) else (if code == 1 then (390 : Int) else default)) else (if code < 4 then (if code == 2 then (-1034 : Int) else default) else (if code == 4 then (898 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (1034 : Int) else default) else (if code == 7 then (898 : Int) else default)) else (if code < 9 then (if code == 8 then (-1288 : Int) else default) else (if code < 10 then (if code == 9 then (272 : Int) else default) else (if code == 10 then (-390 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (236 : Int) else default) else (if code == 12 then (-136 : Int) else default)) else (if code < 17 then (if code == 13 then (-1152 : Int) else default) else (if code == 17 then (780 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (2186 : Int) else default) else (if code == 28 then (-1306 : Int) else default)) else (if code < 34 then (if code == 29 then (-254 : Int) else default) else (if code < 35 then (if code == 34 then (916 : Int) else default) else (if code == 35 then (-1288 : Int) else default)))))

private def g5_7 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (12043 : Int) else default) else (if code == 1 then (-9979 : Int) else default)) else (if code < 3 then (if code == 2 then (18738 : Int) else default) else (if code < 4 then (if code == 3 then (23636 : Int) else default) else (if code == 4 then (4655 : Int) else default)))) else (if code < 8 then (if code < 7 then (if code == 6 then (898 : Int) else default) else (if code == 7 then (39941 : Int) else default)) else (if code < 9 then (if code == 8 then (-59772 : Int) else default) else (if code < 10 then (if code == 9 then (50218 : Int) else default) else (if code == 10 then (-5625 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (-10596 : Int) else default) else (if code == 12 then (12721 : Int) else default)) else (if code < 15 then (if code == 13 then (-17445 : Int) else default) else (if code < 17 then (if code == 15 then (11524 : Int) else default) else (if code == 17 then (-11848 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-22197 : Int) else default) else (if code < 29 then (if code == 28 then (51250 : Int) else default) else (if code == 29 then (-90 : Int) else default))) else (if code < 34 then (if code == 33 then (34572 : Int) else default) else (if code < 35 then (if code == 34 then (-33145 : Int) else default) else (if code == 35 then (1324 : Int) else default)))))

private def g5_8 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-12086 : Int) else default) else (if code == 1 then (36864 : Int) else default)) else (if code < 3 then (if code == 2 then (-48272 : Int) else default) else (if code < 4 then (if code == 3 then (-42082 : Int) else default) else (if code == 4 then (-24248 : Int) else default)))) else (if code < 8 then (if code < 7 then (if code == 6 then (-1288 : Int) else default) else (if code == 7 then (-59772 : Int) else default)) else (if code < 9 then (if code == 8 then (109722 : Int) else default) else (if code < 10 then (if code == 9 then (-64692 : Int) else default) else (if code == 10 then (-29180 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (11224 : Int) else default) else (if code == 12 then (3212 : Int) else default)) else (if code < 15 then (if code == 13 then (39508 : Int) else default) else (if code < 17 then (if code == 15 then (-11524 : Int) else default) else (if code == 17 then (11696 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (52952 : Int) else default) else (if code < 29 then (if code == 28 then (-63466 : Int) else default) else (if code == 29 then (-34332 : Int) else default))) else (if code < 34 then (if code == 33 then (-34572 : Int) else default) else (if code < 35 then (if code == 34 then (59640 : Int) else default) else (if code == 35 then (-20094 : Int) else default)))))

private def g5_9 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (23372 : Int) else default) else (if code == 1 then (28990 : Int) else default)) else (if code < 3 then (if code == 2 then (13812 : Int) else default) else (if code < 4 then (if code == 3 then (24226 : Int) else default) else (if code == 4 then (-19640 : Int) else default)))) else (if code < 8 then (if code < 7 then (if code == 6 then (272 : Int) else default) else (if code == 7 then (50218 : Int) else default)) else (if code < 9 then (if code == 8 then (-64692 : Int) else default) else (if code < 10 then (if code == 9 then (125816 : Int) else default) else (if code == 10 then (-83958 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (-26574 : Int) else default) else (if code == 12 then (-25744 : Int) else default)) else (if code < 15 then (if code == 13 then (67578 : Int) else default) else (if code < 17 then (if code == 15 then (23048 : Int) else default) else (if code == 17 then (-22982 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-53346 : Int) else default) else (if code < 29 then (if code == 28 then (29696 : Int) else default) else (if code == 29 then (27246 : Int) else default))) else (if code < 34 then (if code == 33 then (69144 : Int) else default) else (if code < 35 then (if code == 34 then (-15818 : Int) else default) else (if code == 35 then (-19492 : Int) else default)))))

private def g5_10 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-17329 : Int) else default) else (if code == 1 then (-71811 : Int) else default)) else (if code < 3 then (if code == 2 then (35390 : Int) else default) else (if code < 4 then (if code == 3 then (13046 : Int) else default) else (if code == 4 then (46471 : Int) else default)))) else (if code < 8 then (if code < 7 then (if code == 6 then (-390 : Int) else default) else (if code == 7 then (-5625 : Int) else default)) else (if code < 9 then (if code == 8 then (-29180 : Int) else default) else (if code < 10 then (if code == 9 then (-83958 : Int) else default) else (if code == 10 then (131095 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (17914 : Int) else default) else (if code == 12 then (15473 : Int) else default)) else (if code < 15 then (if code == 13 then (-109605 : Int) else default) else (if code < 17 then (if code == 15 then (-17286 : Int) else default) else (if code == 17 then (17134 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-397 : Int) else default) else (if code < 29 then (if code == 28 then (17676 : Int) else default) else (if code == 29 then (14816 : Int) else default))) else (if code < 34 then (if code == 33 then (-51858 : Int) else default) else (if code < 35 then (if code == 34 then (-37629 : Int) else default) else (if code == 35 then (47294 : Int) else default)))))

private def g5_11 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-5610 : Int) else default) else (if code == 1 then (-6152 : Int) else default)) else (if code < 3 then (if code == 2 then (-474 : Int) else default) else (if code < 4 then (if code == 3 then (-5286 : Int) else default) else (if code == 4 then (6928 : Int) else default)))) else (if code < 8 then (if code < 7 then (if code == 6 then (236 : Int) else default) else (if code == 7 then (-10596 : Int) else default)) else (if code < 9 then (if code == 8 then (11224 : Int) else default) else (if code < 10 then (if code == 9 then (-26574 : Int) else default) else (if code == 10 then (17914 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (10844 : Int) else default) else (if code == 12 then (-4594 : Int) else default)) else (if code < 15 then (if code == 13 then (-8420 : Int) else default) else (if code < 17 then (if code == 15 then (-5762 : Int) else default) else (if code == 17 then (5220 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (7704 : Int) else default) else (if code < 29 then (if code == 28 then (-13996 : Int) else default) else (if code == 29 then (5222 : Int) else default))) else (if code < 34 then (if code == 33 then (-17286 : Int) else default) else (if code < 35 then (if code == 34 then (3576 : Int) else default) else (if code == 35 then (4272 : Int) else default)))))

private def g5_12 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (6195 : Int) else default) else (if code == 1 then (-10919 : Int) else default)) else (if code < 3 then (if code == 2 then (-15602 : Int) else default) else (if code < 4 then (if code == 3 then (5456 : Int) else default) else (if code == 4 then (-4803 : Int) else default)))) else (if code < 8 then (if code < 7 then (if code == 6 then (-136 : Int) else default) else (if code == 7 then (12721 : Int) else default)) else (if code < 9 then (if code == 8 then (3212 : Int) else default) else (if code < 10 then (if code == 9 then (-25744 : Int) else default) else (if code == 10 then (15473 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (-4594 : Int) else default) else (if code == 12 then (87519 : Int) else default)) else (if code < 15 then (if code == 13 then (-76215 : Int) else default) else (if code < 17 then (if code == 15 then (5762 : Int) else default) else (if code == 17 then (-6390 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (44059 : Int) else default) else (if code < 29 then (if code == 28 then (82700 : Int) else default) else (if code == 29 then (-87392 : Int) else default))) else (if code < 34 then (if code == 33 then (17286 : Int) else default) else (if code < 35 then (if code == 34 then (-23087 : Int) else default) else (if code == 35 then (-5472 : Int) else default)))))

private def g5_13 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (5957 : Int) else default) else (if code == 1 then (65449 : Int) else default)) else (if code < 3 then (if code == 2 then (-20716 : Int) else default) else (if code < 4 then (if code == 3 then (-21488 : Int) else default) else (if code == 4 then (-34731 : Int) else default)))) else (if code < 8 then (if code < 7 then (if code == 6 then (-1152 : Int) else default) else (if code == 7 then (-17445 : Int) else default)) else (if code < 9 then (if code == 8 then (39508 : Int) else default) else (if code < 10 then (if code == 9 then (67578 : Int) else default) else (if code == 10 then (-109605 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (-8420 : Int) else default) else (if code == 12 then (-76215 : Int) else default)) else (if code < 15 then (if code == 13 then (144153 : Int) else default) else (if code < 17 then (if code == 15 then (5762 : Int) else default) else (if code == 17 then (-6152 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-25541 : Int) else default) else (if code < 29 then (if code == 28 then (-85974 : Int) else default) else (if code == 29 then (49160 : Int) else default))) else (if code < 34 then (if code == 33 then (17286 : Int) else default) else (if code < 35 then (if code == 34 then (54297 : Int) else default) else (if code == 35 then (-31098 : Int) else default)))))

private def g5_15 (code : Nat) : Int :=
  if code < 12 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (5762 : Int) else default) else (if code == 1 then (5762 : Int) else default)) else (if code < 4 then (if code == 3 then (5762 : Int) else default) else (if code == 4 then (-5762 : Int) else default))) else (if code < 9 then (if code < 8 then (if code == 7 then (11524 : Int) else default) else (if code == 8 then (-11524 : Int) else default)) else (if code < 10 then (if code == 9 then (23048 : Int) else default) else (if code < 11 then (if code == 10 then (-17286 : Int) else default) else (if code == 11 then (-5762 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 13 then (if code == 12 then (5762 : Int) else default) else (if code == 13 then (5762 : Int) else default)) else (if code < 17 then (if code == 15 then (5762 : Int) else default) else (if code < 27 then (if code == 17 then (-5762 : Int) else default) else (if code == 27 then (-5762 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (17286 : Int) else default) else (if code == 29 then (-5762 : Int) else default)) else (if code < 34 then (if code == 33 then (17286 : Int) else default) else (if code < 35 then (if code == 34 then (-5762 : Int) else default) else (if code == 35 then (-5762 : Int) else default)))))

private def g5_17 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-6390 : Int) else default) else (if code == 1 then (-5372 : Int) else default)) else (if code < 3 then (if code == 2 then (-1018 : Int) else default) else (if code < 4 then (if code == 3 then (-5286 : Int) else default) else (if code == 4 then (5676 : Int) else default)))) else (if code < 8 then (if code < 7 then (if code == 6 then (780 : Int) else default) else (if code == 7 then (-11848 : Int) else default)) else (if code < 9 then (if code == 8 then (11696 : Int) else default) else (if code < 10 then (if code == 9 then (-22982 : Int) else default) else (if code == 10 then (17134 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (5220 : Int) else default) else (if code == 12 then (-6390 : Int) else default)) else (if code < 15 then (if code == 13 then (-6152 : Int) else default) else (if code < 17 then (if code == 15 then (-5762 : Int) else default) else (if code == 17 then (6780 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (5980 : Int) else default) else (if code < 29 then (if code == 28 then (-18132 : Int) else default) else (if code == 29 then (6238 : Int) else default))) else (if code < 34 then (if code == 33 then (-17286 : Int) else default) else (if code < 35 then (if code == 34 then (6932 : Int) else default) else (if code == 35 then (4744 : Int) else default)))))

private def g5_27 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-5395 : Int) else default) else (if code == 1 then (10969 : Int) else default)) else (if code < 3 then (if code == 2 then (-33526 : Int) else default) else (if code < 4 then (if code == 3 then (-23812 : Int) else default) else (if code == 4 then (-5863 : Int) else default)))) else (if code < 8 then (if code < 7 then (if code == 6 then (2186 : Int) else default) else (if code == 7 then (-22197 : Int) else default)) else (if code < 9 then (if code == 8 then (52952 : Int) else default) else (if code < 10 then (if code == 9 then (-53346 : Int) else default) else (if code == 10 then (-397 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (7704 : Int) else default) else (if code == 12 then (44059 : Int) else default)) else (if code < 15 then (if code == 13 then (-25541 : Int) else default) else (if code < 17 then (if code == 15 then (-5762 : Int) else default) else (if code == 17 then (5980 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (63827 : Int) else default) else (if code < 29 then (if code == 28 then (-5320 : Int) else default) else (if code == 29 then (-61742 : Int) else default))) else (if code < 34 then (if code == 33 then (-17286 : Int) else default) else (if code < 35 then (if code == 34 then (22647 : Int) else default) else (if code == 35 then (-12634 : Int) else default)))))

private def g5_28 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (17352 : Int) else default) else (if code == 1 then (-27060 : Int) else default)) else (if code < 3 then (if code == 2 then (14302 : Int) else default) else (if code < 4 then (if code == 3 then (37806 : Int) else default) else (if code == 4 then (106 : Int) else default)))) else (if code < 8 then (if code < 7 then (if code == 6 then (-1306 : Int) else default) else (if code == 7 then (51250 : Int) else default)) else (if code < 9 then (if code == 8 then (-63466 : Int) else default) else (if code < 10 then (if code == 9 then (29696 : Int) else default) else (if code == 10 then (17676 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (-13996 : Int) else default) else (if code == 12 then (82700 : Int) else default)) else (if code < 15 then (if code == 13 then (-85974 : Int) else default) else (if code < 17 then (if code == 15 then (17286 : Int) else default) else (if code == 17 then (-18132 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-5320 : Int) else default) else (if code < 29 then (if code == 28 then (136178 : Int) else default) else (if code == 29 then (-62114 : Int) else default))) else (if code < 34 then (if code == 33 then (51858 : Int) else default) else (if code < 35 then (if code == 34 then (-63446 : Int) else default) else (if code == 35 then (2144 : Int) else default)))))

private def g5_29 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-6238 : Int) else default) else (if code == 1 then (-10974 : Int) else default)) else (if code < 3 then (if code == 2 then (34676 : Int) else default) else (if code < 4 then (if code == 3 then (8560 : Int) else default) else (if code == 4 then (17672 : Int) else default)))) else (if code < 8 then (if code < 7 then (if code == 6 then (-254 : Int) else default) else (if code == 7 then (-90 : Int) else default)) else (if code < 9 then (if code == 8 then (-34332 : Int) else default) else (if code < 10 then (if code == 9 then (27246 : Int) else default) else (if code == 10 then (14816 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (5222 : Int) else default) else (if code == 12 then (-87392 : Int) else default)) else (if code < 15 then (if code == 13 then (49160 : Int) else default) else (if code < 17 then (if code == 15 then (-5762 : Int) else default) else (if code == 17 then (6238 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-61742 : Int) else default) else (if code < 29 then (if code == 28 then (-62114 : Int) else default) else (if code == 29 then (101238 : Int) else default))) else (if code < 34 then (if code == 33 then (-17286 : Int) else default) else (if code < 35 then (if code == 34 then (804 : Int) else default) else (if code == 35 then (19164 : Int) else default)))))

private def g5_33 (code : Nat) : Int :=
  if code < 12 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (17286 : Int) else default) else (if code == 1 then (17286 : Int) else default)) else (if code < 4 then (if code == 3 then (17286 : Int) else default) else (if code == 4 then (-17286 : Int) else default))) else (if code < 9 then (if code < 8 then (if code == 7 then (34572 : Int) else default) else (if code == 8 then (-34572 : Int) else default)) else (if code < 10 then (if code == 9 then (69144 : Int) else default) else (if code < 11 then (if code == 10 then (-51858 : Int) else default) else (if code == 11 then (-17286 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 13 then (if code == 12 then (17286 : Int) else default) else (if code == 13 then (17286 : Int) else default)) else (if code < 17 then (if code == 15 then (17286 : Int) else default) else (if code < 27 then (if code == 17 then (-17286 : Int) else default) else (if code == 27 then (-17286 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (51858 : Int) else default) else (if code == 29 then (-17286 : Int) else default)) else (if code < 34 then (if code == 33 then (51858 : Int) else default) else (if code < 35 then (if code == 34 then (-17286 : Int) else default) else (if code == 35 then (-17286 : Int) else default)))))

private def g5_34 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-6347 : Int) else default) else (if code == 1 then (32837 : Int) else default)) else (if code < 3 then (if code == 2 then (-27996 : Int) else default) else (if code < 4 then (if code == 3 then (-27460 : Int) else default) else (if code == 4 then (-15859 : Int) else default)))) else (if code < 8 then (if code < 7 then (if code == 6 then (916 : Int) else default) else (if code == 7 then (-33145 : Int) else default)) else (if code < 9 then (if code == 8 then (59640 : Int) else default) else (if code < 10 then (if code == 9 then (-15818 : Int) else default) else (if code == 10 then (-37629 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (3576 : Int) else default) else (if code == 12 then (-23087 : Int) else default)) else (if code < 15 then (if code == 13 then (54297 : Int) else default) else (if code < 17 then (if code == 15 then (-5762 : Int) else default) else (if code == 17 then (6932 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (22647 : Int) else default) else (if code < 29 then (if code == 28 then (-63446 : Int) else default) else (if code == 29 then (804 : Int) else default))) else (if code < 34 then (if code == 33 then (-17286 : Int) else default) else (if code < 35 then (if code == 34 then (45785 : Int) else default) else (if code == 35 then (-16598 : Int) else default)))))

private def g5_35 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-5134 : Int) else default) else (if code == 1 then (-27850 : Int) else default)) else (if code < 3 then (if code == 2 then (20448 : Int) else default) else (if code < 4 then (if code == 3 then (7302 : Int) else default) else (if code == 4 then (18372 : Int) else default)))) else (if code < 8 then (if code < 7 then (if code == 6 then (-1288 : Int) else default) else (if code == 7 then (1324 : Int) else default)) else (if code < 9 then (if code == 8 then (-20094 : Int) else default) else (if code < 10 then (if code == 9 then (-19492 : Int) else default) else (if code == 10 then (47294 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (4272 : Int) else default) else (if code == 12 then (-5472 : Int) else default)) else (if code < 15 then (if code == 13 then (-31098 : Int) else default) else (if code < 17 then (if code == 15 then (-5762 : Int) else default) else (if code == 17 then (4744 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-12634 : Int) else default) else (if code < 29 then (if code == 28 then (2144 : Int) else default) else (if code == 29 then (19164 : Int) else default))) else (if code < 34 then (if code == 33 then (-17286 : Int) else default) else (if code < 35 then (if code == 34 then (-16598 : Int) else default) else (if code == 35 then (21336 : Int) else default)))))

private def pair5 (x y : Nat) : Int := match x with
  | 0 => g5_0 y
  | 1 => g5_1 y
  | 2 => g5_2 y
  | 3 => g5_3 y
  | 4 => g5_4 y
  | 6 => g5_6 y
  | 7 => g5_7 y
  | 8 => g5_8 y
  | 9 => g5_9 y
  | 10 => g5_10 y
  | 11 => g5_11 y
  | 12 => g5_12 y
  | 13 => g5_13 y
  | 15 => g5_15 y
  | 17 => g5_17 y
  | 27 => g5_27 y
  | 28 => g5_28 y
  | 29 => g5_29 y
  | 33 => g5_33 y
  | 34 => g5_34 y
  | 35 => g5_35 y
  | _ => 0

private def g9_0 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (1345 : Int) else default) else (if code == 1 then (-213 : Int) else default)) else (if code < 4 then (if code == 3 then (-815 : Int) else default) else (if code == 4 then (580 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-226 : Int) else default) else (if code == 7 then (-137 : Int) else default)) else (if code < 10 then (if code == 9 then (205 : Int) else default) else (if code < 11 then (if code == 10 then (-17 : Int) else default) else (if code == 11 then (-197 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (718 : Int) else default) else (if code == 13 then (-380 : Int) else default)) else (if code < 16 then (if code == 14 then (55 : Int) else default) else (if code < 27 then (if code == 16 then (-17 : Int) else default) else (if code == 27 then (456 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-34 : Int) else default) else (if code == 29 then (-619 : Int) else default)) else (if code < 34 then (if code == 33 then (576 : Int) else default) else (if code < 35 then (if code == 34 then (756 : Int) else default) else (if code == 35 then (-785 : Int) else default)))))

private def g9_1 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-213 : Int) else default) else (if code == 1 then (320 : Int) else default)) else (if code < 4 then (if code == 3 then (388 : Int) else default) else (if code == 4 then (-559 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (162 : Int) else default) else (if code == 7 then (-98 : Int) else default)) else (if code < 10 then (if code == 9 then (30 : Int) else default) else (if code < 11 then (if code == 10 then (17 : Int) else default) else (if code == 11 then (-380 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (222 : Int) else default) else (if code == 13 then (81 : Int) else default)) else (if code < 16 then (if code == 14 then (-226 : Int) else default) else (if code < 27 then (if code == 16 then (17 : Int) else default) else (if code == 27 then (-499 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (34 : Int) else default) else (if code == 29 then (85 : Int) else default)) else (if code < 34 then (if code == 33 then (-384 : Int) else default) else (if code < 35 then (if code == 34 then (13 : Int) else default) else (if code == 35 then (529 : Int) else default)))))

private def g9_3 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-815 : Int) else default) else (if code == 1 then (388 : Int) else default)) else (if code < 4 then (if code == 3 then (776 : Int) else default) else (if code == 4 then (-721 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (294 : Int) else default) else (if code == 7 then (-106 : Int) else default)) else (if code < 10 then (if code == 9 then (-98 : Int) else default) else (if code < 11 then (if code == 10 then (51 : Int) else default) else (if code == 11 then (-192 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-86 : Int) else default) else (if code == 13 then (239 : Int) else default)) else (if code < 16 then (if code == 14 then (-298 : Int) else default) else (if code < 27 then (if code == 16 then (51 : Int) else default) else (if code == 27 then (-733 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (102 : Int) else default) else (if code == 29 then (439 : Int) else default)) else (if code < 34 then (if code == 33 then (-576 : Int) else default) else (if code < 35 then (if code == 34 then (-333 : Int) else default) else (if code == 35 then (819 : Int) else default)))))

private def g9_4 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (580 : Int) else default) else (if code == 1 then (-559 : Int) else default)) else (if code < 4 then (if code == 3 then (-721 : Int) else default) else (if code == 4 then (1071 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-256 : Int) else default) else (if code == 7 then (47 : Int) else default)) else (if code < 11 then (if code == 9 then (-47 : Int) else default) else (if code == 11 then (653 : Int) else default)))) else (if code < 29 then (if code < 14 then (if code < 13 then (if code == 12 then (-188 : Int) else default) else (if code == 13 then (-209 : Int) else default)) else (if code < 27 then (if code == 14 then (303 : Int) else default) else (if code == 27 then (815 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (-162 : Int) else default) else (if code == 33 then (768 : Int) else default)) else (if code < 35 then (if code == 34 then (115 : Int) else default) else (if code == 35 then (-1024 : Int) else default))))

private def g9_6 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-226 : Int) else default) else (if code == 1 then (162 : Int) else default)) else (if code < 4 then (if code == 3 then (294 : Int) else default) else (if code == 4 then (-256 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (132 : Int) else default) else (if code == 7 then (-102 : Int) else default)) else (if code < 10 then (if code == 9 then (-34 : Int) else default) else (if code < 11 then (if code == 10 then (34 : Int) else default) else (if code == 11 then (-94 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (68 : Int) else default) else (if code == 13 then (64 : Int) else default)) else (if code < 16 then (if code == 14 then (-166 : Int) else default) else (if code < 27 then (if code == 16 then (34 : Int) else default) else (if code == 27 then (-328 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (68 : Int) else default) else (if code == 29 then (166 : Int) else default)) else (if code < 34 then (if code == 33 then (-192 : Int) else default) else (if code < 35 then (if code == 34 then (-64 : Int) else default) else (if code == 35 then (290 : Int) else default)))))

private def g9_7 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-137 : Int) else default) else (if code == 1 then (-98 : Int) else default)) else (if code < 4 then (if code == 3 then (-106 : Int) else default) else (if code == 4 then (47 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-102 : Int) else default) else (if code == 7 then (200 : Int) else default)) else (if code < 10 then (if code == 9 then (4 : Int) else default) else (if code < 11 then (if code == 10 then (-51 : Int) else default) else (if code == 11 then (90 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-290 : Int) else default) else (if code == 13 then (47 : Int) else default)) else (if code < 16 then (if code == 14 then (200 : Int) else default) else (if code == 16 then (-51 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (251 : Int) else default) else (if code == 28 then (-102 : Int) else default)) else (if code < 34 then (if code == 29 then (-59 : Int) else default) else (if code < 35 then (if code == 34 then (-141 : Int) else default) else (if code == 35 then (-51 : Int) else default)))))

private def g9_9 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (205 : Int) else default) else (if code == 1 then (30 : Int) else default)) else (if code < 4 then (if code == 3 then (-98 : Int) else default) else (if code == 4 then (-47 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-34 : Int) else default) else (if code == 7 then (4 : Int) else default)) else (if code < 10 then (if code == 9 then (64 : Int) else default) else (if code < 11 then (if code == 10 then (-17 : Int) else default) else (if code == 11 then (-158 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (154 : Int) else default) else (if code == 13 then (-47 : Int) else default)) else (if code < 16 then (if code == 14 then (4 : Int) else default) else (if code == 16 then (-17 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (21 : Int) else default) else (if code == 28 then (-34 : Int) else default)) else (if code < 34 then (if code == 29 then (-145 : Int) else default) else (if code < 35 then (if code == 34 then (141 : Int) else default) else (if code == 35 then (-17 : Int) else default)))))

private def g9_10 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 1 then (if code == 0 then (-17 : Int) else default) else (if code < 3 then (if code == 1 then (17 : Int) else default) else (if code == 3 then (51 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (34 : Int) else default) else (if code == 7 then (-51 : Int) else default)) else (if code < 10 then (if code == 9 then (-17 : Int) else default) else (if code == 10 then (17 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (17 : Int) else default) else (if code == 12 then (34 : Int) else default)) else (if code < 16 then (if code == 14 then (-51 : Int) else default) else (if code == 16 then (17 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-68 : Int) else default) else (if code == 28 then (34 : Int) else default)) else (if code < 35 then (if code == 29 then (51 : Int) else default) else (if code == 35 then (17 : Int) else default))))

private def g9_11 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-197 : Int) else default) else (if code == 1 then (-380 : Int) else default)) else (if code < 4 then (if code == 3 then (-192 : Int) else default) else (if code == 4 then (653 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-94 : Int) else default) else (if code == 7 then (90 : Int) else default)) else (if code < 10 then (if code == 9 then (-158 : Int) else default) else (if code < 11 then (if code == 10 then (17 : Int) else default) else (if code == 11 then (696 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-530 : Int) else default) else (if code == 13 then (13 : Int) else default)) else (if code < 16 then (if code == 14 then (218 : Int) else default) else (if code < 27 then (if code == 16 then (17 : Int) else default) else (if code == 27 then (457 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (34 : Int) else default) else (if code == 29 then (205 : Int) else default)) else (if code < 34 then (if code == 33 then (384 : Int) else default) else (if code < 35 then (if code == 34 then (-295 : Int) else default) else (if code == 35 then (-495 : Int) else default)))))

private def g9_12 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (718 : Int) else default) else (if code == 1 then (222 : Int) else default)) else (if code < 4 then (if code == 3 then (-86 : Int) else default) else (if code == 4 then (-188 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (68 : Int) else default) else (if code == 7 then (-290 : Int) else default)) else (if code < 10 then (if code == 9 then (154 : Int) else default) else (if code < 11 then (if code == 10 then (34 : Int) else default) else (if code == 11 then (-530 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (820 : Int) else default) else (if code == 13 then (-188 : Int) else default)) else (if code < 16 then (if code == 14 then (-290 : Int) else default) else (if code == 16 then (34 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-324 : Int) else default) else (if code == 28 then (68 : Int) else default)) else (if code < 34 then (if code == 29 then (-274 : Int) else default) else (if code < 35 then (if code == 34 then (564 : Int) else default) else (if code == 35 then (34 : Int) else default)))))

private def g9_13 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-380 : Int) else default) else (if code == 1 then (81 : Int) else default)) else (if code < 4 then (if code == 3 then (239 : Int) else default) else (if code == 4 then (-209 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (64 : Int) else default) else (if code == 7 then (47 : Int) else default)) else (if code < 11 then (if code == 9 then (-47 : Int) else default) else (if code == 11 then (13 : Int) else default)))) else (if code < 29 then (if code < 14 then (if code < 13 then (if code == 12 then (-188 : Int) else default) else (if code == 13 then (111 : Int) else default)) else (if code < 27 then (if code == 14 then (-17 : Int) else default) else (if code == 27 then (-145 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (158 : Int) else default) else (if code == 33 then (-192 : Int) else default)) else (if code < 35 then (if code == 34 then (-205 : Int) else default) else (if code == 35 then (256 : Int) else default))))

private def g9_14 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (55 : Int) else default) else (if code == 1 then (-226 : Int) else default)) else (if code < 4 then (if code == 3 then (-298 : Int) else default) else (if code == 4 then (303 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-166 : Int) else default) else (if code == 7 then (200 : Int) else default)) else (if code < 10 then (if code == 9 then (4 : Int) else default) else (if code < 11 then (if code == 10 then (-51 : Int) else default) else (if code == 11 then (218 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-290 : Int) else default) else (if code == 13 then (-17 : Int) else default)) else (if code < 16 then (if code == 14 then (264 : Int) else default) else (if code < 27 then (if code == 16 then (-51 : Int) else default) else (if code == 27 then (443 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-102 : Int) else default) else (if code == 29 then (-123 : Int) else default)) else (if code < 34 then (if code == 33 then (192 : Int) else default) else (if code < 35 then (if code == 34 then (-77 : Int) else default) else (if code == 35 then (-307 : Int) else default)))))

private def g9_16 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 1 then (if code == 0 then (-17 : Int) else default) else (if code < 3 then (if code == 1 then (17 : Int) else default) else (if code == 3 then (51 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (34 : Int) else default) else (if code == 7 then (-51 : Int) else default)) else (if code < 10 then (if code == 9 then (-17 : Int) else default) else (if code == 10 then (17 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (17 : Int) else default) else (if code == 12 then (34 : Int) else default)) else (if code < 16 then (if code == 14 then (-51 : Int) else default) else (if code == 16 then (17 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-68 : Int) else default) else (if code == 28 then (34 : Int) else default)) else (if code < 35 then (if code == 29 then (51 : Int) else default) else (if code == 35 then (17 : Int) else default))))

private def g9_27 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (456 : Int) else default) else (if code == 1 then (-499 : Int) else default)) else (if code < 4 then (if code == 3 then (-733 : Int) else default) else (if code == 4 then (815 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-328 : Int) else default) else (if code == 7 then (251 : Int) else default)) else (if code < 10 then (if code == 9 then (21 : Int) else default) else (if code < 11 then (if code == 10 then (-68 : Int) else default) else (if code == 11 then (457 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-324 : Int) else default) else (if code == 13 then (-145 : Int) else default)) else (if code < 16 then (if code == 14 then (443 : Int) else default) else (if code < 27 then (if code == 16 then (-68 : Int) else default) else (if code == 27 then (895 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-136 : Int) else default) else (if code == 29 then (-302 : Int) else default)) else (if code < 34 then (if code == 33 then (576 : Int) else default) else (if code < 35 then (if code == 34 then (51 : Int) else default) else (if code == 35 then (-836 : Int) else default)))))

private def g9_28 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 1 then (if code == 0 then (-34 : Int) else default) else (if code < 3 then (if code == 1 then (34 : Int) else default) else (if code == 3 then (102 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (68 : Int) else default) else (if code == 7 then (-102 : Int) else default)) else (if code < 10 then (if code == 9 then (-34 : Int) else default) else (if code == 10 then (34 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (34 : Int) else default) else (if code == 12 then (68 : Int) else default)) else (if code < 16 then (if code == 14 then (-102 : Int) else default) else (if code == 16 then (34 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-136 : Int) else default) else (if code == 28 then (68 : Int) else default)) else (if code < 35 then (if code == 29 then (102 : Int) else default) else (if code == 35 then (34 : Int) else default))))

private def g9_29 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-619 : Int) else default) else (if code == 1 then (85 : Int) else default)) else (if code < 4 then (if code == 3 then (439 : Int) else default) else (if code == 4 then (-162 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (166 : Int) else default) else (if code == 7 then (-59 : Int) else default)) else (if code < 10 then (if code == 9 then (-145 : Int) else default) else (if code < 11 then (if code == 10 then (51 : Int) else default) else (if code == 11 then (205 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-274 : Int) else default) else (if code == 13 then (158 : Int) else default)) else (if code < 16 then (if code == 14 then (-123 : Int) else default) else (if code < 27 then (if code == 16 then (51 : Int) else default) else (if code == 27 then (-302 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (102 : Int) else default) else (if code == 29 then (405 : Int) else default)) else (if code < 34 then (if code == 33 then (-192 : Int) else default) else (if code < 35 then (if code == 34 then (-346 : Int) else default) else (if code == 35 then (307 : Int) else default)))))

private def g9_33 (code : Nat) : Int :=
  if code < 13 then (if code < 4 then (if code < 1 then (if code == 0 then (576 : Int) else default) else (if code < 3 then (if code == 1 then (-384 : Int) else default) else (if code == 3 then (-576 : Int) else default))) else (if code < 6 then (if code == 4 then (768 : Int) else default) else (if code < 11 then (if code == 6 then (-192 : Int) else default) else (if code == 11 then (384 : Int) else default)))) else (if code < 29 then (if code < 14 then (if code == 13 then (-192 : Int) else default) else (if code < 27 then (if code == 14 then (192 : Int) else default) else (if code == 27 then (576 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (-192 : Int) else default) else (if code == 33 then (576 : Int) else default)) else (if code < 35 then (if code == 34 then (192 : Int) else default) else (if code == 35 then (-768 : Int) else default))))

private def g9_34 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (756 : Int) else default) else (if code == 1 then (13 : Int) else default)) else (if code < 4 then (if code == 3 then (-333 : Int) else default) else (if code == 4 then (115 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-64 : Int) else default) else (if code == 7 then (-141 : Int) else default)) else (if code < 11 then (if code == 9 then (141 : Int) else default) else (if code == 11 then (-295 : Int) else default)))) else (if code < 29 then (if code < 14 then (if code < 13 then (if code == 12 then (564 : Int) else default) else (if code == 13 then (-205 : Int) else default)) else (if code < 27 then (if code == 14 then (-77 : Int) else default) else (if code == 27 then (51 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (-346 : Int) else default) else (if code == 33 then (192 : Int) else default)) else (if code < 35 then (if code == 34 then (487 : Int) else default) else (if code == 35 then (-256 : Int) else default))))

private def g9_35 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-785 : Int) else default) else (if code == 1 then (529 : Int) else default)) else (if code < 4 then (if code == 3 then (819 : Int) else default) else (if code == 4 then (-1024 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (290 : Int) else default) else (if code == 7 then (-51 : Int) else default)) else (if code < 10 then (if code == 9 then (-17 : Int) else default) else (if code < 11 then (if code == 10 then (17 : Int) else default) else (if code == 11 then (-495 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (34 : Int) else default) else (if code == 13 then (256 : Int) else default)) else (if code < 16 then (if code == 14 then (-307 : Int) else default) else (if code < 27 then (if code == 16 then (17 : Int) else default) else (if code == 27 then (-836 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (34 : Int) else default) else (if code == 29 then (307 : Int) else default)) else (if code < 34 then (if code == 33 then (-768 : Int) else default) else (if code < 35 then (if code == 34 then (-256 : Int) else default) else (if code == 35 then (1041 : Int) else default)))))

private def pair9 (x y : Nat) : Int := match x with
  | 0 => g9_0 y
  | 1 => g9_1 y
  | 3 => g9_3 y
  | 4 => g9_4 y
  | 6 => g9_6 y
  | 7 => g9_7 y
  | 9 => g9_9 y
  | 10 => g9_10 y
  | 11 => g9_11 y
  | 12 => g9_12 y
  | 13 => g9_13 y
  | 14 => g9_14 y
  | 16 => g9_16 y
  | 27 => g9_27 y
  | 28 => g9_28 y
  | 29 => g9_29 y
  | 33 => g9_33 y
  | 34 => g9_34 y
  | 35 => g9_35 y
  | _ => 0

private def g15_0 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (90267 : Int) else default) else (if code == 2 then (-29578 : Int) else default)) else (if code < 6 then (if code == 5 then (-11069 : Int) else default) else (if code < 7 then (if code == 6 then (-29578 : Int) else default) else (if code == 7 then (-11069 : Int) else default)))) else (if code < 11 then (if code < 9 then (if code == 8 then (-31928 : Int) else default) else (if code < 10 then (if code == 9 then (-6624 : Int) else default) else (if code == 10 then (11777 : Int) else default))) else (if code < 12 then (if code == 11 then (16043 : Int) else default) else (if code < 13 then (if code == 12 then (11777 : Int) else default) else (if code == 13 then (-12446 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-1115 : Int) else default) else (if code < 16 then (if code == 15 then (16043 : Int) else default) else (if code == 16 then (-1115 : Int) else default))) else (if code < 27 then (if code == 17 then (-94117 : Int) else default) else (if code < 28 then (if code == 27 then (20316 : Int) else default) else (if code == 28 then (-32663 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-4266 : Int) else default) else (if code < 31 then (if code == 30 then (-32663 : Int) else default) else (if code == 31 then (-17959 : Int) else default))) else (if code < 33 then (if code == 32 then (22074 : Int) else default) else (if code < 34 then (if code == 33 then (-4266 : Int) else default) else (if code == 34 then (22074 : Int) else default)))))

private def g15_1 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code == 1 then (1264 : Int) else default) else (if code < 3 then (if code == 2 then (-3792 : Int) else default) else (if code == 3 then (-1264 : Int) else default))) else (if code < 10 then (if code == 6 then (3792 : Int) else default) else (if code < 11 then (if code == 10 then (5056 : Int) else default) else (if code == 11 then (5056 : Int) else default)))) else (if code < 16 then (if code < 14 then (if code == 12 then (-5056 : Int) else default) else (if code < 15 then (if code == 14 then (1264 : Int) else default) else (if code == 15 then (-5056 : Int) else default))) else (if code < 32 then (if code == 16 then (-1264 : Int) else default) else (if code < 34 then (if code == 32 then (3792 : Int) else default) else (if code == 34 then (-3792 : Int) else default))))

private def g15_2 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-29578 : Int) else default) else (if code < 2 then (if code == 1 then (-3792 : Int) else default) else (if code == 2 then (155335 : Int) else default))) else (if code < 5 then (if code == 3 then (3792 : Int) else default) else (if code < 6 then (if code == 5 then (-29389 : Int) else default) else (if code == 6 then (-38169 : Int) else default)))) else (if code < 10 then (if code < 8 then (if code == 7 then (-29389 : Int) else default) else (if code < 9 then (if code == 8 then (-22961 : Int) else default) else (if code == 9 then (-5574 : Int) else default))) else (if code < 11 then (if code == 10 then (-33631 : Int) else default) else (if code < 12 then (if code == 11 then (2463 : Int) else default) else (if code == 12 then (-3295 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (26807 : Int) else default) else (if code < 15 then (if code == 14 then (200 : Int) else default) else (if code == 15 then (-9889 : Int) else default))) else (if code < 17 then (if code == 16 then (7784 : Int) else default) else (if code < 27 then (if code == 17 then (9033 : Int) else default) else (if code == 27 then (-220 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (-21326 : Int) else default) else (if code < 30 then (if code == 29 then (-14750 : Int) else default) else (if code == 30 then (-21326 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (31165 : Int) else default) else (if code == 32 then (11084 : Int) else default)) else (if code < 34 then (if code == 33 then (-14750 : Int) else default) else (if code == 34 then (33836 : Int) else default)))))

private def g15_3 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code == 1 then (-1264 : Int) else default) else (if code < 3 then (if code == 2 then (3792 : Int) else default) else (if code == 3 then (1264 : Int) else default))) else (if code < 10 then (if code == 6 then (-3792 : Int) else default) else (if code < 11 then (if code == 10 then (-5056 : Int) else default) else (if code == 11 then (-5056 : Int) else default)))) else (if code < 16 then (if code < 14 then (if code == 12 then (5056 : Int) else default) else (if code < 15 then (if code == 14 then (-1264 : Int) else default) else (if code == 15 then (5056 : Int) else default))) else (if code < 32 then (if code == 16 then (1264 : Int) else default) else (if code < 34 then (if code == 32 then (-3792 : Int) else default) else (if code == 34 then (3792 : Int) else default))))

private def g15_5 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (-11069 : Int) else default) else (if code == 2 then (-29389 : Int) else default)) else (if code < 6 then (if code == 5 then (66788 : Int) else default) else (if code < 7 then (if code == 6 then (-29389 : Int) else default) else (if code == 7 then (66788 : Int) else default)))) else (if code < 11 then (if code < 9 then (if code == 8 then (-25291 : Int) else default) else (if code < 10 then (if code == 9 then (16722 : Int) else default) else (if code == 10 then (-14992 : Int) else default))) else (if code < 12 then (if code == 11 then (-36302 : Int) else default) else (if code < 13 then (if code == 12 then (-14992 : Int) else default) else (if code == 13 then (-17629 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (49153 : Int) else default) else (if code < 16 then (if code == 15 then (-36302 : Int) else default) else (if code == 16 then (49153 : Int) else default))) else (if code < 27 then (if code == 17 then (53594 : Int) else default) else (if code < 28 then (if code == 27 then (57322 : Int) else default) else (if code == 28 then (26219 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (21310 : Int) else default) else (if code < 31 then (if code == 30 then (26219 : Int) else default) else (if code == 31 then (-44286 : Int) else default))) else (if code < 33 then (if code == 32 then (-35896 : Int) else default) else (if code < 34 then (if code == 33 then (21310 : Int) else default) else (if code == 34 then (-35896 : Int) else default)))))

private def g15_6 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-29578 : Int) else default) else (if code < 2 then (if code == 1 then (3792 : Int) else default) else (if code == 2 then (-38169 : Int) else default))) else (if code < 5 then (if code == 3 then (-3792 : Int) else default) else (if code < 6 then (if code == 5 then (-29389 : Int) else default) else (if code == 6 then (155335 : Int) else default)))) else (if code < 10 then (if code < 8 then (if code == 7 then (-29389 : Int) else default) else (if code < 9 then (if code == 8 then (-22961 : Int) else default) else (if code == 9 then (-5574 : Int) else default))) else (if code < 11 then (if code == 10 then (-3295 : Int) else default) else (if code < 12 then (if code == 11 then (-9889 : Int) else default) else (if code == 12 then (-33631 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (26807 : Int) else default) else (if code < 15 then (if code == 14 then (7784 : Int) else default) else (if code == 15 then (2463 : Int) else default))) else (if code < 17 then (if code == 16 then (200 : Int) else default) else (if code < 27 then (if code == 17 then (9033 : Int) else default) else (if code == 27 then (-220 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (-21326 : Int) else default) else (if code < 30 then (if code == 29 then (-14750 : Int) else default) else (if code == 30 then (-21326 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (31165 : Int) else default) else (if code == 32 then (33836 : Int) else default)) else (if code < 34 then (if code == 33 then (-14750 : Int) else default) else (if code == 34 then (11084 : Int) else default)))))

private def g15_7 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (-11069 : Int) else default) else (if code == 2 then (-29389 : Int) else default)) else (if code < 6 then (if code == 5 then (66788 : Int) else default) else (if code < 7 then (if code == 6 then (-29389 : Int) else default) else (if code == 7 then (66788 : Int) else default)))) else (if code < 11 then (if code < 9 then (if code == 8 then (-25291 : Int) else default) else (if code < 10 then (if code == 9 then (16722 : Int) else default) else (if code == 10 then (-14992 : Int) else default))) else (if code < 12 then (if code == 11 then (-36302 : Int) else default) else (if code < 13 then (if code == 12 then (-14992 : Int) else default) else (if code == 13 then (-17629 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (49153 : Int) else default) else (if code < 16 then (if code == 15 then (-36302 : Int) else default) else (if code == 16 then (49153 : Int) else default))) else (if code < 27 then (if code == 17 then (53594 : Int) else default) else (if code < 28 then (if code == 27 then (57322 : Int) else default) else (if code == 28 then (26219 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (21310 : Int) else default) else (if code < 31 then (if code == 30 then (26219 : Int) else default) else (if code == 31 then (-44286 : Int) else default))) else (if code < 33 then (if code == 32 then (-35896 : Int) else default) else (if code < 34 then (if code == 33 then (21310 : Int) else default) else (if code == 34 then (-35896 : Int) else default)))))

private def g15_8 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (-31928 : Int) else default) else (if code == 2 then (-22961 : Int) else default)) else (if code < 6 then (if code == 5 then (-25291 : Int) else default) else (if code < 7 then (if code == 6 then (-22961 : Int) else default) else (if code == 7 then (-25291 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 8 then (105781 : Int) else default) else (if code == 9 then (-9048 : Int) else default)) else (if code < 11 then (if code == 10 then (34339 : Int) else default) else (if code < 12 then (if code == 11 then (34339 : Int) else default) else (if code == 12 then (34339 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (12785 : Int) else default) else (if code == 14 then (-74082 : Int) else default)) else (if code < 16 then (if code == 15 then (34339 : Int) else default) else (if code < 17 then (if code == 16 then (-74082 : Int) else default) else (if code == 17 then (18449 : Int) else default)))) else (if code < 31 then (if code < 28 then (if code == 27 then (-82064 : Int) else default) else (if code < 30 then (if code == 28 then (42724 : Int) else default) else (if code == 30 then (42724 : Int) else default))) else (if code < 32 then (if code == 31 then (15809 : Int) else default) else (if code < 34 then (if code == 32 then (-15456 : Int) else default) else (if code == 34 then (-15456 : Int) else default)))))

private def g15_9 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (-6624 : Int) else default) else (if code == 2 then (-5574 : Int) else default)) else (if code < 6 then (if code == 5 then (16722 : Int) else default) else (if code < 7 then (if code == 6 then (-5574 : Int) else default) else (if code == 7 then (16722 : Int) else default)))) else (if code < 11 then (if code < 9 then (if code == 8 then (-9048 : Int) else default) else (if code < 10 then (if code == 9 then (10098 : Int) else default) else (if code == 10 then (-10098 : Int) else default))) else (if code < 12 then (if code == 11 then (-15672 : Int) else default) else (if code < 13 then (if code == 12 then (-10098 : Int) else default) else (if code == 13 then (-4524 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (20196 : Int) else default) else (if code < 16 then (if code == 15 then (-15672 : Int) else default) else (if code == 16 then (20196 : Int) else default))) else (if code < 27 then (if code == 17 then (17772 : Int) else default) else (if code < 28 then (if code == 27 then (13410 : Int) else default) else (if code == 28 then (2100 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (5574 : Int) else default) else (if code < 31 then (if code == 30 then (2100 : Int) else default) else (if code == 31 then (-11148 : Int) else default))) else (if code < 33 then (if code == 32 then (-6624 : Int) else default) else (if code < 34 then (if code == 33 then (5574 : Int) else default) else (if code == 34 then (-6624 : Int) else default)))))

private def g15_10 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (11777 : Int) else default) else (if code < 2 then (if code == 1 then (5056 : Int) else default) else (if code == 2 then (-33631 : Int) else default))) else (if code < 5 then (if code == 3 then (-5056 : Int) else default) else (if code < 6 then (if code == 5 then (-14992 : Int) else default) else (if code == 6 then (-3295 : Int) else default)))) else (if code < 10 then (if code < 8 then (if code == 7 then (-14992 : Int) else default) else (if code < 9 then (if code == 8 then (34339 : Int) else default) else (if code == 9 then (-10098 : Int) else default))) else (if code < 11 then (if code == 10 then (46944 : Int) else default) else (if code < 12 then (if code == 11 then (47930 : Int) else default) else (if code == 12 then (6496 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-14551 : Int) else default) else (if code < 15 then (if code == 14 then (-30849 : Int) else default) else (if code == 15 then (7482 : Int) else default))) else (if code < 17 then (if code == 16 then (-40961 : Int) else default) else (if code < 27 then (if code == 17 then (-22830 : Int) else default) else (if code == 27 then (-37288 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (5125 : Int) else default) else (if code < 30 then (if code == 29 then (-986 : Int) else default) else (if code == 30 then (5125 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (12814 : Int) else default) else (if code == 32 then (15068 : Int) else default)) else (if code < 34 then (if code == 33 then (-986 : Int) else default) else (if code == 34 then (-15268 : Int) else default)))))

private def g15_11 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (16043 : Int) else default) else (if code < 2 then (if code == 1 then (5056 : Int) else default) else (if code == 2 then (2463 : Int) else default))) else (if code < 5 then (if code == 3 then (-5056 : Int) else default) else (if code < 6 then (if code == 5 then (-36302 : Int) else default) else (if code == 6 then (-9889 : Int) else default)))) else (if code < 10 then (if code < 8 then (if code == 7 then (-36302 : Int) else default) else (if code < 9 then (if code == 8 then (34339 : Int) else default) else (if code == 9 then (-15672 : Int) else default))) else (if code < 11 then (if code == 10 then (47930 : Int) else default) else (if code < 12 then (if code == 11 then (62120 : Int) else default) else (if code == 12 then (7482 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-5375 : Int) else default) else (if code < 15 then (if code == 14 then (-41997 : Int) else default) else (if code == 15 then (11000 : Int) else default))) else (if code < 17 then (if code == 16 then (-52109 : Int) else default) else (if code < 27 then (if code == 17 then (-40538 : Int) else default) else (if code == 27 then (-48436 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (-6023 : Int) else default) else (if code < 30 then (if code == 29 then (-8854 : Int) else default) else (if code == 30 then (-6023 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (26256 : Int) else default) else (if code == 32 then (28510 : Int) else default)) else (if code < 34 then (if code == 33 then (-8854 : Int) else default) else (if code == 34 then (-1826 : Int) else default)))))

private def g15_12 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (11777 : Int) else default) else (if code < 2 then (if code == 1 then (-5056 : Int) else default) else (if code == 2 then (-3295 : Int) else default))) else (if code < 5 then (if code == 3 then (5056 : Int) else default) else (if code < 6 then (if code == 5 then (-14992 : Int) else default) else (if code == 6 then (-33631 : Int) else default)))) else (if code < 10 then (if code < 8 then (if code == 7 then (-14992 : Int) else default) else (if code < 9 then (if code == 8 then (34339 : Int) else default) else (if code == 9 then (-10098 : Int) else default))) else (if code < 11 then (if code == 10 then (6496 : Int) else default) else (if code < 12 then (if code == 11 then (7482 : Int) else default) else (if code == 12 then (46944 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-14551 : Int) else default) else (if code < 15 then (if code == 14 then (-40961 : Int) else default) else (if code == 15 then (47930 : Int) else default))) else (if code < 17 then (if code == 16 then (-30849 : Int) else default) else (if code < 27 then (if code == 17 then (-22830 : Int) else default) else (if code == 27 then (-37288 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (5125 : Int) else default) else (if code < 30 then (if code == 29 then (-986 : Int) else default) else (if code == 30 then (5125 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (12814 : Int) else default) else (if code == 32 then (-15268 : Int) else default)) else (if code < 34 then (if code == 33 then (-986 : Int) else default) else (if code == 34 then (15068 : Int) else default)))))

private def g15_13 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (-12446 : Int) else default) else (if code == 2 then (26807 : Int) else default)) else (if code < 6 then (if code == 5 then (-17629 : Int) else default) else (if code < 7 then (if code == 6 then (26807 : Int) else default) else (if code == 7 then (-17629 : Int) else default)))) else (if code < 11 then (if code < 9 then (if code == 8 then (12785 : Int) else default) else (if code < 10 then (if code == 9 then (-4524 : Int) else default) else (if code == 10 then (-14551 : Int) else default))) else (if code < 12 then (if code == 11 then (-5375 : Int) else default) else (if code < 13 then (if code == 12 then (-14551 : Int) else default) else (if code == 13 then (63941 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-17780 : Int) else default) else (if code < 16 then (if code == 15 then (-5375 : Int) else default) else (if code == 16 then (-17780 : Int) else default))) else (if code < 27 then (if code == 17 then (9899 : Int) else default) else (if code < 28 then (if code == 27 then (12442 : Int) else default) else (if code == 28 then (6410 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-9176 : Int) else default) else (if code < 31 then (if code == 30 then (6410 : Int) else default) else (if code == 31 then (-8073 : Int) else default))) else (if code < 33 then (if code == 32 then (8924 : Int) else default) else (if code < 34 then (if code == 33 then (-9176 : Int) else default) else (if code == 34 then (8924 : Int) else default)))))

private def g15_14 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-1115 : Int) else default) else (if code < 2 then (if code == 1 then (1264 : Int) else default) else (if code == 2 then (200 : Int) else default))) else (if code < 5 then (if code == 3 then (-1264 : Int) else default) else (if code < 6 then (if code == 5 then (49153 : Int) else default) else (if code == 6 then (7784 : Int) else default)))) else (if code < 10 then (if code < 8 then (if code == 7 then (49153 : Int) else default) else (if code < 9 then (if code == 8 then (-74082 : Int) else default) else (if code == 9 then (20196 : Int) else default))) else (if code < 11 then (if code == 10 then (-30849 : Int) else default) else (if code < 12 then (if code == 11 then (-41997 : Int) else default) else (if code == 12 then (-40961 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-17780 : Int) else default) else (if code < 15 then (if code == 14 then (79797 : Int) else default) else (if code == 15 then (-52109 : Int) else default))) else (if code < 17 then (if code == 16 then (77269 : Int) else default) else (if code < 27 then (if code == 17 then (30261 : Int) else default) else (if code == 27 then (71938 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (-8931 : Int) else default) else (if code < 30 then (if code == 29 then (11148 : Int) else default) else (if code == 30 then (-8931 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-29715 : Int) else default) else (if code == 32 then (-7320 : Int) else default)) else (if code < 34 then (if code == 33 then (11148 : Int) else default) else (if code == 34 then (-14904 : Int) else default)))))

private def g15_15 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (16043 : Int) else default) else (if code < 2 then (if code == 1 then (-5056 : Int) else default) else (if code == 2 then (-9889 : Int) else default))) else (if code < 5 then (if code == 3 then (5056 : Int) else default) else (if code < 6 then (if code == 5 then (-36302 : Int) else default) else (if code == 6 then (2463 : Int) else default)))) else (if code < 10 then (if code < 8 then (if code == 7 then (-36302 : Int) else default) else (if code < 9 then (if code == 8 then (34339 : Int) else default) else (if code == 9 then (-15672 : Int) else default))) else (if code < 11 then (if code == 10 then (7482 : Int) else default) else (if code < 12 then (if code == 11 then (11000 : Int) else default) else (if code == 12 then (47930 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-5375 : Int) else default) else (if code < 15 then (if code == 14 then (-52109 : Int) else default) else (if code == 15 then (62120 : Int) else default))) else (if code < 17 then (if code == 16 then (-41997 : Int) else default) else (if code < 27 then (if code == 17 then (-40538 : Int) else default) else (if code == 27 then (-48436 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (-6023 : Int) else default) else (if code < 30 then (if code == 29 then (-8854 : Int) else default) else (if code == 30 then (-6023 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (26256 : Int) else default) else (if code == 32 then (-1826 : Int) else default)) else (if code < 34 then (if code == 33 then (-8854 : Int) else default) else (if code == 34 then (28510 : Int) else default)))))

private def g15_16 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-1115 : Int) else default) else (if code < 2 then (if code == 1 then (-1264 : Int) else default) else (if code == 2 then (7784 : Int) else default))) else (if code < 5 then (if code == 3 then (1264 : Int) else default) else (if code < 6 then (if code == 5 then (49153 : Int) else default) else (if code == 6 then (200 : Int) else default)))) else (if code < 10 then (if code < 8 then (if code == 7 then (49153 : Int) else default) else (if code < 9 then (if code == 8 then (-74082 : Int) else default) else (if code == 9 then (20196 : Int) else default))) else (if code < 11 then (if code == 10 then (-40961 : Int) else default) else (if code < 12 then (if code == 11 then (-52109 : Int) else default) else (if code == 12 then (-30849 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-17780 : Int) else default) else (if code < 15 then (if code == 14 then (77269 : Int) else default) else (if code == 15 then (-41997 : Int) else default))) else (if code < 17 then (if code == 16 then (79797 : Int) else default) else (if code < 27 then (if code == 17 then (30261 : Int) else default) else (if code == 27 then (71938 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (-8931 : Int) else default) else (if code < 30 then (if code == 29 then (11148 : Int) else default) else (if code == 30 then (-8931 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-29715 : Int) else default) else (if code == 32 then (-14904 : Int) else default)) else (if code < 34 then (if code == 33 then (11148 : Int) else default) else (if code == 34 then (-7320 : Int) else default)))))

private def g15_17 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (-94117 : Int) else default) else (if code == 2 then (9033 : Int) else default)) else (if code < 6 then (if code == 5 then (53594 : Int) else default) else (if code < 7 then (if code == 6 then (9033 : Int) else default) else (if code == 7 then (53594 : Int) else default)))) else (if code < 11 then (if code < 9 then (if code == 8 then (18449 : Int) else default) else (if code < 10 then (if code == 9 then (17772 : Int) else default) else (if code == 10 then (-22830 : Int) else default))) else (if code < 12 then (if code == 11 then (-40538 : Int) else default) else (if code < 13 then (if code == 12 then (-22830 : Int) else default) else (if code == 13 then (9899 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (30261 : Int) else default) else (if code < 16 then (if code == 15 then (-40538 : Int) else default) else (if code == 16 then (30261 : Int) else default))) else (if code < 27 then (if code == 17 then (127050 : Int) else default) else (if code < 28 then (if code == 27 then (19952 : Int) else default) else (if code == 28 then (50687 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (17708 : Int) else default) else (if code < 31 then (if code == 30 then (50687 : Int) else default) else (if code == 31 then (-15838 : Int) else default))) else (if code < 33 then (if code == 32 then (-44528 : Int) else default) else (if code < 34 then (if code == 33 then (17708 : Int) else default) else (if code == 34 then (-44528 : Int) else default)))))

private def g15_27 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (20316 : Int) else default) else (if code == 2 then (-220 : Int) else default)) else (if code < 6 then (if code == 5 then (57322 : Int) else default) else (if code < 7 then (if code == 6 then (-220 : Int) else default) else (if code == 7 then (57322 : Int) else default)))) else (if code < 11 then (if code < 9 then (if code == 8 then (-82064 : Int) else default) else (if code < 10 then (if code == 9 then (13410 : Int) else default) else (if code == 10 then (-37288 : Int) else default))) else (if code < 12 then (if code == 11 then (-48436 : Int) else default) else (if code < 13 then (if code == 12 then (-37288 : Int) else default) else (if code == 13 then (12442 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (71938 : Int) else default) else (if code < 16 then (if code == 15 then (-48436 : Int) else default) else (if code == 16 then (71938 : Int) else default))) else (if code < 27 then (if code == 17 then (19952 : Int) else default) else (if code < 28 then (if code == 27 then (107127 : Int) else default) else (if code == 28 then (-5222 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (11148 : Int) else default) else (if code < 31 then (if code == 30 then (-5222 : Int) else default) else (if code == 31 then (-53218 : Int) else default))) else (if code < 33 then (if code == 32 then (-11490 : Int) else default) else (if code < 34 then (if code == 33 then (11148 : Int) else default) else (if code == 34 then (-11490 : Int) else default)))))

private def g15_28 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (-32663 : Int) else default) else (if code == 2 then (-21326 : Int) else default)) else (if code < 6 then (if code == 5 then (26219 : Int) else default) else (if code < 7 then (if code == 6 then (-21326 : Int) else default) else (if code == 7 then (26219 : Int) else default)))) else (if code < 11 then (if code < 9 then (if code == 8 then (42724 : Int) else default) else (if code < 10 then (if code == 9 then (2100 : Int) else default) else (if code == 10 then (5125 : Int) else default))) else (if code < 12 then (if code == 11 then (-6023 : Int) else default) else (if code < 13 then (if code == 12 then (5125 : Int) else default) else (if code == 13 then (6410 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-8931 : Int) else default) else (if code < 16 then (if code == 15 then (-6023 : Int) else default) else (if code == 16 then (-8931 : Int) else default))) else (if code < 27 then (if code == 17 then (50687 : Int) else default) else (if code < 28 then (if code == 27 then (-5222 : Int) else default) else (if code == 28 then (51889 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (11148 : Int) else default) else (if code < 31 then (if code == 30 then (51889 : Int) else default) else (if code == 31 then (-20977 : Int) else default))) else (if code < 33 then (if code == 32 then (-35616 : Int) else default) else (if code < 34 then (if code == 33 then (11148 : Int) else default) else (if code == 34 then (-35616 : Int) else default)))))

private def g15_29 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 5 then (if code < 2 then (if code == 0 then (-4266 : Int) else default) else (if code == 2 then (-14750 : Int) else default)) else (if code < 6 then (if code == 5 then (21310 : Int) else default) else (if code < 7 then (if code == 6 then (-14750 : Int) else default) else (if code == 7 then (21310 : Int) else default)))) else (if code < 12 then (if code < 10 then (if code == 9 then (5574 : Int) else default) else (if code < 11 then (if code == 10 then (-986 : Int) else default) else (if code == 11 then (-8854 : Int) else default))) else (if code < 13 then (if code == 12 then (-986 : Int) else default) else (if code < 14 then (if code == 13 then (-9176 : Int) else default) else (if code == 14 then (11148 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (-8854 : Int) else default) else (if code == 16 then (11148 : Int) else default)) else (if code < 27 then (if code == 17 then (17708 : Int) else default) else (if code < 28 then (if code == 27 then (11148 : Int) else default) else (if code == 28 then (11148 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (7868 : Int) else default) else (if code < 31 then (if code == 30 then (11148 : Int) else default) else (if code == 31 then (-13442 : Int) else default))) else (if code < 33 then (if code == 32 then (-13442 : Int) else default) else (if code < 34 then (if code == 33 then (7868 : Int) else default) else (if code == 34 then (-13442 : Int) else default)))))

private def g15_30 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (-32663 : Int) else default) else (if code == 2 then (-21326 : Int) else default)) else (if code < 6 then (if code == 5 then (26219 : Int) else default) else (if code < 7 then (if code == 6 then (-21326 : Int) else default) else (if code == 7 then (26219 : Int) else default)))) else (if code < 11 then (if code < 9 then (if code == 8 then (42724 : Int) else default) else (if code < 10 then (if code == 9 then (2100 : Int) else default) else (if code == 10 then (5125 : Int) else default))) else (if code < 12 then (if code == 11 then (-6023 : Int) else default) else (if code < 13 then (if code == 12 then (5125 : Int) else default) else (if code == 13 then (6410 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-8931 : Int) else default) else (if code < 16 then (if code == 15 then (-6023 : Int) else default) else (if code == 16 then (-8931 : Int) else default))) else (if code < 27 then (if code == 17 then (50687 : Int) else default) else (if code < 28 then (if code == 27 then (-5222 : Int) else default) else (if code == 28 then (51889 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (11148 : Int) else default) else (if code < 31 then (if code == 30 then (51889 : Int) else default) else (if code == 31 then (-20977 : Int) else default))) else (if code < 33 then (if code == 32 then (-35616 : Int) else default) else (if code < 34 then (if code == 33 then (11148 : Int) else default) else (if code == 34 then (-35616 : Int) else default)))))

private def g15_31 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (-17959 : Int) else default) else (if code == 2 then (31165 : Int) else default)) else (if code < 6 then (if code == 5 then (-44286 : Int) else default) else (if code < 7 then (if code == 6 then (31165 : Int) else default) else (if code == 7 then (-44286 : Int) else default)))) else (if code < 11 then (if code < 9 then (if code == 8 then (15809 : Int) else default) else (if code < 10 then (if code == 9 then (-11148 : Int) else default) else (if code == 10 then (12814 : Int) else default))) else (if code < 12 then (if code == 11 then (26256 : Int) else default) else (if code < 13 then (if code == 12 then (12814 : Int) else default) else (if code == 13 then (-8073 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-29715 : Int) else default) else (if code < 16 then (if code == 15 then (26256 : Int) else default) else (if code == 16 then (-29715 : Int) else default))) else (if code < 27 then (if code == 17 then (-15838 : Int) else default) else (if code < 28 then (if code == 27 then (-53218 : Int) else default) else (if code == 28 then (-20977 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-13442 : Int) else default) else (if code < 31 then (if code == 30 then (-20977 : Int) else default) else (if code == 31 then (50892 : Int) else default))) else (if code < 33 then (if code == 32 then (22454 : Int) else default) else (if code < 34 then (if code == 33 then (-13442 : Int) else default) else (if code == 34 then (22454 : Int) else default)))))

private def g15_32 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (22074 : Int) else default) else (if code < 2 then (if code == 1 then (3792 : Int) else default) else (if code == 2 then (11084 : Int) else default))) else (if code < 5 then (if code == 3 then (-3792 : Int) else default) else (if code < 6 then (if code == 5 then (-35896 : Int) else default) else (if code == 6 then (33836 : Int) else default)))) else (if code < 10 then (if code < 8 then (if code == 7 then (-35896 : Int) else default) else (if code < 9 then (if code == 8 then (-15456 : Int) else default) else (if code == 9 then (-6624 : Int) else default))) else (if code < 11 then (if code == 10 then (15068 : Int) else default) else (if code < 12 then (if code == 11 then (28510 : Int) else default) else (if code == 12 then (-15268 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (8924 : Int) else default) else (if code < 15 then (if code == 14 then (-7320 : Int) else default) else (if code == 15 then (-1826 : Int) else default))) else (if code < 17 then (if code == 16 then (-14904 : Int) else default) else (if code < 27 then (if code == 17 then (-44528 : Int) else default) else (if code == 27 then (-11490 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (-35616 : Int) else default) else (if code < 30 then (if code == 29 then (-13442 : Int) else default) else (if code == 30 then (-35616 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (22454 : Int) else default) else (if code == 32 then (42626 : Int) else default)) else (if code < 34 then (if code == 33 then (-13442 : Int) else default) else (if code == 34 then (19874 : Int) else default)))))

private def g15_33 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 5 then (if code < 2 then (if code == 0 then (-4266 : Int) else default) else (if code == 2 then (-14750 : Int) else default)) else (if code < 6 then (if code == 5 then (21310 : Int) else default) else (if code < 7 then (if code == 6 then (-14750 : Int) else default) else (if code == 7 then (21310 : Int) else default)))) else (if code < 12 then (if code < 10 then (if code == 9 then (5574 : Int) else default) else (if code < 11 then (if code == 10 then (-986 : Int) else default) else (if code == 11 then (-8854 : Int) else default))) else (if code < 13 then (if code == 12 then (-986 : Int) else default) else (if code < 14 then (if code == 13 then (-9176 : Int) else default) else (if code == 14 then (11148 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (-8854 : Int) else default) else (if code == 16 then (11148 : Int) else default)) else (if code < 27 then (if code == 17 then (17708 : Int) else default) else (if code < 28 then (if code == 27 then (11148 : Int) else default) else (if code == 28 then (11148 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (7868 : Int) else default) else (if code < 31 then (if code == 30 then (11148 : Int) else default) else (if code == 31 then (-13442 : Int) else default))) else (if code < 33 then (if code == 32 then (-13442 : Int) else default) else (if code < 34 then (if code == 33 then (7868 : Int) else default) else (if code == 34 then (-13442 : Int) else default)))))

private def g15_34 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (22074 : Int) else default) else (if code < 2 then (if code == 1 then (-3792 : Int) else default) else (if code == 2 then (33836 : Int) else default))) else (if code < 5 then (if code == 3 then (3792 : Int) else default) else (if code < 6 then (if code == 5 then (-35896 : Int) else default) else (if code == 6 then (11084 : Int) else default)))) else (if code < 10 then (if code < 8 then (if code == 7 then (-35896 : Int) else default) else (if code < 9 then (if code == 8 then (-15456 : Int) else default) else (if code == 9 then (-6624 : Int) else default))) else (if code < 11 then (if code == 10 then (-15268 : Int) else default) else (if code < 12 then (if code == 11 then (-1826 : Int) else default) else (if code == 12 then (15068 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (8924 : Int) else default) else (if code < 15 then (if code == 14 then (-14904 : Int) else default) else (if code == 15 then (28510 : Int) else default))) else (if code < 17 then (if code == 16 then (-7320 : Int) else default) else (if code < 27 then (if code == 17 then (-44528 : Int) else default) else (if code == 27 then (-11490 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (-35616 : Int) else default) else (if code < 30 then (if code == 29 then (-13442 : Int) else default) else (if code == 30 then (-35616 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (22454 : Int) else default) else (if code == 32 then (19874 : Int) else default)) else (if code < 34 then (if code == 33 then (-13442 : Int) else default) else (if code == 34 then (42626 : Int) else default)))))

private def pair15 (x y : Nat) : Int := match x with
  | 0 => g15_0 y
  | 1 => g15_1 y
  | 2 => g15_2 y
  | 3 => g15_3 y
  | 5 => g15_5 y
  | 6 => g15_6 y
  | 7 => g15_7 y
  | 8 => g15_8 y
  | 9 => g15_9 y
  | 10 => g15_10 y
  | 11 => g15_11 y
  | 12 => g15_12 y
  | 13 => g15_13 y
  | 14 => g15_14 y
  | 15 => g15_15 y
  | 16 => g15_16 y
  | 17 => g15_17 y
  | 27 => g15_27 y
  | 28 => g15_28 y
  | 29 => g15_29 y
  | 30 => g15_30 y
  | 31 => g15_31 y
  | 32 => g15_32 y
  | 33 => g15_33 y
  | 34 => g15_34 y
  | _ => 0

private def g16_0 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code == 0 then (7735 : Int) else default) else (if code < 6 then (if code == 2 then (-5473 : Int) else default) else (if code == 6 then (-24908 : Int) else default))) else (if code < 12 then (if code < 10 then (if code == 8 then (17173 : Int) else default) else (if code == 10 then (-14716 : Int) else default)) else (if code < 13 then (if code == 12 then (4719 : Int) else default) else (if code == 13 then (3016 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (754 : Int) else default) else (if code == 15 then (15470 : Int) else default)) else (if code < 27 then (if code == 17 then (-8489 : Int) else default) else (if code == 27 then (-17173 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (25662 : Int) else default) else (if code == 30 then (11700 : Int) else default)) else (if code < 33 then (if code == 31 then (-12454 : Int) else default) else (if code == 33 then (754 : Int) else default))))

private def g16_1 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code == 1 then (8426 : Int) else default) else (if code < 6 then (if code == 5 then (-8426 : Int) else default) else (if code == 6 then (-8426 : Int) else default))) else (if code < 10 then (if code == 8 then (8426 : Int) else default) else (if code < 12 then (if code == 10 then (25278 : Int) else default) else (if code == 12 then (8426 : Int) else default)))) else (if code < 17 then (if code < 14 then (if code == 13 then (-16852 : Int) else default) else (if code < 15 then (if code == 14 then (8426 : Int) else default) else (if code == 15 then (-33704 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 17 then (8426 : Int) else default) else (if code == 30 then (8426 : Int) else default)) else (if code < 32 then (if code == 31 then (-8426 : Int) else default) else (if code == 32 then (8426 : Int) else default))))

private def g16_2 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code == 0 then (-5473 : Int) else default) else (if code < 6 then (if code == 2 then (6604 : Int) else default) else (if code == 6 then (24908 : Int) else default))) else (if code < 12 then (if code < 10 then (if code == 8 then (-19435 : Int) else default) else (if code == 10 then (11323 : Int) else default)) else (if code < 13 then (if code == 12 then (-6981 : Int) else default) else (if code == 13 then (1508 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (377 : Int) else default) else (if code == 15 then (-10946 : Int) else default)) else (if code < 27 then (if code == 17 then (5096 : Int) else default) else (if code == 27 then (19435 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-24531 : Int) else default) else (if code == 30 then (-12831 : Int) else default)) else (if code < 33 then (if code == 31 then (12454 : Int) else default) else (if code == 33 then (377 : Int) else default))))

private def g16_5 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code == 1 then (-8426 : Int) else default) else (if code < 6 then (if code == 5 then (8426 : Int) else default) else (if code == 6 then (8426 : Int) else default))) else (if code < 10 then (if code == 8 then (-8426 : Int) else default) else (if code < 12 then (if code == 10 then (-25278 : Int) else default) else (if code == 12 then (-8426 : Int) else default)))) else (if code < 17 then (if code < 14 then (if code == 13 then (16852 : Int) else default) else (if code < 15 then (if code == 14 then (-8426 : Int) else default) else (if code == 15 then (33704 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 17 then (-8426 : Int) else default) else (if code == 30 then (-8426 : Int) else default)) else (if code < 32 then (if code == 31 then (8426 : Int) else default) else (if code == 32 then (-8426 : Int) else default))))

private def g16_6 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-24908 : Int) else default) else (if code == 1 then (-8426 : Int) else default)) else (if code < 5 then (if code == 2 then (24908 : Int) else default) else (if code == 5 then (8426 : Int) else default))) else (if code < 10 then (if code < 8 then (if code == 6 then (108058 : Int) else default) else (if code == 8 then (-83150 : Int) else default)) else (if code < 12 then (if code == 10 then (24538 : Int) else default) else (if code == 12 then (-33334 : Int) else default)))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (16852 : Int) else default) else (if code == 14 then (-8426 : Int) else default)) else (if code < 17 then (if code == 15 then (-16112 : Int) else default) else (if code == 17 then (16482 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (74724 : Int) else default) else (if code == 28 then (-99632 : Int) else default)) else (if code < 31 then (if code == 30 then (-58242 : Int) else default) else (if code < 32 then (if code == 31 then (58242 : Int) else default) else (if code == 32 then (-8426 : Int) else default)))))

private def g16_8 (code : Nat) : Int :=
  if code < 14 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (17173 : Int) else default) else (if code == 1 then (8426 : Int) else default)) else (if code < 5 then (if code == 2 then (-19435 : Int) else default) else (if code == 5 then (-8426 : Int) else default))) else (if code < 10 then (if code < 8 then (if code == 6 then (-83150 : Int) else default) else (if code == 8 then (65977 : Int) else default)) else (if code < 12 then (if code == 10 then (-9822 : Int) else default) else (if code < 13 then (if code == 12 then (28615 : Int) else default) else (if code == 13 then (-19868 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (7672 : Int) else default) else (if code == 15 then (642 : Int) else default)) else (if code < 27 then (if code == 17 then (-7993 : Int) else default) else (if code == 27 then (-57551 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (73970 : Int) else default) else (if code == 30 then (46542 : Int) else default)) else (if code < 32 then (if code == 31 then (-45788 : Int) else default) else (if code < 33 then (if code == 32 then (8426 : Int) else default) else (if code == 33 then (-754 : Int) else default)))))

private def g16_10 (code : Nat) : Int :=
  if code < 14 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-14716 : Int) else default) else (if code == 1 then (25278 : Int) else default)) else (if code < 5 then (if code == 2 then (11323 : Int) else default) else (if code == 5 then (-25278 : Int) else default))) else (if code < 10 then (if code < 8 then (if code == 6 then (24538 : Int) else default) else (if code == 8 then (-9822 : Int) else default)) else (if code < 12 then (if code == 10 then (104135 : Int) else default) else (if code < 13 then (if code == 12 then (15086 : Int) else default) else (if code == 13 then (-55080 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (24147 : Int) else default) else (if code == 15 then (-130544 : Int) else default)) else (if code < 27 then (if code == 17 then (41125 : Int) else default) else (if code == 27 then (35100 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-50947 : Int) else default) else (if code == 30 then (1501 : Int) else default)) else (if code < 32 then (if code == 31 then (-370 : Int) else default) else (if code < 33 then (if code == 32 then (25278 : Int) else default) else (if code == 33 then (-1131 : Int) else default)))))

private def g16_12 (code : Nat) : Int :=
  if code < 14 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (4719 : Int) else default) else (if code == 1 then (8426 : Int) else default)) else (if code < 5 then (if code == 2 then (-6981 : Int) else default) else (if code == 5 then (-8426 : Int) else default))) else (if code < 10 then (if code < 8 then (if code == 6 then (-33334 : Int) else default) else (if code == 8 then (28615 : Int) else default)) else (if code < 12 then (if code == 10 then (15086 : Int) else default) else (if code < 13 then (if code == 12 then (16161 : Int) else default) else (if code == 13 then (-19868 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (7672 : Int) else default) else (if code == 15 then (-24266 : Int) else default)) else (if code < 27 then (if code == 17 then (4461 : Int) else default) else (if code == 27 then (-20189 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (24154 : Int) else default) else (if code == 30 then (21634 : Int) else default)) else (if code < 32 then (if code == 31 then (-20880 : Int) else default) else (if code < 33 then (if code == 32 then (8426 : Int) else default) else (if code == 33 then (-754 : Int) else default)))))

private def g16_13 (code : Nat) : Int :=
  if code < 14 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (3016 : Int) else default) else (if code == 1 then (-16852 : Int) else default)) else (if code < 5 then (if code == 2 then (1508 : Int) else default) else (if code == 5 then (16852 : Int) else default))) else (if code < 10 then (if code < 8 then (if code == 6 then (16852 : Int) else default) else (if code == 8 then (-19868 : Int) else default)) else (if code < 12 then (if code == 10 then (-55080 : Int) else default) else (if code < 13 then (if code == 12 then (-19868 : Int) else default) else (if code == 13 then (39736 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-15344 : Int) else default) else (if code == 15 then (73440 : Int) else default)) else (if code < 27 then (if code == 17 then (-21376 : Int) else default) else (if code == 27 then (3016 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (1508 : Int) else default) else (if code == 30 then (-18360 : Int) else default)) else (if code < 32 then (if code == 31 then (16852 : Int) else default) else (if code < 33 then (if code == 32 then (-16852 : Int) else default) else (if code == 33 then (1508 : Int) else default)))))

private def g16_14 (code : Nat) : Int :=
  if code < 14 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (754 : Int) else default) else (if code == 1 then (8426 : Int) else default)) else (if code < 5 then (if code == 2 then (377 : Int) else default) else (if code == 5 then (-8426 : Int) else default))) else (if code < 10 then (if code < 8 then (if code == 6 then (-8426 : Int) else default) else (if code == 8 then (7672 : Int) else default)) else (if code < 12 then (if code == 10 then (24147 : Int) else default) else (if code < 13 then (if code == 12 then (7672 : Int) else default) else (if code == 13 then (-15344 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (8803 : Int) else default) else (if code == 15 then (-32196 : Int) else default)) else (if code < 27 then (if code == 17 then (7295 : Int) else default) else (if code == 27 then (754 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (377 : Int) else default) else (if code == 30 then (8049 : Int) else default)) else (if code < 32 then (if code == 31 then (-8426 : Int) else default) else (if code < 33 then (if code == 32 then (8426 : Int) else default) else (if code == 33 then (377 : Int) else default)))))

private def g16_15 (code : Nat) : Int :=
  if code < 14 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (15470 : Int) else default) else (if code == 1 then (-33704 : Int) else default)) else (if code < 5 then (if code == 2 then (-10946 : Int) else default) else (if code == 5 then (33704 : Int) else default))) else (if code < 10 then (if code < 8 then (if code == 6 then (-16112 : Int) else default) else (if code == 8 then (642 : Int) else default)) else (if code < 12 then (if code == 10 then (-130544 : Int) else default) else (if code < 13 then (if code == 12 then (-24266 : Int) else default) else (if code == 13 then (73440 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-32196 : Int) else default) else (if code == 15 then (165756 : Int) else default)) else (if code < 27 then (if code == 17 then (-50682 : Int) else default) else (if code == 27 then (-34346 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (51324 : Int) else default) else (if code == 30 then (-10304 : Int) else default)) else (if code < 32 then (if code == 31 then (8796 : Int) else default) else (if code < 33 then (if code == 32 then (-33704 : Int) else default) else (if code == 33 then (1508 : Int) else default)))))

private def g16_17 (code : Nat) : Int :=
  if code < 14 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-8489 : Int) else default) else (if code == 1 then (8426 : Int) else default)) else (if code < 5 then (if code == 2 then (5096 : Int) else default) else (if code == 5 then (-8426 : Int) else default))) else (if code < 10 then (if code < 8 then (if code == 6 then (16482 : Int) else default) else (if code == 8 then (-7993 : Int) else default)) else (if code < 12 then (if code == 10 then (41125 : Int) else default) else (if code < 13 then (if code == 12 then (4461 : Int) else default) else (if code == 13 then (-21376 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (7295 : Int) else default) else (if code == 15 then (-50682 : Int) else default)) else (if code < 27 then (if code == 17 then (18046 : Int) else default) else (if code == 27 then (16419 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-26039 : Int) else default) else (if code == 30 then (-2897 : Int) else default)) else (if code < 32 then (if code == 31 then (4028 : Int) else default) else (if code < 33 then (if code == 32 then (8426 : Int) else default) else (if code == 33 then (-1131 : Int) else default)))))

private def g16_27 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code == 0 then (-17173 : Int) else default) else (if code < 6 then (if code == 2 then (19435 : Int) else default) else (if code == 6 then (74724 : Int) else default))) else (if code < 12 then (if code < 10 then (if code == 8 then (-57551 : Int) else default) else (if code == 10 then (35100 : Int) else default)) else (if code < 13 then (if code == 12 then (-20189 : Int) else default) else (if code == 13 then (3016 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (754 : Int) else default) else (if code == 15 then (-34346 : Int) else default)) else (if code < 27 then (if code == 17 then (16419 : Int) else default) else (if code == 27 then (57551 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-73970 : Int) else default) else (if code == 30 then (-38116 : Int) else default)) else (if code < 33 then (if code == 31 then (37362 : Int) else default) else (if code == 33 then (754 : Int) else default))))

private def g16_28 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code == 0 then (25662 : Int) else default) else (if code < 6 then (if code == 2 then (-24531 : Int) else default) else (if code == 6 then (-99632 : Int) else default))) else (if code < 12 then (if code < 10 then (if code == 8 then (73970 : Int) else default) else (if code == 10 then (-50947 : Int) else default)) else (if code < 13 then (if code == 12 then (24154 : Int) else default) else (if code == 13 then (1508 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (377 : Int) else default) else (if code == 15 then (51324 : Int) else default)) else (if code < 27 then (if code == 17 then (-26039 : Int) else default) else (if code == 27 then (-73970 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (100009 : Int) else default) else (if code == 30 then (49439 : Int) else default)) else (if code < 33 then (if code == 31 then (-49816 : Int) else default) else (if code == 33 then (377 : Int) else default))))

private def g16_30 (code : Nat) : Int :=
  if code < 14 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (11700 : Int) else default) else (if code == 1 then (8426 : Int) else default)) else (if code < 5 then (if code == 2 then (-12831 : Int) else default) else (if code == 5 then (-8426 : Int) else default))) else (if code < 10 then (if code < 8 then (if code == 6 then (-58242 : Int) else default) else (if code == 8 then (46542 : Int) else default)) else (if code < 12 then (if code == 10 then (1501 : Int) else default) else (if code < 13 then (if code == 12 then (21634 : Int) else default) else (if code == 13 then (-18360 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (8049 : Int) else default) else (if code == 15 then (-10304 : Int) else default)) else (if code < 27 then (if code == 17 then (-2897 : Int) else default) else (if code == 27 then (-38116 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (49439 : Int) else default) else (if code == 30 then (33711 : Int) else default)) else (if code < 32 then (if code == 31 then (-33334 : Int) else default) else (if code < 33 then (if code == 32 then (8426 : Int) else default) else (if code == 33 then (-377 : Int) else default)))))

private def g16_31 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-12454 : Int) else default) else (if code == 1 then (-8426 : Int) else default)) else (if code < 5 then (if code == 2 then (12454 : Int) else default) else (if code == 5 then (8426 : Int) else default))) else (if code < 10 then (if code < 8 then (if code == 6 then (58242 : Int) else default) else (if code == 8 then (-45788 : Int) else default)) else (if code < 12 then (if code == 10 then (-370 : Int) else default) else (if code == 12 then (-20880 : Int) else default)))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (16852 : Int) else default) else (if code == 14 then (-8426 : Int) else default)) else (if code < 17 then (if code == 15 then (8796 : Int) else default) else (if code == 17 then (4028 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (37362 : Int) else default) else (if code == 28 then (-49816 : Int) else default)) else (if code < 31 then (if code == 30 then (-33334 : Int) else default) else (if code < 32 then (if code == 31 then (33334 : Int) else default) else (if code == 32 then (-8426 : Int) else default)))))

private def g16_32 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code == 1 then (8426 : Int) else default) else (if code < 6 then (if code == 5 then (-8426 : Int) else default) else (if code == 6 then (-8426 : Int) else default))) else (if code < 10 then (if code == 8 then (8426 : Int) else default) else (if code < 12 then (if code == 10 then (25278 : Int) else default) else (if code == 12 then (8426 : Int) else default)))) else (if code < 17 then (if code < 14 then (if code == 13 then (-16852 : Int) else default) else (if code < 15 then (if code == 14 then (8426 : Int) else default) else (if code == 15 then (-33704 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 17 then (8426 : Int) else default) else (if code == 30 then (8426 : Int) else default)) else (if code < 32 then (if code == 31 then (-8426 : Int) else default) else (if code == 32 then (8426 : Int) else default))))

private def g16_33 (code : Nat) : Int :=
  if code < 14 then (if code < 10 then (if code < 2 then (if code == 0 then (754 : Int) else default) else (if code < 8 then (if code == 2 then (377 : Int) else default) else (if code == 8 then (-754 : Int) else default))) else (if code < 12 then (if code == 10 then (-1131 : Int) else default) else (if code < 13 then (if code == 12 then (-754 : Int) else default) else (if code == 13 then (1508 : Int) else default)))) else (if code < 27 then (if code < 15 then (if code == 14 then (377 : Int) else default) else (if code < 17 then (if code == 15 then (1508 : Int) else default) else (if code == 17 then (-1131 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (754 : Int) else default) else (if code == 28 then (377 : Int) else default)) else (if code < 33 then (if code == 30 then (-377 : Int) else default) else (if code == 33 then (377 : Int) else default))))

private def pair16 (x y : Nat) : Int := match x with
  | 0 => g16_0 y
  | 1 => g16_1 y
  | 2 => g16_2 y
  | 5 => g16_5 y
  | 6 => g16_6 y
  | 8 => g16_8 y
  | 10 => g16_10 y
  | 12 => g16_12 y
  | 13 => g16_13 y
  | 14 => g16_14 y
  | 15 => g16_15 y
  | 17 => g16_17 y
  | 27 => g16_27 y
  | 28 => g16_28 y
  | 30 => g16_30 y
  | 31 => g16_31 y
  | 32 => g16_32 y
  | 33 => g16_33 y
  | _ => 0

private def g21_0 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (27122 : Int) else default) else (if code == 1 then (6880 : Int) else default)) else (if code < 6 then (if code == 3 then (-4774 : Int) else default) else (if code == 6 then (1358 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-11654 : Int) else default) else (if code == 9 then (-8986 : Int) else default)) else (if code < 12 then (if code == 11 then (-3814 : Int) else default) else (if code < 14 then (if code == 12 then (24104 : Int) else default) else (if code == 14 then (3018 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (17972 : Int) else default) else (if code == 16 then (9548 : Int) else default)) else (if code < 27 then (if code == 17 then (-34564 : Int) else default) else (if code < 28 then (if code == 27 then (11654 : Int) else default) else (if code == 28 then (-5734 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (1310 : Int) else default) else (if code == 30 then (1194 : Int) else default)) else (if code < 32 then (if code == 31 then (4774 : Int) else default) else (if code < 34 then (if code == 32 then (-4212 : Int) else default) else (if code == 34 then (9946 : Int) else default)))))

private def g21_1 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (6880 : Int) else default) else (if code == 1 then (33246 : Int) else default)) else (if code < 6 then (if code == 3 then (-10365 : Int) else default) else (if code == 6 then (-21584 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (8214 : Int) else default) else (if code == 9 then (-4302 : Int) else default)) else (if code < 12 then (if code == 11 then (-2578 : Int) else default) else (if code < 14 then (if code == 12 then (18115 : Int) else default) else (if code == 14 then (-870 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (18969 : Int) else default) else (if code == 16 then (-41460 : Int) else default)) else (if code < 27 then (if code == 17 then (16001 : Int) else default) else (if code < 28 then (if code == 27 then (-8214 : Int) else default) else (if code == 28 then (23308 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-11662 : Int) else default) else (if code == 30 then (46632 : Int) else default)) else (if code < 32 then (if code == 31 then (-10365 : Int) else default) else (if code < 34 then (if code == 32 then (-25032 : Int) else default) else (if code == 34 then (1724 : Int) else default)))))

private def g21_3 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-4774 : Int) else default) else (if code == 1 then (-10365 : Int) else default)) else (if code < 6 then (if code == 3 then (8229 : Int) else default) else (if code == 6 then (2136 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (1319 : Int) else default) else (if code == 9 then (-4774 : Int) else default)) else (if code < 12 then (if code == 11 then (-4774 : Int) else default) else (if code < 14 then (if code == 12 then (-3455 : Int) else default) else (if code == 14 then (-4774 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (6093 : Int) else default) else (if code == 16 then (4272 : Int) else default)) else (if code < 27 then (if code == 17 then (12186 : Int) else default) else (if code < 28 then (if code == 27 then (-1319 : Int) else default) else (if code == 28 then (7412 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-1319 : Int) else default) else (if code == 30 then (502 : Int) else default)) else (if code < 32 then (if code == 31 then (-1319 : Int) else default) else (if code < 34 then (if code == 32 then (-2638 : Int) else default) else (if code == 34 then (-4774 : Int) else default)))))

private def g21_6 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (1358 : Int) else default) else (if code == 1 then (-21584 : Int) else default)) else (if code < 6 then (if code == 3 then (2136 : Int) else default) else (if code == 6 then (20302 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-10830 : Int) else default) else (if code == 9 then (6482 : Int) else default)) else (if code < 12 then (if code == 11 then (6482 : Int) else default) else (if code < 14 then (if code == 12 then (-8618 : Int) else default) else (if code == 14 then (3066 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (-19874 : Int) else default) else (if code == 16 then (37188 : Int) else default)) else (if code < 27 then (if code == 17 then (-30354 : Int) else default) else (if code < 28 then (if code == 27 then (10830 : Int) else default) else (if code == 28 then (-29850 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (10830 : Int) else default) else (if code == 30 then (-41962 : Int) else default)) else (if code < 32 then (if code == 31 then (11684 : Int) else default) else (if code < 34 then (if code == 32 then (25076 : Int) else default) else (if code == 34 then (4774 : Int) else default)))))

private def g21_7 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-11654 : Int) else default) else (if code == 1 then (8214 : Int) else default)) else (if code < 6 then (if code == 3 then (1319 : Int) else default) else (if code == 6 then (-10830 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (10380 : Int) else default) else (if code == 9 then (-472 : Int) else default)) else (if code < 12 then (if code == 11 then (-2196 : Int) else default) else (if code < 14 then (if code == 12 then (-4295 : Int) else default) else (if code == 14 then (-3904 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (4399 : Int) else default) else (if code == 16 then (-23368 : Int) else default)) else (if code < 27 then (if code == 17 then (30735 : Int) else default) else (if code < 28 then (if code == 27 then (-10380 : Int) else default) else (if code == 28 then (18654 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-6932 : Int) else default) else (if code == 30 then (22970 : Int) else default)) else (if code < 32 then (if code == 31 then (-8229 : Int) else default) else (if code < 34 then (if code == 32 then (-12156 : Int) else default) else (if code == 34 then (-6498 : Int) else default)))))

private def g21_9 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-8986 : Int) else default) else (if code == 1 then (-4302 : Int) else default)) else (if code < 6 then (if code == 3 then (-4774 : Int) else default) else (if code == 6 then (6482 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-472 : Int) else default) else (if code == 9 then (13378 : Int) else default)) else (if code < 12 then (if code == 11 then (9930 : Int) else default) else (if code < 14 then (if code == 12 then (-15500 : Int) else default) else (if code == 14 then (6514 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (-26756 : Int) else default) else (if code == 16 then (9548 : Int) else default)) else (if code < 27 then (if code == 17 then (-9638 : Int) else default) else (if code < 28 then (if code == 27 then (472 : Int) else default) else (if code == 28 then (-19478 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (7368 : Int) else default) else (if code == 30 then (-24666 : Int) else default)) else (if code < 32 then (if code == 31 then (4774 : Int) else default) else (if code < 34 then (if code == 32 then (18152 : Int) else default) else (if code == 34 then (1326 : Int) else default)))))

private def g21_11 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-3814 : Int) else default) else (if code == 1 then (-2578 : Int) else default)) else (if code < 6 then (if code == 3 then (-4774 : Int) else default) else (if code == 6 then (6482 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-2196 : Int) else default) else (if code == 9 then (9930 : Int) else default)) else (if code < 12 then (if code == 11 then (8206 : Int) else default) else (if code < 14 then (if code == 12 then (-8604 : Int) else default) else (if code == 14 then (4790 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (-19860 : Int) else default) else (if code == 16 then (9548 : Int) else default)) else (if code < 27 then (if code == 17 then (-13086 : Int) else default) else (if code < 28 then (if code == 27 then (2196 : Int) else default) else (if code == 28 then (-17754 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (5644 : Int) else default) else (if code == 30 then (-19494 : Int) else default)) else (if code < 32 then (if code == 31 then (4774 : Int) else default) else (if code < 34 then (if code == 32 then (14704 : Int) else default) else (if code == 34 then (3050 : Int) else default)))))

private def g21_12 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (24104 : Int) else default) else (if code == 1 then (18115 : Int) else default)) else (if code < 6 then (if code == 3 then (-3455 : Int) else default) else (if code == 6 then (-8618 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-4295 : Int) else default) else (if code == 9 then (-15500 : Int) else default)) else (if code < 12 then (if code == 11 then (-8604 : Int) else default) else (if code < 14 then (if code == 12 then (32747 : Int) else default) else (if code == 14 then (-5188 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (34455 : Int) else default) else (if code == 16 then (-13820 : Int) else default)) else (if code < 27 then (if code == 17 then (-9444 : Int) else default) else (if code < 28 then (if code == 27 then (4295 : Int) else default) else (if code == 28 then (15514 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-9497 : Int) else default) else (if code == 30 then (34508 : Int) else default)) else (if code < 32 then (if code == 31 then (-3455 : Int) else default) else (if code < 34 then (if code == 32 then (-22410 : Int) else default) else (if code == 34 then (6896 : Int) else default)))))

private def g21_14 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (3018 : Int) else default) else (if code == 1 then (-870 : Int) else default)) else (if code < 6 then (if code == 3 then (-4774 : Int) else default) else (if code == 6 then (3066 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-3904 : Int) else default) else (if code == 9 then (6514 : Int) else default)) else (if code < 12 then (if code == 11 then (4790 : Int) else default) else (if code < 14 then (if code == 12 then (-5188 : Int) else default) else (if code == 14 then (8206 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (-13028 : Int) else default) else (if code == 16 then (9548 : Int) else default)) else (if code < 27 then (if code == 17 then (-18210 : Int) else default) else (if code < 28 then (if code == 27 then (3904 : Int) else default) else (if code == 28 then (-14338 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (7352 : Int) else default) else (if code == 30 then (-19494 : Int) else default)) else (if code < 32 then (if code == 31 then (4774 : Int) else default) else (if code < 34 then (if code == 32 then (11288 : Int) else default) else (if code == 34 then (3050 : Int) else default)))))

private def g21_15 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (17972 : Int) else default) else (if code == 1 then (18969 : Int) else default)) else (if code < 6 then (if code == 3 then (6093 : Int) else default) else (if code == 6 then (-19874 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (4399 : Int) else default) else (if code == 9 then (-26756 : Int) else default)) else (if code < 12 then (if code == 11 then (-19860 : Int) else default) else (if code < 14 then (if code == 12 then (34455 : Int) else default) else (if code == 14 then (-13028 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (56967 : Int) else default) else (if code == 16 then (-32916 : Int) else default)) else (if code < 27 then (if code == 17 then (26186 : Int) else default) else (if code < 28 then (if code == 27 then (-4399 : Int) else default) else (if code == 28 then (45866 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-18191 : Int) else default) else (if code == 30 then (63152 : Int) else default)) else (if code < 32 then (if code == 31 then (-13003 : Int) else default) else (if code < 34 then (if code == 32 then (-43214 : Int) else default) else (if code == 34 then (-2652 : Int) else default)))))

private def g21_16 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (9548 : Int) else default) else (if code == 1 then (-41460 : Int) else default)) else (if code < 6 then (if code == 3 then (4272 : Int) else default) else (if code == 6 then (37188 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-23368 : Int) else default) else (if code == 9 then (9548 : Int) else default)) else (if code < 12 then (if code == 11 then (9548 : Int) else default) else (if code < 14 then (if code == 12 then (-13820 : Int) else default) else (if code == 14 then (9548 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (-32916 : Int) else default) else (if code == 16 then (74376 : Int) else default)) else (if code < 27 then (if code == 17 then (-65832 : Int) else default) else (if code < 28 then (if code == 27 then (23368 : Int) else default) else (if code == 28 then (-56284 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (23368 : Int) else default) else (if code == 30 then (-83924 : Int) else default)) else (if code < 32 then (if code == 31 then (23368 : Int) else default) else (if code < 34 then (if code == 32 then (46736 : Int) else default) else (if code == 34 then (9548 : Int) else default)))))

private def g21_17 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-34564 : Int) else default) else (if code == 1 then (16001 : Int) else default)) else (if code < 6 then (if code == 3 then (12186 : Int) else default) else (if code == 6 then (-30354 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (30735 : Int) else default) else (if code == 9 then (-9638 : Int) else default)) else (if code < 12 then (if code == 11 then (-13086 : Int) else default) else (if code < 14 then (if code == 12 then (-9444 : Int) else default) else (if code == 14 then (-18210 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (26186 : Int) else default) else (if code == 16 then (-65832 : Int) else default)) else (if code < 27 then (if code == 17 then (100943 : Int) else default) else (if code < 28 then (if code == 27 then (-30735 : Int) else default) else (if code == 28 then (65098 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-23839 : Int) else default) else (if code == 30 then (74584 : Int) else default)) else (if code < 32 then (if code == 31 then (-26006 : Int) else default) else (if code < 34 then (if code == 32 then (-42554 : Int) else default) else (if code == 34 then (-22544 : Int) else default)))))

private def g21_27 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (11654 : Int) else default) else (if code == 1 then (-8214 : Int) else default)) else (if code < 6 then (if code == 3 then (-1319 : Int) else default) else (if code == 6 then (10830 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-10380 : Int) else default) else (if code == 9 then (472 : Int) else default)) else (if code < 12 then (if code == 11 then (2196 : Int) else default) else (if code < 14 then (if code == 12 then (4295 : Int) else default) else (if code == 14 then (3904 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (-4399 : Int) else default) else (if code == 16 then (23368 : Int) else default)) else (if code < 27 then (if code == 17 then (-30735 : Int) else default) else (if code < 28 then (if code == 27 then (10380 : Int) else default) else (if code == 28 then (-18654 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (6932 : Int) else default) else (if code == 30 then (-22970 : Int) else default)) else (if code < 32 then (if code == 31 then (8229 : Int) else default) else (if code < 34 then (if code == 32 then (12156 : Int) else default) else (if code == 34 then (6498 : Int) else default)))))

private def g21_28 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-5734 : Int) else default) else (if code == 1 then (23308 : Int) else default)) else (if code < 6 then (if code == 3 then (7412 : Int) else default) else (if code == 6 then (-29850 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (18654 : Int) else default) else (if code == 9 then (-19478 : Int) else default)) else (if code < 12 then (if code == 11 then (-17754 : Int) else default) else (if code < 14 then (if code == 12 then (15514 : Int) else default) else (if code == 14 then (-14338 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (45866 : Int) else default) else (if code == 16 then (-56284 : Int) else default)) else (if code < 27 then (if code == 17 then (65098 : Int) else default) else (if code < 28 then (if code == 27 then (-18654 : Int) else default) else (if code == 28 then (60218 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-22102 : Int) else default) else (if code == 30 then (75778 : Int) else default)) else (if code < 32 then (if code == 31 then (-21232 : Int) else default) else (if code < 34 then (if code == 32 then (-47620 : Int) else default) else (if code == 34 then (-12598 : Int) else default)))))

private def g21_29 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (1310 : Int) else default) else (if code == 1 then (-11662 : Int) else default)) else (if code < 6 then (if code == 3 then (-1319 : Int) else default) else (if code == 6 then (10830 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-6932 : Int) else default) else (if code == 9 then (7368 : Int) else default)) else (if code < 12 then (if code == 11 then (5644 : Int) else default) else (if code < 14 then (if code == 12 then (-9497 : Int) else default) else (if code == 14 then (7352 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (-18191 : Int) else default) else (if code == 16 then (23368 : Int) else default)) else (if code < 27 then (if code == 17 then (-23839 : Int) else default) else (if code < 28 then (if code == 27 then (6932 : Int) else default) else (if code == 28 then (-22102 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (10380 : Int) else default) else (if code == 30 then (-33314 : Int) else default)) else (if code < 32 then (if code == 31 then (8229 : Int) else default) else (if code < 34 then (if code == 32 then (19052 : Int) else default) else (if code == 34 then (3050 : Int) else default)))))

private def g21_30 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (1194 : Int) else default) else (if code == 1 then (46632 : Int) else default)) else (if code < 6 then (if code == 3 then (502 : Int) else default) else (if code == 6 then (-41962 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (22970 : Int) else default) else (if code == 9 then (-24666 : Int) else default)) else (if code < 12 then (if code == 11 then (-19494 : Int) else default) else (if code < 14 then (if code == 12 then (34508 : Int) else default) else (if code == 14 then (-19494 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (63152 : Int) else default) else (if code == 16 then (-83924 : Int) else default)) else (if code < 27 then (if code == 17 then (74584 : Int) else default) else (if code < 28 then (if code == 27 then (-22970 : Int) else default) else (if code == 28 then (75778 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-33314 : Int) else default) else (if code == 30 then (113762 : Int) else default)) else (if code < 32 then (if code == 31 then (-28142 : Int) else default) else (if code < 34 then (if code == 32 then (-66628 : Int) else default) else (if code == 34 then (-9150 : Int) else default)))))

private def g21_31 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (4774 : Int) else default) else (if code == 1 then (-10365 : Int) else default)) else (if code < 6 then (if code == 3 then (-1319 : Int) else default) else (if code == 6 then (11684 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-8229 : Int) else default) else (if code == 9 then (4774 : Int) else default)) else (if code < 12 then (if code == 11 then (4774 : Int) else default) else (if code < 14 then (if code == 12 then (-3455 : Int) else default) else (if code == 14 then (4774 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (-13003 : Int) else default) else (if code == 16 then (23368 : Int) else default)) else (if code < 27 then (if code == 17 then (-26006 : Int) else default) else (if code < 28 then (if code == 27 then (8229 : Int) else default) else (if code == 28 then (-21232 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (8229 : Int) else default) else (if code == 30 then (-28142 : Int) else default)) else (if code < 32 then (if code == 31 then (8229 : Int) else default) else (if code < 34 then (if code == 32 then (16458 : Int) else default) else (if code == 34 then (4774 : Int) else default)))))

private def g21_32 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-4212 : Int) else default) else (if code == 1 then (-25032 : Int) else default)) else (if code < 6 then (if code == 3 then (-2638 : Int) else default) else (if code == 6 then (25076 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-12156 : Int) else default) else (if code == 9 then (18152 : Int) else default)) else (if code < 12 then (if code == 11 then (14704 : Int) else default) else (if code < 14 then (if code == 12 then (-22410 : Int) else default) else (if code == 14 then (11288 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (-43214 : Int) else default) else (if code == 16 then (46736 : Int) else default)) else (if code < 27 then (if code == 17 then (-42554 : Int) else default) else (if code < 28 then (if code == 27 then (12156 : Int) else default) else (if code == 28 then (-47620 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (19052 : Int) else default) else (if code == 30 then (-66628 : Int) else default)) else (if code < 32 then (if code == 31 then (16458 : Int) else default) else (if code < 34 then (if code == 32 then (41520 : Int) else default) else (if code == 34 then (6100 : Int) else default)))))

private def g21_34 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (9946 : Int) else default) else (if code == 1 then (1724 : Int) else default)) else (if code < 6 then (if code == 3 then (-4774 : Int) else default) else (if code == 6 then (4774 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-6498 : Int) else default) else (if code == 9 then (1326 : Int) else default)) else (if code < 12 then (if code == 11 then (3050 : Int) else default) else (if code < 14 then (if code == 12 then (6896 : Int) else default) else (if code == 14 then (3050 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (-2652 : Int) else default) else (if code == 16 then (9548 : Int) else default)) else (if code < 27 then (if code == 17 then (-22544 : Int) else default) else (if code < 28 then (if code == 27 then (6498 : Int) else default) else (if code == 28 then (-12598 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (3050 : Int) else default) else (if code == 30 then (-9150 : Int) else default)) else (if code < 32 then (if code == 31 then (4774 : Int) else default) else (if code < 34 then (if code == 32 then (6100 : Int) else default) else (if code == 34 then (6498 : Int) else default)))))

private def pair21 (x y : Nat) : Int := match x with
  | 0 => g21_0 y
  | 1 => g21_1 y
  | 3 => g21_3 y
  | 6 => g21_6 y
  | 7 => g21_7 y
  | 9 => g21_9 y
  | 11 => g21_11 y
  | 12 => g21_12 y
  | 14 => g21_14 y
  | 15 => g21_15 y
  | 16 => g21_16 y
  | 17 => g21_17 y
  | 27 => g21_27 y
  | 28 => g21_28 y
  | 29 => g21_29 y
  | 30 => g21_30 y
  | 31 => g21_31 y
  | 32 => g21_32 y
  | 34 => g21_34 y
  | _ => 0

private def g22_0 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 6 then (if code < 1 then (if code == 0 then (48649 : Int) else default) else (if code == 1 then (1583 : Int) else default)) else (if code < 9 then (if code == 6 then (-22461 : Int) else default) else (if code == 9 then (33867 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 10 then (26903 : Int) else default) else (if code == 11 then (-49124 : Int) else default)) else (if code < 14 then (if code == 12 then (322 : Int) else default) else (if code == 14 then (8869 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (25795 : Int) else default) else (if code == 17 then (9625 : Int) else default)) else (if code < 29 then (if code == 28 then (43380 : Int) else default) else (if code == 29 then (6530 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (90094 : Int) else default) else (if code == 31 then (-36528 : Int) else default)) else (if code < 35 then (if code == 32 then (-20960 : Int) else default) else (if code == 35 then (-33867 : Int) else default))))

private def g22_1 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (1583 : Int) else default) else (if code == 1 then (23691 : Int) else default)) else (if code < 4 then (if code == 3 then (5057 : Int) else default) else (if code < 6 then (if code == 4 then (-5057 : Int) else default) else (if code == 6 then (-32335 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-4992 : Int) else default) else (if code == 10 then (-8797 : Int) else default)) else (if code < 12 then (if code == 11 then (14885 : Int) else default) else (if code < 13 then (if code == 12 then (18922 : Int) else default) else (if code == 13 then (-20228 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (5962 : Int) else default) else (if code == 15 then (-23671 : Int) else default)) else (if code < 27 then (if code == 17 then (30809 : Int) else default) else (if code < 28 then (if code == 27 then (-5057 : Int) else default) else (if code == 28 then (38814 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-22348 : Int) else default) else (if code < 31 then (if code == 30 then (21622 : Int) else default) else (if code == 31 then (-22012 : Int) else default))) else (if code < 33 then (if code == 32 then (-4314 : Int) else default) else (if code < 35 then (if code == 33 then (-15171 : Int) else default) else (if code == 35 then (10049 : Int) else default)))))

private def g22_3 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 1 then (5057 : Int) else default) else (if code == 3 then (5057 : Int) else default)) else (if code < 6 then (if code == 4 then (-5057 : Int) else default) else (if code == 6 then (-10114 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (15171 : Int) else default) else (if code == 10 then (-5057 : Int) else default)) else (if code < 12 then (if code == 11 then (15171 : Int) else default) else (if code < 13 then (if code == 12 then (5057 : Int) else default) else (if code == 13 then (-20228 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 14 then (-10114 : Int) else default) else (if code == 27 then (-5057 : Int) else default)) else (if code < 29 then (if code == 28 then (15171 : Int) else default) else (if code == 29 then (-5057 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (20228 : Int) else default) else (if code == 31 then (5057 : Int) else default)) else (if code < 33 then (if code == 32 then (-5057 : Int) else default) else (if code < 35 then (if code == 33 then (-15171 : Int) else default) else (if code == 35 then (-10114 : Int) else default)))))

private def g22_4 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 1 then (-5057 : Int) else default) else (if code == 3 then (-5057 : Int) else default)) else (if code < 6 then (if code == 4 then (5057 : Int) else default) else (if code == 6 then (10114 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-15171 : Int) else default) else (if code == 10 then (5057 : Int) else default)) else (if code < 12 then (if code == 11 then (-15171 : Int) else default) else (if code < 13 then (if code == 12 then (-5057 : Int) else default) else (if code == 13 then (20228 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 14 then (10114 : Int) else default) else (if code == 27 then (5057 : Int) else default)) else (if code < 29 then (if code == 28 then (-15171 : Int) else default) else (if code == 29 then (5057 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-20228 : Int) else default) else (if code == 31 then (-5057 : Int) else default)) else (if code < 33 then (if code == 32 then (5057 : Int) else default) else (if code < 35 then (if code == 33 then (15171 : Int) else default) else (if code == 35 then (10114 : Int) else default)))))

private def g22_6 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-22461 : Int) else default) else (if code == 1 then (-32335 : Int) else default)) else (if code < 4 then (if code == 3 then (-10114 : Int) else default) else (if code < 6 then (if code == 4 then (10114 : Int) else default) else (if code == 6 then (56475 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-23883 : Int) else default) else (if code == 10 then (3415 : Int) else default)) else (if code < 12 then (if code == 11 then (-12604 : Int) else default) else (if code < 13 then (if code == 12 then (-24140 : Int) else default) else (if code == 13 then (40456 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-2861 : Int) else default) else (if code == 15 then (20245 : Int) else default)) else (if code < 27 then (if code == 17 then (-37983 : Int) else default) else (if code < 28 then (if code == 27 then (10114 : Int) else default) else (if code == 28 then (-75024 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (24140 : Int) else default) else (if code < 31 then (if code == 30 then (-73328 : Int) else default) else (if code == 31 then (34568 : Int) else default))) else (if code < 33 then (if code == 32 then (12958 : Int) else default) else (if code < 35 then (if code == 33 then (30342 : Int) else default) else (if code == 35 then (13769 : Int) else default)))))

private def g22_9 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (33867 : Int) else default) else (if code == 1 then (-4992 : Int) else default)) else (if code < 4 then (if code == 3 then (15171 : Int) else default) else (if code < 6 then (if code == 4 then (-15171 : Int) else default) else (if code == 6 then (-23883 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (106788 : Int) else default) else (if code == 10 then (4992 : Int) else default)) else (if code < 12 then (if code == 11 then (18891 : Int) else default) else (if code < 13 then (if code == 12 then (-12237 : Int) else default) else (if code == 13 then (-60684 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-36801 : Int) else default) else (if code == 15 then (33081 : Int) else default)) else (if code < 27 then (if code == 17 then (-33867 : Int) else default) else (if code < 28 then (if code == 27 then (-15171 : Int) else default) else (if code == 28 then (45513 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (25941 : Int) else default) else (if code < 31 then (if code == 30 then (100224 : Int) else default) else (if code == 31 then (28875 : Int) else default))) else (if code < 33 then (if code == 32 then (-14385 : Int) else default) else (if code < 35 then (if code == 33 then (-45513 : Int) else default) else (if code == 35 then (-91617 : Int) else default)))))

private def g22_10 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (26903 : Int) else default) else (if code == 1 then (-8797 : Int) else default)) else (if code < 4 then (if code == 3 then (-5057 : Int) else default) else (if code < 6 then (if code == 4 then (5057 : Int) else default) else (if code == 6 then (3415 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (4992 : Int) else default) else (if code == 10 then (22389 : Int) else default)) else (if code < 12 then (if code == 11 then (-44239 : Int) else default) else (if code < 13 then (if code == 12 then (-4896 : Int) else default) else (if code == 13 then (20228 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (9366 : Int) else default) else (if code == 15 then (23237 : Int) else default)) else (if code < 27 then (if code == 17 then (-1021 : Int) else default) else (if code < 28 then (if code == 27 then (5057 : Int) else default) else (if code == 28 then (4566 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (8322 : Int) else default) else (if code < 31 then (if code == 30 then (35784 : Int) else default) else (if code == 31 then (-21368 : Int) else default))) else (if code < 33 then (if code == 32 then (-10580 : Int) else default) else (if code < 35 then (if code == 33 then (15171 : Int) else default) else (if code == 35 then (-10049 : Int) else default)))))

private def g22_11 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-49124 : Int) else default) else (if code == 1 then (14885 : Int) else default)) else (if code < 4 then (if code == 3 then (15171 : Int) else default) else (if code < 6 then (if code == 4 then (-15171 : Int) else default) else (if code == 6 then (-12604 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (18891 : Int) else default) else (if code == 10 then (-44239 : Int) else default)) else (if code < 12 then (if code == 11 then (106733 : Int) else default) else (if code < 13 then (if code == 12 then (7997 : Int) else default) else (if code == 13 then (-60684 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-35356 : Int) else default) else (if code == 15 then (-40878 : Int) else default)) else (if code < 27 then (if code == 17 then (-13490 : Int) else default) else (if code < 28 then (if code == 27 then (-15171 : Int) else default) else (if code == 28 then (-471 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-11423 : Int) else default) else (if code < 31 then (if code == 30 then (-54424 : Int) else default) else (if code == 31 then (57729 : Int) else default))) else (if code < 33 then (if code == 32 then (23869 : Int) else default) else (if code < 35 then (if code == 33 then (-45513 : Int) else default) else (if code == 35 then (-3720 : Int) else default)))))

private def g22_12 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (322 : Int) else default) else (if code == 1 then (18922 : Int) else default)) else (if code < 4 then (if code == 3 then (5057 : Int) else default) else (if code < 6 then (if code == 4 then (-5057 : Int) else default) else (if code == 6 then (-24140 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-12237 : Int) else default) else (if code == 10 then (-4896 : Int) else default)) else (if code < 12 then (if code == 11 then (7997 : Int) else default) else (if code < 13 then (if code == 12 then (25774 : Int) else default) else (if code == 13 then (-20228 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-3101 : Int) else default) else (if code == 15 then (-6852 : Int) else default)) else (if code < 27 then (if code == 17 then (27730 : Int) else default) else (if code < 28 then (if code == 27 then (-5057 : Int) else default) else (if code == 28 then (36210 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-32626 : Int) else default) else (if code < 31 then (if code == 30 then (41428 : Int) else default) else (if code == 31 then (-22834 : Int) else default))) else (if code < 33 then (if code == 32 then (-18922 : Int) else default) else (if code < 35 then (if code == 33 then (-15171 : Int) else default) else (if code == 35 then (17294 : Int) else default)))))

private def g22_13 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 1 then (-20228 : Int) else default) else (if code == 3 then (-20228 : Int) else default)) else (if code < 6 then (if code == 4 then (20228 : Int) else default) else (if code == 6 then (40456 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-60684 : Int) else default) else (if code == 10 then (20228 : Int) else default)) else (if code < 12 then (if code == 11 then (-60684 : Int) else default) else (if code < 13 then (if code == 12 then (-20228 : Int) else default) else (if code == 13 then (80912 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 14 then (40456 : Int) else default) else (if code == 27 then (20228 : Int) else default)) else (if code < 29 then (if code == 28 then (-60684 : Int) else default) else (if code == 29 then (20228 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-80912 : Int) else default) else (if code == 31 then (-20228 : Int) else default)) else (if code < 33 then (if code == 32 then (20228 : Int) else default) else (if code < 35 then (if code == 33 then (60684 : Int) else default) else (if code == 35 then (40456 : Int) else default)))))

private def g22_14 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (8869 : Int) else default) else (if code == 1 then (5962 : Int) else default)) else (if code < 4 then (if code == 3 then (-10114 : Int) else default) else (if code < 6 then (if code == 4 then (10114 : Int) else default) else (if code == 6 then (-2861 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-36801 : Int) else default) else (if code == 10 then (9366 : Int) else default)) else (if code < 12 then (if code == 11 then (-35356 : Int) else default) else (if code < 13 then (if code == 12 then (-3101 : Int) else default) else (if code == 13 then (40456 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (37606 : Int) else default) else (if code == 15 then (-20679 : Int) else default)) else (if code < 27 then (if code == 17 then (25693 : Int) else default) else (if code < 28 then (if code == 27 then (10114 : Int) else default) else (if code == 28 then (-5397 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (3101 : Int) else default) else (if code < 31 then (if code == 30 then (-34334 : Int) else default) else (if code == 31 then (-35059 : Int) else default))) else (if code < 33 then (if code == 32 then (13415 : Int) else default) else (if code < 35 then (if code == 33 then (30342 : Int) else default) else (if code == 35 then (26687 : Int) else default)))))

private def g22_15 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 6 then (if code < 1 then (if code == 0 then (25795 : Int) else default) else (if code == 1 then (-23671 : Int) else default)) else (if code < 9 then (if code == 6 then (20245 : Int) else default) else (if code == 9 then (33081 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 10 then (23237 : Int) else default) else (if code == 11 then (-40878 : Int) else default)) else (if code < 14 then (if code == 12 then (-6852 : Int) else default) else (if code == 14 then (-20679 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (61991 : Int) else default) else (if code == 17 then (-27965 : Int) else default)) else (if code < 29 then (if code == 28 then (-1302 : Int) else default) else (if code == 29 then (10278 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (79632 : Int) else default) else (if code == 31 then (4728 : Int) else default)) else (if code < 35 then (if code == 32 then (-34460 : Int) else default) else (if code == 35 then (-33081 : Int) else default))))

private def g22_17 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 6 then (if code < 1 then (if code == 0 then (9625 : Int) else default) else (if code == 1 then (30809 : Int) else default)) else (if code < 9 then (if code == 6 then (-37983 : Int) else default) else (if code == 9 then (-33867 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 10 then (-1021 : Int) else default) else (if code == 11 then (-13490 : Int) else default)) else (if code < 14 then (if code == 12 then (27730 : Int) else default) else (if code == 14 then (25693 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (-27965 : Int) else default) else (if code == 17 then (55159 : Int) else default)) else (if code < 29 then (if code == 28 then (47286 : Int) else default) else (if code == 29 then (-34582 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (28624 : Int) else default) else (if code == 31 then (-54138 : Int) else default)) else (if code < 35 then (if code == 32 then (-11432 : Int) else default) else (if code == 35 then (33867 : Int) else default))))

private def g22_27 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 1 then (-5057 : Int) else default) else (if code == 3 then (-5057 : Int) else default)) else (if code < 6 then (if code == 4 then (5057 : Int) else default) else (if code == 6 then (10114 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-15171 : Int) else default) else (if code == 10 then (5057 : Int) else default)) else (if code < 12 then (if code == 11 then (-15171 : Int) else default) else (if code < 13 then (if code == 12 then (-5057 : Int) else default) else (if code == 13 then (20228 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 14 then (10114 : Int) else default) else (if code == 27 then (5057 : Int) else default)) else (if code < 29 then (if code == 28 then (-15171 : Int) else default) else (if code == 29 then (5057 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-20228 : Int) else default) else (if code == 31 then (-5057 : Int) else default)) else (if code < 33 then (if code == 32 then (5057 : Int) else default) else (if code < 35 then (if code == 33 then (15171 : Int) else default) else (if code == 35 then (10114 : Int) else default)))))

private def g22_28 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (43380 : Int) else default) else (if code == 1 then (38814 : Int) else default)) else (if code < 4 then (if code == 3 then (15171 : Int) else default) else (if code < 6 then (if code == 4 then (-15171 : Int) else default) else (if code == 6 then (-75024 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (45513 : Int) else default) else (if code == 10 then (4566 : Int) else default)) else (if code < 12 then (if code == 11 then (-471 : Int) else default) else (if code < 13 then (if code == 12 then (36210 : Int) else default) else (if code == 13 then (-60684 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-5397 : Int) else default) else (if code == 15 then (-1302 : Int) else default)) else (if code < 27 then (if code == 17 then (47286 : Int) else default) else (if code < 28 then (if code == 27 then (-15171 : Int) else default) else (if code == 28 then (112536 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-36210 : Int) else default) else (if code < 31 then (if code == 30 then (148746 : Int) else default) else (if code == 31 then (-51852 : Int) else default))) else (if code < 33 then (if code == 32 then (-38814 : Int) else default) else (if code < 35 then (if code == 33 then (-45513 : Int) else default) else (if code == 35 then (-30342 : Int) else default)))))

private def g22_29 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (6530 : Int) else default) else (if code == 1 then (-22348 : Int) else default)) else (if code < 4 then (if code == 3 then (-5057 : Int) else default) else (if code < 6 then (if code == 4 then (5057 : Int) else default) else (if code == 6 then (24140 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (25941 : Int) else default) else (if code == 10 then (8322 : Int) else default)) else (if code < 12 then (if code == 11 then (-11423 : Int) else default) else (if code < 13 then (if code == 12 then (-32626 : Int) else default) else (if code == 13 then (20228 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (3101 : Int) else default) else (if code == 15 then (10278 : Int) else default)) else (if code < 27 then (if code == 17 then (-34582 : Int) else default) else (if code < 28 then (if code == 27 then (5057 : Int) else default) else (if code == 28 then (-36210 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (42904 : Int) else default) else (if code < 31 then (if code == 30 then (-38002 : Int) else default) else (if code == 31 then (26260 : Int) else default))) else (if code < 33 then (if code == 32 then (22348 : Int) else default) else (if code < 35 then (if code == 33 then (15171 : Int) else default) else (if code == 35 then (-30998 : Int) else default)))))

private def g22_30 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (90094 : Int) else default) else (if code == 1 then (21622 : Int) else default)) else (if code < 4 then (if code == 3 then (20228 : Int) else default) else (if code < 6 then (if code == 4 then (-20228 : Int) else default) else (if code == 6 then (-73328 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (100224 : Int) else default) else (if code == 10 then (35784 : Int) else default)) else (if code < 12 then (if code == 11 then (-54424 : Int) else default) else (if code < 13 then (if code == 12 then (41428 : Int) else default) else (if code == 13 then (-80912 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-34334 : Int) else default) else (if code == 15 then (79632 : Int) else default)) else (if code < 27 then (if code == 17 then (28624 : Int) else default) else (if code < 28 then (if code == 27 then (-20228 : Int) else default) else (if code == 28 then (148746 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-38002 : Int) else default) else (if code < 31 then (if code == 30 then (303796 : Int) else default) else (if code == 31 then (-64408 : Int) else default))) else (if code < 33 then (if code == 32 then (-99130 : Int) else default) else (if code < 35 then (if code == 33 then (-60684 : Int) else default) else (if code == 35 then (-79996 : Int) else default)))))

private def g22_31 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-36528 : Int) else default) else (if code == 1 then (-22012 : Int) else default)) else (if code < 4 then (if code == 3 then (5057 : Int) else default) else (if code < 6 then (if code == 4 then (-5057 : Int) else default) else (if code == 6 then (34568 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (28875 : Int) else default) else (if code == 10 then (-21368 : Int) else default)) else (if code < 12 then (if code == 11 then (57729 : Int) else default) else (if code < 13 then (if code == 12 then (-22834 : Int) else default) else (if code == 13 then (-20228 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-35059 : Int) else default) else (if code == 15 then (4728 : Int) else default)) else (if code < 27 then (if code == 17 then (-54138 : Int) else default) else (if code < 28 then (if code == 27 then (-5057 : Int) else default) else (if code == 28 then (-51852 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (26260 : Int) else default) else (if code < 31 then (if code == 30 then (-64408 : Int) else default) else (if code == 31 then (75506 : Int) else default))) else (if code < 33 then (if code == 32 then (22012 : Int) else default) else (if code < 35 then (if code == 33 then (-15171 : Int) else default) else (if code == 35 then (-23818 : Int) else default)))))

private def g22_32 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-20960 : Int) else default) else (if code == 1 then (-4314 : Int) else default)) else (if code < 4 then (if code == 3 then (-5057 : Int) else default) else (if code < 6 then (if code == 4 then (5057 : Int) else default) else (if code == 6 then (12958 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-14385 : Int) else default) else (if code == 10 then (-10580 : Int) else default)) else (if code < 12 then (if code == 11 then (23869 : Int) else default) else (if code < 13 then (if code == 12 then (-18922 : Int) else default) else (if code == 13 then (20228 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (13415 : Int) else default) else (if code == 15 then (-34460 : Int) else default)) else (if code < 27 then (if code == 17 then (-11432 : Int) else default) else (if code < 28 then (if code == 27 then (5057 : Int) else default) else (if code == 28 then (-38814 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (22348 : Int) else default) else (if code < 31 then (if code == 30 then (-99130 : Int) else default) else (if code == 31 then (22012 : Int) else default))) else (if code < 33 then (if code == 32 then (43068 : Int) else default) else (if code < 35 then (if code == 33 then (15171 : Int) else default) else (if code == 35 then (9328 : Int) else default)))))

private def g22_33 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 1 then (-15171 : Int) else default) else (if code == 3 then (-15171 : Int) else default)) else (if code < 6 then (if code == 4 then (15171 : Int) else default) else (if code == 6 then (30342 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-45513 : Int) else default) else (if code == 10 then (15171 : Int) else default)) else (if code < 12 then (if code == 11 then (-45513 : Int) else default) else (if code < 13 then (if code == 12 then (-15171 : Int) else default) else (if code == 13 then (60684 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 14 then (30342 : Int) else default) else (if code == 27 then (15171 : Int) else default)) else (if code < 29 then (if code == 28 then (-45513 : Int) else default) else (if code == 29 then (15171 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-60684 : Int) else default) else (if code == 31 then (-15171 : Int) else default)) else (if code < 33 then (if code == 32 then (15171 : Int) else default) else (if code < 35 then (if code == 33 then (45513 : Int) else default) else (if code == 35 then (30342 : Int) else default)))))

private def g22_35 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-33867 : Int) else default) else (if code == 1 then (10049 : Int) else default)) else (if code < 4 then (if code == 3 then (-10114 : Int) else default) else (if code < 6 then (if code == 4 then (10114 : Int) else default) else (if code == 6 then (13769 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-91617 : Int) else default) else (if code == 10 then (-10049 : Int) else default)) else (if code < 12 then (if code == 11 then (-3720 : Int) else default) else (if code < 13 then (if code == 12 then (17294 : Int) else default) else (if code == 13 then (40456 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (26687 : Int) else default) else (if code == 15 then (-33081 : Int) else default)) else (if code < 27 then (if code == 17 then (33867 : Int) else default) else (if code < 28 then (if code == 27 then (10114 : Int) else default) else (if code == 28 then (-30342 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-30998 : Int) else default) else (if code < 31 then (if code == 30 then (-79996 : Int) else default) else (if code == 31 then (-23818 : Int) else default))) else (if code < 33 then (if code == 32 then (9328 : Int) else default) else (if code < 35 then (if code == 33 then (30342 : Int) else default) else (if code == 35 then (81503 : Int) else default)))))

private def pair22 (x y : Nat) : Int := match x with
  | 0 => g22_0 y
  | 1 => g22_1 y
  | 3 => g22_3 y
  | 4 => g22_4 y
  | 6 => g22_6 y
  | 9 => g22_9 y
  | 10 => g22_10 y
  | 11 => g22_11 y
  | 12 => g22_12 y
  | 13 => g22_13 y
  | 14 => g22_14 y
  | 15 => g22_15 y
  | 17 => g22_17 y
  | 27 => g22_27 y
  | 28 => g22_28 y
  | 29 => g22_29 y
  | 30 => g22_30 y
  | 31 => g22_31 y
  | 32 => g22_32 y
  | 33 => g22_33 y
  | 35 => g22_35 y
  | _ => 0

private def g23_0 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (50589 : Int) else default) else (if code == 1 then (-17048 : Int) else default)) else (if code < 4 then (if code == 3 then (8565 : Int) else default) else (if code < 6 then (if code == 4 then (-27658 : Int) else default) else (if code == 6 then (5246 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (-12294 : Int) else default) else (if code == 9 then (14988 : Int) else default)) else (if code < 11 then (if code == 10 then (6071 : Int) else default) else (if code < 12 then (if code == 11 then (-11599 : Int) else default) else (if code == 12 then (29744 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 13 then (7928 : Int) else default) else (if code == 16 then (7400 : Int) else default)) else (if code < 27 then (if code == 17 then (-53705 : Int) else default) else (if code < 28 then (if code == 27 then (-7212 : Int) else default) else (if code == 28 then (30932 : Int) else default)))) else (if code < 33 then (if code < 30 then (if code == 29 then (-1978 : Int) else default) else (if code < 31 then (if code == 30 then (-28755 : Int) else default) else (if code == 31 then (17576 : Int) else default))) else (if code < 34 then (if code == 33 then (-13659 : Int) else default) else (if code < 35 then (if code == 34 then (675 : Int) else default) else (if code == 35 then (9293 : Int) else default)))))

private def g23_1 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-17048 : Int) else default) else (if code == 1 then (10080 : Int) else default)) else (if code < 4 then (if code == 3 then (6512 : Int) else default) else (if code < 6 then (if code == 4 then (6818 : Int) else default) else (if code == 6 then (-9762 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-7456 : Int) else default) else (if code == 10 then (94 : Int) else default)) else (if code < 12 then (if code == 11 then (738 : Int) else default) else (if code < 13 then (if code == 12 then (-8130 : Int) else default) else (if code == 13 then (-3850 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-3700 : Int) else default) else (if code == 17 then (19822 : Int) else default)) else (if code < 28 then (if code == 27 then (3794 : Int) else default) else (if code < 29 then (if code == 28 then (-3850 : Int) else default) else (if code == 29 then (6800 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (4730 : Int) else default) else (if code == 31 then (-9780 : Int) else default)) else (if code < 34 then (if code == 33 then (3662 : Int) else default) else (if code < 35 then (if code == 34 then (-1994 : Int) else default) else (if code == 35 then (-7062 : Int) else default)))))

private def g23_3 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (8565 : Int) else default) else (if code == 1 then (6512 : Int) else default)) else (if code < 4 then (if code == 3 then (23439 : Int) else default) else (if code < 6 then (if code == 4 then (-9194 : Int) else default) else (if code == 6 then (-19406 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (-11766 : Int) else default) else (if code == 9 then (-3324 : Int) else default)) else (if code < 11 then (if code == 10 then (6259 : Int) else default) else (if code < 12 then (if code == 11 then (-7973 : Int) else default) else (if code == 12 then (7600 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 13 then (-1850 : Int) else default) else (if code == 16 then (-1850 : Int) else default)) else (if code < 27 then (if code == 17 then (-5377 : Int) else default) else (if code < 28 then (if code == 27 then (2226 : Int) else default) else (if code == 28 then (21682 : Int) else default)))) else (if code < 33 then (if code < 30 then (if code == 29 then (15466 : Int) else default) else (if code < 31 then (if code == 30 then (-15333 : Int) else default) else (if code == 31 then (-6512 : Int) else default))) else (if code < 34 then (if code == 33 then (-4785 : Int) else default) else (if code < 35 then (if code == 34 then (-5763 : Int) else default) else (if code == 35 then (-8831 : Int) else default)))))

private def g23_4 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-27658 : Int) else default) else (if code == 1 then (6818 : Int) else default)) else (if code < 4 then (if code == 3 then (-9194 : Int) else default) else (if code < 6 then (if code == 4 then (17218 : Int) else default) else (if code == 6 then (144 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (8372 : Int) else default) else (if code == 9 then (-7382 : Int) else default)) else (if code < 11 then (if code == 10 then (-4204 : Int) else default) else (if code < 12 then (if code == 11 then (9050 : Int) else default) else (if code == 12 then (-17992 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 13 then (-3928 : Int) else default) else (if code == 16 then (-3700 : Int) else default)) else (if code < 27 then (if code == 17 then (27850 : Int) else default) else (if code < 28 then (if code == 27 then (3418 : Int) else default) else (if code == 28 then (-19088 : Int) else default)))) else (if code < 33 then (if code < 30 then (if code == 29 then (-300 : Int) else default) else (if code < 31 then (if code == 30 then (18142 : Int) else default) else (if code == 31 then (-7946 : Int) else default))) else (if code < 34 then (if code == 33 then (7886 : Int) else default) else (if code < 35 then (if code == 34 then (-942 : Int) else default) else (if code == 35 then (-4342 : Int) else default)))))

private def g23_6 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (5246 : Int) else default) else (if code == 1 then (-9762 : Int) else default)) else (if code < 4 then (if code == 3 then (-19406 : Int) else default) else (if code < 6 then (if code == 4 then (144 : Int) else default) else (if code == 6 then (21062 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (7316 : Int) else default) else (if code == 9 then (6574 : Int) else default)) else (if code < 11 then (if code == 10 then (-4298 : Int) else default) else (if code < 12 then (if code == 11 then (3712 : Int) else default) else (if code == 12 then (2506 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 13 then (3778 : Int) else default) else (if code == 16 then (3700 : Int) else default)) else (if code < 27 then (if code == 17 then (-9040 : Int) else default) else (if code < 28 then (if code == 27 then (-4076 : Int) else default) else (if code == 28 then (-12438 : Int) else default)))) else (if code < 33 then (if code < 30 then (if code == 29 then (-15988 : Int) else default) else (if code < 31 then (if code == 30 then (5488 : Int) else default) else (if code == 31 then (11190 : Int) else default))) else (if code < 34 then (if code == 33 then (1424 : Int) else default) else (if code < 35 then (if code == 34 then (6552 : Int) else default) else (if code == 35 then (11020 : Int) else default)))))

private def g23_7 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 4 then (if code < 3 then (if code == 0 then (-12294 : Int) else default) else (if code == 3 then (-11766 : Int) else default)) else (if code < 6 then (if code == 4 then (8372 : Int) else default) else (if code == 6 then (7316 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 7 then (8372 : Int) else default) else (if code == 10 then (-3922 : Int) else default)) else (if code < 12 then (if code == 11 then (3922 : Int) else default) else (if code == 12 then (-9428 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 13 then (-528 : Int) else default) else (if code == 17 then (13350 : Int) else default)) else (if code < 29 then (if code == 28 then (-15688 : Int) else default) else (if code == 29 then (-8900 : Int) else default))) else (if code < 33 then (if code < 31 then (if code == 30 then (13878 : Int) else default) else (if code == 31 then (-528 : Int) else default)) else (if code < 34 then (if code == 33 then (3922 : Int) else default) else (if code < 35 then (if code == 34 then (3922 : Int) else default) else (if code == 35 then (3922 : Int) else default)))))

private def g23_9 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (14988 : Int) else default) else (if code == 1 then (-7456 : Int) else default)) else (if code < 4 then (if code == 3 then (-3324 : Int) else default) else (if code < 6 then (if code == 4 then (-7382 : Int) else default) else (if code == 6 then (6574 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (7644 : Int) else default) else (if code == 10 then (94 : Int) else default)) else (if code < 12 then (if code == 11 then (-3926 : Int) else default) else (if code < 13 then (if code == 12 then (7288 : Int) else default) else (if code == 13 then (3850 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (3700 : Int) else default) else (if code == 17 then (-14950 : Int) else default)) else (if code < 28 then (if code == 27 then (-3606 : Int) else default) else (if code < 29 then (if code == 28 then (3850 : Int) else default) else (if code == 29 then (-6800 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-3888 : Int) else default) else (if code == 31 then (7156 : Int) else default)) else (if code < 34 then (if code == 33 then (-4038 : Int) else default) else (if code < 35 then (if code == 34 then (3588 : Int) else default) else (if code == 35 then (7438 : Int) else default)))))

private def g23_10 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (6071 : Int) else default) else (if code == 1 then (94 : Int) else default)) else (if code < 4 then (if code == 3 then (6259 : Int) else default) else (if code == 4 then (-4204 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-4298 : Int) else default) else (if code == 7 then (-3922 : Int) else default)) else (if code < 10 then (if code == 9 then (94 : Int) else default) else (if code < 11 then (if code == 10 then (2055 : Int) else default) else (if code == 11 then (-2337 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 12 then (4110 : Int) else default) else (if code == 17 then (-5883 : Int) else default)) else (if code < 28 then (if code == 27 then (94 : Int) else default) else (if code < 29 then (if code == 28 then (7844 : Int) else default) else (if code == 29 then (3922 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-6071 : Int) else default) else (if code == 31 then (-94 : Int) else default)) else (if code < 34 then (if code == 33 then (-2149 : Int) else default) else (if code < 35 then (if code == 34 then (-1773 : Int) else default) else (if code == 35 then (-1773 : Int) else default)))))

private def g23_11 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-11599 : Int) else default) else (if code == 1 then (738 : Int) else default)) else (if code < 4 then (if code == 3 then (-7973 : Int) else default) else (if code < 6 then (if code == 4 then (9050 : Int) else default) else (if code == 6 then (3712 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (3922 : Int) else default) else (if code == 9 then (-3926 : Int) else default)) else (if code < 11 then (if code == 10 then (-2337 : Int) else default) else (if code < 12 then (if code == 11 then (7901 : Int) else default) else (if code == 12 then (-7456 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 13 then (-1700 : Int) else default) else (if code == 16 then (-1850 : Int) else default)) else (if code < 27 then (if code == 17 then (8261 : Int) else default) else (if code < 28 then (if code == 27 then (1474 : Int) else default) else (if code == 28 then (-9544 : Int) else default)))) else (if code < 33 then (if code < 30 then (if code == 29 then (378 : Int) else default) else (if code < 31 then (if code == 30 then (7267 : Int) else default) else (if code == 31 then (-1038 : Int) else default))) else (if code < 34 then (if code == 33 then (4413 : Int) else default) else (if code < 35 then (if code == 34 then (-2159 : Int) else default) else (if code == 35 then (-2641 : Int) else default)))))

private def g23_12 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (29744 : Int) else default) else (if code == 1 then (-8130 : Int) else default)) else (if code < 4 then (if code == 3 then (7600 : Int) else default) else (if code < 6 then (if code == 4 then (-17992 : Int) else default) else (if code == 6 then (2506 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (-9428 : Int) else default) else (if code == 9 then (7288 : Int) else default)) else (if code < 11 then (if code == 10 then (4110 : Int) else default) else (if code < 12 then (if code == 11 then (-7456 : Int) else default) else (if code == 12 then (21581 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 13 then (4984 : Int) else default) else (if code == 16 then (3700 : Int) else default)) else (if code < 27 then (if code == 17 then (-33454 : Int) else default) else (if code < 28 then (if code == 27 then (-3512 : Int) else default) else (if code == 28 then (19088 : Int) else default)))) else (if code < 33 then (if code < 30 then (if code == 29 then (2412 : Int) else default) else (if code < 31 then (if code == 30 then (-22787 : Int) else default) else (if code == 31 then (10314 : Int) else default))) else (if code < 34 then (if code == 33 then (-7698 : Int) else default) else (if code < 35 then (if code == 34 then (145 : Int) else default) else (if code == 35 then (4154 : Int) else default)))))

private def g23_13 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (7928 : Int) else default) else (if code == 1 then (-3850 : Int) else default)) else (if code < 4 then (if code == 3 then (-1850 : Int) else default) else (if code < 6 then (if code == 4 then (-3928 : Int) else default) else (if code == 6 then (3778 : Int) else default)))) else (if code < 11 then (if code < 9 then (if code == 7 then (-528 : Int) else default) else (if code == 9 then (3850 : Int) else default)) else (if code < 12 then (if code == 11 then (-1700 : Int) else default) else (if code < 13 then (if code == 12 then (4984 : Int) else default) else (if code == 13 then (2528 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (1850 : Int) else default) else (if code == 17 then (-9134 : Int) else default)) else (if code < 28 then (if code == 27 then (-1850 : Int) else default) else (if code < 29 then (if code == 28 then (2000 : Int) else default) else (if code == 29 then (-2044 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-3962 : Int) else default) else (if code == 31 then (4078 : Int) else default)) else (if code < 34 then (if code == 33 then (-2000 : Int) else default) else (if code < 35 then (if code == 34 then (1550 : Int) else default) else (if code == 35 then (3550 : Int) else default)))))

private def g23_16 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (7400 : Int) else default) else (if code == 1 then (-3700 : Int) else default)) else (if code < 4 then (if code == 3 then (-1850 : Int) else default) else (if code == 4 then (-3700 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 6 then (3700 : Int) else default) else (if code == 9 then (3700 : Int) else default)) else (if code < 12 then (if code == 11 then (-1850 : Int) else default) else (if code < 13 then (if code == 12 then (3700 : Int) else default) else (if code == 13 then (1850 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (1850 : Int) else default) else (if code == 17 then (-7400 : Int) else default)) else (if code < 28 then (if code == 27 then (-1850 : Int) else default) else (if code < 29 then (if code == 28 then (1850 : Int) else default) else (if code == 29 then (-3700 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-1850 : Int) else default) else (if code == 31 then (3700 : Int) else default)) else (if code < 34 then (if code == 33 then (-1850 : Int) else default) else (if code < 35 then (if code == 34 then (1850 : Int) else default) else (if code == 35 then (3700 : Int) else default)))))

private def g23_17 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-53705 : Int) else default) else (if code == 1 then (19822 : Int) else default)) else (if code < 4 then (if code == 3 then (-5377 : Int) else default) else (if code < 6 then (if code == 4 then (27850 : Int) else default) else (if code == 6 then (-9040 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (13350 : Int) else default) else (if code == 9 then (-14950 : Int) else default)) else (if code < 11 then (if code == 10 then (-5883 : Int) else default) else (if code < 12 then (if code == 11 then (8261 : Int) else default) else (if code == 12 then (-33454 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 13 then (-9134 : Int) else default) else (if code == 16 then (-7400 : Int) else default)) else (if code < 27 then (if code == 17 then (61895 : Int) else default) else (if code < 28 then (if code == 27 then (7400 : Int) else default) else (if code == 28 then (-31082 : Int) else default)))) else (if code < 33 then (if code < 30 then (if code == 29 then (-734 : Int) else default) else (if code < 31 then (if code == 30 then (33821 : Int) else default) else (if code == 31 then (-21106 : Int) else default))) else (if code < 34 then (if code == 33 then (13433 : Int) else default) else (if code < 35 then (if code == 34 then (1219 : Int) else default) else (if code == 35 then (-8767 : Int) else default)))))

private def g23_27 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-7212 : Int) else default) else (if code == 1 then (3794 : Int) else default)) else (if code < 4 then (if code == 3 then (2226 : Int) else default) else (if code < 6 then (if code == 4 then (3418 : Int) else default) else (if code == 6 then (-4076 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-3606 : Int) else default) else (if code == 10 then (94 : Int) else default)) else (if code < 12 then (if code == 11 then (1474 : Int) else default) else (if code < 13 then (if code == 12 then (-3512 : Int) else default) else (if code == 13 then (-1850 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-1850 : Int) else default) else (if code == 17 then (7400 : Int) else default)) else (if code < 28 then (if code == 27 then (1944 : Int) else default) else (if code < 29 then (if code == 28 then (-1850 : Int) else default) else (if code == 29 then (3700 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (1662 : Int) else default) else (if code == 31 then (-3794 : Int) else default)) else (if code < 34 then (if code == 33 then (1662 : Int) else default) else (if code < 35 then (if code == 34 then (-1662 : Int) else default) else (if code == 35 then (-3512 : Int) else default)))))

private def g23_28 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (30932 : Int) else default) else (if code == 1 then (-3850 : Int) else default)) else (if code < 4 then (if code == 3 then (21682 : Int) else default) else (if code < 6 then (if code == 4 then (-19088 : Int) else default) else (if code == 6 then (-12438 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (-15688 : Int) else default) else (if code == 9 then (3850 : Int) else default)) else (if code < 11 then (if code == 10 then (7844 : Int) else default) else (if code < 12 then (if code == 11 then (-9544 : Int) else default) else (if code == 12 then (19088 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 13 then (2000 : Int) else default) else (if code == 16 then (1850 : Int) else default)) else (if code < 27 then (if code == 17 then (-31082 : Int) else default) else (if code < 28 then (if code == 27 then (-1850 : Int) else default) else (if code == 28 then (33376 : Int) else default)))) else (if code < 33 then (if code < 30 then (if code == 29 then (12588 : Int) else default) else (if code < 31 then (if code == 30 then (-25382 : Int) else default) else (if code == 31 then (3550 : Int) else default))) else (if code < 34 then (if code == 33 then (-9844 : Int) else default) else (if code < 35 then (if code == 34 then (-6294 : Int) else default) else (if code == 35 then (-4294 : Int) else default)))))

private def g23_29 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-1978 : Int) else default) else (if code == 1 then (6800 : Int) else default)) else (if code < 4 then (if code == 3 then (15466 : Int) else default) else (if code < 6 then (if code == 4 then (-300 : Int) else default) else (if code == 6 then (-15988 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (-8900 : Int) else default) else (if code == 9 then (-6800 : Int) else default)) else (if code < 11 then (if code == 10 then (3922 : Int) else default) else (if code < 12 then (if code == 11 then (378 : Int) else default) else (if code == 12 then (2412 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 13 then (-2044 : Int) else default) else (if code == 16 then (-3700 : Int) else default)) else (if code < 27 then (if code == 17 then (-734 : Int) else default) else (if code < 28 then (if code == 27 then (3700 : Int) else default) else (if code == 28 then (12588 : Int) else default)))) else (if code < 33 then (if code < 30 then (if code == 29 then (19756 : Int) else default) else (if code < 31 then (if code == 30 then (-12290 : Int) else default) else (if code == 31 then (-6944 : Int) else default))) else (if code < 34 then (if code == 33 then (-822 : Int) else default) else (if code < 35 then (if code == 34 then (-8822 : Int) else default) else (if code == 35 then (-11922 : Int) else default)))))

private def g23_30 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-28755 : Int) else default) else (if code == 1 then (4730 : Int) else default)) else (if code < 4 then (if code == 3 then (-15333 : Int) else default) else (if code < 6 then (if code == 4 then (18142 : Int) else default) else (if code == 6 then (5488 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (13878 : Int) else default) else (if code == 9 then (-3888 : Int) else default)) else (if code < 11 then (if code == 10 then (-6071 : Int) else default) else (if code < 12 then (if code == 11 then (7267 : Int) else default) else (if code == 12 then (-22787 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 13 then (-3962 : Int) else default) else (if code == 16 then (-1850 : Int) else default)) else (if code < 27 then (if code == 17 then (33821 : Int) else default) else (if code < 28 then (if code == 27 then (1662 : Int) else default) else (if code == 28 then (-25382 : Int) else default)))) else (if code < 33 then (if code < 30 then (if code == 29 then (-12290 : Int) else default) else (if code < 31 then (if code == 30 then (28932 : Int) else default) else (if code == 31 then (-6842 : Int) else default))) else (if code < 34 then (if code == 33 then (8109 : Int) else default) else (if code < 35 then (if code == 34 then (4266 : Int) else default) else (if code == 35 then (1807 : Int) else default)))))

private def g23_31 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (17576 : Int) else default) else (if code == 1 then (-9780 : Int) else default)) else (if code < 4 then (if code == 3 then (-6512 : Int) else default) else (if code < 6 then (if code == 4 then (-7946 : Int) else default) else (if code == 6 then (11190 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (-528 : Int) else default) else (if code == 9 then (7156 : Int) else default)) else (if code < 11 then (if code == 10 then (-94 : Int) else default) else (if code < 12 then (if code == 11 then (-1038 : Int) else default) else (if code == 12 then (10314 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 13 then (4078 : Int) else default) else (if code == 16 then (3700 : Int) else default)) else (if code < 27 then (if code == 17 then (-21106 : Int) else default) else (if code < 28 then (if code == 27 then (-3794 : Int) else default) else (if code == 28 then (3550 : Int) else default)))) else (if code < 33 then (if code < 30 then (if code == 29 then (-6944 : Int) else default) else (if code < 31 then (if code == 30 then (-6842 : Int) else default) else (if code == 31 then (10608 : Int) else default))) else (if code < 34 then (if code == 33 then (-3362 : Int) else default) else (if code < 35 then (if code == 34 then (2594 : Int) else default) else (if code == 35 then (7362 : Int) else default)))))

private def g23_33 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-13659 : Int) else default) else (if code == 1 then (3662 : Int) else default)) else (if code < 4 then (if code == 3 then (-4785 : Int) else default) else (if code < 6 then (if code == 4 then (7886 : Int) else default) else (if code == 6 then (1424 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (3922 : Int) else default) else (if code == 9 then (-4038 : Int) else default)) else (if code < 11 then (if code == 10 then (-2149 : Int) else default) else (if code < 12 then (if code == 11 then (4413 : Int) else default) else (if code == 12 then (-7698 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 13 then (-2000 : Int) else default) else (if code == 16 then (-1850 : Int) else default)) else (if code < 27 then (if code == 17 then (13433 : Int) else default) else (if code < 28 then (if code == 27 then (1662 : Int) else default) else (if code == 28 then (-9844 : Int) else default)))) else (if code < 33 then (if code < 30 then (if code == 29 then (-822 : Int) else default) else (if code < 31 then (if code == 30 then (8109 : Int) else default) else (if code == 31 then (-3362 : Int) else default))) else (if code < 34 then (if code == 33 then (4337 : Int) else default) else (if code < 35 then (if code == 34 then (35 : Int) else default) else (if code == 35 then (-1965 : Int) else default)))))

private def g23_34 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (675 : Int) else default) else (if code == 1 then (-1994 : Int) else default)) else (if code < 4 then (if code == 3 then (-5763 : Int) else default) else (if code < 6 then (if code == 4 then (-942 : Int) else default) else (if code == 6 then (6552 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (3922 : Int) else default) else (if code == 9 then (3588 : Int) else default)) else (if code < 11 then (if code == 10 then (-1773 : Int) else default) else (if code < 12 then (if code == 11 then (-2159 : Int) else default) else (if code == 12 then (145 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 13 then (1550 : Int) else default) else (if code == 16 then (1850 : Int) else default)) else (if code < 27 then (if code == 17 then (1219 : Int) else default) else (if code < 28 then (if code == 27 then (-1662 : Int) else default) else (if code == 28 then (-6294 : Int) else default)))) else (if code < 33 then (if code < 30 then (if code == 29 then (-8822 : Int) else default) else (if code < 31 then (if code == 30 then (4266 : Int) else default) else (if code == 31 then (2594 : Int) else default))) else (if code < 34 then (if code == 33 then (35 : Int) else default) else (if code < 35 then (if code == 34 then (5396 : Int) else default) else (if code == 35 then (6337 : Int) else default)))))

private def g23_35 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (9293 : Int) else default) else (if code == 1 then (-7062 : Int) else default)) else (if code < 4 then (if code == 3 then (-8831 : Int) else default) else (if code < 6 then (if code == 4 then (-4342 : Int) else default) else (if code == 6 then (11020 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (3922 : Int) else default) else (if code == 9 then (7438 : Int) else default)) else (if code < 11 then (if code == 10 then (-1773 : Int) else default) else (if code < 12 then (if code == 11 then (-2641 : Int) else default) else (if code == 12 then (4154 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 13 then (3550 : Int) else default) else (if code == 16 then (3700 : Int) else default)) else (if code < 27 then (if code == 17 then (-8767 : Int) else default) else (if code < 28 then (if code == 27 then (-3512 : Int) else default) else (if code == 28 then (-4294 : Int) else default)))) else (if code < 33 then (if code < 30 then (if code == 29 then (-11922 : Int) else default) else (if code < 31 then (if code == 30 then (1807 : Int) else default) else (if code == 31 then (7362 : Int) else default))) else (if code < 34 then (if code == 33 then (-1965 : Int) else default) else (if code < 35 then (if code == 34 then (6337 : Int) else default) else (if code == 35 then (9887 : Int) else default)))))

private def pair23 (x y : Nat) : Int := match x with
  | 0 => g23_0 y
  | 1 => g23_1 y
  | 3 => g23_3 y
  | 4 => g23_4 y
  | 6 => g23_6 y
  | 7 => g23_7 y
  | 9 => g23_9 y
  | 10 => g23_10 y
  | 11 => g23_11 y
  | 12 => g23_12 y
  | 13 => g23_13 y
  | 16 => g23_16 y
  | 17 => g23_17 y
  | 27 => g23_27 y
  | 28 => g23_28 y
  | 29 => g23_29 y
  | 30 => g23_30 y
  | 31 => g23_31 y
  | 33 => g23_33 y
  | 34 => g23_34 y
  | 35 => g23_35 y
  | _ => 0

private def g45_0 (code : Nat) : Int :=
  if code < 17 then (if code < 11 then (if code < 4 then (if code == 0 then (54 : Int) else default) else (if code < 9 then (if code == 4 then (-54 : Int) else default) else (if code == 9 then (108 : Int) else default))) else (if code < 15 then (if code < 14 then (if code == 11 then (-108 : Int) else default) else (if code == 14 then (54 : Int) else default)) else (if code < 16 then (if code == 15 then (-108 : Int) else default) else (if code == 16 then (54 : Int) else default)))) else (if code < 32 then (if code < 29 then (if code == 17 then (-108 : Int) else default) else (if code < 31 then (if code == 29 then (-54 : Int) else default) else (if code == 31 then (-216 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (162 : Int) else default) else (if code == 33 then (-54 : Int) else default)) else (if code < 35 then (if code == 34 then (162 : Int) else default) else (if code == 35 then (-108 : Int) else default))))

private def g45_1 (code : Nat) : Int :=
  if code < 28 then (if code < 14 then (if code < 3 then (if code == 1 then (2856 : Int) else default) else (if code < 11 then (if code == 3 then (-2856 : Int) else default) else (if code == 11 then (5712 : Int) else default))) else (if code < 15 then (if code == 14 then (-1428 : Int) else default) else (if code < 16 then (if code == 15 then (-5712 : Int) else default) else (if code == 16 then (1428 : Int) else default)))) else (if code < 32 then (if code < 29 then (if code == 28 then (-1428 : Int) else default) else (if code < 30 then (if code == 29 then (-1428 : Int) else default) else (if code == 30 then (1428 : Int) else default))) else (if code < 33 then (if code == 32 then (1428 : Int) else default) else (if code < 34 then (if code == 33 then (1428 : Int) else default) else (if code == 34 then (-1428 : Int) else default))))

private def g45_3 (code : Nat) : Int :=
  if code < 28 then (if code < 14 then (if code < 3 then (if code == 1 then (-2856 : Int) else default) else (if code < 11 then (if code == 3 then (2856 : Int) else default) else (if code == 11 then (-5712 : Int) else default))) else (if code < 15 then (if code == 14 then (1428 : Int) else default) else (if code < 16 then (if code == 15 then (5712 : Int) else default) else (if code == 16 then (-1428 : Int) else default)))) else (if code < 32 then (if code < 29 then (if code == 28 then (1428 : Int) else default) else (if code < 30 then (if code == 29 then (1428 : Int) else default) else (if code == 30 then (-1428 : Int) else default))) else (if code < 33 then (if code == 32 then (-1428 : Int) else default) else (if code < 34 then (if code == 33 then (-1428 : Int) else default) else (if code == 34 then (1428 : Int) else default))))

private def g45_4 (code : Nat) : Int :=
  if code < 17 then (if code < 11 then (if code < 4 then (if code == 0 then (-54 : Int) else default) else (if code < 9 then (if code == 4 then (54 : Int) else default) else (if code == 9 then (-108 : Int) else default))) else (if code < 15 then (if code < 14 then (if code == 11 then (108 : Int) else default) else (if code == 14 then (-54 : Int) else default)) else (if code < 16 then (if code == 15 then (108 : Int) else default) else (if code == 16 then (-54 : Int) else default)))) else (if code < 32 then (if code < 29 then (if code == 17 then (108 : Int) else default) else (if code < 31 then (if code == 29 then (54 : Int) else default) else (if code == 31 then (216 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (-162 : Int) else default) else (if code == 33 then (54 : Int) else default)) else (if code < 35 then (if code == 34 then (-162 : Int) else default) else (if code == 35 then (108 : Int) else default))))

private def g45_9 (code : Nat) : Int :=
  if code < 17 then (if code < 11 then (if code < 4 then (if code == 0 then (108 : Int) else default) else (if code < 9 then (if code == 4 then (-108 : Int) else default) else (if code == 9 then (266 : Int) else default))) else (if code < 15 then (if code < 14 then (if code == 11 then (-216 : Int) else default) else (if code == 14 then (58 : Int) else default)) else (if code < 16 then (if code == 15 then (-216 : Int) else default) else (if code == 16 then (58 : Int) else default)))) else (if code < 32 then (if code < 29 then (if code < 27 then (if code == 17 then (-216 : Int) else default) else (if code == 27 then (-200 : Int) else default)) else (if code < 31 then (if code == 29 then (-58 : Int) else default) else (if code == 31 then (-382 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (324 : Int) else default) else (if code == 33 then (-58 : Int) else default)) else (if code < 35 then (if code == 34 then (324 : Int) else default) else (if code == 35 then (-216 : Int) else default))))

private def g45_11 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-108 : Int) else default) else (if code == 1 then (5712 : Int) else default)) else (if code < 4 then (if code == 3 then (-5712 : Int) else default) else (if code == 4 then (108 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (-216 : Int) else default) else (if code == 11 then (11640 : Int) else default)) else (if code < 15 then (if code == 14 then (-2964 : Int) else default) else (if code < 16 then (if code == 15 then (-11208 : Int) else default) else (if code == 16 then (2748 : Int) else default))))) else (if code < 31 then (if code < 29 then (if code < 28 then (if code == 17 then (216 : Int) else default) else (if code == 28 then (-2856 : Int) else default)) else (if code < 30 then (if code == 29 then (-2748 : Int) else default) else (if code == 30 then (2856 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (432 : Int) else default) else (if code == 32 then (2532 : Int) else default)) else (if code < 34 then (if code == 33 then (2964 : Int) else default) else (if code < 35 then (if code == 34 then (-3180 : Int) else default) else (if code == 35 then (216 : Int) else default)))))

private def g45_14 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (54 : Int) else default) else (if code == 1 then (-1428 : Int) else default)) else (if code < 4 then (if code == 3 then (1428 : Int) else default) else (if code == 4 then (-54 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (58 : Int) else default) else (if code == 11 then (-2964 : Int) else default)) else (if code < 15 then (if code == 14 then (818 : Int) else default) else (if code < 16 then (if code == 15 then (2748 : Int) else default) else (if code == 16 then (-610 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (-108 : Int) else default) else (if code == 27 then (200 : Int) else default)) else (if code < 29 then (if code == 28 then (714 : Int) else default) else (if code < 30 then (if code == 29 then (610 : Int) else default) else (if code == 30 then (-714 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (-266 : Int) else default) else (if code == 32 then (-552 : Int) else default)) else (if code < 34 then (if code == 33 then (-818 : Int) else default) else (if code < 35 then (if code == 34 then (876 : Int) else default) else (if code == 35 then (-108 : Int) else default)))))

private def g45_15 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-108 : Int) else default) else (if code == 1 then (-5712 : Int) else default)) else (if code < 4 then (if code == 3 then (5712 : Int) else default) else (if code == 4 then (108 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (-216 : Int) else default) else (if code == 11 then (-11208 : Int) else default)) else (if code < 15 then (if code == 14 then (2748 : Int) else default) else (if code < 16 then (if code == 15 then (11640 : Int) else default) else (if code == 16 then (-2964 : Int) else default))))) else (if code < 31 then (if code < 29 then (if code < 28 then (if code == 17 then (216 : Int) else default) else (if code == 28 then (2856 : Int) else default)) else (if code < 30 then (if code == 29 then (2964 : Int) else default) else (if code == 30 then (-2856 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (432 : Int) else default) else (if code == 32 then (-3180 : Int) else default)) else (if code < 34 then (if code == 33 then (-2748 : Int) else default) else (if code < 35 then (if code == 34 then (2532 : Int) else default) else (if code == 35 then (216 : Int) else default)))))

private def g45_16 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (54 : Int) else default) else (if code == 1 then (1428 : Int) else default)) else (if code < 4 then (if code == 3 then (-1428 : Int) else default) else (if code == 4 then (-54 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (58 : Int) else default) else (if code == 11 then (2748 : Int) else default)) else (if code < 15 then (if code == 14 then (-610 : Int) else default) else (if code < 16 then (if code == 15 then (-2964 : Int) else default) else (if code == 16 then (818 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (-108 : Int) else default) else (if code == 27 then (200 : Int) else default)) else (if code < 29 then (if code == 28 then (-714 : Int) else default) else (if code < 30 then (if code == 29 then (-818 : Int) else default) else (if code == 30 then (714 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (-266 : Int) else default) else (if code == 32 then (876 : Int) else default)) else (if code < 34 then (if code == 33 then (610 : Int) else default) else (if code < 35 then (if code == 34 then (-552 : Int) else default) else (if code == 35 then (-108 : Int) else default)))))

private def g45_17 (code : Nat) : Int :=
  if code < 17 then (if code < 11 then (if code < 4 then (if code == 0 then (-108 : Int) else default) else (if code < 9 then (if code == 4 then (108 : Int) else default) else (if code == 9 then (-216 : Int) else default))) else (if code < 15 then (if code < 14 then (if code == 11 then (216 : Int) else default) else (if code == 14 then (-108 : Int) else default)) else (if code < 16 then (if code == 15 then (216 : Int) else default) else (if code == 16 then (-108 : Int) else default)))) else (if code < 32 then (if code < 29 then (if code == 17 then (216 : Int) else default) else (if code < 31 then (if code == 29 then (108 : Int) else default) else (if code == 31 then (432 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (-324 : Int) else default) else (if code == 33 then (108 : Int) else default)) else (if code < 35 then (if code == 34 then (-324 : Int) else default) else (if code == 35 then (216 : Int) else default))))

private def g45_27 (code : Nat) : Int :=
  if code < 27 then (if code < 14 then (if code == 9 then (-200 : Int) else default) else (if code < 16 then (if code == 14 then (200 : Int) else default) else (if code == 16 then (200 : Int) else default))) else (if code < 31 then (if code < 29 then (if code == 27 then (800 : Int) else default) else (if code == 29 then (-200 : Int) else default)) else (if code < 33 then (if code == 31 then (-200 : Int) else default) else (if code == 33 then (-200 : Int) else default)))

private def g45_28 (code : Nat) : Int :=
  if code < 28 then (if code < 14 then (if code < 3 then (if code == 1 then (-1428 : Int) else default) else (if code < 11 then (if code == 3 then (1428 : Int) else default) else (if code == 11 then (-2856 : Int) else default))) else (if code < 15 then (if code == 14 then (714 : Int) else default) else (if code < 16 then (if code == 15 then (2856 : Int) else default) else (if code == 16 then (-714 : Int) else default)))) else (if code < 32 then (if code < 29 then (if code == 28 then (714 : Int) else default) else (if code < 30 then (if code == 29 then (714 : Int) else default) else (if code == 30 then (-714 : Int) else default))) else (if code < 33 then (if code == 32 then (-714 : Int) else default) else (if code < 34 then (if code == 33 then (-714 : Int) else default) else (if code == 34 then (714 : Int) else default))))

private def g45_29 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-54 : Int) else default) else (if code == 1 then (-1428 : Int) else default)) else (if code < 4 then (if code == 3 then (1428 : Int) else default) else (if code == 4 then (54 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (-58 : Int) else default) else (if code == 11 then (-2748 : Int) else default)) else (if code < 15 then (if code == 14 then (610 : Int) else default) else (if code < 16 then (if code == 15 then (2964 : Int) else default) else (if code == 16 then (-818 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (108 : Int) else default) else (if code == 27 then (-200 : Int) else default)) else (if code < 29 then (if code == 28 then (714 : Int) else default) else (if code < 30 then (if code == 29 then (818 : Int) else default) else (if code == 30 then (-714 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (266 : Int) else default) else (if code == 32 then (-876 : Int) else default)) else (if code < 34 then (if code == 33 then (-610 : Int) else default) else (if code < 35 then (if code == 34 then (552 : Int) else default) else (if code == 35 then (108 : Int) else default)))))

private def g45_30 (code : Nat) : Int :=
  if code < 28 then (if code < 14 then (if code < 3 then (if code == 1 then (1428 : Int) else default) else (if code < 11 then (if code == 3 then (-1428 : Int) else default) else (if code == 11 then (2856 : Int) else default))) else (if code < 15 then (if code == 14 then (-714 : Int) else default) else (if code < 16 then (if code == 15 then (-2856 : Int) else default) else (if code == 16 then (714 : Int) else default)))) else (if code < 32 then (if code < 29 then (if code == 28 then (-714 : Int) else default) else (if code < 30 then (if code == 29 then (-714 : Int) else default) else (if code == 30 then (714 : Int) else default))) else (if code < 33 then (if code == 32 then (714 : Int) else default) else (if code < 34 then (if code == 33 then (714 : Int) else default) else (if code == 34 then (-714 : Int) else default))))

private def g45_31 (code : Nat) : Int :=
  if code < 17 then (if code < 11 then (if code < 4 then (if code == 0 then (-216 : Int) else default) else (if code < 9 then (if code == 4 then (216 : Int) else default) else (if code == 9 then (-382 : Int) else default))) else (if code < 15 then (if code < 14 then (if code == 11 then (432 : Int) else default) else (if code == 14 then (-266 : Int) else default)) else (if code < 16 then (if code == 15 then (432 : Int) else default) else (if code == 16 then (-266 : Int) else default)))) else (if code < 32 then (if code < 29 then (if code < 27 then (if code == 17 then (432 : Int) else default) else (if code == 27 then (-200 : Int) else default)) else (if code < 31 then (if code == 29 then (266 : Int) else default) else (if code == 31 then (914 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (-648 : Int) else default) else (if code == 33 then (266 : Int) else default)) else (if code < 35 then (if code == 34 then (-648 : Int) else default) else (if code == 35 then (432 : Int) else default))))

private def g45_32 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (162 : Int) else default) else (if code == 1 then (1428 : Int) else default)) else (if code < 4 then (if code == 3 then (-1428 : Int) else default) else (if code == 4 then (-162 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (324 : Int) else default) else (if code == 11 then (2532 : Int) else default)) else (if code < 15 then (if code == 14 then (-552 : Int) else default) else (if code < 16 then (if code == 15 then (-3180 : Int) else default) else (if code == 16 then (876 : Int) else default))))) else (if code < 31 then (if code < 29 then (if code < 28 then (if code == 17 then (-324 : Int) else default) else (if code == 28 then (-714 : Int) else default)) else (if code < 30 then (if code == 29 then (-876 : Int) else default) else (if code == 30 then (714 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-648 : Int) else default) else (if code == 32 then (1200 : Int) else default)) else (if code < 34 then (if code == 33 then (552 : Int) else default) else (if code < 35 then (if code == 34 then (-228 : Int) else default) else (if code == 35 then (-324 : Int) else default)))))

private def g45_33 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-54 : Int) else default) else (if code == 1 then (1428 : Int) else default)) else (if code < 4 then (if code == 3 then (-1428 : Int) else default) else (if code == 4 then (54 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (-58 : Int) else default) else (if code == 11 then (2964 : Int) else default)) else (if code < 15 then (if code == 14 then (-818 : Int) else default) else (if code < 16 then (if code == 15 then (-2748 : Int) else default) else (if code == 16 then (610 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (108 : Int) else default) else (if code == 27 then (-200 : Int) else default)) else (if code < 29 then (if code == 28 then (-714 : Int) else default) else (if code < 30 then (if code == 29 then (-610 : Int) else default) else (if code == 30 then (714 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (266 : Int) else default) else (if code == 32 then (552 : Int) else default)) else (if code < 34 then (if code == 33 then (818 : Int) else default) else (if code < 35 then (if code == 34 then (-876 : Int) else default) else (if code == 35 then (108 : Int) else default)))))

private def g45_34 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (162 : Int) else default) else (if code == 1 then (-1428 : Int) else default)) else (if code < 4 then (if code == 3 then (1428 : Int) else default) else (if code == 4 then (-162 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (324 : Int) else default) else (if code == 11 then (-3180 : Int) else default)) else (if code < 15 then (if code == 14 then (876 : Int) else default) else (if code < 16 then (if code == 15 then (2532 : Int) else default) else (if code == 16 then (-552 : Int) else default))))) else (if code < 31 then (if code < 29 then (if code < 28 then (if code == 17 then (-324 : Int) else default) else (if code == 28 then (714 : Int) else default)) else (if code < 30 then (if code == 29 then (552 : Int) else default) else (if code == 30 then (-714 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-648 : Int) else default) else (if code == 32 then (-228 : Int) else default)) else (if code < 34 then (if code == 33 then (-876 : Int) else default) else (if code < 35 then (if code == 34 then (1200 : Int) else default) else (if code == 35 then (-324 : Int) else default)))))

private def g45_35 (code : Nat) : Int :=
  if code < 17 then (if code < 11 then (if code < 4 then (if code == 0 then (-108 : Int) else default) else (if code < 9 then (if code == 4 then (108 : Int) else default) else (if code == 9 then (-216 : Int) else default))) else (if code < 15 then (if code < 14 then (if code == 11 then (216 : Int) else default) else (if code == 14 then (-108 : Int) else default)) else (if code < 16 then (if code == 15 then (216 : Int) else default) else (if code == 16 then (-108 : Int) else default)))) else (if code < 32 then (if code < 29 then (if code == 17 then (216 : Int) else default) else (if code < 31 then (if code == 29 then (108 : Int) else default) else (if code == 31 then (432 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (-324 : Int) else default) else (if code == 33 then (108 : Int) else default)) else (if code < 35 then (if code == 34 then (-324 : Int) else default) else (if code == 35 then (216 : Int) else default))))

private def pair45 (x y : Nat) : Int := match x with
  | 0 => g45_0 y
  | 1 => g45_1 y
  | 3 => g45_3 y
  | 4 => g45_4 y
  | 9 => g45_9 y
  | 11 => g45_11 y
  | 14 => g45_14 y
  | 15 => g45_15 y
  | 16 => g45_16 y
  | 17 => g45_17 y
  | 27 => g45_27 y
  | 28 => g45_28 y
  | 29 => g45_29 y
  | 30 => g45_30 y
  | 31 => g45_31 y
  | 32 => g45_32 y
  | 33 => g45_33 y
  | 34 => g45_34 y
  | 35 => g45_35 y
  | _ => 0

private def g46_0 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (499 : Int) else default) else (if code == 1 then (-763 : Int) else default)) else (if code < 4 then (if code == 3 then (87 : Int) else default) else (if code == 4 then (-7 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-117 : Int) else default) else (if code == 10 then (-60 : Int) else default)) else (if code < 12 then (if code == 11 then (-304 : Int) else default) else (if code < 13 then (if code == 12 then (60 : Int) else default) else (if code == 13 then (60 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (-347 : Int) else default) else (if code == 15 then (860 : Int) else default)) else (if code < 28 then (if code == 17 then (-520 : Int) else default) else (if code < 29 then (if code == 28 then (836 : Int) else default) else (if code == 29 then (-678 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (23 : Int) else default) else (if code == 31 then (-266 : Int) else default)) else (if code < 33 then (if code == 32 then (-97 : Int) else default) else (if code < 35 then (if code == 33 then (-289 : Int) else default) else (if code == 35 then (271 : Int) else default)))))

private def g46_1 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-763 : Int) else default) else (if code == 1 then (1851 : Int) else default)) else (if code < 4 then (if code == 3 then (-79 : Int) else default) else (if code == 4 then (-457 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (989 : Int) else default) else (if code == 10 then (20 : Int) else default)) else (if code < 12 then (if code == 11 then (592 : Int) else default) else (if code < 13 then (if code == 12 then (-20 : Int) else default) else (if code == 13 then (-20 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (675 : Int) else default) else (if code == 15 then (-2324 : Int) else default)) else (if code < 28 then (if code == 17 then (1192 : Int) else default) else (if code < 29 then (if code == 28 then (-1044 : Int) else default) else (if code == 29 then (1326 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (433 : Int) else default) else (if code == 31 then (226 : Int) else default)) else (if code < 33 then (if code == 32 then (473 : Int) else default) else (if code < 35 then (if code == 33 then (-207 : Int) else default) else (if code == 35 then (-631 : Int) else default)))))

private def g46_3 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (87 : Int) else default) else (if code < 3 then (if code == 1 then (-79 : Int) else default) else (if code == 3 then (111 : Int) else default))) else (if code < 14 then (if code < 9 then (if code == 4 then (-119 : Int) else default) else (if code == 9 then (119 : Int) else default)) else (if code < 15 then (if code == 14 then (-103 : Int) else default) else (if code == 15 then (-32 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code < 28 then (if code == 17 then (16 : Int) else default) else (if code == 28 then (412 : Int) else default)) else (if code < 30 then (if code == 29 then (-214 : Int) else default) else (if code == 30 then (111 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-206 : Int) else default) else (if code == 32 then (111 : Int) else default)) else (if code < 35 then (if code == 33 then (-317 : Int) else default) else (if code == 35 then (111 : Int) else default))))

private def g46_4 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-7 : Int) else default) else (if code == 1 then (-457 : Int) else default)) else (if code < 4 then (if code == 3 then (-119 : Int) else default) else (if code == 4 then (399 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-623 : Int) else default) else (if code == 10 then (40 : Int) else default)) else (if code < 12 then (if code == 11 then (-104 : Int) else default) else (if code < 13 then (if code == 12 then (-40 : Int) else default) else (if code == 13 then (-40 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (-41 : Int) else default) else (if code == 15 then (760 : Int) else default)) else (if code < 28 then (if code == 17 then (-320 : Int) else default) else (if code < 29 then (if code == 28 then (-388 : Int) else default) else (if code == 29 then (-66 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-383 : Int) else default) else (if code == 31 then (246 : Int) else default)) else (if code < 33 then (if code == 32 then (-303 : Int) else default) else (if code < 35 then (if code == 33 then (629 : Int) else default) else (if code == 35 then (65 : Int) else default)))))

private def g46_9 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-117 : Int) else default) else (if code == 1 then (989 : Int) else default)) else (if code < 4 then (if code == 3 then (119 : Int) else default) else (if code == 4 then (-623 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (1051 : Int) else default) else (if code == 10 then (-60 : Int) else default)) else (if code < 12 then (if code == 11 then (248 : Int) else default) else (if code < 13 then (if code == 12 then (60 : Int) else default) else (if code == 13 then (60 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (205 : Int) else default) else (if code == 15 then (-1476 : Int) else default)) else (if code < 28 then (if code == 17 then (648 : Int) else default) else (if code < 29 then (if code == 28 then (284 : Int) else default) else (if code == 29 then (394 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (607 : Int) else default) else (if code == 31 then (-266 : Int) else default)) else (if code < 33 then (if code == 32 then (487 : Int) else default) else (if code < 35 then (if code == 33 then (-873 : Int) else default) else (if code == 35 then (-249 : Int) else default)))))

private def g46_10 (code : Nat) : Int :=
  if code < 14 then (if code < 10 then (if code < 4 then (if code < 1 then (if code == 0 then (-60 : Int) else default) else (if code == 1 then (20 : Int) else default)) else (if code < 9 then (if code == 4 then (40 : Int) else default) else (if code == 9 then (-60 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 10 then (20 : Int) else default) else (if code == 11 then (40 : Int) else default)) else (if code < 13 then (if code == 12 then (-20 : Int) else default) else (if code == 13 then (-20 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (20 : Int) else default) else (if code == 15 then (-20 : Int) else default)) else (if code < 28 then (if code == 17 then (40 : Int) else default) else (if code == 28 then (-80 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 29 then (40 : Int) else default) else (if code == 30 then (-40 : Int) else default)) else (if code < 33 then (if code == 31 then (20 : Int) else default) else (if code == 33 then (60 : Int) else default))))

private def g46_11 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 4 then (if code < 1 then (if code == 0 then (-304 : Int) else default) else (if code == 1 then (592 : Int) else default)) else (if code < 9 then (if code == 4 then (-104 : Int) else default) else (if code == 9 then (248 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 10 then (40 : Int) else default) else (if code == 11 then (264 : Int) else default)) else (if code < 13 then (if code == 12 then (-40 : Int) else default) else (if code < 14 then (if code == 13 then (-40 : Int) else default) else (if code == 14 then (224 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (-776 : Int) else default) else (if code == 17 then (448 : Int) else default)) else (if code < 29 then (if code == 28 then (-344 : Int) else default) else (if code == 29 then (448 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (104 : Int) else default) else (if code == 31 then (40 : Int) else default)) else (if code < 33 then (if code == 32 then (184 : Int) else default) else (if code < 35 then (if code == 33 then (-64 : Int) else default) else (if code == 35 then (-184 : Int) else default)))))

private def g46_12 (code : Nat) : Int :=
  if code < 14 then (if code < 10 then (if code < 4 then (if code < 1 then (if code == 0 then (60 : Int) else default) else (if code == 1 then (-20 : Int) else default)) else (if code < 9 then (if code == 4 then (-40 : Int) else default) else (if code == 9 then (60 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 10 then (-20 : Int) else default) else (if code == 11 then (-40 : Int) else default)) else (if code < 13 then (if code == 12 then (20 : Int) else default) else (if code == 13 then (20 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-20 : Int) else default) else (if code == 15 then (20 : Int) else default)) else (if code < 28 then (if code == 17 then (-40 : Int) else default) else (if code == 28 then (80 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 29 then (-40 : Int) else default) else (if code == 30 then (40 : Int) else default)) else (if code < 33 then (if code == 31 then (-20 : Int) else default) else (if code == 33 then (-60 : Int) else default))))

private def g46_13 (code : Nat) : Int :=
  if code < 14 then (if code < 10 then (if code < 4 then (if code < 1 then (if code == 0 then (60 : Int) else default) else (if code == 1 then (-20 : Int) else default)) else (if code < 9 then (if code == 4 then (-40 : Int) else default) else (if code == 9 then (60 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 10 then (-20 : Int) else default) else (if code == 11 then (-40 : Int) else default)) else (if code < 13 then (if code == 12 then (20 : Int) else default) else (if code == 13 then (20 : Int) else default)))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-20 : Int) else default) else (if code == 15 then (20 : Int) else default)) else (if code < 28 then (if code == 17 then (-40 : Int) else default) else (if code == 28 then (80 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 29 then (-40 : Int) else default) else (if code == 30 then (40 : Int) else default)) else (if code < 33 then (if code == 31 then (-20 : Int) else default) else (if code == 33 then (-60 : Int) else default))))

private def g46_14 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-347 : Int) else default) else (if code == 1 then (675 : Int) else default)) else (if code < 4 then (if code == 3 then (-103 : Int) else default) else (if code == 4 then (-41 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (205 : Int) else default) else (if code == 10 then (20 : Int) else default)) else (if code < 12 then (if code == 11 then (224 : Int) else default) else (if code < 13 then (if code == 12 then (-20 : Int) else default) else (if code == 13 then (-20 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (307 : Int) else default) else (if code == 15 then (-756 : Int) else default)) else (if code < 28 then (if code == 17 then (408 : Int) else default) else (if code < 29 then (if code == 28 then (-676 : Int) else default) else (if code == 29 then (614 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (41 : Int) else default) else (if code == 31 then (226 : Int) else default)) else (if code < 33 then (if code == 32 then (81 : Int) else default) else (if code < 35 then (if code == 33 then (185 : Int) else default) else (if code == 35 then (-287 : Int) else default)))))

private def g46_15 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (860 : Int) else default) else (if code == 1 then (-2324 : Int) else default)) else (if code < 4 then (if code == 3 then (-32 : Int) else default) else (if code == 4 then (760 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-1476 : Int) else default) else (if code == 10 then (-20 : Int) else default)) else (if code < 12 then (if code == 11 then (-776 : Int) else default) else (if code < 13 then (if code == 12 then (20 : Int) else default) else (if code == 13 then (20 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (-756 : Int) else default) else (if code == 15 then (3092 : Int) else default)) else (if code < 28 then (if code == 17 then (-1576 : Int) else default) else (if code < 29 then (if code == 28 then (816 : Int) else default) else (if code == 29 then (-1480 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-728 : Int) else default) else (if code == 31 then (-20 : Int) else default)) else (if code < 33 then (if code == 32 then (-768 : Int) else default) else (if code < 35 then (if code == 33 then (708 : Int) else default) else (if code == 35 then (704 : Int) else default)))))

private def g46_17 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-520 : Int) else default) else (if code == 1 then (1192 : Int) else default)) else (if code < 4 then (if code == 3 then (16 : Int) else default) else (if code == 4 then (-320 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (648 : Int) else default) else (if code == 10 then (40 : Int) else default)) else (if code < 12 then (if code == 11 then (448 : Int) else default) else (if code < 13 then (if code == 12 then (-40 : Int) else default) else (if code == 13 then (-40 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (408 : Int) else default) else (if code == 15 then (-1576 : Int) else default)) else (if code < 28 then (if code == 17 then (848 : Int) else default) else (if code < 29 then (if code == 28 then (-528 : Int) else default) else (if code == 29 then (800 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (304 : Int) else default) else (if code == 31 then (40 : Int) else default)) else (if code < 33 then (if code == 32 then (384 : Int) else default) else (if code < 35 then (if code == 33 then (-264 : Int) else default) else (if code == 35 then (-352 : Int) else default)))))

private def g46_28 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (836 : Int) else default) else (if code == 1 then (-1044 : Int) else default)) else (if code < 4 then (if code == 3 then (412 : Int) else default) else (if code == 4 then (-388 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (284 : Int) else default) else (if code == 10 then (-80 : Int) else default)) else (if code < 12 then (if code == 11 then (-344 : Int) else default) else (if code < 13 then (if code == 12 then (80 : Int) else default) else (if code == 13 then (80 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (-676 : Int) else default) else (if code == 15 then (816 : Int) else default)) else (if code < 28 then (if code == 17 then (-528 : Int) else default) else (if code < 29 then (if code == 28 then (2152 : Int) else default) else (if code == 29 then (-1352 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (388 : Int) else default) else (if code == 31 then (-904 : Int) else default)) else (if code < 33 then (if code == 32 then (228 : Int) else default) else (if code < 35 then (if code == 33 then (-1292 : Int) else default) else (if code == 35 then (596 : Int) else default)))))

private def g46_29 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-678 : Int) else default) else (if code == 1 then (1326 : Int) else default)) else (if code < 4 then (if code == 3 then (-214 : Int) else default) else (if code == 4 then (-66 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (394 : Int) else default) else (if code == 10 then (40 : Int) else default)) else (if code < 12 then (if code == 11 then (448 : Int) else default) else (if code < 13 then (if code == 12 then (-40 : Int) else default) else (if code == 13 then (-40 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (614 : Int) else default) else (if code == 15 then (-1480 : Int) else default)) else (if code < 28 then (if code == 17 then (800 : Int) else default) else (if code < 29 then (if code == 28 then (-1352 : Int) else default) else (if code == 29 then (1236 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (74 : Int) else default) else (if code == 31 then (452 : Int) else default)) else (if code < 33 then (if code == 32 then (154 : Int) else default) else (if code < 35 then (if code == 33 then (378 : Int) else default) else (if code == 35 then (-582 : Int) else default)))))

private def g46_30 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (23 : Int) else default) else (if code == 1 then (433 : Int) else default)) else (if code < 4 then (if code == 3 then (111 : Int) else default) else (if code == 4 then (-383 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (607 : Int) else default) else (if code == 10 then (-40 : Int) else default)) else (if code < 12 then (if code == 11 then (104 : Int) else default) else (if code < 13 then (if code == 12 then (40 : Int) else default) else (if code == 13 then (40 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (41 : Int) else default) else (if code == 15 then (-728 : Int) else default)) else (if code < 28 then (if code == 17 then (304 : Int) else default) else (if code < 29 then (if code == 28 then (388 : Int) else default) else (if code == 29 then (74 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (375 : Int) else default) else (if code == 31 then (-246 : Int) else default)) else (if code < 33 then (if code == 32 then (295 : Int) else default) else (if code < 35 then (if code == 33 then (-621 : Int) else default) else (if code == 35 then (-73 : Int) else default)))))

private def g46_31 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-266 : Int) else default) else (if code == 1 then (226 : Int) else default)) else (if code < 4 then (if code == 3 then (-206 : Int) else default) else (if code == 4 then (246 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-266 : Int) else default) else (if code == 10 then (20 : Int) else default)) else (if code < 12 then (if code == 11 then (40 : Int) else default) else (if code < 13 then (if code == 12 then (-20 : Int) else default) else (if code == 13 then (-20 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (226 : Int) else default) else (if code == 15 then (-20 : Int) else default)) else (if code < 28 then (if code == 17 then (40 : Int) else default) else (if code < 29 then (if code == 28 then (-904 : Int) else default) else (if code == 29 then (452 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-246 : Int) else default) else (if code == 31 then (432 : Int) else default)) else (if code < 33 then (if code == 32 then (-206 : Int) else default) else (if code < 35 then (if code == 33 then (678 : Int) else default) else (if code == 35 then (-206 : Int) else default)))))

private def g46_32 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-97 : Int) else default) else (if code == 1 then (473 : Int) else default)) else (if code < 4 then (if code == 3 then (111 : Int) else default) else (if code == 4 then (-303 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (487 : Int) else default) else (if code == 11 then (184 : Int) else default)) else (if code < 15 then (if code == 14 then (81 : Int) else default) else (if code == 15 then (-768 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code < 28 then (if code == 17 then (384 : Int) else default) else (if code == 28 then (228 : Int) else default)) else (if code < 30 then (if code == 29 then (154 : Int) else default) else (if code == 30 then (295 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-206 : Int) else default) else (if code == 32 then (295 : Int) else default)) else (if code < 35 then (if code == 33 then (-501 : Int) else default) else (if code == 35 then (-73 : Int) else default))))

private def g46_33 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-289 : Int) else default) else (if code == 1 then (-207 : Int) else default)) else (if code < 4 then (if code == 3 then (-317 : Int) else default) else (if code == 4 then (629 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-873 : Int) else default) else (if code == 10 then (60 : Int) else default)) else (if code < 12 then (if code == 11 then (-64 : Int) else default) else (if code < 13 then (if code == 12 then (-60 : Int) else default) else (if code == 13 then (-60 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (185 : Int) else default) else (if code == 15 then (708 : Int) else default)) else (if code < 28 then (if code == 17 then (-264 : Int) else default) else (if code < 29 then (if code == 28 then (-1292 : Int) else default) else (if code == 29 then (378 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-621 : Int) else default) else (if code == 31 then (678 : Int) else default)) else (if code < 33 then (if code == 32 then (-501 : Int) else default) else (if code < 35 then (if code == 33 then (1299 : Int) else default) else (if code == 35 then (-133 : Int) else default)))))

private def g46_35 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (271 : Int) else default) else (if code == 1 then (-631 : Int) else default)) else (if code < 4 then (if code == 3 then (111 : Int) else default) else (if code == 4 then (65 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (-249 : Int) else default) else (if code == 11 then (-184 : Int) else default)) else (if code < 15 then (if code == 14 then (-287 : Int) else default) else (if code == 15 then (704 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code < 28 then (if code == 17 then (-352 : Int) else default) else (if code == 28 then (596 : Int) else default)) else (if code < 30 then (if code == 29 then (-582 : Int) else default) else (if code == 30 then (-73 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-206 : Int) else default) else (if code == 32 then (-73 : Int) else default)) else (if code < 35 then (if code == 33 then (-133 : Int) else default) else (if code == 35 then (295 : Int) else default))))

private def pair46 (x y : Nat) : Int := match x with
  | 0 => g46_0 y
  | 1 => g46_1 y
  | 3 => g46_3 y
  | 4 => g46_4 y
  | 9 => g46_9 y
  | 10 => g46_10 y
  | 11 => g46_11 y
  | 12 => g46_12 y
  | 13 => g46_13 y
  | 14 => g46_14 y
  | 15 => g46_15 y
  | 17 => g46_17 y
  | 28 => g46_28 y
  | 29 => g46_29 y
  | 30 => g46_30 y
  | 31 => g46_31 y
  | 32 => g46_32 y
  | 33 => g46_33 y
  | 35 => g46_35 y
  | _ => 0

private def entry (p x y : Nat) : Int := match p with
  | 0 => pair0 x y
  | 1 => pair1 x y
  | 3 => pair3 x y
  | 4 => pair4 x y
  | 5 => pair5 x y
  | 9 => pair9 x y
  | 15 => pair15 x y
  | 16 => pair16 x y
  | 21 => pair21 x y
  | 22 => pair22 x y
  | 23 => pair23 x y
  | 45 => pair45 x y
  | 46 => pair46 x y
  | _ => 0

private theorem ok0_0 : ∀ y : Fin 36, entry 0 0 y.val = gram 0 0 y.val := by decide +kernel
private theorem ok0_1 : ∀ y : Fin 36, entry 0 1 y.val = gram 0 1 y.val := by decide +kernel
private theorem ok0_2 : ∀ y : Fin 36, entry 0 2 y.val = gram 0 2 y.val := by decide +kernel
private theorem ok0_3 : ∀ y : Fin 36, entry 0 3 y.val = gram 0 3 y.val := by decide +kernel
private theorem ok0_4 : ∀ y : Fin 36, entry 0 4 y.val = gram 0 4 y.val := by decide +kernel
private theorem ok0_5 : ∀ y : Fin 36, entry 0 5 y.val = gram 0 5 y.val := by decide +kernel
private theorem ok0_6 : ∀ y : Fin 36, entry 0 6 y.val = gram 0 6 y.val := by decide +kernel
private theorem ok0_7 : ∀ y : Fin 36, entry 0 7 y.val = gram 0 7 y.val := by decide +kernel
private theorem ok0_8 : ∀ y : Fin 36, entry 0 8 y.val = gram 0 8 y.val := by decide +kernel
private theorem ok0_9 : ∀ y : Fin 36, entry 0 9 y.val = gram 0 9 y.val := by decide +kernel
private theorem ok0_10 : ∀ y : Fin 36, entry 0 10 y.val = gram 0 10 y.val := by decide +kernel
private theorem ok0_11 : ∀ y : Fin 36, entry 0 11 y.val = gram 0 11 y.val := by decide +kernel
private theorem ok0_12 : ∀ y : Fin 36, entry 0 12 y.val = gram 0 12 y.val := by decide +kernel
private theorem ok0_13 : ∀ y : Fin 36, entry 0 13 y.val = gram 0 13 y.val := by decide +kernel
private theorem ok0_14 : ∀ y : Fin 36, entry 0 14 y.val = gram 0 14 y.val := by decide +kernel
private theorem ok0_15 : ∀ y : Fin 36, entry 0 15 y.val = gram 0 15 y.val := by decide +kernel
private theorem ok0_16 : ∀ y : Fin 36, entry 0 16 y.val = gram 0 16 y.val := by decide +kernel
private theorem ok0_17 : ∀ y : Fin 36, entry 0 17 y.val = gram 0 17 y.val := by decide +kernel
private theorem ok0_18 : ∀ y : Fin 36, entry 0 18 y.val = gram 0 18 y.val := by decide +kernel
private theorem ok0_19 : ∀ y : Fin 36, entry 0 19 y.val = gram 0 19 y.val := by decide +kernel
private theorem ok0_20 : ∀ y : Fin 36, entry 0 20 y.val = gram 0 20 y.val := by decide +kernel
private theorem ok0_21 : ∀ y : Fin 36, entry 0 21 y.val = gram 0 21 y.val := by decide +kernel
private theorem ok0_22 : ∀ y : Fin 36, entry 0 22 y.val = gram 0 22 y.val := by decide +kernel
private theorem ok0_23 : ∀ y : Fin 36, entry 0 23 y.val = gram 0 23 y.val := by decide +kernel
private theorem ok0_24 : ∀ y : Fin 36, entry 0 24 y.val = gram 0 24 y.val := by decide +kernel
private theorem ok0_25 : ∀ y : Fin 36, entry 0 25 y.val = gram 0 25 y.val := by decide +kernel
private theorem ok0_26 : ∀ y : Fin 36, entry 0 26 y.val = gram 0 26 y.val := by decide +kernel
private theorem ok0_27 : ∀ y : Fin 36, entry 0 27 y.val = gram 0 27 y.val := by decide +kernel
private theorem ok0_28 : ∀ y : Fin 36, entry 0 28 y.val = gram 0 28 y.val := by decide +kernel
private theorem ok0_29 : ∀ y : Fin 36, entry 0 29 y.val = gram 0 29 y.val := by decide +kernel
private theorem ok0_30 : ∀ y : Fin 36, entry 0 30 y.val = gram 0 30 y.val := by decide +kernel
private theorem ok0_31 : ∀ y : Fin 36, entry 0 31 y.val = gram 0 31 y.val := by decide +kernel
private theorem ok0_32 : ∀ y : Fin 36, entry 0 32 y.val = gram 0 32 y.val := by decide +kernel
private theorem ok0_33 : ∀ y : Fin 36, entry 0 33 y.val = gram 0 33 y.val := by decide +kernel
private theorem ok0_34 : ∀ y : Fin 36, entry 0 34 y.val = gram 0 34 y.val := by decide +kernel
private theorem ok0_35 : ∀ y : Fin 36, entry 0 35 y.val = gram 0 35 y.val := by decide +kernel
private theorem ok0 : ∀ x y : Fin 36, entry 0 x.val y.val = gram 0 x.val y.val
  | ⟨0,_⟩ => ok0_0
  | ⟨1,_⟩ => ok0_1
  | ⟨2,_⟩ => ok0_2
  | ⟨3,_⟩ => ok0_3
  | ⟨4,_⟩ => ok0_4
  | ⟨5,_⟩ => ok0_5
  | ⟨6,_⟩ => ok0_6
  | ⟨7,_⟩ => ok0_7
  | ⟨8,_⟩ => ok0_8
  | ⟨9,_⟩ => ok0_9
  | ⟨10,_⟩ => ok0_10
  | ⟨11,_⟩ => ok0_11
  | ⟨12,_⟩ => ok0_12
  | ⟨13,_⟩ => ok0_13
  | ⟨14,_⟩ => ok0_14
  | ⟨15,_⟩ => ok0_15
  | ⟨16,_⟩ => ok0_16
  | ⟨17,_⟩ => ok0_17
  | ⟨18,_⟩ => ok0_18
  | ⟨19,_⟩ => ok0_19
  | ⟨20,_⟩ => ok0_20
  | ⟨21,_⟩ => ok0_21
  | ⟨22,_⟩ => ok0_22
  | ⟨23,_⟩ => ok0_23
  | ⟨24,_⟩ => ok0_24
  | ⟨25,_⟩ => ok0_25
  | ⟨26,_⟩ => ok0_26
  | ⟨27,_⟩ => ok0_27
  | ⟨28,_⟩ => ok0_28
  | ⟨29,_⟩ => ok0_29
  | ⟨30,_⟩ => ok0_30
  | ⟨31,_⟩ => ok0_31
  | ⟨32,_⟩ => ok0_32
  | ⟨33,_⟩ => ok0_33
  | ⟨34,_⟩ => ok0_34
  | ⟨35,_⟩ => ok0_35
  | ⟨n+36,h⟩ => by omega
private theorem ok1_0 : ∀ y : Fin 36, entry 1 0 y.val = gram 1 0 y.val := by decide +kernel
private theorem ok1_1 : ∀ y : Fin 36, entry 1 1 y.val = gram 1 1 y.val := by decide +kernel
private theorem ok1_2 : ∀ y : Fin 36, entry 1 2 y.val = gram 1 2 y.val := by decide +kernel
private theorem ok1_3 : ∀ y : Fin 36, entry 1 3 y.val = gram 1 3 y.val := by decide +kernel
private theorem ok1_4 : ∀ y : Fin 36, entry 1 4 y.val = gram 1 4 y.val := by decide +kernel
private theorem ok1_5 : ∀ y : Fin 36, entry 1 5 y.val = gram 1 5 y.val := by decide +kernel
private theorem ok1_6 : ∀ y : Fin 36, entry 1 6 y.val = gram 1 6 y.val := by decide +kernel
private theorem ok1_7 : ∀ y : Fin 36, entry 1 7 y.val = gram 1 7 y.val := by decide +kernel
private theorem ok1_8 : ∀ y : Fin 36, entry 1 8 y.val = gram 1 8 y.val := by decide +kernel
private theorem ok1_9 : ∀ y : Fin 36, entry 1 9 y.val = gram 1 9 y.val := by decide +kernel
private theorem ok1_10 : ∀ y : Fin 36, entry 1 10 y.val = gram 1 10 y.val := by decide +kernel
private theorem ok1_11 : ∀ y : Fin 36, entry 1 11 y.val = gram 1 11 y.val := by decide +kernel
private theorem ok1_12 : ∀ y : Fin 36, entry 1 12 y.val = gram 1 12 y.val := by decide +kernel
private theorem ok1_13 : ∀ y : Fin 36, entry 1 13 y.val = gram 1 13 y.val := by decide +kernel
private theorem ok1_14 : ∀ y : Fin 36, entry 1 14 y.val = gram 1 14 y.val := by decide +kernel
private theorem ok1_15 : ∀ y : Fin 36, entry 1 15 y.val = gram 1 15 y.val := by decide +kernel
private theorem ok1_16 : ∀ y : Fin 36, entry 1 16 y.val = gram 1 16 y.val := by decide +kernel
private theorem ok1_17 : ∀ y : Fin 36, entry 1 17 y.val = gram 1 17 y.val := by decide +kernel
private theorem ok1_18 : ∀ y : Fin 36, entry 1 18 y.val = gram 1 18 y.val := by decide +kernel
private theorem ok1_19 : ∀ y : Fin 36, entry 1 19 y.val = gram 1 19 y.val := by decide +kernel
private theorem ok1_20 : ∀ y : Fin 36, entry 1 20 y.val = gram 1 20 y.val := by decide +kernel
private theorem ok1_21 : ∀ y : Fin 36, entry 1 21 y.val = gram 1 21 y.val := by decide +kernel
private theorem ok1_22 : ∀ y : Fin 36, entry 1 22 y.val = gram 1 22 y.val := by decide +kernel
private theorem ok1_23 : ∀ y : Fin 36, entry 1 23 y.val = gram 1 23 y.val := by decide +kernel
private theorem ok1_24 : ∀ y : Fin 36, entry 1 24 y.val = gram 1 24 y.val := by decide +kernel
private theorem ok1_25 : ∀ y : Fin 36, entry 1 25 y.val = gram 1 25 y.val := by decide +kernel
private theorem ok1_26 : ∀ y : Fin 36, entry 1 26 y.val = gram 1 26 y.val := by decide +kernel
private theorem ok1_27 : ∀ y : Fin 36, entry 1 27 y.val = gram 1 27 y.val := by decide +kernel
private theorem ok1_28 : ∀ y : Fin 36, entry 1 28 y.val = gram 1 28 y.val := by decide +kernel
private theorem ok1_29 : ∀ y : Fin 36, entry 1 29 y.val = gram 1 29 y.val := by decide +kernel
private theorem ok1_30 : ∀ y : Fin 36, entry 1 30 y.val = gram 1 30 y.val := by decide +kernel
private theorem ok1_31 : ∀ y : Fin 36, entry 1 31 y.val = gram 1 31 y.val := by decide +kernel
private theorem ok1_32 : ∀ y : Fin 36, entry 1 32 y.val = gram 1 32 y.val := by decide +kernel
private theorem ok1_33 : ∀ y : Fin 36, entry 1 33 y.val = gram 1 33 y.val := by decide +kernel
private theorem ok1_34 : ∀ y : Fin 36, entry 1 34 y.val = gram 1 34 y.val := by decide +kernel
private theorem ok1_35 : ∀ y : Fin 36, entry 1 35 y.val = gram 1 35 y.val := by decide +kernel
private theorem ok1 : ∀ x y : Fin 36, entry 1 x.val y.val = gram 1 x.val y.val
  | ⟨0,_⟩ => ok1_0
  | ⟨1,_⟩ => ok1_1
  | ⟨2,_⟩ => ok1_2
  | ⟨3,_⟩ => ok1_3
  | ⟨4,_⟩ => ok1_4
  | ⟨5,_⟩ => ok1_5
  | ⟨6,_⟩ => ok1_6
  | ⟨7,_⟩ => ok1_7
  | ⟨8,_⟩ => ok1_8
  | ⟨9,_⟩ => ok1_9
  | ⟨10,_⟩ => ok1_10
  | ⟨11,_⟩ => ok1_11
  | ⟨12,_⟩ => ok1_12
  | ⟨13,_⟩ => ok1_13
  | ⟨14,_⟩ => ok1_14
  | ⟨15,_⟩ => ok1_15
  | ⟨16,_⟩ => ok1_16
  | ⟨17,_⟩ => ok1_17
  | ⟨18,_⟩ => ok1_18
  | ⟨19,_⟩ => ok1_19
  | ⟨20,_⟩ => ok1_20
  | ⟨21,_⟩ => ok1_21
  | ⟨22,_⟩ => ok1_22
  | ⟨23,_⟩ => ok1_23
  | ⟨24,_⟩ => ok1_24
  | ⟨25,_⟩ => ok1_25
  | ⟨26,_⟩ => ok1_26
  | ⟨27,_⟩ => ok1_27
  | ⟨28,_⟩ => ok1_28
  | ⟨29,_⟩ => ok1_29
  | ⟨30,_⟩ => ok1_30
  | ⟨31,_⟩ => ok1_31
  | ⟨32,_⟩ => ok1_32
  | ⟨33,_⟩ => ok1_33
  | ⟨34,_⟩ => ok1_34
  | ⟨35,_⟩ => ok1_35
  | ⟨n+36,h⟩ => by omega
private theorem ok3_0 : ∀ y : Fin 36, entry 3 0 y.val = gram 3 0 y.val := by decide +kernel
private theorem ok3_1 : ∀ y : Fin 36, entry 3 1 y.val = gram 3 1 y.val := by decide +kernel
private theorem ok3_2 : ∀ y : Fin 36, entry 3 2 y.val = gram 3 2 y.val := by decide +kernel
private theorem ok3_3 : ∀ y : Fin 36, entry 3 3 y.val = gram 3 3 y.val := by decide +kernel
private theorem ok3_4 : ∀ y : Fin 36, entry 3 4 y.val = gram 3 4 y.val := by decide +kernel
private theorem ok3_5 : ∀ y : Fin 36, entry 3 5 y.val = gram 3 5 y.val := by decide +kernel
private theorem ok3_6 : ∀ y : Fin 36, entry 3 6 y.val = gram 3 6 y.val := by decide +kernel
private theorem ok3_7 : ∀ y : Fin 36, entry 3 7 y.val = gram 3 7 y.val := by decide +kernel
private theorem ok3_8 : ∀ y : Fin 36, entry 3 8 y.val = gram 3 8 y.val := by decide +kernel
private theorem ok3_9 : ∀ y : Fin 36, entry 3 9 y.val = gram 3 9 y.val := by decide +kernel
private theorem ok3_10 : ∀ y : Fin 36, entry 3 10 y.val = gram 3 10 y.val := by decide +kernel
private theorem ok3_11 : ∀ y : Fin 36, entry 3 11 y.val = gram 3 11 y.val := by decide +kernel
private theorem ok3_12 : ∀ y : Fin 36, entry 3 12 y.val = gram 3 12 y.val := by decide +kernel
private theorem ok3_13 : ∀ y : Fin 36, entry 3 13 y.val = gram 3 13 y.val := by decide +kernel
private theorem ok3_14 : ∀ y : Fin 36, entry 3 14 y.val = gram 3 14 y.val := by decide +kernel
private theorem ok3_15 : ∀ y : Fin 36, entry 3 15 y.val = gram 3 15 y.val := by decide +kernel
private theorem ok3_16 : ∀ y : Fin 36, entry 3 16 y.val = gram 3 16 y.val := by decide +kernel
private theorem ok3_17 : ∀ y : Fin 36, entry 3 17 y.val = gram 3 17 y.val := by decide +kernel
private theorem ok3_18 : ∀ y : Fin 36, entry 3 18 y.val = gram 3 18 y.val := by decide +kernel
private theorem ok3_19 : ∀ y : Fin 36, entry 3 19 y.val = gram 3 19 y.val := by decide +kernel
private theorem ok3_20 : ∀ y : Fin 36, entry 3 20 y.val = gram 3 20 y.val := by decide +kernel
private theorem ok3_21 : ∀ y : Fin 36, entry 3 21 y.val = gram 3 21 y.val := by decide +kernel
private theorem ok3_22 : ∀ y : Fin 36, entry 3 22 y.val = gram 3 22 y.val := by decide +kernel
private theorem ok3_23 : ∀ y : Fin 36, entry 3 23 y.val = gram 3 23 y.val := by decide +kernel
private theorem ok3_24 : ∀ y : Fin 36, entry 3 24 y.val = gram 3 24 y.val := by decide +kernel
private theorem ok3_25 : ∀ y : Fin 36, entry 3 25 y.val = gram 3 25 y.val := by decide +kernel
private theorem ok3_26 : ∀ y : Fin 36, entry 3 26 y.val = gram 3 26 y.val := by decide +kernel
private theorem ok3_27 : ∀ y : Fin 36, entry 3 27 y.val = gram 3 27 y.val := by decide +kernel
private theorem ok3_28 : ∀ y : Fin 36, entry 3 28 y.val = gram 3 28 y.val := by decide +kernel
private theorem ok3_29 : ∀ y : Fin 36, entry 3 29 y.val = gram 3 29 y.val := by decide +kernel
private theorem ok3_30 : ∀ y : Fin 36, entry 3 30 y.val = gram 3 30 y.val := by decide +kernel
private theorem ok3_31 : ∀ y : Fin 36, entry 3 31 y.val = gram 3 31 y.val := by decide +kernel
private theorem ok3_32 : ∀ y : Fin 36, entry 3 32 y.val = gram 3 32 y.val := by decide +kernel
private theorem ok3_33 : ∀ y : Fin 36, entry 3 33 y.val = gram 3 33 y.val := by decide +kernel
private theorem ok3_34 : ∀ y : Fin 36, entry 3 34 y.val = gram 3 34 y.val := by decide +kernel
private theorem ok3_35 : ∀ y : Fin 36, entry 3 35 y.val = gram 3 35 y.val := by decide +kernel
private theorem ok3 : ∀ x y : Fin 36, entry 3 x.val y.val = gram 3 x.val y.val
  | ⟨0,_⟩ => ok3_0
  | ⟨1,_⟩ => ok3_1
  | ⟨2,_⟩ => ok3_2
  | ⟨3,_⟩ => ok3_3
  | ⟨4,_⟩ => ok3_4
  | ⟨5,_⟩ => ok3_5
  | ⟨6,_⟩ => ok3_6
  | ⟨7,_⟩ => ok3_7
  | ⟨8,_⟩ => ok3_8
  | ⟨9,_⟩ => ok3_9
  | ⟨10,_⟩ => ok3_10
  | ⟨11,_⟩ => ok3_11
  | ⟨12,_⟩ => ok3_12
  | ⟨13,_⟩ => ok3_13
  | ⟨14,_⟩ => ok3_14
  | ⟨15,_⟩ => ok3_15
  | ⟨16,_⟩ => ok3_16
  | ⟨17,_⟩ => ok3_17
  | ⟨18,_⟩ => ok3_18
  | ⟨19,_⟩ => ok3_19
  | ⟨20,_⟩ => ok3_20
  | ⟨21,_⟩ => ok3_21
  | ⟨22,_⟩ => ok3_22
  | ⟨23,_⟩ => ok3_23
  | ⟨24,_⟩ => ok3_24
  | ⟨25,_⟩ => ok3_25
  | ⟨26,_⟩ => ok3_26
  | ⟨27,_⟩ => ok3_27
  | ⟨28,_⟩ => ok3_28
  | ⟨29,_⟩ => ok3_29
  | ⟨30,_⟩ => ok3_30
  | ⟨31,_⟩ => ok3_31
  | ⟨32,_⟩ => ok3_32
  | ⟨33,_⟩ => ok3_33
  | ⟨34,_⟩ => ok3_34
  | ⟨35,_⟩ => ok3_35
  | ⟨n+36,h⟩ => by omega
private theorem ok4_0 : ∀ y : Fin 36, entry 4 0 y.val = gram 4 0 y.val := by decide +kernel
private theorem ok4_1 : ∀ y : Fin 36, entry 4 1 y.val = gram 4 1 y.val := by decide +kernel
private theorem ok4_2 : ∀ y : Fin 36, entry 4 2 y.val = gram 4 2 y.val := by decide +kernel
private theorem ok4_3 : ∀ y : Fin 36, entry 4 3 y.val = gram 4 3 y.val := by decide +kernel
private theorem ok4_4 : ∀ y : Fin 36, entry 4 4 y.val = gram 4 4 y.val := by decide +kernel
private theorem ok4_5 : ∀ y : Fin 36, entry 4 5 y.val = gram 4 5 y.val := by decide +kernel
private theorem ok4_6 : ∀ y : Fin 36, entry 4 6 y.val = gram 4 6 y.val := by decide +kernel
private theorem ok4_7 : ∀ y : Fin 36, entry 4 7 y.val = gram 4 7 y.val := by decide +kernel
private theorem ok4_8 : ∀ y : Fin 36, entry 4 8 y.val = gram 4 8 y.val := by decide +kernel
private theorem ok4_9 : ∀ y : Fin 36, entry 4 9 y.val = gram 4 9 y.val := by decide +kernel
private theorem ok4_10 : ∀ y : Fin 36, entry 4 10 y.val = gram 4 10 y.val := by decide +kernel
private theorem ok4_11 : ∀ y : Fin 36, entry 4 11 y.val = gram 4 11 y.val := by decide +kernel
private theorem ok4_12 : ∀ y : Fin 36, entry 4 12 y.val = gram 4 12 y.val := by decide +kernel
private theorem ok4_13 : ∀ y : Fin 36, entry 4 13 y.val = gram 4 13 y.val := by decide +kernel
private theorem ok4_14 : ∀ y : Fin 36, entry 4 14 y.val = gram 4 14 y.val := by decide +kernel
private theorem ok4_15 : ∀ y : Fin 36, entry 4 15 y.val = gram 4 15 y.val := by decide +kernel
private theorem ok4_16 : ∀ y : Fin 36, entry 4 16 y.val = gram 4 16 y.val := by decide +kernel
private theorem ok4_17 : ∀ y : Fin 36, entry 4 17 y.val = gram 4 17 y.val := by decide +kernel
private theorem ok4_18 : ∀ y : Fin 36, entry 4 18 y.val = gram 4 18 y.val := by decide +kernel
private theorem ok4_19 : ∀ y : Fin 36, entry 4 19 y.val = gram 4 19 y.val := by decide +kernel
private theorem ok4_20 : ∀ y : Fin 36, entry 4 20 y.val = gram 4 20 y.val := by decide +kernel
private theorem ok4_21 : ∀ y : Fin 36, entry 4 21 y.val = gram 4 21 y.val := by decide +kernel
private theorem ok4_22 : ∀ y : Fin 36, entry 4 22 y.val = gram 4 22 y.val := by decide +kernel
private theorem ok4_23 : ∀ y : Fin 36, entry 4 23 y.val = gram 4 23 y.val := by decide +kernel
private theorem ok4_24 : ∀ y : Fin 36, entry 4 24 y.val = gram 4 24 y.val := by decide +kernel
private theorem ok4_25 : ∀ y : Fin 36, entry 4 25 y.val = gram 4 25 y.val := by decide +kernel
private theorem ok4_26 : ∀ y : Fin 36, entry 4 26 y.val = gram 4 26 y.val := by decide +kernel
private theorem ok4_27 : ∀ y : Fin 36, entry 4 27 y.val = gram 4 27 y.val := by decide +kernel
private theorem ok4_28 : ∀ y : Fin 36, entry 4 28 y.val = gram 4 28 y.val := by decide +kernel
private theorem ok4_29 : ∀ y : Fin 36, entry 4 29 y.val = gram 4 29 y.val := by decide +kernel
private theorem ok4_30 : ∀ y : Fin 36, entry 4 30 y.val = gram 4 30 y.val := by decide +kernel
private theorem ok4_31 : ∀ y : Fin 36, entry 4 31 y.val = gram 4 31 y.val := by decide +kernel
private theorem ok4_32 : ∀ y : Fin 36, entry 4 32 y.val = gram 4 32 y.val := by decide +kernel
private theorem ok4_33 : ∀ y : Fin 36, entry 4 33 y.val = gram 4 33 y.val := by decide +kernel
private theorem ok4_34 : ∀ y : Fin 36, entry 4 34 y.val = gram 4 34 y.val := by decide +kernel
private theorem ok4_35 : ∀ y : Fin 36, entry 4 35 y.val = gram 4 35 y.val := by decide +kernel
private theorem ok4 : ∀ x y : Fin 36, entry 4 x.val y.val = gram 4 x.val y.val
  | ⟨0,_⟩ => ok4_0
  | ⟨1,_⟩ => ok4_1
  | ⟨2,_⟩ => ok4_2
  | ⟨3,_⟩ => ok4_3
  | ⟨4,_⟩ => ok4_4
  | ⟨5,_⟩ => ok4_5
  | ⟨6,_⟩ => ok4_6
  | ⟨7,_⟩ => ok4_7
  | ⟨8,_⟩ => ok4_8
  | ⟨9,_⟩ => ok4_9
  | ⟨10,_⟩ => ok4_10
  | ⟨11,_⟩ => ok4_11
  | ⟨12,_⟩ => ok4_12
  | ⟨13,_⟩ => ok4_13
  | ⟨14,_⟩ => ok4_14
  | ⟨15,_⟩ => ok4_15
  | ⟨16,_⟩ => ok4_16
  | ⟨17,_⟩ => ok4_17
  | ⟨18,_⟩ => ok4_18
  | ⟨19,_⟩ => ok4_19
  | ⟨20,_⟩ => ok4_20
  | ⟨21,_⟩ => ok4_21
  | ⟨22,_⟩ => ok4_22
  | ⟨23,_⟩ => ok4_23
  | ⟨24,_⟩ => ok4_24
  | ⟨25,_⟩ => ok4_25
  | ⟨26,_⟩ => ok4_26
  | ⟨27,_⟩ => ok4_27
  | ⟨28,_⟩ => ok4_28
  | ⟨29,_⟩ => ok4_29
  | ⟨30,_⟩ => ok4_30
  | ⟨31,_⟩ => ok4_31
  | ⟨32,_⟩ => ok4_32
  | ⟨33,_⟩ => ok4_33
  | ⟨34,_⟩ => ok4_34
  | ⟨35,_⟩ => ok4_35
  | ⟨n+36,h⟩ => by omega
private theorem ok5_0 : ∀ y : Fin 36, entry 5 0 y.val = gram 5 0 y.val := by decide +kernel
private theorem ok5_1 : ∀ y : Fin 36, entry 5 1 y.val = gram 5 1 y.val := by decide +kernel
private theorem ok5_2 : ∀ y : Fin 36, entry 5 2 y.val = gram 5 2 y.val := by decide +kernel
private theorem ok5_3 : ∀ y : Fin 36, entry 5 3 y.val = gram 5 3 y.val := by decide +kernel
private theorem ok5_4 : ∀ y : Fin 36, entry 5 4 y.val = gram 5 4 y.val := by decide +kernel
private theorem ok5_5 : ∀ y : Fin 36, entry 5 5 y.val = gram 5 5 y.val := by decide +kernel
private theorem ok5_6 : ∀ y : Fin 36, entry 5 6 y.val = gram 5 6 y.val := by decide +kernel
private theorem ok5_7 : ∀ y : Fin 36, entry 5 7 y.val = gram 5 7 y.val := by decide +kernel
private theorem ok5_8 : ∀ y : Fin 36, entry 5 8 y.val = gram 5 8 y.val := by decide +kernel
private theorem ok5_9 : ∀ y : Fin 36, entry 5 9 y.val = gram 5 9 y.val := by decide +kernel
private theorem ok5_10 : ∀ y : Fin 36, entry 5 10 y.val = gram 5 10 y.val := by decide +kernel
private theorem ok5_11 : ∀ y : Fin 36, entry 5 11 y.val = gram 5 11 y.val := by decide +kernel
private theorem ok5_12 : ∀ y : Fin 36, entry 5 12 y.val = gram 5 12 y.val := by decide +kernel
private theorem ok5_13 : ∀ y : Fin 36, entry 5 13 y.val = gram 5 13 y.val := by decide +kernel
private theorem ok5_14 : ∀ y : Fin 36, entry 5 14 y.val = gram 5 14 y.val := by decide +kernel
private theorem ok5_15 : ∀ y : Fin 36, entry 5 15 y.val = gram 5 15 y.val := by decide +kernel
private theorem ok5_16 : ∀ y : Fin 36, entry 5 16 y.val = gram 5 16 y.val := by decide +kernel
private theorem ok5_17 : ∀ y : Fin 36, entry 5 17 y.val = gram 5 17 y.val := by decide +kernel
private theorem ok5_18 : ∀ y : Fin 36, entry 5 18 y.val = gram 5 18 y.val := by decide +kernel
private theorem ok5_19 : ∀ y : Fin 36, entry 5 19 y.val = gram 5 19 y.val := by decide +kernel
private theorem ok5_20 : ∀ y : Fin 36, entry 5 20 y.val = gram 5 20 y.val := by decide +kernel
private theorem ok5_21 : ∀ y : Fin 36, entry 5 21 y.val = gram 5 21 y.val := by decide +kernel
private theorem ok5_22 : ∀ y : Fin 36, entry 5 22 y.val = gram 5 22 y.val := by decide +kernel
private theorem ok5_23 : ∀ y : Fin 36, entry 5 23 y.val = gram 5 23 y.val := by decide +kernel
private theorem ok5_24 : ∀ y : Fin 36, entry 5 24 y.val = gram 5 24 y.val := by decide +kernel
private theorem ok5_25 : ∀ y : Fin 36, entry 5 25 y.val = gram 5 25 y.val := by decide +kernel
private theorem ok5_26 : ∀ y : Fin 36, entry 5 26 y.val = gram 5 26 y.val := by decide +kernel
private theorem ok5_27 : ∀ y : Fin 36, entry 5 27 y.val = gram 5 27 y.val := by decide +kernel
private theorem ok5_28 : ∀ y : Fin 36, entry 5 28 y.val = gram 5 28 y.val := by decide +kernel
private theorem ok5_29 : ∀ y : Fin 36, entry 5 29 y.val = gram 5 29 y.val := by decide +kernel
private theorem ok5_30 : ∀ y : Fin 36, entry 5 30 y.val = gram 5 30 y.val := by decide +kernel
private theorem ok5_31 : ∀ y : Fin 36, entry 5 31 y.val = gram 5 31 y.val := by decide +kernel
private theorem ok5_32 : ∀ y : Fin 36, entry 5 32 y.val = gram 5 32 y.val := by decide +kernel
private theorem ok5_33 : ∀ y : Fin 36, entry 5 33 y.val = gram 5 33 y.val := by decide +kernel
private theorem ok5_34 : ∀ y : Fin 36, entry 5 34 y.val = gram 5 34 y.val := by decide +kernel
private theorem ok5_35 : ∀ y : Fin 36, entry 5 35 y.val = gram 5 35 y.val := by decide +kernel
private theorem ok5 : ∀ x y : Fin 36, entry 5 x.val y.val = gram 5 x.val y.val
  | ⟨0,_⟩ => ok5_0
  | ⟨1,_⟩ => ok5_1
  | ⟨2,_⟩ => ok5_2
  | ⟨3,_⟩ => ok5_3
  | ⟨4,_⟩ => ok5_4
  | ⟨5,_⟩ => ok5_5
  | ⟨6,_⟩ => ok5_6
  | ⟨7,_⟩ => ok5_7
  | ⟨8,_⟩ => ok5_8
  | ⟨9,_⟩ => ok5_9
  | ⟨10,_⟩ => ok5_10
  | ⟨11,_⟩ => ok5_11
  | ⟨12,_⟩ => ok5_12
  | ⟨13,_⟩ => ok5_13
  | ⟨14,_⟩ => ok5_14
  | ⟨15,_⟩ => ok5_15
  | ⟨16,_⟩ => ok5_16
  | ⟨17,_⟩ => ok5_17
  | ⟨18,_⟩ => ok5_18
  | ⟨19,_⟩ => ok5_19
  | ⟨20,_⟩ => ok5_20
  | ⟨21,_⟩ => ok5_21
  | ⟨22,_⟩ => ok5_22
  | ⟨23,_⟩ => ok5_23
  | ⟨24,_⟩ => ok5_24
  | ⟨25,_⟩ => ok5_25
  | ⟨26,_⟩ => ok5_26
  | ⟨27,_⟩ => ok5_27
  | ⟨28,_⟩ => ok5_28
  | ⟨29,_⟩ => ok5_29
  | ⟨30,_⟩ => ok5_30
  | ⟨31,_⟩ => ok5_31
  | ⟨32,_⟩ => ok5_32
  | ⟨33,_⟩ => ok5_33
  | ⟨34,_⟩ => ok5_34
  | ⟨35,_⟩ => ok5_35
  | ⟨n+36,h⟩ => by omega
private theorem ok9_0 : ∀ y : Fin 36, entry 9 0 y.val = gram 9 0 y.val := by decide +kernel
private theorem ok9_1 : ∀ y : Fin 36, entry 9 1 y.val = gram 9 1 y.val := by decide +kernel
private theorem ok9_2 : ∀ y : Fin 36, entry 9 2 y.val = gram 9 2 y.val := by decide +kernel
private theorem ok9_3 : ∀ y : Fin 36, entry 9 3 y.val = gram 9 3 y.val := by decide +kernel
private theorem ok9_4 : ∀ y : Fin 36, entry 9 4 y.val = gram 9 4 y.val := by decide +kernel
private theorem ok9_5 : ∀ y : Fin 36, entry 9 5 y.val = gram 9 5 y.val := by decide +kernel
private theorem ok9_6 : ∀ y : Fin 36, entry 9 6 y.val = gram 9 6 y.val := by decide +kernel
private theorem ok9_7 : ∀ y : Fin 36, entry 9 7 y.val = gram 9 7 y.val := by decide +kernel
private theorem ok9_8 : ∀ y : Fin 36, entry 9 8 y.val = gram 9 8 y.val := by decide +kernel
private theorem ok9_9 : ∀ y : Fin 36, entry 9 9 y.val = gram 9 9 y.val := by decide +kernel
private theorem ok9_10 : ∀ y : Fin 36, entry 9 10 y.val = gram 9 10 y.val := by decide +kernel
private theorem ok9_11 : ∀ y : Fin 36, entry 9 11 y.val = gram 9 11 y.val := by decide +kernel
private theorem ok9_12 : ∀ y : Fin 36, entry 9 12 y.val = gram 9 12 y.val := by decide +kernel
private theorem ok9_13 : ∀ y : Fin 36, entry 9 13 y.val = gram 9 13 y.val := by decide +kernel
private theorem ok9_14 : ∀ y : Fin 36, entry 9 14 y.val = gram 9 14 y.val := by decide +kernel
private theorem ok9_15 : ∀ y : Fin 36, entry 9 15 y.val = gram 9 15 y.val := by decide +kernel
private theorem ok9_16 : ∀ y : Fin 36, entry 9 16 y.val = gram 9 16 y.val := by decide +kernel
private theorem ok9_17 : ∀ y : Fin 36, entry 9 17 y.val = gram 9 17 y.val := by decide +kernel
private theorem ok9_18 : ∀ y : Fin 36, entry 9 18 y.val = gram 9 18 y.val := by decide +kernel
private theorem ok9_19 : ∀ y : Fin 36, entry 9 19 y.val = gram 9 19 y.val := by decide +kernel
private theorem ok9_20 : ∀ y : Fin 36, entry 9 20 y.val = gram 9 20 y.val := by decide +kernel
private theorem ok9_21 : ∀ y : Fin 36, entry 9 21 y.val = gram 9 21 y.val := by decide +kernel
private theorem ok9_22 : ∀ y : Fin 36, entry 9 22 y.val = gram 9 22 y.val := by decide +kernel
private theorem ok9_23 : ∀ y : Fin 36, entry 9 23 y.val = gram 9 23 y.val := by decide +kernel
private theorem ok9_24 : ∀ y : Fin 36, entry 9 24 y.val = gram 9 24 y.val := by decide +kernel
private theorem ok9_25 : ∀ y : Fin 36, entry 9 25 y.val = gram 9 25 y.val := by decide +kernel
private theorem ok9_26 : ∀ y : Fin 36, entry 9 26 y.val = gram 9 26 y.val := by decide +kernel
private theorem ok9_27 : ∀ y : Fin 36, entry 9 27 y.val = gram 9 27 y.val := by decide +kernel
private theorem ok9_28 : ∀ y : Fin 36, entry 9 28 y.val = gram 9 28 y.val := by decide +kernel
private theorem ok9_29 : ∀ y : Fin 36, entry 9 29 y.val = gram 9 29 y.val := by decide +kernel
private theorem ok9_30 : ∀ y : Fin 36, entry 9 30 y.val = gram 9 30 y.val := by decide +kernel
private theorem ok9_31 : ∀ y : Fin 36, entry 9 31 y.val = gram 9 31 y.val := by decide +kernel
private theorem ok9_32 : ∀ y : Fin 36, entry 9 32 y.val = gram 9 32 y.val := by decide +kernel
private theorem ok9_33 : ∀ y : Fin 36, entry 9 33 y.val = gram 9 33 y.val := by decide +kernel
private theorem ok9_34 : ∀ y : Fin 36, entry 9 34 y.val = gram 9 34 y.val := by decide +kernel
private theorem ok9_35 : ∀ y : Fin 36, entry 9 35 y.val = gram 9 35 y.val := by decide +kernel
private theorem ok9 : ∀ x y : Fin 36, entry 9 x.val y.val = gram 9 x.val y.val
  | ⟨0,_⟩ => ok9_0
  | ⟨1,_⟩ => ok9_1
  | ⟨2,_⟩ => ok9_2
  | ⟨3,_⟩ => ok9_3
  | ⟨4,_⟩ => ok9_4
  | ⟨5,_⟩ => ok9_5
  | ⟨6,_⟩ => ok9_6
  | ⟨7,_⟩ => ok9_7
  | ⟨8,_⟩ => ok9_8
  | ⟨9,_⟩ => ok9_9
  | ⟨10,_⟩ => ok9_10
  | ⟨11,_⟩ => ok9_11
  | ⟨12,_⟩ => ok9_12
  | ⟨13,_⟩ => ok9_13
  | ⟨14,_⟩ => ok9_14
  | ⟨15,_⟩ => ok9_15
  | ⟨16,_⟩ => ok9_16
  | ⟨17,_⟩ => ok9_17
  | ⟨18,_⟩ => ok9_18
  | ⟨19,_⟩ => ok9_19
  | ⟨20,_⟩ => ok9_20
  | ⟨21,_⟩ => ok9_21
  | ⟨22,_⟩ => ok9_22
  | ⟨23,_⟩ => ok9_23
  | ⟨24,_⟩ => ok9_24
  | ⟨25,_⟩ => ok9_25
  | ⟨26,_⟩ => ok9_26
  | ⟨27,_⟩ => ok9_27
  | ⟨28,_⟩ => ok9_28
  | ⟨29,_⟩ => ok9_29
  | ⟨30,_⟩ => ok9_30
  | ⟨31,_⟩ => ok9_31
  | ⟨32,_⟩ => ok9_32
  | ⟨33,_⟩ => ok9_33
  | ⟨34,_⟩ => ok9_34
  | ⟨35,_⟩ => ok9_35
  | ⟨n+36,h⟩ => by omega
private theorem ok15_0 : ∀ y : Fin 36, entry 15 0 y.val = gram 15 0 y.val := by decide +kernel
private theorem ok15_1 : ∀ y : Fin 36, entry 15 1 y.val = gram 15 1 y.val := by decide +kernel
private theorem ok15_2 : ∀ y : Fin 36, entry 15 2 y.val = gram 15 2 y.val := by decide +kernel
private theorem ok15_3 : ∀ y : Fin 36, entry 15 3 y.val = gram 15 3 y.val := by decide +kernel
private theorem ok15_4 : ∀ y : Fin 36, entry 15 4 y.val = gram 15 4 y.val := by decide +kernel
private theorem ok15_5 : ∀ y : Fin 36, entry 15 5 y.val = gram 15 5 y.val := by decide +kernel
private theorem ok15_6 : ∀ y : Fin 36, entry 15 6 y.val = gram 15 6 y.val := by decide +kernel
private theorem ok15_7 : ∀ y : Fin 36, entry 15 7 y.val = gram 15 7 y.val := by decide +kernel
private theorem ok15_8 : ∀ y : Fin 36, entry 15 8 y.val = gram 15 8 y.val := by decide +kernel
private theorem ok15_9 : ∀ y : Fin 36, entry 15 9 y.val = gram 15 9 y.val := by decide +kernel
private theorem ok15_10 : ∀ y : Fin 36, entry 15 10 y.val = gram 15 10 y.val := by decide +kernel
private theorem ok15_11 : ∀ y : Fin 36, entry 15 11 y.val = gram 15 11 y.val := by decide +kernel
private theorem ok15_12 : ∀ y : Fin 36, entry 15 12 y.val = gram 15 12 y.val := by decide +kernel
private theorem ok15_13 : ∀ y : Fin 36, entry 15 13 y.val = gram 15 13 y.val := by decide +kernel
private theorem ok15_14 : ∀ y : Fin 36, entry 15 14 y.val = gram 15 14 y.val := by decide +kernel
private theorem ok15_15 : ∀ y : Fin 36, entry 15 15 y.val = gram 15 15 y.val := by decide +kernel
private theorem ok15_16 : ∀ y : Fin 36, entry 15 16 y.val = gram 15 16 y.val := by decide +kernel
private theorem ok15_17 : ∀ y : Fin 36, entry 15 17 y.val = gram 15 17 y.val := by decide +kernel
private theorem ok15_18 : ∀ y : Fin 36, entry 15 18 y.val = gram 15 18 y.val := by decide +kernel
private theorem ok15_19 : ∀ y : Fin 36, entry 15 19 y.val = gram 15 19 y.val := by decide +kernel
private theorem ok15_20 : ∀ y : Fin 36, entry 15 20 y.val = gram 15 20 y.val := by decide +kernel
private theorem ok15_21 : ∀ y : Fin 36, entry 15 21 y.val = gram 15 21 y.val := by decide +kernel
private theorem ok15_22 : ∀ y : Fin 36, entry 15 22 y.val = gram 15 22 y.val := by decide +kernel
private theorem ok15_23 : ∀ y : Fin 36, entry 15 23 y.val = gram 15 23 y.val := by decide +kernel
private theorem ok15_24 : ∀ y : Fin 36, entry 15 24 y.val = gram 15 24 y.val := by decide +kernel
private theorem ok15_25 : ∀ y : Fin 36, entry 15 25 y.val = gram 15 25 y.val := by decide +kernel
private theorem ok15_26 : ∀ y : Fin 36, entry 15 26 y.val = gram 15 26 y.val := by decide +kernel
private theorem ok15_27 : ∀ y : Fin 36, entry 15 27 y.val = gram 15 27 y.val := by decide +kernel
private theorem ok15_28 : ∀ y : Fin 36, entry 15 28 y.val = gram 15 28 y.val := by decide +kernel
private theorem ok15_29 : ∀ y : Fin 36, entry 15 29 y.val = gram 15 29 y.val := by decide +kernel
private theorem ok15_30 : ∀ y : Fin 36, entry 15 30 y.val = gram 15 30 y.val := by decide +kernel
private theorem ok15_31 : ∀ y : Fin 36, entry 15 31 y.val = gram 15 31 y.val := by decide +kernel
private theorem ok15_32 : ∀ y : Fin 36, entry 15 32 y.val = gram 15 32 y.val := by decide +kernel
private theorem ok15_33 : ∀ y : Fin 36, entry 15 33 y.val = gram 15 33 y.val := by decide +kernel
private theorem ok15_34 : ∀ y : Fin 36, entry 15 34 y.val = gram 15 34 y.val := by decide +kernel
private theorem ok15_35 : ∀ y : Fin 36, entry 15 35 y.val = gram 15 35 y.val := by decide +kernel
private theorem ok15 : ∀ x y : Fin 36, entry 15 x.val y.val = gram 15 x.val y.val
  | ⟨0,_⟩ => ok15_0
  | ⟨1,_⟩ => ok15_1
  | ⟨2,_⟩ => ok15_2
  | ⟨3,_⟩ => ok15_3
  | ⟨4,_⟩ => ok15_4
  | ⟨5,_⟩ => ok15_5
  | ⟨6,_⟩ => ok15_6
  | ⟨7,_⟩ => ok15_7
  | ⟨8,_⟩ => ok15_8
  | ⟨9,_⟩ => ok15_9
  | ⟨10,_⟩ => ok15_10
  | ⟨11,_⟩ => ok15_11
  | ⟨12,_⟩ => ok15_12
  | ⟨13,_⟩ => ok15_13
  | ⟨14,_⟩ => ok15_14
  | ⟨15,_⟩ => ok15_15
  | ⟨16,_⟩ => ok15_16
  | ⟨17,_⟩ => ok15_17
  | ⟨18,_⟩ => ok15_18
  | ⟨19,_⟩ => ok15_19
  | ⟨20,_⟩ => ok15_20
  | ⟨21,_⟩ => ok15_21
  | ⟨22,_⟩ => ok15_22
  | ⟨23,_⟩ => ok15_23
  | ⟨24,_⟩ => ok15_24
  | ⟨25,_⟩ => ok15_25
  | ⟨26,_⟩ => ok15_26
  | ⟨27,_⟩ => ok15_27
  | ⟨28,_⟩ => ok15_28
  | ⟨29,_⟩ => ok15_29
  | ⟨30,_⟩ => ok15_30
  | ⟨31,_⟩ => ok15_31
  | ⟨32,_⟩ => ok15_32
  | ⟨33,_⟩ => ok15_33
  | ⟨34,_⟩ => ok15_34
  | ⟨35,_⟩ => ok15_35
  | ⟨n+36,h⟩ => by omega
private theorem ok16_0 : ∀ y : Fin 36, entry 16 0 y.val = gram 16 0 y.val := by decide +kernel
private theorem ok16_1 : ∀ y : Fin 36, entry 16 1 y.val = gram 16 1 y.val := by decide +kernel
private theorem ok16_2 : ∀ y : Fin 36, entry 16 2 y.val = gram 16 2 y.val := by decide +kernel
private theorem ok16_3 : ∀ y : Fin 36, entry 16 3 y.val = gram 16 3 y.val := by decide +kernel
private theorem ok16_4 : ∀ y : Fin 36, entry 16 4 y.val = gram 16 4 y.val := by decide +kernel
private theorem ok16_5 : ∀ y : Fin 36, entry 16 5 y.val = gram 16 5 y.val := by decide +kernel
private theorem ok16_6 : ∀ y : Fin 36, entry 16 6 y.val = gram 16 6 y.val := by decide +kernel
private theorem ok16_7 : ∀ y : Fin 36, entry 16 7 y.val = gram 16 7 y.val := by decide +kernel
private theorem ok16_8 : ∀ y : Fin 36, entry 16 8 y.val = gram 16 8 y.val := by decide +kernel
private theorem ok16_9 : ∀ y : Fin 36, entry 16 9 y.val = gram 16 9 y.val := by decide +kernel
private theorem ok16_10 : ∀ y : Fin 36, entry 16 10 y.val = gram 16 10 y.val := by decide +kernel
private theorem ok16_11 : ∀ y : Fin 36, entry 16 11 y.val = gram 16 11 y.val := by decide +kernel
private theorem ok16_12 : ∀ y : Fin 36, entry 16 12 y.val = gram 16 12 y.val := by decide +kernel
private theorem ok16_13 : ∀ y : Fin 36, entry 16 13 y.val = gram 16 13 y.val := by decide +kernel
private theorem ok16_14 : ∀ y : Fin 36, entry 16 14 y.val = gram 16 14 y.val := by decide +kernel
private theorem ok16_15 : ∀ y : Fin 36, entry 16 15 y.val = gram 16 15 y.val := by decide +kernel
private theorem ok16_16 : ∀ y : Fin 36, entry 16 16 y.val = gram 16 16 y.val := by decide +kernel
private theorem ok16_17 : ∀ y : Fin 36, entry 16 17 y.val = gram 16 17 y.val := by decide +kernel
private theorem ok16_18 : ∀ y : Fin 36, entry 16 18 y.val = gram 16 18 y.val := by decide +kernel
private theorem ok16_19 : ∀ y : Fin 36, entry 16 19 y.val = gram 16 19 y.val := by decide +kernel
private theorem ok16_20 : ∀ y : Fin 36, entry 16 20 y.val = gram 16 20 y.val := by decide +kernel
private theorem ok16_21 : ∀ y : Fin 36, entry 16 21 y.val = gram 16 21 y.val := by decide +kernel
private theorem ok16_22 : ∀ y : Fin 36, entry 16 22 y.val = gram 16 22 y.val := by decide +kernel
private theorem ok16_23 : ∀ y : Fin 36, entry 16 23 y.val = gram 16 23 y.val := by decide +kernel
private theorem ok16_24 : ∀ y : Fin 36, entry 16 24 y.val = gram 16 24 y.val := by decide +kernel
private theorem ok16_25 : ∀ y : Fin 36, entry 16 25 y.val = gram 16 25 y.val := by decide +kernel
private theorem ok16_26 : ∀ y : Fin 36, entry 16 26 y.val = gram 16 26 y.val := by decide +kernel
private theorem ok16_27 : ∀ y : Fin 36, entry 16 27 y.val = gram 16 27 y.val := by decide +kernel
private theorem ok16_28 : ∀ y : Fin 36, entry 16 28 y.val = gram 16 28 y.val := by decide +kernel
private theorem ok16_29 : ∀ y : Fin 36, entry 16 29 y.val = gram 16 29 y.val := by decide +kernel
private theorem ok16_30 : ∀ y : Fin 36, entry 16 30 y.val = gram 16 30 y.val := by decide +kernel
private theorem ok16_31 : ∀ y : Fin 36, entry 16 31 y.val = gram 16 31 y.val := by decide +kernel
private theorem ok16_32 : ∀ y : Fin 36, entry 16 32 y.val = gram 16 32 y.val := by decide +kernel
private theorem ok16_33 : ∀ y : Fin 36, entry 16 33 y.val = gram 16 33 y.val := by decide +kernel
private theorem ok16_34 : ∀ y : Fin 36, entry 16 34 y.val = gram 16 34 y.val := by decide +kernel
private theorem ok16_35 : ∀ y : Fin 36, entry 16 35 y.val = gram 16 35 y.val := by decide +kernel
private theorem ok16 : ∀ x y : Fin 36, entry 16 x.val y.val = gram 16 x.val y.val
  | ⟨0,_⟩ => ok16_0
  | ⟨1,_⟩ => ok16_1
  | ⟨2,_⟩ => ok16_2
  | ⟨3,_⟩ => ok16_3
  | ⟨4,_⟩ => ok16_4
  | ⟨5,_⟩ => ok16_5
  | ⟨6,_⟩ => ok16_6
  | ⟨7,_⟩ => ok16_7
  | ⟨8,_⟩ => ok16_8
  | ⟨9,_⟩ => ok16_9
  | ⟨10,_⟩ => ok16_10
  | ⟨11,_⟩ => ok16_11
  | ⟨12,_⟩ => ok16_12
  | ⟨13,_⟩ => ok16_13
  | ⟨14,_⟩ => ok16_14
  | ⟨15,_⟩ => ok16_15
  | ⟨16,_⟩ => ok16_16
  | ⟨17,_⟩ => ok16_17
  | ⟨18,_⟩ => ok16_18
  | ⟨19,_⟩ => ok16_19
  | ⟨20,_⟩ => ok16_20
  | ⟨21,_⟩ => ok16_21
  | ⟨22,_⟩ => ok16_22
  | ⟨23,_⟩ => ok16_23
  | ⟨24,_⟩ => ok16_24
  | ⟨25,_⟩ => ok16_25
  | ⟨26,_⟩ => ok16_26
  | ⟨27,_⟩ => ok16_27
  | ⟨28,_⟩ => ok16_28
  | ⟨29,_⟩ => ok16_29
  | ⟨30,_⟩ => ok16_30
  | ⟨31,_⟩ => ok16_31
  | ⟨32,_⟩ => ok16_32
  | ⟨33,_⟩ => ok16_33
  | ⟨34,_⟩ => ok16_34
  | ⟨35,_⟩ => ok16_35
  | ⟨n+36,h⟩ => by omega
private theorem ok21_0 : ∀ y : Fin 36, entry 21 0 y.val = gram 21 0 y.val := by decide +kernel
private theorem ok21_1 : ∀ y : Fin 36, entry 21 1 y.val = gram 21 1 y.val := by decide +kernel
private theorem ok21_2 : ∀ y : Fin 36, entry 21 2 y.val = gram 21 2 y.val := by decide +kernel
private theorem ok21_3 : ∀ y : Fin 36, entry 21 3 y.val = gram 21 3 y.val := by decide +kernel
private theorem ok21_4 : ∀ y : Fin 36, entry 21 4 y.val = gram 21 4 y.val := by decide +kernel
private theorem ok21_5 : ∀ y : Fin 36, entry 21 5 y.val = gram 21 5 y.val := by decide +kernel
private theorem ok21_6 : ∀ y : Fin 36, entry 21 6 y.val = gram 21 6 y.val := by decide +kernel
private theorem ok21_7 : ∀ y : Fin 36, entry 21 7 y.val = gram 21 7 y.val := by decide +kernel
private theorem ok21_8 : ∀ y : Fin 36, entry 21 8 y.val = gram 21 8 y.val := by decide +kernel
private theorem ok21_9 : ∀ y : Fin 36, entry 21 9 y.val = gram 21 9 y.val := by decide +kernel
private theorem ok21_10 : ∀ y : Fin 36, entry 21 10 y.val = gram 21 10 y.val := by decide +kernel
private theorem ok21_11 : ∀ y : Fin 36, entry 21 11 y.val = gram 21 11 y.val := by decide +kernel
private theorem ok21_12 : ∀ y : Fin 36, entry 21 12 y.val = gram 21 12 y.val := by decide +kernel
private theorem ok21_13 : ∀ y : Fin 36, entry 21 13 y.val = gram 21 13 y.val := by decide +kernel
private theorem ok21_14 : ∀ y : Fin 36, entry 21 14 y.val = gram 21 14 y.val := by decide +kernel
private theorem ok21_15 : ∀ y : Fin 36, entry 21 15 y.val = gram 21 15 y.val := by decide +kernel
private theorem ok21_16 : ∀ y : Fin 36, entry 21 16 y.val = gram 21 16 y.val := by decide +kernel
private theorem ok21_17 : ∀ y : Fin 36, entry 21 17 y.val = gram 21 17 y.val := by decide +kernel
private theorem ok21_18 : ∀ y : Fin 36, entry 21 18 y.val = gram 21 18 y.val := by decide +kernel
private theorem ok21_19 : ∀ y : Fin 36, entry 21 19 y.val = gram 21 19 y.val := by decide +kernel
private theorem ok21_20 : ∀ y : Fin 36, entry 21 20 y.val = gram 21 20 y.val := by decide +kernel
private theorem ok21_21 : ∀ y : Fin 36, entry 21 21 y.val = gram 21 21 y.val := by decide +kernel
private theorem ok21_22 : ∀ y : Fin 36, entry 21 22 y.val = gram 21 22 y.val := by decide +kernel
private theorem ok21_23 : ∀ y : Fin 36, entry 21 23 y.val = gram 21 23 y.val := by decide +kernel
private theorem ok21_24 : ∀ y : Fin 36, entry 21 24 y.val = gram 21 24 y.val := by decide +kernel
private theorem ok21_25 : ∀ y : Fin 36, entry 21 25 y.val = gram 21 25 y.val := by decide +kernel
private theorem ok21_26 : ∀ y : Fin 36, entry 21 26 y.val = gram 21 26 y.val := by decide +kernel
private theorem ok21_27 : ∀ y : Fin 36, entry 21 27 y.val = gram 21 27 y.val := by decide +kernel
private theorem ok21_28 : ∀ y : Fin 36, entry 21 28 y.val = gram 21 28 y.val := by decide +kernel
private theorem ok21_29 : ∀ y : Fin 36, entry 21 29 y.val = gram 21 29 y.val := by decide +kernel
private theorem ok21_30 : ∀ y : Fin 36, entry 21 30 y.val = gram 21 30 y.val := by decide +kernel
private theorem ok21_31 : ∀ y : Fin 36, entry 21 31 y.val = gram 21 31 y.val := by decide +kernel
private theorem ok21_32 : ∀ y : Fin 36, entry 21 32 y.val = gram 21 32 y.val := by decide +kernel
private theorem ok21_33 : ∀ y : Fin 36, entry 21 33 y.val = gram 21 33 y.val := by decide +kernel
private theorem ok21_34 : ∀ y : Fin 36, entry 21 34 y.val = gram 21 34 y.val := by decide +kernel
private theorem ok21_35 : ∀ y : Fin 36, entry 21 35 y.val = gram 21 35 y.val := by decide +kernel
private theorem ok21 : ∀ x y : Fin 36, entry 21 x.val y.val = gram 21 x.val y.val
  | ⟨0,_⟩ => ok21_0
  | ⟨1,_⟩ => ok21_1
  | ⟨2,_⟩ => ok21_2
  | ⟨3,_⟩ => ok21_3
  | ⟨4,_⟩ => ok21_4
  | ⟨5,_⟩ => ok21_5
  | ⟨6,_⟩ => ok21_6
  | ⟨7,_⟩ => ok21_7
  | ⟨8,_⟩ => ok21_8
  | ⟨9,_⟩ => ok21_9
  | ⟨10,_⟩ => ok21_10
  | ⟨11,_⟩ => ok21_11
  | ⟨12,_⟩ => ok21_12
  | ⟨13,_⟩ => ok21_13
  | ⟨14,_⟩ => ok21_14
  | ⟨15,_⟩ => ok21_15
  | ⟨16,_⟩ => ok21_16
  | ⟨17,_⟩ => ok21_17
  | ⟨18,_⟩ => ok21_18
  | ⟨19,_⟩ => ok21_19
  | ⟨20,_⟩ => ok21_20
  | ⟨21,_⟩ => ok21_21
  | ⟨22,_⟩ => ok21_22
  | ⟨23,_⟩ => ok21_23
  | ⟨24,_⟩ => ok21_24
  | ⟨25,_⟩ => ok21_25
  | ⟨26,_⟩ => ok21_26
  | ⟨27,_⟩ => ok21_27
  | ⟨28,_⟩ => ok21_28
  | ⟨29,_⟩ => ok21_29
  | ⟨30,_⟩ => ok21_30
  | ⟨31,_⟩ => ok21_31
  | ⟨32,_⟩ => ok21_32
  | ⟨33,_⟩ => ok21_33
  | ⟨34,_⟩ => ok21_34
  | ⟨35,_⟩ => ok21_35
  | ⟨n+36,h⟩ => by omega
private theorem ok22_0 : ∀ y : Fin 36, entry 22 0 y.val = gram 22 0 y.val := by decide +kernel
private theorem ok22_1 : ∀ y : Fin 36, entry 22 1 y.val = gram 22 1 y.val := by decide +kernel
private theorem ok22_2 : ∀ y : Fin 36, entry 22 2 y.val = gram 22 2 y.val := by decide +kernel
private theorem ok22_3 : ∀ y : Fin 36, entry 22 3 y.val = gram 22 3 y.val := by decide +kernel
private theorem ok22_4 : ∀ y : Fin 36, entry 22 4 y.val = gram 22 4 y.val := by decide +kernel
private theorem ok22_5 : ∀ y : Fin 36, entry 22 5 y.val = gram 22 5 y.val := by decide +kernel
private theorem ok22_6 : ∀ y : Fin 36, entry 22 6 y.val = gram 22 6 y.val := by decide +kernel
private theorem ok22_7 : ∀ y : Fin 36, entry 22 7 y.val = gram 22 7 y.val := by decide +kernel
private theorem ok22_8 : ∀ y : Fin 36, entry 22 8 y.val = gram 22 8 y.val := by decide +kernel
private theorem ok22_9 : ∀ y : Fin 36, entry 22 9 y.val = gram 22 9 y.val := by decide +kernel
private theorem ok22_10 : ∀ y : Fin 36, entry 22 10 y.val = gram 22 10 y.val := by decide +kernel
private theorem ok22_11 : ∀ y : Fin 36, entry 22 11 y.val = gram 22 11 y.val := by decide +kernel
private theorem ok22_12 : ∀ y : Fin 36, entry 22 12 y.val = gram 22 12 y.val := by decide +kernel
private theorem ok22_13 : ∀ y : Fin 36, entry 22 13 y.val = gram 22 13 y.val := by decide +kernel
private theorem ok22_14 : ∀ y : Fin 36, entry 22 14 y.val = gram 22 14 y.val := by decide +kernel
private theorem ok22_15 : ∀ y : Fin 36, entry 22 15 y.val = gram 22 15 y.val := by decide +kernel
private theorem ok22_16 : ∀ y : Fin 36, entry 22 16 y.val = gram 22 16 y.val := by decide +kernel
private theorem ok22_17 : ∀ y : Fin 36, entry 22 17 y.val = gram 22 17 y.val := by decide +kernel
private theorem ok22_18 : ∀ y : Fin 36, entry 22 18 y.val = gram 22 18 y.val := by decide +kernel
private theorem ok22_19 : ∀ y : Fin 36, entry 22 19 y.val = gram 22 19 y.val := by decide +kernel
private theorem ok22_20 : ∀ y : Fin 36, entry 22 20 y.val = gram 22 20 y.val := by decide +kernel
private theorem ok22_21 : ∀ y : Fin 36, entry 22 21 y.val = gram 22 21 y.val := by decide +kernel
private theorem ok22_22 : ∀ y : Fin 36, entry 22 22 y.val = gram 22 22 y.val := by decide +kernel
private theorem ok22_23 : ∀ y : Fin 36, entry 22 23 y.val = gram 22 23 y.val := by decide +kernel
private theorem ok22_24 : ∀ y : Fin 36, entry 22 24 y.val = gram 22 24 y.val := by decide +kernel
private theorem ok22_25 : ∀ y : Fin 36, entry 22 25 y.val = gram 22 25 y.val := by decide +kernel
private theorem ok22_26 : ∀ y : Fin 36, entry 22 26 y.val = gram 22 26 y.val := by decide +kernel
private theorem ok22_27 : ∀ y : Fin 36, entry 22 27 y.val = gram 22 27 y.val := by decide +kernel
private theorem ok22_28 : ∀ y : Fin 36, entry 22 28 y.val = gram 22 28 y.val := by decide +kernel
private theorem ok22_29 : ∀ y : Fin 36, entry 22 29 y.val = gram 22 29 y.val := by decide +kernel
private theorem ok22_30 : ∀ y : Fin 36, entry 22 30 y.val = gram 22 30 y.val := by decide +kernel
private theorem ok22_31 : ∀ y : Fin 36, entry 22 31 y.val = gram 22 31 y.val := by decide +kernel
private theorem ok22_32 : ∀ y : Fin 36, entry 22 32 y.val = gram 22 32 y.val := by decide +kernel
private theorem ok22_33 : ∀ y : Fin 36, entry 22 33 y.val = gram 22 33 y.val := by decide +kernel
private theorem ok22_34 : ∀ y : Fin 36, entry 22 34 y.val = gram 22 34 y.val := by decide +kernel
private theorem ok22_35 : ∀ y : Fin 36, entry 22 35 y.val = gram 22 35 y.val := by decide +kernel
private theorem ok22 : ∀ x y : Fin 36, entry 22 x.val y.val = gram 22 x.val y.val
  | ⟨0,_⟩ => ok22_0
  | ⟨1,_⟩ => ok22_1
  | ⟨2,_⟩ => ok22_2
  | ⟨3,_⟩ => ok22_3
  | ⟨4,_⟩ => ok22_4
  | ⟨5,_⟩ => ok22_5
  | ⟨6,_⟩ => ok22_6
  | ⟨7,_⟩ => ok22_7
  | ⟨8,_⟩ => ok22_8
  | ⟨9,_⟩ => ok22_9
  | ⟨10,_⟩ => ok22_10
  | ⟨11,_⟩ => ok22_11
  | ⟨12,_⟩ => ok22_12
  | ⟨13,_⟩ => ok22_13
  | ⟨14,_⟩ => ok22_14
  | ⟨15,_⟩ => ok22_15
  | ⟨16,_⟩ => ok22_16
  | ⟨17,_⟩ => ok22_17
  | ⟨18,_⟩ => ok22_18
  | ⟨19,_⟩ => ok22_19
  | ⟨20,_⟩ => ok22_20
  | ⟨21,_⟩ => ok22_21
  | ⟨22,_⟩ => ok22_22
  | ⟨23,_⟩ => ok22_23
  | ⟨24,_⟩ => ok22_24
  | ⟨25,_⟩ => ok22_25
  | ⟨26,_⟩ => ok22_26
  | ⟨27,_⟩ => ok22_27
  | ⟨28,_⟩ => ok22_28
  | ⟨29,_⟩ => ok22_29
  | ⟨30,_⟩ => ok22_30
  | ⟨31,_⟩ => ok22_31
  | ⟨32,_⟩ => ok22_32
  | ⟨33,_⟩ => ok22_33
  | ⟨34,_⟩ => ok22_34
  | ⟨35,_⟩ => ok22_35
  | ⟨n+36,h⟩ => by omega
private theorem ok23_0 : ∀ y : Fin 36, entry 23 0 y.val = gram 23 0 y.val := by decide +kernel
private theorem ok23_1 : ∀ y : Fin 36, entry 23 1 y.val = gram 23 1 y.val := by decide +kernel
private theorem ok23_2 : ∀ y : Fin 36, entry 23 2 y.val = gram 23 2 y.val := by decide +kernel
private theorem ok23_3 : ∀ y : Fin 36, entry 23 3 y.val = gram 23 3 y.val := by decide +kernel
private theorem ok23_4 : ∀ y : Fin 36, entry 23 4 y.val = gram 23 4 y.val := by decide +kernel
private theorem ok23_5 : ∀ y : Fin 36, entry 23 5 y.val = gram 23 5 y.val := by decide +kernel
private theorem ok23_6 : ∀ y : Fin 36, entry 23 6 y.val = gram 23 6 y.val := by decide +kernel
private theorem ok23_7 : ∀ y : Fin 36, entry 23 7 y.val = gram 23 7 y.val := by decide +kernel
private theorem ok23_8 : ∀ y : Fin 36, entry 23 8 y.val = gram 23 8 y.val := by decide +kernel
private theorem ok23_9 : ∀ y : Fin 36, entry 23 9 y.val = gram 23 9 y.val := by decide +kernel
private theorem ok23_10 : ∀ y : Fin 36, entry 23 10 y.val = gram 23 10 y.val := by decide +kernel
private theorem ok23_11 : ∀ y : Fin 36, entry 23 11 y.val = gram 23 11 y.val := by decide +kernel
private theorem ok23_12 : ∀ y : Fin 36, entry 23 12 y.val = gram 23 12 y.val := by decide +kernel
private theorem ok23_13 : ∀ y : Fin 36, entry 23 13 y.val = gram 23 13 y.val := by decide +kernel
private theorem ok23_14 : ∀ y : Fin 36, entry 23 14 y.val = gram 23 14 y.val := by decide +kernel
private theorem ok23_15 : ∀ y : Fin 36, entry 23 15 y.val = gram 23 15 y.val := by decide +kernel
private theorem ok23_16 : ∀ y : Fin 36, entry 23 16 y.val = gram 23 16 y.val := by decide +kernel
private theorem ok23_17 : ∀ y : Fin 36, entry 23 17 y.val = gram 23 17 y.val := by decide +kernel
private theorem ok23_18 : ∀ y : Fin 36, entry 23 18 y.val = gram 23 18 y.val := by decide +kernel
private theorem ok23_19 : ∀ y : Fin 36, entry 23 19 y.val = gram 23 19 y.val := by decide +kernel
private theorem ok23_20 : ∀ y : Fin 36, entry 23 20 y.val = gram 23 20 y.val := by decide +kernel
private theorem ok23_21 : ∀ y : Fin 36, entry 23 21 y.val = gram 23 21 y.val := by decide +kernel
private theorem ok23_22 : ∀ y : Fin 36, entry 23 22 y.val = gram 23 22 y.val := by decide +kernel
private theorem ok23_23 : ∀ y : Fin 36, entry 23 23 y.val = gram 23 23 y.val := by decide +kernel
private theorem ok23_24 : ∀ y : Fin 36, entry 23 24 y.val = gram 23 24 y.val := by decide +kernel
private theorem ok23_25 : ∀ y : Fin 36, entry 23 25 y.val = gram 23 25 y.val := by decide +kernel
private theorem ok23_26 : ∀ y : Fin 36, entry 23 26 y.val = gram 23 26 y.val := by decide +kernel
private theorem ok23_27 : ∀ y : Fin 36, entry 23 27 y.val = gram 23 27 y.val := by decide +kernel
private theorem ok23_28 : ∀ y : Fin 36, entry 23 28 y.val = gram 23 28 y.val := by decide +kernel
private theorem ok23_29 : ∀ y : Fin 36, entry 23 29 y.val = gram 23 29 y.val := by decide +kernel
private theorem ok23_30 : ∀ y : Fin 36, entry 23 30 y.val = gram 23 30 y.val := by decide +kernel
private theorem ok23_31 : ∀ y : Fin 36, entry 23 31 y.val = gram 23 31 y.val := by decide +kernel
private theorem ok23_32 : ∀ y : Fin 36, entry 23 32 y.val = gram 23 32 y.val := by decide +kernel
private theorem ok23_33 : ∀ y : Fin 36, entry 23 33 y.val = gram 23 33 y.val := by decide +kernel
private theorem ok23_34 : ∀ y : Fin 36, entry 23 34 y.val = gram 23 34 y.val := by decide +kernel
private theorem ok23_35 : ∀ y : Fin 36, entry 23 35 y.val = gram 23 35 y.val := by decide +kernel
private theorem ok23 : ∀ x y : Fin 36, entry 23 x.val y.val = gram 23 x.val y.val
  | ⟨0,_⟩ => ok23_0
  | ⟨1,_⟩ => ok23_1
  | ⟨2,_⟩ => ok23_2
  | ⟨3,_⟩ => ok23_3
  | ⟨4,_⟩ => ok23_4
  | ⟨5,_⟩ => ok23_5
  | ⟨6,_⟩ => ok23_6
  | ⟨7,_⟩ => ok23_7
  | ⟨8,_⟩ => ok23_8
  | ⟨9,_⟩ => ok23_9
  | ⟨10,_⟩ => ok23_10
  | ⟨11,_⟩ => ok23_11
  | ⟨12,_⟩ => ok23_12
  | ⟨13,_⟩ => ok23_13
  | ⟨14,_⟩ => ok23_14
  | ⟨15,_⟩ => ok23_15
  | ⟨16,_⟩ => ok23_16
  | ⟨17,_⟩ => ok23_17
  | ⟨18,_⟩ => ok23_18
  | ⟨19,_⟩ => ok23_19
  | ⟨20,_⟩ => ok23_20
  | ⟨21,_⟩ => ok23_21
  | ⟨22,_⟩ => ok23_22
  | ⟨23,_⟩ => ok23_23
  | ⟨24,_⟩ => ok23_24
  | ⟨25,_⟩ => ok23_25
  | ⟨26,_⟩ => ok23_26
  | ⟨27,_⟩ => ok23_27
  | ⟨28,_⟩ => ok23_28
  | ⟨29,_⟩ => ok23_29
  | ⟨30,_⟩ => ok23_30
  | ⟨31,_⟩ => ok23_31
  | ⟨32,_⟩ => ok23_32
  | ⟨33,_⟩ => ok23_33
  | ⟨34,_⟩ => ok23_34
  | ⟨35,_⟩ => ok23_35
  | ⟨n+36,h⟩ => by omega
private theorem ok45_0 : ∀ y : Fin 36, entry 45 0 y.val = gram 45 0 y.val := by decide +kernel
private theorem ok45_1 : ∀ y : Fin 36, entry 45 1 y.val = gram 45 1 y.val := by decide +kernel
private theorem ok45_2 : ∀ y : Fin 36, entry 45 2 y.val = gram 45 2 y.val := by decide +kernel
private theorem ok45_3 : ∀ y : Fin 36, entry 45 3 y.val = gram 45 3 y.val := by decide +kernel
private theorem ok45_4 : ∀ y : Fin 36, entry 45 4 y.val = gram 45 4 y.val := by decide +kernel
private theorem ok45_5 : ∀ y : Fin 36, entry 45 5 y.val = gram 45 5 y.val := by decide +kernel
private theorem ok45_6 : ∀ y : Fin 36, entry 45 6 y.val = gram 45 6 y.val := by decide +kernel
private theorem ok45_7 : ∀ y : Fin 36, entry 45 7 y.val = gram 45 7 y.val := by decide +kernel
private theorem ok45_8 : ∀ y : Fin 36, entry 45 8 y.val = gram 45 8 y.val := by decide +kernel
private theorem ok45_9 : ∀ y : Fin 36, entry 45 9 y.val = gram 45 9 y.val := by decide +kernel
private theorem ok45_10 : ∀ y : Fin 36, entry 45 10 y.val = gram 45 10 y.val := by decide +kernel
private theorem ok45_11 : ∀ y : Fin 36, entry 45 11 y.val = gram 45 11 y.val := by decide +kernel
private theorem ok45_12 : ∀ y : Fin 36, entry 45 12 y.val = gram 45 12 y.val := by decide +kernel
private theorem ok45_13 : ∀ y : Fin 36, entry 45 13 y.val = gram 45 13 y.val := by decide +kernel
private theorem ok45_14 : ∀ y : Fin 36, entry 45 14 y.val = gram 45 14 y.val := by decide +kernel
private theorem ok45_15 : ∀ y : Fin 36, entry 45 15 y.val = gram 45 15 y.val := by decide +kernel
private theorem ok45_16 : ∀ y : Fin 36, entry 45 16 y.val = gram 45 16 y.val := by decide +kernel
private theorem ok45_17 : ∀ y : Fin 36, entry 45 17 y.val = gram 45 17 y.val := by decide +kernel
private theorem ok45_18 : ∀ y : Fin 36, entry 45 18 y.val = gram 45 18 y.val := by decide +kernel
private theorem ok45_19 : ∀ y : Fin 36, entry 45 19 y.val = gram 45 19 y.val := by decide +kernel
private theorem ok45_20 : ∀ y : Fin 36, entry 45 20 y.val = gram 45 20 y.val := by decide +kernel
private theorem ok45_21 : ∀ y : Fin 36, entry 45 21 y.val = gram 45 21 y.val := by decide +kernel
private theorem ok45_22 : ∀ y : Fin 36, entry 45 22 y.val = gram 45 22 y.val := by decide +kernel
private theorem ok45_23 : ∀ y : Fin 36, entry 45 23 y.val = gram 45 23 y.val := by decide +kernel
private theorem ok45_24 : ∀ y : Fin 36, entry 45 24 y.val = gram 45 24 y.val := by decide +kernel
private theorem ok45_25 : ∀ y : Fin 36, entry 45 25 y.val = gram 45 25 y.val := by decide +kernel
private theorem ok45_26 : ∀ y : Fin 36, entry 45 26 y.val = gram 45 26 y.val := by decide +kernel
private theorem ok45_27 : ∀ y : Fin 36, entry 45 27 y.val = gram 45 27 y.val := by decide +kernel
private theorem ok45_28 : ∀ y : Fin 36, entry 45 28 y.val = gram 45 28 y.val := by decide +kernel
private theorem ok45_29 : ∀ y : Fin 36, entry 45 29 y.val = gram 45 29 y.val := by decide +kernel
private theorem ok45_30 : ∀ y : Fin 36, entry 45 30 y.val = gram 45 30 y.val := by decide +kernel
private theorem ok45_31 : ∀ y : Fin 36, entry 45 31 y.val = gram 45 31 y.val := by decide +kernel
private theorem ok45_32 : ∀ y : Fin 36, entry 45 32 y.val = gram 45 32 y.val := by decide +kernel
private theorem ok45_33 : ∀ y : Fin 36, entry 45 33 y.val = gram 45 33 y.val := by decide +kernel
private theorem ok45_34 : ∀ y : Fin 36, entry 45 34 y.val = gram 45 34 y.val := by decide +kernel
private theorem ok45_35 : ∀ y : Fin 36, entry 45 35 y.val = gram 45 35 y.val := by decide +kernel
private theorem ok45 : ∀ x y : Fin 36, entry 45 x.val y.val = gram 45 x.val y.val
  | ⟨0,_⟩ => ok45_0
  | ⟨1,_⟩ => ok45_1
  | ⟨2,_⟩ => ok45_2
  | ⟨3,_⟩ => ok45_3
  | ⟨4,_⟩ => ok45_4
  | ⟨5,_⟩ => ok45_5
  | ⟨6,_⟩ => ok45_6
  | ⟨7,_⟩ => ok45_7
  | ⟨8,_⟩ => ok45_8
  | ⟨9,_⟩ => ok45_9
  | ⟨10,_⟩ => ok45_10
  | ⟨11,_⟩ => ok45_11
  | ⟨12,_⟩ => ok45_12
  | ⟨13,_⟩ => ok45_13
  | ⟨14,_⟩ => ok45_14
  | ⟨15,_⟩ => ok45_15
  | ⟨16,_⟩ => ok45_16
  | ⟨17,_⟩ => ok45_17
  | ⟨18,_⟩ => ok45_18
  | ⟨19,_⟩ => ok45_19
  | ⟨20,_⟩ => ok45_20
  | ⟨21,_⟩ => ok45_21
  | ⟨22,_⟩ => ok45_22
  | ⟨23,_⟩ => ok45_23
  | ⟨24,_⟩ => ok45_24
  | ⟨25,_⟩ => ok45_25
  | ⟨26,_⟩ => ok45_26
  | ⟨27,_⟩ => ok45_27
  | ⟨28,_⟩ => ok45_28
  | ⟨29,_⟩ => ok45_29
  | ⟨30,_⟩ => ok45_30
  | ⟨31,_⟩ => ok45_31
  | ⟨32,_⟩ => ok45_32
  | ⟨33,_⟩ => ok45_33
  | ⟨34,_⟩ => ok45_34
  | ⟨35,_⟩ => ok45_35
  | ⟨n+36,h⟩ => by omega
private theorem ok46_0 : ∀ y : Fin 36, entry 46 0 y.val = gram 46 0 y.val := by decide +kernel
private theorem ok46_1 : ∀ y : Fin 36, entry 46 1 y.val = gram 46 1 y.val := by decide +kernel
private theorem ok46_2 : ∀ y : Fin 36, entry 46 2 y.val = gram 46 2 y.val := by decide +kernel
private theorem ok46_3 : ∀ y : Fin 36, entry 46 3 y.val = gram 46 3 y.val := by decide +kernel
private theorem ok46_4 : ∀ y : Fin 36, entry 46 4 y.val = gram 46 4 y.val := by decide +kernel
private theorem ok46_5 : ∀ y : Fin 36, entry 46 5 y.val = gram 46 5 y.val := by decide +kernel
private theorem ok46_6 : ∀ y : Fin 36, entry 46 6 y.val = gram 46 6 y.val := by decide +kernel
private theorem ok46_7 : ∀ y : Fin 36, entry 46 7 y.val = gram 46 7 y.val := by decide +kernel
private theorem ok46_8 : ∀ y : Fin 36, entry 46 8 y.val = gram 46 8 y.val := by decide +kernel
private theorem ok46_9 : ∀ y : Fin 36, entry 46 9 y.val = gram 46 9 y.val := by decide +kernel
private theorem ok46_10 : ∀ y : Fin 36, entry 46 10 y.val = gram 46 10 y.val := by decide +kernel
private theorem ok46_11 : ∀ y : Fin 36, entry 46 11 y.val = gram 46 11 y.val := by decide +kernel
private theorem ok46_12 : ∀ y : Fin 36, entry 46 12 y.val = gram 46 12 y.val := by decide +kernel
private theorem ok46_13 : ∀ y : Fin 36, entry 46 13 y.val = gram 46 13 y.val := by decide +kernel
private theorem ok46_14 : ∀ y : Fin 36, entry 46 14 y.val = gram 46 14 y.val := by decide +kernel
private theorem ok46_15 : ∀ y : Fin 36, entry 46 15 y.val = gram 46 15 y.val := by decide +kernel
private theorem ok46_16 : ∀ y : Fin 36, entry 46 16 y.val = gram 46 16 y.val := by decide +kernel
private theorem ok46_17 : ∀ y : Fin 36, entry 46 17 y.val = gram 46 17 y.val := by decide +kernel
private theorem ok46_18 : ∀ y : Fin 36, entry 46 18 y.val = gram 46 18 y.val := by decide +kernel
private theorem ok46_19 : ∀ y : Fin 36, entry 46 19 y.val = gram 46 19 y.val := by decide +kernel
private theorem ok46_20 : ∀ y : Fin 36, entry 46 20 y.val = gram 46 20 y.val := by decide +kernel
private theorem ok46_21 : ∀ y : Fin 36, entry 46 21 y.val = gram 46 21 y.val := by decide +kernel
private theorem ok46_22 : ∀ y : Fin 36, entry 46 22 y.val = gram 46 22 y.val := by decide +kernel
private theorem ok46_23 : ∀ y : Fin 36, entry 46 23 y.val = gram 46 23 y.val := by decide +kernel
private theorem ok46_24 : ∀ y : Fin 36, entry 46 24 y.val = gram 46 24 y.val := by decide +kernel
private theorem ok46_25 : ∀ y : Fin 36, entry 46 25 y.val = gram 46 25 y.val := by decide +kernel
private theorem ok46_26 : ∀ y : Fin 36, entry 46 26 y.val = gram 46 26 y.val := by decide +kernel
private theorem ok46_27 : ∀ y : Fin 36, entry 46 27 y.val = gram 46 27 y.val := by decide +kernel
private theorem ok46_28 : ∀ y : Fin 36, entry 46 28 y.val = gram 46 28 y.val := by decide +kernel
private theorem ok46_29 : ∀ y : Fin 36, entry 46 29 y.val = gram 46 29 y.val := by decide +kernel
private theorem ok46_30 : ∀ y : Fin 36, entry 46 30 y.val = gram 46 30 y.val := by decide +kernel
private theorem ok46_31 : ∀ y : Fin 36, entry 46 31 y.val = gram 46 31 y.val := by decide +kernel
private theorem ok46_32 : ∀ y : Fin 36, entry 46 32 y.val = gram 46 32 y.val := by decide +kernel
private theorem ok46_33 : ∀ y : Fin 36, entry 46 33 y.val = gram 46 33 y.val := by decide +kernel
private theorem ok46_34 : ∀ y : Fin 36, entry 46 34 y.val = gram 46 34 y.val := by decide +kernel
private theorem ok46_35 : ∀ y : Fin 36, entry 46 35 y.val = gram 46 35 y.val := by decide +kernel
private theorem ok46 : ∀ x y : Fin 36, entry 46 x.val y.val = gram 46 x.val y.val
  | ⟨0,_⟩ => ok46_0
  | ⟨1,_⟩ => ok46_1
  | ⟨2,_⟩ => ok46_2
  | ⟨3,_⟩ => ok46_3
  | ⟨4,_⟩ => ok46_4
  | ⟨5,_⟩ => ok46_5
  | ⟨6,_⟩ => ok46_6
  | ⟨7,_⟩ => ok46_7
  | ⟨8,_⟩ => ok46_8
  | ⟨9,_⟩ => ok46_9
  | ⟨10,_⟩ => ok46_10
  | ⟨11,_⟩ => ok46_11
  | ⟨12,_⟩ => ok46_12
  | ⟨13,_⟩ => ok46_13
  | ⟨14,_⟩ => ok46_14
  | ⟨15,_⟩ => ok46_15
  | ⟨16,_⟩ => ok46_16
  | ⟨17,_⟩ => ok46_17
  | ⟨18,_⟩ => ok46_18
  | ⟨19,_⟩ => ok46_19
  | ⟨20,_⟩ => ok46_20
  | ⟨21,_⟩ => ok46_21
  | ⟨22,_⟩ => ok46_22
  | ⟨23,_⟩ => ok46_23
  | ⟨24,_⟩ => ok46_24
  | ⟨25,_⟩ => ok46_25
  | ⟨26,_⟩ => ok46_26
  | ⟨27,_⟩ => ok46_27
  | ⟨28,_⟩ => ok46_28
  | ⟨29,_⟩ => ok46_29
  | ⟨30,_⟩ => ok46_30
  | ⟨31,_⟩ => ok46_31
  | ⟨32,_⟩ => ok46_32
  | ⟨33,_⟩ => ok46_33
  | ⟨34,_⟩ => ok46_34
  | ⟨35,_⟩ => ok46_35
  | ⟨n+36,h⟩ => by omega
private theorem ok2 (x y : Fin 36) : entry 2 x.val y.val = gram 2 x.val y.val := rfl
private theorem ok6 (x y : Fin 36) : entry 6 x.val y.val = gram 6 x.val y.val := rfl
private theorem ok7 (x y : Fin 36) : entry 7 x.val y.val = gram 7 x.val y.val := rfl
private theorem ok8 (x y : Fin 36) : entry 8 x.val y.val = gram 8 x.val y.val := rfl
private theorem ok10 (x y : Fin 36) : entry 10 x.val y.val = gram 10 x.val y.val := rfl
private theorem ok11 (x y : Fin 36) : entry 11 x.val y.val = gram 11 x.val y.val := rfl
private theorem ok12 (x y : Fin 36) : entry 12 x.val y.val = gram 12 x.val y.val := rfl
private theorem ok13 (x y : Fin 36) : entry 13 x.val y.val = gram 13 x.val y.val := rfl
private theorem ok14 (x y : Fin 36) : entry 14 x.val y.val = gram 14 x.val y.val := rfl
private theorem ok17 (x y : Fin 36) : entry 17 x.val y.val = gram 17 x.val y.val := rfl
private theorem ok18 (x y : Fin 36) : entry 18 x.val y.val = gram 18 x.val y.val := rfl
private theorem ok19 (x y : Fin 36) : entry 19 x.val y.val = gram 19 x.val y.val := rfl
private theorem ok20 (x y : Fin 36) : entry 20 x.val y.val = gram 20 x.val y.val := rfl
private theorem ok24 (x y : Fin 36) : entry 24 x.val y.val = gram 24 x.val y.val := rfl
private theorem ok25 (x y : Fin 36) : entry 25 x.val y.val = gram 25 x.val y.val := rfl
private theorem ok26 (x y : Fin 36) : entry 26 x.val y.val = gram 26 x.val y.val := rfl
private theorem ok27 (x y : Fin 36) : entry 27 x.val y.val = gram 27 x.val y.val := rfl
private theorem ok28 (x y : Fin 36) : entry 28 x.val y.val = gram 28 x.val y.val := rfl
private theorem ok29 (x y : Fin 36) : entry 29 x.val y.val = gram 29 x.val y.val := rfl
private theorem ok30 (x y : Fin 36) : entry 30 x.val y.val = gram 30 x.val y.val := rfl
private theorem ok31 (x y : Fin 36) : entry 31 x.val y.val = gram 31 x.val y.val := rfl
private theorem ok32 (x y : Fin 36) : entry 32 x.val y.val = gram 32 x.val y.val := rfl
private theorem ok33 (x y : Fin 36) : entry 33 x.val y.val = gram 33 x.val y.val := rfl
private theorem ok34 (x y : Fin 36) : entry 34 x.val y.val = gram 34 x.val y.val := rfl
private theorem ok35 (x y : Fin 36) : entry 35 x.val y.val = gram 35 x.val y.val := rfl
private theorem ok36 (x y : Fin 36) : entry 36 x.val y.val = gram 36 x.val y.val := rfl
private theorem ok37 (x y : Fin 36) : entry 37 x.val y.val = gram 37 x.val y.val := rfl
private theorem ok38 (x y : Fin 36) : entry 38 x.val y.val = gram 38 x.val y.val := rfl
private theorem ok39 (x y : Fin 36) : entry 39 x.val y.val = gram 39 x.val y.val := rfl
private theorem ok40 (x y : Fin 36) : entry 40 x.val y.val = gram 40 x.val y.val := rfl
private theorem ok41 (x y : Fin 36) : entry 41 x.val y.val = gram 41 x.val y.val := rfl
private theorem ok42 (x y : Fin 36) : entry 42 x.val y.val = gram 42 x.val y.val := rfl
private theorem ok43 (x y : Fin 36) : entry 43 x.val y.val = gram 43 x.val y.val := rfl
private theorem ok44 (x y : Fin 36) : entry 44 x.val y.val = gram 44 x.val y.val := rfl
private theorem ok47 (x y : Fin 36) : entry 47 x.val y.val = gram 47 x.val y.val := rfl
private theorem exactEntry : ∀ (p : Fin 48) (x y : Fin 36), entry p.val x.val y.val = gram p.val x.val y.val
  | ⟨0,_⟩ => ok0
  | ⟨1,_⟩ => ok1
  | ⟨2,_⟩ => ok2
  | ⟨3,_⟩ => ok3
  | ⟨4,_⟩ => ok4
  | ⟨5,_⟩ => ok5
  | ⟨6,_⟩ => ok6
  | ⟨7,_⟩ => ok7
  | ⟨8,_⟩ => ok8
  | ⟨9,_⟩ => ok9
  | ⟨10,_⟩ => ok10
  | ⟨11,_⟩ => ok11
  | ⟨12,_⟩ => ok12
  | ⟨13,_⟩ => ok13
  | ⟨14,_⟩ => ok14
  | ⟨15,_⟩ => ok15
  | ⟨16,_⟩ => ok16
  | ⟨17,_⟩ => ok17
  | ⟨18,_⟩ => ok18
  | ⟨19,_⟩ => ok19
  | ⟨20,_⟩ => ok20
  | ⟨21,_⟩ => ok21
  | ⟨22,_⟩ => ok22
  | ⟨23,_⟩ => ok23
  | ⟨24,_⟩ => ok24
  | ⟨25,_⟩ => ok25
  | ⟨26,_⟩ => ok26
  | ⟨27,_⟩ => ok27
  | ⟨28,_⟩ => ok28
  | ⟨29,_⟩ => ok29
  | ⟨30,_⟩ => ok30
  | ⟨31,_⟩ => ok31
  | ⟨32,_⟩ => ok32
  | ⟨33,_⟩ => ok33
  | ⟨34,_⟩ => ok34
  | ⟨35,_⟩ => ok35
  | ⟨36,_⟩ => ok36
  | ⟨37,_⟩ => ok37
  | ⟨38,_⟩ => ok38
  | ⟨39,_⟩ => ok39
  | ⟨40,_⟩ => ok40
  | ⟨41,_⟩ => ok41
  | ⟨42,_⟩ => ok42
  | ⟨43,_⟩ => ok43
  | ⟨44,_⟩ => ok44
  | ⟨45,_⟩ => ok45
  | ⟨46,_⟩ => ok46
  | ⟨47,_⟩ => ok47
  | ⟨n+48,h⟩ => by omega

def cachedGram : Gram := fun p x y =>
  if p < 48 ∧ x < 36 ∧ y < 36 then entry p x y else gram p x y

theorem cachedGram_eq : cachedGram = gram := by
  funext p x y
  unfold cachedGram
  split
  · rename_i h
    exact exactEntry ⟨p,h.1⟩ ⟨x,h.2.1⟩ ⟨y,h.2.2⟩
  · rfl

def cachedScore := netScore shape weights cachedGram

theorem cachedScore_eq : cachedScore = score := by rw [cachedScore,cachedGram_eq]; rfl

end CH.CompromiseGeneric.Rays.d13_h16_step3_4
