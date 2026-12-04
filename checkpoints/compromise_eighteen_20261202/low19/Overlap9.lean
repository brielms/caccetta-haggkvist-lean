import checkpoints.compromise_eighteen_20261202.low19.CellSpec

namespace CH.CompromiseEighteen.Low19.Overlap9
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def pop : Index → ℕ := ![9,8,9,7,10,9,1,1]
def price : Index → ℤ := ![110092,-62052,287059,-19683,-114720,-188222,-20,-20]
def weight : Index → Index → ℤ := ![![-11798,0,0,-19663,0,0,0,0],![0,0,0,4135,0,0,0,0],![0,0,-11798,-19663,0,-19663,0,0],![0,0,0,-19663,-19663,-19663,0,0],![0,-6203,0,2796,-7022,-1814,0,0],![0,0,0,-1186,-8427,-7022,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0]]

theorem mass : 0<∑ j, price j*(pop j:ℤ) := by decide

theorem local0 (o i : Index → ℕ) (H : Profile pop 0 o i) :
    (110092:ℤ)+((-11798:ℤ)*(o 0:ℤ) + (-19663:ℤ)*(o 3:ℤ))≤(-11798:ℤ)*(i 0:ℤ) := by
  have d := H.degree
  have h := H.ceiling
  rw [sum8] at d h
  have cap0 := H.apart 0
  norm_num [pop,Matrix.cons_val_succ] at cap0
  have cap1 := H.apart 1
  norm_num [pop,Matrix.cons_val_succ] at cap1
  have o1 := H.noOut 1 (by decide)
  have cap2 := H.apart 2
  norm_num [pop,Matrix.cons_val_succ] at cap2
  have i2 := H.noIn 2 (by decide)
  have cap3 := H.apart 3
  norm_num [pop,Matrix.cons_val_succ] at cap3
  have i3 := H.noIn 3 (by decide)
  have cap4 := H.apart 4
  norm_num [pop,Matrix.cons_val_succ] at cap4
  have o4 := H.noOut 4 (by decide)
  have cap5 := H.apart 5
  norm_num [pop,Matrix.cons_val_succ] at cap5
  have o5 := H.noOut 5 (by decide)
  have i5 := H.noIn 5 (by decide)
  have cap6 := H.apart 6
  norm_num [pop,Matrix.cons_val_succ] at cap6
  have o6 := H.noOut 6 (by decide)
  have i6 := H.yesIn 6 (by decide) (by decide)
  change i 6=1 at i6
  have cap7 := H.apart 7
  norm_num [pop,Matrix.cons_val_succ] at cap7
  have o7 := H.noOut 7 (by decide)
  have i7 := H.yesIn 7 (by decide) (by decide)
  change i 7=1 at i7
  by_cases z0 : o 0=0
  ·
    exfalso
    omega
  ·
    by_cases z2 : o 2=0
    ·
      exfalso
      omega
    ·
      by_cases z3 : o 3=0
      ·
        exfalso
        omega
      ·
        have ub2 : o 2≤9 := by omega
        have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
        have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*1≤75 := by
          have hit : 0<(o 0) := by omega
          norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
          omega
        have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19663 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.zero_le (i 0)) (Nat.mul_le_mul_left 19663 o1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19663 ub2) (Nat.mul_le_mul_left 11799 (Nat.zero_le (i 2)))) (Nat.add_le_add (Nat.mul_le_mul_left 11799 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 19663 o4.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19663 o5.le) (Nat.mul_le_mul_left 19663 o6.le)) (Nat.add_le_add (Nat.mul_le_mul_left 19663 o7.le) (Nat.mul_le_mul_left 3933 g0))))
        push_cast at combined
        linarith only [combined]

theorem local1 (o i : Index → ℕ) (H : Profile pop 1 o i) :
    (-62052:ℤ)+((4135:ℤ)*(o 3:ℤ))≤(-6203:ℤ)*(i 4:ℤ) := by
  have d := H.degree
  have h := H.ceiling
  rw [sum8] at d h
  have cap0 := H.apart 0
  norm_num [pop,Matrix.cons_val_succ] at cap0
  have i0 := H.noIn 0 (by decide)
  have cap1 := H.apart 1
  norm_num [pop,Matrix.cons_val_succ] at cap1
  have cap2 := H.apart 2
  norm_num [pop,Matrix.cons_val_succ] at cap2
  have i2 := H.noIn 2 (by decide)
  have cap3 := H.apart 3
  norm_num [pop,Matrix.cons_val_succ] at cap3
  have i3 := H.noIn 3 (by decide)
  have cap4 := H.apart 4
  norm_num [pop,Matrix.cons_val_succ] at cap4
  have o4 := H.noOut 4 (by decide)
  have cap5 := H.apart 5
  norm_num [pop,Matrix.cons_val_succ] at cap5
  have o5 := H.noOut 5 (by decide)
  have cap6 := H.apart 6
  norm_num [pop,Matrix.cons_val_succ] at cap6
  have o6 := H.noOut 6 (by decide)
  have i6 := H.yesIn 6 (by decide) (by decide)
  change i 6=1 at i6
  have cap7 := H.apart 7
  norm_num [pop,Matrix.cons_val_succ] at cap7
  have o7 := H.yesOut 7 (by decide) (by decide)
  change o 7=1 at o7
  have i7 := H.noIn 7 (by decide)
  by_cases z0 : o 0=0
  ·
    by_cases z1 : o 1=0
    ·
      exfalso
      omega
    ·
      by_cases z2 : o 2=0
      ·
        exfalso
        omega
      ·
        by_cases z3 : o 3=0
        ·
          exfalso
          omega
        ·
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*0≤78 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 6204 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 6204 (Nat.zero_le (i 5))))) (Nat.mul_le_mul_left 2068 g3))
          push_cast at combined
          linarith only [combined]
  ·
    by_cases z1 : o 1=0
    ·
      by_cases z2 : o 2=0
      ·
        exfalso
        omega
      ·
        by_cases z3 : o 3=0
        ·
          have ub12 : i 4≤10 := by omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.mul_le_mul_left 4135 z3.le) (Nat.mul_le_mul_left 6203 ub12))
          push_cast at combined
          linarith only [combined]
        ·
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*0≤78 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 6204 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 6204 (Nat.zero_le (i 5))))) (Nat.mul_le_mul_left 2068 g3))
          push_cast at combined
          linarith only [combined]
    ·
      by_cases z2 : o 2=0
      ·
        by_cases z3 : o 3=0
        ·
          exfalso
          omega
        ·
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*0≤78 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 6204 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 6204 (Nat.zero_le (i 5))))) (Nat.mul_le_mul_left 2068 g3))
          push_cast at combined
          linarith only [combined]
      ·
        by_cases z3 : o 3=0
        ·
          have ub12 : i 4≤10 := by omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.mul_le_mul_left 4135 z3.le) (Nat.mul_le_mul_left 6203 ub12))
          push_cast at combined
          linarith only [combined]
        ·
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*0≤78 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 6204 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 6204 (Nat.zero_le (i 5))))) (Nat.mul_le_mul_left 2068 g3))
          push_cast at combined
          linarith only [combined]

theorem local2 (o i : Index → ℕ) (H : Profile pop 2 o i) :
    (287059:ℤ)+((-11798:ℤ)*(o 2:ℤ) + (-19663:ℤ)*(o 3:ℤ) + (-19663:ℤ)*(o 5:ℤ))≤(-11798:ℤ)*(i 2:ℤ) := by
  have d := H.degree
  have h := H.ceiling
  rw [sum8] at d h
  have cap0 := H.apart 0
  norm_num [pop,Matrix.cons_val_succ] at cap0
  have o0 := H.noOut 0 (by decide)
  have cap1 := H.apart 1
  norm_num [pop,Matrix.cons_val_succ] at cap1
  have o1 := H.noOut 1 (by decide)
  have cap2 := H.apart 2
  norm_num [pop,Matrix.cons_val_succ] at cap2
  have cap3 := H.apart 3
  norm_num [pop,Matrix.cons_val_succ] at cap3
  have i3 := H.noIn 3 (by decide)
  have cap4 := H.apart 4
  norm_num [pop,Matrix.cons_val_succ] at cap4
  have o4 := H.noOut 4 (by decide)
  have cap5 := H.apart 5
  norm_num [pop,Matrix.cons_val_succ] at cap5
  have i5 := H.noIn 5 (by decide)
  have cap6 := H.apart 6
  norm_num [pop,Matrix.cons_val_succ] at cap6
  have o6 := H.noOut 6 (by decide)
  have i6 := H.noIn 6 (by decide)
  have cap7 := H.apart 7
  norm_num [pop,Matrix.cons_val_succ] at cap7
  have o7 := H.noOut 7 (by decide)
  have i7 := H.yesIn 7 (by decide) (by decide)
  change i 7=1 at i7
  by_cases z2 : o 2=0
  ·
    exfalso
    omega
  ·
    by_cases z3 : o 3=0
    ·
      exfalso
      omega
    ·
      by_cases z5 : o 5=0
      ·
        exfalso
        omega
      ·
        have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
        have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*1≤75 := by
          have hit : 0<(o 2) := by omega
          norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
          omega
        have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19663 d.ge) (Nat.mul_le_mul_left 19663 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 19663 o1.le) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 2)) (Nat.mul_le_mul_left 11799 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 19663 o4.le) (Nat.mul_le_mul_left 11799 (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19663 o6.le) (Nat.mul_le_mul_left 19663 o7.le)) (Nat.mul_le_mul_left 3933 g2)))
        push_cast at combined
        linarith only [combined]

theorem local3 (o i : Index → ℕ) (H : Profile pop 3 o i) :
    (-19683:ℤ)+((-19663:ℤ)*(o 3:ℤ) + (-19663:ℤ)*(o 4:ℤ) + (-19663:ℤ)*(o 5:ℤ))≤(-19663:ℤ)*(i 0:ℤ) + (4135:ℤ)*(i 1:ℤ) + (-19663:ℤ)*(i 2:ℤ) + (-19663:ℤ)*(i 3:ℤ) + (2796:ℤ)*(i 4:ℤ) + (-1186:ℤ)*(i 5:ℤ) := by
  have d := H.degree
  have h := H.ceiling
  rw [sum8] at d h
  have cap0 := H.apart 0
  norm_num [pop,Matrix.cons_val_succ] at cap0
  have o0 := H.noOut 0 (by decide)
  have cap1 := H.apart 1
  norm_num [pop,Matrix.cons_val_succ] at cap1
  have o1 := H.noOut 1 (by decide)
  have cap2 := H.apart 2
  norm_num [pop,Matrix.cons_val_succ] at cap2
  have o2 := H.noOut 2 (by decide)
  have cap3 := H.apart 3
  norm_num [pop,Matrix.cons_val_succ] at cap3
  have cap4 := H.apart 4
  norm_num [pop,Matrix.cons_val_succ] at cap4
  have cap5 := H.apart 5
  norm_num [pop,Matrix.cons_val_succ] at cap5
  have cap6 := H.apart 6
  norm_num [pop,Matrix.cons_val_succ] at cap6
  have o6 := H.noOut 6 (by decide)
  have i6 := H.noIn 6 (by decide)
  have cap7 := H.apart 7
  norm_num [pop,Matrix.cons_val_succ] at cap7
  have o7 := H.noOut 7 (by decide)
  have i7 := H.noIn 7 (by decide)
  by_cases z3 : o 3=0
  ·
    by_cases z4 : o 4=0
    ·
      exfalso
      omega
    ·
      by_cases z5 : o 5=0
      ·
        exfalso
        omega
      ·
        have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19663 d.ge) (Nat.mul_le_mul_left 19663 h)) (Nat.add_le_add (Nat.mul_le_mul_left 19663 o0.le) (Nat.mul_le_mul_left 19663 o1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23798 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 19663 o2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 22459 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 18477 (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19663 o6.le) (Nat.mul_le_mul_left 19663 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 19663 o7.le) (Nat.mul_le_mul_left 19663 (Nat.zero_le (i 7))))))
        push_cast at combined
        linarith only [combined]
  ·
    by_cases z4 : o 4=0
    ·
      exfalso
      omega
    ·
      by_cases z5 : o 5=0
      ·
        exfalso
        omega
      ·
        have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19663 d.ge) (Nat.mul_le_mul_left 19663 h)) (Nat.add_le_add (Nat.mul_le_mul_left 19663 o0.le) (Nat.mul_le_mul_left 19663 o1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23798 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 19663 o2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 22459 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 18477 (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19663 o6.le) (Nat.mul_le_mul_left 19663 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 19663 o7.le) (Nat.mul_le_mul_left 19663 (Nat.zero_le (i 7))))))
        push_cast at combined
        linarith only [combined]

theorem local4 (o i : Index → ℕ) (H : Profile pop 4 o i) :
    (-114720:ℤ)+((-6203:ℤ)*(o 1:ℤ) + (2796:ℤ)*(o 3:ℤ) + (-7022:ℤ)*(o 4:ℤ) + (-1814:ℤ)*(o 5:ℤ))≤(-19663:ℤ)*(i 3:ℤ) + (-7022:ℤ)*(i 4:ℤ) + (-8427:ℤ)*(i 5:ℤ) := by
  have d := H.degree
  have h := H.ceiling
  rw [sum8] at d h
  have cap0 := H.apart 0
  norm_num [pop,Matrix.cons_val_succ] at cap0
  have i0 := H.noIn 0 (by decide)
  have cap1 := H.apart 1
  norm_num [pop,Matrix.cons_val_succ] at cap1
  have i1 := H.noIn 1 (by decide)
  have cap2 := H.apart 2
  norm_num [pop,Matrix.cons_val_succ] at cap2
  have i2 := H.noIn 2 (by decide)
  have cap3 := H.apart 3
  norm_num [pop,Matrix.cons_val_succ] at cap3
  have cap4 := H.apart 4
  norm_num [pop,Matrix.cons_val_succ] at cap4
  have cap5 := H.apart 5
  norm_num [pop,Matrix.cons_val_succ] at cap5
  have cap6 := H.apart 6
  norm_num [pop,Matrix.cons_val_succ] at cap6
  have o6 := H.yesOut 6 (by decide) (by decide)
  change o 6=1 at o6
  have i6 := H.noIn 6 (by decide)
  have cap7 := H.apart 7
  norm_num [pop,Matrix.cons_val_succ] at cap7
  have o7 := H.yesOut 7 (by decide) (by decide)
  change o 7=1 at o7
  have i7 := H.noIn 7 (by decide)
  by_cases z0 : o 0=0
  ·
    by_cases z1 : o 1=0
    ·
      by_cases z2 : o 2=0
      ·
        by_cases z3 : o 3=0
        ·
          by_cases z4 : o 4=0
          ·
            exfalso
            omega
          ·
            by_cases z5 : o 5=0
            ·
              exfalso
              omega
            ·
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤7 := by omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14044 d.ge) (Nat.mul_le_mul_left 14044 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7841 z1.le) (Nat.mul_le_mul_left 14044 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16840 z3.le) (Nat.mul_le_mul_left 19663 ub11)) (Nat.add_le_add (Nat.mul_le_mul_left 7022 cap4) (Nat.mul_le_mul_left 8427 cap5)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3803 ub5) (Nat.mul_le_mul_left 14044 ub6)) (Nat.mul_le_mul_left 14044 ub7)))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              exfalso
              omega
            ·
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14526 d.ge) (Nat.mul_le_mul_left 14526 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 8323 z1.le) (Nat.mul_le_mul_left 14526 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12641 cap3) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.zero_le (i 3)) (Nat.mul_le_mul_left 7504 z4.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 1405 cap5)) (Nat.add_le_add (Nat.mul_le_mul_left 11307 ub5) (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14526 ub6) (Nat.mul_le_mul_left 14526 ub7)) (Nat.mul_le_mul_left 2341 g3))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have ub4 : o 4≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14058 d.ge) (Nat.mul_le_mul_left 14058 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7855 z1.le) (Nat.mul_le_mul_left 14058 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11236 cap3) (Nat.mul_le_mul_left 7036 ub4)) (Nat.add_le_add (Nat.mul_le_mul_left 1405 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 12244 z5.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14058 ub6) (Nat.mul_le_mul_left 14058 ub7)) (Nat.mul_le_mul_left 2809 g3)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos3 : 1≤o 3 := by omega
              have ub3 : o 3≤7 := by omega
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤7 := by omega
              have ub12 : i 4≤9 := by omega
              have ub13 : i 5≤9 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7022 d.ge) (Nat.mul_le_mul_left 7022 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 819 z1.le) (Nat.mul_le_mul_left 7022 z2.le))) (Nat.add_le_add (Nat.add_le_add ub3 (Nat.mul_le_mul_left 3291 pos3)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 12641 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub12 (Nat.mul_le_mul_left 5208 ub5)) (Nat.add_le_add (Nat.mul_le_mul_left 11236 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7022 ub6) (Nat.mul_le_mul_left 7022 ub7)) (Nat.mul_le_mul_left 6554 g3))))
              push_cast at combined
              linarith only [combined]
      ·
        by_cases z3 : o 3=0
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              exfalso
              omega
            ·
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8427 d.ge) (Nat.mul_le_mul_left 8427 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2224 z1.le) (Nat.mul_le_mul_left 7023 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 2)) (Nat.mul_le_mul_left 12642 (Nat.zero_le (i 2)))) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 6542 z3.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 1405 z4.le)) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.zero_le (o 5)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1932 ub5) (Nat.mul_le_mul_left 11238 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 8427 ub6) (Nat.mul_le_mul_left 7023 (Nat.zero_le (i 6))))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8427 ub7) (Nat.mul_le_mul_left 4214 g2)) (Nat.mul_le_mul_left 2341 g11)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have ub2 : o 2≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤9 := by omega
              have ub11 : i 3≤7 := by omega
              have ub13 : i 5≤9 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14044 d.ge) (Nat.mul_le_mul_left 14044 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7841 z1.le) (Nat.mul_le_mul_left 936 ub2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19663 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 16840 z3.le) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7022 cap4) (Nat.mul_le_mul_left 12230 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 11236 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14044 ub6) (Nat.mul_le_mul_left 14044 ub7)) (Nat.mul_le_mul_left 6554 g2))))
              push_cast at combined
              linarith only [combined]
            ·
              have ub3 : o 3≤7 := by omega
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub9 : i 1≤8 := by omega
              have ub11 : i 3≤7 := by omega
              have ub12 : i 4≤9 := by omega
              have ub13 : i 5≤9 := by omega
              have ub14 : i 6≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11238 d.ge) (Nat.mul_le_mul_left 11238 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 5035 z1.le) (Nat.mul_le_mul_left 2806 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add ub9 (Nat.mul_le_mul_left 16857 (Nat.zero_le (i 2)))) (Nat.add_le_add ub3 (Nat.mul_le_mul_left 12163 z3.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub11 (Nat.mul_le_mul_left 4216 cap4)) (Nat.add_le_add ub12 (Nat.mul_le_mul_left 7554 ub5))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11236 (Nat.zero_le (i 5))) ub13) (Nat.add_le_add (Nat.mul_le_mul_left 11238 ub6) (Nat.mul_le_mul_left 2806 (Nat.zero_le (i 6))))))) (Nat.add_le_add (Nat.add_le_add ub14 (Nat.mul_le_mul_left 11238 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 5619 g2) (Nat.mul_le_mul_left 935 g11))))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub2 : o 2≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤9 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13121 d.ge) (Nat.mul_le_mul_left 13121 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 6918 z1.le) (Nat.mul_le_mul_left 12185 ub2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1405 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 11236 cap3) (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6099 z4.le) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.mul_le_mul_left 11307 z5.le) (Nat.mul_le_mul_left 13121 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13121 ub7) (Nat.mul_le_mul_left 468 g2)) (Nat.mul_le_mul_left 2341 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut7 := H.gate ({2,3,4,5} : Finset Index) ({2,3} : Finset Index) (by decide)
              have g7 : 2*(o 2 + o 3)+3*(i 2 + i 3 + i 4 + i 5)+55+3*1≤105 := by
                have hit : 0<(o 2 + o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut7
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6067 d.ge) (Nat.mul_le_mul_left 6067 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 136 (Nat.zero_le (o 1))) (Nat.mul_le_mul_left 6381 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 2)) (Nat.mul_le_mul_left 9102 (Nat.zero_le (i 2)))) (Nat.add_le_add (Nat.mul_le_mul_left 4182 cap3) (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 955 (Nat.zero_le (o 4)))) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.zero_le (o 5)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7056 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 6067 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 6381 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 6067 ub7))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2820 g2) (Nat.mul_le_mul_left 214 g7)) (Nat.mul_le_mul_left 2127 g11)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub2 : o 2≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤9 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5811 d.ge) (Nat.mul_le_mul_left 5811 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 392 (Nat.zero_le (o 1))) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8716 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 3925 cap3) (Nat.mul_le_mul_left 1211 pos4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 3997 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7311 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 5811 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5811 ub7) (Nat.mul_le_mul_left 2905 g2)) (Nat.mul_le_mul_left 2341 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos4 : 1≤o 4 := by omega
              have ub2 : o 2≤9 := by omega
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤9 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5811 d.ge) (Nat.mul_le_mul_left 5811 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 392 (Nat.zero_le (o 1))) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8716 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 3925 cap3) (Nat.mul_le_mul_left 1211 pos4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 3997 ub5)) (Nat.add_le_add (Nat.mul_le_mul_left 7311 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 5811 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5811 ub7) (Nat.mul_le_mul_left 2905 g2)) (Nat.mul_le_mul_left 2341 g3))))
              push_cast at combined
              linarith only [combined]
    ·
      by_cases z2 : o 2=0
      ·
        by_cases z3 : o 3=0
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              exfalso
              omega
            ·
              have ub1 : o 1≤8 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤7 := by omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7900 d.ge) (Nat.mul_le_mul_left 7900 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1697 ub1) (Nat.mul_le_mul_left 7023 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7900 z2.le) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 6015 z3.le) (Nat.zero_le (i 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12641 ub11) (Nat.mul_le_mul_left 878 z4.le)) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 1405 cap5))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 5)) (Nat.zero_le (i 5))) (Nat.add_le_add (Nat.mul_le_mul_left 7900 ub6) (Nat.mul_le_mul_left 7023 (Nat.zero_le (i 6))))))) (Nat.add_le_add (Nat.mul_le_mul_left 7900 ub7) (Nat.mul_le_mul_left 2341 g11)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have ub1 : o 1≤8 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤7 := by omega
              have ub13 : i 5≤9 := by omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14044 d.ge) (Nat.mul_le_mul_left 14044 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7841 ub1) (Nat.mul_le_mul_left 14044 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16840 z3.le) (Nat.mul_le_mul_left 19663 ub11)) (Nat.add_le_add (Nat.mul_le_mul_left 7022 cap4) (Nat.mul_le_mul_left 12230 z5.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8427 ub13) (Nat.mul_le_mul_left 14044 ub6)) (Nat.mul_le_mul_left 14044 ub7)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos5 : 1≤o 5 := by omega
              have ub1 : o 1≤8 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤7 := by omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7022 d.ge) (Nat.mul_le_mul_left 7022 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 819 ub1) (Nat.mul_le_mul_left 8427 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7022 z2.le) (Nat.mul_le_mul_left 4200 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 11236 ub11) (Nat.mul_le_mul_left 1405 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 410 pos5) (Nat.mul_le_mul_left 7022 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 8427 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 7022 ub7))) (Nat.mul_le_mul_left 2809 g11)))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              exfalso
              omega
            ·
              have pos3 : 1≤o 3 := by omega
              have ub3 : o 3≤7 := by omega
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤7 := by omega
              have ub12 : i 4≤9 := by omega
              have ub13 : i 5≤9 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6203 d.ge) (Nat.mul_le_mul_left 6203 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 6203 z2.le) ub3)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4110 pos3) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 819 (Nat.zero_le (o 4))) (Nat.mul_le_mul_left 12641 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub12 (Nat.mul_le_mul_left 4389 ub5)) (Nat.add_le_add (Nat.mul_le_mul_left 11236 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6203 ub6) (Nat.mul_le_mul_left 6203 ub7)) (Nat.mul_le_mul_left 6554 g3))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos3 : 1≤o 3 := by omega
              have ub1 : o 1≤8 := by omega
              have ub3 : o 3≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤7 := by omega
              have ub12 : i 4≤9 := by omega
              have ub13 : i 5≤9 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7022 d.ge) (Nat.mul_le_mul_left 7022 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 819 ub1) (Nat.mul_le_mul_left 7022 z2.le))) (Nat.add_le_add (Nat.add_le_add ub3 (Nat.mul_le_mul_left 3291 pos3)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 12641 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub12 (Nat.mul_le_mul_left 5208 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 11236 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7022 ub6) (Nat.mul_le_mul_left 7022 ub7)) (Nat.mul_le_mul_left 6554 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub3 : o 3≤7 := by omega
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤7 := by omega
              have ub12 : i 4≤9 := by omega
              have ub13 : i 5≤9 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6203 d.ge) (Nat.mul_le_mul_left 6203 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 6203 z2.le) ub3)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4110 pos3) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 819 pos4) (Nat.mul_le_mul_left 12641 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub12 (Nat.mul_le_mul_left 4389 ub5)) (Nat.add_le_add (Nat.mul_le_mul_left 11236 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6203 ub6) (Nat.mul_le_mul_left 6203 ub7)) (Nat.mul_le_mul_left 6554 g3))))
              push_cast at combined
              linarith only [combined]
      ·
        by_cases z3 : o 3=0
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub1 : o 1≤8 := by omega
              have ub2 : o 2≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤9 := by omega
              have ub11 : i 3≤7 := by omega
              have ub12 : i 4≤9 := by omega
              have ub13 : i 5≤9 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13109 d.ge) (Nat.mul_le_mul_left 13109 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 6906 ub1) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19663 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 15905 z3.le) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6087 z4.le) (Nat.mul_le_mul_left 7022 ub12)) (Nat.add_le_add (Nat.mul_le_mul_left 11295 z5.le) (Nat.mul_le_mul_left 11236 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add ub13 (Nat.mul_le_mul_left 13109 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 13109 ub7) (Nat.mul_le_mul_left 6554 g2)))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos2 : 1≤o 2 := by omega
              have ub1 : o 1≤8 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6495 d.ge) (Nat.mul_le_mul_left 6495 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 292 ub1) (Nat.mul_le_mul_left 7023 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 2)) (Nat.mul_le_mul_left 1932 pos2)) (Nat.add_le_add (Nat.mul_le_mul_left 12642 (Nat.zero_le (i 2))) (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4610 z3.le) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 527 (Nat.zero_le (o 4))) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 5)) (Nat.mul_le_mul_left 11238 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 6495 ub6) (Nat.mul_le_mul_left 7023 (Nat.zero_le (i 6))))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6495 ub7) (Nat.mul_le_mul_left 4214 g2)) (Nat.mul_le_mul_left 2341 g11)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub1 : o 1≤8 := by omega
              have ub2 : o 2≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤9 := by omega
              have ub11 : i 3≤7 := by omega
              have ub13 : i 5≤9 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13109 d.ge) (Nat.mul_le_mul_left 13109 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 6906 ub1) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19663 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 15905 z3.le) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7022 cap4) (Nat.mul_le_mul_left 935 pos4)) (Nat.add_le_add (Nat.mul_le_mul_left 11295 z5.le) (Nat.mul_le_mul_left 11236 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add ub13 (Nat.mul_le_mul_left 13109 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 13109 ub7) (Nat.mul_le_mul_left 6554 g2)))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos2 : 1≤o 2 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub1 : o 1≤8 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6495 d.ge) (Nat.mul_le_mul_left 6495 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 292 ub1) (Nat.mul_le_mul_left 7023 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 2)) (Nat.mul_le_mul_left 1932 pos2)) (Nat.add_le_add (Nat.mul_le_mul_left 12642 (Nat.zero_le (i 2))) (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4610 z3.le) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 527 pos4) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 5)) (Nat.mul_le_mul_left 11238 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 6495 ub6) (Nat.mul_le_mul_left 7023 (Nat.zero_le (i 6))))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6495 ub7) (Nat.mul_le_mul_left 4214 g2)) (Nat.mul_le_mul_left 2341 g11)))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have pos1 : 1≤o 1 := by omega
              have ub2 : o 2≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤9 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5811 d.ge) (Nat.mul_le_mul_left 5811 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 392 pos1) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8716 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 3925 cap3) (Nat.mul_le_mul_left 1211 (Nat.zero_le (o 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 3997 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7311 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 5811 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5811 ub7) (Nat.mul_le_mul_left 2905 g2)) (Nat.mul_le_mul_left 2341 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos1 : 1≤o 1 := by omega
              have ub2 : o 2≤9 := by omega
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤9 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5811 d.ge) (Nat.mul_le_mul_left 5811 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 392 pos1) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8716 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 3925 cap3) (Nat.mul_le_mul_left 1211 (Nat.zero_le (o 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 3997 ub5)) (Nat.add_le_add (Nat.mul_le_mul_left 7311 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 5811 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5811 ub7) (Nat.mul_le_mul_left 2905 g2)) (Nat.mul_le_mul_left 2341 g3))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos1 : 1≤o 1 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub2 : o 2≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤9 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5811 d.ge) (Nat.mul_le_mul_left 5811 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 392 pos1) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8716 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 3925 cap3) (Nat.mul_le_mul_left 1211 pos4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 3997 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7311 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 5811 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5811 ub7) (Nat.mul_le_mul_left 2905 g2)) (Nat.mul_le_mul_left 2341 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos1 : 1≤o 1 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub2 : o 2≤9 := by omega
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤9 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5811 d.ge) (Nat.mul_le_mul_left 5811 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 392 pos1) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8716 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 3925 cap3) (Nat.mul_le_mul_left 1211 pos4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 3997 ub5)) (Nat.add_le_add (Nat.mul_le_mul_left 7311 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 5811 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5811 ub7) (Nat.mul_le_mul_left 2905 g2)) (Nat.mul_le_mul_left 2341 g3))))
              push_cast at combined
              linarith only [combined]
  ·
    by_cases z1 : o 1=0
    ·
      by_cases z2 : o 2=0
      ·
        by_cases z3 : o 3=0
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              exfalso
              omega
            ·
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8427 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 12642 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 2224 z1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7023 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 8427 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 12642 (Nat.zero_le (i 2))) (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6542 z3.le) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 1405 z4.le) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1405 cap5) (Nat.zero_le (o 5))) (Nat.add_le_add (Nat.mul_le_mul_left 527 ub5) (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8427 ub6) (Nat.mul_le_mul_left 7023 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 8427 ub7) (Nat.mul_le_mul_left 4214 g0))) (Nat.mul_le_mul_left 2341 g11)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have ub0 : o 0≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤9 := by omega
              have ub10 : i 2≤9 := by omega
              have ub11 : i 3≤7 := by omega
              have ub13 : i 5≤9 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14044 d.ge) (Nat.mul_le_mul_left 936 ub0)) (Nat.add_le_add (Nat.mul_le_mul_left 19663 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7841 z1.le) (Nat.mul_le_mul_left 14044 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 19663 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16840 z3.le) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 7022 cap4) (Nat.mul_le_mul_left 12230 z5.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8427 ub13) (Nat.mul_le_mul_left 14044 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 14044 ub7) (Nat.mul_le_mul_left 6554 g0)))))
              push_cast at combined
              linarith only [combined]
            ·
              have ub3 : o 3≤7 := by omega
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub9 : i 1≤8 := by omega
              have ub11 : i 3≤7 := by omega
              have ub12 : i 4≤9 := by omega
              have ub13 : i 5≤9 := by omega
              have ub14 : i 6≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11238 d.ge) (Nat.mul_le_mul_left 16857 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 5035 z1.le) (Nat.mul_le_mul_left 2806 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add ub9 (Nat.mul_le_mul_left 11238 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 16857 (Nat.zero_le (i 2))) ub3))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12163 z3.le) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 4216 cap4) ub12)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5621 cap5) (Nat.mul_le_mul_left 1933 ub5)) (Nat.add_le_add ub13 (Nat.mul_le_mul_left 11238 ub6))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2806 (Nat.zero_le (i 6))) ub14) (Nat.add_le_add (Nat.mul_le_mul_left 11238 ub7) (Nat.mul_le_mul_left 5619 g0))) (Nat.mul_le_mul_left 935 g11)))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub0 : o 0≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14058 d.ge) (Nat.mul_le_mul_left 14058 ub0)) (Nat.add_le_add (Nat.mul_le_mul_left 7855 z1.le) (Nat.mul_le_mul_left 14058 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11236 cap3) (Nat.mul_le_mul_left 7036 z4.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1405 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 12244 z5.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14058 ub6) (Nat.mul_le_mul_left 14058 ub7)) (Nat.mul_le_mul_left 2809 g3)))
              push_cast at combined
              linarith only [combined]
            ·
              have ub0 : o 0≤9 := by omega
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤9 := by omega
              have ub10 : i 2≤9 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5811 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 8716 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 392 (Nat.zero_le (o 1))) (Nat.mul_le_mul_left 5811 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 8716 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3925 cap3) (Nat.mul_le_mul_left 1211 (Nat.zero_le (o 4)))) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 1405 cap5))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2592 ub5) (Nat.zero_le (i 5))) (Nat.add_le_add (Nat.mul_le_mul_left 5811 ub6) (Nat.mul_le_mul_left 5811 ub7))))) (Nat.add_le_add (Nat.mul_le_mul_left 2905 g0) (Nat.mul_le_mul_left 2341 g3)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5623 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 8436 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 580 (Nat.zero_le (o 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5623 z2.le) (Nat.mul_le_mul_left 8436 (Nat.zero_le (i 2)))) (Nat.add_le_add (Nat.mul_le_mul_left 2801 cap3) (Nat.zero_le (i 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1399 pos4) (Nat.mul_le_mul_left 1405 (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.mul_le_mul_left 3809 z5.le) (Nat.mul_le_mul_left 5623 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5623 ub7) (Nat.mul_le_mul_left 2812 g0)) (Nat.mul_le_mul_left 2809 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos4 : 1≤o 4 := by omega
              have ub0 : o 0≤9 := by omega
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤9 := by omega
              have ub10 : i 2≤9 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5811 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 8716 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 392 (Nat.zero_le (o 1))) (Nat.mul_le_mul_left 5811 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 8716 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3925 cap3) (Nat.mul_le_mul_left 1211 pos4)) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 1405 cap5))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2592 ub5) (Nat.zero_le (i 5))) (Nat.add_le_add (Nat.mul_le_mul_left 5811 ub6) (Nat.mul_le_mul_left 5811 ub7))))) (Nat.add_le_add (Nat.mul_le_mul_left 2905 g0) (Nat.mul_le_mul_left 2341 g3)))
              push_cast at combined
              linarith only [combined]
      ·
        by_cases z3 : o 3=0
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub6 : o 6≤1 := by omega
              have ub8 : i 0≤9 := by omega
              have ub10 : i 2≤9 := by omega
              have ub11 : i 3≤7 := by omega
              have ub15 : i 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut6 := H.gate ({0,2,3,7} : Finset Index) ({0,7} : Finset Index) (by decide)
              have g6 : 2*(o 0 + o 7)+3*(i 0 + i 2 + i 3 + i 7)+55+3*0≤78 := by
                have hit : 0<(o 0 + o 7) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut6
                omega
              have cut7 := H.gate ({2,3,4,5} : Finset Index) ({2,3} : Finset Index) (by decide)
              have g7 : 2*(o 2 + o 3)+3*(i 2 + i 3 + i 4 + i 5)+55+3*1≤105 := by
                have hit : 0<(o 2 + o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut7
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6554 d.ge) (Nat.mul_le_mul_left 9832 (Nat.zero_le (i 0)))) (Nat.add_le_add ub8 (Nat.mul_le_mul_left 351 z1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19663 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 4669 z3.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub11 (Nat.mul_le_mul_left 468 (Nat.zero_le (o 4)))) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 4740 z5.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1404 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 6554 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 9832 (Nat.zero_le (i 7))) ub15)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 936 g2) (Nat.mul_le_mul_left 3277 g6)) (Nat.mul_le_mul_left 2341 g7)))
              push_cast at combined
              linarith only [combined]
            ·
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤9 := by omega
              have ub11 : i 3≤7 := by omega
              have ub12 : i 4≤9 := by omega
              have ub13 : i 5≤9 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4974 d.ge) (Nat.mul_le_mul_left 7461 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 1229 (Nat.zero_le (o 1))) (Nat.mul_le_mul_left 4740 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14923 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 4610 z3.le) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2048 (Nat.zero_le (o 4))) (Nat.mul_le_mul_left 2282 ub12)) (Nat.add_le_add (Nat.mul_le_mul_left 3775 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4974 ub6) (Nat.mul_le_mul_left 4740 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 4974 ub7) (Nat.mul_le_mul_left 2487 g0))))) (Nat.add_le_add (Nat.mul_le_mul_left 2487 g2) (Nat.mul_le_mul_left 1580 g11)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤9 := by omega
              have ub10 : i 2≤9 := by omega
              have ub11 : i 3≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6554 d.ge) (Nat.mul_le_mul_left 9832 (Nat.zero_le (i 0)))) (Nat.add_le_add ub8 (Nat.mul_le_mul_left 351 z1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19663 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 9350 z3.le) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7022 cap4) (Nat.mul_le_mul_left 7490 pos4)) (Nat.add_le_add (Nat.mul_le_mul_left 4740 z5.le) (Nat.mul_le_mul_left 1404 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6554 ub6) (Nat.mul_le_mul_left 6554 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 3277 g0) (Nat.mul_le_mul_left 3277 g2)))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos4 : 1≤o 4 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤9 := by omega
              have ub11 : i 3≤7 := by omega
              have ub13 : i 5≤9 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4974 d.ge) (Nat.mul_le_mul_left 7461 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 1229 (Nat.zero_le (o 1))) (Nat.mul_le_mul_left 4740 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14923 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 4610 z3.le) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2282 cap4) (Nat.zero_le (o 4))) (Nat.add_le_add (Nat.mul_le_mul_left 4329 pos4) (Nat.mul_le_mul_left 3775 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add ub13 (Nat.mul_le_mul_left 4974 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 4740 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 4974 ub7))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2487 g0) (Nat.mul_le_mul_left 2487 g2)) (Nat.mul_le_mul_left 1580 g11)))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3632 d.ge) (Nat.mul_le_mul_left 5448 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 2571 (Nat.zero_le (o 1))) (Nat.mul_le_mul_left 10896 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1746 cap3) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 3390 (Nat.zero_le (o 4))) (Nat.zero_le (i 4))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1818 z5.le) (Nat.mul_le_mul_left 4044 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 3632 ub6) (Nat.mul_le_mul_left 3632 ub7))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1816 g0) (Nat.mul_le_mul_left 1816 g2)) (Nat.mul_le_mul_left 2341 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3632 d.ge) (Nat.mul_le_mul_left 5448 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 2571 (Nat.zero_le (o 1))) (Nat.mul_le_mul_left 10896 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1746 cap3) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 3390 (Nat.zero_le (o 4))) (Nat.zero_le (i 4))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1818 ub5) (Nat.mul_le_mul_left 4044 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 3632 ub6) (Nat.mul_le_mul_left 3632 ub7))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1816 g0) (Nat.mul_le_mul_left 1816 g2)) (Nat.mul_le_mul_left 2341 g3))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3632 d.ge) (Nat.mul_le_mul_left 5448 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 2571 (Nat.zero_le (o 1))) (Nat.mul_le_mul_left 10896 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1746 cap3) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 3390 pos4) (Nat.zero_le (i 4))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1818 z5.le) (Nat.mul_le_mul_left 4044 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 3632 ub6) (Nat.mul_le_mul_left 3632 ub7))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1816 g0) (Nat.mul_le_mul_left 1816 g2)) (Nat.mul_le_mul_left 2341 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos4 : 1≤o 4 := by omega
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3632 d.ge) (Nat.mul_le_mul_left 5448 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 2571 (Nat.zero_le (o 1))) (Nat.mul_le_mul_left 10896 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1746 cap3) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 3390 pos4) (Nat.zero_le (i 4))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1818 ub5) (Nat.mul_le_mul_left 4044 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 3632 ub6) (Nat.mul_le_mul_left 3632 ub7))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1816 g0) (Nat.mul_le_mul_left 1816 g2)) (Nat.mul_le_mul_left 2341 g3))))
              push_cast at combined
              linarith only [combined]
    ·
      by_cases z2 : o 2=0
      ·
        by_cases z3 : o 3=0
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub1 : o 1≤8 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub13 : i 5≤9 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8427 d.ge) (Nat.mul_le_mul_left 7022 h)) (Nat.add_le_add (Nat.zero_le (o 0)) (Nat.mul_le_mul_left 19664 (Nat.zero_le (i 0))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2224 ub1) (Nat.mul_le_mul_left 7022 (Nat.zero_le (i 1)))) (Nat.add_le_add (Nat.mul_le_mul_left 8427 z2.le) (Nat.mul_le_mul_left 19664 (Nat.zero_le (i 2)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11223 z3.le) (Nat.zero_le (i 3))) (Nat.add_le_add (Nat.mul_le_mul_left 1405 z4.le) (Nat.mul_le_mul_left 6613 z5.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1405 ub13) (Nat.mul_le_mul_left 8427 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 7022 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 8427 ub7))))) (Nat.add_le_add (Nat.mul_le_mul_left 7022 (Nat.zero_le (i 7))) (Nat.mul_le_mul_left 4214 g0)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos0 : 1≤o 0 := by omega
              have ub1 : o 1≤8 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7900 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 527 pos0) (Nat.mul_le_mul_left 12642 (Nat.zero_le (i 0))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1697 ub1) (Nat.mul_le_mul_left 7023 (Nat.zero_le (i 1)))) (Nat.add_le_add (Nat.mul_le_mul_left 7900 z2.le) (Nat.mul_le_mul_left 12642 (Nat.zero_le (i 2)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 6015 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 878 z4.le))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 1405 cap5)) (Nat.add_le_add (Nat.zero_le (o 5)) (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7900 ub6) (Nat.mul_le_mul_left 7023 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 7900 ub7) (Nat.mul_le_mul_left 4214 g0))) (Nat.mul_le_mul_left 2341 g11)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub0 : o 0≤9 := by omega
              have ub1 : o 1≤8 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤9 := by omega
              have ub10 : i 2≤9 := by omega
              have ub11 : i 3≤7 := by omega
              have ub13 : i 5≤9 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 131087 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 196630 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 69057 ub1) (Nat.mul_le_mul_left 131087 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 196630 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 159047 z3.le) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 70220 cap4) (Nat.mul_le_mul_left 9353 pos4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 112947 z5.le) (Nat.mul_le_mul_left 84270 ub13)) (Nat.add_le_add (Nat.mul_le_mul_left 131087 ub6) (Nat.mul_le_mul_left 131087 ub7))))) (Nat.mul_le_mul_left 65543 g0))
              push_cast at combined
              linarith only [combined]
            ·
              have pos0 : 1≤o 0 := by omega
              have pos5 : 1≤o 5 := by omega
              have ub1 : o 1≤8 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7022 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 1405 pos0) (Nat.mul_le_mul_left 12642 (Nat.zero_le (i 0))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 819 ub1) (Nat.mul_le_mul_left 7023 (Nat.zero_le (i 1)))) (Nat.add_le_add (Nat.mul_le_mul_left 7022 z2.le) (Nat.mul_le_mul_left 12642 (Nat.zero_le (i 2)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 5137 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3))) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1405 cap5) (Nat.zero_le (o 5))) (Nat.add_le_add (Nat.mul_le_mul_left 878 pos5) (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7022 ub6) (Nat.mul_le_mul_left 7023 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 7022 ub7) (Nat.mul_le_mul_left 4214 g0))) (Nat.mul_le_mul_left 2341 g11)))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have pos3 : 1≤o 3 := by omega
              have ub0 : o 0≤9 := by omega
              have ub3 : o 3≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤7 := by omega
              have ub12 : i 4≤9 := by omega
              have ub13 : i 5≤9 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6203 d.ge) (Nat.mul_le_mul_left 6203 ub0)) (Nat.add_le_add (Nat.mul_le_mul_left 6203 z2.le) ub3)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4110 pos3) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 819 (Nat.zero_le (o 4))) (Nat.mul_le_mul_left 12641 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub12 (Nat.mul_le_mul_left 4389 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 11236 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6203 ub6) (Nat.mul_le_mul_left 6203 ub7)) (Nat.mul_le_mul_left 6554 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos1 : 1≤o 1 := by omega
              have ub0 : o 0≤9 := by omega
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤9 := by omega
              have ub10 : i 2≤9 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5811 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 8716 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 392 pos1) (Nat.mul_le_mul_left 5811 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 8716 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3925 cap3) (Nat.mul_le_mul_left 1211 (Nat.zero_le (o 4)))) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 1405 cap5))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2592 ub5) (Nat.zero_le (i 5))) (Nat.add_le_add (Nat.mul_le_mul_left 5811 ub6) (Nat.mul_le_mul_left 5811 ub7))))) (Nat.add_le_add (Nat.mul_le_mul_left 2905 g0) (Nat.mul_le_mul_left 2341 g3)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos1 : 1≤o 1 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5623 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 8436 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 580 pos1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5623 z2.le) (Nat.mul_le_mul_left 8436 (Nat.zero_le (i 2)))) (Nat.add_le_add (Nat.mul_le_mul_left 2801 cap3) (Nat.zero_le (i 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1399 pos4) (Nat.mul_le_mul_left 1405 (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.mul_le_mul_left 3809 z5.le) (Nat.mul_le_mul_left 5623 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5623 ub7) (Nat.mul_le_mul_left 2812 g0)) (Nat.mul_le_mul_left 2809 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos1 : 1≤o 1 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub0 : o 0≤9 := by omega
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤9 := by omega
              have ub10 : i 2≤9 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5811 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 8716 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 392 pos1) (Nat.mul_le_mul_left 5811 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 8716 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3925 cap3) (Nat.mul_le_mul_left 1211 pos4)) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 1405 cap5))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2592 ub5) (Nat.zero_le (i 5))) (Nat.add_le_add (Nat.mul_le_mul_left 5811 ub6) (Nat.mul_le_mul_left 5811 ub7))))) (Nat.add_le_add (Nat.mul_le_mul_left 2905 g0) (Nat.mul_le_mul_left 2341 g3)))
              push_cast at combined
              linarith only [combined]
      ·
        by_cases z3 : o 3=0
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub1 : o 1≤8 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤9 := by omega
              have ub10 : i 2≤9 := by omega
              have ub11 : i 3≤7 := by omega
              have ub12 : i 4≤9 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6554 d.ge) (Nat.mul_le_mul_left 9832 (Nat.zero_le (i 0)))) (Nat.add_le_add ub8 (Nat.mul_le_mul_left 351 ub1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19663 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 9350 z3.le) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 468 (Nat.zero_le (o 4))) (Nat.mul_le_mul_left 7022 ub12)) (Nat.add_le_add (Nat.mul_le_mul_left 4740 z5.le) (Nat.mul_le_mul_left 1404 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6554 ub6) (Nat.mul_le_mul_left 6554 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 3277 g0) (Nat.mul_le_mul_left 3277 g2)))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos1 : 1≤o 1 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤9 := by omega
              have ub11 : i 3≤7 := by omega
              have ub12 : i 4≤9 := by omega
              have ub13 : i 5≤9 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4974 d.ge) (Nat.mul_le_mul_left 7461 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 1229 pos1) (Nat.mul_le_mul_left 4740 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14923 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 4610 z3.le) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2048 (Nat.zero_le (o 4))) (Nat.mul_le_mul_left 2282 ub12)) (Nat.add_le_add (Nat.mul_le_mul_left 3775 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4974 ub6) (Nat.mul_le_mul_left 4740 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 4974 ub7) (Nat.mul_le_mul_left 2487 g0))))) (Nat.add_le_add (Nat.mul_le_mul_left 2487 g2) (Nat.mul_le_mul_left 1580 g11)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub1 : o 1≤8 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤9 := by omega
              have ub10 : i 2≤9 := by omega
              have ub11 : i 3≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6554 d.ge) (Nat.mul_le_mul_left 9832 (Nat.zero_le (i 0)))) (Nat.add_le_add ub8 (Nat.mul_le_mul_left 351 ub1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19663 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 9350 z3.le) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7022 cap4) (Nat.mul_le_mul_left 7490 pos4)) (Nat.add_le_add (Nat.mul_le_mul_left 4740 z5.le) (Nat.mul_le_mul_left 1404 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6554 ub6) (Nat.mul_le_mul_left 6554 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 3277 g0) (Nat.mul_le_mul_left 3277 g2)))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos1 : 1≤o 1 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤9 := by omega
              have ub11 : i 3≤7 := by omega
              have ub13 : i 5≤9 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4974 d.ge) (Nat.mul_le_mul_left 7461 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 1229 pos1) (Nat.mul_le_mul_left 4740 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14923 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 4610 z3.le) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2282 cap4) (Nat.zero_le (o 4))) (Nat.add_le_add (Nat.mul_le_mul_left 4329 pos4) (Nat.mul_le_mul_left 3775 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add ub13 (Nat.mul_le_mul_left 4974 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 4740 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 4974 ub7))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2487 g0) (Nat.mul_le_mul_left 2487 g2)) (Nat.mul_le_mul_left 1580 g11)))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have pos1 : 1≤o 1 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3632 d.ge) (Nat.mul_le_mul_left 5448 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 2571 pos1) (Nat.mul_le_mul_left 10896 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1746 cap3) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 3390 (Nat.zero_le (o 4))) (Nat.zero_le (i 4))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1818 z5.le) (Nat.mul_le_mul_left 4044 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 3632 ub6) (Nat.mul_le_mul_left 3632 ub7))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1816 g0) (Nat.mul_le_mul_left 1816 g2)) (Nat.mul_le_mul_left 2341 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos1 : 1≤o 1 := by omega
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3632 d.ge) (Nat.mul_le_mul_left 5448 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 2571 pos1) (Nat.mul_le_mul_left 10896 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1746 cap3) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 3390 (Nat.zero_le (o 4))) (Nat.zero_le (i 4))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1818 ub5) (Nat.mul_le_mul_left 4044 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 3632 ub6) (Nat.mul_le_mul_left 3632 ub7))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1816 g0) (Nat.mul_le_mul_left 1816 g2)) (Nat.mul_le_mul_left 2341 g3))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos1 : 1≤o 1 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3632 d.ge) (Nat.mul_le_mul_left 5448 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 2571 pos1) (Nat.mul_le_mul_left 10896 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1746 cap3) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 3390 pos4) (Nat.zero_le (i 4))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1818 z5.le) (Nat.mul_le_mul_left 4044 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 3632 ub6) (Nat.mul_le_mul_left 3632 ub7))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1816 g0) (Nat.mul_le_mul_left 1816 g2)) (Nat.mul_le_mul_left 2341 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos1 : 1≤o 1 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub5 : o 5≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤75 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤75 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3632 d.ge) (Nat.mul_le_mul_left 5448 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 2571 pos1) (Nat.mul_le_mul_left 10896 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1746 cap3) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 3390 pos4) (Nat.zero_le (i 4))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1818 ub5) (Nat.mul_le_mul_left 4044 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 3632 ub6) (Nat.mul_le_mul_left 3632 ub7))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1816 g0) (Nat.mul_le_mul_left 1816 g2)) (Nat.mul_le_mul_left 2341 g3))))
              push_cast at combined
              linarith only [combined]

theorem local5 (o i : Index → ℕ) (H : Profile pop 5 o i) :
    (-188222:ℤ)+((-1186:ℤ)*(o 3:ℤ) + (-8427:ℤ)*(o 4:ℤ) + (-7022:ℤ)*(o 5:ℤ))≤(-19663:ℤ)*(i 2:ℤ) + (-19663:ℤ)*(i 3:ℤ) + (-1814:ℤ)*(i 4:ℤ) + (-7022:ℤ)*(i 5:ℤ) := by
  have d := H.degree
  have h := H.ceiling
  rw [sum8] at d h
  have cap0 := H.apart 0
  norm_num [pop,Matrix.cons_val_succ] at cap0
  have o0 := H.noOut 0 (by decide)
  have i0 := H.noIn 0 (by decide)
  have cap1 := H.apart 1
  norm_num [pop,Matrix.cons_val_succ] at cap1
  have i1 := H.noIn 1 (by decide)
  have cap2 := H.apart 2
  norm_num [pop,Matrix.cons_val_succ] at cap2
  have o2 := H.noOut 2 (by decide)
  have cap3 := H.apart 3
  norm_num [pop,Matrix.cons_val_succ] at cap3
  have cap4 := H.apart 4
  norm_num [pop,Matrix.cons_val_succ] at cap4
  have cap5 := H.apart 5
  norm_num [pop,Matrix.cons_val_succ] at cap5
  have cap6 := H.apart 6
  norm_num [pop,Matrix.cons_val_succ] at cap6
  have o6 := H.yesOut 6 (by decide) (by decide)
  change o 6=1 at o6
  have i6 := H.noIn 6 (by decide)
  have cap7 := H.apart 7
  norm_num [pop,Matrix.cons_val_succ] at cap7
  have o7 := H.noOut 7 (by decide)
  have i7 := H.noIn 7 (by decide)
  by_cases z1 : o 1=0
  ·
    by_cases z3 : o 3=0
    ·
      by_cases z4 : o 4=0
      ·
        exfalso
        omega
      ·
        by_cases z5 : o 5=0
        ·
          exfalso
          omega
        ·
          have ub4 : o 4≤10 := by omega
          have ub6 : o 6≤1 := by omega
          have ub10 : i 2≤9 := by omega
          have ub11 : i 3≤7 := by omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14044 d.ge) (Nat.mul_le_mul_left 14044 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 14044 z1.le) (Nat.mul_le_mul_left 14044 o2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19663 ub10) (Nat.mul_le_mul_left 12858 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 19663 ub11) (Nat.mul_le_mul_left 1814 cap4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3803 ub4) (Nat.mul_le_mul_left 7022 cap5)) (Nat.add_le_add (Nat.mul_le_mul_left 14044 ub6) (Nat.mul_le_mul_left 14044 o7.le))))
          push_cast at combined
          linarith only [combined]
    ·
      by_cases z4 : o 4=0
      ·
        exfalso
        omega
      ·
        by_cases z5 : o 5=0
        ·
          have ub4 : o 4≤10 := by omega
          have ub6 : o 6≤1 := by omega
          have ub10 : i 2≤9 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18508 d.ge) (Nat.mul_le_mul_left 18508 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 18508 z1.le) (Nat.mul_le_mul_left 18508 o2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19663 ub10) (Nat.mul_le_mul_left 12641 cap3)) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.zero_le (i 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10081 ub4) (Nat.mul_le_mul_left 5209 (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.mul_le_mul_left 11486 z5.le) (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18508 ub6) (Nat.mul_le_mul_left 18508 o7.le)) (Nat.mul_le_mul_left 2341 g3))))
          push_cast at combined
          linarith only [combined]
        ·
          have pos3 : 1≤o 3 := by omega
          have ub3 : o 3≤7 := by omega
          have ub5 : o 5≤8 := by omega
          have ub6 : o 6≤1 := by omega
          have ub10 : i 2≤9 := by omega
          have ub11 : i 3≤7 := by omega
          have ub12 : i 4≤10 := by omega
          have ub13 : i 5≤8 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8427 d.ge) (Nat.mul_le_mul_left 8427 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 8427 z1.le) (Nat.mul_le_mul_left 8427 o2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19663 ub10) ub3) (Nat.add_le_add (Nat.mul_le_mul_left 5868 pos3) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17849 (Nat.zero_le (i 4))) ub12) (Nat.add_le_add (Nat.mul_le_mul_left 1405 ub5) (Nat.mul_le_mul_left 12641 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add ub13 (Nat.mul_le_mul_left 8427 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 8427 o7.le) (Nat.mul_le_mul_left 6554 g3)))))
          push_cast at combined
          linarith only [combined]
  ·
    by_cases z3 : o 3=0
    ·
      by_cases z4 : o 4=0
      ·
        exfalso
        omega
      ·
        by_cases z5 : o 5=0
        ·
          have ub0 : o 0≤9 := by omega
          have ub1 : o 1≤8 := by omega
          have ub4 : o 4≤10 := by omega
          have ub6 : o 6≤1 := by omega
          have ub7 : o 7≤1 := by omega
          have ub8 : i 0≤9 := by omega
          have ub9 : i 1≤8 := by omega
          have ub10 : i 2≤9 := by omega
          have ub11 : i 3≤7 := by omega
          have ub13 : i 5≤8 := by omega
          have ub15 : i 7≤1 := by omega
          have cut8 := H.gate ({0,1,2,3,7} : Finset Index) ({0,1,7} : Finset Index) (by decide)
          have g8 : 2*(o 0 + o 1 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 7)+55+3*0≤102 := by
            have hit : 0<(o 0 + o 1 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut8
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 131087 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 196630 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add ub1 (Nat.mul_le_mul_left 196630 (Nat.zero_le (i 1)))) (Nat.add_le_add ub9 (Nat.mul_le_mul_left 131087 o2.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub10 (Nat.mul_le_mul_left 119227 z3.le)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 18140 cap4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28677 ub4) (Nat.mul_le_mul_left 60867 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 70220 ub13) (Nat.mul_le_mul_left 131087 ub6))))) (Nat.add_le_add (Nat.add_le_add ub7 (Nat.mul_le_mul_left 196630 (Nat.zero_le (i 7)))) (Nat.add_le_add ub15 (Nat.mul_le_mul_left 65543 g8))))
          push_cast at combined
          linarith only [combined]
        ·
          have pos5 : 1≤o 5 := by omega
          have ub0 : o 0≤9 := by omega
          have ub1 : o 1≤8 := by omega
          have ub4 : o 4≤10 := by omega
          have ub6 : o 6≤1 := by omega
          have ub7 : o 7≤1 := by omega
          have ub8 : i 0≤9 := by omega
          have ub9 : i 1≤8 := by omega
          have ub10 : i 2≤9 := by omega
          have ub11 : i 3≤7 := by omega
          have ub15 : i 7≤1 := by omega
          have cut8 := H.gate ({0,1,2,3,7} : Finset Index) ({0,1,7} : Finset Index) (by decide)
          have g8 : 2*(o 0 + o 1 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 7)+55+3*0≤102 := by
            have hit : 0<(o 0 + o 1 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut8
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13109 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 19663 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add ub1 (Nat.mul_le_mul_left 19663 (Nat.zero_le (i 1)))) (Nat.add_le_add ub9 (Nat.mul_le_mul_left 13109 o2.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub10 (Nat.mul_le_mul_left 11923 z3.le)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 1814 cap4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2868 ub4) (Nat.mul_le_mul_left 7022 cap5)) (Nat.add_le_add (Nat.mul_le_mul_left 935 pos5) (Nat.mul_le_mul_left 13109 ub6))))) (Nat.add_le_add (Nat.add_le_add ub7 (Nat.mul_le_mul_left 19663 (Nat.zero_le (i 7)))) (Nat.add_le_add ub15 (Nat.mul_le_mul_left 6554 g8))))
          push_cast at combined
          linarith only [combined]
    ·
      by_cases z4 : o 4=0
      ·
        by_cases z5 : o 5=0
        ·
          exfalso
          omega
        ·
          have ub6 : o 6≤1 := by omega
          have ub10 : i 2≤9 := by omega
          have cut7 := H.gate ({2,3,4,5} : Finset Index) ({2,3} : Finset Index) (by decide)
          have g7 : 2*(o 2 + o 3)+3*(i 2 + i 3 + i 4 + i 5)+55+3*1≤105 := by
            have hit : 0<(o 2 + o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut7
            omega
          have cut8 := H.gate ({0,1,2,3,7} : Finset Index) ({0,1,7} : Finset Index) (by decide)
          have g8 : 2*(o 0 + o 1 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 7)+55+3*0≤102 := by
            have hit : 0<(o 0 + o 1 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut8
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7462 d.ge) (Nat.mul_le_mul_left 11193 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 11193 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 3074 o2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1888 ub10) (Nat.mul_le_mul_left 1888 cap3)) (Nat.add_le_add (Nat.mul_le_mul_left 965 (Nat.zero_le (o 4))) (Nat.mul_le_mul_left 4768 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 440 cap5) (Nat.mul_le_mul_left 7462 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 11193 (Nat.zero_le (i 7))) (Nat.mul_le_mul_left 2194 g7))) (Nat.mul_le_mul_left 3731 g8)))
          push_cast at combined
          linarith only [combined]
      ·
        by_cases z5 : o 5=0
        ·
          have ub0 : o 0≤9 := by omega
          have ub1 : o 1≤8 := by omega
          have ub6 : o 6≤1 := by omega
          have ub7 : o 7≤1 := by omega
          have ub8 : i 0≤9 := by omega
          have ub9 : i 1≤8 := by omega
          have ub10 : i 2≤9 := by omega
          have ub14 : i 6≤1 := by omega
          have ub15 : i 7≤1 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have cut12 := H.gate ({0,1,2,3,6,7} : Finset Index) ({0,1,6,7} : Finset Index) (by decide)
          have g12 : 2*(o 0 + o 1 + o 6 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 6 + i 7)+55+3*0≤105 := by
            have hit : 0<(o 0 + o 1 + o 6 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut12
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8427 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 1706 o0.le) (Nat.mul_le_mul_left 10081 (Nat.zero_le (i 0))))) (Nat.add_le_add (Nat.add_le_add ub8 (Nat.mul_le_mul_left 1707 ub1)) (Nat.add_le_add (Nat.mul_le_mul_left 10081 (Nat.zero_le (i 1))) ub9))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8427 o2.le) (Nat.mul_le_mul_left 9583 ub10)) (Nat.add_le_add (Nat.mul_le_mul_left 2560 cap3) (Nat.zero_le (o 3)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5209 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 1405 z5.le)) (Nat.add_le_add (Nat.zero_le (i 5)) (Nat.mul_le_mul_left 1707 ub6))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10081 (Nat.zero_le (i 6))) ub14) (Nat.add_le_add ub7 (Nat.mul_le_mul_left 1706 o7.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10081 (Nat.zero_le (i 7))) ub15) (Nat.add_le_add (Nat.mul_le_mul_left 2341 g3) (Nat.mul_le_mul_left 3360 g12)))))
          push_cast at combined
          linarith only [combined]
        ·
          have pos4 : 1≤o 4 := by omega
          have ub6 : o 6≤1 := by omega
          have ub10 : i 2≤9 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤78 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have cut8 := H.gate ({0,1,2,3,7} : Finset Index) ({0,1,7} : Finset Index) (by decide)
          have g8 : 2*(o 0 + o 1 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 7)+55+3*0≤102 := by
            have hit : 0<(o 0 + o 1 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut8
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7462 d.ge) (Nat.mul_le_mul_left 11193 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 11193 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 7462 o2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8470 ub10) (Nat.mul_le_mul_left 1888 cap3)) (Nat.add_le_add (Nat.mul_le_mul_left 965 pos4) (Nat.mul_le_mul_left 4768 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 440 cap5) (Nat.mul_le_mul_left 7462 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 11193 (Nat.zero_le (i 7))) (Nat.mul_le_mul_left 2194 g3))) (Nat.mul_le_mul_left 3731 g8)))
          push_cast at combined
          linarith only [combined]

theorem local6 (o i : Index → ℕ) (_H : Profile pop 6 o i) :
    (-20:ℤ)+((0:ℤ))≤(0:ℤ) := by
  decide

theorem local7 (o i : Index → ℕ) (_H : Profile pop 7 o i) :
    (-20:ℤ)+((0:ℤ))≤(0:ℤ) := by
  decide

theorem valid (c : Index) (o i : Index → ℕ) (H : Profile pop c o i) :
    price c+(∑ j, weight c j*(o j:ℤ))≤∑ j, weight j c*(i j:ℤ) := by
  fin_cases c
  · simpa [sum8,price,weight,Matrix.cons_val_succ] using local0 o i H
  · simpa [sum8,price,weight,Matrix.cons_val_succ] using local1 o i H
  · simpa [sum8,price,weight,Matrix.cons_val_succ] using local2 o i H
  · simpa [sum8,price,weight,Matrix.cons_val_succ] using local3 o i H
  · simpa [sum8,price,weight,Matrix.cons_val_succ] using local4 o i H
  · simpa [sum8,price,weight,Matrix.cons_val_succ] using local5 o i H
  · simp [sum8,price,weight]
  · simp [sum8,price,weight]

end CH.CompromiseEighteen.Low19.Overlap9
