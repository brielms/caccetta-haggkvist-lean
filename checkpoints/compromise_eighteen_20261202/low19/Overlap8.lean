import checkpoints.compromise_eighteen_20261202.low19.CellSpec

namespace CH.CompromiseEighteen.Low19.Overlap8
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def pop : Index → ℕ := ![8,9,10,6,9,10,1,1]
def price : Index → ℤ := ![81498,-49500,232717,-16644,-81289,-160323,-20,-20]
def weight : Index → Index → ℤ := ![![-10590,0,0,-16624,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,-9974,-16624,0,-16624,0,0],![0,0,0,-16624,-16624,-16624,0,0],![-1540,-5498,422,457,-6707,-4293,0,0],![0,0,0,-836,-7125,-5937,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0]]

theorem mass : 0<∑ j, price j*(pop j:ℤ) := by decide

theorem local0 (o i : Index → ℕ) (H : Profile pop 0 o i) :
    (81498:ℤ)+((-10590:ℤ)*(o 0:ℤ) + (-16624:ℤ)*(o 3:ℤ))≤(-10590:ℤ)*(i 0:ℤ) + (-1540:ℤ)*(i 4:ℤ) := by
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
        have pos3 : 1≤o 3 := by omega
        have ub2 : o 2≤10 := by omega
        have ub3 : o 3≤6 := by omega
        have ub11 : i 3≤6 := by omega
        have ub12 : i 4≤9 := by omega
        have ub13 : i 5≤10 := by omega
        have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
        have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*1≤72 := by
          have hit : 0<(o 0) := by omega
          norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
          omega
        have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
        have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*0≤75 := by
          have hit : 0<(o 3) := by omega
          norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
          omega
        have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 176500 d.ge) (Nat.mul_le_mul_left 176500 o1.le)) (Nat.add_le_add (Nat.mul_le_mul_left 176500 ub2) (Nat.mul_le_mul_left 105900 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add ub3 (Nat.mul_le_mul_left 7 pos3)) (Nat.add_le_add (Nat.mul_le_mul_left 121300 (Nat.zero_le (i 3))) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 176500 o4.le) ub12) (Nat.add_le_add (Nat.mul_le_mul_left 176500 o5.le) (Nat.mul_le_mul_left 15400 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add ub13 (Nat.mul_le_mul_left 176500 o6.le)) (Nat.add_le_add (Nat.mul_le_mul_left 176500 o7.le) (Nat.mul_le_mul_left 35300 g0))))) (Nat.mul_le_mul_left 5133 g3))
        push_cast at combined
        linarith only [combined]

theorem local1 (o i : Index → ℕ) (H : Profile pop 1 o i) :
    (-49500:ℤ)+((0:ℤ))≤(-5498:ℤ)*(i 4:ℤ) := by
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
          have ub12 : i 4≤9 := by omega
          have combined := Int.ofNat_le.mpr (Nat.mul_le_mul_left 5498 ub12)
          push_cast at combined
          linarith only [combined]
        ·
          have pos3 : 1≤o 3 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*0≤75 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 3665 pos3)) (Nat.add_le_add (Nat.mul_le_mul_left 5499 (Nat.zero_le (i 3))) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.mul_le_mul_left 5499 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 1833 g3)))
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
          have ub12 : i 4≤9 := by omega
          have combined := Int.ofNat_le.mpr (Nat.mul_le_mul_left 5498 ub12)
          push_cast at combined
          linarith only [combined]
        ·
          have ub12 : i 4≤9 := by omega
          have combined := Int.ofNat_le.mpr (Nat.mul_le_mul_left 5498 ub12)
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
          have ub0 : o 0≤8 := by omega
          have ub1 : o 1≤8 := by omega
          have ub7 : o 7≤1 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*0≤75 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3665 d.ge) (Nat.mul_le_mul_left 3665 ub0)) (Nat.add_le_add (Nat.mul_le_mul_left 3665 ub1) (Nat.mul_le_mul_left 3665 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 5499 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 3665 o4.le) (Nat.zero_le (i 4))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3665 o5.le) (Nat.mul_le_mul_left 5499 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 3665 o6.le) (Nat.mul_le_mul_left 3665 ub7))) (Nat.mul_le_mul_left 1833 g3)))
          push_cast at combined
          linarith only [combined]
      ·
        by_cases z3 : o 3=0
        ·
          have ub12 : i 4≤9 := by omega
          have combined := Int.ofNat_le.mpr (Nat.mul_le_mul_left 5498 ub12)
          push_cast at combined
          linarith only [combined]
        ·
          have pos3 : 1≤o 3 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*0≤75 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 3665 pos3)) (Nat.add_le_add (Nat.mul_le_mul_left 5499 (Nat.zero_le (i 3))) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.mul_le_mul_left 5499 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 1833 g3)))
          push_cast at combined
          linarith only [combined]

theorem local2 (o i : Index → ℕ) (H : Profile pop 2 o i) :
    (232717:ℤ)+((-9974:ℤ)*(o 2:ℤ) + (-16624:ℤ)*(o 3:ℤ) + (-16624:ℤ)*(o 5:ℤ))≤(-9974:ℤ)*(i 2:ℤ) + (422:ℤ)*(i 4:ℤ) := by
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
      by_cases z5 : o 5=0
      ·
        exfalso
        omega
      ·
        have ub5 : o 5≤10 := by omega
        have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19948 d.ge) (Nat.mul_le_mul_left 19948 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 19948 o1.le) (Nat.mul_le_mul_left 9974 cap2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3324 z3.le) (Nat.mul_le_mul_left 19948 o4.le)) (Nat.add_le_add (Nat.mul_le_mul_left 422 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 3324 ub5)))) (Nat.add_le_add (Nat.mul_le_mul_left 19948 o6.le) (Nat.mul_le_mul_left 19948 o7.le)))
        push_cast at combined
        linarith only [combined]
    ·
      by_cases z5 : o 5=0
      ·
        exfalso
        omega
      ·
        have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
        have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*1≤78 := by
          have hit : 0<(o 2) := by omega
          norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
          omega
        have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16624 d.ge) (Nat.mul_le_mul_left 16624 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 16624 o1.le) (Nat.mul_le_mul_left 2 cap2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9972 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 16624 o4.le)) (Nat.add_le_add (Nat.mul_le_mul_left 422 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 9972 (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16624 o6.le) (Nat.mul_le_mul_left 16624 o7.le)) (Nat.mul_le_mul_left 3324 g2)))
        push_cast at combined
        linarith only [combined]

theorem local3 (o i : Index → ℕ) (H : Profile pop 3 o i) :
    (-16644:ℤ)+((-16624:ℤ)*(o 3:ℤ) + (-16624:ℤ)*(o 4:ℤ) + (-16624:ℤ)*(o 5:ℤ))≤(-16624:ℤ)*(i 0:ℤ) + (-16624:ℤ)*(i 2:ℤ) + (-16624:ℤ)*(i 3:ℤ) + (457:ℤ)*(i 4:ℤ) + (-836:ℤ)*(i 5:ℤ) := by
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
        have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16624 d.ge) (Nat.mul_le_mul_left 16624 h)) (Nat.add_le_add (Nat.mul_le_mul_left 16624 o0.le) (Nat.mul_le_mul_left 16624 o1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 16624 o2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 17081 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 15788 (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16624 o6.le) (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 16624 o7.le) (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 7))))))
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
        have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16624 d.ge) (Nat.mul_le_mul_left 16624 h)) (Nat.add_le_add (Nat.mul_le_mul_left 16624 o0.le) (Nat.mul_le_mul_left 16624 o1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 16624 o2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 17081 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 15788 (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16624 o6.le) (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 16624 o7.le) (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 7))))))
        push_cast at combined
        linarith only [combined]

theorem local4 (o i : Index → ℕ) (H : Profile pop 4 o i) :
    (-81289:ℤ)+((-1540:ℤ)*(o 0:ℤ) + (-5498:ℤ)*(o 1:ℤ) + (422:ℤ)*(o 2:ℤ) + (457:ℤ)*(o 3:ℤ) + (-6707:ℤ)*(o 4:ℤ) + (-4293:ℤ)*(o 5:ℤ))≤(-16624:ℤ)*(i 3:ℤ) + (-6707:ℤ)*(i 4:ℤ) + (-7125:ℤ)*(i 5:ℤ) := by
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
              have ub5 : o 5≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤6 := by omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13414 d.ge) (Nat.mul_le_mul_left 11874 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7916 z1.le) (Nat.mul_le_mul_left 13836 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13871 z3.le) (Nat.mul_le_mul_left 16624 ub11)) (Nat.add_le_add (Nat.mul_le_mul_left 6707 cap4) (Nat.mul_le_mul_left 7125 cap5)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1996 ub5) (Nat.mul_le_mul_left 13414 ub6)) (Nat.mul_le_mul_left 13414 ub7)))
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
              have ub5 : o 5≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13931 d.ge) (Nat.mul_le_mul_left 12391 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 8433 z1.le) (Nat.mul_le_mul_left 14353 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9917 cap3) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.zero_le (i 3)) (Nat.mul_le_mul_left 7224 z4.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 418 cap5)) (Nat.add_le_add (Nat.mul_le_mul_left 9220 ub5) (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13931 ub6) (Nat.mul_le_mul_left 13931 ub7)) (Nat.mul_le_mul_left 2236 g3))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              exfalso
              omega
            ·
              have pos3 : 1≤o 3 := by omega
              have ub3 : o 3≤6 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤6 := by omega
              have ub12 : i 4≤8 := by omega
              have ub13 : i 5≤10 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6707 d.ge) (Nat.mul_le_mul_left 5167 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1209 z1.le) (Nat.mul_le_mul_left 7129 z2.le))) (Nat.add_le_add (Nat.add_le_add ub3 (Nat.mul_le_mul_left 3919 pos3)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 9917 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub12 (Nat.mul_le_mul_left 2414 cap5)) (Nat.add_le_add (Nat.mul_le_mul_left 11913 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6707 ub6) (Nat.mul_le_mul_left 6707 ub7)) (Nat.mul_le_mul_left 5541 g3))))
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
              have ub2 : o 2≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have ub12 : i 4≤8 := by omega
              have ub13 : i 5≤10 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7477 d.ge) (Nat.mul_le_mul_left 5937 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1979 z1.le) (Nat.mul_le_mul_left 4776 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add ub2 (Nat.mul_le_mul_left 11848 (Nat.zero_le (i 2)))) (Nat.add_le_add ub10 (Nat.mul_le_mul_left 4750 z3.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub11 (Nat.mul_le_mul_left 770 z4.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1931 ub12) (Nat.mul_le_mul_left 9499 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add ub13 (Nat.mul_le_mul_left 7477 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 4776 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 7477 ub7))))) (Nat.add_le_add (Nat.mul_le_mul_left 3949 g2) (Nat.mul_le_mul_left 1592 g11)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have ub2 : o 2≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have ub13 : i 5≤10 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13414 d.ge) (Nat.mul_le_mul_left 11874 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7916 z1.le) (Nat.mul_le_mul_left 2754 ub2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 13871 z3.le) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6707 cap4) (Nat.mul_le_mul_left 9121 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 9499 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13414 ub6) (Nat.mul_le_mul_left 13414 ub7)) (Nat.mul_le_mul_left 5541 g2))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos4 : 1≤o 4 := by omega
              have ub2 : o 2≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have ub13 : i 5≤10 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7477 d.ge) (Nat.mul_le_mul_left 5937 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1979 z1.le) (Nat.mul_le_mul_left 4776 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add ub2 (Nat.mul_le_mul_left 11848 (Nat.zero_le (i 2)))) (Nat.add_le_add ub10 (Nat.mul_le_mul_left 4750 z3.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub11 (Nat.mul_le_mul_left 1931 cap4)) (Nat.add_le_add (Nat.mul_le_mul_left 1161 pos4) (Nat.mul_le_mul_left 9499 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add ub13 (Nat.mul_le_mul_left 7477 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 4776 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 7477 ub7))))) (Nat.add_le_add (Nat.mul_le_mul_left 3949 g2) (Nat.mul_le_mul_left 1592 g11)))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub2 : o 2≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤10 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13513 d.ge) (Nat.mul_le_mul_left 11973 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 8015 z1.le) (Nat.mul_le_mul_left 13657 ub2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 418 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 9499 cap3) (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6806 z4.le) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.mul_le_mul_left 9220 z5.le) (Nat.mul_le_mul_left 13513 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13513 ub7) (Nat.mul_le_mul_left 139 g2)) (Nat.mul_le_mul_left 2236 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have ub5 : o 5≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5319 d.ge) (Nat.mul_le_mul_left 3779 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 179 (Nat.zero_le (o 1))) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8613 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 1305 cap3)) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1388 (Nat.zero_le (o 4))) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.mul_le_mul_left 1026 ub5) (Nat.mul_le_mul_left 8196 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5319 ub6) (Nat.mul_le_mul_left 5319 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 2871 g2) (Nat.mul_le_mul_left 2236 g3)))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5319 d.ge) (Nat.mul_le_mul_left 3779 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 179 (Nat.zero_le (o 1))) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8613 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 1305 cap3)) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1388 pos4) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.mul_le_mul_left 1026 z5.le) (Nat.mul_le_mul_left 8196 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5319 ub6) (Nat.mul_le_mul_left 5319 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 2871 g2) (Nat.mul_le_mul_left 2236 g3)))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4293 d.ge) (Nat.mul_le_mul_left 2753 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1205 (Nat.zero_le (o 1))) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7074 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 1618 pos3)) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 2414 pos4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2845 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 9501 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 4293 ub6) (Nat.mul_le_mul_left 4293 ub7))) (Nat.add_le_add (Nat.mul_le_mul_left 2358 g2) (Nat.mul_le_mul_left 3184 g3))))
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
              have ub1 : o 1≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤6 := by omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9182 d.ge) (Nat.mul_le_mul_left 7642 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 3684 ub1) (Nat.mul_le_mul_left 6708 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9604 z2.le) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 5168 z3.le) (Nat.zero_le (i 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9917 ub11) (Nat.mul_le_mul_left 2475 z4.le)) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 418 cap5))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 5)) (Nat.zero_le (i 5))) (Nat.add_le_add (Nat.mul_le_mul_left 9182 ub6) (Nat.mul_le_mul_left 6708 (Nat.zero_le (i 6))))))) (Nat.add_le_add (Nat.mul_le_mul_left 9182 ub7) (Nat.mul_le_mul_left 2236 g11)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have ub1 : o 1≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤6 := by omega
              have ub13 : i 5≤10 := by omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13414 d.ge) (Nat.mul_le_mul_left 11874 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7916 ub1) (Nat.mul_le_mul_left 13836 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13871 z3.le) (Nat.mul_le_mul_left 16624 ub11)) (Nat.add_le_add (Nat.mul_le_mul_left 6707 cap4) (Nat.mul_le_mul_left 9121 z5.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7125 ub13) (Nat.mul_le_mul_left 13414 ub6)) (Nat.mul_le_mul_left 13414 ub7)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos5 : 1≤o 5 := by omega
              have ub1 : o 1≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤6 := by omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6707 d.ge) (Nat.mul_le_mul_left 5167 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1209 ub1) (Nat.mul_le_mul_left 7125 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7129 z2.le) (Nat.mul_le_mul_left 2414 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 9499 ub11) (Nat.mul_le_mul_left 418 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2336 pos5) (Nat.mul_le_mul_left 6707 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 7125 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 6707 ub7))) (Nat.mul_le_mul_left 2375 g11)))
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
              have ub1 : o 1≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9182 d.ge) (Nat.mul_le_mul_left 7642 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 3684 ub1) (Nat.mul_le_mul_left 6708 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9604 z2.le) (Nat.mul_le_mul_left 9917 cap3)) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 4749 pos3)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 3)) (Nat.mul_le_mul_left 2475 z4.le)) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 418 cap5))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 5)) (Nat.zero_le (i 5))) (Nat.add_le_add (Nat.mul_le_mul_left 9182 ub6) (Nat.mul_le_mul_left 6708 (Nat.zero_le (i 6))))))) (Nat.add_le_add (Nat.mul_le_mul_left 9182 ub7) (Nat.mul_le_mul_left 2236 g11)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos3 : 1≤o 3 := by omega
              have ub1 : o 1≤9 := by omega
              have ub3 : o 3≤6 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤6 := by omega
              have ub12 : i 4≤8 := by omega
              have ub13 : i 5≤10 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6707 d.ge) (Nat.mul_le_mul_left 5167 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1209 ub1) (Nat.mul_le_mul_left 7129 z2.le))) (Nat.add_le_add (Nat.add_le_add ub3 (Nat.mul_le_mul_left 3919 pos3)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 9917 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub12 (Nat.mul_le_mul_left 2414 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 9499 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6707 ub6) (Nat.mul_le_mul_left 6707 ub7)) (Nat.mul_le_mul_left 5541 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub3 : o 3≤6 := by omega
              have ub5 : o 5≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤6 := by omega
              have ub12 : i 4≤8 := by omega
              have ub13 : i 5≤10 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5498 d.ge) (Nat.mul_le_mul_left 3958 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 5920 z2.le) ub3)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5128 pos3) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 1209 pos4) (Nat.mul_le_mul_left 9917 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub12 (Nat.mul_le_mul_left 1205 ub5)) (Nat.add_le_add (Nat.mul_le_mul_left 9499 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5498 ub6) (Nat.mul_le_mul_left 5498 ub7)) (Nat.mul_le_mul_left 5541 g3))))
              push_cast at combined
              linarith only [combined]
      ·
        by_cases z3 : o 3=0
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub1 : o 1≤9 := by omega
              have ub2 : o 2≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have ub12 : i 4≤8 := by omega
              have ub13 : i 5≤10 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10661 d.ge) (Nat.mul_le_mul_left 9121 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 5163 ub1) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 11118 z3.le) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3954 z4.le) (Nat.mul_le_mul_left 6707 ub12)) (Nat.add_le_add (Nat.mul_le_mul_left 6368 z5.le) (Nat.mul_le_mul_left 9499 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add ub13 (Nat.mul_le_mul_left 10661 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 10661 ub7) (Nat.mul_le_mul_left 5541 g2)))))
              push_cast at combined
              linarith only [combined]
            ·
              have ub1 : o 1≤9 := by omega
              have ub2 : o 2≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have ub12 : i 4≤8 := by omega
              have ub13 : i 5≤10 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7477 d.ge) (Nat.mul_le_mul_left 5937 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1979 ub1) (Nat.mul_le_mul_left 4776 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add ub2 (Nat.mul_le_mul_left 11848 (Nat.zero_le (i 2)))) (Nat.add_le_add ub10 (Nat.mul_le_mul_left 4750 z3.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub11 (Nat.mul_le_mul_left 770 z4.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1931 ub12) (Nat.mul_le_mul_left 9499 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add ub13 (Nat.mul_le_mul_left 7477 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 4776 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 7477 ub7))))) (Nat.add_le_add (Nat.mul_le_mul_left 3949 g2) (Nat.mul_le_mul_left 1592 g11)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub1 : o 1≤9 := by omega
              have ub2 : o 2≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have ub13 : i 5≤10 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10661 d.ge) (Nat.mul_le_mul_left 9121 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 5163 ub1) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 11118 z3.le) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6707 cap4) (Nat.mul_le_mul_left 2753 pos4)) (Nat.add_le_add (Nat.mul_le_mul_left 6368 z5.le) (Nat.mul_le_mul_left 9499 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add ub13 (Nat.mul_le_mul_left 10661 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 10661 ub7) (Nat.mul_le_mul_left 5541 g2)))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos4 : 1≤o 4 := by omega
              have ub3 : o 3≤6 := by omega
              have ub5 : o 5≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub9 : i 1≤9 := by omega
              have ub11 : i 3≤6 := by omega
              have ub12 : i 4≤8 := by omega
              have ub13 : i 5≤10 := by omega
              have ub14 : i 6≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5498 d.ge) (Nat.mul_le_mul_left 3958 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1808 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 2 ub9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8880 (Nat.zero_le (i 2))) ub3) (Nat.add_le_add (Nat.mul_le_mul_left 4750 z3.le) (Nat.mul_le_mul_left 5938 ub11)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4900 cap4) (Nat.zero_le (o 4))) (Nat.add_le_add (Nat.mul_le_mul_left 6108 pos4) ub12)) (Nat.add_le_add (Nat.add_le_add ub5 (Nat.mul_le_mul_left 3562 (Nat.zero_le (i 5)))) (Nat.add_le_add ub13 (Nat.mul_le_mul_left 5498 ub6))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1808 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 2 ub14)) (Nat.add_le_add (Nat.mul_le_mul_left 5498 ub7) (Nat.mul_le_mul_left 2960 g2))) (Nat.mul_le_mul_left 602 g11)))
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
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5319 d.ge) (Nat.mul_le_mul_left 3779 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 179 pos1) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8613 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 1305 cap3)) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1388 (Nat.zero_le (o 4))) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.mul_le_mul_left 1026 z5.le) (Nat.mul_le_mul_left 8196 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5319 ub6) (Nat.mul_le_mul_left 5319 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 2871 g2) (Nat.mul_le_mul_left 2236 g3)))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos1 : 1≤o 1 := by omega
              have pos3 : 1≤o 3 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4293 d.ge) (Nat.mul_le_mul_left 2753 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1205 pos1) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7074 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 1618 pos3)) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 2414 (Nat.zero_le (o 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2845 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 9501 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 4293 ub6) (Nat.mul_le_mul_left 4293 ub7))) (Nat.add_le_add (Nat.mul_le_mul_left 2358 g2) (Nat.mul_le_mul_left 3184 g3))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos1 : 1≤o 1 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5319 d.ge) (Nat.mul_le_mul_left 3779 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 179 pos1) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8613 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 1305 cap3)) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1388 pos4) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.mul_le_mul_left 1026 z5.le) (Nat.mul_le_mul_left 8196 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5319 ub6) (Nat.mul_le_mul_left 5319 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 2871 g2) (Nat.mul_le_mul_left 2236 g3)))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos1 : 1≤o 1 := by omega
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4293 d.ge) (Nat.mul_le_mul_left 2753 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1205 pos1) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7074 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 1618 pos3)) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 2414 pos4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2845 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 9501 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 4293 ub6) (Nat.mul_le_mul_left 4293 ub7))) (Nat.add_le_add (Nat.mul_le_mul_left 2358 g2) (Nat.mul_le_mul_left 3184 g3))))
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
              have ub0 : o 0≤8 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9182 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 1031 ub0) (Nat.mul_le_mul_left 9918 (Nat.zero_le (i 0))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3684 z1.le) (Nat.mul_le_mul_left 6708 (Nat.zero_le (i 1)))) (Nat.add_le_add (Nat.mul_le_mul_left 9604 z2.le) (Nat.mul_le_mul_left 9918 (Nat.zero_le (i 2)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 5168 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 2475 z4.le))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 418 cap5)) (Nat.add_le_add (Nat.zero_le (o 5)) (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9182 ub6) (Nat.mul_le_mul_left 6708 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 9182 ub7) (Nat.mul_le_mul_left 3306 g0))) (Nat.mul_le_mul_left 2236 g11)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have ub0 : o 0≤8 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤8 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have ub13 : i 5≤10 := by omega
              have ub15 : i 7≤1 := by omega
              have cut6 := H.gate ({0,2,3,7} : Finset Index) ({0,7} : Finset Index) (by decide)
              have g6 : 2*(o 0 + o 7)+3*(i 0 + i 2 + i 3 + i 7)+55+3*0≤75 := by
                have hit : 0<(o 0 + o 7) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut6
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13414 d.ge) (Nat.mul_le_mul_left 792 ub0)) (Nat.add_le_add (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7916 z1.le) (Nat.mul_le_mul_left 13836 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13871 z3.le) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 6707 cap4) (Nat.mul_le_mul_left 9121 z5.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7125 ub13) (Nat.mul_le_mul_left 13414 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 2332 ub7) (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 7))))))) (Nat.add_le_add ub15 (Nat.mul_le_mul_left 5541 g6)))
              push_cast at combined
              linarith only [combined]
            ·
              have ub3 : o 3≤6 := by omega
              have ub5 : o 5≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub9 : i 1≤9 := by omega
              have ub11 : i 3≤6 := by omega
              have ub12 : i 4≤8 := by omega
              have ub13 : i 5≤10 := by omega
              have ub14 : i 6≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11040 d.ge) (Nat.mul_le_mul_left 14250 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 5542 z1.le) (Nat.mul_le_mul_left 2374 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add ub9 (Nat.mul_le_mul_left 11462 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 14250 (Nat.zero_le (i 2))) ub3))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9914 z3.le) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 4333 cap4) ub12)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5164 cap5) ub5) (Nat.add_le_add (Nat.mul_le_mul_left 413 (Nat.zero_le (i 5))) ub13)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11040 ub6) (Nat.mul_le_mul_left 2374 (Nat.zero_le (i 6)))) (Nat.add_le_add ub14 (Nat.mul_le_mul_left 11040 ub7))) (Nat.add_le_add (Nat.mul_le_mul_left 4750 g0) (Nat.mul_le_mul_left 791 g11))))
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
              have ub0 : o 0≤8 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤8 := by omega
              have ub10 : i 2≤10 := by omega
              have ub15 : i 7≤1 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have cut6 := H.gate ({0,2,3,7} : Finset Index) ({0,7} : Finset Index) (by decide)
              have g6 : 2*(o 0 + o 7)+3*(i 0 + i 2 + i 3 + i 7)+55+3*0≤75 := by
                have hit : 0<(o 0 + o 7) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut6
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6497 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 7435 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 999 z1.le) (Nat.mul_le_mul_left 6919 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7435 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2482 cap3) (Nat.mul_le_mul_left 210 (Nat.zero_le (o 4)))) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 2204 cap5))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1787 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 6497 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 1541 ub7) (Nat.mul_le_mul_left 7435 (Nat.zero_le (i 7))))))) (Nat.add_le_add (Nat.add_le_add ub15 (Nat.mul_le_mul_left 2236 g3)) (Nat.mul_le_mul_left 2478 g6)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have ub0 : o 0≤8 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have cut6 := H.gate ({0,2,3,7} : Finset Index) ({0,7} : Finset Index) (by decide)
              have g6 : 2*(o 0 + o 7)+3*(i 0 + i 2 + i 3 + i 7)+55+3*0≤75 := by
                have hit : 0<(o 0 + o 7) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut6
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6707 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 444 ub0) (Nat.mul_le_mul_left 7086 (Nat.zero_le (i 0))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1209 z1.le) (Nat.mul_le_mul_left 7129 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7086 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 2414 cap3)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 3)) (Nat.mul_le_mul_left 418 (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.mul_le_mul_left 2414 z5.le) (Nat.mul_le_mul_left 6707 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 7)) (Nat.mul_le_mul_left 1984 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 7086 (Nat.zero_le (i 7))) (Nat.mul_le_mul_left 2375 g3))))) (Nat.mul_le_mul_left 2362 g6))
              push_cast at combined
              linarith only [combined]
            ·
              have pos4 : 1≤o 4 := by omega
              have ub0 : o 0≤8 := by omega
              have ub5 : o 5≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤8 := by omega
              have ub10 : i 2≤10 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6497 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 7435 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 999 z1.le) (Nat.mul_le_mul_left 6919 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7435 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2482 cap3) (Nat.mul_le_mul_left 210 pos4)) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 418 cap5))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1786 ub5) (Nat.zero_le (i 5))) (Nat.add_le_add (Nat.mul_le_mul_left 6497 ub6) (Nat.mul_le_mul_left 6497 ub7))))) (Nat.add_le_add (Nat.mul_le_mul_left 2478 g0) (Nat.mul_le_mul_left 2236 g3)))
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
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have ub12 : i 4≤8 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6100 d.ge) (Nat.mul_le_mul_left 6840 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 602 z1.le) (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add ub10 (Nat.mul_le_mul_left 6557 z3.le)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 607 (Nat.zero_le (o 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6707 ub12) (Nat.mul_le_mul_left 1807 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2658 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 6100 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6100 ub7) (Nat.mul_le_mul_left 2280 g0)) (Nat.mul_le_mul_left 3261 g2))))
              push_cast at combined
              linarith only [combined]
            ·
              have ub0 : o 0≤8 := by omega
              have ub2 : o 2≤10 := by omega
              have ub3 : o 3≤6 := by omega
              have ub5 : o 5≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤8 := by omega
              have ub9 : i 1≤9 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have ub12 : i 4≤8 := by omega
              have ub13 : i 5≤10 := by omega
              have ub14 : i 6≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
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
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54979 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 59368 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 1)) (Nat.mul_le_mul_left 18073 (Nat.zero_le (i 1)))) (Nat.add_le_add ub9 ub2))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 148167 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 3 ub10)) (Nat.add_le_add ub3 (Nat.mul_le_mul_left 14836 z3.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 ub11) (Nat.mul_le_mul_left 12091 (Nat.zero_le (o 4)))) (Nat.add_le_add (Nat.mul_le_mul_left 2 ub12) ub5)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 35622 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 3 ub13)) (Nat.add_le_add (Nat.mul_le_mul_left 54979 ub6) (Nat.mul_le_mul_left 18073 (Nat.zero_le (i 6))))) (Nat.add_le_add (Nat.add_le_add ub14 (Nat.mul_le_mul_left 54979 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 19789 g0) (Nat.mul_le_mul_left 13267 g2)))) (Nat.add_le_add (Nat.mul_le_mul_left 16332 g7) (Nat.mul_le_mul_left 6024 g11))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6100 d.ge) (Nat.mul_le_mul_left 6840 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 602 z1.le) (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add ub10 (Nat.mul_le_mul_left 6557 z3.le)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 6707 cap4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7314 pos4) (Nat.mul_le_mul_left 1807 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2658 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 6100 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6100 ub7) (Nat.mul_le_mul_left 2280 g0)) (Nat.mul_le_mul_left 3261 g2))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos4 : 1≤o 4 := by omega
              have ub3 : o 3≤6 := by omega
              have ub5 : o 5≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub9 : i 1≤9 := by omega
              have ub11 : i 3≤6 := by omega
              have ub12 : i 4≤8 := by omega
              have ub13 : i 5≤10 := by omega
              have ub14 : i 6≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5498 d.ge) (Nat.mul_le_mul_left 5937 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 1807 (Nat.zero_le (i 1))) ub9)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14817 (Nat.zero_le (i 2))) ub3) (Nat.add_le_add (Nat.mul_le_mul_left 4750 z3.le) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4900 cap4) (Nat.mul_le_mul_left 6109 pos4)) (Nat.add_le_add ub12 ub5)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3562 (Nat.zero_le (i 5))) ub13) (Nat.add_le_add (Nat.mul_le_mul_left 5498 ub6) (Nat.mul_le_mul_left 1807 (Nat.zero_le (i 6))))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub14 (Nat.mul_le_mul_left 5498 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 1979 g0) (Nat.mul_le_mul_left 2960 g2))) (Nat.mul_le_mul_left 602 g11)))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub0 : o 0≤8 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5319 d.ge) (Nat.mul_le_mul_left 3779 ub0)) (Nat.add_le_add (Nat.mul_le_mul_left 179 (Nat.zero_le (o 1))) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8613 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 1305 cap3)) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1388 (Nat.zero_le (o 4))) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.mul_le_mul_left 1026 z5.le) (Nat.mul_le_mul_left 8196 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5319 ub6) (Nat.mul_le_mul_left 5319 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 2871 g2) (Nat.mul_le_mul_left 2236 g3)))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos3 : 1≤o 3 := by omega
              have pos5 : 1≤o 5 := by omega
              have ub0 : o 0≤8 := by omega
              have ub2 : o 2≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤8 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3865 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 3487 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1633 (Nat.zero_le (o 1))) ub2) (Nat.add_le_add (Nat.mul_le_mul_left 9917 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 2 ub10)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 150 pos3) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 2842 (Nat.zero_le (o 4))) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 428 pos5) (Nat.mul_le_mul_left 6012 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 3865 ub6) (Nat.mul_le_mul_left 3865 ub7))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1162 g0) (Nat.mul_le_mul_left 2143 g2)) (Nat.mul_le_mul_left 2236 g3)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub0 : o 0≤8 := by omega
              have ub2 : o 2≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤8 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3865 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 3487 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1633 (Nat.zero_le (o 1))) ub2) (Nat.add_le_add (Nat.mul_le_mul_left 9917 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 2 ub10)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 150 pos3) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 2842 pos4) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 428 (Nat.zero_le (o 5))) (Nat.mul_le_mul_left 6012 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 3865 ub6) (Nat.mul_le_mul_left 3865 ub7))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1162 g0) (Nat.mul_le_mul_left 2143 g2)) (Nat.mul_le_mul_left 2236 g3)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have pos5 : 1≤o 5 := by omega
              have ub0 : o 0≤8 := by omega
              have ub2 : o 2≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤8 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have ub15 : i 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have cut6 := H.gate ({0,2,3,7} : Finset Index) ({0,7} : Finset Index) (by decide)
              have g6 : 2*(o 0 + o 7)+3*(i 0 + i 2 + i 3 + i 7)+55+3*0≤75 := by
                have hit : 0<(o 0 + o 7) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut6
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3865 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 3487 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1633 (Nat.zero_le (o 1))) ub2) (Nat.add_le_add (Nat.mul_le_mul_left 9917 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 2 ub10)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 150 pos3) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 2842 pos4) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 428 pos5) (Nat.mul_le_mul_left 6012 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 3865 ub6) (Nat.mul_le_mul_left 1541 ub7))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3487 (Nat.zero_le (i 7))) ub15) (Nat.add_le_add (Nat.mul_le_mul_left 2143 g2) (Nat.mul_le_mul_left 2236 g3))) (Nat.mul_le_mul_left 1162 g6)))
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
              have ub0 : o 0≤8 := by omega
              have ub1 : o 1≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤8 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have ub12 : i 4≤8 := by omega
              have ub13 : i 5≤10 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 126227 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 166240 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 71247 ub1) (Nat.mul_le_mul_left 130447 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 166240 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 130797 z3.le) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 59157 z4.le) (Nat.mul_le_mul_left 67070 ub12))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 83297 z5.le) (Nat.mul_le_mul_left 71250 ub13)) (Nat.add_le_add (Nat.mul_le_mul_left 126227 ub6) (Nat.mul_le_mul_left 126227 ub7))))) (Nat.mul_le_mul_left 55413 g0))
              push_cast at combined
              linarith only [combined]
            ·
              have pos5 : 1≤o 5 := by omega
              have ub1 : o 1≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8151 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 9918 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 2653 ub1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6708 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 8573 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 9918 (Nat.zero_le (i 2))) (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4137 z3.le) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 1444 z4.le) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 418 cap5) (Nat.zero_le (o 5))) (Nat.add_le_add (Nat.mul_le_mul_left 1031 pos5) (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8151 ub6) (Nat.mul_le_mul_left 6708 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 8151 ub7) (Nat.mul_le_mul_left 3306 g0))) (Nat.mul_le_mul_left 2236 g11)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub0 : o 0≤8 := by omega
              have ub1 : o 1≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤8 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have ub13 : i 5≤10 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12623 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7125 ub1) (Nat.mul_le_mul_left 13045 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13080 z3.le) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 6707 cap4) (Nat.mul_le_mul_left 791 pos4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8330 z5.le) (Nat.mul_le_mul_left 7125 ub13)) (Nat.add_le_add (Nat.mul_le_mul_left 12623 ub6) (Nat.mul_le_mul_left 12623 ub7))))) (Nat.mul_le_mul_left 5541 g0))
              push_cast at combined
              linarith only [combined]
            ·
              have pos0 : 1≤o 0 := by omega
              have pos5 : 1≤o 5 := by omega
              have ub1 : o 1≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6707 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 1444 pos0) (Nat.mul_le_mul_left 9918 (Nat.zero_le (i 0))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1209 ub1) (Nat.mul_le_mul_left 6708 (Nat.zero_le (i 1)))) (Nat.add_le_add (Nat.mul_le_mul_left 7129 z2.le) (Nat.mul_le_mul_left 9918 (Nat.zero_le (i 2)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 2693 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3))) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 418 cap5) (Nat.zero_le (o 5))) (Nat.add_le_add (Nat.mul_le_mul_left 2475 pos5) (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6707 ub6) (Nat.mul_le_mul_left 6708 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 6707 ub7) (Nat.mul_le_mul_left 3306 g0))) (Nat.mul_le_mul_left 2236 g11)))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub0 : o 0≤8 := by omega
              have ub1 : o 1≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤8 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6441 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 7351 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 943 ub1) (Nat.mul_le_mul_left 6863 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7351 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2148 cap3) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 266 (Nat.zero_le (o 4))) (Nat.mul_le_mul_left 418 (Nat.zero_le (i 4))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2148 z5.le) (Nat.mul_le_mul_left 6441 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 6441 ub7) (Nat.mul_le_mul_left 2450 g0))))) (Nat.mul_le_mul_left 2375 g3))
              push_cast at combined
              linarith only [combined]
            ·
              have pos3 : 1≤o 3 := by omega
              have ub3 : o 3≤6 := by omega
              have ub5 : o 5≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤6 := by omega
              have ub12 : i 4≤8 := by omega
              have ub13 : i 5≤10 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5498 d.ge) (Nat.mul_le_mul_left 5937 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 5920 z2.le) (Nat.mul_le_mul_left 5937 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add ub3 (Nat.mul_le_mul_left 1170 pos3)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 1209 (Nat.zero_le (o 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3980 (Nat.zero_le (i 4))) ub12) (Nat.add_le_add (Nat.mul_le_mul_left 1205 ub5) (Nat.mul_le_mul_left 3562 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add ub13 (Nat.mul_le_mul_left 5498 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 5498 ub7) (Nat.mul_le_mul_left 1979 g0))))) (Nat.mul_le_mul_left 3562 g3))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub0 : o 0≤8 := by omega
              have ub1 : o 1≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤8 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6441 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 7351 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 943 ub1) (Nat.mul_le_mul_left 6863 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7351 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2148 cap3) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 266 pos4) (Nat.mul_le_mul_left 418 (Nat.zero_le (i 4))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2148 z5.le) (Nat.mul_le_mul_left 6441 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 6441 ub7) (Nat.mul_le_mul_left 2450 g0))))) (Nat.mul_le_mul_left 2375 g3))
              push_cast at combined
              linarith only [combined]
            ·
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub3 : o 3≤6 := by omega
              have ub5 : o 5≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤6 := by omega
              have ub12 : i 4≤8 := by omega
              have ub13 : i 5≤10 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5498 d.ge) (Nat.mul_le_mul_left 5937 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 5920 z2.le) (Nat.mul_le_mul_left 5937 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add ub3 (Nat.mul_le_mul_left 1170 pos3)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 1209 pos4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3980 (Nat.zero_le (i 4))) ub12) (Nat.add_le_add (Nat.mul_le_mul_left 1205 ub5) (Nat.mul_le_mul_left 3562 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add ub13 (Nat.mul_le_mul_left 5498 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 5498 ub7) (Nat.mul_le_mul_left 1979 g0))))) (Nat.mul_le_mul_left 3562 g3))
              push_cast at combined
              linarith only [combined]
      ·
        by_cases z3 : o 3=0
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub1 : o 1≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have ub12 : i 4≤8 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6100 d.ge) (Nat.mul_le_mul_left 6840 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 602 ub1) (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add ub10 (Nat.mul_le_mul_left 6557 z3.le)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 607 (Nat.zero_le (o 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6707 ub12) (Nat.mul_le_mul_left 1807 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2658 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 6100 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6100 ub7) (Nat.mul_le_mul_left 2280 g0)) (Nat.mul_le_mul_left 3261 g2))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos1 : 1≤o 1 := by omega
              have ub0 : o 0≤8 := by omega
              have ub2 : o 2≤10 := by omega
              have ub3 : o 3≤6 := by omega
              have ub5 : o 5≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤8 := by omega
              have ub9 : i 1≤9 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have ub12 : i 4≤8 := by omega
              have ub13 : i 5≤10 := by omega
              have ub14 : i 6≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54979 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 59368 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add pos1 (Nat.mul_le_mul_left 18073 (Nat.zero_le (i 1)))) (Nat.add_le_add ub9 ub2))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 148167 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 3 ub10)) (Nat.add_le_add ub3 (Nat.mul_le_mul_left 47500 z3.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 ub11) (Nat.mul_le_mul_left 12091 (Nat.zero_le (o 4)))) (Nat.add_le_add (Nat.mul_le_mul_left 48998 ub12) ub5)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 35622 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 3 ub13)) (Nat.add_le_add (Nat.mul_le_mul_left 54979 ub6) (Nat.mul_le_mul_left 18073 (Nat.zero_le (i 6))))) (Nat.add_le_add (Nat.add_le_add ub14 (Nat.mul_le_mul_left 54979 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 19789 g0) (Nat.mul_le_mul_left 29599 g2)))) (Nat.mul_le_mul_left 6024 g11)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub1 : o 1≤9 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6100 d.ge) (Nat.mul_le_mul_left 6840 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 602 ub1) (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add ub10 (Nat.mul_le_mul_left 6557 z3.le)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 6707 cap4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7314 pos4) (Nat.mul_le_mul_left 1807 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2658 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 6100 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6100 ub7) (Nat.mul_le_mul_left 2280 g0)) (Nat.mul_le_mul_left 3261 g2))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos4 : 1≤o 4 := by omega
              have ub3 : o 3≤6 := by omega
              have ub5 : o 5≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub9 : i 1≤9 := by omega
              have ub11 : i 3≤6 := by omega
              have ub12 : i 4≤8 := by omega
              have ub13 : i 5≤10 := by omega
              have ub14 : i 6≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5498 d.ge) (Nat.mul_le_mul_left 5937 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 1807 (Nat.zero_le (i 1))) ub9)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14817 (Nat.zero_le (i 2))) ub3) (Nat.add_le_add (Nat.mul_le_mul_left 4750 z3.le) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4900 cap4) (Nat.mul_le_mul_left 6109 pos4)) (Nat.add_le_add ub12 ub5)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3562 (Nat.zero_le (i 5))) ub13) (Nat.add_le_add (Nat.mul_le_mul_left 5498 ub6) (Nat.mul_le_mul_left 1807 (Nat.zero_le (i 6))))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub14 (Nat.mul_le_mul_left 5498 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 1979 g0) (Nat.mul_le_mul_left 2960 g2))) (Nat.mul_le_mul_left 602 g11)))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have pos1 : 1≤o 1 := by omega
              have pos3 : 1≤o 3 := by omega
              have ub0 : o 0≤8 := by omega
              have ub2 : o 2≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤8 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3865 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 3487 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1633 pos1) ub2) (Nat.add_le_add (Nat.mul_le_mul_left 9917 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 2 ub10)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 150 pos3) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 2842 (Nat.zero_le (o 4))) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 428 (Nat.zero_le (o 5))) (Nat.mul_le_mul_left 6012 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 3865 ub6) (Nat.mul_le_mul_left 3865 ub7))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1162 g0) (Nat.mul_le_mul_left 2143 g2)) (Nat.mul_le_mul_left 2236 g3)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos1 : 1≤o 1 := by omega
              have pos3 : 1≤o 3 := by omega
              have pos5 : 1≤o 5 := by omega
              have ub0 : o 0≤8 := by omega
              have ub2 : o 2≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤8 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3865 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 3487 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1633 pos1) ub2) (Nat.add_le_add (Nat.mul_le_mul_left 9917 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 2 ub10)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 150 pos3) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 2842 (Nat.zero_le (o 4))) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 428 pos5) (Nat.mul_le_mul_left 6012 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 3865 ub6) (Nat.mul_le_mul_left 3865 ub7))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1162 g0) (Nat.mul_le_mul_left 2143 g2)) (Nat.mul_le_mul_left 2236 g3)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos1 : 1≤o 1 := by omega
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub0 : o 0≤8 := by omega
              have ub2 : o 2≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤8 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3865 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 3487 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1633 pos1) ub2) (Nat.add_le_add (Nat.mul_le_mul_left 9917 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 2 ub10)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 150 pos3) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 2842 pos4) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 428 (Nat.zero_le (o 5))) (Nat.mul_le_mul_left 6012 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 3865 ub6) (Nat.mul_le_mul_left 3865 ub7))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1162 g0) (Nat.mul_le_mul_left 2143 g2)) (Nat.mul_le_mul_left 2236 g3)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos1 : 1≤o 1 := by omega
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have pos5 : 1≤o 5 := by omega
              have ub0 : o 0≤8 := by omega
              have ub2 : o 2≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤8 := by omega
              have ub10 : i 2≤10 := by omega
              have ub11 : i 3≤6 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤72 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤78 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3865 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 3487 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1633 pos1) ub2) (Nat.add_le_add (Nat.mul_le_mul_left 9917 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 2 ub10)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 150 pos3) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 2842 pos4) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 428 pos5) (Nat.mul_le_mul_left 6012 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 3865 ub6) (Nat.mul_le_mul_left 3865 ub7))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1162 g0) (Nat.mul_le_mul_left 2143 g2)) (Nat.mul_le_mul_left 2236 g3)))
              push_cast at combined
              linarith only [combined]

theorem local5 (o i : Index → ℕ) (H : Profile pop 5 o i) :
    (-160323:ℤ)+((-836:ℤ)*(o 3:ℤ) + (-7125:ℤ)*(o 4:ℤ) + (-5937:ℤ)*(o 5:ℤ))≤(-16624:ℤ)*(i 2:ℤ) + (-16624:ℤ)*(i 3:ℤ) + (-4293:ℤ)*(i 4:ℤ) + (-5937:ℤ)*(i 5:ℤ) := by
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
          have ub4 : o 4≤9 := by omega
          have ub6 : o 6≤1 := by omega
          have ub10 : i 2≤10 := by omega
          have ub11 : i 3≤6 := by omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11874 d.ge) (Nat.mul_le_mul_left 11874 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 11874 z1.le) (Nat.mul_le_mul_left 11874 o2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16624 ub10) (Nat.mul_le_mul_left 11038 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 16624 ub11) (Nat.mul_le_mul_left 4293 cap4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 456 ub4) (Nat.mul_le_mul_left 5937 cap5)) (Nat.add_le_add (Nat.mul_le_mul_left 11874 ub6) (Nat.mul_le_mul_left 11874 o7.le))))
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
          have pos3 : 1≤o 3 := by omega
          have ub3 : o 3≤6 := by omega
          have ub5 : o 5≤9 := by omega
          have ub6 : o 6≤1 := by omega
          have ub10 : i 2≤10 := by omega
          have ub11 : i 3≤6 := by omega
          have ub12 : i 4≤9 := by omega
          have ub13 : i 5≤9 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7125 d.ge) (Nat.mul_le_mul_left 7125 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7125 z1.le) (Nat.mul_le_mul_left 7125 o2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16624 ub10) ub3) (Nat.add_le_add (Nat.mul_le_mul_left 4794 pos3) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12331 (Nat.zero_le (i 4))) ub12) (Nat.add_le_add (Nat.mul_le_mul_left 1188 ub5) (Nat.mul_le_mul_left 10687 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add ub13 (Nat.mul_le_mul_left 7125 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 7125 o7.le) (Nat.mul_le_mul_left 5541 g3)))))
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
          have ub0 : o 0≤8 := by omega
          have ub1 : o 1≤9 := by omega
          have ub5 : o 5≤9 := by omega
          have ub6 : o 6≤1 := by omega
          have ub7 : o 7≤1 := by omega
          have ub8 : i 0≤8 := by omega
          have ub9 : i 1≤9 := by omega
          have ub10 : i 2≤10 := by omega
          have ub11 : i 3≤6 := by omega
          have ub14 : i 6≤1 := by omega
          have ub15 : i 7≤1 := by omega
          have cut12 := H.gate ({0,1,2,3,6,7} : Finset Index) ({0,1,6,7} : Finset Index) (by decide)
          have g12 : 2*(o 0 + o 1 + o 6 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 6 + i 7)+55+3*0≤105 := by
            have hit : 0<(o 0 + o 1 + o 6 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut12
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8221 d.ge) (Nat.mul_le_mul_left 4293 h)) (Nat.add_le_add ub0 (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 0))))) (Nat.add_le_add (Nat.add_le_add ub8 ub1) (Nat.add_le_add (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 1))) ub9))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8221 o2.le) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 7385 z3.le) ub11)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1096 z4.le) (Nat.mul_le_mul_left 1644 cap5)) (Nat.add_le_add (Nat.mul_le_mul_left 640 ub5) ub6)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 6))) ub14) (Nat.add_le_add ub7 (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 7))))) (Nat.add_le_add ub15 (Nat.mul_le_mul_left 4110 g12))))
          push_cast at combined
          linarith only [combined]
      ·
        by_cases z5 : o 5=0
        ·
          have ub0 : o 0≤8 := by omega
          have ub1 : o 1≤9 := by omega
          have ub6 : o 6≤1 := by omega
          have ub7 : o 7≤1 := by omega
          have ub8 : i 0≤8 := by omega
          have ub9 : i 1≤9 := by omega
          have ub10 : i 2≤10 := by omega
          have ub11 : i 3≤6 := by omega
          have ub12 : i 4≤9 := by omega
          have ub13 : i 5≤9 := by omega
          have ub15 : i 7≤1 := by omega
          have cut8 := H.gate ({0,1,2,3,7} : Finset Index) ({0,1,7} : Finset Index) (by decide)
          have g8 : 2*(o 0 + o 1 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 7)+55+3*0≤102 := by
            have hit : 0<(o 0 + o 1 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut8
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7125 d.ge) (Nat.mul_le_mul_left 5936 h)) (Nat.add_le_add ub0 (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 0))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 ub8) ub1) (Nat.add_le_add (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 2 ub9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7125 o2.le) (Nat.mul_le_mul_left 2 ub10)) (Nat.add_le_add (Nat.mul_le_mul_left 6289 z3.le) (Nat.mul_le_mul_left 2 ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1644 (Nat.zero_le (i 4))) ub12) (Nat.add_le_add (Nat.mul_le_mul_left 1188 z5.le) ub13)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7125 ub6) (Nat.mul_le_mul_left 5936 (Nat.zero_le (i 6)))) (Nat.add_le_add ub7 (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 7))))) (Nat.add_le_add (Nat.mul_le_mul_left 2 ub15) (Nat.mul_le_mul_left 3562 g8))))
          push_cast at combined
          linarith only [combined]
        ·
          have ub4 : o 4≤9 := by omega
          have ub6 : o 6≤1 := by omega
          have cut8 := H.gate ({0,1,2,3,7} : Finset Index) ({0,1,7} : Finset Index) (by decide)
          have g8 : 2*(o 0 + o 1 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 7)+55+3*0≤102 := by
            have hit : 0<(o 0 + o 1 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut8
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9500 d.ge) (Nat.mul_le_mul_left 2374 h)) (Nat.add_le_add (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9500 o2.le) (Nat.mul_le_mul_left 8664 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1919 cap4) (Nat.mul_le_mul_left 456 ub4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3563 cap5) (Nat.mul_le_mul_left 9500 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 2374 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 16624 (Nat.zero_le (i 7))))) (Nat.mul_le_mul_left 4750 g8)))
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
          have ub10 : i 2≤10 := by omega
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
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6232 d.ge) (Nat.mul_le_mul_left 9348 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 9348 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 2470 o2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 2)) (Nat.mul_le_mul_left 1634 ub10)) (Nat.add_le_add (Nat.mul_le_mul_left 1634 cap3) (Nat.zero_le (i 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 893 (Nat.zero_le (o 4))) (Nat.mul_le_mul_left 1350 (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.mul_le_mul_left 295 cap5) (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6232 ub6) (Nat.mul_le_mul_left 9348 (Nat.zero_le (i 7)))) (Nat.add_le_add (Nat.mul_le_mul_left 1881 g7) (Nat.mul_le_mul_left 3116 g8)))))
          push_cast at combined
          linarith only [combined]
      ·
        by_cases z5 : o 5=0
        ·
          have ub0 : o 0≤8 := by omega
          have ub1 : o 1≤9 := by omega
          have ub3 : o 3≤6 := by omega
          have ub6 : o 6≤1 := by omega
          have ub7 : o 7≤1 := by omega
          have ub8 : i 0≤8 := by omega
          have ub9 : i 1≤9 := by omega
          have ub10 : i 2≤10 := by omega
          have ub11 : i 3≤6 := by omega
          have ub15 : i 7≤1 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have cut8 := H.gate ({0,1,2,3,7} : Finset Index) ({0,1,7} : Finset Index) (by decide)
          have g8 : 2*(o 0 + o 1 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 7)+55+3*0≤102 := by
            have hit : 0<(o 0 + o 1 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut8
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7125 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 10688 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 2 ub8))) (Nat.add_le_add (Nat.add_le_add ub1 (Nat.mul_le_mul_left 10688 (Nat.zero_le (i 1)))) (Nat.add_le_add (Nat.mul_le_mul_left 2 ub9) (Nat.mul_le_mul_left 7125 o2.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5938 ub10) (Nat.mul_le_mul_left 2331 ub3)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 1644 (Nat.zero_le (i 4))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1188 z5.le) (Nat.mul_le_mul_left 7125 ub6)) (Nat.add_le_add ub7 (Nat.mul_le_mul_left 10688 (Nat.zero_le (i 7))))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 ub15) (Nat.mul_le_mul_left 1979 g3)) (Nat.mul_le_mul_left 3562 g8)))
          push_cast at combined
          linarith only [combined]
        ·
          have pos4 : 1≤o 4 := by omega
          have ub6 : o 6≤1 := by omega
          have ub10 : i 2≤10 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤75 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have cut8 := H.gate ({0,1,2,3,7} : Finset Index) ({0,1,7} : Finset Index) (by decide)
          have g8 : 2*(o 0 + o 1 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 7)+55+3*0≤102 := by
            have hit : 0<(o 0 + o 1 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut8
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6232 d.ge) (Nat.mul_le_mul_left 9348 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 9348 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 6232 o2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7276 ub10) (Nat.mul_le_mul_left 1634 cap3)) (Nat.add_le_add (Nat.zero_le (i 3)) (Nat.mul_le_mul_left 893 pos4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1350 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 295 cap5)) (Nat.add_le_add (Nat.zero_le (i 5)) (Nat.mul_le_mul_left 6232 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9348 (Nat.zero_le (i 7))) (Nat.mul_le_mul_left 1881 g3)) (Nat.mul_le_mul_left 3116 g8))))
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

end CH.CompromiseEighteen.Low19.Overlap8
