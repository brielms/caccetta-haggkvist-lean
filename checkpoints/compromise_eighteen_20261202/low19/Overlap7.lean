import checkpoints.compromise_eighteen_20261202.low19.CellSpec

namespace CH.CompromiseEighteen.Low19.Overlap7
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def pop : Index → ℕ := ![7,10,11,5,8,11,1,1]
def price : Index → ℤ := ![189356,-37352,154083,-16770,-84245,-162737,-20,-20]
def weight : Index → Index → ℤ := ![![-10306,0,-10050,-16750,0,0,0,0],![0,0,0,3111,0,0,0,0],![0,0,-10050,-16750,0,-16750,0,0],![0,0,0,-16750,-16750,-16750,0,0],![-639,-4667,0,-341,-6371,-3780,0,0],![0,0,0,-5665,-7179,-5982,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0]]

theorem mass : 0<∑ j, price j*(pop j:ℤ) := by decide

theorem local0 (o i : Index → ℕ) (H : Profile pop 0 o i) :
    (189356:ℤ)+((-10306:ℤ)*(o 0:ℤ) + (-10050:ℤ)*(o 2:ℤ) + (-16750:ℤ)*(o 3:ℤ))≤(-10306:ℤ)*(i 0:ℤ) + (-639:ℤ)*(i 4:ℤ) := by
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
        have ub0 : o 0≤6 := by omega
        have ub2 : o 2≤11 := by omega
        have ub3 : o 3≤5 := by omega
        have ub8 : i 0≤6 := by omega
        have ub10 : i 2≤11 := by omega
        have ub11 : i 3≤5 := by omega
        have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
        have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*1≤69 := by
          have hit : 0<(o 0) := by omega
          norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
          omega
        have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
        have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*0≤72 := by
          have hit : 0<(o 3) := by omega
          norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
          omega
        have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 171767 d.ge) ub0) (Nat.add_le_add ub8 (Nat.mul_le_mul_left 171767 o1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 71267 ub2) (Nat.mul_le_mul_left 103060 (Nat.zero_le (i 2)))) (Nat.add_le_add ub10 (Nat.mul_le_mul_left 7 ub3)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 109450 (Nat.zero_le (i 3))) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 171767 o4.le) (Nat.mul_le_mul_left 171767 o5.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6390 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 171767 o6.le)) (Nat.add_le_add (Nat.mul_le_mul_left 171767 o7.le) (Nat.mul_le_mul_left 34353 g0))))) (Nat.mul_le_mul_left 2130 g3))
        push_cast at combined
        linarith only [combined]

theorem local1 (o i : Index → ℕ) (H : Profile pop 1 o i) :
    (-37352:ℤ)+((3111:ℤ)*(o 3:ℤ))≤(-4667:ℤ)*(i 4:ℤ) := by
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
          have ub12 : i 4≤8 := by omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.mul_le_mul_left 3111 z3.le) (Nat.mul_le_mul_left 4667 ub12))
          push_cast at combined
          linarith only [combined]
        ·
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*0≤72 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 4668 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 4668 (Nat.zero_le (i 5))))) (Nat.mul_le_mul_left 1556 g3))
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
          have ub12 : i 4≤8 := by omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.mul_le_mul_left 3111 z3.le) (Nat.mul_le_mul_left 4667 ub12))
          push_cast at combined
          linarith only [combined]
        ·
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*0≤72 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 4668 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 4668 (Nat.zero_le (i 5))))) (Nat.mul_le_mul_left 1556 g3))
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
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*0≤72 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 4668 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 4668 (Nat.zero_le (i 5))))) (Nat.mul_le_mul_left 1556 g3))
          push_cast at combined
          linarith only [combined]
      ·
        by_cases z3 : o 3=0
        ·
          have ub12 : i 4≤8 := by omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.mul_le_mul_left 3111 z3.le) (Nat.mul_le_mul_left 4667 ub12))
          push_cast at combined
          linarith only [combined]
        ·
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*0≤72 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 4668 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 4668 (Nat.zero_le (i 5))))) (Nat.mul_le_mul_left 1556 g3))
          push_cast at combined
          linarith only [combined]

theorem local2 (o i : Index → ℕ) (H : Profile pop 2 o i) :
    (154083:ℤ)+((-10050:ℤ)*(o 2:ℤ) + (-16750:ℤ)*(o 3:ℤ) + (-16750:ℤ)*(o 5:ℤ))≤(-10050:ℤ)*(i 0:ℤ) + (-10050:ℤ)*(i 2:ℤ) := by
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
        have cut5 := H.gate ({0,2,3,5} : Finset Index) ({0,2} : Finset Index) (by decide)
        have g5 : 2*(o 0 + o 2)+3*(i 0 + i 2 + i 3 + i 5)+55+3*1≤102 := by
          have hit : 0<(o 0 + o 2) := by omega
          norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut5
          omega
        have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16750 d.ge) (Nat.mul_le_mul_left 10050 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 16750 o1.le) (Nat.mul_le_mul_left 10050 (Nat.zero_le (i 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16750 o4.le) (Nat.mul_le_mul_left 10050 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 16750 o6.le) (Nat.mul_le_mul_left 16750 o7.le)))) (Nat.mul_le_mul_left 3350 g5))
        push_cast at combined
        linarith only [combined]
    ·
      by_cases z5 : o 5=0
      ·
        exfalso
        omega
      ·
        have ub8 : i 0≤7 := by omega
        have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
        have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*1≤81 := by
          have hit : 0<(o 2) := by omega
          norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
          omega
        have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16750 d.ge) (Nat.mul_le_mul_left 16750 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 10050 ub8) (Nat.mul_le_mul_left 16750 o1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10050 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 16750 o4.le)) (Nat.add_le_add (Nat.mul_le_mul_left 10050 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 16750 o6.le)))) (Nat.add_le_add (Nat.mul_le_mul_left 16750 o7.le) (Nat.mul_le_mul_left 3350 g2)))
        push_cast at combined
        linarith only [combined]

theorem local3 (o i : Index → ℕ) (H : Profile pop 3 o i) :
    (-16770:ℤ)+((-16750:ℤ)*(o 3:ℤ) + (-16750:ℤ)*(o 4:ℤ) + (-16750:ℤ)*(o 5:ℤ))≤(-16750:ℤ)*(i 0:ℤ) + (3111:ℤ)*(i 1:ℤ) + (-16750:ℤ)*(i 2:ℤ) + (-16750:ℤ)*(i 3:ℤ) + (-341:ℤ)*(i 4:ℤ) + (-5665:ℤ)*(i 5:ℤ) := by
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
        have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16750 d.ge) (Nat.mul_le_mul_left 16750 h)) (Nat.add_le_add (Nat.mul_le_mul_left 16750 o0.le) (Nat.mul_le_mul_left 16750 o1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19861 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 16750 o2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 16409 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 11085 (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16750 o6.le) (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 16750 o7.le) (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 7))))))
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
        have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16750 d.ge) (Nat.mul_le_mul_left 16750 h)) (Nat.add_le_add (Nat.mul_le_mul_left 16750 o0.le) (Nat.mul_le_mul_left 16750 o1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19861 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 16750 o2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 16409 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 11085 (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16750 o6.le) (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 16750 o7.le) (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 7))))))
        push_cast at combined
        linarith only [combined]

theorem local4 (o i : Index → ℕ) (H : Profile pop 4 o i) :
    (-84245:ℤ)+((-639:ℤ)*(o 0:ℤ) + (-4667:ℤ)*(o 1:ℤ) + (-341:ℤ)*(o 3:ℤ) + (-6371:ℤ)*(o 4:ℤ) + (-3780:ℤ)*(o 5:ℤ))≤(-16750:ℤ)*(i 3:ℤ) + (-6371:ℤ)*(i 4:ℤ) + (-7179:ℤ)*(i 5:ℤ) := by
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
              have ub5 : o 5≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤5 := by omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12742 d.ge) (Nat.mul_le_mul_left 12103 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 8075 z1.le) (Nat.mul_le_mul_left 12742 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12401 z3.le) (Nat.mul_le_mul_left 16750 ub11)) (Nat.add_le_add (Nat.mul_le_mul_left 6371 cap4) (Nat.mul_le_mul_left 7179 cap5)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1783 ub5) (Nat.mul_le_mul_left 12742 ub6)) (Nat.mul_le_mul_left 12742 ub7)))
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
              have ub5 : o 5≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14967 d.ge) (Nat.mul_le_mul_left 14328 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 10300 z1.le) (Nat.mul_le_mul_left 14967 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10379 cap3) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.zero_le (i 3)) (Nat.mul_le_mul_left 8596 z4.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 808 cap5)) (Nat.add_le_add (Nat.mul_le_mul_left 10379 ub5) (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14967 ub6) (Nat.mul_le_mul_left 14967 ub7)) (Nat.mul_le_mul_left 2124 g3))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              exfalso
              omega
            ·
              have pos3 : 1≤o 3 := by omega
              have ub3 : o 3≤5 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤5 := by omega
              have ub12 : i 4≤7 := by omega
              have ub13 : i 5≤11 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6371 d.ge) (Nat.mul_le_mul_left 5732 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1704 z1.le) (Nat.mul_le_mul_left 6371 z2.le))) (Nat.add_le_add (Nat.add_le_add ub3 (Nat.mul_le_mul_left 5137 pos3)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 10379 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub12 (Nat.mul_le_mul_left 2591 cap5)) (Nat.add_le_add (Nat.mul_le_mul_left 12162 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6371 ub6) (Nat.mul_le_mul_left 6371 ub7)) (Nat.mul_le_mul_left 5583 g3))))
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
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub12 : i 4≤7 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut12 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g12 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut12
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7473 d.ge) (Nat.mul_le_mul_left 6834 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2806 z1.le) (Nat.mul_le_mul_left 5541 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 2)) (Nat.mul_le_mul_left 11211 (Nat.zero_le (i 2)))) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 3439 z3.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 1102 z4.le)) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 831 ub12))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 5)) (Nat.mul_le_mul_left 9573 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 7473 ub6) (Nat.mul_le_mul_left 5541 (Nat.zero_le (i 6))))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7473 ub7) (Nat.mul_le_mul_left 3737 g2)) (Nat.mul_le_mul_left 1847 g12)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have ub2 : o 2≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤11 := by omega
              have ub11 : i 3≤5 := by omega
              have ub13 : i 5≤11 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12742 d.ge) (Nat.mul_le_mul_left 12103 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 8075 z1.le) (Nat.mul_le_mul_left 1576 ub2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 12401 z3.le) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6371 cap4) (Nat.mul_le_mul_left 8962 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 9571 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12742 ub6) (Nat.mul_le_mul_left 12742 ub7)) (Nat.mul_le_mul_left 5583 g2))))
              push_cast at combined
              linarith only [combined]
            ·
              have ub2 : o 2≤11 := by omega
              have ub3 : o 3≤5 := by omega
              have ub5 : o 5≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub9 : i 1≤10 := by omega
              have ub10 : i 2≤11 := by omega
              have ub11 : i 3≤5 := by omega
              have ub12 : i 4≤7 := by omega
              have ub13 : i 5≤11 := by omega
              have ub14 : i 6≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut12 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g12 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut12
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7365 d.ge) (Nat.mul_le_mul_left 6726 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2698 z1.le) (Nat.mul_le_mul_left 5377 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add ub9 ub2) (Nat.add_le_add (Nat.mul_le_mul_left 11047 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub3 (Nat.mul_le_mul_left 3439 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 328 ub11) (Nat.mul_le_mul_left 994 cap4))) (Nat.add_le_add (Nat.add_le_add ub12 ub5) (Nat.add_le_add (Nat.mul_le_mul_left 9245 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 2 ub13))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7365 ub6) (Nat.mul_le_mul_left 5377 (Nat.zero_le (i 6)))) (Nat.add_le_add ub14 (Nat.mul_le_mul_left 7365 ub7))) (Nat.add_le_add (Nat.mul_le_mul_left 3682 g2) (Nat.mul_le_mul_left 1792 g12))))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub2 : o 2≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut7 := H.gate ({2,3,4,5} : Finset Index) ({2,3} : Finset Index) (by decide)
              have g7 : 2*(o 2 + o 3)+3*(i 2 + i 3 + i 4 + i 5)+55+3*1≤105 := by
                have hit : 0<(o 2 + o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut7
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14159 d.ge) (Nat.mul_le_mul_left 13520 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 9492 z1.le) (Nat.mul_le_mul_left 9373 ub2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7179 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 9571 cap3)) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 7788 z4.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 10379 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 14159 ub6) (Nat.mul_le_mul_left 14159 ub7))) (Nat.add_le_add (Nat.mul_le_mul_left 269 g2) (Nat.mul_le_mul_left 2124 g7))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos3 : 1≤o 3 := by omega
              have ub3 : o 3≤5 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤5 := by omega
              have ub12 : i 4≤7 := by omega
              have ub13 : i 5≤11 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3780 d.ge) (Nat.mul_le_mul_left 3141 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 887 (Nat.zero_le (o 1))) (Nat.mul_le_mul_left 5670 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add ub3 (Nat.mul_le_mul_left 3948 pos3)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 2591 (Nat.zero_le (o 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4709 (Nat.zero_le (i 4))) ub12) (Nat.add_le_add (Nat.mul_le_mul_left 9571 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3780 ub6) (Nat.mul_le_mul_left 3780 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 1890 g2) (Nat.mul_le_mul_left 3693 g3)))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have ub2 : o 2≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤11 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6371 d.ge) (Nat.mul_le_mul_left 5732 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1704 z1.le) (Nat.mul_le_mul_left 641 ub2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8596 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 1783 cap3) (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 2591 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7788 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 6371 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6371 ub7) (Nat.mul_le_mul_left 2865 g2)) (Nat.mul_le_mul_left 2124 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub3 : o 3≤5 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤5 := by omega
              have ub12 : i 4≤7 := by omega
              have ub13 : i 5≤11 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3780 d.ge) (Nat.mul_le_mul_left 3141 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 887 (Nat.zero_le (o 1))) (Nat.mul_le_mul_left 5670 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add ub3 (Nat.mul_le_mul_left 3948 pos3)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 2591 pos4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4709 (Nat.zero_le (i 4))) ub12) (Nat.add_le_add (Nat.mul_le_mul_left 9571 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3780 ub6) (Nat.mul_le_mul_left 3780 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 1890 g2) (Nat.mul_le_mul_left 3693 g3)))))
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
              have ub1 : o 1≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤5 := by omega
              have cut12 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g12 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut12
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8835 d.ge) (Nat.mul_le_mul_left 8196 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 4168 ub1) (Nat.mul_le_mul_left 6372 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8835 z2.le) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 4247 z3.le) (Nat.zero_le (i 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10379 ub11) (Nat.mul_le_mul_left 2464 z4.le)) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 808 cap5))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 5)) (Nat.zero_le (i 5))) (Nat.add_le_add (Nat.mul_le_mul_left 8835 ub6) (Nat.mul_le_mul_left 6372 (Nat.zero_le (i 6))))))) (Nat.add_le_add (Nat.mul_le_mul_left 8835 ub7) (Nat.mul_le_mul_left 2124 g12)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have ub1 : o 1≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤5 := by omega
              have ub13 : i 5≤11 := by omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12742 d.ge) (Nat.mul_le_mul_left 12103 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 8075 ub1) (Nat.mul_le_mul_left 12742 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12401 z3.le) (Nat.mul_le_mul_left 16750 ub11)) (Nat.add_le_add (Nat.mul_le_mul_left 6371 cap4) (Nat.mul_le_mul_left 8962 z5.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7179 ub13) (Nat.mul_le_mul_left 12742 ub6)) (Nat.mul_le_mul_left 12742 ub7)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos5 : 1≤o 5 := by omega
              have ub1 : o 1≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤5 := by omega
              have cut12 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g12 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut12
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6371 d.ge) (Nat.mul_le_mul_left 5732 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1704 ub1) (Nat.mul_le_mul_left 7179 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6371 z2.le) (Nat.mul_le_mul_left 1244 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 9571 ub11) (Nat.mul_le_mul_left 808 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2195 pos5) (Nat.mul_le_mul_left 6371 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 7179 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 6371 ub7))) (Nat.mul_le_mul_left 2393 g12)))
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
              have ub3 : o 3≤5 := by omega
              have ub5 : o 5≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤5 := by omega
              have ub12 : i 4≤7 := by omega
              have ub13 : i 5≤11 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4667 d.ge) (Nat.mul_le_mul_left 4028 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 4667 z2.le) ub3)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6841 pos3) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 1704 (Nat.zero_le (o 4))) (Nat.mul_le_mul_left 10379 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub12 (Nat.mul_le_mul_left 887 ub5)) (Nat.add_le_add (Nat.mul_le_mul_left 9571 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4667 ub6) (Nat.mul_le_mul_left 4667 ub7)) (Nat.mul_le_mul_left 5583 g3))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos3 : 1≤o 3 := by omega
              have ub1 : o 1≤10 := by omega
              have ub3 : o 3≤5 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤5 := by omega
              have ub12 : i 4≤7 := by omega
              have ub13 : i 5≤11 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6371 d.ge) (Nat.mul_le_mul_left 5732 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1704 ub1) (Nat.mul_le_mul_left 6371 z2.le))) (Nat.add_le_add (Nat.add_le_add ub3 (Nat.mul_le_mul_left 5137 pos3)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 10379 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub12 (Nat.mul_le_mul_left 2591 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 9571 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6371 ub6) (Nat.mul_le_mul_left 6371 ub7)) (Nat.mul_le_mul_left 5583 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub3 : o 3≤5 := by omega
              have ub5 : o 5≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤5 := by omega
              have ub12 : i 4≤7 := by omega
              have ub13 : i 5≤11 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4667 d.ge) (Nat.mul_le_mul_left 4028 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 4667 z2.le) ub3)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6841 pos3) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 1704 pos4) (Nat.mul_le_mul_left 10379 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub12 (Nat.mul_le_mul_left 887 ub5)) (Nat.add_le_add (Nat.mul_le_mul_left 9571 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4667 ub6) (Nat.mul_le_mul_left 4667 ub7)) (Nat.mul_le_mul_left 5583 g3))))
              push_cast at combined
              linarith only [combined]
      ·
        by_cases z3 : o 3=0
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub1 : o 1≤10 := by omega
              have ub2 : o 2≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤11 := by omega
              have ub11 : i 3≤5 := by omega
              have ub12 : i 4≤7 := by omega
              have ub13 : i 5≤11 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11167 d.ge) (Nat.mul_le_mul_left 10528 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 6500 ub1) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 10826 z3.le) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4796 z4.le) (Nat.mul_le_mul_left 6371 ub12)) (Nat.add_le_add (Nat.mul_le_mul_left 7387 z5.le) (Nat.mul_le_mul_left 9571 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add ub13 (Nat.mul_le_mul_left 11167 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 11167 ub7) (Nat.mul_le_mul_left 5583 g2)))))
              push_cast at combined
              linarith only [combined]
            ·
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤5 := by omega
              have ub12 : i 4≤7 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut12 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g12 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut12
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 46670 d.ge) (Nat.mul_le_mul_left 40280 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 13305 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 70005 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 34390 z3.le) (Nat.mul_le_mul_left 84190 ub11)) (Nat.add_le_add (Nat.mul_le_mul_left 17040 (Nat.zero_le (o 4))) (Nat.mul_le_mul_left 50405 ub12)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11520 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 46670 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 13305 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 46670 ub7))) (Nat.add_le_add (Nat.mul_le_mul_left 23335 g2) (Nat.mul_le_mul_left 4435 g12))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub1 : o 1≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤5 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4786 d.ge) (Nat.mul_le_mul_left 4147 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 119 ub1) (Nat.mul_le_mul_left 7179 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4445 z3.le) (Nat.mul_le_mul_left 9571 ub11)) (Nat.add_le_add (Nat.mul_le_mul_left 6371 cap4) (Nat.mul_le_mul_left 7956 pos4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1006 z5.le) (Nat.mul_le_mul_left 4786 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 4786 ub7) (Nat.mul_le_mul_left 2393 g2))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos4 : 1≤o 4 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤5 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut12 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g12 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut12
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4667 d.ge) (Nat.mul_le_mul_left 4028 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1332 (Nat.zero_le (i 1))) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7002 (Nat.zero_le (i 2))) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 3439 z3.le) (Nat.mul_le_mul_left 3 (Nat.zero_le (i 3)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8419 ub11) (Nat.mul_le_mul_left 5040 cap4)) (Nat.add_le_add (Nat.mul_le_mul_left 6744 pos4) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 5)) (Nat.mul_le_mul_left 1155 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 4667 ub6) (Nat.mul_le_mul_left 1332 (Nat.zero_le (i 6))))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4667 ub7) (Nat.mul_le_mul_left 2334 g2)) (Nat.mul_le_mul_left 444 g12)))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have pos3 : 1≤o 3 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4667 d.ge) (Nat.mul_le_mul_left 4028 z0.le)) (Nat.add_le_add (Nat.zero_le (o 2)) (Nat.mul_le_mul_left 7002 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2174 pos3) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 1704 (Nat.zero_le (o 4))) (Nat.mul_le_mul_left 3379 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 887 z5.le) (Nat.mul_le_mul_left 9573 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 4667 ub6) (Nat.mul_le_mul_left 4667 ub7))) (Nat.add_le_add (Nat.mul_le_mul_left 2334 g2) (Nat.mul_le_mul_left 3250 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos1 : 1≤o 1 := by omega
              have pos3 : 1≤o 3 := by omega
              have ub3 : o 3≤5 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤5 := by omega
              have ub12 : i 4≤7 := by omega
              have ub13 : i 5≤11 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3780 d.ge) (Nat.mul_le_mul_left 3141 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 887 pos1) (Nat.mul_le_mul_left 5670 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add ub3 (Nat.mul_le_mul_left 3948 pos3)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 2591 (Nat.zero_le (o 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4709 (Nat.zero_le (i 4))) ub12) (Nat.add_le_add (Nat.mul_le_mul_left 9571 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3780 ub6) (Nat.mul_le_mul_left 3780 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 1890 g2) (Nat.mul_le_mul_left 3693 g3)))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4667 d.ge) (Nat.mul_le_mul_left 4028 z0.le)) (Nat.add_le_add (Nat.zero_le (o 2)) (Nat.mul_le_mul_left 7002 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2174 pos3) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 1704 pos4) (Nat.mul_le_mul_left 3379 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 887 z5.le) (Nat.mul_le_mul_left 9573 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 4667 ub6) (Nat.mul_le_mul_left 4667 ub7))) (Nat.add_le_add (Nat.mul_le_mul_left 2334 g2) (Nat.mul_le_mul_left 3250 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos1 : 1≤o 1 := by omega
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub3 : o 3≤5 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤5 := by omega
              have ub12 : i 4≤7 := by omega
              have ub13 : i 5≤11 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3780 d.ge) (Nat.mul_le_mul_left 3141 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 887 pos1) (Nat.mul_le_mul_left 5670 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add ub3 (Nat.mul_le_mul_left 3948 pos3)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 2591 pos4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4709 (Nat.zero_le (i 4))) ub12) (Nat.add_le_add (Nat.mul_le_mul_left 9571 (Nat.zero_le (i 5))) ub13)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3780 ub6) (Nat.mul_le_mul_left 3780 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 1890 g2) (Nat.mul_le_mul_left 3693 g3)))))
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
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub12 : i 4≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut12 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g12 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut12
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10112 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 14211 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 5445 z1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2541 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 10112 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 14211 (Nat.zero_le (i 2))) (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8078 z3.le) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 3741 z4.le) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3831 ub12) (Nat.mul_le_mul_left 4639 cap5)) (Nat.add_le_add (Nat.zero_le (o 5)) (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10112 ub6) (Nat.mul_le_mul_left 2541 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 10112 ub7) (Nat.mul_le_mul_left 4737 g0))) (Nat.mul_le_mul_left 847 g12)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              exfalso
              omega
            ·
              have pos4 : 1≤o 4 := by omega
              have ub0 : o 0≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤7 := by omega
              have ub10 : i 2≤11 := by omega
              have ub11 : i 3≤5 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11806 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7139 z1.le) (Nat.mul_le_mul_left 11806 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11465 z3.le) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 6371 cap4) (Nat.mul_le_mul_left 936 pos4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8026 cap5) (Nat.mul_le_mul_left 847 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 11806 ub6) (Nat.mul_le_mul_left 11806 ub7))))) (Nat.mul_le_mul_left 5583 g0))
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
              have ub7 : o 7≤1 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have cut6 := H.gate ({0,2,3,7} : Finset Index) ({0,7} : Finset Index) (by decide)
              have g6 : 2*(o 0 + o 7)+3*(i 0 + i 2 + i 3 + i 7)+55+3*0≤72 := by
                have hit : 0<(o 0 + o 7) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut6
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6370 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 8598 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 1703 z1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6370 z2.le) (Nat.mul_le_mul_left 8598 (Nat.zero_le (i 2)))) (Nat.add_le_add (Nat.mul_le_mul_left 1782 cap3) (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3))) (Nat.zero_le (o 4))) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 2590 cap5))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1783 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 6370 ub6)) (Nat.add_le_add (Nat.zero_le (o 7)) (Nat.mul_le_mul_left 639 ub7))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8598 (Nat.zero_le (i 7))) (Nat.mul_le_mul_left 2124 g3)) (Nat.mul_le_mul_left 2866 g6)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6371 d.ge) (Nat.mul_le_mul_left 8598 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 1704 z1.le) (Nat.mul_le_mul_left 6371 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8598 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 1244 cap3)) (Nat.add_le_add (Nat.mul_le_mul_left 271 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 808 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2591 z5.le) (Nat.mul_le_mul_left 6371 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 6371 ub7) (Nat.mul_le_mul_left 2866 g0))) (Nat.mul_le_mul_left 2393 g3)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos4 : 1≤o 4 := by omega
              have ub5 : o 5≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have cut6 := H.gate ({0,2,3,7} : Finset Index) ({0,7} : Finset Index) (by decide)
              have g6 : 2*(o 0 + o 7)+3*(i 0 + i 2 + i 3 + i 7)+55+3*0≤72 := by
                have hit : 0<(o 0 + o 7) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut6
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6370 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 8598 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 1703 z1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6370 z2.le) (Nat.mul_le_mul_left 8598 (Nat.zero_le (i 2)))) (Nat.add_le_add (Nat.mul_le_mul_left 1782 cap3) (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3))) pos4) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 808 cap5))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1782 ub5) (Nat.zero_le (i 5))) (Nat.add_le_add (Nat.mul_le_mul_left 6370 ub6) (Nat.zero_le (o 7)))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 639 ub7) (Nat.mul_le_mul_left 8598 (Nat.zero_le (i 7)))) (Nat.add_le_add (Nat.mul_le_mul_left 2124 g3) (Nat.mul_le_mul_left 2866 g6))))
              push_cast at combined
              linarith only [combined]
      ·
        by_cases z3 : o 3=0
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub0 : o 0≤7 := by omega
              have ub2 : o 2≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤7 := by omega
              have ub10 : i 2≤11 := by omega
              have ub11 : i 3≤5 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut5 := H.gate ({0,2,3,5} : Finset Index) ({0,2} : Finset Index) (by decide)
              have g5 : 2*(o 0 + o 2)+3*(i 0 + i 2 + i 3 + i 5)+55+3*0≤102 := by
                have hit : 0<(o 0 + o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut5
                omega
              have cut7 := H.gate ({2,3,4,5} : Finset Index) ({2,3} : Finset Index) (by decide)
              have g7 : 2*(o 2 + o 3)+3*(i 2 + i 3 + i 4 + i 5)+55+3*1≤105 := by
                have hit : 0<(o 2 + o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut7
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7558 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 10379 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 2 ub8))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2891 z1.le) (Nat.mul_le_mul_left 2772 ub2)) (Nat.add_le_add (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 2970 z3.le)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 1187 z4.le))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 3778 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7558 ub6) (Nat.mul_le_mul_left 7558 ub7))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3190 g0) (Nat.mul_le_mul_left 269 g5)) (Nat.mul_le_mul_left 2124 g7)))
              push_cast at combined
              linarith only [combined]
            ·
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub12 : i 4≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut12 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g12 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut12
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5195 d.ge) (Nat.mul_le_mul_left 6834 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 528 z1.le) (Nat.mul_le_mul_left 2124 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 2)) (Nat.mul_le_mul_left 14628 (Nat.zero_le (i 2)))) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 3439 z3.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 1176 (Nat.zero_le (o 4)))) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 4248 ub12))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 5)) (Nat.mul_le_mul_left 2739 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 5195 ub6) (Nat.mul_le_mul_left 2124 (Nat.zero_le (i 6))))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5195 ub7) (Nat.mul_le_mul_left 2278 g0)) (Nat.add_le_add (Nat.mul_le_mul_left 2598 g2) (Nat.mul_le_mul_left 708 g12))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub2 : o 2≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤11 := by omega
              have ub11 : i 3≤5 := by omega
              have ub13 : i 5≤11 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5903 d.ge) (Nat.mul_le_mul_left 7896 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 1236 z1.le) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 5562 z3.le) ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6371 cap4) (Nat.mul_le_mul_left 6839 pos4)) (Nat.add_le_add (Nat.mul_le_mul_left 2123 z5.le) (Nat.mul_le_mul_left 1675 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add ub13 (Nat.mul_le_mul_left 5903 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 5903 ub7) (Nat.mul_le_mul_left 2632 g0))))) (Nat.mul_le_mul_left 2951 g2))
              push_cast at combined
              linarith only [combined]
            ·
              have pos0 : 1≤o 0 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub0 : o 0≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut12 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g12 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut12
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4283 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 2737 pos0) (Nat.mul_le_mul_left 9571 (Nat.zero_le (i 0))))) (Nat.add_le_add (Nat.add_le_add ub8 (Nat.mul_le_mul_left 384 (Nat.zero_le (o 1)))) (Nat.add_le_add (Nat.mul_le_mul_left 756 (Nat.zero_le (i 1))) (Nat.zero_le (o 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15996 (Nat.zero_le (i 2))) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 3439 z3.le) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5616 cap4) (Nat.mul_le_mul_left 7704 pos4)) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.zero_le (o 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 4283 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 756 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 4283 ub7))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3190 g0) (Nat.mul_le_mul_left 2142 g2)) (Nat.mul_le_mul_left 252 g12))))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have pos3 : 1≤o 3 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have cut6 := H.gate ({0,2,3,7} : Finset Index) ({0,7} : Finset Index) (by decide)
              have g6 : 2*(o 0 + o 7)+3*(i 0 + i 2 + i 3 + i 7)+55+3*0≤72 := by
                have hit : 0<(o 0 + o 7) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut6
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3779 d.ge) (Nat.mul_le_mul_left 4710 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 888 (Nat.zero_le (o 1))) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10380 (Nat.zero_le (i 2))) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 809 pos3) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2592 (Nat.zero_le (o 4))) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.zero_le (o 5)) (Nat.mul_le_mul_left 4863 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3779 ub6) (Nat.mul_le_mul_left 639 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 4710 (Nat.zero_le (i 7))) (Nat.mul_le_mul_left 1890 g2))))) (Nat.add_le_add (Nat.mul_le_mul_left 2124 g3) (Nat.mul_le_mul_left 1570 g6)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos3 : 1≤o 3 := by omega
              have pos5 : 1≤o 5 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3779 d.ge) (Nat.mul_le_mul_left 4710 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 888 (Nat.zero_le (o 1))) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10380 (Nat.zero_le (i 2))) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 809 pos3) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2592 (Nat.zero_le (o 4))) (Nat.zero_le (i 4))) (Nat.add_le_add pos5 (Nat.mul_le_mul_left 4863 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3779 ub6) (Nat.mul_le_mul_left 3779 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 1570 g0) (Nat.mul_le_mul_left 1890 g2))))) (Nat.mul_le_mul_left 2124 g3))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have cut6 := H.gate ({0,2,3,7} : Finset Index) ({0,7} : Finset Index) (by decide)
              have g6 : 2*(o 0 + o 7)+3*(i 0 + i 2 + i 3 + i 7)+55+3*0≤72 := by
                have hit : 0<(o 0 + o 7) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut6
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3779 d.ge) (Nat.mul_le_mul_left 4710 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 888 (Nat.zero_le (o 1))) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10380 (Nat.zero_le (i 2))) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 809 pos3) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2592 pos4) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.zero_le (o 5)) (Nat.mul_le_mul_left 4863 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3779 ub6) (Nat.mul_le_mul_left 639 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 4710 (Nat.zero_le (i 7))) (Nat.mul_le_mul_left 1890 g2))))) (Nat.add_le_add (Nat.mul_le_mul_left 2124 g3) (Nat.mul_le_mul_left 1570 g6)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have pos5 : 1≤o 5 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3779 d.ge) (Nat.mul_le_mul_left 4710 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 888 (Nat.zero_le (o 1))) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10380 (Nat.zero_le (i 2))) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 809 pos3) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2592 pos4) (Nat.zero_le (i 4))) (Nat.add_le_add pos5 (Nat.mul_le_mul_left 4863 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3779 ub6) (Nat.mul_le_mul_left 3779 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 1570 g0) (Nat.mul_le_mul_left 1890 g2))))) (Nat.mul_le_mul_left 2124 g3))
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
              have ub0 : o 0≤7 := by omega
              have ub1 : o 1≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤7 := by omega
              have ub10 : i 2≤11 := by omega
              have ub11 : i 3≤5 := by omega
              have ub12 : i 4≤7 := by omega
              have ub13 : i 5≤11 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 118057 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 167500 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 71387 ub1) (Nat.mul_le_mul_left 118057 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 167500 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 114647 z3.le) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 54347 z4.le) (Nat.mul_le_mul_left 63710 ub12))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80257 z5.le) (Nat.mul_le_mul_left 71790 ub13)) (Nat.add_le_add (Nat.mul_le_mul_left 118057 ub6) (Nat.mul_le_mul_left 118057 ub7))))) (Nat.mul_le_mul_left 55833 g0))
              push_cast at combined
              linarith only [combined]
            ·
              have pos5 : 1≤o 5 := by omega
              have ub1 : o 1≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut12 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g12 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut12
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7558 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 10380 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 2891 ub1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6372 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 7558 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 10380 (Nat.zero_le (i 2))) (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2970 z3.le) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 1187 z4.le) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 808 cap5) (Nat.zero_le (o 5))) (Nat.add_le_add (Nat.mul_le_mul_left 1277 pos5) (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7558 ub6) (Nat.mul_le_mul_left 6372 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 7558 ub7) (Nat.mul_le_mul_left 3460 g0))) (Nat.mul_le_mul_left 2124 g12)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub0 : o 0≤7 := by omega
              have ub1 : o 1≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤7 := by omega
              have ub10 : i 2≤11 := by omega
              have ub11 : i 3≤5 := by omega
              have ub13 : i 5≤11 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11806 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7139 ub1) (Nat.mul_le_mul_left 11806 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11465 z3.le) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 6371 cap4) (Nat.mul_le_mul_left 936 pos4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8026 z5.le) (Nat.mul_le_mul_left 7179 ub13)) (Nat.add_le_add (Nat.mul_le_mul_left 11806 ub6) (Nat.mul_le_mul_left 11806 ub7))))) (Nat.mul_le_mul_left 5583 g0))
              push_cast at combined
              linarith only [combined]
            ·
              have pos0 : 1≤o 0 := by omega
              have pos5 : 1≤o 5 := by omega
              have ub1 : o 1≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut12 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g12 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut12
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6371 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 1187 pos0) (Nat.mul_le_mul_left 10380 (Nat.zero_le (i 0))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1704 ub1) (Nat.mul_le_mul_left 6372 (Nat.zero_le (i 1)))) (Nat.add_le_add (Nat.mul_le_mul_left 6371 z2.le) (Nat.mul_le_mul_left 10380 (Nat.zero_le (i 2)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 1783 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3))) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 808 cap5) (Nat.zero_le (o 5))) (Nat.add_le_add (Nat.mul_le_mul_left 2464 pos5) (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6371 ub6) (Nat.mul_le_mul_left 6372 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 6371 ub7) (Nat.mul_le_mul_left 3460 g0))) (Nat.mul_le_mul_left 2124 g12)))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub1 : o 1≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6263 d.ge) (Nat.mul_le_mul_left 8436 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 1596 ub1) (Nat.mul_le_mul_left 6263 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8436 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 1136 cap3)) (Nat.add_le_add (Nat.zero_le (i 3)) (Nat.mul_le_mul_left 108 (Nat.zero_le (o 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 808 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 2483 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 6263 ub6) (Nat.mul_le_mul_left 6263 ub7))) (Nat.add_le_add (Nat.mul_le_mul_left 2812 g0) (Nat.mul_le_mul_left 2393 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos3 : 1≤o 3 := by omega
              have ub3 : o 3≤5 := by omega
              have ub5 : o 5≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤5 := by omega
              have ub12 : i 4≤7 := by omega
              have ub13 : i 5≤11 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4667 d.ge) (Nat.mul_le_mul_left 6042 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 4667 z2.le) (Nat.mul_le_mul_left 6042 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add ub3 (Nat.mul_le_mul_left 2813 pos3)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 1704 (Nat.zero_le (o 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4337 (Nat.zero_le (i 4))) ub12) (Nat.add_le_add (Nat.mul_le_mul_left 887 ub5) (Nat.mul_le_mul_left 3529 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add ub13 (Nat.mul_le_mul_left 4667 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 4667 ub7) (Nat.mul_le_mul_left 2014 g0))))) (Nat.mul_le_mul_left 3569 g3))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub1 : o 1≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6263 d.ge) (Nat.mul_le_mul_left 8436 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 1596 ub1) (Nat.mul_le_mul_left 6263 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8436 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 1136 cap3)) (Nat.add_le_add (Nat.zero_le (i 3)) (Nat.mul_le_mul_left 108 pos4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 808 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 2483 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 6263 ub6) (Nat.mul_le_mul_left 6263 ub7))) (Nat.add_le_add (Nat.mul_le_mul_left 2812 g0) (Nat.mul_le_mul_left 2393 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub3 : o 3≤5 := by omega
              have ub5 : o 5≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤5 := by omega
              have ub12 : i 4≤7 := by omega
              have ub13 : i 5≤11 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4667 d.ge) (Nat.mul_le_mul_left 6042 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 4667 z2.le) (Nat.mul_le_mul_left 6042 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add ub3 (Nat.mul_le_mul_left 2813 pos3)) (Nat.add_le_add ub11 (Nat.mul_le_mul_left 1704 pos4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4337 (Nat.zero_le (i 4))) ub12) (Nat.add_le_add (Nat.mul_le_mul_left 887 ub5) (Nat.mul_le_mul_left 3529 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add ub13 (Nat.mul_le_mul_left 4667 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 4667 ub7) (Nat.mul_le_mul_left 2014 g0))))) (Nat.mul_le_mul_left 3569 g3))
              push_cast at combined
              linarith only [combined]
      ·
        by_cases z3 : o 3=0
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have pos0 : 1≤o 0 := by omega
              have ub0 : o 0≤7 := by omega
              have ub1 : o 1≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤7 := by omega
              have ub10 : i 2≤11 := by omega
              have ub11 : i 3≤5 := by omega
              have ub12 : i 4≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4786 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 2234 pos0) (Nat.mul_le_mul_left 9571 (Nat.zero_le (i 0))))) (Nat.add_le_add (Nat.add_le_add ub8 (Nat.mul_le_mul_left 119 ub1)) (Nat.add_le_add (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4445 z3.le) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 1585 (Nat.zero_le (o 4))) (Nat.mul_le_mul_left 6371 ub12))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1006 z5.le) (Nat.mul_le_mul_left 4786 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 4786 ub7) (Nat.mul_le_mul_left 3190 g0))))) (Nat.mul_le_mul_left 2393 g2))
              push_cast at combined
              linarith only [combined]
            ·
              have pos0 : 1≤o 0 := by omega
              have pos1 : 1≤o 1 := by omega
              have ub0 : o 0≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤7 := by omega
              have ub12 : i 4≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut12 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g12 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut12
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4283 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 2737 pos0) (Nat.mul_le_mul_left 9571 (Nat.zero_le (i 0))))) (Nat.add_le_add (Nat.add_le_add ub8 (Nat.mul_le_mul_left 384 pos1)) (Nat.add_le_add (Nat.mul_le_mul_left 756 (Nat.zero_le (i 1))) (Nat.zero_le (o 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15996 (Nat.zero_le (i 2))) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 3439 z3.le) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2088 (Nat.zero_le (o 4))) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.mul_le_mul_left 5616 ub12) (Nat.zero_le (o 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 4283 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 756 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 4283 ub7))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3190 g0) (Nat.mul_le_mul_left 2142 g2)) (Nat.mul_le_mul_left 252 g12))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos0 : 1≤o 0 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub0 : o 0≤7 := by omega
              have ub1 : o 1≤10 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤7 := by omega
              have ub10 : i 2≤11 := by omega
              have ub11 : i 3≤5 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4786 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 2234 pos0) (Nat.mul_le_mul_left 9571 (Nat.zero_le (i 0))))) (Nat.add_le_add (Nat.add_le_add ub8 (Nat.mul_le_mul_left 119 ub1)) (Nat.add_le_add (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4445 z3.le) ub11) (Nat.add_le_add (Nat.mul_le_mul_left 6371 cap4) (Nat.mul_le_mul_left 7956 pos4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1006 z5.le) (Nat.mul_le_mul_left 4786 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 4786 ub7) (Nat.mul_le_mul_left 3190 g0))))) (Nat.mul_le_mul_left 2393 g2))
              push_cast at combined
              linarith only [combined]
            ·
              have pos0 : 1≤o 0 := by omega
              have pos1 : 1≤o 1 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub0 : o 0≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut12 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g12 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut12
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4283 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 2737 pos0) (Nat.mul_le_mul_left 9571 (Nat.zero_le (i 0))))) (Nat.add_le_add (Nat.add_le_add ub8 (Nat.mul_le_mul_left 384 pos1)) (Nat.add_le_add (Nat.mul_le_mul_left 756 (Nat.zero_le (i 1))) (Nat.zero_le (o 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15996 (Nat.zero_le (i 2))) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 3439 z3.le) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5616 cap4) (Nat.mul_le_mul_left 7704 pos4)) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.zero_le (o 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 4283 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 756 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 4283 ub7))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3190 g0) (Nat.mul_le_mul_left 2142 g2)) (Nat.mul_le_mul_left 252 g12))))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have pos1 : 1≤o 1 := by omega
              have pos3 : 1≤o 3 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3779 d.ge) (Nat.mul_le_mul_left 4710 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 888 pos1) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10380 (Nat.zero_le (i 2))) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 809 pos3) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2592 (Nat.zero_le (o 4))) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.zero_le (o 5)) (Nat.mul_le_mul_left 4863 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3779 ub6) (Nat.mul_le_mul_left 3779 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 1570 g0) (Nat.mul_le_mul_left 1890 g2))))) (Nat.mul_le_mul_left 2124 g3))
              push_cast at combined
              linarith only [combined]
            ·
              have pos1 : 1≤o 1 := by omega
              have pos3 : 1≤o 3 := by omega
              have pos5 : 1≤o 5 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3779 d.ge) (Nat.mul_le_mul_left 4710 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 888 pos1) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10380 (Nat.zero_le (i 2))) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 809 pos3) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2592 (Nat.zero_le (o 4))) (Nat.zero_le (i 4))) (Nat.add_le_add pos5 (Nat.mul_le_mul_left 4863 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3779 ub6) (Nat.mul_le_mul_left 3779 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 1570 g0) (Nat.mul_le_mul_left 1890 g2))))) (Nat.mul_le_mul_left 2124 g3))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos1 : 1≤o 1 := by omega
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤69 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3779 d.ge) (Nat.mul_le_mul_left 4710 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 888 pos1) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10380 (Nat.zero_le (i 2))) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 809 pos3) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2592 pos4) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.zero_le (o 5)) (Nat.mul_le_mul_left 4863 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3779 ub6) (Nat.mul_le_mul_left 3779 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 1570 g0) (Nat.mul_le_mul_left 1890 g2))))) (Nat.mul_le_mul_left 2124 g3))
              push_cast at combined
              linarith only [combined]
            ·
              have pos1 : 1≤o 1 := by omega
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have pos5 : 1≤o 5 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤81 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have cut6 := H.gate ({0,2,3,7} : Finset Index) ({0,7} : Finset Index) (by decide)
              have g6 : 2*(o 0 + o 7)+3*(i 0 + i 2 + i 3 + i 7)+55+3*0≤72 := by
                have hit : 0<(o 0 + o 7) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut6
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3779 d.ge) (Nat.mul_le_mul_left 4710 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 888 pos1) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10380 (Nat.zero_le (i 2))) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 809 pos3) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2592 pos4) (Nat.zero_le (i 4))) (Nat.add_le_add pos5 (Nat.mul_le_mul_left 4863 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3779 ub6) (Nat.mul_le_mul_left 639 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 4710 (Nat.zero_le (i 7))) (Nat.mul_le_mul_left 1890 g2))))) (Nat.add_le_add (Nat.mul_le_mul_left 2124 g3) (Nat.mul_le_mul_left 1570 g6)))
              push_cast at combined
              linarith only [combined]

theorem local5 (o i : Index → ℕ) (H : Profile pop 5 o i) :
    (-162737:ℤ)+((-5665:ℤ)*(o 3:ℤ) + (-7179:ℤ)*(o 4:ℤ) + (-5982:ℤ)*(o 5:ℤ))≤(-16750:ℤ)*(i 2:ℤ) + (-16750:ℤ)*(i 3:ℤ) + (-3780:ℤ)*(i 4:ℤ) + (-5982:ℤ)*(i 5:ℤ) := by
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
          have ub4 : o 4≤8 := by omega
          have ub6 : o 6≤1 := by omega
          have ub10 : i 2≤11 := by omega
          have ub11 : i 3≤5 := by omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11964 d.ge) (Nat.mul_le_mul_left 11964 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 11964 z1.le) (Nat.mul_le_mul_left 11964 o2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16750 ub10) (Nat.mul_le_mul_left 6299 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 16750 ub11) (Nat.mul_le_mul_left 3780 cap4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1005 ub4) (Nat.mul_le_mul_left 5982 cap5)) (Nat.add_le_add (Nat.mul_le_mul_left 11964 ub6) (Nat.mul_le_mul_left 11964 o7.le))))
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
          have ub2 : o 2≤11 := by omega
          have ub3 : o 3≤5 := by omega
          have ub5 : o 5≤10 := by omega
          have ub6 : o 6≤1 := by omega
          have ub10 : i 2≤11 := by omega
          have ub11 : i 3≤5 := by omega
          have ub12 : i 4≤8 := by omega
          have ub13 : i 5≤10 := by omega
          have cut7 := H.gate ({2,3,4,5} : Finset Index) ({2,3} : Finset Index) (by decide)
          have g7 : 2*(o 2 + o 3)+3*(i 2 + i 3 + i 4 + i 5)+55+3*1≤105 := by
            have hit : 0<(o 2 + o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut7
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7179 d.ge) (Nat.mul_le_mul_left 7179 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7179 z1.le) (Nat.mul_le_mul_left 3988 (Nat.zero_le (o 2))))) (Nat.add_le_add (Nat.add_le_add ub2 ub10) (Nat.add_le_add ub3 (Nat.mul_le_mul_left 9653 pos3)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub11 (Nat.mul_le_mul_left 12970 (Nat.zero_le (i 4)))) (Nat.add_le_add ub12 (Nat.mul_le_mul_left 1197 ub5))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10768 (Nat.zero_le (i 5))) ub13) (Nat.add_le_add (Nat.mul_le_mul_left 7179 ub6) (Nat.mul_le_mul_left 7179 o7.le))))) (Nat.mul_le_mul_left 5583 g7))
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
          have ub6 : o 6≤1 := by omega
          have ub12 : i 4≤8 := by omega
          have cut8 := H.gate ({0,1,2,3,7} : Finset Index) ({0,1,7} : Finset Index) (by decide)
          have g8 : 2*(o 0 + o 1 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 7)+55+3*0≤102 := by
            have hit : 0<(o 0 + o 1 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut8
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9572 d.ge) (Nat.mul_le_mul_left 2392 h)) (Nat.add_le_add (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9572 o2.le) (Nat.mul_le_mul_left 3907 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2393 z4.le) (Nat.mul_le_mul_left 1388 ub12)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3590 cap5) (Nat.mul_le_mul_left 9572 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 2392 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 7))))) (Nat.mul_le_mul_left 4786 g8)))
          push_cast at combined
          linarith only [combined]
      ·
        by_cases z5 : o 5=0
        ·
          have ub0 : o 0≤7 := by omega
          have ub1 : o 1≤10 := by omega
          have ub6 : o 6≤1 := by omega
          have ub7 : o 7≤1 := by omega
          have ub8 : i 0≤7 := by omega
          have ub9 : i 1≤10 := by omega
          have ub10 : i 2≤11 := by omega
          have ub11 : i 3≤5 := by omega
          have ub15 : i 7≤1 := by omega
          have cut8 := H.gate ({0,1,2,3,7} : Finset Index) ({0,1,7} : Finset Index) (by decide)
          have g8 : 2*(o 0 + o 1 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 7)+55+3*0≤102 := by
            have hit : 0<(o 0 + o 1 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut8
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7179 d.ge) (Nat.mul_le_mul_left 5982 h)) (Nat.add_le_add ub0 (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 0))))) (Nat.add_le_add (Nat.add_le_add ub8 ub1) (Nat.add_le_add (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 1))) ub9))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7179 o2.le) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 1514 z3.le) ub11)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2202 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 1197 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7179 ub6) (Nat.mul_le_mul_left 5982 (Nat.zero_le (i 6))))))) (Nat.add_le_add (Nat.add_le_add ub7 (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 7)))) (Nat.add_le_add ub15 (Nat.mul_le_mul_left 3589 g8))))
          push_cast at combined
          linarith only [combined]
        ·
          have ub4 : o 4≤8 := by omega
          have ub6 : o 6≤1 := by omega
          have cut8 := H.gate ({0,1,2,3,7} : Finset Index) ({0,1,7} : Finset Index) (by decide)
          have g8 : 2*(o 0 + o 1 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 7)+55+3*0≤102 := by
            have hit : 0<(o 0 + o 1 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut8
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9572 d.ge) (Nat.mul_le_mul_left 2392 h)) (Nat.add_le_add (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9572 o2.le) (Nat.mul_le_mul_left 3907 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1388 cap4) (Nat.mul_le_mul_left 1005 ub4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3590 cap5) (Nat.mul_le_mul_left 9572 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 2392 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 16750 (Nat.zero_le (i 7))))) (Nat.mul_le_mul_left 4786 g8)))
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
          have ub10 : i 2≤11 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have cut13 := H.gate ({0,1,2,3,6,7} : Finset Index) ({0,1,6,7} : Finset Index) (by decide)
          have g13 : 2*(o 0 + o 1 + o 6 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 6 + i 7)+55+3*0≤105 := by
            have hit : 0<(o 0 + o 1 + o 6 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut13
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8462 d.ge) (Nat.mul_le_mul_left 12693 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 12693 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 8462 o2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4057 ub10) (Nat.mul_le_mul_left 277 cap3)) (Nat.add_le_add (Nat.mul_le_mul_left 1283 z4.le) (Nat.mul_le_mul_left 2480 cap5)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 278 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 12693 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 12693 (Nat.zero_le (i 7))) (Nat.mul_le_mul_left 1260 g3))) (Nat.mul_le_mul_left 4231 g13)))
          push_cast at combined
          linarith only [combined]
      ·
        by_cases z5 : o 5=0
        ·
          have ub0 : o 0≤7 := by omega
          have ub1 : o 1≤10 := by omega
          have ub6 : o 6≤1 := by omega
          have ub7 : o 7≤1 := by omega
          have ub8 : i 0≤7 := by omega
          have ub9 : i 1≤10 := by omega
          have ub10 : i 2≤11 := by omega
          have ub11 : i 3≤5 := by omega
          have ub14 : i 6≤1 := by omega
          have ub15 : i 7≤1 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have cut13 := H.gate ({0,1,2,3,6,7} : Finset Index) ({0,1,6,7} : Finset Index) (by decide)
          have g13 : 2*(o 0 + o 1 + o 6 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 6 + i 7)+55+3*0≤105 := by
            have hit : 0<(o 0 + o 1 + o 6 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut13
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9653 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 14480 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 2 ub8))) (Nat.add_le_add (Nat.add_le_add ub1 (Nat.mul_le_mul_left 14480 (Nat.zero_le (i 1)))) (Nat.add_le_add (Nat.mul_le_mul_left 2 ub9) (Nat.mul_le_mul_left 9653 o2.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2272 ub10) (Nat.mul_le_mul_left 3712 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 2 ub11) (Nat.mul_le_mul_left 2474 cap4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4676 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 3671 z5.le)) (Nat.add_le_add ub6 (Nat.mul_le_mul_left 14480 (Nat.zero_le (i 6))))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 ub14) ub7) (Nat.add_le_add (Nat.mul_le_mul_left 14480 (Nat.zero_le (i 7))) (Nat.mul_le_mul_left 2 ub15))) (Nat.add_le_add (Nat.mul_le_mul_left 1994 g3) (Nat.mul_le_mul_left 4826 g13))))
          push_cast at combined
          linarith only [combined]
        ·
          have pos3 : 1≤o 3 := by omega
          have ub5 : o 5≤10 := by omega
          have ub6 : o 6≤1 := by omega
          have ub10 : i 2≤11 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤72 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have cut8 := H.gate ({0,1,2,3,7} : Finset Index) ({0,1,7} : Finset Index) (by decide)
          have g8 : 2*(o 0 + o 1 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 7)+55+3*0≤102 := by
            have hit : 0<(o 0 + o 1 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut8
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7179 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 10770 (Nat.zero_le (i 0))) (Nat.zero_le (o 1)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10770 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 7179 o2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 5982 ub10)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2474 pos3) (Nat.mul_le_mul_left 2 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 2202 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 1197 ub5))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7179 ub6) (Nat.zero_le (o 7))) (Nat.add_le_add (Nat.mul_le_mul_left 10770 (Nat.zero_le (i 7))) (Nat.mul_le_mul_left 1994 g3))))) (Nat.mul_le_mul_left 3590 g8))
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

end CH.CompromiseEighteen.Low19.Overlap7
