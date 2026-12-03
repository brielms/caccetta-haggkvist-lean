import checkpoints.compromise_eighteen_20261202.low19.CellSpec

namespace CH.CompromiseEighteen.Low19.Overlap11
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def pop : Index → ℕ := ![11,6,7,9,12,7,1,1]
def price : Index → ℤ := ![-13120,-79086,648027,287089,-314473,-375504,-20,-20]
def weight : Index → Index → ℤ := ![![0,0,0,0,0,0,0,0],![-2183,-1092,0,3119,0,0,0,0],![0,0,-24609,-41016,0,-41016,0,0],![0,0,0,-20508,-41016,-41016,0,0],![0,-7953,0,141,-14648,-7812,0,0],![0,-3275,0,0,-17838,-16677,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0]]

theorem mass : 0<∑ j, price j*(pop j:ℤ) := by decide

theorem local0 (o i : Index → ℕ) (H : Profile pop 0 o i) :
    (-13120:ℤ)+((0:ℤ))≤(-2183:ℤ)*(i 1:ℤ) := by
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
      by_cases z3 : o 3=0
      ·
        exfalso
        omega
      ·
        have ub9 : i 1≤6 := by omega
        have combined := Int.ofNat_le.mpr (Nat.mul_le_mul_left 2183 ub9)
        push_cast at combined
        linarith only [combined]
    ·
      by_cases z3 : o 3=0
      ·
        exfalso
        omega
      ·
        have ub9 : i 1≤6 := by omega
        have combined := Int.ofNat_le.mpr (Nat.mul_le_mul_left 2183 ub9)
        push_cast at combined
        linarith only [combined]

theorem local1 (o i : Index → ℕ) (H : Profile pop 1 o i) :
    (-79086:ℤ)+((-2183:ℤ)*(o 0:ℤ) + (-1092:ℤ)*(o 1:ℤ) + (3119:ℤ)*(o 3:ℤ))≤(-1092:ℤ)*(i 1:ℤ) + (-7953:ℤ)*(i 4:ℤ) + (-3275:ℤ)*(i 5:ℤ) := by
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
          have ub2 : o 2≤7 := by omega
          have ub3 : o 3≤9 := by omega
          have ub7 : o 7≤1 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*0≤84 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2184 d.ge) z0.le) (Nat.add_le_add (Nat.mul_le_mul_left 1092 cap1) (Nat.mul_le_mul_left 2184 ub2))) (Nat.add_le_add (Nat.add_le_add ub3 (Nat.mul_le_mul_left 7953 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 2184 o4.le) (Nat.mul_le_mul_left 2184 o5.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4678 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 2184 o6.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2184 ub7) (Nat.mul_le_mul_left 2651 g3))))
          push_cast at combined
          linarith only [combined]
  ·
    by_cases z1 : o 1=0
    ·
      by_cases z2 : o 2=0
      ·
        by_cases z3 : o 3=0
        ·
          exfalso
          omega
        ·
          have ub7 : o 7≤1 := by omega
          have ub9 : i 1≤5 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*0≤84 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2183 d.ge) (Nat.mul_le_mul_left 1091 z1.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1092 ub9) (Nat.mul_le_mul_left 2183 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7953 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 2183 o4.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2183 o5.le) (Nat.mul_le_mul_left 4678 (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2183 o6.le) (Nat.mul_le_mul_left 2183 ub7)) (Nat.mul_le_mul_left 2651 g3)))
          push_cast at combined
          linarith only [combined]
      ·
        by_cases z3 : o 3=0
        ·
          have ub7 : o 7≤1 := by omega
          have ub9 : i 1≤5 := by omega
          have ub12 : i 4≤12 := by omega
          have cut7 := H.gate ({2,3,4,5} : Finset Index) ({2,3} : Finset Index) (by decide)
          have g7 : 2*(o 2 + o 3)+3*(i 2 + i 3 + i 4 + i 5)+55+3*0≤105 := by
            have hit : 0<(o 2 + o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut7
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2183 d.ge) (Nat.mul_le_mul_left 1091 z1.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1092 ub9) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3276 (Nat.zero_le (i 2))) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 3119 z3.le) (Nat.mul_le_mul_left 3276 (Nat.zero_le (i 3)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2183 o4.le) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.mul_le_mul_left 4678 ub12) (Nat.mul_le_mul_left 2183 o5.le))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 5)) (Nat.mul_le_mul_left 2183 o6.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2183 ub7) (Nat.mul_le_mul_left 1092 g7)))))
          push_cast at combined
          linarith only [combined]
        ·
          have ub2 : o 2≤7 := by omega
          have ub7 : o 7≤1 := by omega
          have ub9 : i 1≤5 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*0≤84 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2183 d.ge) (Nat.mul_le_mul_left 1091 z1.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1092 ub9) (Nat.mul_le_mul_left 2183 ub2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7953 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 2183 o4.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2183 o5.le) (Nat.mul_le_mul_left 4678 (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2183 o6.le) (Nat.mul_le_mul_left 2183 ub7)) (Nat.mul_le_mul_left 2651 g3)))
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
          have pos1 : 1≤o 1 := by omega
          have ub7 : o 7≤1 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*0≤84 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2183 d.ge) (Nat.mul_le_mul_left 1092 cap1)) (Nat.add_le_add pos1 (Nat.mul_le_mul_left 2183 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7953 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 2183 o4.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2183 o5.le) (Nat.mul_le_mul_left 4678 (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2183 o6.le) (Nat.mul_le_mul_left 2183 ub7)) (Nat.mul_le_mul_left 2651 g3)))
          push_cast at combined
          linarith only [combined]
      ·
        by_cases z3 : o 3=0
        ·
          have pos1 : 1≤o 1 := by omega
          have ub7 : o 7≤1 := by omega
          have ub12 : i 4≤12 := by omega
          have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
          have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
            have hit : 0<(o 2) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2183 d.ge) (Nat.mul_le_mul_left 1092 cap1)) (Nat.add_le_add pos1 (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3276 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 5302 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 3276 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 2183 o4.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7953 ub12) (Nat.mul_le_mul_left 2183 o5.le)) (Nat.add_le_add (Nat.zero_le (i 5)) (Nat.mul_le_mul_left 2183 o6.le))) (Nat.add_le_add (Nat.mul_le_mul_left 2183 ub7) (Nat.mul_le_mul_left 1092 g2))))
          push_cast at combined
          linarith only [combined]
        ·
          have pos1 : 1≤o 1 := by omega
          have ub2 : o 2≤7 := by omega
          have ub7 : o 7≤1 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*0≤84 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2183 d.ge) (Nat.mul_le_mul_left 1092 cap1)) (Nat.add_le_add pos1 (Nat.mul_le_mul_left 2183 ub2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7953 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 2183 o4.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2183 o5.le) (Nat.mul_le_mul_left 4678 (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2183 o6.le) (Nat.mul_le_mul_left 2183 ub7)) (Nat.mul_le_mul_left 2651 g3)))
          push_cast at combined
          linarith only [combined]

theorem local2 (o i : Index → ℕ) (H : Profile pop 2 o i) :
    (648027:ℤ)+((-24609:ℤ)*(o 2:ℤ) + (-41016:ℤ)*(o 3:ℤ) + (-41016:ℤ)*(o 5:ℤ))≤(-24609:ℤ)*(i 2:ℤ) := by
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
        have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*1≤69 := by
          have hit : 0<(o 2) := by omega
          norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
          omega
        have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41016 d.ge) (Nat.mul_le_mul_left 41016 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 41016 o1.le) (Nat.zero_le (o 2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 24612 (Nat.zero_le (i 3)))) (Nat.add_le_add (Nat.mul_le_mul_left 41016 o4.le) (Nat.mul_le_mul_left 24612 (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41016 o6.le) (Nat.mul_le_mul_left 41016 o7.le)) (Nat.mul_le_mul_left 8204 g2)))
        push_cast at combined
        linarith only [combined]

theorem local3 (o i : Index → ℕ) (H : Profile pop 3 o i) :
    (287089:ℤ)+((-20508:ℤ)*(o 3:ℤ) + (-41016:ℤ)*(o 4:ℤ) + (-41016:ℤ)*(o 5:ℤ))≤(3119:ℤ)*(i 1:ℤ) + (-41016:ℤ)*(i 2:ℤ) + (-20508:ℤ)*(i 3:ℤ) + (141:ℤ)*(i 4:ℤ) := by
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
        have ub10 : i 2≤7 := by omega
        have ub11 : i 3≤8 := by omega
        have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41016 d.ge) (Nat.mul_le_mul_left 41016 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 41016 o1.le) (Nat.mul_le_mul_left 3119 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41016 o2.le) (Nat.mul_le_mul_left 41016 ub10)) (Nat.add_le_add (Nat.mul_le_mul_left 20508 z3.le) (Nat.mul_le_mul_left 20508 ub11)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 141 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 41016 o6.le)) (Nat.mul_le_mul_left 41016 o7.le)))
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
        have ub10 : i 2≤7 := by omega
        have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41016 d.ge) (Nat.mul_le_mul_left 41016 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 41016 o1.le) (Nat.mul_le_mul_left 3119 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41016 o2.le) (Nat.mul_le_mul_left 41016 ub10)) (Nat.add_le_add (Nat.mul_le_mul_left 20508 cap3) (Nat.mul_le_mul_left 141 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.mul_le_mul_left 41016 o6.le) (Nat.mul_le_mul_left 41016 o7.le)))
        push_cast at combined
        linarith only [combined]
      ·
        have ub10 : i 2≤7 := by omega
        have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41016 d.ge) (Nat.mul_le_mul_left 41016 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 41016 o1.le) (Nat.mul_le_mul_left 3119 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41016 o2.le) (Nat.mul_le_mul_left 41016 ub10)) (Nat.add_le_add (Nat.mul_le_mul_left 20508 cap3) (Nat.mul_le_mul_left 141 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.mul_le_mul_left 41016 o6.le) (Nat.mul_le_mul_left 41016 o7.le)))
        push_cast at combined
        linarith only [combined]

theorem local4 (o i : Index → ℕ) (H : Profile pop 4 o i) :
    (-314473:ℤ)+((-7953:ℤ)*(o 1:ℤ) + (141:ℤ)*(o 3:ℤ) + (-14648:ℤ)*(o 4:ℤ) + (-7812:ℤ)*(o 5:ℤ))≤(-41016:ℤ)*(i 3:ℤ) + (-14648:ℤ)*(i 4:ℤ) + (-17838:ℤ)*(i 5:ℤ) := by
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
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤9 := by omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23827 d.ge) (Nat.mul_le_mul_left 23827 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 15874 z1.le) (Nat.mul_le_mul_left 5469 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23827 z2.le) (Nat.mul_le_mul_left 20322 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 35547 ub11) (Nat.mul_le_mul_left 9179 cap4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12369 cap5) (Nat.mul_le_mul_left 23827 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 5469 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 23827 ub7))) (Nat.mul_le_mul_left 1823 g11)))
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
              have ub5 : o 5≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 35992 d.ge) (Nat.mul_le_mul_left 35992 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 28039 z1.le) (Nat.mul_le_mul_left 35992 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26368 cap3) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.zero_le (i 3)) (Nat.mul_le_mul_left 21344 z4.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 3190 cap5)) (Nat.add_le_add (Nat.mul_le_mul_left 24990 ub5) (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 35992 ub6) (Nat.mul_le_mul_left 35992 ub7)) (Nat.mul_le_mul_left 4883 g3))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have ub4 : o 4≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 34929 d.ge) (Nat.mul_le_mul_left 34929 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 26976 z1.le) (Nat.mul_le_mul_left 34929 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23178 cap3) (Nat.mul_le_mul_left 20281 ub4)) (Nat.add_le_add (Nat.mul_le_mul_left 3190 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 27117 z5.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 34929 ub6) (Nat.mul_le_mul_left 34929 ub7)) (Nat.mul_le_mul_left 5946 g3)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos3 : 1≤o 3 := by omega
              have ub5 : o 5≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14648 d.ge) (Nat.mul_le_mul_left 14648 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 6695 z1.le) (Nat.mul_le_mul_left 14648 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12555 pos3) (Nat.mul_le_mul_left 26368 (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.mul_le_mul_left 6836 ub5) (Nat.mul_le_mul_left 23178 (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14648 ub6) (Nat.mul_le_mul_left 14648 ub7)) (Nat.mul_le_mul_left 13672 g3)))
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
              have ub2 : o 2≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29296 d.ge) (Nat.mul_le_mul_left 29296 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 21343 z1.le) (Nat.mul_le_mul_left 1952 ub2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 29437 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 14648 cap4) (Nat.mul_le_mul_left 21484 z5.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23178 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 29296 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 29296 ub7) (Nat.mul_le_mul_left 13672 g2))))
              push_cast at combined
              linarith only [combined]
            ·
              have ub2 : o 2≤7 := by omega
              have ub5 : o 5≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29296 d.ge) (Nat.mul_le_mul_left 29296 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 21343 z1.le) (Nat.mul_le_mul_left 1952 ub2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 29437 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 14648 cap4) (Nat.mul_le_mul_left 21484 ub5)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23178 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 29296 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 29296 ub7) (Nat.mul_le_mul_left 13672 g2))))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub2 : o 2≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤7 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32802 d.ge) (Nat.mul_le_mul_left 32802 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 24849 z1.le) (Nat.mul_le_mul_left 30676 ub2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3190 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 23178 cap3) (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18154 z4.le) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.mul_le_mul_left 24990 z5.le) (Nat.mul_le_mul_left 32802 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32802 ub7) (Nat.mul_le_mul_left 1063 g2)) (Nat.mul_le_mul_left 4883 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have ub2 : o 2≤7 := by omega
              have ub5 : o 5≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤7 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14397 d.ge) (Nat.mul_le_mul_left 14397 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 6444 z1.le) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21595 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 4773 cap3) (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 251 (Nat.zero_le (o 4))) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.mul_le_mul_left 6585 ub5) (Nat.mul_le_mul_left 18405 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14397 ub6) (Nat.mul_le_mul_left 14397 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 7198 g2) (Nat.mul_le_mul_left 4883 g3)))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub2 : o 2≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤7 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14397 d.ge) (Nat.mul_le_mul_left 14397 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 6444 z1.le) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21595 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 4773 cap3) (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 251 pos4) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.mul_le_mul_left 6585 z5.le) (Nat.mul_le_mul_left 18405 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14397 ub6) (Nat.mul_le_mul_left 14397 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 7198 g2) (Nat.mul_le_mul_left 4883 g3)))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos4 : 1≤o 4 := by omega
              have ub2 : o 2≤7 := by omega
              have ub5 : o 5≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤7 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14397 d.ge) (Nat.mul_le_mul_left 14397 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 6444 z1.le) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21595 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 4773 cap3) (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 251 pos4) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.mul_le_mul_left 6585 ub5) (Nat.mul_le_mul_left 18405 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14397 ub6) (Nat.mul_le_mul_left 14397 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 7198 g2) (Nat.mul_le_mul_left 4883 g3)))))
              push_cast at combined
              linarith only [combined]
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
              have ub1 : o 1≤6 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤9 := by omega
              have ub13 : i 5≤7 := by omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29296 d.ge) (Nat.mul_le_mul_left 29296 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 21343 ub1) (Nat.mul_le_mul_left 29296 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29437 z3.le) (Nat.mul_le_mul_left 41016 ub11)) (Nat.add_le_add (Nat.mul_le_mul_left 14648 cap4) (Nat.mul_le_mul_left 21484 z5.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17838 ub13) (Nat.mul_le_mul_left 29296 ub6)) (Nat.mul_le_mul_left 29296 ub7)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos5 : 1≤o 5 := by omega
              have ub1 : o 1≤6 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub11 : i 3≤9 := by omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14648 d.ge) (Nat.mul_le_mul_left 14648 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 6695 ub1) (Nat.mul_le_mul_left 17838 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14648 z2.le) (Nat.mul_le_mul_left 2897 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 23178 ub11) (Nat.mul_le_mul_left 3190 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5056 pos5) (Nat.mul_le_mul_left 14648 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 17838 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 14648 ub7))) (Nat.mul_le_mul_left 5946 g11)))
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
              have ub1 : o 1≤6 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 35992 d.ge) (Nat.mul_le_mul_left 35992 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 28039 ub1) (Nat.mul_le_mul_left 35992 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26368 cap3) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.zero_le (i 3)) (Nat.mul_le_mul_left 21344 z4.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 28180 cap5)) (Nat.add_le_add (Nat.mul_le_mul_left 24991 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 35992 ub6))) (Nat.add_le_add (Nat.mul_le_mul_left 35992 ub7) (Nat.mul_le_mul_left 4883 g3))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos3 : 1≤o 3 := by omega
              have ub1 : o 1≤6 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14648 d.ge) (Nat.mul_le_mul_left 14648 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 6695 ub1) (Nat.mul_le_mul_left 14648 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12555 pos3) (Nat.mul_le_mul_left 26368 (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.mul_le_mul_left 6836 z5.le) (Nat.mul_le_mul_left 23178 (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14648 ub6) (Nat.mul_le_mul_left 14648 ub7)) (Nat.mul_le_mul_left 13672 g3)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos3 : 1≤o 3 := by omega
              have ub1 : o 1≤6 := by omega
              have ub5 : o 5≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14648 d.ge) (Nat.mul_le_mul_left 14648 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 6695 ub1) (Nat.mul_le_mul_left 14648 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12555 pos3) (Nat.mul_le_mul_left 26368 (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.mul_le_mul_left 6836 ub5) (Nat.mul_le_mul_left 23178 (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14648 ub6) (Nat.mul_le_mul_left 14648 ub7)) (Nat.mul_le_mul_left 13672 g3)))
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
              have ub1 : o 1≤6 := by omega
              have ub2 : o 2≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤7 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17579 d.ge) (Nat.mul_le_mul_left 17579 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 9626 ub1) (Nat.mul_le_mul_left 14649 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add ub2 (Nat.mul_le_mul_left 26368 (Nat.zero_le (i 2)))) (Nat.add_le_add ub10 (Nat.mul_le_mul_left 7954 z3.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2931 z4.le) (Nat.zero_le (i 4))) (Nat.add_le_add cap5 (Nat.mul_le_mul_left 23179 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17579 ub6) (Nat.mul_le_mul_left 14649 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 17579 ub7) (Nat.mul_le_mul_left 8789 g2))))) (Nat.mul_le_mul_left 4883 g11))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have ub1 : o 1≤6 := by omega
              have ub2 : o 2≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29296 d.ge) (Nat.mul_le_mul_left 29296 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 21343 ub1) (Nat.mul_le_mul_left 1952 ub2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 29437 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 14648 cap4) (Nat.mul_le_mul_left 21484 z5.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23178 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 29296 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 29296 ub7) (Nat.mul_le_mul_left 13672 g2))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos2 : 1≤o 2 := by omega
              have ub1 : o 1≤6 := by omega
              have ub2 : o 2≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤7 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16406 d.ge) (Nat.mul_le_mul_left 16406 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 8453 ub1) (Nat.mul_le_mul_left 12891 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add ub2 (Nat.mul_le_mul_left 2345 pos2)) (Nat.add_le_add (Nat.mul_le_mul_left 28126 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7953 z3.le) (Nat.mul_le_mul_left 1758 cap4)) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 23178 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16406 ub6) (Nat.mul_le_mul_left 12891 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 16406 ub7) (Nat.mul_le_mul_left 9375 g2))))) (Nat.mul_le_mul_left 4297 g11))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub1 : o 1≤6 := by omega
              have ub2 : o 2≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤7 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14397 d.ge) (Nat.mul_le_mul_left 14397 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 6444 ub1) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21595 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 4773 cap3) (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 251 (Nat.zero_le (o 4))) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.mul_le_mul_left 6585 z5.le) (Nat.mul_le_mul_left 18405 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14397 ub6) (Nat.mul_le_mul_left 14397 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 7198 g2) (Nat.mul_le_mul_left 4883 g3)))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos2 : 1≤o 2 := by omega
              have ub1 : o 1≤6 := by omega
              have ub5 : o 5≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤7 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9624 d.ge) (Nat.mul_le_mul_left 9624 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 1671 ub1) (Nat.mul_le_mul_left 7954 pos2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26368 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 5024 (Nat.zero_le (o 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 1812 ub5)) (Nat.add_le_add (Nat.mul_le_mul_left 23178 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 9624 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9624 ub7) (Nat.mul_le_mul_left 8789 g2)) (Nat.mul_le_mul_left 4883 g3))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub1 : o 1≤6 := by omega
              have ub2 : o 2≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤7 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14397 d.ge) (Nat.mul_le_mul_left 14397 z0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 6444 ub1) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21595 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 4773 cap3) (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 251 pos4) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.mul_le_mul_left 6585 z5.le) (Nat.mul_le_mul_left 18405 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14397 ub6) (Nat.mul_le_mul_left 14397 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 7198 g2) (Nat.mul_le_mul_left 4883 g3)))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos2 : 1≤o 2 := by omega
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub2 : o 2≤7 := by omega
              have ub5 : o 5≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤7 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7953 d.ge) (Nat.mul_le_mul_left 7953 z0.le)) (Nat.add_le_add ub2 (Nat.mul_le_mul_left 9626 pos2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26368 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 1671 pos3)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6695 pos4) (Nat.zero_le (i 4))) (Nat.add_le_add (Nat.mul_le_mul_left 141 ub5) (Nat.mul_le_mul_left 23178 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7953 ub6) (Nat.mul_le_mul_left 7953 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 8789 g2) (Nat.mul_le_mul_left 4883 g3)))))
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
              have ub0 : o 0≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤11 := by omega
              have ub10 : i 2≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20767 d.ge) (Nat.mul_le_mul_left 3189 ub0)) (Nat.add_le_add (Nat.mul_le_mul_left 26368 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12814 z1.le) (Nat.mul_le_mul_left 14649 (Nat.zero_le (i 1)))) (Nat.add_le_add (Nat.mul_le_mul_left 20767 z2.le) (Nat.mul_le_mul_left 26368 (Nat.zero_le (i 2)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub10 (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 11143 z3.le) (Nat.mul_le_mul_left 6119 z4.le))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 3190 cap5)) (Nat.add_le_add (Nat.zero_le (o 5)) (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20767 ub6) (Nat.mul_le_mul_left 14649 (Nat.zero_le (i 6)))) (Nat.add_le_add (Nat.mul_le_mul_left 20767 ub7) (Nat.mul_le_mul_left 8789 g0))) (Nat.mul_le_mul_left 4883 g11)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have ub0 : o 0≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub13 : i 5≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29296 d.ge) (Nat.mul_le_mul_left 1952 ub0)) (Nat.add_le_add (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 21343 z1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29296 z2.le) (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 2)))) (Nat.add_le_add (Nat.mul_le_mul_left 29437 z3.le) (Nat.mul_le_mul_left 14648 cap4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21484 z5.le) (Nat.mul_le_mul_left 17838 ub13)) (Nat.add_le_add (Nat.mul_le_mul_left 29296 ub6) (Nat.mul_le_mul_left 29296 ub7))) (Nat.mul_le_mul_left 13672 g0)))
              push_cast at combined
              linarith only [combined]
            ·
              have ub0 : o 0≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23827 d.ge) (Nat.mul_le_mul_left 129 ub0)) (Nat.add_le_add (Nat.mul_le_mul_left 35547 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 15874 z1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5469 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 23827 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 35547 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 20322 z3.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9179 cap4) (Nat.mul_le_mul_left 12369 cap5)) (Nat.add_le_add (Nat.mul_le_mul_left 23827 ub6) (Nat.mul_le_mul_left 5469 (Nat.zero_le (i 6))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23827 ub7) (Nat.mul_le_mul_left 11849 g0)) (Nat.mul_le_mul_left 1823 g11))))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub0 : o 0≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 34929 d.ge) (Nat.mul_le_mul_left 34929 ub0)) (Nat.add_le_add (Nat.mul_le_mul_left 26976 z1.le) (Nat.mul_le_mul_left 34929 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23178 cap3) (Nat.mul_le_mul_left 20281 z4.le)) (Nat.add_le_add (Nat.mul_le_mul_left 3190 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 27117 z5.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 34929 ub6) (Nat.mul_le_mul_left 34929 ub7)) (Nat.mul_le_mul_left 5946 g3)))
              push_cast at combined
              linarith only [combined]
            ·
              have ub0 : o 0≤11 := by omega
              have ub5 : o 5≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤11 := by omega
              have ub10 : i 2≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14397 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 21595 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6444 z1.le) (Nat.mul_le_mul_left 14397 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 21595 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4773 cap3) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 251 (Nat.zero_le (o 4))) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3190 cap5) (Nat.mul_le_mul_left 3395 ub5)) (Nat.add_le_add (Nat.zero_le (i 5)) (Nat.mul_le_mul_left 14397 ub6))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14397 ub7) (Nat.mul_le_mul_left 7198 g0)) (Nat.mul_le_mul_left 4883 g3)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos3 : 1≤o 3 := by omega
              have ub0 : o 0≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14648 d.ge) (Nat.mul_le_mul_left 14648 ub0)) (Nat.add_le_add (Nat.mul_le_mul_left 6695 z1.le) (Nat.mul_le_mul_left 14648 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12555 pos3) (Nat.mul_le_mul_left 26368 (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.mul_le_mul_left 6836 z5.le) (Nat.mul_le_mul_left 23178 (Nat.zero_le (i 5)))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14648 ub6) (Nat.mul_le_mul_left 14648 ub7)) (Nat.mul_le_mul_left 13672 g3)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos4 : 1≤o 4 := by omega
              have ub0 : o 0≤11 := by omega
              have ub5 : o 5≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤11 := by omega
              have ub10 : i 2≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14397 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 21595 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6444 z1.le) (Nat.mul_le_mul_left 14397 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 21595 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4773 cap3) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 251 pos4) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3190 cap5) (Nat.mul_le_mul_left 3395 ub5)) (Nat.add_le_add (Nat.zero_le (i 5)) (Nat.mul_le_mul_left 14397 ub6))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14397 ub7) (Nat.mul_le_mul_left 7198 g0)) (Nat.mul_le_mul_left 4883 g3)))
              push_cast at combined
              linarith only [combined]
      ·
        by_cases z3 : o 3=0
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub0 : o 0≤11 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub12 : i 4≤11 := by omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 27344 d.ge) (Nat.mul_le_mul_left 27344 ub0)) (Nat.add_le_add (Nat.mul_le_mul_left 19391 z1.le) (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 27485 z3.le) (Nat.mul_le_mul_left 12696 z4.le)) (Nat.add_le_add (Nat.mul_le_mul_left 14648 ub12) (Nat.mul_le_mul_left 19532 z5.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23178 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 27344 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 27344 ub7) (Nat.mul_le_mul_left 13672 g2))))
              push_cast at combined
              linarith only [combined]
            ·
              have ub5 : o 5≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub12 : i 4≤11 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13672 d.ge) (Nat.mul_le_mul_left 20508 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 5719 z1.le) (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13813 z3.le) (Nat.mul_le_mul_left 976 (Nat.zero_le (o 4)))) (Nat.add_le_add (Nat.mul_le_mul_left 14648 ub12) (Nat.mul_le_mul_left 5860 ub5)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2670 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 13672 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 13672 ub7) (Nat.mul_le_mul_left 6836 g0))) (Nat.mul_le_mul_left 6836 g2)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13672 d.ge) (Nat.mul_le_mul_left 20508 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 5719 z1.le) (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13813 z3.le) (Nat.mul_le_mul_left 14648 cap4)) (Nat.add_le_add (Nat.mul_le_mul_left 15624 pos4) (Nat.mul_le_mul_left 5860 z5.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2670 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 13672 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 13672 ub7) (Nat.mul_le_mul_left 6836 g0))) (Nat.mul_le_mul_left 6836 g2)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos4 : 1≤o 4 := by omega
              have ub0 : o 0≤11 := by omega
              have ub2 : o 2≤7 := by omega
              have ub3 : o 3≤9 := by omega
              have ub5 : o 5≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤11 := by omega
              have ub9 : i 1≤6 := by omega
              have ub10 : i 2≤7 := by omega
              have ub11 : i 3≤9 := by omega
              have ub12 : i 4≤11 := by omega
              have ub13 : i 5≤7 := by omega
              have ub14 : i 6≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11719 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 17578 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3766 z1.le) (Nat.mul_le_mul_left 5860 (Nat.zero_le (i 1)))) (Nat.add_le_add ub9 ub2))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 35156 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 2 ub10)) (Nat.add_le_add ub3 (Nat.mul_le_mul_left 7953 z3.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 ub11) (Nat.mul_le_mul_left 8788 cap4)) (Nat.add_le_add (Nat.mul_le_mul_left 11717 pos4) ub12)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub5 (Nat.mul_le_mul_left 5600 (Nat.zero_le (i 5)))) (Nat.add_le_add (Nat.mul_le_mul_left 2 ub13) (Nat.mul_le_mul_left 11719 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5860 (Nat.zero_le (i 6))) ub14) (Nat.add_le_add (Nat.mul_le_mul_left 11719 ub7) (Nat.mul_le_mul_left 5859 g0)))) (Nat.add_le_add (Nat.mul_le_mul_left 5859 g2) (Nat.mul_le_mul_left 1953 g11))))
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
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8789 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 13185 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 836 z1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 2)) (Nat.mul_le_mul_left 26370 (Nat.zero_le (i 2)))) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 835 pos3)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 5859 (Nat.zero_le (o 4)))) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 977 z5.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9996 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 8789 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 8789 ub7) (Nat.mul_le_mul_left 4395 g0))))) (Nat.add_le_add (Nat.mul_le_mul_left 4395 g2) (Nat.mul_le_mul_left 4883 g3)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos3 : 1≤o 3 := by omega
              have ub5 : o 5≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8789 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 13185 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 836 z1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 2)) (Nat.mul_le_mul_left 26370 (Nat.zero_le (i 2)))) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 835 pos3)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 5859 (Nat.zero_le (o 4)))) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 977 ub5))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9996 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 8789 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 8789 ub7) (Nat.mul_le_mul_left 4395 g0))))) (Nat.add_le_add (Nat.mul_le_mul_left 4395 g2) (Nat.mul_le_mul_left 4883 g3)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8789 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 13185 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 836 z1.le))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 2)) (Nat.mul_le_mul_left 26370 (Nat.zero_le (i 2)))) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 835 pos3)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 5859 pos4)) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 977 z5.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9996 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 8789 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 8789 ub7) (Nat.mul_le_mul_left 4395 g0))))) (Nat.add_le_add (Nat.mul_le_mul_left 4395 g2) (Nat.mul_le_mul_left 4883 g3)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos2 : 1≤o 2 := by omega
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub2 : o 2≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7812 d.ge) (Nat.mul_le_mul_left 11718 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 141 (Nat.zero_le (o 1))) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1955 pos2) (Nat.mul_le_mul_left 26368 (Nat.zero_le (i 2)))) (Nat.add_le_add ub10 (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1812 pos3) (Nat.mul_le_mul_left 6836 pos4)) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 11460 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7812 ub6) (Nat.mul_le_mul_left 7812 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 3906 g0) (Nat.mul_le_mul_left 4883 g2))))) (Nat.mul_le_mul_left 4883 g3))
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
              have ub0 : o 0≤11 := by omega
              have ub1 : o 1≤6 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤11 := by omega
              have ub10 : i 2≤7 := by omega
              have ub11 : i 3≤9 := by omega
              have ub13 : i 5≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17579 d.ge) (Nat.mul_le_mul_left 14648 h)) (Nat.add_le_add ub0 (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 0))))) (Nat.add_le_add (Nat.add_le_add ub8 (Nat.mul_le_mul_left 9626 ub1)) (Nat.add_le_add (Nat.mul_le_mul_left 14648 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 17579 z2.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.mul_le_mul_left 17720 z3.le) ub11)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2931 z4.le) (Nat.mul_le_mul_left 9767 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 3190 ub13) (Nat.mul_le_mul_left 17579 ub6))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14648 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 17579 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 14648 (Nat.zero_le (i 7))) (Nat.mul_le_mul_left 8789 g0))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos5 : 1≤o 5 := by omega
              have ub0 : o 0≤11 := by omega
              have ub1 : o 1≤6 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤11 := by omega
              have ub10 : i 2≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17579 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 26368 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9626 ub1) (Nat.mul_le_mul_left 14649 (Nat.zero_le (i 1)))) (Nat.add_le_add (Nat.mul_le_mul_left 17579 z2.le) (Nat.mul_le_mul_left 26368 (Nat.zero_le (i 2)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub10 (Nat.mul_le_mul_left 7954 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 2931 z4.le) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3190 cap5) (Nat.mul_le_mul_left 3189 pos5)) (Nat.add_le_add (Nat.zero_le (i 5)) (Nat.mul_le_mul_left 17579 ub6))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14649 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 17579 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 8789 g0) (Nat.mul_le_mul_left 4883 g11))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have ub1 : o 1≤6 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub13 : i 5≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23440 d.ge) (Nat.mul_le_mul_left 5856 h)) (Nat.add_le_add (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 15487 ub1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5856 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 23440 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 23581 z3.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8792 cap4) (Nat.mul_le_mul_left 15628 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 11982 ub13) (Nat.mul_le_mul_left 23440 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5856 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 23440 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 5856 (Nat.zero_le (i 7))) (Nat.mul_le_mul_left 11720 g0)))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos0 : 1≤o 0 := by omega
              have pos5 : 1≤o 5 := by omega
              have ub0 : o 0≤11 := by omega
              have ub1 : o 1≤6 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤11 := by omega
              have ub10 : i 2≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14648 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 2931 pos0) (Nat.mul_le_mul_left 26368 (Nat.zero_le (i 0))))) (Nat.add_le_add (Nat.add_le_add ub8 (Nat.mul_le_mul_left 6695 ub1)) (Nat.add_le_add (Nat.mul_le_mul_left 14649 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 14648 z2.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26368 (Nat.zero_le (i 2))) ub10) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 5024 z3.le))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 3190 cap5)) (Nat.add_le_add (Nat.zero_le (o 5)) (Nat.mul_le_mul_left 6119 pos5))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (i 5)) (Nat.mul_le_mul_left 14648 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 14649 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 14648 ub7))) (Nat.add_le_add (Nat.mul_le_mul_left 8789 g0) (Nat.mul_le_mul_left 4883 g11))))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub1 : o 1≤6 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13972 d.ge) (Nat.mul_le_mul_left 20958 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 6019 ub1) (Nat.mul_le_mul_left 13972 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20958 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 2221 cap3)) (Nat.add_le_add (Nat.zero_le (i 3)) (Nat.mul_le_mul_left 676 (Nat.zero_le (o 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3190 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 6160 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 13972 ub6) (Nat.mul_le_mul_left 13972 ub7))) (Nat.add_le_add (Nat.mul_le_mul_left 6986 g0) (Nat.mul_le_mul_left 5946 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have ub0 : o 0≤11 := by omega
              have ub1 : o 1≤6 := by omega
              have ub5 : o 5≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤11 := by omega
              have ub10 : i 2≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14397 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 21595 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6444 ub1) (Nat.mul_le_mul_left 14397 z2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 21595 (Nat.zero_le (i 2))) ub10))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4773 cap3) (Nat.zero_le (o 3))) (Nat.add_le_add (Nat.mul_le_mul_left 251 (Nat.zero_le (o 4))) (Nat.zero_le (i 4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3190 cap5) (Nat.mul_le_mul_left 3395 ub5)) (Nat.add_le_add (Nat.zero_le (i 5)) (Nat.mul_le_mul_left 14397 ub6))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14397 ub7) (Nat.mul_le_mul_left 7198 g0)) (Nat.mul_le_mul_left 4883 g3)))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub1 : o 1≤6 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13972 d.ge) (Nat.mul_le_mul_left 20958 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 6019 ub1) (Nat.mul_le_mul_left 13972 z2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20958 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 2221 cap3)) (Nat.add_le_add (Nat.zero_le (i 3)) (Nat.mul_le_mul_left 676 pos4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3190 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 6160 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 13972 ub6) (Nat.mul_le_mul_left 13972 ub7))) (Nat.add_le_add (Nat.mul_le_mul_left 6986 g0) (Nat.mul_le_mul_left 5946 g3))))
              push_cast at combined
              linarith only [combined]
            ·
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub0 : o 0≤11 := by omega
              have ub5 : o 5≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤11 := by omega
              have ub10 : i 2≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7953 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 11930 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 2 ub8))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7953 z2.le) (Nat.mul_le_mul_left 11930 (Nat.zero_le (i 2)))) (Nat.add_le_add (Nat.mul_le_mul_left 2 ub10) (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11297 pos3) (Nat.mul_le_mul_left 6695 pos4)) (Nat.add_le_add (Nat.mul_le_mul_left 14440 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 141 ub5))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11250 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 7953 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 7953 ub7) (Nat.mul_le_mul_left 3976 g0))))) (Nat.mul_le_mul_left 9696 g3))
              push_cast at combined
              linarith only [combined]
      ·
        by_cases z3 : o 3=0
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have ub1 : o 1≤6 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub12 : i 4≤11 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13672 d.ge) (Nat.mul_le_mul_left 20508 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 5719 ub1) (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13813 z3.le) (Nat.mul_le_mul_left 976 (Nat.zero_le (o 4)))) (Nat.add_le_add (Nat.mul_le_mul_left 14648 ub12) (Nat.mul_le_mul_left 5860 z5.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2670 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 13672 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 13672 ub7) (Nat.mul_le_mul_left 6836 g0))) (Nat.mul_le_mul_left 6836 g2)))
              push_cast at combined
              linarith only [combined]
            ·
              have ub0 : o 0≤11 := by omega
              have ub1 : o 1≤6 := by omega
              have ub2 : o 2≤7 := by omega
              have ub3 : o 3≤9 := by omega
              have ub5 : o 5≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤11 := by omega
              have ub9 : i 1≤6 := by omega
              have ub10 : i 2≤7 := by omega
              have ub11 : i 3≤9 := by omega
              have ub12 : i 4≤11 := by omega
              have ub13 : i 5≤7 := by omega
              have ub14 : i 6≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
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
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11719 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 17578 (Nat.zero_le (i 0))) ub8)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3766 ub1) (Nat.mul_le_mul_left 5860 (Nat.zero_le (i 1)))) (Nat.add_le_add ub9 ub2))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 35156 (Nat.zero_le (i 2))) (Nat.mul_le_mul_left 2 ub10)) (Nat.add_le_add (Nat.mul_le_mul_left 2 ub3) (Nat.mul_le_mul_left 2094 z3.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 ub11) (Nat.mul_le_mul_left 2929 (Nat.zero_le (o 4)))) (Nat.add_le_add (Nat.mul_le_mul_left 2 ub12) ub5)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5600 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 2 ub13)) (Nat.add_le_add (Nat.mul_le_mul_left 11719 ub6) (Nat.mul_le_mul_left 5860 (Nat.zero_le (i 6))))) (Nat.add_le_add (Nat.add_le_add ub14 (Nat.mul_le_mul_left 11719 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 5859 g0) (Nat.mul_le_mul_left 2930 g2)))) (Nat.add_le_add (Nat.mul_le_mul_left 2929 g7) (Nat.mul_le_mul_left 1953 g11))))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos4 : 1≤o 4 := by omega
              have ub1 : o 1≤6 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13672 d.ge) (Nat.mul_le_mul_left 20508 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 5719 ub1) (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 2))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13813 z3.le) (Nat.mul_le_mul_left 14648 cap4)) (Nat.add_le_add (Nat.mul_le_mul_left 15624 pos4) (Nat.mul_le_mul_left 5860 z5.le)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2670 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 13672 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 13672 ub7) (Nat.mul_le_mul_left 6836 g0))) (Nat.mul_le_mul_left 6836 g2)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos2 : 1≤o 2 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub0 : o 0≤11 := by omega
              have ub3 : o 3≤9 := by omega
              have ub4 : o 4≤11 := by omega
              have ub5 : o 5≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub8 : i 0≤11 := by omega
              have ub9 : i 1≤6 := by omega
              have ub10 : i 2≤7 := by omega
              have ub11 : i 3≤9 := by omega
              have ub12 : i 4≤11 := by omega
              have ub13 : i 5≤7 := by omega
              have ub14 : i 6≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut11 := H.gate ({1,3,4,5,6} : Finset Index) ({3,5} : Finset Index) (by decide)
              have g11 : 2*(o 3 + o 5)+3*(i 1 + i 3 + i 4 + i 5 + i 6)+55+3*1≤105 := by
                have hit : 0<(o 3 + o 5) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut11
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7953 d.ge) ub0) (Nat.add_le_add (Nat.mul_le_mul_left 11930 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 2 ub8))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 212 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 2 ub9)) (Nat.add_le_add (Nat.mul_le_mul_left 11297 pos2) (Nat.mul_le_mul_left 40804 (Nat.zero_le (i 2)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub10 ub3) (Nat.add_le_add (Nat.mul_le_mul_left 7953 z3.le) (Nat.mul_le_mul_left 3 ub11))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14436 cap4) ub4) (Nat.add_le_add (Nat.mul_le_mul_left 21132 pos4) (Nat.mul_le_mul_left 2 ub12))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ub5 (Nat.mul_le_mul_left 11248 (Nat.zero_le (i 5)))) (Nat.add_le_add ub13 (Nat.mul_le_mul_left 7953 ub6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 212 (Nat.zero_le (i 6))) (Nat.mul_le_mul_left 2 ub14)) (Nat.add_le_add (Nat.mul_le_mul_left 7953 ub7) (Nat.mul_le_mul_left 3976 g0)))) (Nat.add_le_add (Nat.mul_le_mul_left 9625 g2) (Nat.mul_le_mul_left 70 g11))))
              push_cast at combined
              linarith only [combined]
        ·
          by_cases z4 : o 4=0
          ·
            by_cases z5 : o 5=0
            ·
              have pos3 : 1≤o 3 := by omega
              have ub1 : o 1≤6 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8789 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 13185 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 836 ub1))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 2)) (Nat.mul_le_mul_left 26370 (Nat.zero_le (i 2)))) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 835 pos3)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 5859 (Nat.zero_le (o 4)))) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 977 z5.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9996 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 8789 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 8789 ub7) (Nat.mul_le_mul_left 4395 g0))))) (Nat.add_le_add (Nat.mul_le_mul_left 4395 g2) (Nat.mul_le_mul_left 4883 g3)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos1 : 1≤o 1 := by omega
              have pos2 : 1≤o 2 := by omega
              have pos3 : 1≤o 3 := by omega
              have ub2 : o 2≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7812 d.ge) (Nat.mul_le_mul_left 11718 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 141 pos1) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1955 pos2) (Nat.mul_le_mul_left 26368 (Nat.zero_le (i 2)))) (Nat.add_le_add ub10 (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1812 pos3) (Nat.mul_le_mul_left 6836 (Nat.zero_le (o 4)))) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 11460 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7812 ub6) (Nat.mul_le_mul_left 7812 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 3906 g0) (Nat.mul_le_mul_left 4883 g2))))) (Nat.mul_le_mul_left 4883 g3))
              push_cast at combined
              linarith only [combined]
          ·
            by_cases z5 : o 5=0
            ·
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub1 : o 1≤6 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8789 d.ge) (Nat.zero_le (o 0))) (Nat.add_le_add (Nat.mul_le_mul_left 13185 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 836 ub1))) (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (o 2)) (Nat.mul_le_mul_left 26370 (Nat.zero_le (i 2)))) (Nat.add_le_add (Nat.zero_le (o 3)) (Nat.mul_le_mul_left 835 pos3)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.zero_le (i 3))) (Nat.mul_le_mul_left 5859 pos4)) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 977 z5.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9996 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 8789 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 8789 ub7) (Nat.mul_le_mul_left 4395 g0))))) (Nat.add_le_add (Nat.mul_le_mul_left 4395 g2) (Nat.mul_le_mul_left 4883 g3)))
              push_cast at combined
              linarith only [combined]
            ·
              have pos1 : 1≤o 1 := by omega
              have pos2 : 1≤o 2 := by omega
              have pos3 : 1≤o 3 := by omega
              have pos4 : 1≤o 4 := by omega
              have ub2 : o 2≤7 := by omega
              have ub6 : o 6≤1 := by omega
              have ub7 : o 7≤1 := by omega
              have ub10 : i 2≤7 := by omega
              have cut0 := H.gate ({0,2,3} : Finset Index) ({0} : Finset Index) (by decide)
              have g0 : 2*(o 0)+3*(i 0 + i 2 + i 3)+55+3*0≤81 := by
                have hit : 0<(o 0) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut0
                omega
              have cut2 := H.gate ({2,3,5} : Finset Index) ({2} : Finset Index) (by decide)
              have g2 : 2*(o 2)+3*(i 2 + i 3 + i 5)+55+3*0≤69 := by
                have hit : 0<(o 2) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut2
                omega
              have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
              have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
                have hit : 0<(o 3) := by omega
                norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
                omega
              have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7812 d.ge) (Nat.mul_le_mul_left 11718 (Nat.zero_le (i 0)))) (Nat.add_le_add (Nat.mul_le_mul_left 141 pos1) ub2)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1955 pos2) (Nat.mul_le_mul_left 26368 (Nat.zero_le (i 2)))) (Nat.add_le_add ub10 (Nat.zero_le (o 3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1812 pos3) (Nat.mul_le_mul_left 6836 pos4)) (Nat.add_le_add (Nat.zero_le (i 4)) (Nat.mul_le_mul_left 11460 (Nat.zero_le (i 5))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7812 ub6) (Nat.mul_le_mul_left 7812 ub7)) (Nat.add_le_add (Nat.mul_le_mul_left 3906 g0) (Nat.mul_le_mul_left 4883 g2))))) (Nat.mul_le_mul_left 4883 g3))
              push_cast at combined
              linarith only [combined]

theorem local5 (o i : Index → ℕ) (H : Profile pop 5 o i) :
    (-375504:ℤ)+((-3275:ℤ)*(o 1:ℤ) + (-17838:ℤ)*(o 4:ℤ) + (-16677:ℤ)*(o 5:ℤ))≤(-41016:ℤ)*(i 2:ℤ) + (-41016:ℤ)*(i 3:ℤ) + (-7812:ℤ)*(i 4:ℤ) + (-16677:ℤ)*(i 5:ℤ) := by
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
          have ub4 : o 4≤12 := by omega
          have ub6 : o 6≤1 := by omega
          have ub10 : i 2≤7 := by omega
          have ub11 : i 3≤9 := by omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 33354 d.ge) (Nat.mul_le_mul_left 33354 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 30079 z1.le) (Nat.mul_le_mul_left 33354 o2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41016 ub10) (Nat.mul_le_mul_left 33354 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 41016 ub11) (Nat.mul_le_mul_left 7812 cap4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7704 ub4) (Nat.mul_le_mul_left 16677 cap5)) (Nat.add_le_add (Nat.mul_le_mul_left 33354 ub6) (Nat.mul_le_mul_left 33354 o7.le))))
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
          have ub4 : o 4≤12 := by omega
          have ub6 : o 6≤1 := by omega
          have ub10 : i 2≤7 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 35457 d.ge) (Nat.mul_le_mul_left 35457 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 32182 z1.le) (Nat.mul_le_mul_left 35457 o2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41016 ub10) (Nat.mul_le_mul_left 24339 cap3)) (Nat.add_le_add (Nat.mul_le_mul_left 17619 ub4) (Nat.mul_le_mul_left 8865 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18780 z5.le) (Nat.mul_le_mul_left 35457 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 35457 o7.le) (Nat.mul_le_mul_left 5559 g3))))
          push_cast at combined
          linarith only [combined]
        ·
          have pos3 : 1≤o 3 := by omega
          have ub5 : o 5≤6 := by omega
          have ub6 : o 6≤1 := by omega
          have ub10 : i 2≤7 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17838 d.ge) (Nat.mul_le_mul_left 17838 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 14563 z1.le) (Nat.mul_le_mul_left 17838 o2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41016 ub10) (Nat.mul_le_mul_left 9506 pos3)) (Nat.add_le_add (Nat.mul_le_mul_left 33204 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 1161 ub5)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24339 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 17838 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 17838 o7.le) (Nat.mul_le_mul_left 13672 g3))))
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
          have ub4 : o 4≤12 := by omega
          have ub6 : o 6≤1 := by omega
          have ub13 : i 5≤6 := by omega
          have cut8 := H.gate ({0,1,2,3,7} : Finset Index) ({0,1,7} : Finset Index) (by decide)
          have g8 : 2*(o 0 + o 1 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 7)+55+3*0≤102 := by
            have hit : 0<(o 0 + o 1 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut8
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30619 d.ge) (Nat.mul_le_mul_left 3275 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30619 o2.le) (Nat.mul_le_mul_left 30619 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 7812 cap4) (Nat.mul_le_mul_left 4969 ub4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13942 z5.le) (Nat.mul_le_mul_left 16677 ub13)) (Nat.add_le_add (Nat.mul_le_mul_left 30619 ub6) (Nat.mul_le_mul_left 3275 o7.le))) (Nat.add_le_add (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 7))) (Nat.mul_le_mul_left 13672 g8))))
          push_cast at combined
          linarith only [combined]
        ·
          have pos5 : 1≤o 5 := by omega
          have ub6 : o 6≤1 := by omega
          have cut8 := H.gate ({0,1,2,3,7} : Finset Index) ({0,1,7} : Finset Index) (by decide)
          have g8 : 2*(o 0 + o 1 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 7)+55+3*0≤102 := by
            have hit : 0<(o 0 + o 1 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut8
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30619 d.ge) (Nat.mul_le_mul_left 3275 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 1))))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30619 o2.le) (Nat.mul_le_mul_left 30619 z3.le)) (Nat.add_le_add (Nat.mul_le_mul_left 12781 cap4) (Nat.mul_le_mul_left 4969 (Nat.zero_le (i 4)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16677 cap5) (Nat.mul_le_mul_left 2735 pos5)) (Nat.add_le_add (Nat.mul_le_mul_left 30619 ub6) (Nat.mul_le_mul_left 3275 o7.le))) (Nat.add_le_add (Nat.mul_le_mul_left 41016 (Nat.zero_le (i 7))) (Nat.mul_le_mul_left 13672 g8))))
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
          have ub1 : o 1≤6 := by omega
          have ub6 : o 6≤1 := by omega
          have ub10 : i 2≤7 := by omega
          have cut7 := H.gate ({2,3,4,5} : Finset Index) ({2,3} : Finset Index) (by decide)
          have g7 : 2*(o 2 + o 3)+3*(i 2 + i 3 + i 4 + i 5)+55+3*1≤105 := by
            have hit : 0<(o 2 + o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut7
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 38412 d.ge) (Nat.mul_le_mul_left 38412 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 35137 ub1) (Nat.mul_le_mul_left 33204 o2.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 33204 ub10) (Nat.mul_le_mul_left 33204 cap3)) (Nat.add_le_add (Nat.mul_le_mul_left 20574 z4.le) (Nat.mul_le_mul_left 21735 cap5)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12870 (Nat.zero_le (i 5))) (Nat.mul_le_mul_left 38412 ub6)) (Nat.add_le_add (Nat.mul_le_mul_left 38412 o7.le) (Nat.mul_le_mul_left 2604 g7))))
          push_cast at combined
          linarith only [combined]
      ·
        by_cases z5 : o 5=0
        ·
          have ub1 : o 1≤6 := by omega
          have ub6 : o 6≤1 := by omega
          have ub10 : i 2≤7 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have cut8 := H.gate ({0,1,2,3,7} : Finset Index) ({0,1,7} : Finset Index) (by decide)
          have g8 : 2*(o 0 + o 1 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 7)+55+3*0≤102 := by
            have hit : 0<(o 0 + o 1 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut8
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17838 d.ge) (Nat.mul_le_mul_left 6092 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 17619 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 2817 ub1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17619 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 17838 o2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 23397 ub10) (Nat.mul_le_mul_left 6720 cap3)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8865 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 1161 z5.le)) (Nat.add_le_add (Nat.mul_le_mul_left 17838 ub6) (Nat.mul_le_mul_left 6092 o7.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17619 (Nat.zero_le (i 7))) (Nat.mul_le_mul_left 5559 g3)) (Nat.mul_le_mul_left 5873 g8))))
          push_cast at combined
          linarith only [combined]
        ·
          have ub1 : o 1≤6 := by omega
          have ub6 : o 6≤1 := by omega
          have ub10 : i 2≤7 := by omega
          have cut3 := H.gate ({3,4,5} : Finset Index) ({3} : Finset Index) (by decide)
          have g3 : 2*(o 3)+3*(i 3 + i 4 + i 5)+55+3*1≤84 := by
            have hit : 0<(o 3) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut3
            omega
          have cut8 := H.gate ({0,1,2,3,7} : Finset Index) ({0,1,7} : Finset Index) (by decide)
          have g8 : 2*(o 0 + o 1 + o 7)+3*(i 0 + i 1 + i 2 + i 3 + i 7)+55+3*0≤102 := by
            have hit : 0<(o 0 + o 1 + o 7) := by omega
            norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut8
            omega
          have combined := Int.ofNat_le.mpr (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17838 d.ge) (Nat.mul_le_mul_left 5834 o0.le)) (Nat.add_le_add (Nat.mul_le_mul_left 18006 (Nat.zero_le (i 0))) (Nat.mul_le_mul_left 2559 ub1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18006 (Nat.zero_le (i 1))) (Nat.mul_le_mul_left 17838 o2.le)) (Nat.add_le_add (Nat.mul_le_mul_left 23010 ub10) (Nat.mul_le_mul_left 7494 cap3)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7704 (Nat.zero_le (i 4))) (Nat.mul_le_mul_left 1161 cap5)) (Nat.add_le_add (Nat.mul_le_mul_left 17838 ub6) (Nat.mul_le_mul_left 5834 o7.le))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18006 (Nat.zero_le (i 7))) (Nat.mul_le_mul_left 5172 g3)) (Nat.mul_le_mul_left 6002 g8))))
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

end CH.CompromiseEighteen.Low19.Overlap11
