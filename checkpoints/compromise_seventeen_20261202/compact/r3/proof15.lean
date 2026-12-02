import checkpoints.compromise_seventeen_20261202.compact.r3.g15

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CH.CompromiseGeneric.Compact.n51_d17_h18_r3.G15
open CH.CompromiseGeneric CH.CompromiseGeneric.PairMoment CH.CompromiseGeneric.BudgetTable

private def f0 (code : Nat) : Int := if code < 18 then (if code < 9 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-15:Int) else default) else (if code == 2 then (3:Int) else default)) else (if code < 4 then (if code == 3 then (-5:Int) else default) else (if code == 4 then (3:Int) else default))) else (if code < 7 then (if code < 6 then (if code == 5 then (-17:Int) else default) else (if code == 6 then (20:Int) else default)) else (if code < 8 then (if code == 7 then (-5:Int) else default) else (if code == 8 then (20:Int) else default)))) else (if code < 13 then (if code < 11 then (if code < 10 then (if code == 9 then (-5:Int) else default) else (if code == 10 then (-1:Int) else default)) else (if code < 12 then (if code == 11 then (2:Int) else default) else (if code == 12 then (1:Int) else default))) else (if code < 15 then (if code < 14 then (if code == 13 then (2:Int) else default) else (if code == 14 then (-3:Int) else default)) else (if code < 16 then (if code == 15 then (1:Int) else default) else (if code < 17 then (if code == 16 then (1:Int) else default) else (if code == 17 then (1:Int) else default)))))) else (if code < 27 then (if code < 22 then (if code < 20 then (if code < 19 then (if code == 18 then (-3:Int) else default) else (if code == 19 then (-4:Int) else default)) else (if code < 21 then (if code == 20 then (26:Int) else default) else (if code == 21 then (-5:Int) else default))) else (if code < 24 then (if code < 23 then (if code == 22 then (26:Int) else default) else (if code == 23 then (-25:Int) else default)) else (if code < 25 then (if code == 24 then (-3:Int) else default) else (if code < 26 then (if code == 25 then (-5:Int) else default) else (if code == 26 then (-3:Int) else default))))) else (if code < 31 then (if code < 29 then (if code < 28 then (if code == 27 then (-9:Int) else default) else (if code == 28 then (2:Int) else default)) else (if code < 30 then (if code == 29 then (-23:Int) else default) else (if code == 30 then (19:Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-23:Int) else default) else (if code == 32 then (32:Int) else default)) else (if code < 34 then (if code == 33 then (-14:Int) else default) else (if code < 35 then (if code == 34 then (19:Int) else default) else (if code == 35 then (-14:Int) else default))))))
private def f1 (code : Nat) : Int := if code < 19 then (if code < 9 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-2:Int) else default) else (if code == 2 then (-2:Int) else default)) else (if code < 4 then (if code == 3 then (-1:Int) else default) else (if code == 4 then (-2:Int) else default))) else (if code < 7 then (if code < 6 then (if code == 5 then (-1:Int) else default) else (if code == 6 then (1:Int) else default)) else (if code < 8 then (if code == 7 then (-1:Int) else default) else (if code == 8 then (1:Int) else default)))) else (if code < 13 then (if code < 11 then (if code < 10 then (if code == 9 then (5:Int) else default) else (if code == 10 then (2:Int) else default)) else (if code < 12 then (if code == 11 then (-1:Int) else default) else (if code == 12 then (-1:Int) else default))) else (if code < 16 then (if code < 14 then (if code == 13 then (-1:Int) else default) else (if code == 14 then (2:Int) else default)) else (if code < 18 then (if code == 16 then (-1:Int) else default) else (if code == 18 then (2:Int) else default))))) else (if code < 27 then (if code < 23 then (if code < 21 then (if code < 20 then (if code == 19 then (-8:Int) else default) else (if code == 20 then (-1:Int) else default)) else (if code < 22 then (if code == 21 then (1:Int) else default) else (if code == 22 then (-1:Int) else default))) else (if code < 25 then (if code < 24 then (if code == 23 then (-1:Int) else default) else (if code == 24 then (3:Int) else default)) else (if code < 26 then (if code == 25 then (1:Int) else default) else (if code == 26 then (3:Int) else default)))) else (if code < 31 then (if code < 29 then (if code < 28 then (if code == 27 then (3:Int) else default) else (if code == 28 then (-2:Int) else default)) else (if code < 30 then (if code == 29 then (-6:Int) else default) else (if code == 30 then (-3:Int) else default))) else (if code < 34 then (if code < 33 then (if code == 31 then (-6:Int) else default) else (if code == 33 then (6:Int) else default)) else (if code < 35 then (if code == 34 then (-3:Int) else default) else (if code < 36 then (if code == 35 then (6:Int) else default) else (if code == 36 then (8:Int) else default))))))
private def f2 (code : Nat) : Int := if code < 19 then (if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (105:Int) else default) else (if code == 2 then (-15:Int) else default)) else (if code < 4 then (if code == 3 then (-91:Int) else default) else (if code == 4 then (-15:Int) else default))) else (if code < 7 then (if code < 6 then (if code == 5 then (-52:Int) else default) else (if code == 6 then (49:Int) else default)) else (if code < 8 then (if code == 7 then (-91:Int) else default) else (if code < 9 then (if code == 8 then (49:Int) else default) else (if code == 9 then (33:Int) else default))))) else (if code < 14 then (if code < 12 then (if code < 11 then (if code == 10 then (-79:Int) else default) else (if code == 11 then (-5:Int) else default)) else (if code < 13 then (if code == 12 then (16:Int) else default) else (if code == 13 then (-5:Int) else default))) else (if code < 16 then (if code < 15 then (if code == 14 then (-24:Int) else default) else (if code == 15 then (10:Int) else default)) else (if code < 17 then (if code == 16 then (16:Int) else default) else (if code < 18 then (if code == 17 then (10:Int) else default) else (if code == 18 then (59:Int) else default)))))) else (if code < 28 then (if code < 23 then (if code < 21 then (if code < 20 then (if code == 19 then (1:Int) else default) else (if code == 20 then (4:Int) else default)) else (if code < 22 then (if code == 21 then (30:Int) else default) else (if code == 22 then (4:Int) else default))) else (if code < 25 then (if code < 24 then (if code == 23 then (16:Int) else default) else (if code == 24 then (13:Int) else default)) else (if code < 26 then (if code == 25 then (30:Int) else default) else (if code < 27 then (if code == 26 then (13:Int) else default) else (if code == 27 then (-128:Int) else default))))) else (if code < 32 then (if code < 30 then (if code < 29 then (if code == 28 then (-32:Int) else default) else (if code == 29 then (31:Int) else default)) else (if code < 31 then (if code == 30 then (-21:Int) else default) else (if code == 31 then (31:Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (-30:Int) else default) else (if code == 33 then (-23:Int) else default)) else (if code < 35 then (if code == 34 then (-21:Int) else default) else (if code < 36 then (if code == 35 then (-23:Int) else default) else (if code == 36 then (59:Int) else default))))))
private def f3 (code : Nat) : Int := if code < 19 then (if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-95:Int) else default) else (if code == 2 then (-28:Int) else default)) else (if code < 4 then (if code == 3 then (-25:Int) else default) else (if code == 4 then (-28:Int) else default))) else (if code < 7 then (if code < 6 then (if code == 5 then (-21:Int) else default) else (if code == 6 then (17:Int) else default)) else (if code < 8 then (if code == 7 then (-25:Int) else default) else (if code < 9 then (if code == 8 then (17:Int) else default) else (if code == 9 then (128:Int) else default))))) else (if code < 14 then (if code < 12 then (if code < 11 then (if code == 10 then (5:Int) else default) else (if code == 11 then (2:Int) else default)) else (if code < 13 then (if code == 12 then (-50:Int) else default) else (if code == 13 then (2:Int) else default))) else (if code < 16 then (if code < 15 then (if code == 14 then (-11:Int) else default) else (if code == 15 then (50:Int) else default)) else (if code < 17 then (if code == 16 then (-50:Int) else default) else (if code < 18 then (if code == 17 then (50:Int) else default) else (if code == 18 then (-1:Int) else default)))))) else (if code < 28 then (if code < 23 then (if code < 21 then (if code < 20 then (if code == 19 then (50:Int) else default) else (if code == 20 then (-33:Int) else default)) else (if code < 22 then (if code == 21 then (10:Int) else default) else (if code == 22 then (-33:Int) else default))) else (if code < 25 then (if code < 24 then (if code == 23 then (-91:Int) else default) else (if code == 24 then (17:Int) else default)) else (if code < 26 then (if code == 25 then (10:Int) else default) else (if code < 27 then (if code == 26 then (17:Int) else default) else (if code == 27 then (10:Int) else default))))) else (if code < 32 then (if code < 30 then (if code < 29 then (if code == 28 then (-35:Int) else default) else (if code == 29 then (43:Int) else default)) else (if code < 31 then (if code == 30 then (-12:Int) else default) else (if code == 31 then (43:Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (9:Int) else default) else (if code == 33 then (-13:Int) else default)) else (if code < 35 then (if code == 34 then (-12:Int) else default) else (if code < 36 then (if code == 35 then (-13:Int) else default) else (if code == 36 then (-72:Int) else default))))))
private def f4 (code : Nat) : Int := if code < 20 then (if code < 11 then (if code < 6 then (if code < 3 then (if code == 2 then (5:Int) else default) else (if code < 4 then (if code == 3 then (3:Int) else default) else (if code == 4 then (-5:Int) else default))) else (if code < 7 then (if code == 6 then (-2:Int) else default) else (if code < 8 then (if code == 7 then (-3:Int) else default) else (if code == 8 then (2:Int) else default)))) else (if code < 15 then (if code < 12 then (if code == 11 then (4:Int) else default) else (if code < 13 then (if code == 12 then (3:Int) else default) else (if code == 13 then (-4:Int) else default))) else (if code < 16 then (if code == 15 then (-1:Int) else default) else (if code < 17 then (if code == 16 then (-3:Int) else default) else (if code == 17 then (1:Int) else default))))) else (if code < 29 then (if code < 24 then (if code < 21 then (if code == 20 then (-5:Int) else default) else (if code < 22 then (if code == 21 then (3:Int) else default) else (if code == 22 then (5:Int) else default))) else (if code < 25 then (if code == 24 then (7:Int) else default) else (if code < 26 then (if code == 25 then (-3:Int) else default) else (if code == 26 then (-7:Int) else default)))) else (if code < 33 then (if code < 30 then (if code == 29 then (-3:Int) else default) else (if code < 31 then (if code == 30 then (-8:Int) else default) else (if code == 31 then (3:Int) else default))) else (if code < 34 then (if code == 33 then (-4:Int) else default) else (if code < 35 then (if code == 34 then (8:Int) else default) else (if code == 35 then (4:Int) else default)))))
private def f5 (code : Nat) : Int := if code < 18 then (if code < 9 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (1:Int) else default) else (if code == 2 then (2:Int) else default)) else (if code < 4 then (if code == 3 then (-2:Int) else default) else (if code == 4 then (2:Int) else default))) else (if code < 7 then (if code < 6 then (if code == 5 then (4:Int) else default) else (if code == 6 then (3:Int) else default)) else (if code < 8 then (if code == 7 then (-2:Int) else default) else (if code == 8 then (3:Int) else default)))) else (if code < 13 then (if code < 11 then (if code < 10 then (if code == 9 then (-3:Int) else default) else (if code == 10 then (3:Int) else default)) else (if code < 12 then (if code == 11 then (-4:Int) else default) else (if code == 12 then (-4:Int) else default))) else (if code < 15 then (if code < 14 then (if code == 13 then (-4:Int) else default) else (if code == 14 then (8:Int) else default)) else (if code < 16 then (if code == 15 then (-2:Int) else default) else (if code < 17 then (if code == 16 then (-4:Int) else default) else (if code == 17 then (-2:Int) else default)))))) else (if code < 28 then (if code < 22 then (if code < 20 then (if code < 19 then (if code == 18 then (8:Int) else default) else (if code == 19 then (-3:Int) else default)) else (if code < 21 then (if code == 20 then (-1:Int) else default) else (if code == 21 then (4:Int) else default))) else (if code < 25 then (if code < 23 then (if code == 22 then (-1:Int) else default) else (if code == 23 then (-3:Int) else default)) else (if code < 27 then (if code == 25 then (4:Int) else default) else (if code == 27 then (3:Int) else default)))) else (if code < 32 then (if code < 30 then (if code < 29 then (if code == 28 then (5:Int) else default) else (if code == 29 then (2:Int) else default)) else (if code < 31 then (if code == 30 then (2:Int) else default) else (if code == 31 then (2:Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (-1:Int) else default) else (if code == 33 then (-3:Int) else default)) else (if code < 35 then (if code == 34 then (2:Int) else default) else (if code < 36 then (if code == 35 then (-3:Int) else default) else (if code == 36 then (-2:Int) else default))))))
def factors : Factors := [(1467918,f0),(16035769,f1),(52739,f2),(226572,f3),(42776599,f4),(129816044,f5)]
private theorem row0 : ∀ y : Fin 37, table 0 y.val = dot factors 0 y.val := by decide +kernel
private theorem row1 : ∀ y : Fin 37, table 1 y.val = dot factors 1 y.val := by decide +kernel
private theorem row2 : ∀ y : Fin 37, table 2 y.val = dot factors 2 y.val := by decide +kernel
private theorem row3 : ∀ y : Fin 37, table 3 y.val = dot factors 3 y.val := by decide +kernel
private theorem row4 : ∀ y : Fin 37, table 4 y.val = dot factors 4 y.val := by decide +kernel
private theorem row5 : ∀ y : Fin 37, table 5 y.val = dot factors 5 y.val := by decide +kernel
private theorem row6 : ∀ y : Fin 37, table 6 y.val = dot factors 6 y.val := by decide +kernel
private theorem row7 : ∀ y : Fin 37, table 7 y.val = dot factors 7 y.val := by decide +kernel
private theorem row8 : ∀ y : Fin 37, table 8 y.val = dot factors 8 y.val := by decide +kernel
private theorem row9 : ∀ y : Fin 37, table 9 y.val = dot factors 9 y.val := by decide +kernel
private theorem row10 : ∀ y : Fin 37, table 10 y.val = dot factors 10 y.val := by decide +kernel
private theorem row11 : ∀ y : Fin 37, table 11 y.val = dot factors 11 y.val := by decide +kernel
private theorem row12 : ∀ y : Fin 37, table 12 y.val = dot factors 12 y.val := by decide +kernel
private theorem row13 : ∀ y : Fin 37, table 13 y.val = dot factors 13 y.val := by decide +kernel
private theorem row14 : ∀ y : Fin 37, table 14 y.val = dot factors 14 y.val := by decide +kernel
private theorem row15 : ∀ y : Fin 37, table 15 y.val = dot factors 15 y.val := by decide +kernel
private theorem row16 : ∀ y : Fin 37, table 16 y.val = dot factors 16 y.val := by decide +kernel
private theorem row17 : ∀ y : Fin 37, table 17 y.val = dot factors 17 y.val := by decide +kernel
private theorem row18 : ∀ y : Fin 37, table 18 y.val = dot factors 18 y.val := by decide +kernel
private theorem row19 : ∀ y : Fin 37, table 19 y.val = dot factors 19 y.val := by decide +kernel
private theorem row20 : ∀ y : Fin 37, table 20 y.val = dot factors 20 y.val := by decide +kernel
private theorem row21 : ∀ y : Fin 37, table 21 y.val = dot factors 21 y.val := by decide +kernel
private theorem row22 : ∀ y : Fin 37, table 22 y.val = dot factors 22 y.val := by decide +kernel
private theorem row23 : ∀ y : Fin 37, table 23 y.val = dot factors 23 y.val := by decide +kernel
private theorem row24 : ∀ y : Fin 37, table 24 y.val = dot factors 24 y.val := by decide +kernel
private theorem row25 : ∀ y : Fin 37, table 25 y.val = dot factors 25 y.val := by decide +kernel
private theorem row26 : ∀ y : Fin 37, table 26 y.val = dot factors 26 y.val := by decide +kernel
private theorem row27 : ∀ y : Fin 37, table 27 y.val = dot factors 27 y.val := by decide +kernel
private theorem row28 : ∀ y : Fin 37, table 28 y.val = dot factors 28 y.val := by decide +kernel
private theorem row29 : ∀ y : Fin 37, table 29 y.val = dot factors 29 y.val := by decide +kernel
private theorem row30 : ∀ y : Fin 37, table 30 y.val = dot factors 30 y.val := by decide +kernel
private theorem row31 : ∀ y : Fin 37, table 31 y.val = dot factors 31 y.val := by decide +kernel
private theorem row32 : ∀ y : Fin 37, table 32 y.val = dot factors 32 y.val := by decide +kernel
private theorem row33 : ∀ y : Fin 37, table 33 y.val = dot factors 33 y.val := by decide +kernel
private theorem row34 : ∀ y : Fin 37, table 34 y.val = dot factors 34 y.val := by decide +kernel
private theorem row35 : ∀ y : Fin 37, table 35 y.val = dot factors 35 y.val := by decide +kernel
private theorem row36 : ∀ y : Fin 37, table 36 y.val = dot factors 36 y.val := by decide +kernel
private theorem rows : ∀ x y : Fin 37, table x.val y.val=dot factors x.val y.val
  | ⟨0,_⟩ => row0
  | ⟨1,_⟩ => row1
  | ⟨2,_⟩ => row2
  | ⟨3,_⟩ => row3
  | ⟨4,_⟩ => row4
  | ⟨5,_⟩ => row5
  | ⟨6,_⟩ => row6
  | ⟨7,_⟩ => row7
  | ⟨8,_⟩ => row8
  | ⟨9,_⟩ => row9
  | ⟨10,_⟩ => row10
  | ⟨11,_⟩ => row11
  | ⟨12,_⟩ => row12
  | ⟨13,_⟩ => row13
  | ⟨14,_⟩ => row14
  | ⟨15,_⟩ => row15
  | ⟨16,_⟩ => row16
  | ⟨17,_⟩ => row17
  | ⟨18,_⟩ => row18
  | ⟨19,_⟩ => row19
  | ⟨20,_⟩ => row20
  | ⟨21,_⟩ => row21
  | ⟨22,_⟩ => row22
  | ⟨23,_⟩ => row23
  | ⟨24,_⟩ => row24
  | ⟨25,_⟩ => row25
  | ⟨26,_⟩ => row26
  | ⟨27,_⟩ => row27
  | ⟨28,_⟩ => row28
  | ⟨29,_⟩ => row29
  | ⟨30,_⟩ => row30
  | ⟨31,_⟩ => row31
  | ⟨32,_⟩ => row32
  | ⟨33,_⟩ => row33
  | ⟨34,_⟩ => row34
  | ⟨35,_⟩ => row35
  | ⟨36,_⟩ => row36
  | ⟨n+37,h⟩ => by omega
theorem exactValue (x y : Nat) : value x y = dot factors (idx x).val (idx y).val := rows (idx x) (idx y)

end CH.CompromiseGeneric.Compact.n51_d17_h18_r3.G15
