import checkpoints.direct_capstone.DirectCH.MixDual
import checkpoints.direct_capstone.DirectCH.FrameExit

/-! # Four open walks can succeed even when stationarity and every single arc fail -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone
namespace TwentyEight

abbrev V := Fin 28

def rows : V → ℕ := ![3986,3972,4056,4081,65312,65346,65409,65296,1044992,1045504,1046528,1044736,16719872,16728064,16744448,16715776,267517952,267649024,267911168,267452416,253755407,255852559,260046863,252706831,33554687,67109119,134217983,16777471]
def edge (i j : V) : Prop := (rows i).testBit j.val = true
instance : DecidableRel edge := fun i j => inferInstanceAs (Decidable ((rows i).testBit j.val = true))


def weight : V → ℤ :=
  ![133840,169288,234976,135576,127904,104608,0,58016,73564,73564,73564,73564,
    66354,66354,66354,66354,54433,54433,54433,54433,18926,18926,18926,18926,
    51294,51294,51294,51294]
def price : V → ℤ :=
  ![298636,325404,231212,227740,24340,153700,198836,70932,-31484,-31484,-31484,-31484,
    96944,96944,96944,96944,-71834,-71834,-71834,-71834,0,0,0,0,
    -80200,-80200,-80200,-80200]

set_option maxHeartbeats 6000000 in
theorem free : IsQFree edge 3 := by
  have l : ∀ i, ¬edge i i := by decide +kernel
  have d : ∀ i j, edge i j → ¬edge j i := by decide +kernel
  have t : ∀ i j k, edge i j → edge j k → ¬edge k i := by decide +kernel
  intro k hk le i walk
  interval_cases k
  · obtain ⟨j,a,rfl⟩ := walk
    exact l _ a
  · obtain ⟨j,a,z,b,e⟩ := walk
    change z = i at e
    subst z
    exact d i j a b
  obtain ⟨j,a,z,b,x,c,e⟩ := walk
  change x = i at e
  subst x
  exact t i j z a b c

set_option maxHeartbeats 6000000 in
theorem complete : ShortReturnComplete edge 3 := by
  have full : ∀ i j, edge j i ∨ i = j ∨ edge i j ∨ ∃ k, edge i k ∧ edge k j := by
    decide +kernel
  intro i j
  rcases full i j with e | e | e | ⟨k,a,b⟩
  · exact .inl e
  · exact .inr ⟨0,by decide,e⟩
  · exact .inr ⟨1,by decide,j,e,rfl⟩
  exact .inr ⟨2,by decide,k,a,j,b,rfl⟩



set_option maxHeartbeats 6000000 in
theorem covered : ArcCore.Covered edge := by
  unfold ArcCore.Covered
  decide +kernel

set_option maxHeartbeats 13000000 in
theorem blocked : ¬Stationary edge := by
  exact no_stationary free weight price (by decide +kernel) (by decide +kernel)

/-- The paths run from row four down to row zero. -/
def route (i : Fin 4) : ℕ → V
  | 0 => ![4,7,4,7] i
  | 1 => ![25,27,26,24] i
  | 2 => ![17,16,19,18] i
  | 3 => ![8,9,10,11] i
  | _ => 1

lemma valid : ∀ (i t : Fin 4), edge (route i (t.val + 1)) (route i t.val) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
lemma pay : ∀ x, (∑ i, walkCost edge 4 (route i) x) ≤ 0 := by
  decide +kernel

theorem paid : OpenDual edge 4 := by
  refine (open_iff_mix (by decide : 0 < 4)).mpr
    ⟨Fin 4,inferInstance,⟨fun _ => 1,route,fun _ => zero_le_one,
      fun i _ t ht => valid i ⟨t,ht⟩⟩,by norm_num,fun x => ?_⟩
  have h : ∑ i, (walkCost edge 4 (route i) x : ℝ) ≤ 0 := by exact_mod_cast pay x
  simpa using h

end TwentyEight

theorem four_without_stationarity :
    ∃ (D : Fin 28 → Fin 28 → Prop) (_ : DecidableRel D), IsQFree D 3 ∧
      ShortReturnComplete D 3 ∧ ArcCore.Covered D ∧ OpenDual D 4 ∧ ¬Stationary D :=
  ⟨TwentyEight.edge, inferInstance, TwentyEight.free, TwentyEight.complete,
    TwentyEight.covered, TwentyEight.paid, TwentyEight.blocked⟩

end
end LeanCH.DirectCapstone.SquareLift
