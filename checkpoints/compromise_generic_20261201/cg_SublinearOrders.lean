import checkpoints.compromise_generic_20261201.cg_AsymptoticOrders

namespace LeanCH.BR.CofinalDegrees

/-- For fixed d, enough relative accuracy at one sufficiently large degree
already implies the entire rung. The order shortfall e may grow with D. -/
theorem of_order_shortfall {q d D e : ℕ} (qp : 0<q)
    (small : (q*d+1)*(e+q*d*(q+1))≤q*D)
    (top : ∀ G : CH.Digraph, CH.Loopless G (q*D-e) →
      CH.MinOutdegreeAtLeast G (q*D-e) D → CH.HasDirectedCycleAtMost G (q*D-e) q) : Rung q d := by
  let a := q*d
  let t := D/(a+1)
  have rem : D%(a+1)+(a+1)*t=D := Nat.mod_add_div D (a+1)
  have lt := Nat.mod_lt D (Nat.zero_lt_succ a)
  have floor : (a+1)*t≤D := by omega
  have ceil : D≤(a+1)*(t+1) := calc
    _ = D%(a+1)+(a+1)*t := rem.symm
    _ ≤ (a+1)+(a+1)*t := Nat.add_le_add_right lt.le _
    _ = _ := by ring
  apply of_top_block (s:=t+1) qp _ _ top
  · change a*(q*(t+1)+1)≤q*D-e
    have budget : (a+1)*(e+a*(q+1))≤q*D := small
    have scaled : (a+1)*(a*(q*(t+1)+1)+e)≤(a+1)*(q*D) := calc
      _ = (a*q)*((a+1)*t)+(a+1)*(e+a*(q+1)) := by ring
      _ ≤ (a*q)*D+q*D := Nat.add_le_add (Nat.mul_le_mul_left _ floor) budget
      _ = _ := by ring
    have bound := Nat.le_of_mul_le_mul_left scaled (Nat.zero_lt_succ a)
    omega
  · calc
      D ≤ (a+1)*(t+1) := ceil
      _ ≤ (a+1)*(t+1)+d := Nat.le_add_right _ _
      _ = _ := by dsimp [a]; ring

/-- A sequence of top orders with sublinear shortfall from qD suffices for all
degrees. The integer formulation avoids choosing a rate or a sequence. -/
theorem of_shortfalls {q : ℕ} (qp : 0<q)
    (orders : ∀ K : ℕ, ∃ D e : ℕ, K*(e+1)≤D ∧ ∀ G : CH.Digraph,
      CH.Loopless G (q*D-e) → CH.MinOutdegreeAtLeast G (q*D-e) D → CH.HasDirectedCycleAtMost G (q*D-e) q)
    (d : ℕ) : Rung q d := by
  let a := q*d
  let c := a*(q+1)
  obtain ⟨D,e,rate,top⟩ := orders ((a+1)*(c+1))
  apply of_order_shortfall qp _ top
  change (a+1)*(e+c)≤q*D
  calc
    _ ≤ (a+1)*((c+1)*(e+1)) := Nat.mul_le_mul_left _ (by nlinarith only [Nat.zero_le (c*e)])
    _ = (a+1)*(c+1)*(e+1) := (Nat.mul_assoc ..).symm
    _ ≤ D := rate
    _ ≤ q*D := by simpa using Nat.mul_le_mul_right D (show 1≤q by omega)

end LeanCH.BR.CofinalDegrees

/-- info: 'LeanCH.BR.CofinalDegrees.of_shortfalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CofinalDegrees.of_shortfalls