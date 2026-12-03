import checkpoints.compromise_generic_20261201.cg_CofinalDegrees
import checkpoints.compromise_generic_20261201.cg_OrderExtension

namespace LeanCH.BR.CofinalDegrees
open Finset BRq2

/-- A degree theorem at one order. Adjoining sources gives every smaller positive order. -/
def Top (q D N : ℕ) : Prop :=
  ∀ G : CH.Digraph, CH.Loopless G N → CH.MinOutdegreeAtLeast G N D →
    CH.HasDirectedCycleAtMost G N q

/-- A single checked order suffices if it contains the substituted graph. -/
theorem of_top_block {q d D N s : ℕ} (qp : 0 < q)
    (room : q*d*(q*s+1) ≤ N) (enough : D ≤ d*(q*s+1)+s) (top : Top q D N) : Rung q d := by
  intro n np nd G loops degree
  by_contra missing
  have free := quotient_free (qfree_of_noShort loops missing) s
  have pos := Nat.mul_pos np (Nat.zero_lt_succ (q*s))
  have bound := (Nat.mul_le_mul_right (q*s+1) nd).trans room
  apply ShenReachTransition.no_cycle_of_free free
  apply CH.CompromiseGeneric.OrderExtension.of_top_order pos bound top
  · intro v hv
    cases edge : graph G q s v v with
    | false => rfl
    | true => exact False.elim (free v 1 (by decide) qp (.step (mem_range.mpr hv) edge (.refl v)))
  · exact raised_degree qp loops degree enough

/-- A sublinear shortfall in the order cutoff is enough, even along a subsequence
of degrees. The precision and the starting degree may be prescribed independently. -/
theorem of_asymptotic_orders {q : ℕ} (qp : 0 < q)
    (approach : ∀ L B : ℕ, ∃ D N : ℕ, B ≤ D ∧ L*(q*D-N) ≤ D ∧ Top q D N)
    {d : ℕ} : Rung q d := by
  let a := d*q+1
  have ap : 0 < a := Nat.zero_lt_succ _
  have da : d ≤ a := by
    have := Nat.mul_le_mul_left d qp
    dsimp [a]; omega
  obtain ⟨D,N,large,prec,top⟩ := approach (2*a) (d+a*(2*a+4))
  let t := (D-d)/a
  have tall : 2*a+4 ≤ t := (Nat.le_div_iff_mul_le ap).mpr (by rw [Nat.mul_comm]; omega)
  have rem := Nat.mod_lt (D-d) ap
  have div := Nat.mod_add_div (D-d) a
  change (D-d)%a+a*t=D-d at div
  have below : D < a*(t+2) := by rw [Nat.mul_add]; omega
  let loss := q*D-N
  have small : 2*loss < t+2 := by
    apply (Nat.mul_lt_mul_left ap).mp
    calc
      a*(2*loss) = (2*a)*loss := by ring
      _ ≤ D := prec
      _ < a*(t+2) := below
  have pay : d*(q*(t+1)+1)+loss ≤ D := by
    have eq : d*(q*(t+1)+1)+(t+1) = d+a*t+a := by dsimp [a]; ring
    omega
  have enough : D ≤ d*(q*(t+1)+1)+(t+1) := by
    have eq : d*(q*(t+1)+1)+(t+1) = d+a*t+a := by dsimp [a]; ring
    omega
  apply of_top_block (s:=t+1) qp _ enough top
  have scaled := Nat.mul_le_mul_left q pay
  rw [Nat.mul_add,← Nat.mul_assoc] at scaled
  have pays : loss ≤ q*loss := by
    simpa using Nat.mul_le_mul_right loss qp
  dsimp [loss] at pays scaled
  omega

end LeanCH.BR.CofinalDegrees

/-- info: 'LeanCH.BR.CofinalDegrees.of_asymptotic_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CofinalDegrees.of_asymptotic_orders
