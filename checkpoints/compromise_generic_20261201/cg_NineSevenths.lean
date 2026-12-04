import checkpoints.compromise_generic_20261201.cg_SectorCoordinates
import checkpoints.compromise_generic_20261201.cg_ThirteenTenths
import checkpoints.compromise_generic_20261201.cones.c7_9.n39_d13_h16_rpooled_checks
import checkpoints.compromise_generic_20261201.cones.c7_9.n39_d13_h16_rpooled_direction_3_2_4
import checkpoints.compromise_generic_20261201.cones.c7_9.n39_d13_h16_rpooled_direction_7_5_9

namespace CH.CompromiseGeneric
open BudgetTable PairMoment CH.CompromiseSeven Cones.C7H9

/-- The integer certificate covers the complete sector up to the packing bound. -/
theorem pooled_nine_sevenths {d h z : ℕ} (upper : 3*h+4≤4*d)
    (part : 1+d+z+h=3*d) (sector : 9*d≤7*h+5) : LeanCH.BR.MaximumExclusion.Pooled d h z := by
  let x := d-13
  let y := h-16
  have dx : d=13+x := by dsimp [x]; omega
  have hy : h=16+y := by dsimp [y]; omega
  have inc : 3*y≤4*x := by omega
  have start : (4*2+1)*x≤(3*2+1)*y := by omega
  have zn : z=9+(2*x-y) := by omega
  have adm : admit shape=admit ⟨4,4,4,4,false⟩ :=
    same_admission (by decide : 4≤13) (by decide : 4≤9) (by decide : 4≤16) (by decide) (by decide) (by decide)
  apply Or.inr
  refine ⟨weights,factors,?_⟩
  rw [dx,hy,zn]
  apply checked_sector (d:=13) (z:=9) (h:=16) (k:=2) (by decide) (by decide) (by decide) (by decide)
    inc start weights gram checked
  · simpa only [←adm] using checked_direction_7_5_9
  · simpa only [←adm] using checked_direction_3_2_4

/-- Every indegree h has 7h+5 < 9d. Only the small-set test is needed
from lower degrees. -/
theorem indegree_nine_sevenths {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop}
    [DecidableRel A] {d : ℕ} (two : 2≤d) (order : Fintype.card V=3*d)
    (loops : ∀ u, ¬A u u) (di : ∀ u v, A u v → ¬A v u)
    (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (reg : ∀ u, (outN A u).card=d) (small : SmallUpTo A d) (u : V) :
    7*(inN A u).card+5 < 9*d := by
  apply Nat.lt_of_not_ge
  apply indegrees_outside (by omega) (by omega) order loops di tri reg small (fun h => 9*d≤7*h+5) _ _ u
  · intro a b ab ha; omega
  · intro h z upper part bad; exact pooled_nine_sevenths (by omega) part bad

end CH.CompromiseGeneric

/-- info: 'CH.CompromiseGeneric.indegree_nine_sevenths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.indegree_nine_sevenths
