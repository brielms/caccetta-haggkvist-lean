import checkpoints.compromise_generic_20261201.cg_SectorCoordinates
import checkpoints.compromise_generic_20261201.cg_InductiveRungs
import checkpoints.compromise_generic_20261201.cones.c10_13.n39_d13_h16_rpooled_checks
import checkpoints.compromise_generic_20261201.cones.c10_13.n39_d13_h16_rpooled_direction_3_2_4
import checkpoints.compromise_generic_20261201.cones.c10_13.n39_d13_h16_rpooled_direction_10_7_13

namespace CH.CompromiseGeneric
open BudgetTable PairMoment CH.CompromiseSeven Cones.C10H13

/-- The integer certificate covers the complete sector up to the packing bound. -/
theorem pooled_thirteen_tenths {d h z : ℕ} (upper : 3*h+4≤4*d)
    (part : 1+d+z+h=3*d) (sector : 13*d≤10*h+9) : LeanCH.BR.MaximumExclusion.Pooled d h z := by
  let x := d-13
  let y := h-16
  have dx : d=13+x := by dsimp [x]; omega
  have hy : h=16+y := by dsimp [y]; omega
  have inc : 3*y≤4*x := by omega
  have start : (4*3+1)*x≤(3*3+1)*y := by omega
  have zn : z=9+(2*x-y) := by omega
  have adm : admit shape=admit ⟨4,4,4,4,false⟩ :=
    same_admission (by decide : 4≤13) (by decide : 4≤9) (by decide : 4≤16) (by decide) (by decide) (by decide)
  apply Or.inr
  refine ⟨weights,factors,?_⟩
  rw [dx,hy,zn]
  apply checked_sector (d:=13) (z:=9) (h:=16) (k:=3) (by decide) (by decide) (by decide) (by decide)
    inc start weights gram checked
  · simpa only [←adm] using checked_direction_10_7_13
  · simpa only [←adm] using checked_direction_3_2_4

/-- Excluding upward-closed sets of maximum indegrees bounds every vertex. -/
theorem indegrees_outside {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop}
    [DecidableRel A] {d n : ℕ} (pos : 0<d) (room : 5≤n) (order : Fintype.card V=n)
    (loops : ∀ u, ¬A u u) (di : ∀ u v, A u v → ¬A v u)
    (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (reg : ∀ u, (outN A u).card=d) (small : SmallUpTo A d)
    (bad : ℕ → Prop) (up : ∀ a b, a≤b → bad a → bad b)
    (deny : ∀ h z, 3*h+5*d+4≤3*n → 1+d+z+h=n → bad h → LeanCH.BR.MaximumExclusion.Pooled d h z)
    (u : V) : ¬bad (inN A u).card := by
  let _ : Nonempty V := ⟨u⟩
  obtain ⟨y,largest,_,upper⟩ := MaxRoot.exists_max_root loops di tri d pos reg small
  intro h
  have parts := MaxRoot.partition_sizes loops di y
  have deg := reg y
  rcases deny (inN A y).card (MaxRoot.neutral A y).card (by omega) (by omega) (up _ _ (largest u) h)
    with ⟨w,valid⟩ | ⟨w,f,valid⟩
  · apply MaxRoot.excludes_root loops di tri d reg small y largest (by omega) false w
    simpa only [MaxRoot.rootShape,MaxRoot.mark_pooled,reg] using valid
  · apply MaxRoot.excludes_root_squares loops di tri d reg small y largest (by omega) false w f
    simpa only [MaxRoot.rootShape,MaxRoot.mark_pooled,reg] using valid

/-- Every indegree h has 10h+9 < 13d. Only the small-set test is needed
from lower degrees. -/
theorem indegree_thirteen_tenths {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop}
    [DecidableRel A] {d : ℕ} (two : 2≤d) (order : Fintype.card V=3*d)
    (loops : ∀ u, ¬A u u) (di : ∀ u v, A u v → ¬A v u)
    (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (reg : ∀ u, (outN A u).card=d) (small : SmallUpTo A d) (u : V) :
    10*(inN A u).card+9 < 13*d := by
  apply Nat.lt_of_not_ge
  apply indegrees_outside (by omega) (by omega) order loops di tri reg small (fun h => 13*d≤10*h+9) _ _ u
  · intro a b ab ha; omega
  · intro h z upper part bad; exact pooled_thirteen_tenths (by omega) part bad

end CH.CompromiseGeneric

/-- info: 'CH.CompromiseGeneric.indegree_thirteen_tenths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.indegree_thirteen_tenths
