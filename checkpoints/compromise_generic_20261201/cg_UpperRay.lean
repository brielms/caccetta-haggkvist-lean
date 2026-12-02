import checkpoints.compromise_generic_20261201.cg_ScoreInterpolation
import checkpoints.compromise_generic_20261201.cg_RootSquares
import checkpoints.compromise_generic_20261201.rays.n39_d13_h16_rpooled_checks
import checkpoints.compromise_generic_20261201.rays.n39_d13_h16_rpooled_slope

namespace CH.CompromiseGeneric
open CH.CompromiseSeven PairMoment

/-- Exclude saturation of the maximum-indegree budget at all orders 39+9t
with degree 13+3t. The only lower-degree input is the small-set head theorem. -/
theorem no_maximum_on_upper_ray {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop}
    [DecidableRel A] (t : ℕ) (order : Fintype.card V = 39+9*t)
    (loops : ∀ u, ¬A u u) (digon : ∀ u v, A u v → ¬A v u)
    (triangle : ∀ u v w, A u v → A v w → ¬A w u)
    (regular : ∀ u, (outN A u).card = 13+3*t) (small : SmallUpTo A (13+3*t))
    (y : V) (largest : ∀ u, (inN A u).card ≤ (inN A y).card) :
    (inN A y).card ≠ 16+4*t := by
  intro h
  have sizes := MaxRoot.partition_sizes loops digon y
  have counts := regular y
  have z : (MaxRoot.neutral A y).card = 9+2*t := by omega
  apply MaxRoot.excludes_root_squares loops digon triangle (13+3*t) regular small y largest (by omega) false
    Rays.d13_h16_step3_4.weights Rays.d13_h16_step3_4.factors
  have shape : MaxRoot.rootShape A y false = ray 13 9 16 3 2 4 t := by
    simp only [MaxRoot.rootShape,MaxRoot.mark_pooled,regular,h,z,ray,Nat.mul_comm t]
  rw [shape]
  exact all_checks (d := 13) (z := 9) (h := 16) (dd := 3) (dz := 2) (dh := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    Rays.d13_h16_step3_4.weights Rays.d13_h16_step3_4.gram
    Rays.d13_h16_step3_4.checked Rays.d13_h16_step3_4.checkedSlope t

end CH.CompromiseGeneric

/-- info: 'CH.CompromiseGeneric.no_maximum_on_upper_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.no_maximum_on_upper_ray
