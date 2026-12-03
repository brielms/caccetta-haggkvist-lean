import checkpoints.compromise_generic_20261201.cg_UpperRay
import checkpoints.compromise_generic_20261201.cg_ParallelRays
import checkpoints.compromise_generic_20261201.cg_InductiveRungs
import checkpoints.compromise_generic_20261201.rays.n39_d13_h16_rpooled_direction_3001_2001_4001

namespace CH.CompromiseGeneric
open CH.CompromiseSeven PairMoment BudgetTable Rays.d13_h16_step3_4

/-- The numerical certificate covers the whole sector, even before a graph is supplied. -/
theorem pooled_upper_cone {d h z : ℕ} (upper : 3*h+4≤4*d)
    (partition : 1+d+z+h=3*d) (sector : 4001*d ≤ 3001*h+3997) :
    LeanCH.BR.MaximumExclusion.Pooled d h z := by
  let s := 4*d-3*h-4
  let t := h-d-3-1000*s
  have dform : d=13+s*3001+t*3 := by dsimp [s,t]; omega
  have hform : h=16+s*4001+t*4 := by dsimp [s,t]; omega
  have zform : z=9+s*2001+t*2 := by omega
  apply Or.inr
  refine ⟨weights,factors,?_⟩
  have frame : (⟨d,h,z,z,false⟩ : Shape) = ray (13+s*3001) (9+s*2001) (16+s*4001) 3 2 4 t := by
    unfold ray
    congr 1
  rw [frame]
  have admitted : admit shape = admit ⟨4,4,4,4,false⟩ :=
    same_admission (by decide : 4≤13) (by decide : 4≤9) (by decide : 4≤16)
      (by decide) (by decide) (by decide)
  have first : ∀ p : Fin 256, FullFour.checkPalette (netSlope 3001 2001 4001 weights gram)
      (admit ⟨4,4,4,4,false⟩) p.val = true := by
    simpa only [direction_3001_2001_4001,cachedGram_eq,admitted] using checked_direction_3001_2001_4001
  have eq : difference = netSlope 3 2 4 weights gram := by
    funext a b c v ab ac av bc bv cv
    exact net_difference (d:=13) (z:=9) (h:=16) (dd:=3) (dz:=2) (dh:=4) (by decide) (by decide) (by decide) ..
  have second : ∀ p : Fin 256, FullFour.checkPalette (netSlope 3 2 4 weights gram)
      (admit ⟨4,4,4,4,false⟩) p.val = true := by
    simpa only [eq,admitted] using checkedSlope
  exact two_directions (d:=13) (z:=9) (h:=16) (dx:=3001) (zx:=2001) (hx:=4001)
    (dy:=3) (zy:=2) (hy:=4) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) weights gram checked first second s t

/-- Sharpen the maximum-indegree bound uniformly at every top order n=3d,
d≥13. The small-set test is inherited from the lower triangle rungs. -/
theorem indegree_upper_cone {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop}
    [DecidableRel A] {d : ℕ} (_floor : 13≤d) (order : Fintype.card V = 3*d)
    (loops : ∀ u, ¬A u u) (digon : ∀ u v, A u v → ¬A v u)
    (triangle : ∀ u v w, A u v → A v w → ¬A w u)
    (regular : ∀ u, (outN A u).card = d) (small : SmallUpTo A d) (u : V) :
    3001*(inN A u).card+3997 < 4001*d := by
  let _ : Nonempty V := ⟨u⟩
  obtain ⟨y,largest,_,upper⟩ := MaxRoot.exists_max_root loops digon triangle d (by omega) regular small
  have at_u := largest u
  by_contra fail
  have sizes := MaxRoot.partition_sizes loops digon y
  have rows := regular y
  rcases pooled_upper_cone (d:=d) (h:=(inN A y).card) (z:=(MaxRoot.neutral A y).card)
    (by omega) (by omega) (by omega) with ⟨w,valid⟩ | ⟨w,f,valid⟩
  · apply MaxRoot.excludes_root loops digon triangle d regular small y largest (by omega) false w
    simpa only [MaxRoot.rootShape,MaxRoot.mark_pooled,regular] using valid
  · apply MaxRoot.excludes_root_squares loops digon triangle d regular small y largest (by omega) false w f
    simpa only [MaxRoot.rootShape,MaxRoot.mark_pooled,regular] using valid

end CH.CompromiseGeneric

namespace LeanCH.BR.MaximumExclusion
open CH.CompromiseGeneric CofinalDegrees

/-- Only the maximum indegrees below the uniform bound require new certificates. -/
theorem rung_below_upper_cone {d : ℕ} (floor : 13≤d)
    (previous : ∀ k, 0<k → k≤(d-1)/3+1 → Rung 3 k)
    (remaining : ∀ h z, d<h → 3*h+4≤4*d → 1+d+z+h=3*d →
      3001*h+3997 < 4001*d → Pooled d h z) : Rung 3 d := by
  apply rung_of_pooled_prefix (by omega) previous
  intro h z rich upper partition
  by_cases low : 3001*h+3997 < 4001*d
  · exact remaining h z rich (by omega) partition low
  · exact pooled_upper_cone (by omega) partition (by omega)

end LeanCH.BR.MaximumExclusion

/-- info: 'CH.CompromiseGeneric.indegree_upper_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.indegree_upper_cone

/-- info: 'LeanCH.BR.MaximumExclusion.rung_below_upper_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.MaximumExclusion.rung_below_upper_cone
