import checkpoints.compromise_generic_20261201.cg_UniversalSmall

namespace LeanCH.BR.MaximumExclusion
open CH.CompromiseGeneric CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Excluding each possible maximum above a threshold bounds every indegree,
including in any other regular graph on the same number of vertices. -/
theorem ceiling_of_pooled {N d b : ℕ} (g : RowReplacement.Regular A d) (order : Fintype.card V=N)
    (pos : 0<d) (room : 5≤N) (small : SmallUpTo A d)
    (tables : ∀ h z, 3*h+5*d+4≤3*N → 1+d+z+h=N → b<h → Pooled d h z) (u : V) : (inN A u).card≤b := by
  let _ : Nonempty V := ⟨u⟩
  have lo := fun x e => g.digon x x e e
  obtain ⟨y,largest,_,upper⟩ := MaxRoot.exists_max_root lo g.digon g.triangle d pos g.degree small
  by_contra! above
  have large := largest u
  have part := MaxRoot.partition_sizes lo g.digon y
  have out := g.degree y
  rcases tables (inN A y).card (MaxRoot.neutral A y).card (order ▸ upper) (by omega) (by omega : b<(inN A y).card) with ⟨w,h⟩|⟨w,f,h⟩
  · apply MaxRoot.excludes_root lo g.digon g.triangle d g.degree small y largest (by omega) false w
    simpa only [MaxRoot.rootShape,MaxRoot.mark_pooled,g.degree] using h
  · apply MaxRoot.excludes_root_squares lo g.digon g.triangle d g.degree small y largest (by omega) false w f
    simpa only [MaxRoot.rootShape,MaxRoot.mark_pooled,g.degree] using h

end LeanCH.BR.MaximumExclusion

/-- info: 'LeanCH.BR.MaximumExclusion.ceiling_of_pooled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.MaximumExclusion.ceiling_of_pooled
