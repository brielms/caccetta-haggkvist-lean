import checkpoints.compromise_generic_20261201.cg_ParentExtension
import checkpoints.compromise_generic_20261201.cg_NineSevenths

namespace CH.CompromiseGeneric.ParentExtension
open CH.CompromiseSeven

/-- The top-order upper bound holds at every smaller order with exactly one
unit of indegree subtracted for each missing vertex. -/
theorem indegree_at_order {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop}
    [DecidableRel A] {d : ℕ} (two : 2≤d) (order : Fintype.card V≤3*d)
    (lo : ∀ u, ¬A u u) (di : ∀ u v, A u v → ¬A v u)
    (tri : ∀ u v w, A u v → A v w → ¬A w u) (reg : ∀ u, (outN A u).card=d)
    (small : SmallUpTo A d) (y : V) : 7*(inN A y).card+12*d+5 < 7*Fintype.card V := by
  let k := 3*d-Fintype.card V
  have size : Fintype.card (V ⊕ Fin k)=3*d := by simp [Fintype.card_sum,k]; omega
  have hi := transfer (k:=k) lo di tri reg small (by omega) y (fun h => 7*h+5<9*d)
    (fun E _ l b t r s u => indegree_nine_sevenths (A:=E) two size l b t r s u)
  change 7*((inN A y).card+(3*d-Fintype.card V))+5<9*d at hi
  omega

/-- A pooled exclusion at a larger order rules out a whole range of smaller
orders when the old maximum indegree plus the number of new sources reaches
the certified range. -/
theorem exclude_by_padding {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop}
    [DecidableRel A] {d N k b : ℕ} (pos : 0<d) (room : 5≤N) (size : Fintype.card V+k=N)
    (lo : ∀ u, ¬A u u) (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (reg : ∀ u, (outN A u).card=d) (small : SmallUpTo A d) (y : V) (large : b≤(inN A y).card+k)
    (tables : ∀ h z, 3*h+5*d+4≤3*N → 1+d+z+h=N → b≤h → LeanCH.BR.MaximumExclusion.Pooled d h z) : False := by
  have total : Fintype.card (V ⊕ Fin k)=N := by simpa only [Fintype.card_sum,Fintype.card_fin] using size
  exact (transfer (k:=k) lo di tri reg small pos y (fun h => ¬b≤h) (fun E _ l b' t r s u =>
    indegrees_outside pos room total l b' t r s (fun h => b≤h) (fun _ _ le hb => hb.trans le) tables u)) large

end CH.CompromiseGeneric.ParentExtension

/-- info: 'CH.CompromiseGeneric.ParentExtension.indegree_at_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.ParentExtension.indegree_at_order
