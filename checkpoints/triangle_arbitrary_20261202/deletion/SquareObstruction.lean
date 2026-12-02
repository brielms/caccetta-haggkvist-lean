import checkpoints.triangle_arbitrary_20261202.payment.SquareInduction
import checkpoints.triangle_arbitrary_20261202.payment.FourSupport
import checkpoints.compromise_generic_20261201.cg_OrderIndegrees

namespace CH.TrianglePayment.Square
open Finset CH.CompromiseSeven CH.CompromiseGeneric.MaxRoot CH.CompromiseGeneric
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- The uniform nine-sevenths certificate and the average indegree put an
upper bound on the order shortfall in any least-degree counterexample. -/
theorem shortfall_sevenths [Nonempty V] {d t : ℕ} (two : 2≤d) (order : Fintype.card V+t=3*d)
    (g : RowReplacement.Regular A d)
    (ih : ∀ (U : Finset V) (s : ℕ), U.Nonempty → 0<s → s<d →
      (∀ x∈U, s≤(outN A x∩U).card) → 3*s<U.card) : 7*t+5<2*d := by
  have small : SmallUpTo A d := by
    intro U live width
    by_contra! heavy
    have positive := card_pos.mpr live
    have result := ih U ((U.card-1)/3+1) live (by omega) (by omega) (fun u hu => heavy u hu)
    omega
  have lo (u : V) : ¬A u u := fun h => g.digon _ _ h h
  obtain ⟨y,_,large,_⟩ := exists_max_root lo g.digon g.triangle d (by omega) g.degree small
  have bound := ParentExtension.indegree_at_order two (by omega) lo g.digon g.triangle g.degree small y
  omega

/-- The two bounds on the same shortfall exclude the marked square at every
order, with just the usual lower-degree induction on induced sets. -/
theorem no_balanced_square {d t : ℕ} (pos : 0<d) (order : Fintype.card V+t=3*d)
    (g : RowReplacement.Regular A d) (m : Fin 4 → V) (inj : Function.Injective m)
    (cycle : ∀ i j, A (m i) (m j) ↔ i+1=j) (floor : ∀ i, (inN A (m i)).card+t+1=d)
    (cover : ∀ x, ∃ i, A (m i) x)
    (balance : ∀ x, (∑ i, if A (m i) x then (1:ℕ) else 0)=
      ∑ i, if x∈neutral A (m i) then (1:ℕ) else 0)
    (ih : ∀ (U : Finset V) (s : ℕ), U.Nonempty → 0<s → s<d →
      (∀ x∈U, s≤(outN A x∩U).card) → 3*s<U.card) : False := by
  let nonempty : Nonempty V := ⟨m 0⟩
  have entering : 0<(inN A (m 0)).card := card_pos.mpr ⟨m 3,(mem_inN ..).mpr ((cycle 3 0).mpr rfl)⟩
  have f := floor 0
  have upper := shortfall_sevenths (by omega : 2≤d) order g ih
  have lower := balanced_square_seven pos order g m inj cycle floor cover balance ih
  omega

/-- At every order in the triangle range, smaller-degree induction forces
at least five full neutral rows on the tight indegree floor, if this floor
holds throughout an outgoing-closed minimal host. -/
theorem five_full_rows_under_induction [Nonempty V] {d t : ℕ} (g : RowReplacement.Regular A d)
    (pos : 0<d) (order : Fintype.card V+t=3*d)
    (floor : ∀ u, d≤(inN A u).card+t+1)
    (irreducible : ∀ K : Finset V, K.Nonempty → (∀ v∈K, ∀ x, A v x → x∈K) → K=univ)
    (ih : ∀ (U : Finset V) (s : ℕ), U.Nonempty → 0<s → s<d →
      (∀ x∈U, s≤(outN A x∩U).card) → 3*s<U.card) :
    5≤(univ.filter fun u => (inN A u).card+t+1=d ∧ second A u=neutral A u).card :=
  five_tight_rows_of_exclusion g pos order floor irreducible (fun m inj cycle floors cover balance =>
    no_balanced_square pos order g m inj cycle floors cover balance ih)

end CH.TrianglePayment.Square

/-- info: 'CH.TrianglePayment.Square.shortfall_sevenths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.Square.shortfall_sevenths
/-- info: 'CH.TrianglePayment.Square.no_balanced_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.Square.no_balanced_square
/-- info: 'CH.TrianglePayment.Square.five_full_rows_under_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.Square.five_full_rows_under_induction
