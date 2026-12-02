import checkpoints.triangle_arbitrary_20261202.payment.SquareBridge

namespace CH.TrianglePayment.Square
open Finset CH.CompromiseSeven CH.CompromiseGeneric.MaxRoot CH.CompromiseGeneric

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Extract the double-hit class and its opposite-hit subclass from four marked graph vertices. -/
theorem balanced_square_induced_classes {d t : ℕ} (pos : 0<d) (order : Fintype.card V+t=3*d)
    (g : RowReplacement.Regular A d) (m : Fin 4 → V) (inj : Function.Injective m)
    (cycle : ∀ i j, A (m i) (m j) ↔ i+1=j) (floor : ∀ i, (inN A (m i)).card+t+1=d)
    (cover : ∀ x, ∃ i, A (m i) x)
    (balance : ∀ x, (∑ i, if A (m i) x then (1:ℕ) else 0)=
      ∑ i, if x∈neutral A (m i) then (1:ℕ) else 0)
    : ∃ F E : Finset V, F.card=d+t ∧ (∀ x∈F, F.card+2≤2*(outN A x∩F).card+E.card) ∧
      E⊆F ∧ (∀ x∈E, outN A x⊆F) ∧ 3*(d+t)+E.card*E.card≤2*E.card*(t+1) := by
  classical
  obtain ⟨f,heads,h,b,noRoot,noTri⟩ := balanced_square_profile g m inj cycle floor cover balance
  exact ⟨_,_,profile_opposite_capacity pos order g.digon g.degree f heads h b noRoot noTri⟩

/-- Applying smaller-degree triangle induction to the double-hit and opposite-hit classes gives
a linear exclusion band for every balanced four-cycle on the actual graph. -/
theorem balanced_square_seven {d t : ℕ} (pos : 0<d) (order : Fintype.card V+t=3*d)
    (g : RowReplacement.Regular A d) (m : Fin 4 → V) (inj : Function.Injective m)
    (cycle : ∀ i j, A (m i) (m j) ↔ i+1=j) (floor : ∀ i, (inN A (m i)).card+t+1=d)
    (cover : ∀ x, ∃ i, A (m i) x)
    (balance : ∀ x, (∑ i, if A (m i) x then (1:ℕ) else 0)=
      ∑ i, if x∈neutral A (m i) then (1:ℕ) else 0)
    (ih : ∀ (U : Finset V) (s : ℕ), U.Nonempty → 0<s → s<d →
      (∀ x∈U, s≤(outN A x∩U).card) → 3*s<U.card) : 2*d+12<7*t := by
  classical
  obtain ⟨F,E,size,rows,sub,stay,paid⟩ := balanced_square_induced_classes pos order g m inj cycle floor cover balance
  have entering : 0<(inN A (m 0)).card := card_pos.mpr ⟨m 3,(mem_inN ..).mpr ((cycle 3 0).mpr rfl)⟩
  have f₀ := floor 0
  have low (U : Finset V) (ne : U.Nonempty) (sz : U.card≤F.card) :
      ∃ x∈U, 3*(outN A x∩U).card<U.card := by
    have positive := card_pos.mpr ne
    by_contra! heavy
    have result := ih U ((U.card+2)/3) ne (by omega) (by omega) (fun x hx => by have := heavy x hx; omega)
    omega
  obtain ⟨x,hx,smallF⟩ := low F (card_pos.mp (by omega)) (le_refl _)
  have more := rows x hx
  have nonempty : E.Nonempty := by
    apply card_pos.mp
    by_contra! z
    have zero : E.card=0 := by omega
    rw [zero] at paid
    simp at paid
    omega
  obtain ⟨y,hy,smallE⟩ := low E nonempty (card_le_card sub)
  have escape : outN A y \ E ⊆ F \ E := fun _ h =>
    mem_sdiff.mpr ⟨stay y hy (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have cap := card_le_card escape
  have split := card_sdiff_add_card_inter (outN A y) E
  have region := card_sdiff_add_card_eq_card sub
  rw [g.degree] at split
  omega

/-- Applying smaller-degree triangle induction to the double-hit class gives
a linear exclusion band for every balanced four-cycle on the actual graph. -/
theorem balanced_square_linear {d t : ℕ} (pos : 0<d) (order : Fintype.card V+t=3*d)
    (g : RowReplacement.Regular A d) (m : Fin 4 → V) (inj : Function.Injective m)
    (cycle : ∀ i j, A (m i) (m j) ↔ i+1=j) (floor : ∀ i, (inN A (m i)).card+t+1=d)
    (cover : ∀ x, ∃ i, A (m i) x)
    (balance : ∀ x, (∑ i, if A (m i) x then (1:ℕ) else 0)=
      ∑ i, if x∈neutral A (m i) then (1:ℕ) else 0)
    (ih : ∀ (U : Finset V) (s : ℕ), U.Nonempty → 0<s → s<d →
      (∀ x∈U, s≤(outN A x∩U).card) → 3*s<U.card) : d<5*t := by
  have bound := balanced_square_seven pos order g m inj cycle floor cover balance ih
  omega

end CH.TrianglePayment.Square

/-- info: 'CH.TrianglePayment.Square.balanced_square_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.Square.balanced_square_linear

/-- info: 'CH.TrianglePayment.Square.balanced_square_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.Square.balanced_square_seven
