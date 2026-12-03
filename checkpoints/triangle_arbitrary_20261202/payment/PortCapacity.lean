import checkpoints.compromise_eleven_20261201.el_NineReturns

namespace CH.TrianglePayment
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Given any collection of marked roots, a row can reach an external target
only if its supporting parents and that target's supporting heads are disjoint. -/
def exits (A : V → V → Prop) [DecidableRel A] (roots F : Finset V) (x : V) : Finset V :=
  (univ \ F).filter fun y => (y∉roots ∨ A x y) ∧ Disjoint (roots ∩ inN A x) (outN A y)

theorem outgoing_capacity (tri : ∀ a b c, A a b → A b c → ¬A c a)
    (roots F : Finset V) (x : V) :
    (outN A x).card≤(outN A x∩F).card+(exits A roots F x).card := by
  have sub : outN A x \ F ⊆ exits A roots F x := by
    intro y hy
    obtain ⟨hit,external⟩ := mem_sdiff.mp hy
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,external⟩,Or.inr ((mem_outN ..).mp hit),disjoint_left.mpr ?_⟩
    intro s hs hys
    exact tri _ _ _ ((mem_inN ..).mp (mem_inter.mp hs).2) ((mem_outN ..).mp hit) ((mem_outN ..).mp hys)
  have split := card_sdiff_add_card_inter (outN A x) F
  have bound := card_le_card sub
  omega

/-- The aggregate capacity criterion is uniform in the degree, the occupied
rows, the marked roots and the endpoint. -/
theorem port_capacity (di : ∀ u v, A u v → ¬A v u)
    (tri : ∀ a b c, A a b → A b c → ¬A c a) (roots F : Finset V) :
    2*(∑ x∈F,(outN A x).card) ≤ F.card*(F.card-1) + 2*(∑ x∈F,(exits A roots F x).card) := by
  have cost := sum_le_sum (s:=F) (fun x _ => outgoing_capacity tri roots F x)
  rw [sum_add_distrib] at cost
  have internal := CH.CompromiseEleven.twice_internal_arcs di F
  omega

/-- A uniform upper bound on compatible external targets forces the displayed
strict bound on every nonempty class in an orientation of minimum degree d. -/
theorem uniform_port_bound (di : ∀ u v, A u v → ¬A v u)
    (tri : ∀ a b c, A a b → A b c → ¬A c a) (roots F : Finset V) (live : F.Nonempty)
    {d b : ℕ} (degree : ∀ x∈F, d≤(outN A x).card) (cap : ∀ x∈F, (exits A roots F x).card≤b) :
    2*d<F.card+2*b := by
  have lhs := sum_le_sum degree
  have rhs := sum_le_sum cap
  simp only [sum_const,smul_eq_mul] at lhs rhs
  have raw := port_capacity di tri roots F
  have bound : F.card*(2*d) ≤ F.card*((F.card-1)+2*b) := by
    rw [Nat.mul_add]
    nlinarith only [raw,Nat.mul_le_mul_left 2 lhs,Nat.mul_le_mul_left 2 rhs]
  have fpos := card_pos.mpr live
  have := Nat.le_of_mul_le_mul_left bound fpos
  omega

end CH.TrianglePayment

/-- info: 'CH.TrianglePayment.uniform_port_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.uniform_port_bound
