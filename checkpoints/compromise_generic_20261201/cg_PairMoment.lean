import checkpoints.compromise_generic_20261201.cg_FlagExtension

open Finset

namespace CH.CompromiseGeneric.PairMoment

variable {V : Type*} [DecidableEq V]

/-- An integer square measured by sampling two distinct members of a finite set.
The off-diagonal coefficient accounts for the number of possible second labels.
The weights may have either sign. -/
theorem ordered_square (S : Finset V) (w : V → ℤ) :
    (∑ x ∈ S, ∑ y ∈ S.erase x, (w x ^ 2 + ((S.card - 1 : ℕ) : ℤ) * w x * w y)) =
      ((S.card - 1 : ℕ) : ℤ) * (∑ x ∈ S, w x) ^ 2 := by
  let m : ℤ := ↑(S.card - 1)
  change (∑ x ∈ S, ∑ y ∈ S.erase x, (w x ^ 2 + m * w x * w y)) = m * (∑ x ∈ S, w x) ^ 2
  calc
    _ = ∑ x ∈ S, (m * (∑ a ∈ S, w a)) * w x := by
      refine sum_congr rfl fun x hx => ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_erase_of_mem hx, ← mul_sum]
      rw [← sum_erase_add S w hx]
      dsimp [m]
      ring
    _ = _ := by rw [← mul_sum]; ring

theorem ordered_square_nonneg (S : Finset V) (w : V → ℤ) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S.erase x, (w x ^ 2 + ((S.card - 1 : ℕ) : ℤ) * w x * w y) := by
  rw [ordered_square]
  positivity

/-- Ordered pairs of anchors inside a four-set. The other two labels supply the
diagonal and off-diagonal observations of their common population. -/
def sample (m : ℕ) (w : V → V → V → ℤ) (T : Finset V) : ℤ :=
  ∑ y ∈ T, ∑ x ∈ T.erase y, ∑ u ∈ (T.erase y).erase x, ∑ v ∈ ((T.erase y).erase x).erase u,
    (w u v x ^ 2 + (m : ℤ) * w u v x * w u v y)

/-- Any test on two anchored extensions lifts when its total on every complement is nonnegative. -/
theorem lift_two (B : Finset V) (g : V → V → V → V → ℤ)
    (valid : ∀ P ∈ B.powersetCard 2, ∀ u ∈ P, ∀ v ∈ P.erase u,
      0 ≤ ∑ x ∈ B \ P, ∑ y ∈ (B \ P).erase x, g u v x y) :
    0 ≤ ∑ T ∈ B.powersetCard 4, ∑ y ∈ T, ∑ x ∈ T.erase y,
      ∑ u ∈ (T.erase y).erase x, ∑ v ∈ ((T.erase y).erase x).erase u, g u v x y := by
  let f := fun (P : Finset V) (x y : V) =>
    ∑ u ∈ P, ∑ v ∈ P.erase u, g u v x y
  change 0 ≤ ∑ T ∈ B.powersetCard 4, ∑ y ∈ T, ∑ x ∈ T.erase y, f ((T.erase y).erase x) x y
  rw [FlagExtension.delete_extend B 3 (fun S y => ∑ x ∈ S, f (S.erase x) x y)]
  simp_rw [sum_comm (s := B \ _) (t := _) (f := fun y x => f _ x y)]
  have lift : (∑ S ∈ B.powersetCard 3, ∑ x ∈ S, ∑ y ∈ B \ S, f (S.erase x) x y) =
      ∑ P ∈ B.powersetCard 2, ∑ x ∈ B \ P, ∑ y ∈ (B \ P).erase x, f P x y := by
    rw [← FlagExtension.delete_extend B 2 (fun P x => ∑ y ∈ (B \ P).erase x, f P x y)]
    refine sum_congr rfl fun S _ => sum_congr rfl fun x hx => ?_
    have same : (B \ S.erase x).erase x = B \ S := by ext a; by_cases e : a = x <;> simp [e,hx]
    rw [same]
  rw [lift]
  refine sum_nonneg fun P hP => ?_
  dsimp only [f]
  conv_rhs =>
    enter [2,x]
    rw [sum_comm]
    enter [2,u]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_nonneg fun u hu => ?_
  rw [sum_comm]
  refine sum_nonneg fun v hv => ?_
  exact valid P hP u hu v hv

/-- Lifting arbitrary signed weight functions on anchored extensions to all
four-subsets gives a nonnegative total. The ambient cardinality is unrestricted. -/
theorem sample_nonneg (B : Finset V) (w : V → V → V → ℤ) :
    0 ≤ ∑ T ∈ B.powersetCard 4, sample (B.card-3) w T := by
  apply lift_two
  intro P hP u _ v _
  have h := mem_powersetCard.mp hP
  have card : (B \ P).card - 1 = B.card - 3 := by rw [card_sdiff_of_subset h.1,h.2]; omega
  rw [← card]
  exact ordered_square_nonneg (B \ P) (w u v)

end CH.CompromiseGeneric.PairMoment

/-- info: 'CH.CompromiseGeneric.PairMoment.ordered_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.PairMoment.ordered_square

/-- info: 'CH.CompromiseGeneric.PairMoment.sample_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.PairMoment.sample_nonneg
