import checkpoints.fisher_ssnc.GrowthBalls

namespace LeanCH.Fisher.Growth

open OAI.SeymourSecondNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deleting a set blocking every arc out of a nonempty region, with a vertex
outside both the region and the deleted set, costs at least κ vertices. -/
def DirectedCutBound (A : V → V → Prop) (κ : ℕ) : Prop :=
  ∀ S T : Finset V, S.Nonempty → (∃ z, z ∉ S ∧ z ∉ T) →
    (∀ x ∈ S, ∀ y, A x y → y ∉ S → y ∈ T) → κ ≤ T.card

/-- Every expansion contributes a full cut while the terminal ball omits a vertex. -/
theorem ball_card_of_directed_cut {A : V → V → Prop} {κ : ℕ}
    (cut : DirectedCutBound A κ) {S : Finset V} (live : S.Nonempty)
    (k : ℕ) (outside : ∃ z, z ∉ ball A k S) :
    S.card + k * κ ≤ (ball A k S).card := by
  classical
  induction k with
  | zero => simp [ball]
  | succ k ih =>
    obtain ⟨z, hz⟩ := outside
    have step := ball_step A k S
    have hz' : z ∉ ball A k S := fun h => hz (step h)
    have prev := ih ⟨z, hz'⟩
    let T := ball A (k + 1) S \ ball A k S
    have bound : κ ≤ T.card := by
      apply cut (ball A k S) T (live.mono (start_mem A k S))
      · exact ⟨z, hz', fun h => hz (Finset.mem_sdiff.mp h).1⟩
      · intro x hx y hxy hy
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (mem_image.mpr ⟨x, hx, hxy⟩), hy⟩
    have gap : T.card = (ball A (k + 1) S).card - (ball A k S).card :=
      Finset.card_sdiff_of_subset step
    have size := Finset.card_le_card step
    rw [Nat.succ_mul]
    omega

/-- The positive out-ball through q steps contains the first out-neighborhood
and q−1 additional layers, each of size at least κ. -/
theorem positive_ball_card_of_cut {A : V → V → Prop} {q κ : ℕ} (hq : 0 < q)
    (free : ShortFree A q) (cut : DirectedCutBound A κ) (v : V)
    (out : (image A {v}).Nonempty) :
    (image A {v}).card + (q - 1) * κ ≤ (ball A (q - 1) (image A {v})).card :=
  ball_card_of_directed_cut cut out (q - 1) ⟨v, free v (q - 1) (by omega)⟩

/-- info: 'LeanCH.Fisher.Growth.ball_card_of_directed_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ball_card_of_directed_cut

/-- info: 'LeanCH.Fisher.Growth.positive_ball_card_of_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_ball_card_of_cut

/-- A successor subset and the out-neighborhood of one of its own vertices
both fit in the positive ball of radius two. Their overlap is paid once. -/
theorem two_ball_of_successor_subset (A : V → V → Prop) (v z : V) (T : Finset V)
    (sub : T ⊆ image A {v}) (hz : z ∈ T) :
    T.card + (image A {z}).card ≤
      (ball A 1 (image A {v})).card + (T ∩ image A {z}).card := by
  have reach : T ∪ image A {z} ⊆ ball A 1 (image A {v}) := by
    apply Finset.union_subset
    · exact sub.trans (start_mem A 1 _)
    · exact (image_mono A (Finset.singleton_subset_iff.mpr (sub hz))).trans
        Finset.subset_union_right
  have count := Finset.card_union_add_card_inter T (image A {z})
  have size := Finset.card_le_card reach
  omega

private theorem small_layer_arithmetic {d f s : ℕ} (df : d ≤ f) (fs : f ≤ s)
    (hs : s + 3 ≤ 3 * d) : f - d + 2 ≤ d ∨ s - f + 2 ≤ d := by omega

/-- A strict radius-three singleton cut exposes one of two particular
successive boundaries of size at most the vertex outdegree minus two. -/
theorem strict_three_ball_small_layer (A : V → V → Prop) (v : V)
    (strict : (ball A 2 (image A {v})).card + 3 ≤ 3 * (image A {v}).card) :
    (ball A 1 (image A {v}) \ image A {v}).card + 2 ≤ (image A {v}).card ∨
    (ball A 2 (image A {v}) \ ball A 1 (image A {v})).card + 2 ≤ (image A {v}).card := by
  have h₁ := start_mem A 1 (image A {v})
  have h₂ := ball_step A 1 (image A {v})
  rw [Finset.card_sdiff_of_subset h₁, Finset.card_sdiff_of_subset h₂]
  exact small_layer_arithmetic (Finset.card_le_card h₁) (Finset.card_le_card h₂) strict

/-- An open-image expansion constant, attained on U, forces its third
image to fill the graph whenever the radius-three strict cut holds on U. -/
theorem third_image_of_hall_fragment (A : V → V → Prop) (k : ℕ)
    (expand : ∀ S : Finset V, S.Nonempty →
      min (Fintype.card V) (S.card + k) ≤ (image A S).card)
    (U : Finset V) (live : U.Nonempty) (attain : (image A U).card = U.card + k)
    (strict : 2 * U.card + (ball A 2 (image A U)).card < 3 * (image A U).card) :
    Fintype.card V < U.card + 3 * k ∧ image A (image A (image A U)) = Finset.univ := by
  have positive := Finset.card_pos.mpr live
  have order := Finset.card_le_univ U
  have one_live : (image A U).Nonempty := Finset.card_pos.mp (by omega)
  have second := expand (image A U) one_live
  have two_live : (image A (image A U)).Nonempty := Finset.card_pos.mp (by omega)
  have third := expand (image A (image A U)) two_live
  have step₁ : image A (image A U) ⊆ ball A 1 (image A U) := Finset.subset_union_right
  have step₂ : image A (image A (image A U)) ⊆ ball A 2 (image A U) :=
    (image_mono A step₁).trans Finset.subset_union_right
  have reach := Finset.card_le_card step₂
  have cap := Finset.card_le_univ (image A (image A (image A U)))
  constructor
  · omega
  · exact Finset.eq_univ_of_card _ (by omega)

/-- info: 'LeanCH.Fisher.Growth.two_ball_of_successor_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_ball_of_successor_subset

/-- info: 'LeanCH.Fisher.Growth.strict_three_ball_small_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strict_three_ball_small_layer

/-- info: 'LeanCH.Fisher.Growth.third_image_of_hall_fragment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms third_image_of_hall_fragment

end LeanCH.Fisher.Growth
