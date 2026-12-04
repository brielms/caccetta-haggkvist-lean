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

end LeanCH.Fisher.Growth
