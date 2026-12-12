import checkpoints.direct_capstone.DirectCH.EnergyDirection

/-! # A recursive linear certificate for the nonedge energy

Only the children obtained by deleting a positive coordinate of the
direction need proofs. We can discard still more vertices if the
retained rows send no positive mass to them.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section
namespace NonedgeEnergy

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {q : ℕ} {D : V → V → Prop} [DecidableRel D]
    {G : W → W → Prop} [DecidableRel G]

def Safe (q : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ x : V → ℝ, (∀ j, 0 ≤ x j) → ∀ t : ℝ, 0 ≤ t → 0 ≤ clipped q D x t

omit [DecidableEq W] in
private lemma sub_total (f : W → V) (inj : Function.Injective f)
    (a : V → ℝ) (hn : ∀ i, 0 ≤ a i) :
    (∑ i, a (f i)) ≤ ∑ i, a i := by
  rw [← sum_image (f := a) (g := f) (fun _ _ _ _ e => inj e)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hn i)

/-- Restrict to any induced subgraph which contains every positive
successor of its vertices. -/
theorem restrict_le (hq : 3 ≤ q) (f : W → V) (inj : Function.Injective f)
    (adj : ∀ i j, G i j ↔ D (f i) (f j)) (x : V → ℝ) (hx : ∀ i, 0 ≤ x i)
    (keep : ∀ i j, D (f i) j → 0 < x j → ∃ k, f k = j) (t : ℝ) :
    clipped q G (fun i => x (f i)) t ≤ clipped q D x t := by
  have row (i) : (∑ j ∈ outN G i, x (f j)) = ∑ j ∈ outN D (f i), x j := by
    rw [sum_outN_eq, sum_outN_eq]
    have eq (j) : (if G i j then x (f j) else 0) =
        (if D (f i) (f j) then x (f j) else 0) := if_congr (adj i j) rfl rfl
    simp_rw [eq]
    rw [← sum_image (f := fun j => if D (f i) j then x j else 0)
      (g := f) (fun _ _ _ _ e => inj e)]
    apply sum_subset (subset_univ _)
    intro j _ miss
    split_ifs with e
    · by_contra bad
      obtain ⟨k, a⟩ := keep i j e (lt_of_le_of_ne (hx j) (Ne.symm bad))
      exact miss (mem_image.mpr ⟨k, mem_univ _, a⟩)
    exact rfl
  have q3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  unfold clipped
  apply add_le_add
  · simp_rw [row]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub (sub_total f inj
        (fun i => max (t - ∑ j ∈ outN D i, x j) 0 ^ 2) (fun _ => sq_nonneg _)) le_rfl)
      (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  let cost (i j : V) := if i ≠ j ∧ ¬ D i j ∧ ¬ D j i then x i * x j else 0
  have nn (i j) : 0 ≤ cost i j := by
    unfold cost
    split
    · exact mul_nonneg (hx _) (hx _)
    exact le_rfl
  have eq (i j) :
      (if i ≠ j ∧ ¬ G i j ∧ ¬ G j i then x (f i) * x (f j) else 0) =
        cost (f i) (f j) := by simp only [cost, ne_eq, inj.eq_iff, adj]
  unfold missingMass
  simp_rw [eq]
  exact (sum_le_sum fun i _ => sub_total f inj _ (nn (f i))).trans
    (sub_total f inj (fun i => ∑ j, cost i j) (fun i => sum_nonneg fun j _ => nn i j))

theorem safe_of_sink (hq : 3 ≤ q) (i : V) (sink : ∀ j, ¬ D i j) : Safe q D := by
  intro x hx t ht
  have row : max (t - ∑ j ∈ outN D i, x j) 0 ^ 2 = t ^ 2 := by
    simp [sum_outN_eq, sink, max_eq_left ht]
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  unfold clipped
  rw [missing_eq]
  exact add_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      (sub_nonneg.mpr (row.symm.trans_le (single_le_sum
        (f := fun k => max (t - ∑ j ∈ outN D k, x j) 0 ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ _)))))
    (sum_nonneg fun j _ => mul_nonneg (hx j) (sum_nonneg fun k _ => hx k))

theorem Motion.of_deletions {d : V → ℝ} {r : ℝ} (dir : Motion q D d r)
    (hq : 3 ≤ q)
    (child : ∀ i, 0 < d i → Safe q (fun j k : {a // a ≠ i} => D j k)) :
    Safe q D := by
  apply dir.eliminate hq
  intro i hi x hx zero t ht
  refine le_trans (child i hi _ (fun j => hx j) t ht) ?_
  apply restrict_le hq Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl) x hx
  intro _ j _ hp
  exact ⟨⟨j, fun eq => hp.ne (by rw [eq, zero])⟩, rfl⟩


theorem Direction.of_deletions {d v : V → ℝ} {r : ℝ} (dir : Direction q D d v r)
    (hq : 3 ≤ q)
    (child : ∀ i, 0 < d i → Safe q (fun j k : {a // a ≠ i} => D j k)) :
    Safe q D :=
  dir.motion.of_deletions hq child

/-- A direction is only needed at strong, completed graphs. In other
graphs we can pass to a smaller closed set or use monotonicity. -/
theorem safe_of_motions {q : ℕ} (hq : 3 ≤ q) (n : ℕ)
    (supply : ∀ (U : Type) [Fintype U] [DecidableEq U],
      2 ≤ Fintype.card U → Fintype.card U ≤ n →
      ∀ H : U → U → Prop, ∀ [DecidableRel H], IsQFree H q →
      StronglyConnected H → ShortReturnComplete H q → ∃ d r, Motion q H d r)
    (U : Type) [Fintype U] [DecidableEq U] [Nonempty U] (le : Fintype.card U ≤ n)
    (H : U → U → Prop) [DecidableRel H] (free : IsQFree H q) : Safe q H := by
  classical
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_cases hm : 2 ≤ Fintype.card U
    · obtain ⟨F, sub, hf, complete⟩ := exists_shortReturnComplete H free
      suffices ok : Safe q F from
        (pairBound_iff_clipped (by omega : 2 ≤ q) hm).mp
          (((pairBound_iff_clipped (by omega : 2 ≤ q) hm).mpr ok).mono sub)
      have smaller (S : U → Prop) [DecidablePred S] (ne : Nonempty (Subtype S))
          (lt : Fintype.card (Subtype S) < Fintype.card U) :
          Safe q (fun i j : Subtype S => F i j) := by
        apply ih (Fintype.card (Subtype S)) (lt_of_lt_of_le lt le) _ _ le_rfl _
          (isQFree_subtype hf S)
        intro V _ _ hv bound
        exact supply V hv (bound.trans (lt.le.trans le))
      by_cases strong : StronglyConnected F
      · obtain ⟨d, r, dir⟩ := supply U hm le F hf strong complete
        apply dir.of_deletions hq
        intro i _
        have card : Fintype.card {j : U // j ≠ i} = Fintype.card U - 1 := by simp
        exact smaller (fun j => j ≠ i) (Fintype.card_pos_iff.mp (by omega)) (by omega)
      unfold StronglyConnected at strong
      push Not at strong
      obtain ⟨a, b, miss⟩ := strong
      let S : U → Prop := fun k => ∃ m, hasWalk F m a k
      have ne : Nonempty (Subtype S) := ⟨⟨a, 0, rfl⟩⟩
      have lt : Fintype.card (Subtype S) < Fintype.card U :=
        Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          (fun onto => by
            obtain ⟨⟨j, k, w⟩, eq⟩ := onto b
            change j = b at eq
            exact miss k (eq ▸ w))
      intro x hx t ht
      apply (smaller S ne lt (fun i => x i) (fun i => hx i) t ht).trans
      apply restrict_le hq Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl) x hx
      intro i j e _
      obtain ⟨k, w⟩ := i.property
      exact ⟨⟨j, k + 1, hasWalk_append w (show hasWalk F 1 i j from ⟨j, e, rfl⟩)⟩, rfl⟩
    let i : U := Classical.arbitrary U
    apply safe_of_sink hq i
    intro j
    rw [Fintype.card_le_one_iff.mp (by omega : Fintype.card U ≤ 1) j i]
    exact isQFree_irrefl (by omega) free i

theorem safe_of_directions {q : ℕ} (hq : 3 ≤ q) (n : ℕ)
    (supply : ∀ (U : Type) [Fintype U] [DecidableEq U],
      2 ≤ Fintype.card U → Fintype.card U ≤ n →
      ∀ H : U → U → Prop, ∀ [DecidableRel H], IsQFree H q →
      StronglyConnected H → ShortReturnComplete H q → ∃ d v r, Direction q H d v r)
    (U : Type) [Fintype U] [DecidableEq U] [Nonempty U] (le : Fintype.card U ≤ n)
    (H : U → U → Prop) [DecidableRel H] (free : IsQFree H q) : Safe q H := by
  apply safe_of_motions hq n _ U le H free
  intro W _ _ hm hn G _ hf strong complete
  obtain ⟨d, v, r, dir⟩ := supply W hm hn G hf strong complete
  exact ⟨d, r, dir.motion⟩

end NonedgeEnergy

theorem literal_CH_of_energy_motions
    (supply : ∀ q : ℕ, 3 ≤ q → ∀ (V : Type) [Fintype V] [DecidableEq V],
      2 ≤ Fintype.card V → ∀ D : V → V → Prop, ∀ [DecidableRel D],
      IsQFree D q → StronglyConnected D → ShortReturnComplete D q →
      ∃ d r, NonedgeEnergy.Motion q D d r) :
    CH.CaccettaHaggkvistConjecture := by
  apply literal_CH_of_nonedge_energy
  intro q hq V _ _ _ D _ hf _ x hx
  exact NonedgeEnergy.safe_of_motions hq (Fintype.card V)
    (fun U _ _ hm _ => supply q hq U hm) V le_rfl D hf x hx 1 zero_le_one

theorem literal_CH_of_energy_directions
    (supply : ∀ q : ℕ, 3 ≤ q → ∀ (V : Type) [Fintype V] [DecidableEq V],
      2 ≤ Fintype.card V → ∀ D : V → V → Prop, ∀ [DecidableRel D],
      IsQFree D q → StronglyConnected D → ShortReturnComplete D q →
      ∃ d v r, NonedgeEnergy.Direction q D d v r) :
    CH.CaccettaHaggkvistConjecture := by
  apply literal_CH_of_nonedge_energy
  intro q hq V _ _ _ D _ hf _ x hx
  exact NonedgeEnergy.safe_of_directions hq (Fintype.card V)
    (fun U _ _ hm _ => supply q hq U hm) V le_rfl D hf x hx 1 zero_le_one

end
end LeanCH.DirectCapstone
