import checkpoints.direct_capstone.DirectCH.SeymourReach

/-! # The two unrestricted mixed-neighborhood premises fail

The thirteen-row example in NeighborhoodWeights.md has a strictly
negative mixed score at every vertex. Replacing each vertex by an
independent set of the indicated size gives the same strict score
in the unweighted problem. The outdegrees are not constant.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.MixedExample
open Finset OAI.SeymourSecondNeighborhood
noncomputable section
set_option maxHeartbeats 1500000

private abbrev V := Fin 13
private def masks : V → ℕ := ![7056,8,7088,1125,2818,7057,4916,2,2690,2178,4436,130,18]

def edge (i j : Fin 13) := (masks i).testBit j.val = true

instance : DecidableRel edge :=
  fun i j => inferInstanceAs (Decidable ((masks i).testBit j.val = true))

def weight : Fin 13 → ℕ := ![105,1219,206,1390,370,282,286,137,263,95,454,96,485]

theorem free : IsQFree edge 3 := by
  have loop : ∀ i, ¬ edge i i := by decide +kernel
  have two : ∀ i j, edge i j → ¬ edge j i := by decide +kernel
  have three : ∀ i j k, edge i j → edge j k → ¬ edge k i := by decide +kernel
  intro k lo hi i h
  interval_cases k
  · obtain ⟨j, a, eq⟩ := h
    change j = i at eq
    exact loop i (eq ▸ a)
  · obtain ⟨j, a, k, b, eq⟩ := h
    change k = i at eq
    exact two i j a (eq ▸ b)
  obtain ⟨j, a, k, b, l, c, eq⟩ := h
  change l = i at eq
  exact three i j k a b (eq ▸ c)

private lemma pos : ∀ i, 0 < weight i := by decide +kernel

private lemma scores (i : V) :
    (∑ j ∈ inN edge i, weight j) + (∑ j ∈ secondNeighbors edge i, weight j) <
      2 * ∑ j ∈ outN edge i, weight j := by
  let next (a : V) := univ.filter fun j => j ≠ a ∧ ¬ edge a j ∧ ∃ u, edge a u ∧ edge u j
  have equal : secondNeighbors edge i = next i := by
    ext j
    simp [mem_secondNeighbors, next]
  have test : ∀ a : V, (∑ j ∈ inN edge a, weight j) + (∑ j ∈ next a, weight j) <
      2 * ∑ j ∈ outN edge a, weight j := by unfold next; decide +kernel
  rw [equal]
  exact test i

theorem weighted : (∀ i, 0 < (weight i : ℝ)) ∧
    ∀ i, (∑ j ∈ inN edge i, (weight j : ℝ)) +
        (∑ j ∈ secondNeighbors edge i, (weight j : ℝ)) <
      2 * ∑ j ∈ outN edge i, (weight j : ℝ) :=
  ⟨fun i => by exact_mod_cast pos i, fun i => by exact_mod_cast scores i⟩

section Lift

variable {U : Type*} [Fintype U] [DecidableEq U]
    {D : U → U → Prop} [DecidableRel D] (w : U → ℕ)
    {n : ℕ} (e : Fin n ≃ Σ i, Fin (w i))

private lemma count (S : Finset U) :
    (univ.filter fun v : Fin n => (e v).1 ∈ S).card = ∑ i ∈ S, w i := by
  rw [card_filter]
  let f := fun a : (Σ i, Fin (w i)) => if a.1 ∈ S then 1 else (0 : ℕ)
  have h := Equiv.sum_comp e f
  rw [Fintype.sum_sigma] at h
  change (∑ v : Fin n, f (e v)) = _
  rw [h]
  have eq (i : U) : (∑ j : Fin (w i), f ⟨i, j⟩) = if i ∈ S then w i else 0 := by
    by_cases h : i ∈ S <;> simp [f, h]
  simp_rw [eq]
  rw [← sum_filter]
  simp

/-- A weighted strict violation lifts to an unweighted one on a
3-free graph by independent substitution. -/
theorem lift (freeD : IsQFree D 3) (hw : ∀ i, 0 < w i) (sum : ∑ i, w i = n)
    (bad : ∀ i, (∑ j ∈ inN D i, w j) + (∑ j ∈ secondNeighbors D i, w j) <
      2 * ∑ j ∈ outN D i, w j) :
    ∃ G : Fin n → Fin n → Prop, ∃ _ : DecidableRel G, IsQFree G 3 ∧
      ∀ i, (inN G i).card + (secondNeighbors G i).card < 2 * (outN G i).card := by
  classical
  let e := (Fintype.equivFinOfCardEq
    (show Fintype.card (Σ i, Fin (w i)) = n by simp [Fintype.card_sigma, sum])).symm
  let π := fun i : Fin n => (e i).1
  let G := fun i j => D (π i) (π j)
  refine ⟨G, inferInstance, ?_, ?_⟩
  · apply isQFree_of_walk_projection (by decide) freeD π (fun _ => 0)
    exact fun _ j h => ⟨1, ⟨π j, h, rfl⟩, le_rfl, by simp⟩
  intro i
  have outs : outN G i = univ.filter fun j => π j ∈ outN D (π i) := by
    ext j
    simp [G, mem_outN]
  have ins : inN G i = univ.filter fun j => π j ∈ inN D (π i) := by
    ext j
    simp [G, mem_inN]
  have seconds :
      secondNeighbors G i = univ.filter fun j => π j ∈ secondNeighbors D (π i) := by
    ext j
    simp only [mem_secondNeighbors, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, miss, k, first, last⟩
      refine ⟨?_, miss, π k, first, last⟩
      intro eq
      exact isQFree_asym (by decide : 2 ≤ 3) freeD
        (show D (π i) (π k) from first) (eq ▸ (show D (π k) (π j) from last))
    rintro ⟨ne, miss, k, first, last⟩
    obtain ⟨a, ha⟩ := e.surjective ⟨k, ⟨0, hw k⟩⟩
    have eq : π a = k := by simp [π, ha]
    refine ⟨fun h => ne (congrArg π h), miss, a, ?_, ?_⟩
    · exact show D (π i) (π a) by rw [eq]; exact first
    exact show D (π a) (π j) by rw [eq]; exact last
  rw [outs, ins, seconds]
  unfold π
  rw [count, count, count]
  exact bad _

end Lift

theorem unweighted :
    ∃ G : Fin 5388 → Fin 5388 → Prop, ∃ _ : DecidableRel G, IsQFree G 3 ∧
      ∀ i, (inN G i).card + (secondNeighbors G i).card < 2 * (outN G i).card :=
  lift weight free pos (by decide +kernel) scores

/-- Refutation of the hypothesis of `literal_CH3_of_weighted_mixed_neighborhood`. -/
theorem not_weighted :
    ¬ (∀ (n : ℕ) [NeZero n] (D : Fin n → Fin n → Prop) [DecidableRel D],
      IsQFree D 2 → ∀ (w : Fin n → ℝ), (∀ u, 0 < w u) →
      ∃ v : Fin n, 2 * (∑ j ∈ outN D v, w j) ≤
        (∑ j ∈ inN D v, w j) + ∑ j ∈ secondNeighbors D v, w j) := by
  intro test
  obtain ⟨i, h⟩ := test 13 edge (fun k hk hi => free k hk (by omega))
    (fun j => weight j) weighted.1
  exact (weighted.2 i).not_ge h

/-- Refutation of the hypothesis of `literal_CH3_of_mixed_neighborhood_bound`. -/
theorem not_unweighted :
    ¬ (∀ (n : ℕ) [NeZero n] (D : Fin n → Fin n → Prop) [DecidableRel D],
      IsQFree D 2 → ∃ v : Fin n,
        2 * (outN D v).card ≤ (inN D v).card + (secondNeighbors D v).card) := by
  intro test
  obtain ⟨G, dec, hf, bad⟩ := unweighted
  obtain ⟨i, h⟩ := test 5388 G (fun k hk hi => hf k hk (by omega))
  exact (bad i).not_ge h

end
end LeanCH.DirectCapstone.MixedExample
