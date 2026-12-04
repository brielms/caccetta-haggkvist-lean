import LeanCH.CompromiseSeven
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open Finset

namespace CH.CompromiseGeneric.FlagExtension

variable {V : Type*} [DecidableEq V]

/-- Deleting the marked label of a sample is inverse to extending its smaller sample
by a label from the complement. This identity counts each incidence exactly once. -/
theorem delete_extend {M : Type*} [AddCommMonoid M] (B : Finset V) (k : ℕ)
    (f : Finset V → V → M) :
    (∑ T ∈ B.powersetCard (k+1), ∑ v ∈ T, f (T.erase v) v) =
      ∑ S ∈ B.powersetCard k, ∑ v ∈ B \ S, f S v := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.1.erase x.2, x.2⟩) (fun x _ => ⟨insert x.2 x.1, x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hT, hv⟩ := mem_sigma.mp hx
    obtain ⟨tb, size⟩ := mem_powersetCard.mp hT
    change (⟨x.1.erase x.2, x.2⟩ : (_ : Finset V) × V) ∈ (B.powersetCard k).sigma (fun S => B \ S)
    apply mem_sigma.mpr
    exact ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans tb,
      by rw [card_erase_of_mem hv, size]; omega⟩, mem_sdiff.mpr ⟨tb hv, notMem_erase _ _⟩⟩
  · intro x hx
    obtain ⟨hS, hv⟩ := mem_sigma.mp hx
    obtain ⟨sb, size⟩ := mem_powersetCard.mp hS
    obtain ⟨vb, vs⟩ := mem_sdiff.mp hv
    change (⟨insert x.2 x.1, x.2⟩ : (_ : Finset V) × V) ∈ (B.powersetCard (k+1)).sigma (fun S => S)
    apply mem_sigma.mpr
    exact ⟨mem_powersetCard.mpr ⟨insert_subset vb sb,
      by rw [card_insert_of_notMem vs, size]⟩, mem_insert_self _ _⟩
  · intro x hx
    obtain ⟨_, hv⟩ := mem_sigma.mp hx
    simp [insert_erase hv]
  · intro x hx
    obtain ⟨_, hv⟩ := mem_sigma.mp hx
    simp [erase_insert (mem_sdiff.mp hv).2]
  · intro x hx
    rfl

/-- Known incidences in S and an unbiased count over its complement recover the
full carrier total for any signed statistic. No probability division is needed. -/
theorem extension_sum (B S : Finset V) (sub : S ⊆ B) (f : V → ℤ) :
    (∑ v ∈ B \ S, ((∑ a ∈ S, f a) + ((B \ S).card : ℤ) * f v)) =
      ((B \ S).card : ℤ) * ∑ a ∈ B, f a := by
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_add]
  rw [add_comm (∑ a ∈ S, f a), sum_sdiff sub]

/-- A bound on all extensions of each rooted smaller sample gives the bound summed
over all larger samples and all choices of root and deleted label. -/
theorem rooted_extension_nonpos (B : Finset V) (k : ℕ) (f : Finset V → V → V → ℤ)
    (localBound : ∀ S ∈ B.powersetCard k, ∀ u ∈ S, (∑ v ∈ B \ S, f S u v) ≤ 0) :
    (∑ T ∈ B.powersetCard (k+1), ∑ v ∈ T, ∑ u ∈ T.erase v, f (T.erase v) u v) ≤ 0 := by
  rw [delete_extend B k (fun S v => ∑ u ∈ S, f S u v)]
  apply sum_nonpos
  intro S hS
  rw [sum_comm]
  exact sum_nonpos (localBound S hS)

/-- A finite-sample linear certificate. Multipliers can be signed for equalities.
It suffices that each multiplied whole-population test is nonpositive.
Strict positivity on each allowed larger sample then rules out the population. -/
theorem excludes_population {J : Type*} [Fintype J] (B : Finset V) (k : ℕ)
    (room : k+1 ≤ B.card) (bias : V → J → ℤ) (feature : V → J → V → ℤ)
    (weight : Finset V → V → J → ℤ)
    (valid : ∀ S ∈ B.powersetCard k, ∀ u ∈ S, ∀ j,
      weight S u j * (bias u j + ∑ a ∈ B, feature u j a) ≤ 0)
    (positive : ∀ T ∈ B.powersetCard (k+1),
      0 < ∑ v ∈ T, ∑ u ∈ T.erase v, ∑ j,
        weight (T.erase v) u j * (bias u j + ((∑ a ∈ T.erase v, feature u j a) +
          (((B \ T.erase v).card : ℕ) : ℤ)*feature u j v))) : False := by
  let f := fun (S : Finset V) (u v : V) => ∑ j,
    weight S u j * (bias u j + ((∑ a ∈ S, feature u j a) +
      ((B \ S).card : ℤ)*feature u j v))
  have nonpos := rooted_extension_nonpos B k f (by
    intro S hs u hu
    dsimp [f]
    rw [sum_comm]
    apply sum_nonpos
    intro j _
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul,
      extension_sum B S (mem_powersetCard.mp hs).1, ← mul_add]
    have h := valid S hs u hu j
    have nonneg : 0 ≤ ((B \ S).card : ℤ) := by positivity
    rw [← mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos nonneg h)
  obtain ⟨T, hT⟩ := exists_subset_card_eq room
  have live : (B.powersetCard (k+1)).Nonempty := ⟨T, mem_powersetCard.mpr hT⟩
  exact (not_lt_of_ge nonpos) (sum_pos positive live)

/-- Affine form for a lookup table that has already combined its multipliers. -/
theorem excludes_affine (B : Finset V) (k : ℕ) (room : k+1 ≤ B.card)
    (bias : Finset V → V → ℤ) (effect : Finset V → V → V → ℤ)
    (valid : ∀ S ∈ B.powersetCard k, ∀ u ∈ S, bias S u + ∑ a ∈ B, effect S u a ≤ 0)
    (positive : ∀ T ∈ B.powersetCard (k+1),
      0 < ∑ v ∈ T, ∑ u ∈ T.erase v, (bias (T.erase v) u +
        ((∑ a ∈ T.erase v, effect (T.erase v) u a) + ((B \ T.erase v).card : ℤ)*effect (T.erase v) u v))) :
    False := by
  let f := fun (S : Finset V) (u v : V) => bias S u +
    ((∑ a ∈ S, effect S u a) + ((B \ S).card : ℤ)*effect S u v)
  have nonpos := rooted_extension_nonpos B k f (by
    intro S hs u hu
    dsimp [f]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, extension_sum B S (mem_powersetCard.mp hs).1, ← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (valid S hs u hu))
  obtain ⟨T, hT⟩ := exists_subset_card_eq room
  exact (not_lt_of_ge nonpos) (sum_pos positive ⟨T, mem_powersetCard.mpr hT⟩)

end CH.CompromiseGeneric.FlagExtension

/-- info: 'CH.CompromiseGeneric.FlagExtension.rooted_extension_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.FlagExtension.rooted_extension_nonpos
