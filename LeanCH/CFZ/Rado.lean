import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Rado's Theorem for Vector Spaces (CFZ Theorem 4.7)

Let `Λ : ι → Finset M` be a finite family of finite subsets of a vector space `M` over a field `K`.
Then there exists a linearly independent transversal `ℓ : ι → M` with `ℓ t ∈ Λ t` for all `t`
if and only if for every subset `T ⊆ ι`,
`Module.finrank K (Submodule.span K (⋃ t ∈ T, (Λ t : Set M))) ≥ T.card`.

Proof by strong induction on `∑ t, (Λ t).card` using submodularity of `Module.finrank`.
-/

open scoped BigOperators
open Finset

namespace LeanCH.CFZ

section Rado

variable {K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]

/-- The Rado rank condition for a finite family `Λ : ι → Finset M`. -/
def RadoCond {ι : Type*} [Fintype ι] [DecidableEq M] (Λ : ι → Finset M) : Prop :=
  ∀ T : Finset ι,
    T.card ≤ Module.finrank K (Submodule.span K ((T.biUnion Λ : Finset M) : Set M))

/-- Auxiliary lemma: `span (S : Set M)` is finite-dimensional for any `S : Finset M`. -/
private lemma finiteDimensional_span_finset (S : Finset M) :
    FiniteDimensional K (Submodule.span K (S : Set M)) :=
  FiniteDimensional.span_of_finite K (Finset.finite_toSet S)

/-- Submodularity of `finrank (span ·)` on `Finset M`. -/
private lemma finrank_span_union_add_inter_le [DecidableEq M] (A B : Finset M) :
    Module.finrank K (Submodule.span K ((A ∪ B : Finset M) : Set M)) +
    Module.finrank K (Submodule.span K ((A ∩ B : Finset M) : Set M)) ≤
    Module.finrank K (Submodule.span K (A : Set M)) +
    Module.finrank K (Submodule.span K (B : Set M)) := by
  have := finiteDimensional_span_finset (K := K) A
  have := finiteDimensional_span_finset (K := K) B
  have hsup : Submodule.span K ((A ∪ B : Finset M) : Set M) =
      Submodule.span K (A : Set M) ⊔ Submodule.span K (B : Set M) := by
    rw [Finset.coe_union, Submodule.span_union]
  have hinf : Submodule.span K ((A ∩ B : Finset M) : Set M) ≤
      Submodule.span K (A : Set M) ⊓ Submodule.span K (B : Set M) := by
    rw [le_inf_iff]
    exact ⟨Submodule.span_mono (by simp), Submodule.span_mono (by simp)⟩
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span K (A : Set M)) (Submodule.span K (B : Set M))
  have hle : Module.finrank K (Submodule.span K ((A ∩ B : Finset M) : Set M)) ≤
      Module.finrank K (↥(Submodule.span K (A : Set M) ⊓ Submodule.span K (B : Set M))) :=
    Submodule.finrank_mono hinf
  rw [hsup]
  omega

/-- CFZ Theorem 4.7 (Rado's theorem for vector spaces): existence of a linearly independent
transversal from the Rado dimension condition. -/
theorem rado_exists_linearIndependent {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq M]
    (Λ : ι → Finset M) (hRado : RadoCond (K := K) Λ) :
    ∃ ℓ : ι → M, (∀ t, ℓ t ∈ Λ t) ∧ LinearIndependent K ℓ := by
  -- Strong induction on the total size `N = ∑ t, (Λ t).card`.
  suffices h : ∀ N : ℕ, ∀ Λ : ι → Finset M, (∑ t : ι, (Λ t).card) = N →
      RadoCond (K := K) Λ → ∃ ℓ : ι → M, (∀ t, ℓ t ∈ Λ t) ∧ LinearIndependent K ℓ from
    h _ Λ rfl hRado
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro Λ hN hR
    -- Every `Λ t` is nonempty by applying `hR` to `{t}`.
    have hne : ∀ t : ι, (Λ t).Nonempty := by
      intro t
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h1 := hR {t}
      simp [hempty] at h1
    by_cases hbig : ∃ t0 : ι, 2 ≤ (Λ t0).card
    · -- Shrink `Λ t0` by deleting one of two distinct elements `u, v ∈ Λ t0`.
      rcases hbig with ⟨t0, ht0⟩
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Λ t0).card)
      let Λu : ι → Finset M := Function.update Λ t0 ((Λ t0).erase u)
      let Λv : ι → Finset M := Function.update Λ t0 ((Λ t0).erase v)
      have hcard_u : ∑ t : ι, (Λu t).card < N := by
        rw [← hN]
        have hlt : (Λu t0).card < (Λ t0).card := by
          simp only [Λu, Function.update_self]
          exact Finset.card_erase_lt_of_mem hu
        exact Finset.sum_lt_sum (fun t _ => by
          by_cases ht : t = t0
          · subst ht; exact le_of_lt hlt
          · simp [Λu, ht]) ⟨t0, Finset.mem_univ t0, hlt⟩
      have hcard_v : ∑ t : ι, (Λv t).card < N := by
        rw [← hN]
        have hlt : (Λv t0).card < (Λ t0).card := by
          simp only [Λv, Function.update_self]
          exact Finset.card_erase_lt_of_mem hv
        exact Finset.sum_lt_sum (fun t _ => by
          by_cases ht : t = t0
          · subst ht; exact le_of_lt hlt
          · simp [Λv, ht]) ⟨t0, Finset.mem_univ t0, hlt⟩
      -- At least one of `Λu`, `Λv` satisfies `RadoCond`.
      have hor : RadoCond (K := K) Λu ∨ RadoCond (K := K) Λv := by
        by_contra hboth
        push Not at hboth
        rcases hboth with ⟨hnu, hnv⟩
        unfold RadoCond at hnu hnv
        push Not at hnu hnv
        rcases hnu with ⟨T1, hT1⟩
        rcases hnv with ⟨T2, hT2⟩
        -- Both `T1` and `T2` must contain `t0` (otherwise `biUnion` agrees with `Λ`).
        have ht0_1 : t0 ∈ T1 := by
          by_contra hnot
          have heq : T1.biUnion Λu = T1.biUnion Λ :=
            Finset.biUnion_congr rfl fun t ht => by simp [Λu, ne_of_mem_of_not_mem ht hnot]
          rw [heq] at hT1; exact absurd (hR T1) (not_le.mpr hT1)
        have ht0_2 : t0 ∈ T2 := by
          by_contra hnot
          have heq : T2.biUnion Λv = T2.biUnion Λ :=
            Finset.biUnion_congr rfl fun t ht => by simp [Λv, ne_of_mem_of_not_mem ht hnot]
          rw [heq] at hT2; exact absurd (hR T2) (not_le.mpr hT2)
        let A := T1.biUnion Λu
        let B := T2.biUnion Λv
        -- `A ∪ B = (T1 ∪ T2).biUnion Λ` because `(Λ t0 \ {u}) ∪ (Λ t0 \ {v}) = Λ t0`.
        have hAB_union : (T1 ∪ T2).biUnion Λ ⊆ A ∪ B := by
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨t, ht, hxt⟩
          rw [Finset.mem_union]
          by_cases htt : t = t0
          · subst t
            by_cases hxu : x = u
            · right; refine Finset.mem_biUnion.mpr ⟨t0, ht0_2, ?_⟩
              simp [Λv, hxu, huv, hu]
            · left; refine Finset.mem_biUnion.mpr ⟨t0, ht0_1, ?_⟩
              simp [Λu, hxt, hxu]
          · rcases Finset.mem_union.mp ht with h1 | h2
            · left; exact Finset.mem_biUnion.mpr ⟨t, h1, by simp [Λu, htt, hxt]⟩
            · right; exact Finset.mem_biUnion.mpr ⟨t, h2, by simp [Λv, htt, hxt]⟩
        have hAB_inter : ((T1 ∩ T2).erase t0).biUnion Λ ⊆ A ∩ B := by
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨t, ht, hxt⟩
          rw [Finset.mem_erase, Finset.mem_inter] at ht
          rw [Finset.mem_inter]
          exact ⟨Finset.mem_biUnion.mpr ⟨t, ht.2.1, by simp [Λu, ht.1, hxt]⟩,
                 Finset.mem_biUnion.mpr ⟨t, ht.2.2, by simp [Λv, ht.1, hxt]⟩⟩
        have := finiteDimensional_span_finset (K := K) (A ∪ B)
        have := finiteDimensional_span_finset (K := K) (A ∩ B)
        have h_u_ge : (T1 ∪ T2).card ≤ Module.finrank K (Submodule.span K ((A ∪ B : Finset M) : Set M)) :=
          (hR (T1 ∪ T2)).trans (Submodule.finrank_mono (Submodule.span_mono (Finset.coe_subset.mpr hAB_union)))
        have h_i_ge : ((T1 ∩ T2).erase t0).card ≤
            Module.finrank K (Submodule.span K ((A ∩ B : Finset M) : Set M)) :=
          (hR ((T1 ∩ T2).erase t0)).trans
            (Submodule.finrank_mono (Submodule.span_mono (Finset.coe_subset.mpr hAB_inter)))
        have hsub := finrank_span_union_add_inter_le (K := K) A B
        have hcard_ui := Finset.card_union_add_card_inter T1 T2
        have herase : ((T1 ∩ T2).erase t0).card + 1 = (T1 ∩ T2).card :=
          Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨ht0_1, ht0_2⟩)
        change Module.finrank K (Submodule.span K (A : Set M)) < T1.card at hT1
        change Module.finrank K (Submodule.span K (B : Set M)) < T2.card at hT2
        omega
      rcases hor with hRu | hRv
      · obtain ⟨ℓ, hℓmem, hℓind⟩ := ih _ hcard_u Λu rfl hRu
        refine ⟨ℓ, fun t => ?_, hℓind⟩
        have hm := hℓmem t
        by_cases ht : t = t0
        · subst ht; simp only [Λu, Function.update_self] at hm; exact Finset.mem_of_mem_erase hm
        · simpa [Λu, ht] using hm
      · obtain ⟨ℓ, hℓmem, hℓind⟩ := ih _ hcard_v Λv rfl hRv
        refine ⟨ℓ, fun t => ?_, hℓind⟩
        have hm := hℓmem t
        by_cases ht : t = t0
        · subst ht; simp only [Λv, Function.update_self] at hm; exact Finset.mem_of_mem_erase hm
        · simpa [Λv, ht] using hm
    · -- Base case: every `Λ t` has cardinality 1 (`Λ t = {ℓ t}`).
      push Not at hbig
      have hcard1 : ∀ t : ι, (Λ t).card = 1 := fun t => by
        have h1 := Finset.card_pos.mpr (hne t)
        have h2 := hbig t
        omega
      choose ℓ hℓeq using fun t => Finset.card_eq_one.mp (hcard1 t)
      refine ⟨ℓ, fun t => by rw [hℓeq t]; exact Finset.mem_singleton_self _, ?_⟩
      -- `finrank (span (range ℓ)) ≥ Fintype.card ι` implies `LinearIndependent K ℓ`.
      have hbi : (Finset.univ : Finset ι).biUnion Λ = Finset.univ.image ℓ := by
        ext x; simp [hℓeq, eq_comm]
      have hrank := hR Finset.univ
      rw [Finset.card_univ, hbi, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hrank
      have hge : Fintype.card ι ≤ Module.finrank K (Submodule.span K (Set.range ℓ)) := hrank
      have : FiniteDimensional K (Submodule.span K (Set.range ℓ)) := by
        rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
        exact finiteDimensional_span_finset _
      exact linearIndependent_iff_card_le_finrank_span.mpr (by simpa [Set.finrank] using hge)

end Rado

end LeanCH.CFZ
