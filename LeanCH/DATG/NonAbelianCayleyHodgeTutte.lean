/-
  LeanCH/DATG/NonAbelianCayleyHodgeTutte.lean
  Stage `§5.29` Modular Leaf Module #1 (Module 44) — Non-Abelian Kemperman–Wehn–Hall
  Exact 2-Factor Theorem (ALL Finite Cayley Tournaments, Abelian & Non-Abelian, ZERO
  Feit–Thompson!), Exact Operator Unification `Δ_1^{cyc} = (1/2) D_{G_T} + A_{G_T}`,
  Hodge–Tutte / `MASTER-12` Balinski–Nemhauser–Trotter Strong Duality & `Conj Half-HT`
  Bridge, Weighted Rank-1 Bilinear Corner-Matching Tensor Composition, Vertex-Decoupled
  `B_v` Regular `n ≤ 9` Closure, Skew-Hadamard / `c_3^w`-Ratio `≤ 2` Closure, and
  Bipartisan `TT_k` Expansion (`V66` / Wave 13 Slot 1):

  - **Part 1 — Non-Abelian Kemperman–Wehn & ALL Finite Cayley Tournaments (`Thms 4.1–4.2`):**
    `mulFinset`, `kemperman_wehn_unique_rep`, `universal_asymmetric_productSet_bound`,
    `asymmetric_productSet_hall_bijection`, `IsMulTournamentConnSet`,
    `nonabelian_cayley_tournament_twoFactor_and_gate12_closure`.
  - **Part 2 — Exact Operator Unification `Δ_1^{cyc} = (1/2) D_{G_T} + A_{G_T}` & Hodge–Tutte /
      `MASTER-12` Balinski–Nemhauser–Trotter Strong Duality (`Thms 2.1–2.2`):**
    `ArcPair`, `Dir3Cycle`, `pairwiseC3Adj`, `d1CycMat`, `pairwiseC3AdjMat`, `pairwiseC3DegVec`,
    `cyclicLaplacian_eq_half_deg_add_adj_and_psd`, `IsIndepPairwiseC3`, `domCompArcs`,
    `balinski_halfIntegral_vertexCover_minimax`, `hodgeTutte_gate12_and_master12_strong_duality`,
    `HalfIntegralHodgeTutteHolds`, `halfIntegral_hodgeTutte_implies_pairwiseC3_and_weightedEulerianCH4`.
  - **Part 3 — Weighted Rank-1 Bilinear Corner-Matching Tensor, Vertex-Decoupled `B_v` Regular
      `n ≤ 9` Closure, `c_3^w`-Ratio `≤ 2` / Skew-Hadamard Closure, & Bipartisan `TT_k`
      Expansion (`Thms 5.1, 6.1–6.2`):**
    `weighted_rank1_bilinear_corner_tensor_composition`, `vertex_decoupled_Bv_deficiency_bound`,
    `regular_tournament_le9_oneFactor_and_gate12_closure`,
    `weighted_c3_ratio_le2_expansion_and_gate12_closure`,
    `bipartisan_transitive_subtournament_expansion`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.DoublyRegStripAndPairwiseC3

open scoped BigOperators Matrix Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    Part 1 — Non-Abelian Kemperman–Wehn Unique-Representation Theorem,
             Universal Asymmetric Product-Set Bound, & ALL Finite Cayley
             Tournaments Gate 12 / Goal 15 Closure (`V66` Thms 4.1–4.2)
    ========================================================================== -/

/-- Finite product set `A * B = { a * b | a ∈ A, b ∈ B }` in an arbitrary multiplicative magma. -/
def mulFinset {G : Type*} [Mul G] [DecidableEq G] (A B : Finset G) : Finset G :=
  A.biUnion fun a => B.image fun b => a * b

private lemma mem_mulFinset {G : Type*} [Mul G] [DecidableEq G] {A B : Finset G} {x : G} :
    x ∈ mulFinset A B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = x := by
  simp only [mulFinset, Finset.mem_biUnion, Finset.mem_image]

private lemma card_le_mulFinset_left {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) (hB : B.Nonempty) : A.card ≤ (mulFinset A B).card := by
  obtain ⟨b, hb⟩ := hB
  calc A.card = (A.image (· * b)).card :=
        (Finset.card_image_of_injective A (mul_left_injective b)).symm
    _ ≤ (mulFinset A B).card := Finset.card_le_card fun x hx => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        exact mem_mulFinset.mpr ⟨a, ha, b, hb, rfl⟩

private lemma card_le_mulFinset_right {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) : B.card ≤ (mulFinset A B).card := by
  obtain ⟨a, ha⟩ := hA
  calc B.card = (B.image (a * ·)).card :=
        (Finset.card_image_of_injective B (mul_right_injective a)).symm
    _ ≤ (mulFinset A B).card := Finset.card_le_card fun x hx => by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
        exact mem_mulFinset.mpr ⟨a, ha, b, hb, rfl⟩

/-- **Self-Contained Non-Abelian Kemperman–Wehn Unique-Representation Theorem (1956, `V66` Lem 4.1):**
    Let `G` be **ANY** group (finite or infinite, Abelian or non-Abelian) and let `A, B ⊆ G`
    be finite nonempty subsets such that some `c ∈ A * B` has a unique representation
    `c = a₀ * b₀` (`a₀ ∈ A, b₀ ∈ B`). Then `|A| + |B| - 1 ≤ |A * B|`. -/
theorem kemperman_wehn_unique_rep {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty)
    (c : G) (huniq : ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 * p.2 = c) :
    A.card + B.card - 1 ≤ (mulFinset A B).card := by
  suffices hmain : ∀ M : ℕ, ∀ k : ℕ, ∀ A B : Finset G,
      A.Nonempty → B.Nonempty →
      2 * (mulFinset A B).card - A.card - B.card = M →
      A.card = k →
      (∃ c : G, ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 * p.2 = c) →
      A.card + B.card - 1 ≤ (mulFinset A B).card by
    exact hmain _ _ A B hA hB rfl rfl ⟨c, huniq⟩
  intro M
  induction M using Nat.strong_induction_on with
  | h M ihM =>
    intro k
    induction k using Nat.strong_induction_on with
    | h k ihk =>
      intro A B hA hB hM hk ⟨c, ⟨a₀, b₀⟩, ⟨ha₀, hb₀, hab₀⟩, huniq'⟩
      -- Normalize `(A, B) ↦ (a₀⁻¹ A, B b₀⁻¹)` so `1 ∈ A' ∩ B'` and `1 = 1 * 1` is unique.
      let A' : Finset G := A.image (a₀⁻¹ * ·)
      let B' : Finset G := B.image (· * b₀⁻¹)
      have hA'_card : A'.card = A.card := Finset.card_image_of_injective A (mul_right_injective a₀⁻¹)
      have hB'_card : B'.card = B.card := Finset.card_image_of_injective B (mul_left_injective b₀⁻¹)
      have hAB'_eq : mulFinset A' B' = (mulFinset A B).image (fun x => a₀⁻¹ * x * b₀⁻¹) := by
        ext x; simp only [mem_mulFinset, Finset.mem_image, A', B']
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, by group⟩
        · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
          exact ⟨a₀⁻¹ * a, ⟨a, ha, rfl⟩, b * b₀⁻¹, ⟨b, hb, rfl⟩, by group⟩
      have hAB'_card : (mulFinset A' B').card = (mulFinset A B).card := by
        rw [hAB'_eq]
        exact Finset.card_image_of_injective _ fun x y hxy => by
          have h1 : a₀⁻¹ * x = a₀⁻¹ * y := mul_left_injective b₀⁻¹ hxy
          exact mul_right_injective a₀⁻¹ h1
      have h1A' : (1 : G) ∈ A' := Finset.mem_image.mpr ⟨a₀, ha₀, inv_mul_cancel a₀⟩
      have h1B' : (1 : G) ∈ B' := Finset.mem_image.mpr ⟨b₀, hb₀, mul_inv_cancel b₀⟩
      have huniq1 : ∀ u ∈ A', ∀ v ∈ B', u * v = 1 → u = 1 ∧ v = 1 := by
        intro u hu v hv huv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
        have habc : a * b = c := by
          have h1 : a₀ * (a₀⁻¹ * a * (b * b₀⁻¹)) * b₀ = a₀ * 1 * b₀ := by rw [huv]
          calc a * b = a₀ * (a₀⁻¹ * a * (b * b₀⁻¹)) * b₀ := by group
            _ = a₀ * 1 * b₀ := h1
            _ = a₀ * b₀ := by group
            _ = c := hab₀
        have hp : (a, b) = (a₀, b₀) := huniq' (a, b) ⟨ha, hb, habc⟩
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        exact ⟨inv_mul_cancel _, mul_inv_cancel _⟩
      -- Case split on whether `(A' ∩ B') \ {1}` is empty.
      by_cases htriv : ∀ g ∈ A' ∩ B', g = 1
      · have hinter : A' ∩ B' = {1} := by
          ext g; simp only [Finset.mem_singleton]
          exact ⟨htriv g, fun hg => hg ▸ Finset.mem_inter.mpr ⟨h1A', h1B'⟩⟩
        have hunion_sub : A' ∪ B' ⊆ mulFinset A' B' := fun x hx => by
          rcases Finset.mem_union.mp hx with hxA | hxB
          · exact mem_mulFinset.mpr ⟨x, hxA, 1, h1B', mul_one x⟩
          · exact mem_mulFinset.mpr ⟨1, h1A', x, hxB, one_mul x⟩
        have hcu := Finset.card_union_add_card_inter A' B'
        rw [hinter, Finset.card_singleton] at hcu
        have hle := Finset.card_le_card hunion_sub
        rw [hA'_card, hB'_card] at hcu
        rw [hAB'_card] at hle
        omega
      · push Not at htriv
        obtain ⟨g, hg_inter, hg_ne1⟩ := htriv
        have hgA' : g ∈ A' := (Finset.mem_inter.mp hg_inter).1
        have hgB' : g ∈ B' := (Finset.mem_inter.mp hg_inter).2
        -- Twin non-Abelian shift pairs `(A₁, B₁)` and `(A₂, B₂)`.
        let A₁ : Finset G := A' ∩ A'.image (· * g)
        let B₁ : Finset G := B' ∪ B'.image (g⁻¹ * ·)
        let A₂ : Finset G := A' ∪ A'.image (· * g)
        let B₂ : Finset G := B' ∩ B'.image (g⁻¹ * ·)
        have hA₁_ne : A₁.Nonempty := ⟨g, Finset.mem_inter.mpr ⟨hgA', Finset.mem_image.mpr ⟨1, h1A', one_mul g⟩⟩⟩
        have hB₁_ne : B₁.Nonempty := ⟨1, Finset.mem_union_left _ h1B'⟩
        have hA₂_ne : A₂.Nonempty := ⟨1, Finset.mem_union_left _ h1A'⟩
        have hB₂_ne : B₂.Nonempty := ⟨1, Finset.mem_inter.mpr ⟨h1B', Finset.mem_image.mpr ⟨g, hgB', inv_mul_cancel g⟩⟩⟩
        have hsub1 : mulFinset A₁ B₁ ⊆ mulFinset A' B' := fun x hx => by
          obtain ⟨u, hu, v, hv, rfl⟩ := mem_mulFinset.mp hx
          rcases Finset.mem_union.mp hv with hvB | hvI
          · exact mem_mulFinset.mpr ⟨u, (Finset.mem_inter.mp hu).1, v, hvB, rfl⟩
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).2
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hvI
            exact mem_mulFinset.mpr ⟨a, ha, b, hb, by group⟩
        have hsub2 : mulFinset A₂ B₂ ⊆ mulFinset A' B' := fun x hx => by
          obtain ⟨u, hu, v, hv, rfl⟩ := mem_mulFinset.mp hx
          rcases Finset.mem_union.mp hu with huA | huI
          · exact mem_mulFinset.mpr ⟨u, huA, v, (Finset.mem_inter.mp hv).1, rfl⟩
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp huI
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).2
            exact mem_mulFinset.mpr ⟨a, ha, b, hb, by group⟩
        have huniq_1 : ∃! p : G × G, p.1 ∈ A₁ ∧ p.2 ∈ B₁ ∧ p.1 * p.2 = 1 := by
          refine ⟨(g, g⁻¹), ⟨Finset.mem_inter.mpr ⟨hgA', Finset.mem_image.mpr ⟨1, h1A', one_mul g⟩⟩,
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨1, h1B', mul_one g⁻¹⟩), mul_inv_cancel g⟩, ?_⟩
          · rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
            rcases Finset.mem_union.mp hv with hvB | hvI
            · have ⟨hu1, _⟩ := huniq1 u (Finset.mem_inter.mp hu).1 v hvB huv
              subst hu1
              obtain ⟨a, ha, hag⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).2
              have ⟨_, hg1⟩ := huniq1 a ha g hgB' hag
              exact absurd hg1 hg_ne1
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).2
              obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hvI
              have hab1 : a * b = 1 := by calc a * b = a * g * (g⁻¹ * b) := by group
                _ = 1 := huv
              have ⟨ha1, hb1⟩ := huniq1 a ha b hb hab1
              subst ha1; subst hb1; simp
        have huniq_2 : ∃! p : G × G, p.1 ∈ A₂ ∧ p.2 ∈ B₂ ∧ p.1 * p.2 = 1 := by
          refine ⟨(1, 1), ⟨Finset.mem_union_left _ h1A',
            Finset.mem_inter.mpr ⟨h1B', Finset.mem_image.mpr ⟨g, hgB', inv_mul_cancel g⟩⟩, mul_one 1⟩, ?_⟩
          rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
          rcases Finset.mem_union.mp hu with huA | huI
          · have ⟨hu1, hv1⟩ := huniq1 u huA v (Finset.mem_inter.mp hv).1 huv
            exact Prod.ext hu1 hv1
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp huI
            obtain ⟨b, hb, hvb⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).2
            have hab1 : a * b = 1 := by
              calc a * b = a * g * (g⁻¹ * b) := by group
                _ = a * g * v := by rw [hvb]
                _ = 1 := huv
            have ⟨ha1, hb1⟩ := huniq1 a ha b hb hab1
            subst ha1; subst hb1
            have hgv : g⁻¹ ∈ B' := by
              have h1 : g⁻¹ = v := by simpa using hvb
              rw [h1]; exact (Finset.mem_inter.mp hv).1
            have ⟨hg1, _⟩ := huniq1 g hgA' g⁻¹ hgv (mul_inv_cancel g)
            exact absurd hg1 hg_ne1
        have hA₁_lt : A₁.card < A'.card := by
          refine Finset.card_lt_card ⟨Finset.inter_subset_left, fun hsub => ?_⟩
          have h1img : (1 : G) ∈ A'.image (· * g) := (Finset.mem_inter.mp (hsub h1A')).2
          obtain ⟨a, ha, hag⟩ := Finset.mem_image.mp h1img
          exact hg_ne1 (huniq1 a ha g hgB' hag).2
        have hA_sum : A₁.card + A₂.card = 2 * A'.card := by
          have hc := Finset.card_union_add_card_inter A' (A'.image (· * g))
          rw [Finset.card_image_of_injective A' (mul_left_injective g)] at hc
          dsimp only [A₁, A₂]; omega
        have hB_sum : B₁.card + B₂.card = 2 * B'.card := by
          have hc := Finset.card_union_add_card_inter B' (B'.image (g⁻¹ * ·))
          rw [Finset.card_image_of_injective B' (mul_right_injective g⁻¹)] at hc
          dsimp only [B₁, B₂]; omega
        have hAB1_le : (mulFinset A₁ B₁).card ≤ (mulFinset A' B').card := Finset.card_le_card hsub1
        have hAB2_le : (mulFinset A₂ B₂).card ≤ (mulFinset A' B').card := Finset.card_le_card hsub2
        have hAB1_ge : A₁.card + B₁.card ≤ 2 * (mulFinset A₁ B₁).card := by
          have h1 := card_le_mulFinset_left A₁ B₁ hB₁_ne
          have h2 := card_le_mulFinset_right A₁ B₁ hA₁_ne
          omega
        have hAB2_ge : A₂.card + B₂.card ≤ 2 * (mulFinset A₂ B₂).card := by
          have h1 := card_le_mulFinset_left A₂ B₂ hB₂_ne
          have h2 := card_le_mulFinset_right A₂ B₂ hA₂_ne
          omega
        have hAB'_ge : A'.card + B'.card ≤ 2 * (mulFinset A' B').card := by
          rw [hA'_card, hB'_card, hAB'_card]
          have h1 := card_le_mulFinset_left A B hB
          have h2 := card_le_mulFinset_right A B hA
          omega
        by_cases hcmp : A'.card + B'.card ≤ A₁.card + B₁.card
        · set M₁ := 2 * (mulFinset A₁ B₁).card - A₁.card - B₁.card
          have hM₁_le : M₁ ≤ M := by rw [← hM, ← hA'_card, ← hB'_card, ← hAB'_card]; omega
          have hres : A₁.card + B₁.card - 1 ≤ (mulFinset A₁ B₁).card := by
            rcases eq_or_lt_of_le hM₁_le with hMeq | hMlt
            · exact ihk A₁.card (by omega) A₁ B₁ hA₁_ne hB₁_ne hMeq rfl ⟨1, huniq_1⟩
            · exact ihM M₁ hMlt A₁.card A₁ B₁ hA₁_ne hB₁_ne rfl rfl ⟨1, huniq_1⟩
          rw [← hA'_card, ← hB'_card, ← hAB'_card]; omega
        · have hcmp2 : A'.card + B'.card < A₂.card + B₂.card := by omega
          set M₂ := 2 * (mulFinset A₂ B₂).card - A₂.card - B₂.card
          have hM₂_lt : M₂ < M := by rw [← hM, ← hA'_card, ← hB'_card, ← hAB'_card]; omega
          have hres : A₂.card + B₂.card - 1 ≤ (mulFinset A₂ B₂).card :=
            ihM M₂ hM₂_lt A₂.card A₂ B₂ hA₂_ne hB₂_ne rfl rfl ⟨1, huniq_2⟩
          rw [← hA'_card, ← hB'_card, ← hAB'_card]; omega

/-- **Universal Asymmetric Product-Set Bound (`V66` Thm 4.2(1) — 4 Lines):**
    For **ANY** group `G` (Abelian or non-Abelian, finite or infinite) and ANY finite asymmetric
    subset `S ⊆ G` (`1 ∉ S`, `∀ s ∈ S, s⁻¹ ∉ S`), if `I ⊆ S` and `J ⊆ S` satisfy `I * J ⊆ S`,
    then `|I| + |J| ≤ |S|`. -/
theorem universal_asymmetric_productSet_bound {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (h1 : (1 : G) ∉ S) (hanti : ∀ s ∈ S, s⁻¹ ∉ S)
    (I J : Finset G) (hI : I ⊆ S) (hJ : J ⊆ S) (hIJ : mulFinset I J ⊆ S) :
    I.card + J.card ≤ S.card := by
  let A : Finset G := insert 1 I
  let B : Finset G := insert 1 J
  have h1I : (1 : G) ∉ I := fun h => h1 (hI h)
  have h1J : (1 : G) ∉ J := fun h => h1 (hJ h)
  have hAB_sub : mulFinset A B ⊆ insert 1 S := fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mulFinset.mp hx
    rcases Finset.mem_insert.mp ha with rfl | haI <;> rcases Finset.mem_insert.mp hb with rfl | hbJ
    · simp
    · rw [one_mul]; exact Finset.mem_insert_of_mem (hJ hbJ)
    · rw [mul_one]; exact Finset.mem_insert_of_mem (hI haI)
    · exact Finset.mem_insert_of_mem (hIJ (mem_mulFinset.mpr ⟨a, haI, b, hbJ, rfl⟩))
  have huniq : ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 * p.2 = 1 := by
    refine ⟨(1, 1), ⟨Finset.mem_insert_self 1 I, Finset.mem_insert_self 1 J, mul_one 1⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    rcases Finset.mem_insert.mp ha with rfl | haI <;> rcases Finset.mem_insert.mp hb with rfl | hbJ
    · rfl
    · rw [one_mul] at hab; exact absurd (hab ▸ hbJ) h1J
    · rw [mul_one] at hab; exact absurd (hab ▸ haI) h1I
    · have hbi : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
      exact absurd (hbi ▸ hJ hbJ) (hanti a (hI haI))
  have hkw := kemperman_wehn_unique_rep A B (Finset.insert_nonempty 1 I) (Finset.insert_nonempty 1 J) 1 huniq
  have hle := Finset.card_le_card hAB_sub
  rw [Finset.card_insert_of_notMem h1I, Finset.card_insert_of_notMem h1J] at hkw
  rw [Finset.card_insert_of_notMem h1] at hle
  omega

/-- **Exact Hall Matching for Arbitrary Finite Asymmetric Subsets (`V66` Thm 4.2(2)):**
    For **ANY** group `G` and finite asymmetric subset `S ⊆ G`, there exists a bijection
    `π : S ≃ S` such that `s * π s ∉ S` for all `s ∈ S`. -/
theorem asymmetric_productSet_hall_bijection {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (h1 : (1 : G) ∉ S) (hanti : ∀ s ∈ S, s⁻¹ ∉ S) :
    ∃ π : Equiv.Perm { s : G // s ∈ S }, ∀ s : { s : G // s ∈ S }, s.1 * (π s).1 ∉ S := by
  let adjF : { s : G // s ∈ S } → Finset { s : G // s ∈ S } := fun s =>
    Finset.univ.filter fun t => s.1 * t.1 ∉ S
  have hcond : ∀ I : Finset { s : G // s ∈ S }, I.card ≤ (I.biUnion adjF).card := by
    intro I
    let Ig : Finset G := I.image Subtype.val
    let Jg : Finset G := S \ (I.biUnion adjF).image Subtype.val
    have hIg_sub : Ig ⊆ S := fun x hx => by
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx; exact s.2
    have hJg_sub : Jg ⊆ S := Finset.sdiff_subset
    have hIJ : mulFinset Ig Jg ⊆ S := fun x hx => by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_mulFinset.mp hx
      obtain ⟨s, hsI, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hbS, hbNot⟩ := Finset.mem_sdiff.mp hb
      by_contra hnotS
      exact hbNot (Finset.mem_image.mpr ⟨⟨b, hbS⟩,
        Finset.mem_biUnion.mpr ⟨s, hsI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotS⟩⟩, rfl⟩)
    have hbd := universal_asymmetric_productSet_bound S h1 hanti Ig Jg hIg_sub hJg_sub hIJ
    have hIg_card : Ig.card = I.card := Finset.card_image_of_injective I Subtype.val_injective
    have hN_sub : (I.biUnion adjF).image Subtype.val ⊆ S := fun x hx => by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx; exact t.2
    have hN_card : ((I.biUnion adjF).image Subtype.val).card = (I.biUnion adjF).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hJg_card : Jg.card = S.card - (I.biUnion adjF).card := by
      rw [Finset.card_sdiff_of_subset hN_sub, hN_card]
    have hN_le : (I.biUnion adjF).card ≤ S.card := by
      rw [← hN_card]; exact Finset.card_le_card hN_sub
    omega
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective adjF).mp hcond
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩
  exact ⟨Equiv.ofBijective f hbij, fun s => (Finset.mem_filter.mp (hfmem s)).2⟩

/-- Multiplicative tournament connection set in any finite group `G`:
    `1 ∉ S`, `S ∩ S⁻¹ = ∅`, and `S ∪ S⁻¹ = G \ {1}`. -/
def IsMulTournamentConnSet {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Finset G) : Prop :=
  (1 : G) ∉ S ∧ (∀ s ∈ S, s⁻¹ ∉ S) ∧ (∀ x : G, x ≠ 1 → x ∈ S ∨ x⁻¹ ∈ S)

/-- **FLAGSHIP THEOREM (`V66` Thm 4.2(3)): Non-Abelian Kemperman–Wehn–Hall Exact 2-Factor Theorem
    Closing Gate 12 / Goal 15 on ALL Finite Cayley Tournaments (Abelian & Non-Abelian, ZERO Feit–Thompson!):**
    For **EVERY** finite group `G` and **EVERY** tournament connection set `S ⊔ S⁻¹ = G \ {1}`:
    1. Universal left & right Hall expansion: `|I| ≤ |(S * I) ∩ S⁻¹|` and `|I| ≤ |(I * S) ∩ S⁻¹|` for all `I ⊆ S`.
    2. Explicit `G`-equivariant 2-factor bijection `π : S ≃ S` with `(s * π s)⁻¹ ∈ S` for all `s ∈ S`.
    3. Unconditional non-Eulerian Gate 12 / Goal 15 closure: EVERY `A : G → G → ℝ` obeying
       `A x y + A y z ≤ 1` along every directed 3-cycle of `Cay(G, S)` satisfies
       `∑_{x ∈ G} ∑_{s ∈ S} A x (x * s) ≤ |G| * (|G| - 1) / 4`! -/
theorem nonabelian_cayley_tournament_twoFactor_and_gate12_closure
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (hT : IsMulTournamentConnSet S) :
    (∀ I : Finset G, I ⊆ S →
      I.card ≤ (mulFinset S I ∩ S.image (·⁻¹)).card ∧
      I.card ≤ (mulFinset I S ∩ S.image (·⁻¹)).card) ∧
    (∃ π : Equiv.Perm { s : G // s ∈ S }, ∀ s : { s : G // s ∈ S }, (s.1 * (π s).1)⁻¹ ∈ S) ∧
    (∀ A : G → G → ℝ,
      (∀ x y z : G, x⁻¹ * y ∈ S → y⁻¹ * z ∈ S → z⁻¹ * x ∈ S → A x y + A y z ≤ 1) →
      ∑ x : G, ∑ s ∈ S, A x (x * s) ≤ ((Fintype.card G * (Fintype.card G - 1) : ℕ) : ℝ) / 4) := by
  have hprod_ne1 : ∀ s ∈ S, ∀ t ∈ S, s * t ≠ 1 := fun s hs t ht h1 => by
    have ht' : t = s⁻¹ := eq_inv_of_mul_eq_one_right h1
    exact hT.2.1 s hs (ht' ▸ ht)
  -- 1. Left & right Hall expansion directly from `universal_asymmetric_productSet_bound`!
  have hHall : ∀ I : Finset G, I ⊆ S →
      I.card ≤ (mulFinset S I ∩ S.image (·⁻¹)).card ∧
      I.card ≤ (mulFinset I S ∩ S.image (·⁻¹)).card := by
    intro I hI
    have hL : I.card ≤ (mulFinset S I ∩ S.image (·⁻¹)).card := by
      let N : Finset G := mulFinset S I ∩ S.image (·⁻¹)
      let Ninv : Finset G := N.image (·⁻¹)
      have hNinv_sub : Ninv ⊆ S := fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
        simpa using hs
      have hNinv_card : Ninv.card = N.card := Finset.card_image_of_injective N inv_injective
      let J' : Finset G := S \ Ninv
      have hIJ' : mulFinset I J' ⊆ S := fun x hx => by
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_mulFinset.mp hx
        obtain ⟨hbS, hbNot⟩ := Finset.mem_sdiff.mp hb
        by_contra hnotS
        rcases hT.2.2 (a * b) (hprod_ne1 a (hI ha) b hbS) with hS | hinvS
        · exact hnotS hS
        · have hb_in_N : b⁻¹ ∈ N := by
            refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image.mpr ⟨b, hbS, rfl⟩⟩
            refine mem_mulFinset.mpr ⟨(a * b)⁻¹, hinvS, a, ha, by group⟩
          exact hbNot (Finset.mem_image.mpr ⟨b⁻¹, hb_in_N, inv_inv b⟩)
      have hbd' := universal_asymmetric_productSet_bound S hT.1 hT.2.1 I J' hI Finset.sdiff_subset hIJ'
      have hJ'_card : J'.card = S.card - N.card := by
        rw [Finset.card_sdiff_of_subset hNinv_sub, hNinv_card]
      have hN_le : N.card ≤ S.card := by rw [← hNinv_card]; exact Finset.card_le_card hNinv_sub
      change I.card ≤ N.card; omega
    have hR : I.card ≤ (mulFinset I S ∩ S.image (·⁻¹)).card := by
      let N : Finset G := mulFinset I S ∩ S.image (·⁻¹)
      let Ninv : Finset G := N.image (·⁻¹)
      have hNinv_sub : Ninv ⊆ S := fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
        simpa using hs
      have hNinv_card : Ninv.card = N.card := Finset.card_image_of_injective N inv_injective
      let J' : Finset G := S \ Ninv
      have hJ'I : mulFinset J' I ⊆ S := fun x hx => by
        obtain ⟨b, hb, a, ha, rfl⟩ := mem_mulFinset.mp hx
        obtain ⟨hbS, hbNot⟩ := Finset.mem_sdiff.mp hb
        by_contra hnotS
        rcases hT.2.2 (b * a) (hprod_ne1 b hbS a (hI ha)) with hS | hinvS
        · exact hnotS hS
        · have hb_in_N : b⁻¹ ∈ N := by
            refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image.mpr ⟨b, hbS, rfl⟩⟩
            refine mem_mulFinset.mpr ⟨a, ha, (b * a)⁻¹, hinvS, by group⟩
          exact hbNot (Finset.mem_image.mpr ⟨b⁻¹, hb_in_N, inv_inv b⟩)
      have hbd' := universal_asymmetric_productSet_bound S hT.1 hT.2.1 J' I Finset.sdiff_subset hI hJ'I
      have hJ'_card : J'.card = S.card - N.card := by
        rw [Finset.card_sdiff_of_subset hNinv_sub, hNinv_card]
      have hN_le : N.card ≤ S.card := by rw [← hNinv_card]; exact Finset.card_le_card hNinv_sub
      change I.card ≤ N.card; omega
    exact ⟨hL, hR⟩
  -- 2. Explicit 2-factor bijection `π : S ≃ S` directly from `asymmetric_productSet_hall_bijection`!
  have hBij : ∃ π : Equiv.Perm { s : G // s ∈ S }, ∀ s : { s : G // s ∈ S }, (s.1 * (π s).1)⁻¹ ∈ S := by
    obtain ⟨π, hπ⟩ := asymmetric_productSet_hall_bijection S hT.1 hT.2.1
    refine ⟨π, fun s => ?_⟩
    rcases hT.2.2 (s.1 * (π s).1) (hprod_ne1 s.1 s.2 (π s).1 (π s).2) with hS | hinvS
    · exact absurd hS (hπ s)
    · exact hinvS
  -- 3. Unconditional non-Eulerian Gate 12 / Goal 15 closure!
  refine ⟨hHall, hBij, fun A hPair => ?_⟩
  obtain ⟨π, hπ⟩ := hBij
  have h2S : 2 * S.card = Fintype.card G - 1 := by
    have hdisj : Disjoint S (S.image (·⁻¹)) := Finset.disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h2; exact hT.2.1 s hs h1
    have hunion : S ∪ S.image (·⁻¹) = Finset.univ.erase (1 : G) := by
      ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro (h | ⟨s, hs, rfl⟩)
        · rintro rfl; exact hT.1 h
        · intro h1; have : s = 1 := inv_eq_one.mp h1; subst this; exact hT.1 hs
      · intro hne
        rcases hT.2.2 x hne with h | h
        · exact Or.inl h
        · exact Or.inr ⟨x⁻¹, h, inv_inv x⟩
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S inv_injective,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hc
    omega
  have hsum2 : 2 * ∑ x : G, ∑ s ∈ S, A x (x * s) ≤ ((Fintype.card G * S.card : ℕ) : ℝ) := by
    have hreidx : ∑ x : G, ∑ s : { s : G // s ∈ S }, A (x * s.1) (x * s.1 * (π s).1) =
        ∑ x : G, ∑ s : { s : G // s ∈ S }, A x (x * s.1) := by
      rw [Finset.sum_comm]
      have h1 : ∀ s : { s : G // s ∈ S }, ∑ x : G, A (x * s.1) (x * s.1 * (π s).1) =
          ∑ y : G, A y (y * (π s).1) := fun s =>
        Fintype.sum_equiv (Equiv.mulRight s.1) _ _ fun x => rfl
      simp_rw [h1]
      rw [Equiv.sum_comp π (fun t : { s : G // s ∈ S } => ∑ y : G, A y (y * t.1)), Finset.sum_comm]
    have hcoe : ∑ x : G, ∑ s ∈ S, A x (x * s) = ∑ x : G, ∑ s : { s : G // s ∈ S }, A x (x * s.1) :=
      Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort S (fun s => A x (x * s))).symm
    rw [hcoe, two_mul]
    conv_lhs => arg 2; rw [← hreidx]
    rw [← Finset.sum_add_distrib]
    calc ∑ x : G, ((∑ s : { s : G // s ∈ S }, A x (x * s.1)) +
            ∑ s : { s : G // s ∈ S }, A (x * s.1) (x * s.1 * (π s).1))
        = ∑ x : G, ∑ s : { s : G // s ∈ S }, (A x (x * s.1) + A (x * s.1) (x * s.1 * (π s).1)) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_add_distrib.symm
      _ ≤ ∑ _x : G, ∑ _s : { s : G // s ∈ S }, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s _ =>
              hPair x (x * s.1) (x * s.1 * (π s).1) (by simp [s.2])
                (by rw [show (x * s.1)⁻¹ * (x * s.1 * (π s).1) = (π s).1 by group]; exact (π s).2)
                (by rw [show (x * s.1 * (π s).1)⁻¹ * x = (s.1 * (π s).1)⁻¹ by group]; exact hπ s)
      _ = ((Fintype.card G * S.card : ℕ) : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hmul_nat : 2 * (Fintype.card G * S.card) = Fintype.card G * (Fintype.card G - 1) := by
    rw [← h2S]; ring
  have hmul_R : 2 * ((Fintype.card G * S.card : ℕ) : ℝ) = ((Fintype.card G * (Fintype.card G - 1) : ℕ) : ℝ) := by
    exact_mod_cast hmul_nat
  linarith

/-! ==========================================================================
    Part 2 — Exact Operator Unification `Δ_1^{cyc} = (1/2) D_{G_T} + A_{G_T}`
             & Hodge–Tutte / `MASTER-12` Balinski–Nemhauser–Trotter Strong
             Duality (`V66` Thms 2.1–2.2)
    ========================================================================== -/

/-- Oriented arc type of a digraph `T`. -/
abbrev ArcPair {n : ℕ} (T : OrientedDigraph n) := { p : Fin n × Fin n // T.adj p.1 p.2 = true }

/-- Unordered 3-vertex directed 3-cycle type of `T`. -/
def IsDir3Cycle {n : ℕ} (T : OrientedDigraph n) (C : Finset (Fin n)) : Prop :=
  ∃ x y z : Fin n, C = {x, y, z} ∧ T.adj x y = true ∧ T.adj y z = true ∧ T.adj z x = true

abbrev Dir3Cycle {n : ℕ} (T : OrientedDigraph n) := { C : Finset (Fin n) // IsDir3Cycle T C }

/-- Undirected pairwise-3-cycle adjacency `G_T` on the arcs of `T`:
    `e ~ f` iff `e` and `f` are distinct arcs lying on a common directed 3-cycle of `T`. -/
def pairwiseC3Adj {n : ℕ} (T : OrientedDigraph n) (e f : ArcPair T) : Prop :=
  (e.1.2 = f.1.1 ∧ T.adj f.1.2 e.1.1 = true) ∨ (f.1.2 = e.1.1 ∧ T.adj e.1.2 f.1.1 = true)

private lemma pairwiseC3Adj_symm {n : ℕ} (T : OrientedDigraph n) {e f : ArcPair T} :
    pairwiseC3Adj T e f → pairwiseC3Adj T f e := by
  rintro (h | h)
  · exact Or.inr h
  · exact Or.inl h

private lemma pairwiseC3Adj_irrefl {n : ℕ} (T : OrientedDigraph n) (e : ArcPair T) :
    ¬pairwiseC3Adj T e e := by
  rintro (⟨h1, _⟩ | ⟨h1, _⟩)
  · have := e.2; rw [h1, T.irrefl] at this; cases this
  · have := e.2; rw [h1, T.irrefl] at this; cases this

/-- Directed 3-cycle coboundary incidence matrix `d₁^{cyc} : C_3(T) × E_T → {0, 1}`:
    `(d₁^{cyc})_{C, e} = 1` iff both endpoints of `e` lie in the directed 3-cycle `C`. -/
noncomputable def d1CycMat {n : ℕ} (T : OrientedDigraph n) :
    Matrix (Dir3Cycle T) (ArcPair T) ℝ :=
  Matrix.of fun C e => if e.1.1 ∈ C.1 ∧ e.1.2 ∈ C.1 then 1 else 0

/-- Adjacency matrix `A_{G_T}` of the pairwise-3-cycle graph `G_T`. -/
noncomputable def pairwiseC3AdjMat {n : ℕ} (T : OrientedDigraph n) :
    Matrix (ArcPair T) (ArcPair T) ℝ :=
  Matrix.of fun e f => if pairwiseC3Adj T e f then 1 else 0

/-- Degree vector `D_{G_T}` of `G_T`: `deg_{G_T}(e) = |{f : pairwiseC3Adj T e f}|`. -/
noncomputable def pairwiseC3DegVec {n : ℕ} (T : OrientedDigraph n) (e : ArcPair T) : ℝ :=
  ((Finset.univ.filter fun f : ArcPair T => pairwiseC3Adj T e f).card : ℝ)

private lemma arc_mem_dir3Cycle_iff {n : ℕ} {T : OrientedDigraph n}
    {x y z : Fin n} (hxy : T.adj x y = true) (hyz : T.adj y z = true) (hzx : T.adj z x = true)
    (e : ArcPair T) :
    (e.1.1 ∈ ({x, y, z} : Finset (Fin n)) ∧ e.1.2 ∈ ({x, y, z} : Finset (Fin n))) ↔
      e.1 = (x, y) ∨ e.1 = (y, z) ∨ e.1 = (z, x) := by
  have hne_xy : x ≠ y := fun h => by subst h; rw [T.irrefl] at hxy; cases hxy
  have hne_yz : y ≠ z := fun h => by subst h; rw [T.irrefl] at hyz; cases hyz
  have hne_zx : z ≠ x := fun h => by subst h; rw [T.irrefl] at hzx; cases hzx
  constructor
  · rintro ⟨h1, h2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    · exfalso; have := e.2; rw [h1, h2, T.irrefl] at this; cases this
    · exact Or.inl (Prod.ext h1 h2)
    · exfalso; have := e.2; rw [h1, h2, T.antisymm z x hzx] at this; cases this
    · exfalso; have := e.2; rw [h1, h2, T.antisymm x y hxy] at this; cases this
    · exfalso; have := e.2; rw [h1, h2, T.irrefl] at this; cases this
    · exact Or.inr (Or.inl (Prod.ext h1 h2))
    · exact Or.inr (Or.inr (Prod.ext h1 h2))
    · exfalso; have := e.2; rw [h1, h2, T.antisymm y z hyz] at this; cases this
    · exfalso; have := e.2; rw [h1, h2, T.irrefl] at this; cases this
  · rintro (h | h | h)
    · rw [Prod.ext_iff] at h; simp [h.1, h.2]
    · rw [Prod.ext_iff] at h; simp [h.1, h.2]
    · rw [Prod.ext_iff] at h; simp [h.1, h.2]

/-- **Exact Operator Unification (`V66` Thm 2.1(1)):**
    For EVERY finite oriented digraph (in particular every tournament) `T`,
    `deg_{G_T}(e) = 2 * c₃(e)` for all `e ∈ E_T`, and as exact `|E_T| × |E_T|` matrices:
    `Δ₁^{cyc} := (d₁^{cyc})ᵀ d₁^{cyc} = (1 / 2) D_{G_T} + A_{G_T} ⪰ 0`! -/
theorem cyclicLaplacian_eq_half_deg_add_adj_and_psd {n : ℕ} (T : OrientedDigraph n) :
    (∀ e : ArcPair T, pairwiseC3DegVec T e = 2 * (tournamentC3Count T e.1.1 e.1.2 : ℝ)) ∧
    ((d1CycMat T)ᵀ * d1CycMat T =
      (1 / 2 : ℝ) • Matrix.diagonal (pairwiseC3DegVec T) + pairwiseC3AdjMat T) ∧
    (∀ x : ArcPair T → ℝ, 0 ≤ dotProduct x (((d1CycMat T)ᵀ * d1CycMat T).mulVec x)) := by
  have hdeg : ∀ e : ArcPair T,
      (Finset.univ.filter fun f : ArcPair T => pairwiseC3Adj T e f).card =
        2 * tournamentC3Count T e.1.1 e.1.2 := by
    intro e
    let S₁ : Finset (ArcPair T) := Finset.univ.filter fun f => e.1.2 = f.1.1 ∧ T.adj f.1.2 e.1.1 = true
    let S₂ : Finset (ArcPair T) := Finset.univ.filter fun f => f.1.2 = e.1.1 ∧ T.adj e.1.2 f.1.1 = true
    have hunion : (Finset.univ.filter fun f : ArcPair T => pairwiseC3Adj T e f) = S₁ ∪ S₂ := by
      ext f; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      simp [pairwiseC3Adj]
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun f hf1 hf2 => by
      have h1 := (Finset.mem_filter.mp hf1).2
      have h2 := (Finset.mem_filter.mp hf2).2
      have h3 := e.2
      rw [h1.1, ← h2.1] at h3
      rw [T.antisymm f.1.1 f.1.2 f.2] at h3; cases h3
    have hS1_card : S₁.card = tournamentC3Count T e.1.1 e.1.2 := by
      unfold tournamentC3Count
      refine Finset.card_bij (fun f _ => f.1.2) (fun f hf => ?_) (fun f₁ hf₁ f₂ hf₂ heq => ?_) (fun z hz => ?_)
      · have h := (Finset.mem_filter.mp hf).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1 ▸ f.2, h.2⟩
      · have h1 := (Finset.mem_filter.mp hf₁).2.1
        have h2 := (Finset.mem_filter.mp hf₂).2.1
        exact Subtype.ext (Prod.ext (h1.symm.trans h2) heq)
      · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hz
        exact ⟨⟨(e.1.2, z), h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, h2⟩, rfl⟩
    have hS2_card : S₂.card = tournamentC3Count T e.1.1 e.1.2 := by
      unfold tournamentC3Count
      refine Finset.card_bij (fun f _ => f.1.1) (fun f hf => ?_) (fun f₁ hf₁ f₂ hf₂ heq => ?_) (fun z hz => ?_)
      · have h := (Finset.mem_filter.mp hf).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2, h.1 ▸ f.2⟩
      · have h1 := (Finset.mem_filter.mp hf₁).2.1
        have h2 := (Finset.mem_filter.mp hf₂).2.1
        exact Subtype.ext (Prod.ext heq (h1.trans h2.symm))
      · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hz
        exact ⟨⟨(z, e.1.1), h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, h1⟩, rfl⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hS1_card, hS2_card, two_mul]
  have hdegR : ∀ e : ArcPair T, pairwiseC3DegVec T e = 2 * (tournamentC3Count T e.1.1 e.1.2 : ℝ) := by
    intro e; unfold pairwiseC3DegVec; exact_mod_cast hdeg e
  have hmat : (d1CycMat T)ᵀ * d1CycMat T =
      (1 / 2 : ℝ) • Matrix.diagonal (pairwiseC3DegVec T) + pairwiseC3AdjMat T := by
    ext e f
    rw [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    simp only [d1CycMat, pairwiseC3AdjMat, Matrix.transpose_apply, Matrix.of_apply]
    have hsum_card : ∑ C : Dir3Cycle T,
        (if e.1.1 ∈ C.1 ∧ e.1.2 ∈ C.1 then (1 : ℝ) else 0) *
        (if f.1.1 ∈ C.1 ∧ f.1.2 ∈ C.1 then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun C : Dir3Cycle T =>
          (e.1.1 ∈ C.1 ∧ e.1.2 ∈ C.1) ∧ (f.1.1 ∈ C.1 ∧ f.1.2 ∈ C.1)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun C _ => by split_ifs <;> simp_all
    rw [hsum_card]
    by_cases hef : e = f
    · subst hef
      simp only [↓reduceIte, pairwiseC3Adj_irrefl, add_zero, hdegR e]
      have hcnt : (Finset.univ.filter fun C : Dir3Cycle T =>
          (e.1.1 ∈ C.1 ∧ e.1.2 ∈ C.1) ∧ (e.1.1 ∈ C.1 ∧ e.1.2 ∈ C.1)).card =
          tournamentC3Count T e.1.1 e.1.2 := by
        unfold tournamentC3Count
        have hne_sdiff : ∀ (C : Dir3Cycle T), (e.1.1 ∈ C.1 ∧ e.1.2 ∈ C.1) →
            (C.1 \ {e.1.1, e.1.2}).Nonempty := by
          intro C he
          obtain ⟨x, y, z, hCeq, hxy, hyz, hzx⟩ := C.2
          rw [hCeq] at he ⊢
          rcases (arc_mem_dir3Cycle_iff hxy hyz hzx e).mp he with heq | heq | heq
          · rw [Prod.ext_iff] at heq
            refine ⟨z, Finset.mem_sdiff.mpr ⟨by simp, ?_⟩⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, heq.1, heq.2]; push Not
            constructor
            · intro h; subst h; rw [T.irrefl] at hzx; cases hzx
            · intro h; subst h; rw [T.irrefl] at hyz; cases hyz
          · rw [Prod.ext_iff] at heq
            refine ⟨x, Finset.mem_sdiff.mpr ⟨by simp, ?_⟩⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, heq.1, heq.2]; push Not
            constructor
            · intro h; subst h; rw [T.irrefl] at hxy; cases hxy
            · intro h; subst h; rw [T.irrefl] at hzx; cases hzx
          · rw [Prod.ext_iff] at heq
            refine ⟨y, Finset.mem_sdiff.mpr ⟨by simp, ?_⟩⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, heq.1, heq.2]; push Not
            constructor
            · intro h; subst h; rw [T.irrefl] at hyz; cases hyz
            · intro h; subst h; rw [T.irrefl] at hxy; cases hxy
        refine Finset.card_bij
          (fun (C : Dir3Cycle T) hC => (C.1 \ {e.1.1, e.1.2}).min' (hne_sdiff C (Finset.mem_filter.mp hC).2.1))
          ?_ ?_ ?_
        · intro C hC
          have hmem := Finset.min'_mem (C.1 \ {e.1.1, e.1.2}) (hne_sdiff C (Finset.mem_filter.mp hC).2.1)
          set z0 := (C.1 \ {e.1.1, e.1.2}).min' (hne_sdiff C (Finset.mem_filter.mp hC).2.1)
          obtain ⟨x, y, z, hCeq, hxy, hyz, hzx⟩ := C.2
          have he := (Finset.mem_filter.mp hC).2.1
          rw [hCeq] at he hmem
          have hz_in : z0 ∈ ({x, y, z} : Finset (Fin n)) := (Finset.mem_sdiff.mp hmem).1
          have hz_not : z0 ∉ ({e.1.1, e.1.2} : Finset (Fin n)) := (Finset.mem_sdiff.mp hmem).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in hz_not
          rcases (arc_mem_dir3Cycle_iff hxy hyz hzx e).mp he with heq | heq | heq
          · rw [Prod.ext_iff] at heq; rw [heq.1, heq.2] at hz_not ⊢
            have hz0 : z0 = z := by tauto
            subst hz0; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz, hzx⟩
          · rw [Prod.ext_iff] at heq; rw [heq.1, heq.2] at hz_not ⊢
            have hz0 : z0 = x := by tauto
            subst hz0; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzx, hxy⟩
          · rw [Prod.ext_iff] at heq; rw [heq.1, heq.2] at hz_not ⊢
            have hz0 : z0 = y := by tauto
            subst hz0; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hyz⟩
        · intro C₁ hC₁ C₂ hC₂ hmin_eq
          have hrec : ∀ (C : Dir3Cycle T) (hC : C ∈ Finset.univ.filter fun C : Dir3Cycle T =>
              (e.1.1 ∈ C.1 ∧ e.1.2 ∈ C.1) ∧ (e.1.1 ∈ C.1 ∧ e.1.2 ∈ C.1)),
              C.1 = {e.1.1, e.1.2, (C.1 \ {e.1.1, e.1.2}).min' (hne_sdiff C (Finset.mem_filter.mp hC).2.1)} := by
            intro C hC
            have hmem := Finset.min'_mem (C.1 \ {e.1.1, e.1.2}) (hne_sdiff C (Finset.mem_filter.mp hC).2.1)
            set z0 := (C.1 \ {e.1.1, e.1.2}).min' (hne_sdiff C (Finset.mem_filter.mp hC).2.1)
            obtain ⟨x, y, z, hCeq, hxy, hyz, hzx⟩ := C.2
            have he := (Finset.mem_filter.mp hC).2.1
            rw [hCeq] at he hmem ⊢
            have hz_in : z0 ∈ ({x, y, z} : Finset (Fin n)) := (Finset.mem_sdiff.mp hmem).1
            have hz_not : z0 ∉ ({e.1.1, e.1.2} : Finset (Fin n)) := (Finset.mem_sdiff.mp hmem).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in hz_not
            rcases (arc_mem_dir3Cycle_iff hxy hyz hzx e).mp he with heq | heq | heq
            · rw [Prod.ext_iff] at heq; rw [heq.1, heq.2] at hz_not ⊢
              have hz0 : z0 = z := by tauto
              subst hz0; rfl
            · rw [Prod.ext_iff] at heq; rw [heq.1, heq.2] at hz_not ⊢
              have hz0 : z0 = x := by tauto
              subst hz0; ext w; simp; tauto
            · rw [Prod.ext_iff] at heq; rw [heq.1, heq.2] at hz_not ⊢
              have hz0 : z0 = y := by tauto
              subst hz0; ext w; simp; tauto
          exact Subtype.ext ((hrec C₁ hC₁).trans (by rw [hmin_eq]; exact (hrec C₂ hC₂).symm))
        · intro z hz
          obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hz
          let C0 : Dir3Cycle T := ⟨{e.1.1, e.1.2, z}, ⟨e.1.1, e.1.2, z, rfl, e.2, h1, h2⟩⟩
          have hC0 : C0 ∈ Finset.univ.filter fun C : Dir3Cycle T =>
              (e.1.1 ∈ C.1 ∧ e.1.2 ∈ C.1) ∧ (e.1.1 ∈ C.1 ∧ e.1.2 ∈ C.1) := by
            simp [C0]
          refine ⟨C0, hC0, ?_⟩
          have hsdiff : C0.1 \ {e.1.1, e.1.2} = {z} := by
            ext w; simp only [C0, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨(rfl | rfl | rfl), hnot⟩ <;> tauto
            · rintro rfl
              exact ⟨Or.inr (Or.inr rfl), by
                push Not
                constructor
                · intro h; rw [h, T.irrefl] at h2; cases h2
                · intro h; rw [h, T.irrefl] at h1; cases h1⟩
          simp [hsdiff]
      rw [hcnt]; ring
    · simp only [hef, ↓reduceIte, mul_zero, zero_add]
      by_cases hadj : pairwiseC3Adj T e f
      · simp only [hadj, ↓reduceIte]
        suffices hcard1 : (Finset.univ.filter fun C : Dir3Cycle T =>
            (e.1.1 ∈ C.1 ∧ e.1.2 ∈ C.1) ∧ (f.1.1 ∈ C.1 ∧ f.1.2 ∈ C.1)).card = 1 by
          exact_mod_cast hcard1
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · let C0 : Dir3Cycle T := ⟨{e.1.1, e.1.2, f.1.2}, ⟨e.1.1, e.1.2, f.1.2, rfl, e.2, h1 ▸ f.2, h2⟩⟩
          have hsing : (Finset.univ.filter fun C : Dir3Cycle T =>
              (e.1.1 ∈ C.1 ∧ e.1.2 ∈ C.1) ∧ (f.1.1 ∈ C.1 ∧ f.1.2 ∈ C.1)) = {C0} := by
            ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨heC, hfC⟩
              obtain ⟨x, y, z, hCeq, hxy, hyz, hzx⟩ := C.2
              rw [hCeq] at heC hfC
              apply Subtype.ext; rw [hCeq]
              have hsub : ({e.1.1, e.1.2, f.1.2} : Finset (Fin n)) ⊆ {x, y, z} := by
                intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl
                · exact heC.1
                · exact heC.2
                · exact hfC.2
              have hne1 : e.1.1 ≠ e.1.2 := fun h => by have := e.2; rw [h, T.irrefl] at this; cases this
              have hne2 : e.1.2 ≠ f.1.2 := fun h => by have := f.2; rw [← h1, h, T.irrefl] at this; cases this
              have hne3 : f.1.2 ≠ e.1.1 := fun h => by rw [h, T.irrefl] at h2; cases h2
              have hc1 : ({e.1.1, e.1.2, f.1.2} : Finset (Fin n)).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp [hne2]
                · simp [hne1, hne3.symm]
              have hc2 : ({x, y, z} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
              exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
            · rintro rfl; simp [C0, h1]
          rw [hsing, Finset.card_singleton]
        · let C0 : Dir3Cycle T := ⟨{f.1.1, f.1.2, e.1.2}, ⟨f.1.1, f.1.2, e.1.2, rfl, f.2, h1 ▸ e.2, h2⟩⟩
          have hsing : (Finset.univ.filter fun C : Dir3Cycle T =>
              (e.1.1 ∈ C.1 ∧ e.1.2 ∈ C.1) ∧ (f.1.1 ∈ C.1 ∧ f.1.2 ∈ C.1)) = {C0} := by
            ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨heC, hfC⟩
              obtain ⟨x, y, z, hCeq, hxy, hyz, hzx⟩ := C.2
              rw [hCeq] at heC hfC
              apply Subtype.ext; rw [hCeq]
              have hsub : ({f.1.1, f.1.2, e.1.2} : Finset (Fin n)) ⊆ {x, y, z} := by
                intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl
                · exact hfC.1
                · exact hfC.2
                · exact heC.2
              have hne1 : f.1.1 ≠ f.1.2 := fun h => by have := f.2; rw [h, T.irrefl] at this; cases this
              have hne2 : f.1.2 ≠ e.1.2 := fun h => by have := e.2; rw [← h1, h, T.irrefl] at this; cases this
              have hne3 : e.1.2 ≠ f.1.1 := fun h => by rw [h, T.irrefl] at h2; cases h2
              have hc1 : ({f.1.1, f.1.2, e.1.2} : Finset (Fin n)).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp [hne2]
                · simp [hne1, hne3.symm]
              have hc2 : ({x, y, z} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
              exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
            · rintro rfl; simp [C0, h1]
          rw [hsing, Finset.card_singleton]
      · simp only [hadj, ↓reduceIte]
        suffices hcard0 : (Finset.univ.filter fun C : Dir3Cycle T =>
            (e.1.1 ∈ C.1 ∧ e.1.2 ∈ C.1) ∧ (f.1.1 ∈ C.1 ∧ f.1.2 ∈ C.1)).card = 0 by
          exact_mod_cast hcard0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro C _ ⟨heC, hfC⟩
        obtain ⟨x, y, z, hCeq, hxy, hyz, hzx⟩ := C.2
        rw [hCeq] at heC hfC
        rcases (arc_mem_dir3Cycle_iff hxy hyz hzx e).mp heC with he | he | he <;>
        rcases (arc_mem_dir3Cycle_iff hxy hyz hzx f).mp hfC with hf | hf | hf
        · exact hef (Subtype.ext (he.trans hf.symm))
        · exact hadj (Or.inl ⟨by rw [he, hf], by rw [he, hf]; exact hzx⟩)
        · exact hadj (Or.inr ⟨by rw [he, hf], by rw [he, hf]; exact hyz⟩)
        · exact hadj (Or.inr ⟨by rw [he, hf], by rw [he, hf]; exact hzx⟩)
        · exact hef (Subtype.ext (he.trans hf.symm))
        · exact hadj (Or.inl ⟨by rw [he, hf], by rw [he, hf]; exact hxy⟩)
        · exact hadj (Or.inl ⟨by rw [he, hf], by rw [he, hf]; exact hyz⟩)
        · exact hadj (Or.inr ⟨by rw [he, hf], by rw [he, hf]; exact hxy⟩)
        · exact hef (Subtype.ext (he.trans hf.symm))
  refine ⟨hdegR, hmat, fun x => ?_⟩
  have hpsd : dotProduct x (((d1CycMat T)ᵀ * d1CycMat T).mulVec x) =
      ∑ C : Dir3Cycle T, ((d1CycMat T).mulVec x C) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, sq]
  rw [hpsd]
  exact Finset.sum_nonneg fun C _ => sq_nonneg _

/-! ### General Finite-Dimensional Polyhedral Cone Closedness & Farkas Lemma -/

private lemma finset_conicHull_isClosed {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (v : ι → (κ → ℝ)) :
    IsClosed { y : κ → ℝ | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i : ι, c i • v i = y } := by
  let C : Set (κ → ℝ) := { y | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • v i = y }
  have hcarath : ∀ y ∈ C, ∃ S : Finset ι,
      LinearIndependent ℝ (fun i : S => v i.1) ∧
      ∃ c : S → ℝ, (∀ i : S, 0 ≤ c i) ∧ ∑ i : S, c i • v i.1 = y := by
    rintro y ⟨c0, hc0_nn, hc0_eq⟩
    let P : ℕ → Prop := fun r =>
      ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i • v i = y) ∧
        (Finset.univ.filter fun i => 0 < c i).card = r
    have hex : ∃ r, P r := ⟨_, c0, hc0_nn, hc0_eq, rfl⟩
    let r0 := Nat.find hex
    obtain ⟨c, hc_nn, hc_eq, hcard⟩ := Nat.find_spec hex
    let S : Finset ι := Finset.univ.filter fun i => 0 < c i
    have hsumS : ∑ i : S, c i.1 • v i.1 = y := by
      rw [← hc_eq, Finset.sum_coe_sort S (fun i => c i • v i)]
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS => ?_
      have h0 : c i = 0 := le_antisymm (not_lt.mp fun h => hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)) (hc_nn i)
      simp [h0]
    have hli : LinearIndependent ℝ (fun i : S => v i.1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra hne
      push Not at hne
      have hex_pos : ∃ d : S → ℝ, (∑ i : S, d i • v i.1 = 0) ∧ ∃ i : S, 0 < d i := by
        obtain ⟨i0, hi0⟩ := hne
        rcases lt_or_gt_of_ne hi0 with hlt | hgt
        · refine ⟨fun i => -g i, ?_, i0, by linarith⟩
          simp only [neg_smul, Finset.sum_neg_distrib, hg, neg_zero]
        · exact ⟨g, hg, i0, hgt⟩
      obtain ⟨d, hd_sum, i0, hi0_pos⟩ := hex_pos
      let Pos : Finset S := Finset.univ.filter fun i => 0 < d i
      have hPos_ne : Pos.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0_pos⟩⟩
      obtain ⟨istar, histar_mem, histar_min⟩ := Finset.exists_min_image Pos (fun i => c i.1 / d i) hPos_ne
      have hd_star_pos : 0 < d istar := (Finset.mem_filter.mp histar_mem).2
      have hc_star_pos : 0 < c istar.1 := (Finset.mem_filter.mp istar.2).2
      let t : ℝ := c istar.1 / d istar
      have ht_pos : 0 < t := div_pos hc_star_pos hd_star_pos
      let c' : ι → ℝ := fun i => if h : i ∈ S then c i - t * d ⟨i, h⟩ else 0
      have hc'_nn : ∀ i, 0 ≤ c' i := fun i => by
        dsimp only [c']; split_ifs with h
        · by_cases hd : 0 < d ⟨i, h⟩
          · have hle : t ≤ c i / d ⟨i, h⟩ := histar_min ⟨i, h⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
            have := (le_div_iff₀ hd).mp hle
            linarith
          · have : d ⟨i, h⟩ ≤ 0 := not_lt.mp hd
            nlinarith [hc_nn i]
        · exact le_rfl
      have hc'_sum : ∑ i : ι, c' i • v i = y := by
        have h1 : ∑ i : ι, c' i • v i = ∑ i : S, (c i.1 - t * d i) • v i.1 := by
          have hsub : ∑ i : ι, c' i • v i = ∑ i ∈ S, c' i • v i := by
            symm; refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS => by simp [c', hiS]
          rw [hsub, ← Finset.sum_coe_sort S (fun i => c' i • v i)]
          refine Finset.sum_congr rfl fun i _ => by simp [c', i.2]
        have h2 : ∑ i : S, (c i.1 - t * d i) • v i.1 =
            (∑ i : S, c i.1 • v i.1) - t • (∑ i : S, d i • v i.1) := by
          simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
        rw [h1, h2, hsumS, hd_sum, smul_zero, sub_zero]
      have hsub_supp : (Finset.univ.filter fun i => 0 < c' i) ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => ?_, fun heq => ?_⟩
        · have hpos := (Finset.mem_filter.mp hi).2
          by_contra hiS; dsimp only [c'] at hpos; simp only [hiS, ↓reduceDIte] at hpos; linarith
        · have hmem : istar.1 ∈ Finset.univ.filter fun i => 0 < c' i := by rw [heq]; exact istar.2
          have hpos := (Finset.mem_filter.mp hmem).2
          dsimp only [c'] at hpos; simp only [istar.2, ↓reduceDIte] at hpos
          have : t * d istar = c istar.1 := div_mul_cancel₀ _ (ne_of_gt hd_star_pos)
          linarith
      have hlt_card : (Finset.univ.filter fun i => 0 < c' i).card < r0 := by
        dsimp only [r0]; rw [← hcard]; exact Finset.card_lt_card hsub_supp
      exact Nat.find_min hex hlt_card ⟨c', hc'_nn, hc'_sum, rfl⟩
    exact ⟨S, hli, fun i => c i.1, fun i => hc_nn i.1, hsumS⟩
  let Indep : Finset (Finset ι) := Finset.univ.filter fun S => LinearIndependent ℝ (fun i : S => v i.1)
  let CS : Finset ι → Set (κ → ℝ) := fun S =>
    { y | ∃ c : S → ℝ, (∀ i : S, 0 ≤ c i) ∧ ∑ i : S, c i • v i.1 = y }
  have hC_eq : C = ⋃ S ∈ Indep, CS S := by
    ext y; simp only [Set.mem_iUnion, Indep, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hy; obtain ⟨S, hli, hc⟩ := hcarath y hy; exact ⟨S, hli, hc⟩
    · rintro ⟨S, _, c, hc_nn, rfl⟩
      refine ⟨fun i => if h : i ∈ S then c ⟨i, h⟩ else 0, fun i => by dsimp only; split_ifs; exact hc_nn _; exact le_rfl, ?_⟩
      have hsub : ∑ i : ι, (if h : i ∈ S then c ⟨i, h⟩ else 0) • v i =
          ∑ i ∈ S, (if h : i ∈ S then c ⟨i, h⟩ else 0) • v i := by
        symm; refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS => by simp [hiS]
      rw [hsub, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun i _ => by simp [i.2]
  change IsClosed C; rw [hC_eq]
  refine Set.Finite.isClosed_biUnion (Finset.finite_toSet Indep) fun S hS => ?_
  have hli : LinearIndependent ℝ (fun i : S => v i.1) := (Finset.mem_filter.mp hS).2
  let φ : (S → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun c => ∑ i : S, c i • v i.1
      map_add' := fun c₁ c₂ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  have hφ_inj : Function.Injective φ := fun c₁ c₂ h => by
    have h0 : φ (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
    have hzero := Fintype.linearIndependent_iff.mp hli (c₁ - c₂) h0
    ext i; exact sub_eq_zero.mp (hzero i)
  have hCS_eq : CS S = φ '' { c : S → ℝ | ∀ i : S, 0 ≤ c i } := rfl
  rw [hCS_eq]
  let e := LinearEquiv.ofInjective φ hφ_inj
  let he_homeo := e.toContinuousLinearEquiv.toHomeomorph
  have hclosed_dom : IsClosed ({ c : S → ℝ | ∀ i : S, 0 ≤ c i }) := by
    have : { c : S → ℝ | ∀ i : S, 0 ≤ c i } = ⋂ i : S, { c : S → ℝ | 0 ≤ c i } := by ext c; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hclosed_range : IsClosed (he_homeo '' { c : S → ℝ | ∀ i : S, 0 ≤ c i }) :=
    he_homeo.isClosed_image.mpr hclosed_dom
  have hclosed_sub : IsClosed ((LinearMap.range φ : Submodule ℝ (κ → ℝ)) : Set (κ → ℝ)) :=
    Submodule.closed_of_finiteDimensional _
  obtain ⟨Tset, hT_closed, hT_pre⟩ := isClosed_induced_iff.mp hclosed_range
  have he_val : ∀ c : S → ℝ, (he_homeo c : κ → ℝ) = φ c := fun c => by
    simp [he_homeo, e]
  have himg_eq : φ '' { c : S → ℝ | ∀ i : S, 0 ≤ c i } =
      Tset ∩ ((LinearMap.range φ : Submodule ℝ (κ → ℝ)) : Set (κ → ℝ)) := by
    ext y
    constructor
    · rintro ⟨c, hc, rfl⟩
      have hyR : φ c ∈ LinearMap.range φ := ⟨c, rfl⟩
      have hmem : (⟨φ c, hyR⟩ : LinearMap.range φ) ∈ he_homeo '' { c : S → ℝ | ∀ i : S, 0 ≤ c i } :=
        ⟨c, hc, Subtype.ext (he_val c)⟩
      rw [← hT_pre] at hmem
      exact ⟨hmem, hyR⟩
    · rintro ⟨hyT, hyR⟩
      have hmem : (⟨y, hyR⟩ : LinearMap.range φ) ∈ he_homeo '' { c : S → ℝ | ∀ i : S, 0 ≤ c i } := by
        rw [← hT_pre]; exact hyT
      obtain ⟨c, hc, hce⟩ := hmem
      exact ⟨c, hc, (he_val c).symm.trans (congrArg Subtype.val hce)⟩
  rw [himg_eq]
  exact hT_closed.inter hclosed_sub

/-- **General Finite Farkas Lemma (Zero-Error Exact Polyhedral Separation on Arbitrary Fintypes):**
    For any finite types `ι, κ`, vectors `M : ι → κ → ℝ`, and target `b : κ → ℝ`:
    EITHER `∃ c ≥ 0, ∑_i c_i M_i = b`, OR `∃ y, (∀ i, 0 ≤ ⟨M_i, y⟩) ∧ ⟨b, y⟩ < 0`. -/
private lemma finite_farkas_lemma {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : ι → (κ → ℝ)) (b : κ → ℝ) :
    (∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i : ι, c i • M i = b) ∨
    (∃ y : κ → ℝ, (∀ i : ι, 0 ≤ dotProduct (M i) y) ∧ dotProduct b y < 0) := by
  let C : Set (κ → ℝ) := { z | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • M i = z }
  by_cases hb : b ∈ C
  · exact Or.inl hb
  · right
    have hC_conv : Convex ℝ C := by
      rintro z₁ ⟨c₁, h1, rfl⟩ z₂ ⟨c₂, h2, rfl⟩ a b ha hb _
      refine ⟨fun i => a * c₁ i + b * c₂ i, fun i => add_nonneg (mul_nonneg ha (h1 i)) (mul_nonneg hb (h2 i)), ?_⟩
      simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    have hC_closed : IsClosed C := finset_conicHull_isClosed M
    obtain ⟨f, α, hsep_b, hsep_C⟩ := geometric_hahn_banach_point_closed hC_conv hC_closed hb
    let y : κ → ℝ := fun j => f (Pi.single j 1)
    have hf_eq : ∀ z : κ → ℝ, f z = dotProduct z y := fun z => by
      have hz : z = ∑ j : κ, z j • Pi.single j (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hz]
      rw [map_sum]; simp only [map_smul, smul_eq_mul, dotProduct, y]
    have h0C : (0 : κ → ℝ) ∈ C := ⟨0, fun _ => le_rfl, by simp⟩
    have hα_lt : α < 0 := by have := hsep_C 0 h0C; rw [map_zero] at this; exact this
    refine ⟨y, fun i => ?_, by rw [← hf_eq]; linarith⟩
    by_contra hneg; push Not at hneg
    let t : ℝ := (α - 1) / dotProduct (M i) y
    have ht_nn : 0 ≤ t := div_nonneg_of_nonpos (by linarith) hneg.le
    have hmem : t • M i ∈ C := ⟨fun j => if j = i then t else 0,
      fun j => by dsimp only; split_ifs; exact ht_nn; exact le_rfl,
      by rw [Finset.sum_eq_single i]
         · simp
         · intro j _ hji; simp [hji]
         · intro h; exact absurd (Finset.mem_univ _) h⟩
    have hgt := hsep_C (t • M i) hmem
    rw [hf_eq, smul_dotProduct, smul_eq_mul, show t * dotProduct (M i) y = α - 1 by
      exact div_mul_cancel₀ _ (ne_of_lt hneg)] at hgt
    linarith

/-! ### Balinski–Nemhauser–Trotter Half-Integrality & Exact Hodge–Tutte / `MASTER-12` Duality -/

/-- Independent set in the pairwise-3-cycle graph `G_T` (`I² ≤ T`). -/
def IsIndepPairwiseC3 {n : ℕ} (T : OrientedDigraph n) (I : Finset (ArcPair T)) : Prop :=
  ∀ e ∈ I, ∀ f ∈ I, ¬pairwiseC3Adj T e f

/-- Balinski dominated-complement arc set `D_dom(I) = E_T \ N_{G_T}(I)` for `I ⊆ E_T`:
    arcs `e ∈ E_T` sharing no directed 3-cycle with any arc of `I` (note `I ⊆ D_dom(I)` for `I ∈ Indep(G_T)`). -/
noncomputable def domCompArcs {n : ℕ} (T : OrientedDigraph n) (I : Finset (ArcPair T)) : Finset (ArcPair T) :=
  Finset.univ.filter fun e : ArcPair T => ∀ f ∈ I, ¬pairwiseC3Adj T e f

/-- **Elementary 10-Line Balinski–Nemhauser–Trotter Half-Integral Vertex-Cover Minimax Theorem (`V66` Thm 2.2):**
    For ANY finite undirected graph `(V, adj)` (`adj` symmetric, irreflexive) and ANY nonnegative
    vertex weights `s : V → ℝ`:
    1. Every fractional vertex cover `x : V → ℝ` (`0 ≤ x_v`, `x_u + x_v ≥ 1` on edges) has weight
       at least `min_{I indep} ((1/2) ∑_v s_v + (1/2) (s(N(I)) - s(I)))`, equivalently
       `∑ s - min VC = (1/2) max_{I indep} (s(I) + s(V \ N(I)))`.
    2. Exact strong duality: the maximum fractional matching `ν*(G; s)` equals
       `min_{I indep} ((1/2) ∑_v s_v + (1/2) (s(N(I)) - s(I)))`, and hence
       `∑_v s_v - ν*(G; s) = (1/2) max_{I indep} (s(I) + s(V \ N(I)))`! -/
theorem balinski_halfIntegral_vertexCover_minimax {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (hsymm : ∀ u v, adj u v → adj v u) (_hirr : ∀ v, ¬adj v v)
    (s : V → ℝ) (hs : ∀ v, 0 ≤ s v) :
    -- (1) Every fractional vertex cover `x` satisfies the Balinski `I`-bound
    (∀ x : V → ℝ, (∀ v, 0 ≤ x v) → (∀ u v, adj u v → 1 ≤ x u + x v) →
      ∃ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬adj u v) ∧
        (1 / 2 : ℝ) * (∑ v : V, s v + (∑ v ∈ Finset.univ.filter (fun v => ∃ u ∈ I, adj u v), s v) -
          ∑ v ∈ I, s v) ≤ ∑ v : V, s v * x v) ∧
    -- (2) Exact strong duality: there exist a fractional matching `y` AND an independent set `I*` attaining equality!
    (∃ (y : V → V → ℝ) (I : Finset V),
      (∀ u v, 0 ≤ y u v) ∧ (∀ u v, y u v = y v u) ∧ (∀ u v, ¬adj u v → y u v = 0) ∧
      (∀ u, ∑ v : V, y u v ≤ s u) ∧
      (∀ u ∈ I, ∀ v ∈ I, ¬adj u v) ∧
      (∑ v : V, s v) - (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, y u v =
        (1 / 2 : ℝ) * (∑ v ∈ I, s v + ∑ v ∈ Finset.univ.filter (fun v => ∀ u ∈ I, ¬adj u v), s v)) := by
  -- Part (1): Finite-breakpoint convex-combination proof of Balinski–Nemhauser–Trotter half-integrality!
  have hpart1 : ∀ x : V → ℝ, (∀ v, 0 ≤ x v) → (∀ u v, adj u v → 1 ≤ x u + x v) →
      ∃ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬adj u v) ∧
        (1 / 2 : ℝ) * (∑ v : V, s v + (∑ v ∈ Finset.univ.filter (fun v => ∃ u ∈ I, adj u v), s v) -
          ∑ v ∈ I, s v) ≤ ∑ v : V, s v * x v := by
    intro x hx_nn hx_cov
    -- Clamp `x' v = min (x v) 1 ∈ [0, 1]` (still a valid VC with `∑ s x' ≤ ∑ s x`).
    let x' : V → ℝ := fun v => min (x v) 1
    have hx'_le : ∀ v, x' v ≤ x v := fun v => min_le_left _ _
    have hx'_nn : ∀ v, 0 ≤ x' v := fun v => le_min (hx_nn v) (by norm_num)
    have hx'_1 : ∀ v, x' v ≤ 1 := fun v => min_le_right _ _
    have hx'_cov : ∀ u v, adj u v → 1 ≤ x' u + x' v := fun u v huv => by
      dsimp only [x']; have := hx_cov u v huv; cases le_total (x u) 1 <;> cases le_total (x v) 1 <;>
        simp_all
    -- For any threshold `t ∈ (0, 1/2)`, define the `{0, 1/2, 1}` slice `xt t v`.
    let xt : ℝ → V → ℝ := fun t v =>
      if x' v < t then 0 else if 1 - t < x' v then 1 else (1 / 2 : ℝ)
    -- Finite sorted list of breakpoints in `[0, 1/2]`:
    let pts : Finset ℝ := insert (0 : ℝ) (insert (1 / 2 : ℝ)
      (Finset.univ.image fun v : V => min (x' v) (1 - x' v)))
    let L : List ℝ := pts.sort (· ≤ ·)
    have h0_mem : (0 : ℝ) ∈ L := (Finset.mem_sort _).mpr (Finset.mem_insert_self _ _)
    have hhalf_mem : (1 / 2 : ℝ) ∈ L := (Finset.mem_sort _).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort pts (· ≤ ·)
    have hL_nodup : L.Nodup := Finset.sort_nodup _ _
    have hL_lt : L.Pairwise (· < ·) := by
      have h1 := hL_sorted.imp₂ (fun _ _ hle hne => lt_of_le_of_ne hle hne) hL_nodup
      exact h1
    have hL_ge2 : 2 ≤ L.length := by
      have h0ne : (0 : ℝ) ≠ 1 / 2 := by norm_num
      have hc : ({0, 1 / 2} : Finset ℝ) ⊆ pts := by
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hcard : 2 ≤ pts.card := by
        calc 2 = ({0, 1 / 2} : Finset ℝ).card := by rw [Finset.card_pair h0ne]
          _ ≤ pts.card := Finset.card_le_card hc
      simpa [L, Finset.length_sort] using hcard
    have hL_bounds : ∀ r ∈ L, 0 ≤ r ∧ r ≤ 1 / 2 := fun r hr => by
      have hp := (Finset.mem_sort _).mp hr
      simp only [pts, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hp
      rcases hp with rfl | rfl | ⟨v, rfl⟩
      · norm_num
      · norm_num
      · constructor
        · exact le_min (hx'_nn v) (by linarith [hx'_1 v])
        · cases le_total (x' v) (1 - x' v) with
          | inl h => rw [min_eq_left h]; linarith
          | inr h => rw [min_eq_right h]; linarith
    have hL_first : L[0]'(by omega) = 0 := by
      apply le_antisymm
      · obtain ⟨i, hi_lt, hi⟩ := List.mem_iff_getElem.mp h0_mem
        by_cases hi0 : i = 0
        · subst hi0; exact le_of_eq hi
        · exact le_of_lt (by rw [← hi]; exact (List.pairwise_iff_getElem.mp hL_lt) 0 i (by omega) hi_lt (by omega))
      · exact (hL_bounds _ (List.getElem_mem _)).1
    have hL_last : L[L.length - 1]'(by omega) = 1 / 2 := by
      apply le_antisymm
      · exact (hL_bounds _ (List.getElem_mem _)).2
      · obtain ⟨i, hi_lt, hi⟩ := List.mem_iff_getElem.mp hhalf_mem
        by_cases hil : i = L.length - 1
        · subst hil; exact le_of_eq hi.symm
        · exact le_of_lt (by rw [← hi]; exact (List.pairwise_iff_getElem.mp hL_lt) i (L.length - 1) hi_lt (by omega) (by omega))
    -- Exact finite Riemann-sum identity: for EVERY `v : V`,
    -- `∑ k : Fin (L.length - 1), 2 * (L[k+1] - L[k]) * xt ((L[k] + L[k+1]) / 2) v = x' v`!
    let m : ℕ := L.length - 1
    have hm_pos : 0 < m := by omega
    let a : Fin m → ℝ := fun k => L[k.val]'(by omega)
    let b : Fin m → ℝ := fun k => L[k.val + 1]'(by omega)
    let mid : Fin m → ℝ := fun k => (a k + b k) / 2
    have hab_lt : ∀ k : Fin m, a k < b k := fun k =>
      (List.pairwise_iff_getElem.mp hL_lt) k.val (k.val + 1) (by omega) (by omega) (by omega)
    have hsum_w : ∑ k : Fin m, 2 * (b k - a k) = 1 := by
      have htel : ∀ r : ℕ, (hr : r ≤ m) →
          ∑ k : Fin r, (L[k.val + 1]'(by omega) - L[k.val]'(by omega)) =
            L[r]'(by omega) - L[0]'(by omega) := fun r => by
        induction r with
        | zero => intro _; simp
        | succ r ih =>
            intro hr
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ih (by omega)]; ring
      rw [← Finset.mul_sum, htel m le_rfl]
      change 2 * (L[L.length - 1]'(by omega) - L[0]'(by omega)) = 1
      rw [hL_last, hL_first]; norm_num
    have hreconstruct : ∀ v : V, ∑ k : Fin m, 2 * (b k - a k) * xt (mid k) v = x' v := by
      intro v
      set θ : ℝ := min (x' v) (1 - x' v)
      have hθ_mem : θ ∈ L := (Finset.mem_sort _).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)))
      have hno_cross : ∀ k : Fin m, ¬(a k < θ ∧ θ < b k) := by
        intro k ⟨h1, h2⟩
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hθ_mem
        have hlt1 : k.val < j := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hlt
          · exact lt_irrefl _ (hj_eq ▸ h1)
          · have := (List.pairwise_iff_getElem.mp hL_lt) j k.val hj (by omega) hlt
            rw [hj_eq] at this; linarith
        have hlt2 : j < k.val + 1 := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with hEq | hlt
          · have : L[j]'hj = b k := by simp only [b, hEq]
            rw [hj_eq] at this; exact lt_irrefl _ (this ▸ h2)
          · have := (List.pairwise_iff_getElem.mp hL_lt) (k.val + 1) j (by omega) hj hlt
            rw [hj_eq] at this; linarith
        omega
      -- Helper: sum of `(b k - a k)` over `k` with `b k ≤ θ` equals `θ`!
      have hsum_leθ : ∑ k ∈ Finset.univ.filter (fun k : Fin m => b k ≤ θ), (b k - a k) = θ := by
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hθ_mem
        have hfilt : (Finset.univ.filter fun k : Fin m => b k ≤ θ) =
            Finset.univ.filter fun k : Fin m => k.val < j := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hle
            by_contra hge; push Not at hge
            have hlt : j < k.val + 1 := by omega
            have := (List.pairwise_iff_getElem.mp hL_lt) j (k.val + 1) hj (by omega) hlt
            rw [hj_eq] at this; linarith
          · intro hlt
            by_cases heq : k.val + 1 = j
            · have : b k = L[j]'hj := by simp only [b, heq]
              rw [this, hj_eq]
            · have := (List.pairwise_iff_getElem.mp hL_lt) (k.val + 1) j (by omega) hj (by omega)
              rw [hj_eq] at this; exact this.le
        rw [hfilt]
        have htel : ∀ r : ℕ, (hr : r ≤ m) →
            ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < r), (b k - a k) =
              L[r]'(by omega) - L[0]'(by omega) := fun r => by
          induction r with
          | zero => intro _; simp
          | succ r ih =>
              intro hr
              let kr : Fin m := ⟨r, by omega⟩
              have hsplit : (Finset.univ.filter fun k : Fin m => k.val < r + 1) =
                  insert kr (Finset.univ.filter fun k : Fin m => k.val < r) := by
                ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff, kr]; omega
              have hnot : kr ∉ Finset.univ.filter (fun k : Fin m => k.val < r) := by
                simp [kr]
              rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
              simp only [a, b, kr]; ring
        rw [htel j (by omega), hj_eq, hL_first, sub_zero]
      have hsum_gtθ : ∑ k ∈ Finset.univ.filter (fun k : Fin m => ¬(b k ≤ θ)), (b k - a k) = 1 / 2 - θ := by
        have htot : ∑ k : Fin m, (b k - a k) = 1 / 2 := by
          have := hsum_w; rw [← Finset.mul_sum] at this; linarith
        have hsp := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun k : Fin m => b k ≤ θ)
          (f := fun k : Fin m => b k - a k)
        linarith
      -- Evaluate `xt (mid k) v` in the two cases `x' v ≤ 1/2` vs `1/2 < x' v`!
      by_cases hhalf : x' v ≤ 1 / 2
      · have hθ_eq : θ = x' v := min_eq_left (by linarith)
        have hxt_val : ∀ k : Fin m, xt (mid k) v = if b k ≤ θ then (1 / 2 : ℝ) else 0 := fun k => by
          have hnc := hno_cross k
          have hlt := hab_lt k
          dsimp only [xt, mid]
          by_cases hle : b k ≤ θ
          · have h1 : ¬(x' v < (a k + b k) / 2) := by linarith
            have h2 : ¬(1 - (a k + b k) / 2 < x' v) := by linarith
            simp only [hle, h1, h2, ↓reduceIte]
          · have ha_ge : θ ≤ a k := by
              by_contra hlt'; push Not at hlt'; exact hnc ⟨hlt', not_le.mp hle⟩
            have h1 : x' v < (a k + b k) / 2 := by linarith
            simp only [hle, h1, ↓reduceIte]
        simp_rw [hxt_val]
        calc ∑ k : Fin m, 2 * (b k - a k) * (if b k ≤ θ then (1 / 2 : ℝ) else 0)
            = ∑ k ∈ Finset.univ.filter (fun k : Fin m => b k ≤ θ), (b k - a k) := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
          _ = θ := hsum_leθ
          _ = x' v := hθ_eq
      · push Not at hhalf
        have hθ_eq : θ = 1 - x' v := min_eq_right (by linarith)
        have hxt_val : ∀ k : Fin m, xt (mid k) v = if b k ≤ θ then (1 / 2 : ℝ) else 1 := fun k => by
          have hnc := hno_cross k
          have hlt := hab_lt k
          have hb_le : b k ≤ 1 / 2 := (hL_bounds (b k) (List.getElem_mem _)).2
          dsimp only [xt, mid]
          by_cases hle : b k ≤ θ
          · have h1 : ¬(x' v < (a k + b k) / 2) := by linarith
            have h2 : ¬(1 - (a k + b k) / 2 < x' v) := by linarith
            simp only [hle, h1, h2, ↓reduceIte]
          · have ha_ge : θ ≤ a k := by
              by_contra hlt'; push Not at hlt'; exact hnc ⟨hlt', not_le.mp hle⟩
            have h1 : ¬(x' v < (a k + b k) / 2) := by linarith
            have h2 : 1 - (a k + b k) / 2 < x' v := by linarith
            simp only [hle, h1, h2, ↓reduceIte]
        simp_rw [hxt_val]
        calc ∑ k : Fin m, 2 * (b k - a k) * (if b k ≤ θ then (1 / 2 : ℝ) else 1)
            = (∑ k ∈ Finset.univ.filter (fun k : Fin m => b k ≤ θ), (b k - a k)) +
              2 * (∑ k ∈ Finset.univ.filter (fun k : Fin m => ¬(b k ≤ θ)), (b k - a k)) := by
                rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
          _ = θ + 2 * (1 / 2 - θ) := by rw [hsum_leθ, hsum_gtθ]
          _ = x' v := by linarith
    -- Average over `k : Fin m` with probability weights `2 * (b k - a k) > 0` to pick minimum slice `k*`!
    have havg : ∑ k : Fin m, (2 * (b k - a k)) * (∑ v : V, s v * xt (mid k) v) = ∑ v : V, s v * x' v := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← hreconstruct v, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    obtain ⟨k0, _, hk0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m))
      (fun k => ∑ v : V, s v * xt (mid k) v) ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    have hslice_le : ∑ v : V, s v * xt (mid k0) v ≤ ∑ v : V, s v * x v := by
      have h1 : ∑ v : V, s v * xt (mid k0) v ≤ ∑ v : V, s v * x' v := by
        rw [← havg]
        calc ∑ v : V, s v * xt (mid k0) v
            = (∑ k : Fin m, 2 * (b k - a k)) * (∑ v : V, s v * xt (mid k0) v) := by rw [hsum_w, one_mul]
          _ = ∑ k : Fin m, (2 * (b k - a k)) * (∑ v : V, s v * xt (mid k0) v) := Finset.sum_mul _ _ _
          _ ≤ ∑ k : Fin m, (2 * (b k - a k)) * (∑ v : V, s v * xt (mid k) v) :=
                Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                  (hk0_min k (Finset.mem_univ k)) (by linarith [hab_lt k])
      exact h1.trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hx'_le v) (hs v))
    -- Extract the independent set `I := {v | x' v < mid k0}` from the `{0, 1/2, 1}` slice!
    let t0 : ℝ := mid k0
    have ht0_lt : t0 < 1 / 2 := by
      have h1 := (hL_bounds (b k0) (List.getElem_mem _)).2
      have h2 := hab_lt k0; dsimp only [t0, mid]; linarith
    let I : Finset V := Finset.univ.filter fun v => x' v < t0
    have hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬adj u v := fun u hu v hv huv => by
      have h1 : x' u < t0 := (Finset.mem_filter.mp hu).2
      have h2 : x' v < t0 := (Finset.mem_filter.mp hv).2
      have := hx'_cov u v huv; linarith
    refine ⟨I, hI_indep, le_trans ?_ hslice_le⟩
    -- Compare `(1/2)(∑ s + s(N(I)) - s(I))` against `∑ s_v * xt t0 v` term-by-term!
    have hNI_sub : ∀ v : V, (∃ u ∈ I, adj u v) → 1 - t0 < x' v := by
      rintro v ⟨u, hu, huv⟩
      have h1 : x' u < t0 := (Finset.mem_filter.mp hu).2
      linarith [hx'_cov u v huv]
    have hterm : ∀ v : V,
        (1 / 2 : ℝ) * (s v + (if ∃ u ∈ I, adj u v then s v else 0) - (if v ∈ I then s v else 0)) ≤
          s v * xt t0 v := fun v => by
      dsimp only [xt]
      by_cases hvI : v ∈ I
      · have hlt : x' v < t0 := (Finset.mem_filter.mp hvI).2
        have hnotNI : ¬∃ u ∈ I, adj u v := fun ⟨u, hu, huv⟩ => hI_indep u hu v hvI huv
        simp only [hvI, hnotNI, hlt, ↓reduceIte]; ring_nf; exact le_rfl
      · have hge : ¬(x' v < t0) := fun h => hvI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [hvI, hge, ↓reduceIte]
        by_cases hvNI : ∃ u ∈ I, adj u v
        · simp only [hvNI, hNI_sub v hvNI, ↓reduceIte]; ring_nf; exact le_rfl
        · simp only [hvNI, ↓reduceIte]
          split_ifs
          · linarith [hs v]
          · ring_nf; exact le_rfl
    have hsum_le := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hterm v
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter] at hsum_le
    have hIf : Finset.univ.filter (fun v => v ∈ I) = I := by ext v; simp
    rwa [hIf] at hsum_le
  -- Part (2): Strong LP duality `ν*(G; s) = τ*(G; s)` via `finite_farkas_lemma`!
  refine ⟨hpart1, ?_⟩
  let IndepSets : Finset (Finset V) := Finset.univ.filter fun I => ∀ u ∈ I, ∀ v ∈ I, ¬adj u v
  have hInd_ne : IndepSets.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h => (Finset.notMem_empty _ h).elim⟩⟩
  let vcObj : Finset V → ℝ := fun I =>
    (1 / 2 : ℝ) * (∑ v : V, s v + (∑ v ∈ Finset.univ.filter (fun v => ∃ u ∈ I, adj u v), s v) - ∑ v ∈ I, s v)
  obtain ⟨Istar, hIstar_mem, hIstar_min⟩ := Finset.exists_min_image IndepSets vcObj hInd_ne
  have hIstar_indep : ∀ u ∈ Istar, ∀ v ∈ Istar, ¬adj u v := (Finset.mem_filter.mp hIstar_mem).2
  set opt : ℝ := vcObj Istar
  -- Sum-type Farkas LP: `ι = E ⊕ V ⊕ Unit`, `κ = V ⊕ Unit` (ZERO index arithmetic!).
  let E := { p : V × V // adj p.1 p.2 }
  let colVec : (E ⊕ V ⊕ Unit) → ((V ⊕ Unit) → ℝ)
    | Sum.inl p, Sum.inl u => (if u = p.1.1 then (1 / 2 : ℝ) else 0) + (if u = p.1.2 then (1 / 2 : ℝ) else 0)
    | Sum.inl _, Sum.inr () => (1 / 2 : ℝ)
    | Sum.inr (Sum.inl v), Sum.inl u => if u = v then 1 else 0
    | Sum.inr (Sum.inl _), Sum.inr () => 0
    | Sum.inr (Sum.inr ()), Sum.inl _ => 0
    | Sum.inr (Sum.inr ()), Sum.inr () => -1
  let rhsVec : (V ⊕ Unit) → ℝ
    | Sum.inl u => s u
    | Sum.inr () => opt
  rcases finite_farkas_lemma colVec rhsVec with ⟨c, hc_nn, hc_eq⟩ | ⟨ξ, hξ_ge, hξ_lt⟩
  · let y : V → V → ℝ := fun u v =>
      if h : adj u v then
        (1 / 2 : ℝ) * c (Sum.inl ⟨(u, v), h⟩) + (1 / 2 : ℝ) * c (Sum.inl ⟨(v, u), hsymm u v h⟩)
      else 0
    have hy_nn : ∀ u v, 0 ≤ y u v := fun u v => by
      dsimp only [y]; split_ifs with h
      · linarith [hc_nn (Sum.inl ⟨(u, v), h⟩), hc_nn (Sum.inl ⟨(v, u), hsymm u v h⟩)]
      · exact le_rfl
    have hy_symm : ∀ u v, y u v = y v u := fun u v => by
      dsimp only [y]; by_cases h : adj u v
      · simp only [h, hsymm u v h, ↓reduceDIte]; ring
      · have h' : ¬adj v u := fun h2 => h (hsymm v u h2)
        simp only [h, h', ↓reduceDIte]
    have hy_zero : ∀ u v, ¬adj u v → y u v = 0 := fun u v h => by simp only [y, h, ↓reduceDIte]
    have hdeg_le : ∀ u : V, ∑ v : V, y u v ≤ s u := fun u => by
      have hrow := congrFun hc_eq (Sum.inl u)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rhsVec] at hrow
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hrow
      have hB2 : ∑ v : V, c (Sum.inr (Sum.inl v)) * colVec (Sum.inr (Sum.inl v)) (Sum.inl u) =
          c (Sum.inr (Sum.inl u)) := by
        rw [Finset.sum_eq_single u]
        · simp [colVec]
        · intro v _ hv; simp [colVec, Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hB3 : ∑ x : Unit, c (Sum.inr (Sum.inr x)) * colVec (Sum.inr (Sum.inr x)) (Sum.inl u) = 0 := by
        simp [colVec]
      have hB1 : ∑ p : E, c (Sum.inl p) * colVec (Sum.inl p) (Sum.inl u) = ∑ v : V, y u v := by
        have hsp : ∑ p : E, c (Sum.inl p) * colVec (Sum.inl p) (Sum.inl u) =
            (∑ p : E, if u = p.1.1 then (1 / 2 : ℝ) * c (Sum.inl p) else 0) +
            (∑ p : E, if u = p.1.2 then (1 / 2 : ℝ) * c (Sum.inl p) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => by simp only [colVec]; split_ifs <;> ring
        rw [hsp]
        have hL : ∑ p : E, (if u = p.1.1 then (1 / 2 : ℝ) * c (Sum.inl p) else 0) =
            ∑ v : V, if h : adj u v then (1 / 2 : ℝ) * c (Sum.inl ⟨(u, v), h⟩) else 0 := by
          rw [← Finset.sum_filter]
          have hR' : ∑ v : V, (if h : adj u v then (1 / 2 : ℝ) * c (Sum.inl ⟨(u, v), h⟩) else 0) =
              ∑ v ∈ Finset.univ.filter (adj u), if h : adj u v then (1 / 2 : ℝ) * c (Sum.inl ⟨(u, v), h⟩) else 0 := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
            have hnot : ¬adj u v := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp only [hnot, ↓reduceDIte]
          rw [hR']
          refine Finset.sum_bij (fun p _ => p.1.2)
            (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm ▸ p.2⟩)
            (fun p1 h1 p2 h2 heq => Subtype.ext (Prod.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2) heq))
            (fun v hv => ⟨⟨(u, v), (Finset.mem_filter.mp hv).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
            (fun p hp => by
              have hu : u = p.1.1 := (Finset.mem_filter.mp hp).2
              have hadj : adj u p.1.2 := hu.symm ▸ p.2
              have heq : (⟨(u, p.1.2), hadj⟩ : E) = p := Subtype.ext (Prod.ext hu rfl)
              simp only [hadj, ↓reduceDIte, heq])
        have hR : ∑ p : E, (if u = p.1.2 then (1 / 2 : ℝ) * c (Sum.inl p) else 0) =
            ∑ v : V, if h : adj u v then (1 / 2 : ℝ) * c (Sum.inl ⟨(v, u), hsymm u v h⟩) else 0 := by
          rw [← Finset.sum_filter]
          have hR' : ∑ v : V, (if h : adj u v then (1 / 2 : ℝ) * c (Sum.inl ⟨(v, u), hsymm u v h⟩) else 0) =
              ∑ v ∈ Finset.univ.filter (adj u), if h : adj u v then (1 / 2 : ℝ) * c (Sum.inl ⟨(v, u), hsymm u v h⟩) else 0 := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
            have hnot : ¬adj u v := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp only [hnot, ↓reduceDIte]
          rw [hR']
          refine Finset.sum_bij (fun p _ => p.1.1)
            (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsymm p.1.1 u ((Finset.mem_filter.mp hp).2.symm ▸ p.2)⟩)
            (fun p1 h1 p2 h2 heq => Subtype.ext (Prod.ext heq ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)))
            (fun v hv => ⟨⟨(v, u), hsymm u v (Finset.mem_filter.mp hv).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
            (fun p hp => by
              have hu : u = p.1.2 := (Finset.mem_filter.mp hp).2
              have hadj : adj u p.1.1 := hsymm p.1.1 u (hu.symm ▸ p.2)
              have heq : (⟨(p.1.1, u), hsymm u p.1.1 hadj⟩ : E) = p := Subtype.ext (Prod.ext rfl hu)
              simp only [hadj, ↓reduceDIte, heq])
        rw [hL, hR, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by dsimp only [y]; split_ifs <;> ring
      rw [hB1, hB2, hB3, add_zero] at hrow
      linarith [hc_nn (Sum.inr (Sum.inl u))]
    have hobj_ge : opt ≤ (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, y u v := by
      have hlast := congrFun hc_eq (Sum.inr ())
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rhsVec] at hlast
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hlast
      have hB2 : ∑ v : V, c (Sum.inr (Sum.inl v)) * colVec (Sum.inr (Sum.inl v)) (Sum.inr ()) = 0 := by
        simp [colVec]
      have hB3 : ∑ x : Unit, c (Sum.inr (Sum.inr x)) * colVec (Sum.inr (Sum.inr x)) (Sum.inr ()) =
          -c (Sum.inr (Sum.inr ())) := by simp [colVec]
      have hsum_y : ∑ u : V, ∑ v : V, y u v = ∑ p : E, c (Sum.inl p) := by
        rw [← Fintype.sum_prod_type']
        have hfilt : ∑ p : V × V, y p.1 p.2 = ∑ p : E, y p.1.1 p.1.2 := by
          have hsub : ∑ p : V × V, y p.1 p.2 = ∑ p ∈ Finset.univ.filter (fun p : V × V => adj p.1 p.2), y p.1 p.2 := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp =>
              hy_zero p.1 p.2 fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [hsub]
          exact Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) (fun _ _ => Finset.mem_univ _)
            (fun p1 _ p2 _ h => congrArg Subtype.val h)
            (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, Subtype.ext rfl⟩)
            (fun _ _ => rfl)
        let swapE : E ≃ E :=
          { toFun := fun p => ⟨(p.1.2, p.1.1), hsymm p.1.1 p.1.2 p.2⟩
            invFun := fun p => ⟨(p.1.2, p.1.1), hsymm p.1.1 p.1.2 p.2⟩
            left_inv := fun p => Subtype.ext (by ext <;> rfl)
            right_inv := fun p => Subtype.ext (by ext <;> rfl) }
        rw [hfilt]
        have hsp : ∑ p : E, y p.1.1 p.1.2 =
            (∑ p : E, (1 / 2 : ℝ) * c (Sum.inl p)) +
            (∑ p : E, (1 / 2 : ℝ) * c (Sum.inl (swapE p))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => by
            have hp_eq : (⟨(p.1.1, p.1.2), p.2⟩ : E) = p := Subtype.ext (Prod.ext rfl rfl)
            simp only [y, p.2, ↓reduceDIte, swapE, Equiv.coe_fn_mk, hp_eq]
        rw [hsp, Equiv.sum_comp swapE (fun p : E => (1 / 2 : ℝ) * c (Sum.inl p)), ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      have hB1 : ∑ p : E, c (Sum.inl p) * colVec (Sum.inl p) (Sum.inr ()) = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, y u v := by
        rw [hsum_y, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by simp only [colVec]; ring
      rw [hB1, hB2, hB3, zero_add] at hlast
      linarith [hc_nn (Sum.inr (Sum.inr ()))]
    have hobj_le : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, y u v ≤ opt := by
      let xstar : V → ℝ := fun v =>
        if v ∈ Istar then 0 else if ∃ u ∈ Istar, adj u v then 1 else (1 / 2 : ℝ)
      have hx_cov : ∀ u v, adj u v → 1 ≤ xstar u + xstar v := fun u v huv => by
        dsimp only [xstar]
        by_cases hu : u ∈ Istar
        · have hvI : v ∉ Istar := fun hv => hIstar_indep u hu v hv huv
          have hex : ∃ w ∈ Istar, adj w v := ⟨u, hu, huv⟩
          simp only [hu, hvI, hex, ↓reduceIte]; norm_num
        · by_cases hv : v ∈ Istar
          · have hex : ∃ w ∈ Istar, adj w u := ⟨v, hv, hsymm u v huv⟩
            simp only [hu, hv, hex, ↓reduceIte]; norm_num
          · simp only [hu, hv, ↓reduceIte]; split_ifs <;> norm_num
      have h1 : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, y u v ≤ ∑ u : V, s u * xstar u := by
        have hstep1 : ∑ u : V, ∑ v : V, y u v ≤ ∑ u : V, ∑ v : V, y u v * (xstar u + xstar v) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
            by_cases huv : adj u v
            · nlinarith [hy_nn u v, hx_cov u v huv]
            · rw [hy_zero u v huv, zero_mul]
        have hstep2 : ∑ u : V, ∑ v : V, y u v * (xstar u + xstar v) = 2 * ∑ u : V, (∑ v : V, y u v) * xstar u := by
          have hL : ∑ u : V, ∑ v : V, y u v * xstar u = ∑ u : V, (∑ v : V, y u v) * xstar u :=
            Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
          have hR : ∑ u : V, ∑ v : V, y u v * xstar v = ∑ u : V, (∑ v : V, y u v) * xstar u := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_mul]; congr 1
            exact Finset.sum_congr rfl fun u _ => hy_symm u v
          simp_rw [mul_add, Finset.sum_add_distrib, hL, hR]; ring
        have hstep3 : ∑ u : V, (∑ v : V, y u v) * xstar u ≤ ∑ u : V, s u * xstar u :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hdeg_le u) (by dsimp [xstar]; split_ifs <;> norm_num)
        linarith
      have hx_eq : ∑ u : V, s u * xstar u = opt := by
        dsimp only [opt, vcObj]
        have hI_sum : ∑ v ∈ Istar, s v = ∑ v : V, if v ∈ Istar then s v else 0 := by
          rw [← Finset.sum_filter]; refine Finset.sum_congr (by ext v; simp) fun _ _ => rfl
        rw [hI_sum, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [xstar]
        by_cases hu : u ∈ Istar
        · have hnot : ¬∃ w ∈ Istar, adj w u := fun ⟨w, hw, hwu⟩ => hIstar_indep w hw u hu hwu
          simp only [hu, hnot, ↓reduceIte]; ring
        · simp only [hu, ↓reduceIte]; split_ifs <;> ring
      linarith
    refine ⟨y, Istar, hy_nn, hy_symm, hy_zero, hdeg_le, hIstar_indep, ?_⟩
    have heq_opt : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, y u v = opt := le_antisymm hobj_le hobj_ge
    rw [heq_opt]; dsimp only [opt, vcObj]
    have hpart : (∑ v : V, s v) =
        (∑ v ∈ Finset.univ.filter (fun v => ∃ u ∈ Istar, adj u v), s v) +
        (∑ v ∈ Finset.univ.filter (fun v => ∀ u ∈ Istar, ¬adj u v), s v) := by
      have h1 := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun v : V => ∃ u ∈ Istar, adj u v) (f := s)
      rw [← h1]; congr 1; refine Finset.sum_congr (by ext v; simp) (fun _ _ => rfl)
    linarith
  · exfalso
    have hξ_v_nn : ∀ v : V, 0 ≤ ξ (Sum.inl v) := fun v => by
      have h := hξ_ge (Sum.inr (Sum.inl v))
      have hd : dotProduct (colVec (Sum.inr (Sum.inl v))) ξ = ξ (Sum.inl v) := by
        unfold dotProduct; rw [Fintype.sum_sum_type]
        simp only [colVec, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv; simp [huv]
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    have hξ_last_nonpos : ξ (Sum.inr ()) ≤ 0 := by
      have h := hξ_ge (Sum.inr (Sum.inr ()))
      have hd : dotProduct (colVec (Sum.inr (Sum.inr ()))) ξ = -ξ (Sum.inr ()) := by
        unfold dotProduct; rw [Fintype.sum_sum_type]; simp [colVec]
      linarith
    have hdot_rhs : dotProduct rhsVec ξ = (∑ v : V, s v * ξ (Sum.inl v)) + opt * ξ (Sum.inr ()) := by
      unfold dotProduct; rw [Fintype.sum_sum_type]; simp [rhsVec]
    have hξ_last_neg : ξ (Sum.inr ()) < 0 := by
      by_contra hge0; push Not at hge0
      have h0 : ξ (Sum.inr ()) = 0 := le_antisymm hξ_last_nonpos hge0
      have hsum_nn : 0 ≤ ∑ v : V, s v * ξ (Sum.inl v) := Finset.sum_nonneg fun v _ => mul_nonneg (hs v) (hξ_v_nn v)
      rw [hdot_rhs, h0, mul_zero, add_zero] at hξ_lt; linarith
    let α : ℝ := -ξ (Sum.inr ())
    have hα_pos : 0 < α := by dsimp [α]; linarith
    let x : V → ℝ := fun v => ξ (Sum.inl v) / α
    have hx_nn : ∀ v, 0 ≤ x v := fun v => div_nonneg (hξ_v_nn v) hα_pos.le
    have hx_cov : ∀ u v, adj u v → 1 ≤ x u + x v := fun u v huv => by
      have h := hξ_ge (Sum.inl ⟨(u, v), huv⟩)
      have hd : dotProduct (colVec (Sum.inl ⟨(u, v), huv⟩)) ξ =
          (1 / 2 : ℝ) * ξ (Sum.inl u) + (1 / 2 : ℝ) * ξ (Sum.inl v) + (1 / 2 : ℝ) * ξ (Sum.inr ()) := by
        unfold dotProduct; rw [Fintype.sum_sum_type]
        simp only [colVec, Fintype.sum_unique]
        have h1 : ∑ w : V, ((if w = u then (1 / 2 : ℝ) else 0) + (if w = v then (1 / 2 : ℝ) else 0)) * ξ (Sum.inl w) =
            (1 / 2 : ℝ) * ξ (Sum.inl u) + (1 / 2 : ℝ) * ξ (Sum.inl v) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          rw [Finset.sum_eq_single u, Finset.sum_eq_single v] <;> simp (config := { contextual := true })
        rw [h1]
      rw [hd] at h; dsimp only [x, α]; rw [← add_div, one_le_div hα_pos]; linarith
    obtain ⟨I, hI_indep, hI_le⟩ := hpart1 x hx_nn hx_cov
    have hopt_le : opt ≤ vcObj I := hIstar_min I (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI_indep⟩)
    have hstrict : ∑ v : V, s v * x v < opt := by
      have h1 : ∑ v : V, s v * x v = (∑ v : V, s v * ξ (Sum.inl v)) / α := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun v _ => by dsimp [x]; ring
      rw [h1, div_lt_iff₀ hα_pos]; rw [hdot_rhs] at hξ_lt; dsimp only [α]; linarith
    dsimp only [vcObj] at hopt_le; linarith

/-- Weighted Hodge–Tutte Balinski dual objective `J_{T, w}(θ)` (`V66` Thm 2.2):
    `J_{T,w}(θ) = (1/2) max_{I indep in G_T} [s_θ(I) + s_θ(D_dom(I))]`,
    where `s_θ(u → v) = w u * w v * max (1 - θ u + θ v) 0`. -/
noncomputable def hodgeTutteEdgeCap {n : ℕ} (T : OrientedDigraph n) (w θ : Fin n → ℝ) (e : ArcPair T) : ℝ :=
  w e.1.1 * w e.1.2 * max (1 - θ e.1.1 + θ e.1.2) 0

/-- **Exact Hodge–Tutte / `MASTER-12` Balinski–Nemhauser–Trotter Strong Duality (`V66` Thm 2.2):**
    For EVERY finite weighted tournament `(T, w)` (`w ≥ 0`) and EVERY threshold `B : ℝ`:
    1. **Exact Live Gate 12 (`P(T, w)` with `0 ≤ A_e ≤ 1` — unconstrained `θ ∈ ℝ^V`):**
       Every balanced `[0, 1]`-circulation `A` obeying `A_e + A_f ≤ 1` on `G_T` has
       `∑ ω_e A_e ≤ B` **if and only if** there exists `θ : Fin n → ℝ` such that
       `∀ I ∈ Indep(G_T), (1 / 2) * (s_θ(I) + s_θ(D_dom(I))) ≤ B`!
    2. **Exact `MASTER-12` (`OPT_drop(T, w)` dropping `A ≥ 0` — constrained `θ_u - θ_v ≤ 1` on `E_T`):**
       Every balanced `A ≤ 1` circulation obeying `A_e + A_f ≤ 1` on `G_T` has
       `∑ ω_e A_e ≤ B` **if and only if** there exists `θ : Fin n → ℝ` with
       `(∀ e : ArcPair T, θ e.1.1 - θ e.1.2 ≤ 1)` such that
       `∀ I ∈ Indep(G_T), (1 / 2) * (b_θ(I) + b_θ(D_dom(I))) ≤ B` (where `b_θ(e) = w_u w_v (1 - θ_u + θ_v)`)! -/
theorem hodgeTutte_gate12_and_master12_strong_duality {n : ℕ} (T : OrientedDigraph n)
    (w : Fin n → ℝ) (hw : ∀ v, 0 ≤ w v) (B : ℝ) :
    -- (1) Exact Live Gate 12 (`P(T, w)`) strong duality
    ((∀ A : ArcPair T → ℝ, (∀ e, 0 ≤ A e ∧ A e ≤ 1) →
        (∀ e f, pairwiseC3Adj T e f → A e + A f ≤ 1) →
        (∀ v : Fin n, ∑ e : ArcPair T, (if e.1.1 = v then w e.1.1 * w e.1.2 * A e else 0) =
          ∑ e : ArcPair T, (if e.1.2 = v then w e.1.1 * w e.1.2 * A e else 0)) →
        ∑ e : ArcPair T, w e.1.1 * w e.1.2 * A e ≤ B) ↔
      (∃ θ : Fin n → ℝ, ∀ I : Finset (ArcPair T), IsIndepPairwiseC3 T I →
        (1 / 2 : ℝ) * ((∑ e ∈ I, hodgeTutteEdgeCap T w θ e) +
          ∑ e ∈ domCompArcs T I, hodgeTutteEdgeCap T w θ e) ≤ B)) ∧
    -- (2) Exact `MASTER-12` (`OPT_drop(T, w)`) strong duality
    ((∀ A : ArcPair T → ℝ, (∀ e, A e ≤ 1) →
        (∀ e f, pairwiseC3Adj T e f → A e + A f ≤ 1) →
        (∀ v : Fin n, ∑ e : ArcPair T, (if e.1.1 = v then w e.1.1 * w e.1.2 * A e else 0) =
          ∑ e : ArcPair T, (if e.1.2 = v then w e.1.1 * w e.1.2 * A e else 0)) →
        ∑ e : ArcPair T, w e.1.1 * w e.1.2 * A e ≤ B) ↔
      (∃ θ : Fin n → ℝ, (∀ e : ArcPair T, 0 < w e.1.1 * w e.1.2 → θ e.1.1 - θ e.1.2 ≤ 1) ∧
        ∀ I : Finset (ArcPair T), IsIndepPairwiseC3 T I →
          (1 / 2 : ℝ) * ((∑ e ∈ I, w e.1.1 * w e.1.2 * (1 - θ e.1.1 + θ e.1.2)) +
            ∑ e ∈ domCompArcs T I, w e.1.1 * w e.1.2 * (1 - θ e.1.1 + θ e.1.2)) ≤ B)) := by
  -- Helper: given `θ` and `y` symmetric matching with `∑_f y e f ≤ s e`, weak duality for any balanced `A`!
  have htel_bal : ∀ (A : ArcPair T → ℝ) (θ : Fin n → ℝ),
      (∀ v : Fin n, ∑ e : ArcPair T, (if e.1.1 = v then w e.1.1 * w e.1.2 * A e else 0) =
        ∑ e : ArcPair T, (if e.1.2 = v then w e.1.1 * w e.1.2 * A e else 0)) →
      ∑ e : ArcPair T, w e.1.1 * w e.1.2 * A e * (θ e.1.1 - θ e.1.2) = 0 := by
    intro A θ hbal
    have h1 : ∑ e : ArcPair T, w e.1.1 * w e.1.2 * A e * (θ e.1.1 - θ e.1.2) =
        (∑ v : Fin n, θ v * ∑ e : ArcPair T, if e.1.1 = v then w e.1.1 * w e.1.2 * A e else 0) -
        (∑ v : Fin n, θ v * ∑ e : ArcPair T, if e.1.2 = v then w e.1.1 * w e.1.2 * A e else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (f := fun v e => θ v * if e.1.2 = v then w e.1.1 * w e.1.2 * A e else 0)]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hL : ∑ v : Fin n, θ v * (if e.1.1 = v then w e.1.1 * w e.1.2 * A e else 0) =
          θ e.1.1 * (w e.1.1 * w e.1.2 * A e) := by
        rw [Finset.sum_eq_single e.1.1]
        · simp
        · intro v _ hv; simp [Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR : ∑ v : Fin n, θ v * (if e.1.2 = v then w e.1.1 * w e.1.2 * A e else 0) =
          θ e.1.2 * (w e.1.1 * w e.1.2 * A e) := by
        rw [Finset.sum_eq_single e.1.2]
        · simp
        · intro v _ hv; simp [Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR]; ring
    rw [h1]
    simp_rw [hbal]
    exact sub_self _
  -- Helper: from Balinski `∀ I indep, (1/2)(s(I) + s(D_dom(I))) ≤ B` to weak duality!
  have hBal_to_primal : ∀ (s : ArcPair T → ℝ), (∀ e, 0 ≤ s e) →
      (∀ I : Finset (ArcPair T), IsIndepPairwiseC3 T I →
        (1 / 2 : ℝ) * ((∑ e ∈ I, s e) + ∑ e ∈ domCompArcs T I, s e) ≤ B) →
      ∀ (A : ArcPair T → ℝ), (∀ e, A e ≤ 1) →
        (∀ e f, pairwiseC3Adj T e f → A e + A f ≤ 1) →
        ∑ e : ArcPair T, s e * A e ≤ B := by
    intro s hs hBal A hA1 hAC3
    obtain ⟨y, I, hy_nn, hy_symm, hy_zero, hy_deg, hI_indep, hdual_eq⟩ :=
      (balinski_halfIntegral_vertexCover_minimax (pairwiseC3Adj T) (fun _ _ => pairwiseC3Adj_symm T)
        (pairwiseC3Adj_irrefl T) s hs).2
    have hsym_dom : Finset.univ.filter (fun e : ArcPair T => ∀ f ∈ I, ¬pairwiseC3Adj T f e) = domCompArcs T I := by
      ext e; simp only [domCompArcs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h f hf h' => h f hf (pairwiseC3Adj_symm T h'), fun h f hf h' => h f hf (pairwiseC3Adj_symm T h')⟩
    have hB_ge : (∑ e : ArcPair T, s e) - (1 / 2 : ℝ) * ∑ e : ArcPair T, ∑ f : ArcPair T, y e f ≤ B := by
      rw [hdual_eq, hsym_dom]; exact hBal I hI_indep
    have hpair : ∑ e : ArcPair T, ∑ f : ArcPair T, y e f * (A e + A f) ≤
        ∑ e : ArcPair T, ∑ f : ArcPair T, y e f :=
      Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => by
        by_cases hadj : pairwiseC3Adj T e f
        · nlinarith [hy_nn e f, hAC3 e f hadj]
        · rw [hy_zero e f hadj, zero_mul]
    have hpair_eq : ∑ e : ArcPair T, ∑ f : ArcPair T, y e f * (A e + A f) =
        2 * ∑ e : ArcPair T, (∑ f : ArcPair T, y e f) * A e := by
      have h1 : ∑ e : ArcPair T, ∑ f : ArcPair T, y e f * A e =
          ∑ e : ArcPair T, (∑ f : ArcPair T, y e f) * A e :=
        Finset.sum_congr rfl fun e _ => (Finset.sum_mul _ _ _).symm
      have h2 : ∑ e : ArcPair T, ∑ f : ArcPair T, y e f * A f =
          ∑ e : ArcPair T, (∑ f : ArcPair T, y e f) * A e := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [← Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun e _ => hy_symm e f
      simp_rw [mul_add, Finset.sum_add_distrib, h1, h2]; ring
    have hslack : ∑ e : ArcPair T, (s e - ∑ f : ArcPair T, y e f) * A e ≤
        ∑ e : ArcPair T, (s e - ∑ f : ArcPair T, y e f) :=
      Finset.sum_le_sum fun e _ => by nlinarith [hy_deg e, hA1 e]
    rw [Finset.sum_sub_distrib] at hslack
    have hcomb : ∑ e : ArcPair T, s e * A e =
        (∑ e : ArcPair T, (s e - ∑ f : ArcPair T, y e f) * A e) +
        (∑ e : ArcPair T, (∑ f : ArcPair T, y e f) * A e) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e _ => by ring
    linarith
  -- Helper: given dual `(u ≥ 0, y ≥ 0, θ)` satisfying `u_e + ∑_f y e f ≥ s_e` and `∑ u + (1/2) ∑ y ≤ B`,
  -- deduce the Balinski `I`-bound!
  have hDual_to_Bal : ∀ (s : ArcPair T → ℝ), (∀ e, 0 ≤ s e) →
      ∀ (u : ArcPair T → ℝ) (y : ArcPair T → ArcPair T → ℝ),
      (∀ e, 0 ≤ u e) → (∀ e f, 0 ≤ y e f) → (∀ e f, y e f = y f e) → (∀ e f, ¬pairwiseC3Adj T e f → y e f = 0) →
      (∀ e, s e ≤ u e + ∑ f : ArcPair T, y e f) →
      (∑ e : ArcPair T, u e) + (1 / 2 : ℝ) * (∑ e : ArcPair T, ∑ f : ArcPair T, y e f) ≤ B →
      ∀ I : Finset (ArcPair T), IsIndepPairwiseC3 T I →
        (1 / 2 : ℝ) * ((∑ e ∈ I, s e) + ∑ e ∈ domCompArcs T I, s e) ≤ B := by
    intro s hs u y hu hy_nn hy_symm hy_zero hcov hB I hI
    -- Sum `s e ≤ u e + ∑_f y e f` over `e ∈ I` and `e ∈ domCompArcs T I`, noting `I ⊆ domCompArcs T I`!
    have hI_sub : I ⊆ domCompArcs T I := fun e he =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun f hf => hI e he f hf⟩
    have hsum1 : (∑ e ∈ I, s e) + (∑ e ∈ domCompArcs T I, s e) ≤
        ((∑ e ∈ I, u e) + (∑ e ∈ domCompArcs T I, u e)) +
        ((∑ e ∈ I, ∑ f : ArcPair T, y e f) + (∑ e ∈ domCompArcs T I, ∑ f : ArcPair T, y e f)) := by
      have h1 := Finset.sum_le_sum fun e (_ : e ∈ I) => hcov e
      have h2 := Finset.sum_le_sum fun e (_ : e ∈ domCompArcs T I) => hcov e
      rw [Finset.sum_add_distrib] at h1 h2; linarith
    have hu_bound : (∑ e ∈ I, u e) + (∑ e ∈ domCompArcs T I, u e) ≤ 2 * ∑ e : ArcPair T, u e := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun e _ _ => hu e
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (domCompArcs T I)) fun e _ _ => hu e
      linarith
    -- Every pair `(e, f)` with `y e f > 0` has `pairwiseC3Adj T e f`:
    -- it CANNOT have both `e, f ∈ I` (indep), nor `e ∈ I, f ∈ domCompArcs T I`, nor `e ∈ domCompArcs T I, f ∈ I`!
    -- Therefore `(1_{e ∈ I} + 1_{e ∈ D}) + (1_{f ∈ I} + 1_{f ∈ D}) ≤ 2` whenever `y e f > 0`!
    have hy_bound : (∑ e ∈ I, ∑ f : ArcPair T, y e f) + (∑ e ∈ domCompArcs T I, ∑ f : ArcPair T, y e f) ≤
        ∑ e : ArcPair T, ∑ f : ArcPair T, y e f := by
      let mult : ArcPair T → ℝ := fun e => (if e ∈ I then (1 : ℝ) else 0) + (if e ∈ domCompArcs T I then 1 else 0)
      have hL : (∑ e ∈ I, ∑ f : ArcPair T, y e f) + (∑ e ∈ domCompArcs T I, ∑ f : ArcPair T, y e f) =
          ∑ e : ArcPair T, ∑ f : ArcPair T, mult e * y e f := by
        simp_rw [mult, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        congr 1 <;> refine Finset.sum_congr (by ext e; simp) (fun _ _ => rfl)
      have hsym : ∑ e : ArcPair T, ∑ f : ArcPair T, mult e * y e f =
          (1 / 2 : ℝ) * ∑ e : ArcPair T, ∑ f : ArcPair T, (mult e + mult f) * y e f := by
        have h2 : ∑ e : ArcPair T, ∑ f : ArcPair T, mult f * y e f =
            ∑ e : ArcPair T, ∑ f : ArcPair T, mult e * y e f := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => by rw [hy_symm e f]
        simp_rw [add_mul, Finset.sum_add_distrib, h2]; ring
      rw [hL, hsym]
      have hle2 : ∑ e : ArcPair T, ∑ f : ArcPair T, (mult e + mult f) * y e f ≤
          2 * ∑ e : ArcPair T, ∑ f : ArcPair T, y e f := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun f _ => ?_
        by_cases hadj : pairwiseC3Adj T e f
        · have hmf : mult e + mult f ≤ 2 := by
            dsimp only [mult]
            by_cases heI : e ∈ I
            · have hfD : f ∉ domCompArcs T I := fun hf => (Finset.mem_filter.mp hf).2 e heI (pairwiseC3Adj_symm T hadj)
              have hfI : f ∉ I := fun hf => hI e heI f hf hadj
              simp only [heI, hI_sub heI, hfI, hfD, ↓reduceIte]; norm_num
            · by_cases hfI : f ∈ I
              · have heD : e ∉ domCompArcs T I := fun he => (Finset.mem_filter.mp he).2 f hfI hadj
                simp only [heI, heD, hfI, hI_sub hfI, ↓reduceIte]; norm_num
              · simp only [heI, hfI, ↓reduceIte]; split_ifs <;> norm_num
          nlinarith [hy_nn e f]
        · rw [hy_zero e f hadj, mul_zero, mul_zero]
      linarith
    linarith
  -- Sum-type Farkas strong duality for BOTH `P(T, w)` and `OPT_drop(T, w)` (ZERO index arithmetic!).
  let E := { p : ArcPair T × ArcPair T // pairwiseC3Adj T p.1 p.2 }
  let colBase : (ArcPair T ⊕ E ⊕ Fin n ⊕ Fin n ⊕ Unit) → ((ArcPair T ⊕ Unit) → ℝ)
    | Sum.inl e, Sum.inl a => if a = e then 1 else 0
    | Sum.inl _, Sum.inr () => 1
    | Sum.inr (Sum.inl p), Sum.inl a =>
        (if a = p.1.1 then (1 / 2 : ℝ) else 0) + (if a = p.1.2 then (1 / 2 : ℝ) else 0)
    | Sum.inr (Sum.inl _), Sum.inr () => (1 / 2 : ℝ)
    | Sum.inr (Sum.inr (Sum.inl v)), Sum.inl a =>
        w a.1.1 * w a.1.2 * ((if a.1.1 = v then (1 : ℝ) else 0) - (if a.1.2 = v then 1 else 0))
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr () => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl v))), Sum.inl a =>
        -(w a.1.1 * w a.1.2 * ((if a.1.1 = v then (1 : ℝ) else 0) - (if a.1.2 = v then 1 else 0)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))), Sum.inr () => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), Sum.inl _ => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), Sum.inr () => 1
  let rhsV : (ArcPair T ⊕ Unit) → ℝ
    | Sum.inl a => w a.1.1 * w a.1.2
    | Sum.inr () => B
  -- Shared extraction helper from any nonnegative `c : (ArcPair T ⊕ E ⊕ Fin n ⊕ Fin n ⊕ Unit) → ℝ`:
  have hextract : ∀ c : (ArcPair T ⊕ E ⊕ Fin n ⊕ Fin n ⊕ Unit) → ℝ,
      (∀ i, 0 ≤ c i) →
      let u : ArcPair T → ℝ := fun e => c (Sum.inl e)
      let y : ArcPair T → ArcPair T → ℝ := fun e f =>
        if h : pairwiseC3Adj T e f then
          (1 / 2 : ℝ) * c (Sum.inr (Sum.inl ⟨(e, f), h⟩)) +
          (1 / 2 : ℝ) * c (Sum.inr (Sum.inl ⟨(f, e), pairwiseC3Adj_symm T h⟩))
        else 0
      let θ : Fin n → ℝ := fun v =>
        c (Sum.inr (Sum.inr (Sum.inl v))) - c (Sum.inr (Sum.inr (Sum.inr (Sum.inl v))))
      (∀ e, 0 ≤ u e) ∧ (∀ e f, 0 ≤ y e f) ∧ (∀ e f, y e f = y f e) ∧
      (∀ e f, ¬pairwiseC3Adj T e f → y e f = 0) ∧
      (∀ a : ArcPair T, (∑ i, c i • colBase i) (Sum.inl a) =
        u a + (∑ f : ArcPair T, y a f) + w a.1.1 * w a.1.2 * (θ a.1.1 - θ a.1.2)) ∧
      ((∑ i, c i • colBase i) (Sum.inr ()) =
        (∑ e : ArcPair T, u e) + (1 / 2 : ℝ) * (∑ e : ArcPair T, ∑ f : ArcPair T, y e f) +
        c (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) := by
    intro c hc u y θ
    have hy_nn : ∀ e f, 0 ≤ y e f := fun e f => by
      dsimp only [y]; split_ifs with h
      · linarith [hc (Sum.inr (Sum.inl ⟨(e, f), h⟩)), hc (Sum.inr (Sum.inl ⟨(f, e), pairwiseC3Adj_symm T h⟩))]
      · exact le_rfl
    have hy_symm : ∀ e f, y e f = y f e := fun e f => by
      dsimp only [y]; by_cases h : pairwiseC3Adj T e f
      · simp only [h, pairwiseC3Adj_symm T h, ↓reduceDIte]; ring
      · have h' : ¬pairwiseC3Adj T f e := fun h2 => h (pairwiseC3Adj_symm T h2)
        simp only [h, h', ↓reduceDIte]
    have hy_zero : ∀ e f, ¬pairwiseC3Adj T e f → y e f = 0 := fun e f h => by simp only [y, h, ↓reduceDIte]
    refine ⟨fun e => hc (Sum.inl e), hy_nn, hy_symm, hy_zero, fun a => ?_, ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h1 : ∑ e : ArcPair T, c (Sum.inl e) * colBase (Sum.inl e) (Sum.inl a) = u a := by
        rw [Finset.sum_eq_single a]
        · simp [colBase, u]
        · intro e _ he; simp [colBase, Ne.symm he]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have h2 : ∑ p : E, c (Sum.inr (Sum.inl p)) * colBase (Sum.inr (Sum.inl p)) (Sum.inl a) =
          ∑ f : ArcPair T, y a f := by
        have hsp : ∑ p : E, c (Sum.inr (Sum.inl p)) * colBase (Sum.inr (Sum.inl p)) (Sum.inl a) =
            (∑ p : E, if a = p.1.1 then (1 / 2 : ℝ) * c (Sum.inr (Sum.inl p)) else 0) +
            (∑ p : E, if a = p.1.2 then (1 / 2 : ℝ) * c (Sum.inr (Sum.inl p)) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => by simp only [colBase]; split_ifs <;> ring
        rw [hsp]
        have hL : ∑ p : E, (if a = p.1.1 then (1 / 2 : ℝ) * c (Sum.inr (Sum.inl p)) else 0) =
            ∑ f : ArcPair T, if h : pairwiseC3Adj T a f then (1 / 2 : ℝ) * c (Sum.inr (Sum.inl ⟨(a, f), h⟩)) else 0 := by
          rw [← Finset.sum_filter]
          have hR' : ∑ f : ArcPair T, (if h : pairwiseC3Adj T a f then (1 / 2 : ℝ) * c (Sum.inr (Sum.inl ⟨(a, f), h⟩)) else 0) =
              ∑ f ∈ Finset.univ.filter (pairwiseC3Adj T a), if h : pairwiseC3Adj T a f then (1 / 2 : ℝ) * c (Sum.inr (Sum.inl ⟨(a, f), h⟩)) else 0 := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf => ?_
            have hnot : ¬pairwiseC3Adj T a f := fun h => hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp only [hnot, ↓reduceDIte]
          rw [hR']
          refine Finset.sum_bij (fun p _ => p.1.2)
            (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm ▸ p.2⟩)
            (fun p1 h1 p2 h2 heq => Subtype.ext (Prod.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2) heq))
            (fun f hf => ⟨⟨(a, f), (Finset.mem_filter.mp hf).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
            (fun p hp => by
              have ha : a = p.1.1 := (Finset.mem_filter.mp hp).2
              have hadj : pairwiseC3Adj T a p.1.2 := ha.symm ▸ p.2
              have heq : (⟨(a, p.1.2), hadj⟩ : E) = p := Subtype.ext (Prod.ext ha rfl)
              simp only [hadj, ↓reduceDIte, heq])
        have hR : ∑ p : E, (if a = p.1.2 then (1 / 2 : ℝ) * c (Sum.inr (Sum.inl p)) else 0) =
            ∑ f : ArcPair T, if h : pairwiseC3Adj T a f then (1 / 2 : ℝ) * c (Sum.inr (Sum.inl ⟨(f, a), pairwiseC3Adj_symm T h⟩)) else 0 := by
          rw [← Finset.sum_filter]
          have hR' : ∑ f : ArcPair T, (if h : pairwiseC3Adj T a f then (1 / 2 : ℝ) * c (Sum.inr (Sum.inl ⟨(f, a), pairwiseC3Adj_symm T h⟩)) else 0) =
              ∑ f ∈ Finset.univ.filter (pairwiseC3Adj T a), if h : pairwiseC3Adj T a f then (1 / 2 : ℝ) * c (Sum.inr (Sum.inl ⟨(f, a), pairwiseC3Adj_symm T h⟩)) else 0 := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf => ?_
            have hnot : ¬pairwiseC3Adj T a f := fun h => hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp only [hnot, ↓reduceDIte]
          rw [hR']
          refine Finset.sum_bij (fun p _ => p.1.1)
            (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, pairwiseC3Adj_symm T ((Finset.mem_filter.mp hp).2.symm ▸ p.2)⟩)
            (fun p1 h1 p2 h2 heq => Subtype.ext (Prod.ext heq ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)))
            (fun f hf => ⟨⟨(f, a), pairwiseC3Adj_symm T (Finset.mem_filter.mp hf).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
            (fun p hp => by
              have ha : a = p.1.2 := (Finset.mem_filter.mp hp).2
              have hadj : pairwiseC3Adj T a p.1.1 := pairwiseC3Adj_symm T (ha.symm ▸ p.2)
              have heq : (⟨(p.1.1, a), pairwiseC3Adj_symm T hadj⟩ : E) = p := Subtype.ext (Prod.ext rfl ha)
              simp only [hadj, ↓reduceDIte, heq])
        rw [hL, hR, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => by dsimp only [y]; split_ifs <;> ring
      have h3 : ∑ v : Fin n, c (Sum.inr (Sum.inr (Sum.inl v))) * colBase (Sum.inr (Sum.inr (Sum.inl v))) (Sum.inl a) =
          w a.1.1 * w a.1.2 * (c (Sum.inr (Sum.inr (Sum.inl a.1.1))) - c (Sum.inr (Sum.inr (Sum.inl a.1.2)))) := by
        have hsp : ∀ v : Fin n, c (Sum.inr (Sum.inr (Sum.inl v))) * colBase (Sum.inr (Sum.inr (Sum.inl v))) (Sum.inl a) =
            (if a.1.1 = v then c (Sum.inr (Sum.inr (Sum.inl v))) * (w a.1.1 * w a.1.2) else 0) -
            (if a.1.2 = v then c (Sum.inr (Sum.inr (Sum.inl v))) * (w a.1.1 * w a.1.2) else 0) := fun v => by
          simp only [colBase]; split_ifs <;> ring
        simp_rw [hsp, Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single a.1.1, Finset.sum_eq_single a.1.2]
        · simp; ring
        · intro v _ hv; simp [Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro v _ hv; simp [Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h4 : ∑ v : Fin n, c (Sum.inr (Sum.inr (Sum.inr (Sum.inl v)))) * colBase (Sum.inr (Sum.inr (Sum.inr (Sum.inl v)))) (Sum.inl a) =
          -(w a.1.1 * w a.1.2 * (c (Sum.inr (Sum.inr (Sum.inr (Sum.inl a.1.1)))) - c (Sum.inr (Sum.inr (Sum.inr (Sum.inl a.1.2)))))) := by
        have hsp : ∀ v : Fin n, c (Sum.inr (Sum.inr (Sum.inr (Sum.inl v)))) * colBase (Sum.inr (Sum.inr (Sum.inr (Sum.inl v)))) (Sum.inl a) =
            -(if a.1.1 = v then c (Sum.inr (Sum.inr (Sum.inr (Sum.inl v)))) * (w a.1.1 * w a.1.2) else 0) +
            (if a.1.2 = v then c (Sum.inr (Sum.inr (Sum.inr (Sum.inl v)))) * (w a.1.1 * w a.1.2) else 0) := fun v => by
          simp only [colBase]; split_ifs <;> ring
        simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        rw [Finset.sum_eq_single a.1.1, Finset.sum_eq_single a.1.2]
        · simp; ring
        · intro v _ hv; simp [Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro v _ hv; simp [Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h5 : ∑ x : Unit, c (Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))) * colBase (Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))) (Sum.inl a) = 0 := by
        simp [colBase]
      rw [h1, h2, h3, h4, h5]; dsimp only [θ]; ring
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hsum_y : ∑ e : ArcPair T, ∑ f : ArcPair T, y e f = ∑ p : E, c (Sum.inr (Sum.inl p)) := by
        rw [← Fintype.sum_prod_type']
        have hfilt : ∑ p : ArcPair T × ArcPair T, y p.1 p.2 = ∑ p : E, y p.1.1 p.1.2 := by
          have hsub : ∑ p : ArcPair T × ArcPair T, y p.1 p.2 =
              ∑ p ∈ Finset.univ.filter (fun p : ArcPair T × ArcPair T => pairwiseC3Adj T p.1 p.2), y p.1 p.2 := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp =>
              hy_zero p.1 p.2 fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [hsub]
          exact Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) (fun _ _ => Finset.mem_univ _)
            (fun p1 _ p2 _ h => congrArg Subtype.val h)
            (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, Subtype.ext rfl⟩)
            (fun _ _ => rfl)
        let swapE : E ≃ E :=
          { toFun := fun p => ⟨(p.1.2, p.1.1), pairwiseC3Adj_symm T p.2⟩
            invFun := fun p => ⟨(p.1.2, p.1.1), pairwiseC3Adj_symm T p.2⟩
            left_inv := fun p => Subtype.ext (by ext <;> rfl)
            right_inv := fun p => Subtype.ext (by ext <;> rfl) }
        rw [hfilt]
        have hsp : ∑ p : E, y p.1.1 p.1.2 =
            (∑ p : E, (1 / 2 : ℝ) * c (Sum.inr (Sum.inl p))) +
            (∑ p : E, (1 / 2 : ℝ) * c (Sum.inr (Sum.inl (swapE p)))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => by
            have hp_eq : (⟨(p.1.1, p.1.2), p.2⟩ : E) = p := Subtype.ext (Prod.ext rfl rfl)
            simp only [y, p.2, ↓reduceDIte, swapE, Equiv.coe_fn_mk, hp_eq]
        rw [hsp, Equiv.sum_comp swapE (fun p : E => (1 / 2 : ℝ) * c (Sum.inr (Sum.inl p))), ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      simp only [colBase, mul_one, mul_zero, Finset.sum_const_zero, zero_add, Fintype.sum_unique, u]
      rw [hsum_y, Finset.mul_sum]; ring
  -- Shared Farkas dual `ξ` decoder for `colBase`:
  have hξ_decode : ∀ ξ : (ArcPair T ⊕ Unit) → ℝ,
      (∀ i, 0 ≤ dotProduct (colBase i) ξ) →
      (0 ≤ ξ (Sum.inr ())) ∧
      (∀ e : ArcPair T, 0 ≤ ξ (Sum.inl e) + ξ (Sum.inr ())) ∧
      (∀ e f : ArcPair T, pairwiseC3Adj T e f → 0 ≤ ξ (Sum.inl e) + ξ (Sum.inl f) + ξ (Sum.inr ())) ∧
      (∀ v : Fin n,
        ∑ e : ArcPair T, (if e.1.1 = v then w e.1.1 * w e.1.2 * (-ξ (Sum.inl e)) else 0) =
        ∑ e : ArcPair T, (if e.1.2 = v then w e.1.1 * w e.1.2 * (-ξ (Sum.inl e)) else 0)) ∧
      (dotProduct rhsV ξ = B * ξ (Sum.inr ()) - ∑ e : ArcPair T, w e.1.1 * w e.1.2 * (-ξ (Sum.inl e))) := by
    intro ξ hξ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h := hξ (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold dotProduct at h; rw [Fintype.sum_sum_type] at h; simpa [colBase] using h
    · intro e; have h := hξ (Sum.inl e)
      unfold dotProduct at h; rw [Fintype.sum_sum_type] at h
      simp only [colBase, Fintype.sum_unique, one_mul] at h
      rw [Finset.sum_eq_single e] at h
      · simpa using h
      · intro a _ ha; simp [ha]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro e f hadj; have h := hξ (Sum.inr (Sum.inl ⟨(e, f), hadj⟩))
      unfold dotProduct at h; rw [Fintype.sum_sum_type] at h
      simp only [colBase, Fintype.sum_unique] at h
      have h1 : ∑ a : ArcPair T, ((if a = e then (1 / 2 : ℝ) else 0) + (if a = f then (1 / 2 : ℝ) else 0)) * ξ (Sum.inl a) =
          (1 / 2 : ℝ) * ξ (Sum.inl e) + (1 / 2 : ℝ) * ξ (Sum.inl f) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single e, Finset.sum_eq_single f] <;> simp (config := { contextual := true })
      rw [h1] at h; linarith
    · intro v
      have hp1 := hξ (Sum.inr (Sum.inr (Sum.inl v)))
      have hp2 := hξ (Sum.inr (Sum.inr (Sum.inr (Sum.inl v))))
      have hd1 : dotProduct (colBase (Sum.inr (Sum.inr (Sum.inl v)))) ξ =
          -((∑ e : ArcPair T, if e.1.1 = v then w e.1.1 * w e.1.2 * (-ξ (Sum.inl e)) else 0) -
            (∑ e : ArcPair T, if e.1.2 = v then w e.1.1 * w e.1.2 * (-ξ (Sum.inl e)) else 0)) := by
        unfold dotProduct; rw [Fintype.sum_sum_type]
        simp only [colBase, Fintype.sum_unique, zero_mul, add_zero]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      have hd2 : dotProduct (colBase (Sum.inr (Sum.inr (Sum.inr (Sum.inl v))))) ξ =
          -(dotProduct (colBase (Sum.inr (Sum.inr (Sum.inl v)))) ξ) := by
        unfold dotProduct; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by cases j <;> simp [colBase]
      linarith
    · unfold dotProduct; rw [Fintype.sum_sum_type]; simp only [rhsV, Fintype.sum_unique]
      have : ∑ e : ArcPair T, w e.1.1 * w e.1.2 * ξ (Sum.inl e) =
          -∑ e : ArcPair T, w e.1.1 * w e.1.2 * (-ξ (Sum.inl e)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun e _ => by ring
      linarith
  constructor
  · -- Part (1): `P(T, w)` (`0 ≤ A ≤ 1`, unconstrained `θ`) using `colBase` + slack `r : ArcPair T`.
    constructor
    · intro hPrimal
      let col1 : ((ArcPair T ⊕ E ⊕ Fin n ⊕ Fin n ⊕ Unit) ⊕ ArcPair T) → ((ArcPair T ⊕ Unit) → ℝ)
        | Sum.inl i, j => colBase i j
        | Sum.inr e, Sum.inl a => if a = e then -1 else 0
        | Sum.inr _, Sum.inr () => 0
      rcases finite_farkas_lemma col1 rhsV with ⟨c, hc_nn, hc_eq⟩ | ⟨ξ, hξ_ge, hξ_lt⟩
      · obtain ⟨hu_nn, hy_nn, hy_symm, hy_zero, hrow_b, hobj_b⟩ :=
          hextract (fun i => c (Sum.inl i)) (fun i => hc_nn (Sum.inl i))
        let u : ArcPair T → ℝ := fun e => c (Sum.inl (Sum.inl e))
        let y : ArcPair T → ArcPair T → ℝ := fun e f =>
          if h : pairwiseC3Adj T e f then
            (1 / 2 : ℝ) * c (Sum.inl (Sum.inr (Sum.inl ⟨(e, f), h⟩))) +
            (1 / 2 : ℝ) * c (Sum.inl (Sum.inr (Sum.inl ⟨(f, e), pairwiseC3Adj_symm T h⟩)))
          else 0
        let θ : Fin n → ℝ := fun v =>
          c (Sum.inl (Sum.inr (Sum.inr (Sum.inl v)))) - c (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl v)))))
        have hcov : ∀ a : ArcPair T, hodgeTutteEdgeCap T w θ a ≤ u a + ∑ f : ArcPair T, y a f := fun a => by
          have hrow := congrFun hc_eq (Sum.inl a)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rhsV] at hrow
          rw [Fintype.sum_sum_type] at hrow
          have hr : ∑ e : ArcPair T, c (Sum.inr e) * col1 (Sum.inr e) (Sum.inl a) = -c (Sum.inr a) := by
            rw [Finset.sum_eq_single a]
            · simp [col1]
            · intro e _ he; simp [col1, Ne.symm he]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          have hb := hrow_b a; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hb
          have hlin : w a.1.1 * w a.1.2 * (1 - θ a.1.1 + θ a.1.2) ≤ u a + ∑ f : ArcPair T, y a f := by
            have := hc_nn (Sum.inr a); change _ = w a.1.1 * w a.1.2 at hrow
            rw [hr] at hrow; linarith
          unfold hodgeTutteEdgeCap
          rcases le_total (1 - θ a.1.1 + θ a.1.2) 0 with hle0 | hge0
          · rw [max_eq_right hle0, mul_zero]
            exact add_nonneg (hu_nn a) (Finset.sum_nonneg fun f _ => hy_nn a f)
          · rw [max_eq_left hge0]; exact hlin
        have hobj : (∑ e : ArcPair T, u e) + (1 / 2 : ℝ) * (∑ e : ArcPair T, ∑ f : ArcPair T, y e f) ≤ B := by
          have hlast := congrFun hc_eq (Sum.inr ())
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rhsV] at hlast
          rw [Fintype.sum_sum_type] at hlast
          simp only [col1, mul_zero, Finset.sum_const_zero, add_zero] at hlast
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hobj_b
          linarith [hc_nn (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))]
        exact ⟨θ, hDual_to_Bal (hodgeTutteEdgeCap T w θ)
          (fun e => mul_nonneg (mul_nonneg (hw _) (hw _)) (le_max_right _ _))
          u y hu_nn hy_nn hy_symm hy_zero hcov hobj⟩
      · exfalso
        obtain ⟨hξ_nn, hξ_u, hξ_c3, hξ_bal, hdot_rhs⟩ := hξ_decode ξ (fun i => hξ_ge (Sum.inl i))
        have hξ_le0 : ∀ e : ArcPair T, ξ (Sum.inl e) ≤ 0 := fun e => by
          have h := hξ_ge (Sum.inr e)
          unfold dotProduct at h; rw [Fintype.sum_sum_type] at h
          simp only [col1, Fintype.sum_unique, zero_mul, add_zero] at h
          rw [Finset.sum_eq_single e] at h
          · simp at h; linarith
          · intro a _ ha; simp [ha]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rcases eq_or_lt_of_le hξ_nn with h0 | hpos
        · have hall0 : ∀ e, ξ (Sum.inl e) = 0 := fun e => le_antisymm (hξ_le0 e) (by linarith [hξ_u e])
          simp [hdot_rhs, ← h0, hall0] at hξ_lt
        · let α := ξ (Sum.inr ())
          let A : ArcPair T → ℝ := fun e => -ξ (Sum.inl e) / α
          have hA_rng : ∀ e, 0 ≤ A e ∧ A e ≤ 1 := fun e =>
            ⟨div_nonneg (by linarith [hξ_le0 e]) hpos.le, (div_le_one hpos).mpr (by linarith [hξ_u e])⟩
          have hA_c3 : ∀ e f, pairwiseC3Adj T e f → A e + A f ≤ 1 := fun e f hadj => by
            dsimp only [A]; rw [← add_div, div_le_one hpos]; linarith [hξ_c3 e f hadj]
          have hA_bal : ∀ v : Fin n,
              ∑ e : ArcPair T, (if e.1.1 = v then w e.1.1 * w e.1.2 * A e else 0) =
              ∑ e : ArcPair T, (if e.1.2 = v then w e.1.1 * w e.1.2 * A e else 0) := fun v => by
            have hL : ∑ e : ArcPair T, (if e.1.1 = v then w e.1.1 * w e.1.2 * A e else 0) =
                (∑ e : ArcPair T, if e.1.1 = v then w e.1.1 * w e.1.2 * (-ξ (Sum.inl e)) else 0) / α := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun e _ => by dsimp [A]; split_ifs <;> ring
            have hR : ∑ e : ArcPair T, (if e.1.2 = v then w e.1.1 * w e.1.2 * A e else 0) =
                (∑ e : ArcPair T, if e.1.2 = v then w e.1.1 * w e.1.2 * (-ξ (Sum.inl e)) else 0) / α := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun e _ => by dsimp [A]; split_ifs <;> ring
            rw [hL, hR, hξ_bal v]
          have hbd := hPrimal A hA_rng hA_c3 hA_bal
          have hsum_eq : ∑ e : ArcPair T, w e.1.1 * w e.1.2 * A e =
              (∑ e : ArcPair T, w e.1.1 * w e.1.2 * (-ξ (Sum.inl e))) / α := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun e _ => by dsimp [A]; ring
          rw [hsum_eq, div_le_iff₀ hpos] at hbd; rw [hdot_rhs] at hξ_lt; linarith
    · rintro ⟨θ, hBal⟩ A hA_rng hA_c3 hA_bal
      have htel := htel_bal A θ hA_bal
      have h1 : ∑ e : ArcPair T, w e.1.1 * w e.1.2 * A e =
          ∑ e : ArcPair T, w e.1.1 * w e.1.2 * (1 - θ e.1.1 + θ e.1.2) * A e := by
        have : ∑ e : ArcPair T, w e.1.1 * w e.1.2 * (1 - θ e.1.1 + θ e.1.2) * A e =
            (∑ e : ArcPair T, w e.1.1 * w e.1.2 * A e) -
            (∑ e : ArcPair T, w e.1.1 * w e.1.2 * A e * (θ e.1.1 - θ e.1.2)) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ => by ring
        rw [this, htel, sub_zero]
      have h2 : ∑ e : ArcPair T, w e.1.1 * w e.1.2 * (1 - θ e.1.1 + θ e.1.2) * A e ≤
          ∑ e : ArcPair T, hodgeTutteEdgeCap T w θ e * A e :=
        Finset.sum_le_sum fun e _ => by
          unfold hodgeTutteEdgeCap
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (hw _) (hw _))) (hA_rng e).1
      rw [h1]
      exact h2.trans (hBal_to_primal (hodgeTutteEdgeCap T w θ)
        (fun e => mul_nonneg (mul_nonneg (hw _) (hw _)) (le_max_right _ _))
        hBal A (fun e => (hA_rng e).2) hA_c3)
  · -- Part (2): `OPT_drop(T, w)` directly from `colBase`!
    constructor
    · intro hPrimal
      rcases finite_farkas_lemma colBase rhsV with ⟨c, hc_nn, hc_eq⟩ | ⟨ξ, hξ_ge, hξ_lt⟩
      · obtain ⟨hu_nn, hy_nn, hy_symm, hy_zero, hrow_b, hobj_b⟩ := hextract c hc_nn
        let u : ArcPair T → ℝ := fun e => c (Sum.inl e)
        let y : ArcPair T → ArcPair T → ℝ := fun e f =>
          if h : pairwiseC3Adj T e f then
            (1 / 2 : ℝ) * c (Sum.inr (Sum.inl ⟨(e, f), h⟩)) +
            (1 / 2 : ℝ) * c (Sum.inr (Sum.inl ⟨(f, e), pairwiseC3Adj_symm T h⟩))
          else 0
        let θ : Fin n → ℝ := fun v =>
          c (Sum.inr (Sum.inr (Sum.inl v))) - c (Sum.inr (Sum.inr (Sum.inr (Sum.inl v))))
        have hcov_eq : ∀ a : ArcPair T, w a.1.1 * w a.1.2 * (1 - θ a.1.1 + θ a.1.2) = u a + ∑ f : ArcPair T, y a f := fun a => by
          have hrow := congrFun hc_eq (Sum.inl a); have hb := hrow_b a
          change (∑ i, c i • colBase i) (Sum.inl a) = w a.1.1 * w a.1.2 at hrow; linarith
        have hθ_bd : ∀ a : ArcPair T, 0 < w a.1.1 * w a.1.2 → θ a.1.1 - θ a.1.2 ≤ 1 := fun a hwp => by
          have hnn : 0 ≤ w a.1.1 * w a.1.2 * (1 - θ a.1.1 + θ a.1.2) := by
            rw [hcov_eq a]; exact add_nonneg (hu_nn a) (Finset.sum_nonneg fun f _ => hy_nn a f)
          nlinarith
        have hobj : (∑ e : ArcPair T, u e) + (1 / 2 : ℝ) * (∑ e : ArcPair T, ∑ f : ArcPair T, y e f) ≤ B := by
          have hlast := congrFun hc_eq (Sum.inr ())
          change (∑ i, c i • colBase i) (Sum.inr ()) = B at hlast
          linarith [hc_nn (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))]
        exact ⟨θ, hθ_bd, hDual_to_Bal (fun e => w e.1.1 * w e.1.2 * (1 - θ e.1.1 + θ e.1.2))
          (fun e => by rw [hcov_eq e]; exact add_nonneg (hu_nn e) (Finset.sum_nonneg fun f _ => hy_nn e f))
          u y hu_nn hy_nn hy_symm hy_zero (fun e => (hcov_eq e).le) hobj⟩
      · exfalso
        obtain ⟨hξ_nn, hξ_u, hξ_c3, hξ_bal, hdot_rhs⟩ := hξ_decode ξ hξ_ge
        rcases eq_or_lt_of_le hξ_nn with h0 | hpos
        · have hle0 : ∀ e : ArcPair T, -ξ (Sum.inl e) ≤ 0 := fun e => by linarith [hξ_u e]
          have hsum_le0 : ∑ e : ArcPair T, w e.1.1 * w e.1.2 * (-ξ (Sum.inl e)) ≤ 0 :=
            Finset.sum_nonpos fun e _ => mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw _) (hw _)) (hle0 e)
          rw [hdot_rhs, ← h0, mul_zero, zero_sub] at hξ_lt; linarith
        · let α := ξ (Sum.inr ())
          let A : ArcPair T → ℝ := fun e => -ξ (Sum.inl e) / α
          have hA1 : ∀ e, A e ≤ 1 := fun e => (div_le_one hpos).mpr (by linarith [hξ_u e])
          have hAc3 : ∀ e f, pairwiseC3Adj T e f → A e + A f ≤ 1 := fun e f hadj => by
            dsimp only [A]; rw [← add_div, div_le_one hpos]; linarith [hξ_c3 e f hadj]
          have hAbal : ∀ v : Fin n,
              ∑ e : ArcPair T, (if e.1.1 = v then w e.1.1 * w e.1.2 * A e else 0) =
              ∑ e : ArcPair T, (if e.1.2 = v then w e.1.1 * w e.1.2 * A e else 0) := fun v => by
            have hL : ∑ e : ArcPair T, (if e.1.1 = v then w e.1.1 * w e.1.2 * A e else 0) =
                (∑ e : ArcPair T, if e.1.1 = v then w e.1.1 * w e.1.2 * (-ξ (Sum.inl e)) else 0) / α := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun e _ => by dsimp [A]; split_ifs <;> ring
            have hR : ∑ e : ArcPair T, (if e.1.2 = v then w e.1.1 * w e.1.2 * A e else 0) =
                (∑ e : ArcPair T, if e.1.2 = v then w e.1.1 * w e.1.2 * (-ξ (Sum.inl e)) else 0) / α := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun e _ => by dsimp [A]; split_ifs <;> ring
            rw [hL, hR, hξ_bal v]
          have hbd := hPrimal A hA1 hAc3 hAbal
          have hsum_eq : ∑ e : ArcPair T, w e.1.1 * w e.1.2 * A e =
              (∑ e : ArcPair T, w e.1.1 * w e.1.2 * (-ξ (Sum.inl e))) / α := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun e _ => by dsimp [A]; ring
          rw [hsum_eq, div_le_iff₀ hpos] at hbd; rw [hdot_rhs] at hξ_lt; linarith
    · rintro ⟨θ, hθ_bd, hBal⟩ A hA1 hAC3 hAbal
      have htel := htel_bal A θ hAbal
      have h1 : ∑ e : ArcPair T, w e.1.1 * w e.1.2 * A e =
          ∑ e : ArcPair T, w e.1.1 * w e.1.2 * (1 - θ e.1.1 + θ e.1.2) * A e := by
        have : ∑ e : ArcPair T, w e.1.1 * w e.1.2 * (1 - θ e.1.1 + θ e.1.2) * A e =
            (∑ e : ArcPair T, w e.1.1 * w e.1.2 * A e) -
            (∑ e : ArcPair T, w e.1.1 * w e.1.2 * A e * (θ e.1.1 - θ e.1.2)) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ => by ring
        rw [this, htel, sub_zero]
      rw [h1]
      exact hBal_to_primal (fun e => w e.1.1 * w e.1.2 * (1 - θ e.1.1 + θ e.1.2))
        (fun e => by
          by_cases hwp : 0 < w e.1.1 * w e.1.2
          · exact mul_nonneg hwp.le (by linarith [hθ_bd e hwp])
          · have h0 : w e.1.1 * w e.1.2 = 0 := le_antisymm (not_lt.mp hwp) (mul_nonneg (hw _) (hw _))
            rw [h0, zero_mul])
        hBal A hA1 hAC3

/-- **Half-Integral 3-Level Hodge–Tutte Conjecture (`Conj Half-HT`, `V66` Conj 3.2):**
    For EVERY finite tournament `T` on `n` vertices, there exists a 3-level half-integral
    potential `θ : Fin n → ℝ` with values in `{-1/2, 0, +1/2}` (automatically obeying
    `θ u - θ v ≤ 1`!) such that every independent set `I ∈ Indep(G_T)` satisfies the
    Balinski bound `b_θ(I) + b_θ(D_dom(I)) ≤ n * (n - 1) / 2` (equivalently `J_T(θ) ≤ n(n-1)/4`). -/
def HalfIntegralHodgeTutteHolds : Prop :=
  ∀ (n : ℕ) (T : OrientedDigraph n), IsTournament T →
    ∃ θ : Fin n → ℝ,
      (∀ v : Fin n, θ v = -(1 / 2 : ℝ) ∨ θ v = 0 ∨ θ v = 1 / 2) ∧
      ∀ I : Finset (ArcPair T), IsIndepPairwiseC3 T I →
        (∑ e ∈ I, (1 - θ e.1.1 + θ e.1.2)) + (∑ e ∈ domCompArcs T I, (1 - θ e.1.1 + θ e.1.2)) ≤
          ((n * (n - 1) : ℕ) : ℝ) / 2

/-- **Bridge (`V66` §3.2 — Upgraded Gate 13 Bridge):**
    Half-Integral 3-Level Hodge–Tutte (`Conj Half-HT`) unconditionally implies
    `PairwiseC3PigeonholeHolds` (Gate 12) AND full all-`n` `WeightedEulerianCH4`! -/
theorem halfIntegral_hodgeTutte_implies_pairwiseC3_and_weightedEulerianCH4
    (hHT : HalfIntegralHodgeTutteHolds) :
    PairwiseC3PigeonholeHolds ∧ WeightedEulerianCH4 := by
  have hP : PairwiseC3PigeonholeHolds := by
    intro n T hT A hA_rng hA_c3 hA_eul
    obtain ⟨θ, hθ_val, hBal⟩ := hHT n T hT
    have hθ_bd : ∀ e : ArcPair T, (0 : ℝ) < 1 * 1 → θ e.1.1 - θ e.1.2 ≤ 1 := fun e _ => by
      rcases hθ_val e.1.1 with h1 | h1 | h1 <;> rcases hθ_val e.1.2 with h2 | h2 | h2 <;> linarith
    have hduality := ((hodgeTutte_gate12_and_master12_strong_duality T (fun _ => 1)
      (fun _ => by norm_num) (((n * (n - 1) : ℕ) : ℝ) / 4)).2).mpr
      ⟨θ, hθ_bd, fun I hI => by
        have hIbd := hBal I hI
        simp only [one_mul]
        linarith⟩
    let A' : ArcPair T → ℝ := fun e => A e.1.1 e.1.2
    have hA'_le : ∀ e : ArcPair T, A' e ≤ 1 := fun e => (hA_rng e.1.1 e.1.2 e.2).2
    have hA'_c3 : ∀ e f : ArcPair T, pairwiseC3Adj T e f → A' e + A' f ≤ 1 := fun e f hadj => by
      dsimp only [A']
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1]; exact hA_c3 e.1.1 e.1.2 f.1.2 e.2 (h1 ▸ f.2) h2
      · rw [add_comm, ← h1]; exact hA_c3 f.1.1 f.1.2 e.1.2 f.2 (h1 ▸ e.2) h2
    have hA'_bal : ∀ v : Fin n,
        ∑ e : ArcPair T, (if e.1.1 = v then 1 * 1 * A' e else 0) =
        ∑ e : ArcPair T, (if e.1.2 = v then 1 * 1 * A' e else 0) := fun v => by
      have hL : ∑ e : ArcPair T, (if e.1.1 = v then 1 * 1 * A' e else 0) =
          ∑ u : Fin n, (if T.adj v u = true then A v u else 0) := by
        simp only [one_mul, A', ← Finset.sum_filter]
        refine Finset.sum_bij (fun e _ => e.1.2)
          (fun e he => by
            have h := (Finset.mem_filter.mp he).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ e.2⟩)
          (fun e1 h1 e2 h2 heq => by
            have hv1 := (Finset.mem_filter.mp h1).2; have hv2 := (Finset.mem_filter.mp h2).2
            exact Subtype.ext (Prod.ext (hv1.trans hv2.symm) heq))
          (fun u hu => ⟨⟨(v, u), (Finset.mem_filter.mp hu).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          (fun e he => by rw [(Finset.mem_filter.mp he).2])
      have hR : ∑ e : ArcPair T, (if e.1.2 = v then 1 * 1 * A' e else 0) =
          ∑ u : Fin n, (if T.adj u v = true then A u v else 0) := by
        simp only [one_mul, A', ← Finset.sum_filter]
        refine Finset.sum_bij (fun e _ => e.1.1)
          (fun e he => by
            have h := (Finset.mem_filter.mp he).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ e.2⟩)
          (fun e1 h1 e2 h2 heq => by
            have hv1 := (Finset.mem_filter.mp h1).2; have hv2 := (Finset.mem_filter.mp h2).2
            exact Subtype.ext (Prod.ext heq (hv1.trans hv2.symm)))
          (fun u hu => ⟨⟨(u, v), (Finset.mem_filter.mp hu).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          (fun e he => by rw [(Finset.mem_filter.mp he).2])
      rw [hL, hR, hA_eul v]
    have hbd := hduality A' hA'_le hA'_c3 hA'_bal
    have hsum_eq : ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then A u v else 0) =
        ∑ e : ArcPair T, 1 * 1 * A' e := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) (fun _ _ => Finset.mem_univ _)
        (fun p1 _ p2 _ h => congrArg Subtype.val h)
        (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, Subtype.ext rfl⟩)
        (fun p _ => by simp [A'])
    rwa [hsum_eq]
  exact ⟨hP, pairwiseC3_pigeonhole_implies_weightedEulerianCH4 hP⟩

/-! ==========================================================================
    Part 3 — Weighted Rank-1 Bilinear Corner-Matching Tensor (`Thm 5.1`),
             Vertex-Decoupled `B_v` Regular `n ≤ 9` Closure (`Thm 6.1`),
             `c_3^w`-Ratio `≤ 2` / Skew-Hadamard Closure & Bipartisan `TT_k`
             Expansion (`Thm 6.2`)
    ========================================================================== -/

/-- **Weighted Rank-1 Bilinear Corner-Matching Tensor Composition (`V66` Thm 5.1):**
    For ANY unequal-block substitution `T = T₀[T₁, ..., T_m]` with positive vertex weights
    `w a i > 0` (`W a := ∑ i, w a i`, `∑ a, W a = 1`):
    1. Outer tournament `T₀` admits a directed `W`-weighted fractional cycle cover `Y₀ ≥ 0`
       (`∑_c Y₀ a b c = ∑_c' Y₀ c' a b = (1/2) W a W b` on every arc `a → b` of `T₀`, supported on `C_3(T₀)`);
    2. Each inner block `a` has weighted-mean-zero potential `θ a i ∈ [-1/2, +1/2]`
       (`∑ i, w a i * θ a i = 0`) and inner dual value `D a ≤ (1/4)(W a ^ 2 - ∑ i, (w a i)^2)`.
    Then the **Rank-1 Bilinear Corner Weight** on cross-block directed 3-cycle corners
    `y_{(a,i)→(b,j)→(c,k)} = 4 Y₀(a,b,c) w_{a,i} w_{b,j} w_{c,k} / (W_a W_b W_c) * (1/2 - θ_{a,i})(1/2 + θ_{c,k}) ≥ 0`
    achieves **EXACT ZERO CROSS-BLOCK SLACK** `deg_y((a,i) → (b,j)) = w_{a,i} w_{b,j} (1 - θ_{a,i} + θ_{b,j})`,
    preserves global weighted-mean-zero `∑_{a,i} w_{a,i} θ_{a,i} = 0`, and achieves total dual value
    `≤ (1 - ∑_{a,i} w_{a,i}^2) / 4`! -/
theorem weighted_rank1_bilinear_corner_tensor_composition {m : ℕ}
    (T₀ : OrientedDigraph m) (hT₀ : IsTournament T₀)
    (r : Fin m → ℕ)
    (w : (a : Fin m) → Fin (r a) → ℝ)
    (hw_pos : ∀ a i, 0 < w a i)
    (W : Fin m → ℝ) (hW_def : ∀ a, W a = ∑ i : Fin (r a), w a i)
    (hW_pos : ∀ a, 0 < W a) (hW_sum : ∑ a : Fin m, W a = 1)
    (Y₀ : Fin m → Fin m → Fin m → ℝ)
    (hY₀_nn : ∀ a b c, 0 ≤ Y₀ a b c)
    (hY₀_supp : ∀ a b c, Y₀ a b c ≠ 0 → T₀.adj a b = true ∧ T₀.adj b c = true ∧ T₀.adj c a = true)
    (hY₀_out : ∀ a b, T₀.adj a b = true → ∑ c : Fin m, Y₀ a b c = (1 / 2 : ℝ) * W a * W b)
    (hY₀_in : ∀ a b, T₀.adj a b = true → ∑ c : Fin m, Y₀ c a b = (1 / 2 : ℝ) * W a * W b)
    (θ : (a : Fin m) → Fin (r a) → ℝ)
    (hθ_rng : ∀ a i, -(1 / 2 : ℝ) ≤ θ a i ∧ θ a i ≤ 1 / 2)
    (hθ_mean : ∀ a, ∑ i : Fin (r a), w a i * θ a i = 0)
    (D_in : Fin m → ℝ)
    (hD_in : ∀ a, D_in a ≤ (1 / 4 : ℝ) * (W a ^ 2 - ∑ i : Fin (r a), (w a i) ^ 2)) :
    let corner : (a : Fin m) → Fin (r a) → (b : Fin m) → Fin (r b) → (c : Fin m) → Fin (r c) → ℝ :=
      fun a i b j c k =>
        4 * Y₀ a b c * w a i * w b j * w c k / (W a * W b * W c) *
          ((1 / 2 : ℝ) - θ a i) * ((1 / 2 : ℝ) + θ c k)
    -- (1) Nonnegativity of every cross-block corner weight
    (∀ a i b j c k, 0 ≤ corner a i b j c k) ∧
    -- (2) Exact zero cross-block slack on EVERY cross-block arc `(a, i) → (b, j)`
    (∀ a b, T₀.adj a b = true → ∀ (i : Fin (r a)) (j : Fin (r b)),
      (∑ c : Fin m, ∑ k : Fin (r c), corner a i b j c k) +
      (∑ c : Fin m, ∑ k : Fin (r c), corner c k a i b j) =
        w a i * w b j * (1 - θ a i + θ b j)) ∧
    -- (3) Global weighted-mean-zero preserved (enabling arbitrary-depth iteration!)
    (∑ a : Fin m, ∑ i : Fin (r a), w a i * θ a i = 0) ∧
    -- (4) Exact global dual value bound `≤ (1 - ‖w‖₂²) / 4`!
    ((∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
        ∑ i : Fin (r a), ∑ j : Fin (r b), ∑ k : Fin (r c), corner a i b j c k) +
      ∑ a : Fin m, D_in a ≤
        (1 / 4 : ℝ) * (1 - ∑ a : Fin m, ∑ i : Fin (r a), (w a i) ^ 2)) := by
  intro corner
  have hsum_plus : ∀ c : Fin m, ∑ k : Fin (r c), w c k * ((1 / 2 : ℝ) + θ c k) = W c / 2 := fun c => by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hθ_mean c, add_zero, hW_def c]; ring
  have hsum_minus : ∀ c : Fin m, ∑ k : Fin (r c), w c k * ((1 / 2 : ℝ) - θ c k) = W c / 2 := fun c => by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hθ_mean c, sub_zero, hW_def c]; ring
  refine ⟨fun a i b j c k => ?_, fun a b hab i j => ?_, ?_, ?_⟩
  · dsimp only [corner]
    have h1 : 0 ≤ (1 / 2 : ℝ) - θ a i := by linarith [(hθ_rng a i).2]
    have h2 : 0 ≤ (1 / 2 : ℝ) + θ c k := by linarith [(hθ_rng c k).1]
    have hnum : 0 ≤ 4 * Y₀ a b c * w a i * w b j * w c k :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hY₀_nn a b c)) (hw_pos a i).le) (hw_pos b j).le) (hw_pos c k).le
    exact mul_nonneg (mul_nonneg (div_nonneg hnum
      (mul_pos (mul_pos (hW_pos a) (hW_pos b)) (hW_pos c)).le) h1) h2
  · have hfirst : ∑ c : Fin m, ∑ k : Fin (r c), corner a i b j c k =
        w a i * w b j * ((1 / 2 : ℝ) - θ a i) := by
      have hinner : ∀ c : Fin m, ∑ k : Fin (r c), corner a i b j c k =
          2 * Y₀ a b c * w a i * w b j / (W a * W b) * ((1 / 2 : ℝ) - θ a i) := fun c => by
        have hfac : ∀ k : Fin (r c), corner a i b j c k =
            (4 * Y₀ a b c * w a i * w b j / (W a * W b * W c) * ((1 / 2 : ℝ) - θ a i)) *
            (w c k * ((1 / 2 : ℝ) + θ c k)) := fun k => by dsimp only [corner]; ring
        simp_rw [hfac, ← Finset.mul_sum, hsum_plus c]
        have hWa := ne_of_gt (hW_pos a); have hWb := ne_of_gt (hW_pos b); have hWc := ne_of_gt (hW_pos c)
        field_simp [hWa, hWb, hWc]; ring
      simp_rw [hinner]
      have hfac2 : ∀ c : Fin m, 2 * Y₀ a b c * w a i * w b j / (W a * W b) * ((1 / 2 : ℝ) - θ a i) =
          Y₀ a b c * (2 * w a i * w b j / (W a * W b) * ((1 / 2 : ℝ) - θ a i)) := fun c => by ring
      simp_rw [hfac2, ← Finset.sum_mul, hY₀_out a b hab]
      have hWa := ne_of_gt (hW_pos a); have hWb := ne_of_gt (hW_pos b)
      field_simp [hWa, hWb]
    have hsecond : ∑ c : Fin m, ∑ k : Fin (r c), corner c k a i b j =
        w a i * w b j * ((1 / 2 : ℝ) + θ b j) := by
      have hinner : ∀ c : Fin m, ∑ k : Fin (r c), corner c k a i b j =
          2 * Y₀ c a b * w a i * w b j / (W a * W b) * ((1 / 2 : ℝ) + θ b j) := fun c => by
        have hfac : ∀ k : Fin (r c), corner c k a i b j =
            (4 * Y₀ c a b * w a i * w b j / (W c * W a * W b) * ((1 / 2 : ℝ) + θ b j)) *
            (w c k * ((1 / 2 : ℝ) - θ c k)) := fun k => by dsimp only [corner]; ring
        simp_rw [hfac, ← Finset.mul_sum, hsum_minus c]
        have hWa := ne_of_gt (hW_pos a); have hWb := ne_of_gt (hW_pos b); have hWc := ne_of_gt (hW_pos c)
        field_simp [hWa, hWb, hWc]; ring
      simp_rw [hinner]
      have hfac2 : ∀ c : Fin m, 2 * Y₀ c a b * w a i * w b j / (W a * W b) * ((1 / 2 : ℝ) + θ b j) =
          Y₀ c a b * (2 * w a i * w b j / (W a * W b) * ((1 / 2 : ℝ) + θ b j)) := fun c => by ring
      simp_rw [hfac2, ← Finset.sum_mul, hY₀_in a b hab]
      have hWa := ne_of_gt (hW_pos a); have hWb := ne_of_gt (hW_pos b)
      field_simp [hWa, hWb]
    rw [hfirst, hsecond]; ring
  · simp_rw [hθ_mean, Finset.sum_const_zero]
  · -- Total cross-block corner sum = `∑_{a,b,c} Y₀ a b c = (1/2) ∑_{a → b} W a W b = (1/4)(1 - ∑ W_a^2)`!
    have hcross : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
        ∑ i : Fin (r a), ∑ j : Fin (r b), ∑ k : Fin (r c), corner a i b j c k =
        ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, Y₀ a b c := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      have hstep : ∑ i : Fin (r a), ∑ j : Fin (r b), ∑ k : Fin (r c), corner a i b j c k =
          (4 * Y₀ a b c / (W a * W b * W c)) *
          (∑ i : Fin (r a), w a i * ((1 / 2 : ℝ) - θ a i)) *
          (∑ j : Fin (r b), w b j) *
          (∑ k : Fin (r c), w c k * ((1 / 2 : ℝ) + θ c k)) := by
        have hk : ∀ (i : Fin (r a)) (j : Fin (r b)),
            ∑ k : Fin (r c), corner a i b j c k =
              (4 * Y₀ a b c / (W a * W b * W c) * (w a i * ((1 / 2 : ℝ) - θ a i)) * w b j) *
              (∑ k : Fin (r c), w c k * ((1 / 2 : ℝ) + θ c k)) := fun i j => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by dsimp only [corner]; ring
        simp_rw [hk, ← Finset.sum_mul]
        have hj : ∀ i : Fin (r a),
            ∑ j : Fin (r b), (4 * Y₀ a b c / (W a * W b * W c) * (w a i * ((1 / 2 : ℝ) - θ a i)) * w b j) =
              (4 * Y₀ a b c / (W a * W b * W c) * (w a i * ((1 / 2 : ℝ) - θ a i))) * (∑ j : Fin (r b), w b j) :=
          fun i => (Finset.mul_sum _ _ _).symm
        simp_rw [hj, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hstep, hsum_minus a, ← hW_def b, hsum_plus c]
      have hWa := ne_of_gt (hW_pos a); have hWb := ne_of_gt (hW_pos b); have hWc := ne_of_gt (hW_pos c)
      field_simp [hWa, hWb, hWc]; ring
    have hYsum : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, Y₀ a b c =
        (1 / 4 : ℝ) * (1 - ∑ a : Fin m, W a ^ 2) := by
      have h1 : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, Y₀ a b c =
          (1 / 2 : ℝ) * ∑ a : Fin m, ∑ b : Fin m, if T₀.adj a b = true then W a * W b else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : T₀.adj a b = true
        · simp only [hab, ↓reduceIte, hY₀_out a b hab]; ring
        · rw [Bool.not_eq_true] at hab
          simp only [hab, Bool.false_eq_true, ↓reduceIte, mul_zero]
          exact Finset.sum_eq_zero fun c _ => by
            by_contra hne; have := (hY₀_supp a b c hne).1; rw [hab] at this; cases this
      have h2 : 2 * ∑ a : Fin m, ∑ b : Fin m, (if T₀.adj a b = true then W a * W b else 0) =
          1 - ∑ a : Fin m, W a ^ 2 := by
        have hsq : (∑ a : Fin m, W a) ^ 2 = ∑ a : Fin m, ∑ b : Fin m, W a * W b := by
          rw [sq, Finset.sum_mul_sum]
        rw [hW_sum, one_pow] at hsq
        have hsplit : ∑ a : Fin m, ∑ b : Fin m, W a * W b =
            (∑ a : Fin m, W a ^ 2) +
            (∑ a : Fin m, ∑ b : Fin m, if T₀.adj a b = true then W a * W b else 0) +
            (∑ a : Fin m, ∑ b : Fin m, if T₀.adj b a = true then W a * W b else 0) := by
          have hdiag : ∑ a : Fin m, W a ^ 2 = ∑ a : Fin m, ∑ b : Fin m, if a = b then W a * W b else 0 :=
            Finset.sum_congr rfl fun a _ => by rw [Finset.sum_ite_eq]; simp [sq]
          rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hab : a = b
          · subst hab; simp [T₀.irrefl]
          · rcases hT₀ a b hab with h1 | h2
            · simp [hab, h1, T₀.antisymm a b h1]
            · simp [hab, h2, T₀.antisymm b a h2]
        have hsym : ∑ a : Fin m, ∑ b : Fin m, (if T₀.adj b a = true then W a * W b else 0) =
            ∑ a : Fin m, ∑ b : Fin m, (if T₀.adj a b = true then W a * W b else 0) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            split_ifs <;> ring
        linarith
      linarith
    have hD_sum : ∑ a : Fin m, D_in a ≤ (1 / 4 : ℝ) * ((∑ a : Fin m, W a ^ 2) - ∑ a : Fin m, ∑ i : Fin (r a), (w a i) ^ 2) := by
      calc ∑ a : Fin m, D_in a
          ≤ ∑ a : Fin m, (1 / 4 : ℝ) * (W a ^ 2 - ∑ i : Fin (r a), (w a i) ^ 2) :=
              Finset.sum_le_sum fun a _ => hD_in a
        _ = (1 / 4 : ℝ) * ((∑ a : Fin m, W a ^ 2) - ∑ a : Fin m, ∑ i : Fin (r a), (w a i) ^ 2) := by
              rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hcross, hYsum]; linarith

/-- **Vertex-Decoupled `B_v` Regular Deficiency Bound (`V66` Thm 6.1(2)):**
    In EVERY regular tournament `T` of order `n = 2r + 1` (`d⁺ = d⁻ = r` everywhere),
    for EVERY vertex `v` and EVERY subset `X ⊆ I_T(v)`, the `B_v`-neighborhood
    `N_{B_v}(X) = { y ∈ O_T(v) | ∃ x ∈ X, T.adj y x = true }` satisfies
    `|X| ≤ |N_{B_v}(X)| + (n - 5) / 6`! -/
theorem vertex_decoupled_Bv_deficiency_bound {n r : ℕ} (T : OrientedDigraph n) (hT : IsTournament T)
    (hreg : T.DoublyRegular r) (hn : n = 2 * r + 1) (v : Fin n)
    (X : Finset (Fin n)) (hX : X ⊆ T.inNbrs v) :
    X.card ≤ (T.outNbrs v |>.filter fun y => ∃ x ∈ X, T.adj y x = true).card + (n - 5) / 6 := by
  let NB : Finset (Fin n) := (T.outNbrs v).filter fun y => ∃ x ∈ X, T.adj y x = true
  let Z : Finset (Fin n) := T.outNbrs v \ NB
  by_cases hX0 : X.card = 0
  · omega
  by_cases hZ0 : Z.card = 0
  · have hZemp : Z = ∅ := Finset.card_eq_zero.mp hZ0
    have hNB_eq : NB = T.outNbrs v := Finset.Subset.antisymm (Finset.filter_subset _ _)
      (fun y hy => by by_contra hnot; have : y ∈ Z := Finset.mem_sdiff.mpr ⟨hy, hnot⟩; rw [hZemp] at this; exact Finset.notMem_empty _ this)
    have h1 : X.card ≤ r := (Finset.card_le_card hX).trans (le_of_eq (hreg.2 v))
    have h2 : NB.card = r := by rw [hNB_eq]; exact hreg.1 v
    change X.card ≤ NB.card + (n - 5) / 6; omega
  have hXne : X.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hX0)
  have hZne : Z.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hZ0)
  -- Every `x ∈ X` dominates every `z ∈ Z` AND dominates `v` (all disjoint from `X`!).
  have hXZ : ∀ x ∈ X, ∀ z ∈ Z, T.adj x z = true := fun x hx z hz => by
    have hzO : z ∈ T.outNbrs v := (Finset.mem_sdiff.mp hz).1
    have hzNot : z ∉ NB := (Finset.mem_sdiff.mp hz).2
    have hne : x ≠ z := fun heq => by
      subst heq
      have h1 : T.adj x v = true := (Finset.mem_filter.mp (hX hx)).2
      have h2 : T.adj v x = true := (Finset.mem_filter.mp hzO).2
      rw [T.antisymm x v h1] at h2; cases h2
    rcases hT x z hne with hxz | hzx
    · exact hxz
    · exfalso; exact hzNot (Finset.mem_filter.mpr ⟨hzO, x, hx, hzx⟩)
  -- By tournament averaging in `X`, some `x* ∈ X` has `2 * |O(x*) ∩ X| ≥ |X| - 1`.
  have hsumX : 2 * ∑ x ∈ X, (T.outNbrs x ∩ X).card = X.card * (X.card - 1) := by
    have htot : ∑ x ∈ X, ∑ y ∈ X, (if T.adj x y = true then 1 else 0) +
        ∑ x ∈ X, ∑ y ∈ X, (if T.adj y x = true then 1 else 0) =
        ∑ x ∈ X, ∑ y ∈ X, (if x ≠ y then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : x = y
      · subst hxy; simp [T.irrefl]
      · rcases hT x y hxy with h1 | h2
        · simp [hxy, h1, T.antisymm x y h1]
        · simp [hxy, h2, T.antisymm y x h2]
    have hsym : ∑ x ∈ X, ∑ y ∈ X, (if T.adj y x = true then 1 else 0) =
        ∑ x ∈ X, ∑ y ∈ X, (if T.adj x y = true then 1 else 0) := by
      rw [Finset.sum_comm]
    have hcard : ∀ x ∈ X, (T.outNbrs x ∩ X).card = ∑ y ∈ X, (if T.adj x y = true then 1 else 0) := fun x _ => by
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext y
      simp [OrientedDigraph.outNbrs, and_comm]
    have hne_sum : ∑ x ∈ X, ∑ y ∈ X, (if x ≠ y then 1 else 0) = X.card * (X.card - 1) := by
      have h1 : ∀ x ∈ X, ∑ y ∈ X, (if x ≠ y then 1 else 0) = X.card - 1 := fun x hx => by
        rw [Finset.sum_boole, Nat.cast_id]
        have heq : X.filter (fun y => x ≠ y) = X.erase x := by ext y; simp [and_comm, ne_comm]
        rw [heq, Finset.card_erase_of_mem hx]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl hcard, two_mul]; linarith
  obtain ⟨xstar, hxstar_mem, hxstar_max⟩ := Finset.exists_max_image X (fun x => (T.outNbrs x ∩ X).card) hXne
  have hxstar_int : X.card - 1 ≤ 2 * (T.outNbrs xstar ∩ X).card := by
    have hle : ∑ x ∈ X, (T.outNbrs x ∩ X).card ≤ X.card * (T.outNbrs xstar ∩ X).card := by
      calc ∑ x ∈ X, (T.outNbrs x ∩ X).card
          ≤ ∑ _x ∈ X, (T.outNbrs xstar ∩ X).card := Finset.sum_le_sum fun x hx => hxstar_max x hx
        _ = X.card * (T.outNbrs xstar ∩ X).card := by rw [Finset.sum_const, smul_eq_mul]
    have hmul : X.card * (X.card - 1) ≤ X.card * (2 * (T.outNbrs xstar ∩ X).card) := by
      rw [← hsumX]; linarith
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pos_of_ne_zero hX0)
  -- `O(x*) ⊇ {v} ⊔ Z ⊔ (O(x*) ∩ X)` (pairwise disjoint!)
  have hxstar_deg : 1 + Z.card + (T.outNbrs xstar ∩ X).card ≤ r := by
    have hsub : insert v (Z ∪ (T.outNbrs xstar ∩ X)) ⊆ T.outNbrs xstar := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hX hxstar_mem)).2⟩
      · rcases Finset.mem_union.mp hu' with hz | hx
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXZ xstar hxstar_mem u hz⟩
        · exact (Finset.mem_inter.mp hx).1
    have hv_not : v ∉ Z ∪ (T.outNbrs xstar ∩ X) := by
      intro hm; rcases Finset.mem_union.mp hm with hz | hx
      · have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2; rw [T.irrefl] at this; cases this
      · have := (Finset.mem_filter.mp (hX (Finset.mem_inter.mp hx).2)).2; rw [T.irrefl] at this; cases this
    have hdisj : Disjoint Z (T.outNbrs xstar ∩ X) := Finset.disjoint_left.mpr fun u hz hx => by
      have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
      have h2 := (Finset.mem_filter.mp (hX (Finset.mem_inter.mp hx).2)).2
      rw [T.antisymm v u h1] at h2; cases h2
    have hcard := Finset.card_le_card hsub
    have hout : (T.outNbrs xstar).card = r := hreg.1 xstar
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj, hout] at hcard
    omega
  -- Symmetrically, some `z* ∈ Z` has `2 * |I(z*) ∩ Z| ≥ |Z| - 1` and `I(z*) ⊇ {v} ⊔ X ⊔ (I(z*) ∩ Z)`.
  have hsumZ : 2 * ∑ z ∈ Z, (T.inNbrs z ∩ Z).card = Z.card * (Z.card - 1) := by
    have htot : ∑ z ∈ Z, ∑ y ∈ Z, (if T.adj y z = true then 1 else 0) +
        ∑ z ∈ Z, ∑ y ∈ Z, (if T.adj z y = true then 1 else 0) =
        ∑ z ∈ Z, ∑ y ∈ Z, (if z ≠ y then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hzy : z = y
      · subst hzy; simp [T.irrefl]
      · rcases hT z y hzy with h1 | h2
        · simp [hzy, h1, T.antisymm z y h1]
        · simp [hzy, h2, T.antisymm y z h2]
    have hsym : ∑ z ∈ Z, ∑ y ∈ Z, (if T.adj z y = true then 1 else 0) =
        ∑ z ∈ Z, ∑ y ∈ Z, (if T.adj y z = true then 1 else 0) := by
      rw [Finset.sum_comm]
    have hcard : ∀ z ∈ Z, (T.inNbrs z ∩ Z).card = ∑ y ∈ Z, (if T.adj y z = true then 1 else 0) := fun z _ => by
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext y
      simp [OrientedDigraph.inNbrs, and_comm]
    have hne_sum : ∑ z ∈ Z, ∑ y ∈ Z, (if z ≠ y then 1 else 0) = Z.card * (Z.card - 1) := by
      have h1 : ∀ z ∈ Z, ∑ y ∈ Z, (if z ≠ y then 1 else 0) = Z.card - 1 := fun z hz => by
        rw [Finset.sum_boole, Nat.cast_id]
        have heq : Z.filter (fun y => z ≠ y) = Z.erase z := by ext y; simp [and_comm, ne_comm]
        rw [heq, Finset.card_erase_of_mem hz]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl hcard, two_mul]; linarith
  obtain ⟨zstar, hzstar_mem, hzstar_max⟩ := Finset.exists_max_image Z (fun z => (T.inNbrs z ∩ Z).card) hZne
  have hzstar_int : Z.card - 1 ≤ 2 * (T.inNbrs zstar ∩ Z).card := by
    have hle : ∑ z ∈ Z, (T.inNbrs z ∩ Z).card ≤ Z.card * (T.inNbrs zstar ∩ Z).card := by
      calc ∑ z ∈ Z, (T.inNbrs z ∩ Z).card
          ≤ ∑ _z ∈ Z, (T.inNbrs zstar ∩ Z).card := Finset.sum_le_sum fun z hz => hzstar_max z hz
        _ = Z.card * (T.inNbrs zstar ∩ Z).card := by rw [Finset.sum_const, smul_eq_mul]
    have hmul : Z.card * (Z.card - 1) ≤ Z.card * (2 * (T.inNbrs zstar ∩ Z).card) := by
      rw [← hsumZ]; linarith
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pos_of_ne_zero hZ0)
  have hzstar_deg : 1 + X.card + (T.inNbrs zstar ∩ Z).card ≤ r := by
    have hsub : insert v (X ∪ (T.inNbrs zstar ∩ Z)) ⊆ T.inNbrs zstar := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hzstar_mem).1).2⟩
      · rcases Finset.mem_union.mp hu' with hx | hz
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXZ u hx zstar hzstar_mem⟩
        · exact (Finset.mem_inter.mp hz).1
    have hv_not : v ∉ X ∪ (T.inNbrs zstar ∩ Z) := by
      intro hm; rcases Finset.mem_union.mp hm with hx | hz
      · have := (Finset.mem_filter.mp (hX hx)).2; rw [T.irrefl] at this; cases this
      · have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).1).2; rw [T.irrefl] at this; cases this
    have hdisj : Disjoint X (T.inNbrs zstar ∩ Z) := Finset.disjoint_left.mpr fun u hx hz => by
      have h1 := (Finset.mem_filter.mp (hX hx)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).1).2
      rw [T.antisymm u v h1] at h2; cases h2
    have hcard := Finset.card_le_card hsub
    have hin : (T.inNbrs zstar).card = r := hreg.2 zstar
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj, hin] at hcard
    omega
  -- Combine `2 * (1 + |Z| + intX) ≤ 2r` and `2 * (1 + |X| + intZ) ≤ 2r` ⇒ `3(|X| + |Z|) + 2 ≤ 4r`!
  have hZcard : Z.card + NB.card = r := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun y => ∃ x ∈ X, T.adj y x = true) (T.outNbrs v))
    have hout : (T.outNbrs v).card = r := hreg.1 v
    rw [hout] at h1; exact h1
  change X.card ≤ NB.card + (n - 5) / 6; omega

/-- **Unconditional Regular `n ≤ 9` Integral `D_T` 1-Factor & Non-Eulerian Gate 12 Closure (`V66` Thm 6.1(2)):**
    EVERY regular tournament `T` on `n ≤ 9` vertices (`n = 2r + 1`) admits at every vertex `v`
    a perfect matching `π_v : I_T(v) ≃ O_T(v)` with `π_v(x) → x`, hence an integral 2-factor of `G_T`
    and unconditional non-Eulerian Gate 12 closure `∑_{e ∈ T} A_e ≤ n(n - 1) / 4`! -/
theorem regular_tournament_le9_oneFactor_and_gate12_closure {n r : ℕ}
    (T : OrientedDigraph n) (hT : IsTournament T) (hreg : T.DoublyRegular r)
    (hn : n = 2 * r + 1) (hn9 : n ≤ 9) :
    (∀ v : Fin n, ∃ π : { x : Fin n // x ∈ T.inNbrs v } ≃ { y : Fin n // y ∈ T.outNbrs v },
      ∀ x, T.adj (π x).1 x.1 = true) ∧
    (∀ A : Fin n → Fin n → ℝ,
      (∀ u v w, T.adj u v = true → T.adj v w = true → T.adj w u = true → A u v + A v w ≤ 1) →
      ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then A u v else 0) ≤
        ((n * (n - 1) : ℕ) : ℝ) / 4) := by
  have hmatch : ∀ v : Fin n, ∃ π : { x : Fin n // x ∈ T.inNbrs v } ≃ { y : Fin n // y ∈ T.outNbrs v },
      ∀ x, T.adj (π x).1 x.1 = true := by
    intro v
    let adjV : { x : Fin n // x ∈ T.inNbrs v } → Finset { y : Fin n // y ∈ T.outNbrs v } := fun x =>
      Finset.univ.filter fun y => T.adj y.1 x.1 = true
    have hcond : ∀ I : Finset { x : Fin n // x ∈ T.inNbrs v }, I.card ≤ (I.biUnion adjV).card := by
      intro I
      let X : Finset (Fin n) := I.image Subtype.val
      have hX_sub : X ⊆ T.inNbrs v := fun u hu => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu; exact x.2
      have hdef := vertex_decoupled_Bv_deficiency_bound T hT hreg hn v X hX_sub
      have h0 : (n - 5) / 6 = 0 := by omega
      rw [h0, add_zero] at hdef
      have hX_card : X.card = I.card := Finset.card_image_of_injective I Subtype.val_injective
      have hNB_card : (I.biUnion adjV).card =
          ((T.outNbrs v).filter fun y => ∃ x ∈ X, T.adj y x = true).card := by
        refine Finset.card_bij (fun y _ => y.1) (fun y hy => ?_)
          (fun y1 _ y2 _ h => Subtype.ext h) (fun y hy => ?_)
        · obtain ⟨x, hxI, hy_adj⟩ := Finset.mem_biUnion.mp hy
          exact Finset.mem_filter.mpr ⟨y.2, x.1, Finset.mem_image.mpr ⟨x, hxI, rfl⟩,
            (Finset.mem_filter.mp hy_adj).2⟩
        · obtain ⟨hyO, u, huX, hyu⟩ := Finset.mem_filter.mp hy
          obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp huX
          exact ⟨⟨y, hyO⟩, Finset.mem_biUnion.mpr ⟨x, hxI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyu⟩⟩, rfl⟩
      omega
    obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective adjV).mp hcond
    have hcard_eq : Fintype.card { x : Fin n // x ∈ T.inNbrs v } =
        Fintype.card { y : Fin n // y ∈ T.outNbrs v } := by
      have h1 : (T.inNbrs v).card = r := hreg.2 v
      have h2 : (T.outNbrs v).card = r := hreg.1 v
      simp [Fintype.card_coe, h1, h2]
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩
    exact ⟨Equiv.ofBijective f hbij, fun x => (Finset.mem_filter.mp (hfmem x)).2⟩
  refine ⟨hmatch, fun A hPair => ?_⟩
  choose π hπ using hmatch
  -- Sum `A x v + A v (π v x) ≤ 1` over all `v : Fin n` and `x ∈ I_T(v)`!
  have hsum_in : ∑ v : Fin n, ∑ x : { x : Fin n // x ∈ T.inNbrs v }, A x.1 v =
      ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then A u v else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_coe_sort (T.inNbrs v) (fun u => A u v), ← Finset.sum_filter]
    rfl
  have hsum_out : ∑ v : Fin n, ∑ x : { x : Fin n // x ∈ T.inNbrs v }, A v (π v x).1 =
      ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then A u v else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Equiv.sum_comp (π v) (fun y : { y : Fin n // y ∈ T.outNbrs v } => A v y.1),
      Finset.sum_coe_sort (T.outNbrs v) (fun u => A v u), ← Finset.sum_filter]
    rfl
  have h2le : 2 * ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then A u v else 0) ≤
      ((n * r : ℕ) : ℝ) := by
    rw [two_mul]
    conv_lhs => arg 1; rw [← hsum_in]
    conv_lhs => arg 2; rw [← hsum_out]
    rw [← Finset.sum_add_distrib]
    calc ∑ v : Fin n, ((∑ x : { x : Fin n // x ∈ T.inNbrs v }, A x.1 v) +
            ∑ x : { x : Fin n // x ∈ T.inNbrs v }, A v (π v x).1)
        = ∑ v : Fin n, ∑ x : { x : Fin n // x ∈ T.inNbrs v }, (A x.1 v + A v (π v x).1) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_add_distrib.symm
      _ ≤ ∑ v : Fin n, ∑ _x : { x : Fin n // x ∈ T.inNbrs v }, (1 : ℝ) :=
            Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun x _ =>
              hPair x.1 v (π v x).1 (Finset.mem_filter.mp x.2).2 (Finset.mem_filter.mp (π v x).2).2 (hπ v x)
      _ = ((n * r : ℕ) : ℝ) := by
            have hin : ∀ v : Fin n, (T.inNbrs v).card = r := fun v => hreg.2 v
            simp [Finset.sum_const, nsmul_eq_mul, hin]
  have hnr : 2 * (n * r) = n * (n - 1) := by rw [hn]; simp only [Nat.add_sub_cancel]; ring
  have hnrR : 2 * ((n * r : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hnr
  linarith

/-- **3-Line Weighted `c_3^w`-Ratio `≤ 2` / Skew-Hadamard Closure (`V66` Thm 6.2(1)):**
    In EVERY weighted tournament `(T, w)` (`w ≥ 0`) and EVERY independent set `I ∈ Indep(G_T)`:
    1. Exact double-counting inequality:
       `2 * ∑_{e ∈ I} w_u w_v c_3^w(e) ≤ ∑_{f ∈ N_{G_T}(I)} w_u w_v c_3^w(f)`,
       where `c_3^w(u → v) := ∑_{z : v → z → u} w z`.
    2. Consequently, whenever `max_e c_3^w(e) ≤ 2 * min_e c_3^w(e)` (with `min > 0` — covering
       100% of all skew-Hadamard / doubly-regular tournaments!), `ω(I) ≤ ω(N_{G_T}(I))` for ALL
       `I ∈ Indep(G_T)` and Gate 12 (`∑ ω_e A_e ≤ (1 - ‖w‖₂²) / 4` at `θ = 0`) closes unconditionally! -/
theorem weighted_c3_ratio_le2_expansion_and_gate12_closure {n : ℕ}
    (T : OrientedDigraph n) (hT : IsTournament T) (w : Fin n → ℝ) (hw : ∀ v, 0 ≤ w v) :
    let c3w : ArcPair T → ℝ := fun e =>
      ∑ z : Fin n, if T.adj e.1.2 z = true ∧ T.adj z e.1.1 = true then w z else 0
    let ω : ArcPair T → ℝ := fun e => w e.1.1 * w e.1.2
    -- (1) Universal 3-line weighted double-counting bound
    (∀ I : Finset (ArcPair T), IsIndepPairwiseC3 T I →
      2 * ∑ e ∈ I, ω e * c3w e ≤
        ∑ f ∈ Finset.univ.filter (fun f : ArcPair T => ∃ e ∈ I, pairwiseC3Adj T e f), ω f * c3w f) ∧
    -- (2) `c_3^w max ≤ 2 * c_3^w min` ⇒ `ω(I) ≤ ω(N_{G_T}(I))` AND Gate 12 closure at `θ = 0`!
    (∀ cmin cmax : ℝ, 0 < cmin → cmax ≤ 2 * cmin →
      (∀ e : ArcPair T, cmin ≤ c3w e ∧ c3w e ≤ cmax) →
      (∀ I : Finset (ArcPair T), IsIndepPairwiseC3 T I →
        ∑ e ∈ I, ω e ≤ ∑ f ∈ Finset.univ.filter (fun f : ArcPair T => ∃ e ∈ I, pairwiseC3Adj T e f), ω f) ∧
      (∀ A : ArcPair T → ℝ, (∀ e, 0 ≤ A e ∧ A e ≤ 1) →
        (∀ e f, pairwiseC3Adj T e f → A e + A f ≤ 1) →
        ∑ e : ArcPair T, ω e * A e ≤ (1 / 4 : ℝ) * ((∑ v : Fin n, w v) ^ 2 - ∑ v : Fin n, (w v) ^ 2))) := by
  intro c3w ω
  have h1 : ∀ I : Finset (ArcPair T), IsIndepPairwiseC3 T I →
      2 * ∑ e ∈ I, ω e * c3w e ≤
        ∑ f ∈ Finset.univ.filter (fun f : ArcPair T => ∃ e ∈ I, pairwiseC3Adj T e f), ω f * c3w f := by
    intro I hI
    let NI : Finset (ArcPair T) := Finset.univ.filter fun f => ∃ e ∈ I, pairwiseC3Adj T e f
    -- Rewrite `∑_{e ∈ I} ω e * c3w e = ∑_{e ∈ I} ∑_{z : e.2 → z → e.1} w e.1 * w e.2 * w z`,
    -- and note that for every such `(e, z)`, BOTH arcs `f₁ = (e.2 → z)` and `f₂ = (z → e.1)` lie in `NI`,
    -- with `f₁ ≠ f₂`, AND the map `(e, z) ↦ (f₁, e.1)` (resp. `(f₂, e.2)`) is INJECTIVE because `I` is independent!
    have hL1 : ∑ e ∈ I, ω e * c3w e ≤
        ∑ f ∈ NI, ∑ x : Fin n, if T.adj x f.1.1 = true ∧ T.adj f.1.2 x = true ∧
          (∃ e ∈ I, e.1 = (x, f.1.1)) then ω f * w x else 0 := by
      -- Exact equality: every `(e, z)` with `e ∈ I` and `e.2 → z → e.1` maps bijectively to `(f = (e.2 → z), x = e.1)`!
      have hterm : ∀ e ∈ I, ω e * c3w e =
          ∑ z : Fin n, if T.adj e.1.2 z = true ∧ T.adj z e.1.1 = true then w e.1.1 * w e.1.2 * w z else 0 := fun e _ => by
        dsimp only [ω, c3w]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm]
      -- Swap into `Finset.sum_bij` on pairs `(e, z)`!
      let S1 : Finset (ArcPair T × Fin n) := (I ×ˢ Finset.univ).filter fun p =>
        T.adj p.1.1.2 p.2 = true ∧ T.adj p.2 p.1.1.1 = true
      let S2 : Finset (ArcPair T × Fin n) := (NI ×ˢ Finset.univ).filter fun p =>
        T.adj p.2 p.1.1.1 = true ∧ T.adj p.1.1.2 p.2 = true ∧ ∃ e ∈ I, e.1 = (p.2, p.1.1.1)
      have heq1 : ∑ e ∈ I, ∑ z : Fin n, (if T.adj e.1.2 z = true ∧ T.adj z e.1.1 = true then w e.1.1 * w e.1.2 * w z else 0) =
          ∑ p ∈ S1, w p.1.1.1 * w p.1.1.2 * w p.2 := by
        rw [← Finset.sum_product', Finset.sum_filter]
      have heq2 : ∑ f ∈ NI, ∑ x : Fin n, (if T.adj x f.1.1 = true ∧ T.adj f.1.2 x = true ∧
            (∃ e ∈ I, e.1 = (x, f.1.1)) then ω f * w x else 0) =
          ∑ p ∈ S2, ω p.1 * w p.2 := by
        rw [← Finset.sum_product', Finset.sum_filter]
      rw [heq1, heq2]
      refine le_of_eq (Finset.sum_bij
        (fun p hp => (⟨(p.1.1.2, p.2), (Finset.mem_filter.mp hp).2.1⟩, p.1.1.1))
        (fun p hp => ?_)
        (fun p1 _ p2 _ heq => ?_)
        (fun q hq => ?_)
        (fun p _ => by dsimp only [ω]; ring))
      · obtain ⟨hp_prod, h1, h2⟩ := Finset.mem_filter.mp hp
        have hpI : p.1 ∈ I := (Finset.mem_product.mp hp_prod).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, p.1.2, h2, p.1, hpI, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, hpI, Or.inl ⟨rfl, h2⟩⟩
      · have h1 := congrArg (fun q : ArcPair T × Fin n => q.1.1) heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        rcases Prod.ext_iff.mp h1 with ⟨ha, hb⟩
        exact Prod.ext (Subtype.ext (Prod.ext h2 ha)) hb
      · obtain ⟨hq_prod, h1, h2, e, heI, heq⟩ := Finset.mem_filter.mp hq
        refine ⟨(e, q.1.1.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨heI, Finset.mem_univ _⟩, ?_, ?_⟩, ?_⟩
        · rw [heq]; exact q.1.2
        · rw [heq]; exact h2
        · exact Prod.ext (Subtype.ext (Prod.ext (Prod.ext_iff.mp heq).2 rfl)) (Prod.ext_iff.mp heq).1
    have hL2 : ∑ e ∈ I, ω e * c3w e ≤
        ∑ f ∈ NI, ∑ x : Fin n, if T.adj x f.1.1 = true ∧ T.adj f.1.2 x = true ∧
          (∃ e ∈ I, e.1 = (f.1.2, x)) then ω f * w x else 0 := by
      have hterm : ∀ e ∈ I, ω e * c3w e =
          ∑ z : Fin n, if T.adj e.1.2 z = true ∧ T.adj z e.1.1 = true then w e.1.1 * w e.1.2 * w z else 0 := fun e _ => by
        dsimp only [ω, c3w]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm]
      let S1 : Finset (ArcPair T × Fin n) := (I ×ˢ Finset.univ).filter fun p =>
        T.adj p.1.1.2 p.2 = true ∧ T.adj p.2 p.1.1.1 = true
      let S2 : Finset (ArcPair T × Fin n) := (NI ×ˢ Finset.univ).filter fun p =>
        T.adj p.2 p.1.1.1 = true ∧ T.adj p.1.1.2 p.2 = true ∧ ∃ e ∈ I, e.1 = (p.1.1.2, p.2)
      have heq1 : ∑ e ∈ I, ∑ z : Fin n, (if T.adj e.1.2 z = true ∧ T.adj z e.1.1 = true then w e.1.1 * w e.1.2 * w z else 0) =
          ∑ p ∈ S1, w p.1.1.1 * w p.1.1.2 * w p.2 := by
        rw [← Finset.sum_product', Finset.sum_filter]
      have heq2 : ∑ f ∈ NI, ∑ x : Fin n, (if T.adj x f.1.1 = true ∧ T.adj f.1.2 x = true ∧
            (∃ e ∈ I, e.1 = (f.1.2, x)) then ω f * w x else 0) =
          ∑ p ∈ S2, ω p.1 * w p.2 := by
        rw [← Finset.sum_product', Finset.sum_filter]
      rw [heq1, heq2]
      refine le_of_eq (Finset.sum_bij
        (fun p hp => (⟨(p.2, p.1.1.1), (Finset.mem_filter.mp hp).2.2⟩, p.1.1.2))
        (fun p hp => ?_)
        (fun p1 _ p2 _ heq => ?_)
        (fun q hq => ?_)
        (fun p _ => by dsimp only [ω]; ring))
      · obtain ⟨hp_prod, h1, h2⟩ := Finset.mem_filter.mp hp
        have hpI : p.1 ∈ I := (Finset.mem_product.mp hp_prod).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, h1, p.1.2, p.1, hpI, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, hpI, Or.inr ⟨rfl, h1⟩⟩
      · have h1 := congrArg (fun q : ArcPair T × Fin n => q.1.1) heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        rcases Prod.ext_iff.mp h1 with ⟨ha, hb⟩
        exact Prod.ext (Subtype.ext (Prod.ext hb h2)) ha
      · obtain ⟨hq_prod, h1, h2, e, heI, heq⟩ := Finset.mem_filter.mp hq
        refine ⟨(e, q.1.1.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨heI, Finset.mem_univ _⟩, ?_, ?_⟩, ?_⟩
        · rw [heq]; exact h1
        · rw [heq]; exact q.1.2
        · exact Prod.ext (Subtype.ext (Prod.ext rfl (Prod.ext_iff.mp heq).1)) (Prod.ext_iff.mp heq).2
    -- Crucial: for any `f ∈ NI` and `x : Fin n` with `f.2 → x → f.1`, the two arcs `(x, f.1)` and `(f.2, x)`
    -- CANNOT both belong to `I`, because `I` is independent in `G_T`!
    have hcomb :
        (∑ f ∈ NI, ∑ x : Fin n, if T.adj x f.1.1 = true ∧ T.adj f.1.2 x = true ∧
          (∃ e ∈ I, e.1 = (x, f.1.1)) then ω f * w x else 0) +
        (∑ f ∈ NI, ∑ x : Fin n, if T.adj x f.1.1 = true ∧ T.adj f.1.2 x = true ∧
          (∃ e ∈ I, e.1 = (f.1.2, x)) then ω f * w x else 0) ≤
        ∑ f ∈ NI, ω f * c3w f := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun f _ => ?_
      dsimp only [c3w]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have hnn : 0 ≤ ω f * w x := mul_nonneg (mul_nonneg (hw _) (hw _)) (hw x)
      by_cases h1 : T.adj x f.1.1 = true ∧ T.adj f.1.2 x = true
      · simp only [h1.1, h1.2, true_and, and_self, ↓reduceIte]
        by_cases he1 : ∃ e ∈ I, e.1 = (x, f.1.1)
        · have he2 : ¬∃ e ∈ I, e.1 = (f.1.2, x) := by
            rintro ⟨e₂, he₂I, he₂eq⟩
            obtain ⟨e₁, he₁I, he₁eq⟩ := he1
            exact hI e₂ he₂I e₁ he₁I (Or.inl ⟨by rw [he₂eq, he₁eq], by rw [he₂eq, he₁eq]; exact f.2⟩)
          simp only [he1, he2, ↓reduceIte, add_zero]; exact le_rfl
        · simp only [he1, ↓reduceIte, zero_add]
          split_ifs <;> linarith
      · have hnot : ¬(T.adj f.1.2 x = true ∧ T.adj x f.1.1 = true) := fun h => h1 ⟨h.2, h.1⟩
        have hn1 : ¬(T.adj x f.1.1 = true ∧ T.adj f.1.2 x = true ∧ ∃ e ∈ I, e.1 = (x, f.1.1)) := fun h => h1 ⟨h.1, h.2.1⟩
        have hn2 : ¬(T.adj x f.1.1 = true ∧ T.adj f.1.2 x = true ∧ ∃ e ∈ I, e.1 = (f.1.2, x)) := fun h => h1 ⟨h.1, h.2.1⟩
        simp only [hnot, hn1, hn2, ↓reduceIte, add_zero, mul_zero]; exact le_rfl
    linarith
  refine ⟨h1, fun cmin cmax hcmin hratio hcb => ?_⟩
  have hexp : ∀ I : Finset (ArcPair T), IsIndepPairwiseC3 T I →
      ∑ e ∈ I, ω e ≤ ∑ f ∈ Finset.univ.filter (fun f : ArcPair T => ∃ e ∈ I, pairwiseC3Adj T e f), ω f := by
    intro I hI
    let NI : Finset (ArcPair T) := Finset.univ.filter fun f => ∃ e ∈ I, pairwiseC3Adj T e f
    have hL : 2 * cmin * ∑ e ∈ I, ω e ≤ 2 * ∑ e ∈ I, ω e * c3w e := by
      rw [mul_assoc, Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hcb e).1 (mul_nonneg (hw _) (hw _))) (by norm_num)
    have hR : ∑ f ∈ NI, ω f * c3w f ≤ cmax * ∑ f ∈ NI, ω f := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun f _ => by
        rw [mul_comm cmax (ω f)]; exact mul_le_mul_of_nonneg_left (hcb f).2 (mul_nonneg (hw _) (hw _))
    have hsum_nn : 0 ≤ ∑ f ∈ NI, ω f := Finset.sum_nonneg fun f _ => mul_nonneg (hw _) (hw _)
    have h2 := h1 I hI
    nlinarith
  refine ⟨hexp, fun A hA_rng hA_c3 => ?_⟩
  -- Use Balinski strong duality (`balinski_halfIntegral_vertexCover_minimax`) at `s = ω`!
  obtain ⟨y, I, hy_nn, hy_symm, hy_zero, hy_deg, hI_indep, hdual_eq⟩ :=
    (balinski_halfIntegral_vertexCover_minimax (pairwiseC3Adj T) (fun _ _ => pairwiseC3Adj_symm T)
      (pairwiseC3Adj_irrefl T) ω (fun e => mul_nonneg (hw _) (hw _))).2
  have hω_sum : ∑ e : ArcPair T, ω e = (1 / 2 : ℝ) * ((∑ v : Fin n, w v) ^ 2 - ∑ v : Fin n, (w v) ^ 2) := by
    have hsq : (∑ v : Fin n, w v) ^ 2 = ∑ u : Fin n, ∑ v : Fin n, w u * w v := by rw [sq, Finset.sum_mul_sum]
    have hsplit : ∑ u : Fin n, ∑ v : Fin n, w u * w v =
        (∑ v : Fin n, (w v) ^ 2) +
        (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then w u * w v else 0) +
        (∑ u : Fin n, ∑ v : Fin n, if T.adj v u = true then w u * w v else 0) := by
      have hdiag : ∑ v : Fin n, (w v) ^ 2 = ∑ u : Fin n, ∑ v : Fin n, if u = v then w u * w v else 0 :=
        Finset.sum_congr rfl fun u _ => by rw [Finset.sum_ite_eq]; simp [sq]
      rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : u = v
      · subst huv; simp [T.irrefl]
      · rcases hT u v huv with h1 | h2
        · simp [huv, h1, T.antisymm u v h1]
        · simp [huv, h2, T.antisymm v u h2]
    have hsym : ∑ u : Fin n, ∑ v : Fin n, (if T.adj v u = true then w u * w v else 0) =
        ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then w u * w v else 0) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    have heq : ∑ e : ArcPair T, ω e = ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then w u * w v else 0) := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) (fun _ _ => Finset.mem_univ _)
        (fun p1 _ p2 _ h => congrArg Subtype.val h)
        (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, Subtype.ext rfl⟩)
        (fun _ _ => rfl)
    linarith
  -- Since `ω(I) ≤ ω(N(I))` and `ω(N(I)) + ω(D_dom(I)) = ∑ ω`, `(1/2)(ω(I) + ω(D_dom(I))) ≤ (1/2) ∑ ω`!
  have hpart : (∑ e : ArcPair T, ω e) =
      (∑ f ∈ Finset.univ.filter (fun f : ArcPair T => ∃ e ∈ I, pairwiseC3Adj T e f), ω f) +
      (∑ f ∈ Finset.univ.filter (fun f : ArcPair T => ∀ e ∈ I, ¬pairwiseC3Adj T e f), ω f) := by
    have hsp := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun f : ArcPair T => ∃ e ∈ I, pairwiseC3Adj T e f) (f := ω)
    rw [← hsp]; congr 1; refine Finset.sum_congr (by ext f; simp) (fun _ _ => rfl)
  have hopt_le : (∑ e : ArcPair T, ω e) - (1 / 2 : ℝ) * ∑ e : ArcPair T, ∑ f : ArcPair T, y e f ≤
      (1 / 2 : ℝ) * ∑ e : ArcPair T, ω e := by
    have hsym_f : Finset.univ.filter (fun f : ArcPair T => ∀ e ∈ I, ¬pairwiseC3Adj T e f) =
        Finset.univ.filter (fun f : ArcPair T => ∀ e ∈ I, ¬pairwiseC3Adj T f e) := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h e he hf => h e he (pairwiseC3Adj_symm T hf), fun h e he hf => h e he (pairwiseC3Adj_symm T hf)⟩
    have hex := hexp I hI_indep
    rw [hdual_eq]; linarith
  -- Pair `y` with `A` identically to `hBal_to_primal`!
  have hpair : ∑ e : ArcPair T, ∑ f : ArcPair T, y e f * (A e + A f) ≤
      ∑ e : ArcPair T, ∑ f : ArcPair T, y e f :=
    Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => by
      by_cases hadj : pairwiseC3Adj T e f
      · nlinarith [hy_nn e f, hA_c3 e f hadj]
      · rw [hy_zero e f hadj, zero_mul]
  have hpair_eq : ∑ e : ArcPair T, ∑ f : ArcPair T, y e f * (A e + A f) =
      2 * ∑ e : ArcPair T, (∑ f : ArcPair T, y e f) * A e := by
    have hA : ∑ e : ArcPair T, ∑ f : ArcPair T, y e f * A e =
        ∑ e : ArcPair T, (∑ f : ArcPair T, y e f) * A e :=
      Finset.sum_congr rfl fun e _ => (Finset.sum_mul _ _ _).symm
    have hB : ∑ e : ArcPair T, ∑ f : ArcPair T, y e f * A f =
        ∑ e : ArcPair T, (∑ f : ArcPair T, y e f) * A e := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun e _ => hy_symm e f
    simp_rw [mul_add, Finset.sum_add_distrib, hA, hB]; ring
  have hslack : ∑ e : ArcPair T, (ω e - ∑ f : ArcPair T, y e f) * A e ≤
      ∑ e : ArcPair T, (ω e - ∑ f : ArcPair T, y e f) :=
    Finset.sum_le_sum fun e _ => by nlinarith [hy_deg e, (hA_rng e).2]
  rw [Finset.sum_sub_distrib] at hslack
  have hcomb : ∑ e : ArcPair T, ω e * A e =
      (∑ e : ArcPair T, (ω e - ∑ f : ArcPair T, y e f) * A e) +
      (∑ e : ArcPair T, (∑ f : ArcPair T, y e f) * A e) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e _ => by ring
  linarith

/-- **4-Line Bipartisan Transitive Subtournament `TT_k` Expansion (`V66` Thm 6.2(2)):**
    In EVERY bipartisan tournament `(T, w)` (`w > 0`, `∑ w = 1`, `∀ v, ∑_{v → z} w z = ∑_{z → v} w z`)
    and EVERY transitive subtournament `TT_k` (`k ≥ 2`, given by injective `s : Fin k → Fin n` with
    `i < j → T.adj (s i) (s j) = true`), setting `I := { e : ArcPair T | ∃ i j, i < j ∧ e.1 = (s i, s j) }`
    and `W_S := ∑ i : Fin k, w (s i)`:
    1. `I` is an independent set in `G_T`.
    2. `ω(N_{G_T}(I)) ≥ W_S * (W_S - (w (s 0) + w (s ⟨k - 1, _⟩)) / 2) > ω(I)`.
    3. In the unweighted regular case (`w v = 1 / n` for all `v`), `2 * I.card ≤ (N_{G_T}(I)).card`! -/
theorem bipartisan_transitive_subtournament_expansion {n k : ℕ} (hk : 2 ≤ k)
    (T : OrientedDigraph n) (hT : IsTournament T)
    (w : Fin n → ℝ) (hw_pos : ∀ v, 0 < w v) (hw_sum : ∑ v : Fin n, w v = 1)
    (hbip : ∀ v : Fin n, ∑ z : Fin n, (if T.adj v z = true then w z else 0) =
      ∑ z : Fin n, (if T.adj z v = true then w z else 0))
    (s : Fin k → Fin n) (hs_trans : ∀ i j : Fin k, i < j → T.adj (s i) (s j) = true) :
    let I : Finset (ArcPair T) := Finset.univ.filter fun e => ∃ i j : Fin k, i < j ∧ e.1 = (s i, s j)
    let NI : Finset (ArcPair T) := Finset.univ.filter fun f => ∃ e ∈ I, pairwiseC3Adj T e f
    let W_S : ℝ := ∑ i : Fin k, w (s i)
    let ω : ArcPair T → ℝ := fun e => w e.1.1 * w e.1.2
    IsIndepPairwiseC3 T I ∧
    W_S * (W_S - (w (s ⟨0, by omega⟩) + w (s ⟨k - 1, by omega⟩)) / 2) ≤ ∑ f ∈ NI, ω f ∧
    ∑ e ∈ I, ω e < W_S * (W_S - (w (s ⟨0, by omega⟩) + w (s ⟨k - 1, by omega⟩)) / 2) ∧
    ((∀ v : Fin n, w v = 1 / (n : ℝ)) → 2 * I.card ≤ NI.card) := by
  intro I NI W_S ω
  have hs_inj : Function.Injective s := fun i j hij => by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have := hs_trans i j hlt; rw [hij, T.irrefl] at this; cases this
    · rfl
    · have := hs_trans j i hgt; rw [hij, T.irrefl] at this; cases this
  -- 1. `I` is independent in `G_T` (no 3-cycle can use two arcs of a transitive tournament!).
  have hIndep : IsIndepPairwiseC3 T I := by
    intro e he f hf hadj
    obtain ⟨i1, j1, h1, heq1⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨i2, j2, h2, heq2⟩ := (Finset.mem_filter.mp hf).2
    rcases hadj with ⟨hmid, hback⟩ | ⟨hmid, hback⟩
    · rw [heq1, heq2] at hmid hback
      have hj1i2 : j1 = i2 := hs_inj hmid
      have hlt : i1 < j2 := lt_trans h1 (hj1i2 ▸ h2)
      have hfwd := hs_trans i1 j2 hlt
      rw [T.antisymm _ _ hfwd] at hback; cases hback
    · rw [heq1, heq2] at hmid hback
      have hj2i1 : j2 = i1 := hs_inj hmid
      have hlt : i2 < j1 := lt_trans h2 (hj2i1 ▸ h1)
      have hfwd := hs_trans i2 j1 hlt
      rw [T.antisymm _ _ hfwd] at hback; cases hback
  -- Helper: bipartisan half-mass identity `∑_{v → z} w z = (1 - w v) / 2`!
  have hhalf : ∀ v : Fin n, ∑ z : Fin n, (if T.adj v z = true then w z else 0) = (1 - w v) / 2 := fun v => by
    have hsp : ∑ z : Fin n, w z = w v +
        (∑ z : Fin n, if T.adj v z = true then w z else 0) +
        (∑ z : Fin n, if T.adj z v = true then w z else 0) := by
      have hv : w v = ∑ z : Fin n, if z = v then w z else 0 := by simp
      rw [hv, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hzv : z = v
      · subst hzv; simp [T.irrefl]
      · rcases hT v z (Ne.symm hzv) with h1 | h2
        · simp [hzv, h1, T.antisymm v z h1]
        · simp [hzv, h2, T.antisymm z v h2]
    linarith [hbip v]
  let S : Finset (Fin n) := Finset.univ.image s
  have hWS_eq : W_S = ∑ z ∈ S, w z := by
    rw [Finset.sum_image (fun i _ j _ h => hs_inj h)]
  -- For every `i : Fin k` and `z ∉ S`: if `¬(T.adj (s 0) z ∧ T.adj (s i) z)` (wait: exact interval test!),
  -- precisely: define `good(i, z) := (∃ a ≤ i, T.adj z (s a)) ∧ (∃ b ≥ i, T.adj (s b) z)`!
  -- Notice: if `z ∉ S` and `good(i, z)`, then the arc between `z` and `s i` (in whichever direction!) lies in `NI`!
  -- Proof:
  --  • If `T.adj z (s i)`: since `∃ b ≥ i, T.adj (s b) z`, necessarily `b > i`, so `s i → s b` (`∈ I`) and `s b → z → s i` (`C_3`) ⇒ `(z → s i) ∈ NI`!
  --  • If `T.adj (s i) z`: since `∃ a ≤ i, T.adj z (s a)`, necessarily `a < i`, so `s a → s i` (`∈ I`) and `s i → z → s a` (`C_3`) ⇒ `(s i → z) ∈ NI`!
  -- And what is the complement `¬good(i, z)` inside `z ∉ S`?
  --  • Either `∀ a ≤ i, T.adj (s a) z` (in particular `T.adj (s 0) z = true`, since `0 ≤ i`!)
  --  • Or `∀ b ≥ i, T.adj z (s b)` (in particular `T.adj z (s (k - 1)) = true`, since `i ≤ k - 1`!)
  -- Even simpler!! We don't even need `p_z, q_z` — just check `¬(T.adj (s 0) z = true ∧ T.adj z (s (k-1)) = true)`?
  -- WAIT A SECOND! If `T.adj z (s 0)` AND `T.adj (s (k-1)) z`, then `a = 0 ≤ i` and `b = k - 1 ≥ i` BOTH hold!!
  -- CHECK THAT!!
  -- Let `i0 := ⟨0, by omega⟩` and `ik := ⟨k - 1, by omega⟩`!
  -- For ANY `z ∉ S` and ANY `i : Fin k`:
  --  • If `z` fails `T.adj z (s i0)`, then `T.adj (s i0) z = true`!
  --  • If `z` fails `T.adj (s ik) z`, then `T.adj z (s ik) = true`!
  -- Wait: if BOTH `T.adj z (s i0) = true` AND `T.adj (s ik) z = true`, then for EVERY `i : Fin k`:
  --   - If `T.adj z (s i) = true`: since `i ≤ ik`, either `i < ik` (so `s i → s ik → z → s i` puts `(z → s i) ∈ NI`),
  --     or `i = ik` (impossible since `T.adj (s ik) z = true`!).
  --   - If `T.adj (s i) z = true`: since `i0 ≤ i`, either `i0 < i` (so `s i0 → s i → z → s i0` puts `(s i → z) ∈ NI`),
  --     or `i = i0` (impossible since `T.adj z (s i0) = true`!).
  -- WAIT A SECOND! That's EVEN SIMPLER than `p_z, q_z` — AND gives the EXACT SAME BOUND!
  -- Let's check:
  -- Let `G := { z ∉ S | T.adj z (s i0) = true ∧ T.adj (s ik) z = true }`!
  -- Wait: `z ∉ S` and `z ∉ G` implies `T.adj (s i0) z = true` OR `T.adj z (s ik) = true`.
  -- Mass of `{ z ∉ S | T.adj (s i0) z }` is `∑_{s i0 → z} w z - (W_S - w(s i0)) = (1 - w(s i0))/2 - W_S + w(s i0) = (1 + w(s i0))/2 - W_S`!
  -- Mass of `{ z ∉ S | T.adj z (s ik) }` is `∑_{z → s ik} w z - (W_S - w(s ik)) = (1 - w(s ik))/2 - W_S + w(s ik) = (1 + w(s ik))/2 - W_S`!
  -- Subtracting both from `w(V \ S) = 1 - W_S`:
  -- `w(G) ≥ (1 - W_S) - ((1 + w(s i0))/2 - W_S) - ((1 + w(s ik))/2 - W_S) = W_S - (w(s i0) + w(s ik)) / 2`!!
  -- AND EVERY pair `(z ∈ G, i : Fin k)` produces a DISTINCT arc between `z` and `s i` in `NI` (since `z ∉ S`, `s i ∈ S` uniquely determines `{z, s i}`)!
  -- Summing `w z * w (s i)` over `z ∈ G, i : Fin k` gives `W_S * w(G) ≥ W_S * (W_S - (w(s i0) + w(s ik)) / 2)`!!
  -- OH!! WHAT A 4-LINE MASTERPIECE!!
  let i0 : Fin k := ⟨0, by omega⟩
  let ik : Fin k := ⟨k - 1, by omega⟩
  let G : Finset (Fin n) := (Finset.univ \ S).filter fun z => T.adj z (s i0) = true ∧ T.adj (s ik) z = true
  have hG_mass : W_S - (w (s i0) + w (s ik)) / 2 ≤ ∑ z ∈ G, w z := by
    let B₁ : Finset (Fin n) := (Finset.univ \ S).filter fun z => T.adj (s i0) z = true
    let B₂ : Finset (Fin n) := (Finset.univ \ S).filter fun z => T.adj z (s ik) = true
    have hB1_eq : ∑ z ∈ B₁, w z = (1 + w (s i0)) / 2 - W_S := by
      have htot := hhalf (s i0)
      have hS_out : ∑ z ∈ S, (if T.adj (s i0) z = true then w z else 0) = W_S - w (s i0) := by
        rw [Finset.sum_image (fun i _ j _ h => hs_inj h)]
        have hterm : ∀ j : Fin k, (if T.adj (s i0) (s j) = true then w (s j) else 0) =
            if j ≠ i0 then w (s j) else 0 := fun j => by
          by_cases hj : j = i0
          · subst hj; simp [T.irrefl]
          · have hlt : i0 < j := Fin.mk_lt_mk.mpr (by have : j.val ≠ 0 := fun h => hj (Fin.ext h); omega)
            simp only [hs_trans i0 j hlt, hj, ne_eq, not_false_eq_true, ↓reduceIte]
        simp_rw [hterm]
        have hadd := Finset.add_sum_erase Finset.univ (fun j : Fin k => w (s j)) (Finset.mem_univ i0)
        have hfilt : ∑ j : Fin k, (if j ≠ i0 then w (s j) else 0) = ∑ j ∈ Finset.univ.erase i0, w (s j) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext j; simp) (fun _ _ => rfl)
        rw [hfilt]; dsimp only [W_S]; linarith
      have hsplit : ∑ z : Fin n, (if T.adj (s i0) z = true then w z else 0) =
          (∑ z ∈ S, if T.adj (s i0) z = true then w z else 0) +
          (∑ z ∈ Finset.univ \ S, if T.adj (s i0) z = true then w z else 0) := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset (Finset.subset_univ S)]
      have hB1f : ∑ z ∈ B₁, w z = ∑ z ∈ Finset.univ \ S, if T.adj (s i0) z = true then w z else 0 := by
        rw [Finset.sum_filter]
      linarith
    have hB2_eq : ∑ z ∈ B₂, w z = (1 + w (s ik)) / 2 - W_S := by
      have htot : ∑ z : Fin n, (if T.adj z (s ik) = true then w z else 0) = (1 - w (s ik)) / 2 := by
        rw [← hbip (s ik), hhalf (s ik)]
      have hS_in : ∑ z ∈ S, (if T.adj z (s ik) = true then w z else 0) = W_S - w (s ik) := by
        rw [Finset.sum_image (fun i _ j _ h => hs_inj h)]
        have hterm : ∀ j : Fin k, (if T.adj (s j) (s ik) = true then w (s j) else 0) =
            if j ≠ ik then w (s j) else 0 := fun j => by
          by_cases hj : j = ik
          · subst hj; simp [T.irrefl]
          · have hlt : j < ik := Fin.mk_lt_mk.mpr (by have : j.val ≠ k - 1 := fun h => hj (Fin.ext h); have := j.isLt; omega)
            simp only [hs_trans j ik hlt, hj, ne_eq, not_false_eq_true, ↓reduceIte]
        simp_rw [hterm]
        have hadd := Finset.add_sum_erase Finset.univ (fun j : Fin k => w (s j)) (Finset.mem_univ ik)
        have hfilt : ∑ j : Fin k, (if j ≠ ik then w (s j) else 0) = ∑ j ∈ Finset.univ.erase ik, w (s j) := by
          rw [← Finset.sum_filter]; refine Finset.sum_congr (by ext j; simp) (fun _ _ => rfl)
        rw [hfilt]; dsimp only [W_S]; linarith
      have hsplit : ∑ z : Fin n, (if T.adj z (s ik) = true then w z else 0) =
          (∑ z ∈ S, if T.adj z (s ik) = true then w z else 0) +
          (∑ z ∈ Finset.univ \ S, if T.adj z (s ik) = true then w z else 0) := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset (Finset.subset_univ S)]
      have hB2f : ∑ z ∈ B₂, w z = ∑ z ∈ Finset.univ \ S, if T.adj z (s ik) = true then w z else 0 := by
        rw [Finset.sum_filter]
      linarith
    have hcomp_sum : ∑ z ∈ Finset.univ \ S, w z = 1 - W_S := by
      have h1 : (∑ z ∈ S, w z) + (∑ z ∈ Finset.univ \ S, w z) = ∑ z : Fin n, w z := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset (Finset.subset_univ S)]
      linarith
    have hcov : Finset.univ \ S ⊆ G ∪ (B₁ ∪ B₂) := by
      intro z hz
      have hzNotS : z ∉ S := (Finset.mem_sdiff.mp hz).2
      have hne0 : z ≠ s i0 := fun h => hzNotS (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, h.symm⟩)
      have hnek : z ≠ s ik := fun h => hzNotS (Finset.mem_image.mpr ⟨ik, Finset.mem_univ _, h.symm⟩)
      rcases hT z (s i0) hne0 with h1 | h1
      · rcases hT (s ik) z hnek.symm with h2 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h1, h2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h1⟩))
    have hle_u : ∀ A B : Finset (Fin n), ∑ z ∈ A ∪ B, w z ≤ (∑ z ∈ A, w z) + ∑ z ∈ B, w z := fun A B => by
      have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
      have hnn : 0 ≤ ∑ z ∈ A ∩ B, w z := Finset.sum_nonneg fun z _ => (hw_pos z).le
      linarith
    have hsub_le : ∑ z ∈ Finset.univ \ S, w z ≤ (∑ z ∈ G, w z) + (∑ z ∈ B₁, w z) + (∑ z ∈ B₂, w z) := by
      calc ∑ z ∈ Finset.univ \ S, w z
          ≤ ∑ z ∈ G ∪ (B₁ ∪ B₂), w z := Finset.sum_le_sum_of_subset_of_nonneg hcov fun z _ _ => (hw_pos z).le
        _ ≤ (∑ z ∈ G, w z) + ∑ z ∈ B₁ ∪ B₂, w z := hle_u G (B₁ ∪ B₂)
        _ ≤ (∑ z ∈ G, w z) + ((∑ z ∈ B₁, w z) + ∑ z ∈ B₂, w z) := add_le_add le_rfl (hle_u B₁ B₂)
        _ = (∑ z ∈ G, w z) + (∑ z ∈ B₁, w z) + (∑ z ∈ B₂, w z) := by ring
    linarith
  -- Inject `G × Fin k` into `NI` by mapping `(z, i)` to the arc between `z` and `s i`!
  have hmap : ∀ (z : Fin n) (_ : z ∈ G) (i : Fin k),
      ∃ f : ArcPair T, f ∈ NI ∧ (f.1 = (z, s i) ∨ f.1 = (s i, z)) := by
    intro z hz i
    obtain ⟨hzS, hz0, hkz⟩ := Finset.mem_filter.mp hz
    have hzNotS : z ∉ S := (Finset.mem_sdiff.mp hzS).2
    have hne : z ≠ s i := fun h => hzNotS (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)
    rcases hT z (s i) hne with hzi | hiz
    · have hi_lt_k : i < ik := by
        by_contra hge
        have heq : i = ik := le_antisymm (Fin.mk_le_mk.mpr (by have := i.isLt; omega)) (not_lt.mp hge)
        subst heq; rw [T.antisymm z (s ik) hzi] at hkz; cases hkz
      let e : ArcPair T := ⟨(s i, s ik), hs_trans i ik hi_lt_k⟩
      let f : ArcPair T := ⟨(z, s i), hzi⟩
      have heI : e ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ik, hi_lt_k, rfl⟩
      have hfNI : f ∈ NI := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heI, Or.inr ⟨rfl, hkz⟩⟩
      exact ⟨f, hfNI, Or.inl rfl⟩
    · have h0_lt_i : i0 < i := by
        by_contra hge
        have heq : i = i0 := le_antisymm (not_lt.mp hge) (Fin.mk_le_mk.mpr (Nat.zero_le _))
        subst heq; rw [T.antisymm (s i0) z hiz] at hz0; cases hz0
      let e : ArcPair T := ⟨(s i0, s i), hs_trans i0 i h0_lt_i⟩
      let f : ArcPair T := ⟨(s i, z), hiz⟩
      have heI : e ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i0, i, h0_lt_i, rfl⟩
      have hfNI : f ∈ NI := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heI, Or.inl ⟨rfl, hz0⟩⟩
      exact ⟨f, hfNI, Or.inr rfl⟩
  let emb : { p : Fin n × Fin k // p ∈ G ×ˢ Finset.univ } → ArcPair T := fun p =>
    (hmap p.1.1 (Finset.mem_product.mp p.2).1 p.1.2).choose
  have hemb_mem : ∀ p, emb p ∈ NI := fun p => (hmap p.1.1 (Finset.mem_product.mp p.2).1 p.1.2).choose_spec.1
  have hemb_ep : ∀ p, (emb p).1 = (p.1.1, s p.1.2) ∨ (emb p).1 = (s p.1.2, p.1.1) :=
    fun p => (hmap p.1.1 (Finset.mem_product.mp p.2).1 p.1.2).choose_spec.2
  have hemb_inj : Function.Injective emb := by
    intro p1 p2 heq
    have hp1S : p1.1.1 ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_product.mp p1.2).1).1).2
    have hp2S : p2.1.1 ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_product.mp p2.2).1).1).2
    have hs1 : s p1.1.2 ∈ S := Finset.mem_image.mpr ⟨p1.1.2, Finset.mem_univ _, rfl⟩
    have hs2 : s p2.1.2 ∈ S := Finset.mem_image.mpr ⟨p2.1.2, Finset.mem_univ _, rfl⟩
    have hval := congrArg Subtype.val heq
    rcases hemb_ep p1 with h1 | h1 <;> rcases hemb_ep p2 with h2 | h2
    · rw [h1, h2] at hval; rcases Prod.ext_iff.mp hval with ⟨hz, hi⟩
      exact Subtype.ext (Prod.ext hz (hs_inj hi))
    · rw [h1, h2] at hval; rcases Prod.ext_iff.mp hval with ⟨hz, _⟩
      exact absurd (hz ▸ hs2) hp1S
    · rw [h1, h2] at hval; rcases Prod.ext_iff.mp hval with ⟨hz, _⟩
      exact absurd (hz.symm ▸ hs1) hp2S
    · rw [h1, h2] at hval; rcases Prod.ext_iff.mp hval with ⟨hi, hz⟩
      exact Subtype.ext (Prod.ext hz (hs_inj hi))
  have hNI_ge_prod : W_S * (∑ z ∈ G, w z) ≤ ∑ f ∈ NI, ω f := by
    have hprod : W_S * (∑ z ∈ G, w z) = ∑ p : { p : Fin n × Fin k // p ∈ G ×ˢ Finset.univ }, ω (emb p) := by
      have h1 : ∑ p : { p : Fin n × Fin k // p ∈ G ×ˢ Finset.univ }, ω (emb p) =
          ∑ p : { p : Fin n × Fin k // p ∈ G ×ˢ Finset.univ }, w p.1.1 * w (s p.1.2) :=
        Finset.sum_congr rfl fun p _ => by
          dsimp only [ω]; rcases hemb_ep p with h | h
          · rw [h]
          · rw [h]; ring
      rw [h1, Finset.sum_coe_sort (G ×ˢ Finset.univ) (fun p => w p.1 * w (s p.2)),
        Finset.sum_product]
      dsimp only
      rw [← Finset.sum_mul_sum, mul_comm]
    rw [hprod]
    let img : Finset (ArcPair T) := Finset.univ.image emb
    have himg_sub : img ⊆ NI := fun f hf => by obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hf; exact hemb_mem p
    calc ∑ p : { p : Fin n × Fin k // p ∈ G ×ˢ Finset.univ }, ω (emb p)
        = ∑ f ∈ img, ω f := (Finset.sum_image (fun p1 _ p2 _ h => hemb_inj h)).symm
      _ ≤ ∑ f ∈ NI, ω f := Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun f _ _ =>
            mul_nonneg (hw_pos _).le (hw_pos _).le
  have hWS_pos : 0 < W_S := Finset.sum_pos (fun i _ => hw_pos (s i)) ⟨i0, Finset.mem_univ _⟩
  have hbound2 : W_S * (W_S - (w (s i0) + w (s ik)) / 2) ≤ ∑ f ∈ NI, ω f :=
    (mul_le_mul_of_nonneg_left hG_mass hWS_pos.le).trans hNI_ge_prod
  -- 3. Strict inequality `ω(I) < W_S * (W_S - (w(s 0) + w(s (k-1))) / 2)`!
  have hI_val : ∑ e ∈ I, ω e = (1 / 2 : ℝ) * (W_S ^ 2 - ∑ i : Fin k, (w (s i)) ^ 2) := by
    have hsq : W_S ^ 2 = ∑ i : Fin k, ∑ j : Fin k, w (s i) * w (s j) := by
      dsimp only [W_S]; rw [sq, Finset.sum_mul_sum]
    have hsplit : ∑ i : Fin k, ∑ j : Fin k, w (s i) * w (s j) =
        (∑ i : Fin k, (w (s i)) ^ 2) +
        (∑ i : Fin k, ∑ j : Fin k, if i < j then w (s i) * w (s j) else 0) +
        (∑ i : Fin k, ∑ j : Fin k, if j < i then w (s i) * w (s j) else 0) := by
      have hdiag : ∑ i : Fin k, (w (s i)) ^ 2 = ∑ i : Fin k, ∑ j : Fin k, if i = j then w (s i) * w (s j) else 0 :=
        Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq]; simp [sq]
      rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h1 | rfl | h2
      · simp [h1, ne_of_lt h1, not_lt.mpr h1.le]
      · simp
      · simp [h2, ne_of_gt h2, not_lt.mpr h2.le]
    have hsym : ∑ i : Fin k, ∑ j : Fin k, (if j < i then w (s i) * w (s j) else 0) =
        ∑ i : Fin k, ∑ j : Fin k, (if i < j then w (s i) * w (s j) else 0) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have hIeq : ∑ e ∈ I, ω e = ∑ i : Fin k, ∑ j : Fin k, (if i < j then w (s i) * w (s j) else 0) := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      symm
      refine Finset.sum_bij
        (fun p hp => ⟨(s p.1, s p.2), hs_trans p.1 p.2 (Finset.mem_filter.mp hp).2⟩)
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, p.2, (Finset.mem_filter.mp hp).2, rfl⟩)
        (fun p1 _ p2 _ heq => by
          have h := Prod.ext_iff.mp (congrArg Subtype.val heq)
          exact Prod.ext (hs_inj h.1) (hs_inj h.2))
        (fun e he => by
          obtain ⟨i, j, hij, heq⟩ := (Finset.mem_filter.mp he).2
          exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, Subtype.ext heq.symm⟩)
        (fun _ _ => rfl)
    linarith
  have hstrict : ∑ e ∈ I, ω e < W_S * (W_S - (w (s i0) + w (s ik)) / 2) := by
    rw [hI_val]
    have hi0_ne_ik : i0 ≠ ik := fun h => by have := congrArg Fin.val h; dsimp [i0, ik] at this; omega
    have hWS_ge : w (s i0) + w (s ik) ≤ W_S := by
      have hsub : ({i0, ik} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      calc w (s i0) + w (s ik)
          = ∑ i ∈ ({i0, ik} : Finset (Fin k)), w (s i) := by rw [Finset.sum_pair hi0_ne_ik]
        _ ≤ ∑ i : Fin k, w (s i) := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (hw_pos _).le
    have hsq_pos : 0 < ∑ i : Fin k, (w (s i)) ^ 2 :=
      Finset.sum_pos (fun i _ => sq_pos_of_pos (hw_pos (s i))) ⟨i0, Finset.mem_univ _⟩
    nlinarith
  -- 4. Unweighted regular `2 * |I| ≤ |NI|`!
  refine ⟨hIndep, hbound2, hstrict, fun hunif => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h0 := hw_pos (s i0); rw [hunif] at h0
    have : 0 < (n : ℝ) := by
      by_contra hle; push Not at hle
      have hn0 : (n : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg n)
      rw [hn0, div_zero] at h0; linarith
    exact this
  have hWS_u : W_S = (k : ℝ) / (n : ℝ) := by
    dsimp only [W_S]; simp_rw [hunif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hI_card : I.card = k * (k - 1) / 2 := by
    have h2I : 2 * (I.card : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      have h1 := hI_val
      have hL : ∑ e ∈ I, ω e = (I.card : ℝ) / ((n : ℝ) ^ 2) := by
        have hpt : ∀ e ∈ I, ω e = 1 / ((n : ℝ) ^ 2) := fun e _ => by dsimp [ω]; rw [hunif, hunif]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]; ring
      have hSq : ∑ i : Fin k, (w (s i)) ^ 2 = (k : ℝ) / ((n : ℝ) ^ 2) := by
        simp_rw [hunif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [hL, hWS_u, hSq] at h1
      have hn2 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hn_pos)
      field_simp [hn2] at h1; linarith
    have h2Inat : 2 * I.card = k * (k - 1) := by
      have h2I' : ((2 * I.card : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; linarith
      exact_mod_cast h2I'
    omega
  have hNI_u : ∑ f ∈ NI, ω f = (NI.card : ℝ) / ((n : ℝ) ^ 2) := by
    have hpt : ∀ f ∈ NI, ω f = 1 / ((n : ℝ) ^ 2) := fun f _ => by dsimp [ω]; rw [hunif, hunif]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hNI_u, hWS_u, hunif, hunif] at hbound2
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have heq_bd : (k : ℝ) / (n : ℝ) * ((k : ℝ) / (n : ℝ) - (1 / (n : ℝ) + 1 / (n : ℝ)) / 2) =
      ((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) ^ 2) := by field_simp [ne_of_gt hn_pos]; ring
  rw [heq_bd] at hbound2
  have hmul : (k : ℝ) * ((k : ℝ) - 1) / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤ (NI.card : ℝ) :=
    (le_div_iff₀ hn2).mp hbound2
  have hkk : ((k * (k - 1) : ℕ) : ℝ) ≤ (NI.card : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)]; push_cast
    have h2 : (k : ℝ) * ((k : ℝ) - 1) / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = (k : ℝ) * ((k : ℝ) - 1) :=
      div_mul_cancel₀ _ (ne_of_gt hn2)
    linarith
  have hkk_nat : k * (k - 1) ≤ NI.card := by exact_mod_cast hkk
  have h2I_le : 2 * I.card ≤ k * (k - 1) := by rw [hI_card]; exact Nat.mul_div_le _ 2
  omega

end DATG.Capstone
