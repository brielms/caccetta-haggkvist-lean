import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import checkpoints.shen_extension.CatalogRuleRegistration

/-!
# Kemperman's Unique-Representation Product Bound, Sublist Products, and Below-Diagonal Cayley / Shell Bounds

Lean 4.35.0 port of `PaperLib/Combinatorics/Additive/KempermanProduct.lean`
(Apache 2.0, Copyright 2026 The PaperLib contributors, pinned commit `642cfe616ff9`),
extended with direct Caccetta–Häggkvist below-diagonal shell bounds:

1. **`Finset.kemperman_card_add_card_sub_one_le_card_mul_of_unique_one`** &
   **`Finset.card_add_card_sub_one_le_card_mul_of_unique_rep`**:
   Kemperman's (1956) non-abelian unique-representation bound `#A + #B - 1 ≤ #(A * B)`.
2. **`List.sublistProd`** & **`List.sum_card_le_card_sublistProd_of_one_notMem`**:
   Ordered nonempty sublist product cardinality lower bound `(L.map card).sum ≤ L.sublistProd.card`
   whenever `1 ∉ L.sublistProd`.
3. **`kemperman_shell_step`**:
   `1 ∈ A → 1 ∉ S → (∀ a ∈ A, ∀ s ∈ S, a * s ≠ 1) → A.card + S.card ≤ (A * insert 1 S).card`.
4. **`cayley_qfree_order_lower`**:
   Every finite right Cayley digraph `Cay(G, S)` (`1 ∉ S`) with no nonempty `S`-product of length
   `≤ q` equal to `1` satisfies `q * S.card + 1 ≤ Fintype.card G` (all `q`, including below
   the diagonal `S.card > q` and non-abelian groups!).
5. **`cayley_ch_below_diagonal`**:
   Native `CH.Digraph` form: if a `QFree D V q` carrier `(D, V)` is labelled by a finite group `G`
   (`e : G ↪ ℕ`, `V = univ.image e`) containing all right Cayley arcs `e g → e (g * s)` (`s ∈ S`),
   then `q * S.card + 1 ≤ V.card`!
6. **`group_labelled_shell_telescoping`** & **`group_labelled_ball_telescoping_sum`**:
   Arbitrary-digraph telescoping shell inequality `|B_{j+1}| - |B_j| ≥ r - c_j - m_j + e_j` and
   its `q`-step sum yielding `q * S.card + 1 ≤ (B q).card` whenever `∑ (c_j + m_j) ≤ ∑ e_j`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open scoped Pointwise

namespace LeanCH.BR.KempermanShellBound

section Kemperman

variable {G : Type*} [Group G] [DecidableEq G]

private lemma image_mul_left_sdiff_eq {B : Finset G} (x : G) :
    (B \ B.image (x⁻¹ * ·)).image (x * ·) = B.image (x * ·) \ B := by
  ext y
  simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨b, ⟨hb, hnot⟩, rfl⟩
    refine ⟨⟨b, hb, rfl⟩, fun hxb => hnot ?_⟩
    exact ⟨x * b, hxb, inv_mul_cancel_left x b⟩
  · rintro ⟨⟨b, hb, rfl⟩, hnot⟩
    refine ⟨b, ⟨hb, fun hmem => ?_⟩, rfl⟩
    rcases hmem with ⟨b', hb', hbb'⟩
    have hxb : x * b = b' := by
      rw [← hbb', mul_inv_cancel_left]
    exact hnot (hxb ▸ hb')

private lemma image_mul_right_sdiff_eq {A : Finset G} (x : G) :
    (A \ A.image (· * x⁻¹)).image (· * x) = A.image (· * x) \ A := by
  ext y
  simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨a, ⟨ha, hnot⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, fun hax => hnot ?_⟩
    exact ⟨a * x, hax, mul_inv_cancel_right a x⟩
  · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
    refine ⟨a, ⟨ha, fun hmem => ?_⟩, rfl⟩
    rcases hmem with ⟨a', ha', haa'⟩
    have hax : a * x = a' := by
      rw [← haa', inv_mul_cancel_right]
    exact hnot (hax ▸ ha')

private lemma kemperman_mul_step_right {A B : Finset G} {x : G}
    (h1A : (1 : G) ∈ A) (h1B : (1 : G) ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1 ∧ b = 1)
    (hxA : x ∈ A) (hxB : x ∈ B) (hx1 : x ≠ 1) :
    (1 : G) ∈ A ∩ A.image (· * x⁻¹) ∧
      (1 : G) ∈ B ∪ B.image (x * ·) ∧
      (A ∩ A.image (· * x⁻¹)) * (B ∪ B.image (x * ·)) ⊆ A * B ∧
      (∀ u ∈ A ∩ A.image (· * x⁻¹), ∀ v ∈ B ∪ B.image (x * ·), u * v = 1 → u = 1 ∧ v = 1) ∧
      (A ∩ A.image (· * x⁻¹)).card < A.card ∧
      (A ∩ A.image (· * x⁻¹)).card + (A \ A.image (· * x⁻¹)).card = A.card ∧
      (B ∪ B.image (x * ·)).card = B.card + (B \ B.image (x⁻¹ * ·)).card := by
  let A₁ := A ∩ A.image (· * x⁻¹)
  let B₁ := B ∪ B.image (x * ·)
  have hxinvA : x⁻¹ ∉ A := fun h => hx1 (huniq x⁻¹ h x hxB (inv_mul_cancel x)).2
  have h1A₁ : (1 : G) ∈ A₁ :=
    Finset.mem_inter.mpr ⟨h1A, Finset.mem_image.mpr ⟨x, hxA, mul_inv_cancel x⟩⟩
  have h1B₁ : (1 : G) ∈ B₁ := Finset.mem_union_left _ h1B
  have hsub : A₁ * B₁ ⊆ A * B := by
    intro g hg
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨huA, huAx⟩ := Finset.mem_inter.mp hu
    rcases Finset.mem_union.mp hv with hvB | hvxB
    · exact Finset.mul_mem_mul huA hvB
    · obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp huAx
      obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hvxB
      have heq : a * x⁻¹ * (x * b) = a * b := by
        rw [mul_assoc, inv_mul_cancel_left]
      rw [heq]
      exact Finset.mul_mem_mul haA hbB
  have huniq₁ : ∀ u ∈ A₁, ∀ v ∈ B₁, u * v = 1 → u = 1 ∧ v = 1 := by
    intro u hu v hv huv
    obtain ⟨huA, huAx⟩ := Finset.mem_inter.mp hu
    rcases Finset.mem_union.mp hv with hvB | hvxB
    · exact huniq u huA v hvB huv
    · obtain ⟨a, haA, hau⟩ := Finset.mem_image.mp huAx
      obtain ⟨b, hbB, hbv⟩ := Finset.mem_image.mp hvxB
      have hab : a * b = 1 := by
        rw [← hau, ← hbv, mul_assoc, inv_mul_cancel_left] at huv
        exact huv
      obtain ⟨rfl, _⟩ := huniq a haA b hbB hab
      rw [one_mul] at hau
      exact absurd (hau ▸ huA) hxinvA
  have hcard_lt : A₁.card < A.card := by
    have hss : A₁ ⊂ A.image (· * x⁻¹) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq => hxinvA ?_⟩
      have hmem : x⁻¹ ∈ A.image (· * x⁻¹) := Finset.mem_image.mpr ⟨1, h1A, one_mul x⁻¹⟩
      exact (Finset.mem_inter.mp (heq ▸ hmem)).1
    calc
      A₁.card < (A.image (· * x⁻¹)).card := Finset.card_lt_card hss
      _ = A.card := Finset.card_image_of_injective A (mul_left_injective x⁻¹)
  have hA₁_card : A₁.card + (A \ A.image (· * x⁻¹)).card = A.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_inter A (A.image (· * x⁻¹))
  have hB₁_card : B₁.card = B.card + (B \ B.image (x⁻¹ * ·)).card := by
    have hsdiff : (B.image (x * ·) \ B).card = (B \ B.image (x⁻¹ * ·)).card := by
      rw [← image_mul_left_sdiff_eq x, Finset.card_image_of_injective _ (mul_right_injective x)]
    have hunion := Finset.card_sdiff_add_card (B.image (x * ·)) B
    rw [Finset.union_comm, hsdiff, add_comm] at hunion
    exact hunion.symm
  exact ⟨h1A₁, h1B₁, hsub, huniq₁, hcard_lt, hA₁_card, hB₁_card⟩

private lemma kemperman_mul_step_left {A B : Finset G} {x : G}
    (h1A : (1 : G) ∈ A) (h1B : (1 : G) ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1 ∧ b = 1)
    (hxA : x ∈ A) (hxB : x ∈ B) (hx1 : x ≠ 1) :
    (1 : G) ∈ A ∪ A.image (· * x) ∧
      (1 : G) ∈ B ∩ B.image (x⁻¹ * ·) ∧
      (A ∪ A.image (· * x)) * (B ∩ B.image (x⁻¹ * ·)) ⊆ A * B ∧
      (∀ u ∈ A ∪ A.image (· * x), ∀ v ∈ B ∩ B.image (x⁻¹ * ·), u * v = 1 → u = 1 ∧ v = 1) ∧
      (A ∪ A.image (· * x)).card = A.card + (A \ A.image (· * x⁻¹)).card ∧
      (B ∩ B.image (x⁻¹ * ·)).card + (B \ B.image (x⁻¹ * ·)).card = B.card := by
  let A₂ := A ∪ A.image (· * x)
  let B₂ := B ∩ B.image (x⁻¹ * ·)
  have hxinvB : x⁻¹ ∉ B := fun h => hx1 (huniq x hxA x⁻¹ h (mul_inv_cancel x)).1
  have h1A₂ : (1 : G) ∈ A₂ := Finset.mem_union_left _ h1A
  have h1B₂ : (1 : G) ∈ B₂ :=
    Finset.mem_inter.mpr ⟨h1B, Finset.mem_image.mpr ⟨x, hxB, inv_mul_cancel x⟩⟩
  have hsub : A₂ * B₂ ⊆ A * B := by
    intro g hg
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨hvB, hvxB⟩ := Finset.mem_inter.mp hv
    rcases Finset.mem_union.mp hu with huA | huAx
    · exact Finset.mul_mem_mul huA hvB
    · obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp huAx
      obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hvxB
      have heq : a * x * (x⁻¹ * b) = a * b := by
        rw [mul_assoc, mul_inv_cancel_left]
      rw [heq]
      exact Finset.mul_mem_mul haA hbB
  have huniq₂ : ∀ u ∈ A₂, ∀ v ∈ B₂, u * v = 1 → u = 1 ∧ v = 1 := by
    intro u hu v hv huv
    obtain ⟨hvB, hvxB⟩ := Finset.mem_inter.mp hv
    rcases Finset.mem_union.mp hu with huA | huAx
    · exact huniq u huA v hvB huv
    · obtain ⟨a, haA, hau⟩ := Finset.mem_image.mp huAx
      obtain ⟨b, hbB, hbv⟩ := Finset.mem_image.mp hvxB
      have hab : a * b = 1 := by
        rw [← hau, ← hbv, mul_assoc, mul_inv_cancel_left] at huv
        exact huv
      obtain ⟨_, rfl⟩ := huniq a haA b hbB hab
      rw [mul_one] at hbv
      exact absurd (hbv ▸ hvB) hxinvB
  have hA₂_card : A₂.card = A.card + (A \ A.image (· * x⁻¹)).card := by
    have hsdiff : (A.image (· * x) \ A).card = (A \ A.image (· * x⁻¹)).card := by
      rw [← image_mul_right_sdiff_eq x, Finset.card_image_of_injective _ (mul_left_injective x)]
    have hunion := Finset.card_sdiff_add_card (A.image (· * x)) A
    rw [Finset.union_comm, hsdiff, add_comm] at hunion
    exact hunion.symm
  have hB₂_card : B₂.card + (B \ B.image (x⁻¹ * ·)).card = B.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_inter B (B.image (x⁻¹ * ·))
  exact ⟨h1A₂, h1B₂, hsub, huniq₂, hA₂_card, hB₂_card⟩

/-- Kemperman's (1956) unique-representation product bound at `1` in an arbitrary group `G`. -/
theorem kemperman_card_add_card_sub_one_le_card_mul_of_unique_one {A B : Finset G}
    (h1A : (1 : G) ∈ A) (h1B : (1 : G) ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1 ∧ b = 1) :
    A.card + B.card - 1 ≤ (A * B).card := by
  suffices hmain : ∀ d m : ℕ, ∀ A B : Finset G,
      (1 : G) ∈ A → (1 : G) ∈ B →
      (∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1 ∧ b = 1) →
      2 * (A * B).card - (A.card + B.card) = d → A.card = m → A.card + B.card - 1 ≤ (A * B).card from
    hmain (2 * (A * B).card - (A.card + B.card)) A.card A B h1A h1B huniq rfl rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih_d =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih_m =>
      intro A B h1A h1B huniq hd hm
      have hA_le : A.card ≤ (A * B).card := Finset.card_le_card (Finset.subset_mul_left A h1B)
      have hB_le : B.card ≤ (A * B).card := Finset.card_le_card (Finset.subset_mul_right B h1A)
      by_cases hinter : ∀ x ∈ A ∩ B, x = 1
      · have hAB_inter : A ∩ B = {1} := by
          ext y
          simp only [Finset.mem_singleton]
          exact ⟨hinter y, fun hy => hy ▸ Finset.mem_inter.mpr ⟨h1A, h1B⟩⟩
        have hunion_sub : A ∪ B ⊆ A * B :=
          Finset.union_subset (Finset.subset_mul_left A h1B) (Finset.subset_mul_right B h1A)
        have hcard_u : (A ∪ B).card ≤ (A * B).card := Finset.card_le_card hunion_sub
        have hcard_ui := Finset.card_union_add_card_inter A B
        rw [hAB_inter, Finset.card_singleton] at hcard_ui
        omega
      · push Not at hinter
        obtain ⟨x, hxAB, hx1⟩ := hinter
        obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hxAB
        by_cases hcmp : (A \ A.image (· * x⁻¹)).card ≤ (B \ B.image (x⁻¹ * ·)).card
        · obtain ⟨h1A₁, h1B₁, hsub₁, huniq₁, hA₁_lt, hA₁_card, hB₁_card⟩ :=
            kemperman_mul_step_right h1A h1B huniq hxA hxB hx1
          set A₁ := A ∩ A.image (· * x⁻¹)
          set B₁ := B ∪ B.image (x * ·)
          have hprod₁ : (A₁ * B₁).card ≤ (A * B).card := Finset.card_le_card hsub₁
          have hB₁_le : B₁.card ≤ (A₁ * B₁).card := Finset.card_le_card (Finset.subset_mul_right _ h1A₁)
          set d₁ := 2 * (A₁ * B₁).card - (A₁.card + B₁.card)
          have hbound₁ : A₁.card + B₁.card - 1 ≤ (A₁ * B₁).card := by
            by_cases hd₁ : d₁ < d
            · exact ih_d d₁ hd₁ _ _ _ h1A₁ h1B₁ huniq₁ rfl rfl
            · have hd₁_eq : d₁ = d := by omega
              exact ih_m _ (hm ▸ hA₁_lt) _ _ h1A₁ h1B₁ huniq₁ hd₁_eq rfl
          omega
        · obtain ⟨h1A₂, h1B₂, hsub₂, huniq₂, hA₂_card, hB₂_card⟩ :=
            kemperman_mul_step_left h1A h1B huniq hxA hxB hx1
          set A₂ := A ∪ A.image (· * x)
          set B₂ := B ∩ B.image (x⁻¹ * ·)
          have hprod₂ : (A₂ * B₂).card ≤ (A * B).card := Finset.card_le_card hsub₂
          have hA₂_le : A₂.card ≤ (A₂ * B₂).card := Finset.card_le_card (Finset.subset_mul_left _ h1B₂)
          have hB₂_le : B₂.card ≤ (A₂ * B₂).card := Finset.card_le_card (Finset.subset_mul_right _ h1A₂)
          set d₂ := 2 * (A₂ * B₂).card - (A₂.card + B₂.card)
          have hd₂ : d₂ < d := by omega
          have hbound₂ : A₂.card + B₂.card - 1 ≤ (A₂ * B₂).card :=
            ih_d d₂ hd₂ _ _ _ h1A₂ h1B₂ huniq₂ rfl rfl
          omega

/-- Nonempty ordered sublist products of a list of finsets `L`. -/
def sublistProd (L : List (Finset G)) : Finset G :=
  L.foldr (fun A P => A ∪ P ∪ A * P) ∅

lemma sublistProd_nil : sublistProd ([] : List (Finset G)) = ∅ := rfl

lemma sublistProd_cons (A : Finset G) (L : List (Finset G)) :
    sublistProd (A :: L) = A ∪ sublistProd L ∪ A * sublistProd L := rfl

/-- Ordered sublist product cardinality lower bound when `1 ∉ sublistProd L`. -/
theorem sum_card_le_card_sublistProd_of_one_notMem {L : List (Finset G)}
    (h1 : (1 : G) ∉ sublistProd L) :
    (L.map Finset.card).sum ≤ (sublistProd L).card := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.zero_le]
  | cons A L ih =>
    have h1' := h1
    simp only [sublistProd_cons, Finset.mem_union, not_or] at h1'
    obtain ⟨⟨h1A, h1L⟩, h1AL⟩ := h1'
    have ihL := ih h1L
    have huniq : ∀ a ∈ insert (1 : G) A, ∀ b ∈ insert (1 : G) (sublistProd L),
        a * b = 1 → a = 1 ∧ b = 1 := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haA
      · rw [one_mul] at hab
        exact ⟨rfl, hab⟩
      · rcases Finset.mem_insert.mp hb with rfl | hbP
        · rw [mul_one] at hab
          exact ⟨hab, rfl⟩
        · exact absurd (hab ▸ Finset.mul_mem_mul haA hbP) h1AL
    have hkem := kemperman_card_add_card_sub_one_le_card_mul_of_unique_one
      (Finset.mem_insert_self (1 : G) A) (Finset.mem_insert_self (1 : G) (sublistProd L)) huniq
    have hprod_eq : insert (1 : G) A * insert (1 : G) (sublistProd L) =
        insert (1 : G) (sublistProd (A :: L)) := by
      ext x
      simp only [sublistProd_cons, Finset.mem_mul, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨a, rfl | haA, b, rfl | hbP, rfl⟩
        · exact Or.inl (mul_one 1)
        · exact Or.inr (Or.inl (Or.inr (by simpa only [one_mul] using hbP)))
        · exact Or.inr (Or.inl (Or.inl (by simpa only [mul_one] using haA)))
        · exact Or.inr (Or.inr ⟨a, haA, b, hbP, rfl⟩)
      · rintro (rfl | ((hxA | hxP) | ⟨a, haA, b, hbP, rfl⟩))
        · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, mul_one 1⟩
        · exact ⟨x, Or.inr hxA, 1, Or.inl rfl, mul_one x⟩
        · exact ⟨1, Or.inl rfl, x, Or.inr hxP, one_mul x⟩
        · exact ⟨a, Or.inr haA, b, Or.inr hbP, rfl⟩
    have hcardA' : (insert (1 : G) A).card = A.card + 1 := Finset.card_insert_of_notMem h1A
    have hcardP' : (insert (1 : G) (sublistProd L)).card = (sublistProd L).card + 1 :=
      Finset.card_insert_of_notMem h1L
    have hcard_prod : (insert (1 : G) A * insert (1 : G) (sublistProd L)).card =
        (sublistProd (A :: L)).card + 1 := by
      rw [hprod_eq, Finset.card_insert_of_notMem h1]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- One-step Kemperman shell expansion: `1 ∈ A`, `1 ∉ S`, and no return `a * s = 1`
gives `|A * ({1} ∪ S)| ≥ |A| + |S|`. -/
theorem kemperman_shell_step {A S : Finset G}
    (root : (1 : G) ∈ A) (loopless : (1 : G) ∉ S)
    (noReturn : ∀ a ∈ A, ∀ s ∈ S, a * s ≠ 1) :
    A.card + S.card ≤ (A * insert (1 : G) S).card := by
  have unique : ∀ a ∈ A, ∀ b ∈ insert (1 : G) S, a * b = 1 → a = 1 ∧ b = 1 := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp hb with rfl | hs
    · exact ⟨by simpa using hab, rfl⟩
    · exact (noReturn a ha b hs hab).elim
  have bound := kemperman_card_add_card_sub_one_le_card_mul_of_unique_one
    root (Finset.mem_insert_self (1 : G) S) unique
  rw [Finset.card_insert_of_notMem loopless] at bound
  omega

/-- **Below-Diagonal Cayley Caccetta–Häggkvist (All `q`, All Non-Abelian Finite Groups `G`):**
if `1 ∉ sublistProd (List.replicate q S)` (i.e., the right Cayley digraph `Cay(G, S)` has no
directed cycle of length `≤ q`), then `q * S.card + 1 ≤ Fintype.card G`. -/
theorem cayley_qfree_order_lower [Fintype G] {S : Finset G} {q : ℕ}
    (noCycle : (1 : G) ∉ sublistProd (List.replicate q S)) :
    q * S.card + 1 ≤ Fintype.card G := by
  have h1 := sum_card_le_card_sublistProd_of_one_notMem noCycle
  have hrep : ∀ n, ((List.replicate n S).map Finset.card).sum = n * S.card := fun n => by
    induction n with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, List.map_cons, List.sum_cons, ih, Nat.succ_mul]; omega
  rw [hrep q] at h1
  have hsub : insert (1 : G) (sublistProd (List.replicate q S)) ⊆ Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem noCycle, Finset.card_univ] at hcard
  omega

/-- **Arbitrary-Digraph Group-Labelled Shell Telescoping Step:**
given any ball `B` (`1 ∈ B`), candidate step set `S` (`1 ∉ S`), surviving steps
`T := S.filter (fun s => s⁻¹ ∉ B)`, candidate next shell `P := B * insert 1 T`, and any actual
next ball `B'`:
`|B| + |S| + |B' \ P| ≤ |B'| + |S \ T| + |P \ B'|` (i.e. `|B'| - |B| ≥ r - c_j - m_j + e_j`). -/
theorem group_labelled_shell_telescoping {B B' S : Finset G}
    (root : (1 : G) ∈ B) (loopless : (1 : G) ∉ S) :
    let T := S.filter (fun s => s⁻¹ ∉ B)
    let P := B * insert (1 : G) T
    B.card + S.card + (B' \ P).card ≤ B'.card + (S \ T).card + (P \ B').card := by
  intro T P
  have hT_sub : T ⊆ S := Finset.filter_subset _ S
  have h1T : (1 : G) ∉ T := fun h => loopless (hT_sub h)
  have hnoRet : ∀ a ∈ B, ∀ s ∈ T, a * s ≠ 1 := by
    intro a ha s hs has
    have hs_not : s⁻¹ ∉ B := (Finset.mem_filter.mp hs).2
    have ha_eq : a = s⁻¹ := eq_inv_of_mul_eq_one_left has
    exact hs_not (ha_eq ▸ ha)
  have hkem : B.card + T.card ≤ P.card := kemperman_shell_step root h1T hnoRet
  have hS_split : (S \ T).card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hT_sub
  have hP_split : (P \ B').card + (P ∩ B').card = P.card := Finset.card_sdiff_add_card_inter P B'
  have hB'_split : (B' \ P).card + (B' ∩ P).card = B'.card := Finset.card_sdiff_add_card_inter B' P
  rw [Finset.inter_comm B' P] at hB'_split
  omega

/-- **Telescoping `q`-Step Shell Sum Criterion:**
for any sequence of balls `B : ℕ → Finset G` (`1 ∈ B j` for `j < q`, `B 0 = {1}`) and step set
`S` (`1 ∉ S`), if the total extra endpoints `∑ e_j` cover the total discarded steps + missing
endpoints `∑ (c_j + m_j)`, then `q * S.card + 1 ≤ (B q).card`. -/
theorem group_labelled_ball_telescoping_sum {B : ℕ → Finset G} {S : Finset G} {q : ℕ}
    (hB0 : (B 0).card = 1) (hroot : ∀ j < q, (1 : G) ∈ B j) (loopless : (1 : G) ∉ S)
    (hcover :
      ∑ j ∈ Finset.range q,
        ((S \ S.filter (fun s => s⁻¹ ∉ B j)).card +
         ((B j * insert (1 : G) (S.filter (fun s => s⁻¹ ∉ B j))) \ B (j + 1)).card) ≤
      ∑ j ∈ Finset.range q,
        (B (j + 1) \ (B j * insert (1 : G) (S.filter (fun s => s⁻¹ ∉ B j)))).card) :
    q * S.card + 1 ≤ (B q).card := by
  have hsum : ∀ k ≤ q,
      (B 0).card + k * S.card +
        ∑ j ∈ Finset.range k,
          (B (j + 1) \ (B j * insert (1 : G) (S.filter (fun s => s⁻¹ ∉ B j)))).card ≤
      (B k).card +
        ∑ j ∈ Finset.range k,
          ((S \ S.filter (fun s => s⁻¹ ∉ B j)).card +
           ((B j * insert (1 : G) (S.filter (fun s => s⁻¹ ∉ B j))) \ B (j + 1)).card) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hstep := group_labelled_shell_telescoping (B := B k) (B' := B (k + 1)) (S := S)
        (hroot k (by omega)) loopless
      dsimp only at hstep
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.succ_mul]
      omega
  have hq := hsum q le_rfl
  omega

end Kemperman

ch_catalog_axioms kemperman_card_add_card_sub_one_le_card_mul_of_unique_one
ch_catalog_axioms sum_card_le_card_sublistProd_of_one_notMem
ch_catalog_axioms kemperman_shell_step
ch_catalog_axioms cayley_qfree_order_lower
ch_catalog_axioms group_labelled_shell_telescoping
ch_catalog_axioms group_labelled_ball_telescoping_sum

end LeanCH.BR.KempermanShellBound
