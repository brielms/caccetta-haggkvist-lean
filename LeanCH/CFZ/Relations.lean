import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Relations, the `k`-Relation Inequality, and Consequences (CFZ Section 2 + General `k`)

This file formalizes Section 2 of Chang–Feng–Zhao (arXiv:2612.38920) and its generalization
to an arbitrary family of `k` compatible reflexive relations `(A, B_0, ..., B_{k-1})`:

* `Compatible A B` and `CompatFamily A B` (reflexive relations with `A ∩ (B t)ᵀ = Δ`);
* Lemma 2.1 (`mem_cRel_of_left`, `mem_cRel_of_right`, `offDiag_comp_sub`, `offDiag_cRel_iff`);
* Weighted blow-up reduction (`weighted_kRelIneq_of_kRelIneq`, recovering CFZ Theorem 1.5 at `k = 1`);
* Deduction of Seymour's Second Neighborhood Conjecture (CFZ Corollary 1.4),
  Sullivan's Conjecture (CFZ Theorem 1.2), and Weighted Sullivan (CFZ Corollary 1.6) from `k = 1`;
* Deduction of Weighted `SNC_q` and Full Unrestricted Caccetta–Häggkvist `CH(q)` for all `q ≥ 2`
  from the `(q - 1)`-relation inequality.
-/

open scoped BigOperators
open Finset

namespace LeanCH.CFZ

section Relations

variable {V : Type*}

/-- Relation composition `(AB)(i, k) ↔ ∃ j, A i j ∧ B j k`. -/
def CompRel (A B : V → V → Prop) : V → V → Prop :=
  fun i k => ∃ j, A i j ∧ B j k

/-- Symmetric union of compositions `C = AB ∪ BA`. -/
def CRel (A B : V → V → Prop) : V → V → Prop :=
  fun i k => CompRel A B i k ∨ CompRel B A i k

/-- Strict off-diagonal part `R° = R \ Δ`. -/
def OffDiag (R : V → V → Prop) : V → V → Prop :=
  fun i j => R i j ∧ i ≠ j

/-- A pair `(A, B)` of relations on `V` is compatible if both are reflexive and `A ∩ Bᵀ = Δ`. -/
structure Compatible (A B : V → V → Prop) : Prop where
  reflA : ∀ i, A i i
  reflB : ∀ i, B i i
  antisymm : ∀ i j, A i j → B j i → i = j

/-- A family `(A, B_0, ..., B_{k-1})` is compatible if each pair `(A, B t)` is compatible. -/
structure CompatFamily {k : ℕ} (A : V → V → Prop) (B : Fin k → V → V → Prop) : Prop where
  reflA : ∀ i, A i i
  reflB : ∀ t i, B t i i
  antisymm : ∀ t i j, A i j → B t j i → i = j

lemma CompatFamily.compatible {k : ℕ} {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (h : CompatFamily A B) (t : Fin k) : Compatible A (B t) :=
  ⟨h.reflA, h.reflB t, h.antisymm t⟩

lemma Compatible.toFamily {A B : V → V → Prop} (h : Compatible A B) :
    CompatFamily A (fun _ : Fin 1 => B) :=
  ⟨h.reflA, fun _ => h.reflB, fun _ => h.antisymm⟩

/-- CFZ Lemma 2.1(i): `A ⊆ C`. -/
lemma Compatible.left_sub_cRel {A B : V → V → Prop} (h : Compatible A B)
    {i j : V} (hij : A i j) : CRel A B i j :=
  Or.inl ⟨j, hij, h.reflB j⟩

/-- CFZ Lemma 2.1(i): `B ⊆ C`. -/
lemma Compatible.right_sub_cRel {A B : V → V → Prop} (h : Compatible A B)
    {i j : V} (hij : B i j) : CRel A B i j :=
  Or.inr ⟨j, hij, h.reflA j⟩

/-- CFZ Lemma 2.1(i): `C` is reflexive. -/
lemma Compatible.refl_cRel {A B : V → V → Prop} (h : Compatible A B) (i : V) :
    CRel A B i i :=
  h.left_sub_cRel (h.reflA i)

/-- CFZ Lemma 2.1(ii): `A° B ⊆ C°`. -/
lemma Compatible.offDiag_left_comp_sub {A B : V → V → Prop} (h : Compatible A B)
    {i k : V} (hik : CompRel (OffDiag A) B i k) : OffDiag (CRel A B) i k := by
  rcases hik with ⟨j, ⟨hij, hne⟩, hjk⟩
  refine ⟨Or.inl ⟨j, hij, hjk⟩, ?_⟩
  rintro rfl
  exact hne (h.antisymm i j hij hjk)

/-- CFZ Lemma 2.1(ii): `A B° ⊆ C°`. -/
lemma Compatible.left_comp_offDiag_sub {A B : V → V → Prop} (h : Compatible A B)
    {i k : V} (hik : CompRel A (OffDiag B) i k) : OffDiag (CRel A B) i k := by
  rcases hik with ⟨j, hij, ⟨hjk, hne⟩⟩
  refine ⟨Or.inl ⟨j, hij, hjk⟩, ?_⟩
  rintro rfl
  exact hne (h.antisymm i j hij hjk).symm

/-- CFZ Lemma 2.1(ii): `B° A ⊆ C°`. -/
lemma Compatible.offDiag_right_comp_sub {A B : V → V → Prop} (h : Compatible A B)
    {i k : V} (hik : CompRel (OffDiag B) A i k) : OffDiag (CRel A B) i k := by
  rcases hik with ⟨j, ⟨hij, hne⟩, hjk⟩
  refine ⟨Or.inr ⟨j, hij, hjk⟩, ?_⟩
  rintro rfl
  exact hne (h.antisymm j i hjk hij).symm

/-- CFZ Lemma 2.1(ii): `B A° ⊆ C°`. -/
lemma Compatible.right_comp_offDiag_sub {A B : V → V → Prop} (h : Compatible A B)
    {i k : V} (hik : CompRel B (OffDiag A) i k) : OffDiag (CRel A B) i k := by
  rcases hik with ⟨j, hij, ⟨hjk, hne⟩⟩
  refine ⟨Or.inr ⟨j, hij, hjk⟩, ?_⟩
  rintro rfl
  exact hne (h.antisymm j i hjk hij)

/-- CFZ Lemma 2.1(iii): `C° = A°B ∪ B°A`. -/
lemma Compatible.offDiag_cRel_iff {A B : V → V → Prop} (h : Compatible A B) {i k : V} :
    OffDiag (CRel A B) i k ↔ CompRel (OffDiag A) B i k ∨ CompRel (OffDiag B) A i k := by
  constructor
  · rintro ⟨(⟨j, hij, hjk⟩ | ⟨j, hij, hjk⟩), hik⟩
    · by_cases hji : i = j
      · subst hji; exact Or.inr ⟨k, ⟨hjk, hik⟩, h.reflA k⟩
      · exact Or.inl ⟨j, ⟨hij, hji⟩, hjk⟩
    · by_cases hji : i = j
      · subst hji; exact Or.inl ⟨k, ⟨hjk, hik⟩, h.reflB k⟩
      · exact Or.inr ⟨j, ⟨hij, hji⟩, hjk⟩
  · rintro (h1 | h2)
    · exact h.offDiag_left_comp_sub h1
    · exact h.offDiag_right_comp_sub h2

/-- Out-neighborhood Finset `R(i) = {j ∈ V | R i j}` for a relation `R`. -/
noncomputable def relSet [Fintype V] (R : V → V → Prop) (i : V) : Finset V := by
  classical exact Finset.univ.filter (fun j => R i j)

lemma mem_relSet [Fintype V] {R : V → V → Prop} {i j : V} :
    j ∈ relSet R i ↔ R i j := by
  classical simp [relSet]

lemma relSet_mono [Fintype V] {R₁ R₂ : V → V → Prop} (h : ∀ i j, R₁ i j → R₂ i j) (i : V) :
    relSet R₁ i ⊆ relSet R₂ i := by
  intro j hj
  rw [mem_relSet] at hj ⊢
  exact h i j hj

lemma relSet_offDiag_eq_erase [Fintype V] [DecidableEq V] (R : V → V → Prop) (i : V) :
    relSet (OffDiag R) i = (relSet R i).erase i := by
  ext j
  simp only [mem_relSet, OffDiag, mem_erase, ne_comm]
  tauto

lemma card_relSet_offDiag [Fintype V] [DecidableEq V] {R : V → V → Prop}
    (hrefl : ∀ i, R i i) (i : V) :
    (relSet (OffDiag R) i).card + 1 = (relSet R i).card := by
  rw [relSet_offDiag_eq_erase]
  exact Finset.card_erase_add_one (mem_relSet.mpr (hrefl i))

end Relations

/-! ### Statements of the `k`-Relation Inequality (Unweighted and Weighted) -/

/-- The unweighted `k`-relation inequality: for every finite nonempty `V` and every compatible
family `(A, B_0, ..., B_{k-1})`, there exists `i ∈ V` with
`∑ t, (|C_t(i)| + 1) ≥ k * |A(i)| + ∑ t, |B_t(i)|`. -/
def KRelIneq (k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) (B : Fin k → V → V → Prop),
    CompatFamily A B →
    ∃ i : V,
      k * (relSet A i).card + ∑ t : Fin k, (relSet (B t) i).card ≤
      ∑ t : Fin k, ((relSet (CRel A (B t)) i).card + 1)

/-- The CFZ two-relation inequality (Theorem 1.3): the `k = 1` case of `KRelIneq`. -/
def TwoRelIneq : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (A B : V → V → Prop),
    Compatible A B →
    ∃ i : V, (relSet A i).card + (relSet B i).card ≤ (relSet (CRel A B) i).card + 1

lemma twoRelIneq_iff_kRelIneq_one : TwoRelIneq ↔ KRelIneq 1 := by
  constructor
  · intro h V _ _ A B hAB
    obtain ⟨i, hi⟩ := h V A (B 0) (hAB.compatible 0)
    exact ⟨i, by simpa using hi⟩
  · intro h V _ _ A B hAB
    obtain ⟨i, hi⟩ := h V A (fun _ : Fin 1 => B) hAB.toFamily
    exact ⟨i, by simpa using hi⟩

/-- The weighted `k`-relation inequality for arbitrary nonnegative real weights `w : V → ℝ`. -/
def WeightedKRelIneq (k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) (B : Fin k → V → V → Prop),
    CompatFamily A B →
    ∀ w : V → ℝ, (∀ i, 0 ≤ w i) →
    ∃ i : V,
      (k : ℝ) * (∑ j ∈ relSet A i, w j) + ∑ t : Fin k, (∑ j ∈ relSet (B t) i, w j) ≤
      ∑ t : Fin k, ((∑ j ∈ relSet (CRel A (B t)) i, w j) + w i)

/-! ### Section 2.3: Independent Blow-Up Reduction (Unweighted `k`-Rel → Weighted `k`-Rel) -/

section WeightedBlowup

/-- Positive integer blow-up: replace each vertex `i ∈ V` by `m i ≥ 1` independent copies. -/
private lemma nat_weighted_kRelIneq_of_kRelIneq {k : ℕ} (hk : KRelIneq k)
    (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) (B : Fin k → V → V → Prop)
    (hAB : CompatFamily A B) (m : V → ℕ) (hm : ∀ i, 0 < m i) :
    ∃ i : V,
      k * (∑ j ∈ relSet A i, m j) + ∑ t : Fin k, (∑ j ∈ relSet (B t) i, m j) ≤
      ∑ t : Fin k, ((∑ j ∈ relSet (CRel A (B t)) i, m j) + m i) := by
  classical
  let V' := Σ i : V, Fin (m i)
  have hNe' : Nonempty V' := by
    obtain ⟨i0⟩ := ‹Nonempty V›
    exact ⟨⟨i0, ⟨0, hm i0⟩⟩⟩
  let A' : V' → V' → Prop := fun x y => x = y ∨ (x.1 ≠ y.1 ∧ A x.1 y.1)
  let B' : Fin k → V' → V' → Prop := fun t x y => x = y ∨ (x.1 ≠ y.1 ∧ B t x.1 y.1)
  have hCompat' : CompatFamily A' B' := by
    refine ⟨fun x => Or.inl rfl, fun t x => Or.inl rfl, ?_⟩
    intro t x y hxy hyx
    rcases hxy with rfl | ⟨hne, hA⟩
    · rfl
    · rcases hyx with rfl | ⟨_, hB⟩
      · rfl
      · exact (hne (hAB.antisymm t x.1 y.1 hA hB)).elim
  -- Helper: cardinality of blown-up out-neighborhood for any relation `R` with `refl`.
  have card_blow : ∀ (R : V → V → Prop) (R' : V' → V' → Prop) (x : V'),
      R x.1 x.1 →
      (∀ y : V', R' x y ↔ y = x ∨ (x.1 ≠ y.1 ∧ R x.1 y.1)) →
      (relSet R' x).card + m x.1 = (∑ j ∈ relSet R x.1, m j) + 1 := by
    intro R R' x hrefl hiff
    let S_off := (relSet (OffDiag R) x.1).sigma (fun j => (Finset.univ : Finset (Fin (m j))))
    have hEq : relSet R' x = insert x S_off := by
      ext ⟨j, b⟩
      rw [mem_relSet, Finset.mem_insert, hiff]
      dsimp only [S_off]
      rw [Finset.mem_sigma]
      simp only [mem_relSet, OffDiag, mem_univ, and_true]
      constructor
      · rintro (h | ⟨hne, hR⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hR, hne⟩
      · rintro (h | ⟨hR, hne⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hne, hR⟩
    have hxnot : x ∉ S_off := by
      rcases x with ⟨i, a⟩
      change (⟨i, a⟩ : (j : V) × Fin (m j)) ∉ S_off
      rw [Finset.mem_sigma]
      simp [mem_relSet, OffDiag]
    rw [hEq, Finset.card_insert_of_notMem hxnot, Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    have hsum : ∑ j ∈ relSet (OffDiag R) x.1, m j + m x.1 = ∑ j ∈ relSet R x.1, m j := by
      rw [relSet_offDiag_eq_erase]
      exact Finset.sum_erase_add (relSet R x.1) m (mem_relSet.mpr hrefl)
    omega
  -- Characterize `CRel A' (B' t)`.
  have hC' : ∀ t (x y : V'), CRel A' (B' t) x y ↔ y = x ∨ (x.1 ≠ y.1 ∧ CRel A (B t) x.1 y.1) := by
    intro t x y
    constructor
    · rintro (⟨z, hxz, hzy⟩ | ⟨z, hxz, hzy⟩)
      · rcases hxz with rfl | ⟨h1, hA⟩
        · rcases hzy with rfl | ⟨h2, hB⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h2, (hAB.compatible t).right_sub_cRel hB⟩
        · rcases hzy with rfl | ⟨h2, hB⟩
          · exact Or.inr ⟨h1, (hAB.compatible t).left_sub_cRel hA⟩
          · by_cases hxy : x.1 = y.1
            · exfalso
              rw [← hxy] at hB
              exact h1 (hAB.antisymm t x.1 z.1 hA hB)
            · exact Or.inr ⟨hxy, Or.inl ⟨z.1, hA, hB⟩⟩
      · rcases hxz with rfl | ⟨h1, hB⟩
        · rcases hzy with rfl | ⟨h2, hA⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h2, (hAB.compatible t).left_sub_cRel hA⟩
        · rcases hzy with rfl | ⟨h2, hA⟩
          · exact Or.inr ⟨h1, (hAB.compatible t).right_sub_cRel hB⟩
          · by_cases hxy : x.1 = y.1
            · exfalso
              rw [← hxy] at hA
              exact h1 (hAB.antisymm t z.1 x.1 hA hB).symm
            · exact Or.inr ⟨hxy, Or.inr ⟨z.1, hB, hA⟩⟩
    · rintro (h | ⟨hxy, hC⟩)
      · subst h; exact (hCompat'.compatible t).refl_cRel y
      · have hoff : OffDiag (CRel A (B t)) x.1 y.1 := ⟨hC, hxy⟩
        rcases (hAB.compatible t).offDiag_cRel_iff.mp hoff with ⟨j, ⟨hA, hxj⟩, hB⟩ | ⟨j, ⟨hB, hxj⟩, hA⟩
        · by_cases hjy : j = y.1
          · subst hjy
            exact Or.inl ⟨y, Or.inr ⟨hxj, hA⟩, Or.inl rfl⟩
          · exact Or.inl ⟨⟨j, ⟨0, hm j⟩⟩, Or.inr ⟨hxj, hA⟩, Or.inr ⟨hjy, hB⟩⟩
        · by_cases hjy : j = y.1
          · subst hjy
            exact Or.inr ⟨y, Or.inr ⟨hxj, hB⟩, Or.inl rfl⟩
          · exact Or.inr ⟨⟨j, ⟨0, hm j⟩⟩, Or.inr ⟨hxj, hB⟩, Or.inr ⟨hjy, hA⟩⟩
  obtain ⟨x, hx⟩ := @hk V' _ hNe' A' B' hCompat'
  refine ⟨x.1, ?_⟩
  have hAcard := card_blow A A' x (hAB.reflA x.1) (fun y => by simp [A', eq_comm])
  have hBcard : ∀ t : Fin k, (relSet (B' t) x).card + m x.1 =
      (∑ j ∈ relSet (B t) x.1, m j) + 1 := fun t =>
    card_blow (B t) (B' t) x (hAB.reflB t x.1) (fun y => by simp [B', eq_comm])
  have hCcard : ∀ t : Fin k, (relSet (CRel A' (B' t)) x).card + m x.1 =
      (∑ j ∈ relSet (CRel A (B t)) x.1, m j) + 1 := fun t =>
    card_blow (CRel A (B t)) (CRel A' (B' t)) x ((hAB.compatible t).refl_cRel x.1) (hC' t x)
  have hBsum : (∑ t : Fin k, (relSet (B' t) x).card) + k * m x.1 =
      (∑ t : Fin k, ∑ j ∈ relSet (B t) x.1, m j) + k := by
    have h1 := Finset.sum_congr rfl fun t (_ : t ∈ (Finset.univ : Finset (Fin k))) => hBcard t
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h1
    exact h1
  have hCsum : (∑ t : Fin k, ((relSet (CRel A' (B' t)) x).card + 1)) + k * m x.1 =
      (∑ t : Fin k, ((∑ j ∈ relSet (CRel A (B t)) x.1, m j) + m x.1)) + 2 * k - k * m x.1 := by
    have h1 := Finset.sum_congr rfl fun t (_ : t ∈ (Finset.univ : Finset (Fin k))) => hCcard t
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h1 ⊢
    omega
  have hA_mul : k * (relSet A' x).card + k * m x.1 = k * (∑ j ∈ relSet A x.1, m j) + k := by
    have := congrArg (k * ·) hAcard
    linarith
  have hCsum2 : ∑ t : Fin k, ((relSet (CRel A' (B' t)) x).card + 1) + k * m x.1 =
      (∑ t : Fin k, ∑ j ∈ relSet (CRel A (B t)) x.1, m j) + 2 * k := by
    have h1 := Finset.sum_congr rfl fun t (_ : t ∈ (Finset.univ : Finset (Fin k))) => hCcard t
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h1 ⊢
    omega
  have hRHS : ∑ t : Fin k, ((∑ j ∈ relSet (CRel A (B t)) x.1, m j) + m x.1) =
      (∑ t : Fin k, ∑ j ∈ relSet (CRel A (B t)) x.1, m j) + k * m x.1 := by
    simp [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  omega

/-- CFZ Theorem 1.5 generalized to `k` relations: unweighted `KRelIneq k` implies
`WeightedKRelIneq k` for arbitrary nonnegative real vertex weights `w : V → ℝ`. -/
theorem weighted_kRelIneq_of_kRelIneq {k : ℕ} (hk : KRelIneq k) : WeightedKRelIneq k := by
  classical
  intro V _ _ A B hAB w hw
  by_contra hcon
  push Not at hcon
  -- Strict margin `δ > 0` across all `i ∈ V`.
  let gap : V → ℝ := fun i =>
    ((k : ℝ) * (∑ j ∈ relSet A i, w j) + ∑ t : Fin k, ∑ j ∈ relSet (B t) i, w j) -
    (∑ t : Fin k, ((∑ j ∈ relSet (CRel A (B t)) i, w j) + w i))
  have hgap_pos : ∀ i : V, 0 < gap i := fun i => sub_pos.mpr (hcon i)
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  let δ : ℝ := (Finset.univ.image gap).min' (hne.image gap)
  have hδ_pos : 0 < δ := by
    have hmem : δ ∈ Finset.univ.image gap := Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    rw [← hi]; exact hgap_pos i
  have hδ_le : ∀ i : V, δ ≤ gap i := fun i =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem gap (Finset.mem_univ i))
  -- Choose large `M : ℕ` so rounding `w j` up to `m j / M` perturbs `gap` by `< δ`.
  let Cconst : ℝ := (2 * k + 1 : ℝ) * (Fintype.card V : ℝ) + (k : ℝ) + 1
  have hC_pos : 0 < Cconst := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (Cconst / δ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_trans (div_pos hC_pos hδ_pos) hM
  have hM_nat : 0 < M := Nat.cast_pos.mp hM_pos
  -- Positive integer approximation `m j = ⌊M * w j⌋₊ + 1 > 0`.
  let m : V → ℕ := fun j => Nat.floor ((M : ℝ) * w j) + 1
  have hm_pos : ∀ j, 0 < m j := fun j => Nat.succ_pos _
  have hm_lower : ∀ j, (M : ℝ) * w j < (m j : ℝ) := fun j => by
    simp only [m, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hm_upper : ∀ j, (m j : ℝ) ≤ (M : ℝ) * w j + 1 := fun j => by
    simp only [m, Nat.cast_add, Nat.cast_one]
    have hle : (Nat.floor ((M : ℝ) * w j) : ℝ) ≤ (M : ℝ) * w j :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (hw j))
    linarith
  obtain ⟨i, hi⟩ := nat_weighted_kRelIneq_of_kRelIneq hk V A B hAB m hm_pos
  have hiR : (k : ℝ) * (∑ j ∈ relSet A i, (m j : ℝ)) +
      ∑ t : Fin k, (∑ j ∈ relSet (B t) i, (m j : ℝ)) ≤
      ∑ t : Fin k, ((∑ j ∈ relSet (CRel A (B t)) i, (m j : ℝ)) + (m i : ℝ)) := by
    exact_mod_cast hi
  -- Lower bound LHS using `M * w j ≤ m j`, upper bound RHS using `m j ≤ M * w j + 1`.
  have hA_lb : (M : ℝ) * (∑ j ∈ relSet A i, w j) ≤ ∑ j ∈ relSet A i, (m j : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => le_of_lt (hm_lower j)
  have hB_lb : ∀ t : Fin k,
      (M : ℝ) * (∑ j ∈ relSet (B t) i, w j) ≤ ∑ j ∈ relSet (B t) i, (m j : ℝ) := fun t => by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => le_of_lt (hm_lower j)
  have hC_ub : ∀ t : Fin k,
      ∑ j ∈ relSet (CRel A (B t)) i, (m j : ℝ) ≤
        (M : ℝ) * (∑ j ∈ relSet (CRel A (B t)) i, w j) + (Fintype.card V : ℝ) := fun t => by
    have h1 : ∑ j ∈ relSet (CRel A (B t)) i, (m j : ℝ) ≤
        ∑ j ∈ relSet (CRel A (B t)) i, ((M : ℝ) * w j + 1) :=
      Finset.sum_le_sum fun j _ => hm_upper j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have hcard : ((relSet (CRel A (B t)) i).card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Finset.card_le_univ _
    linarith
  have hLHS : (M : ℝ) * ((k : ℝ) * (∑ j ∈ relSet A i, w j) +
      ∑ t : Fin k, ∑ j ∈ relSet (B t) i, w j) ≤
      (k : ℝ) * (∑ j ∈ relSet A i, (m j : ℝ)) +
      ∑ t : Fin k, ∑ j ∈ relSet (B t) i, (m j : ℝ) := by
    rw [mul_add, ← mul_assoc, mul_comm (M : ℝ) (k : ℝ), mul_assoc]
    refine add_le_add (mul_le_mul_of_nonneg_left hA_lb (Nat.cast_nonneg k)) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => hB_lb t
  have hRHS : ∑ t : Fin k, ((∑ j ∈ relSet (CRel A (B t)) i, (m j : ℝ)) + (m i : ℝ)) ≤
      (M : ℝ) * (∑ t : Fin k, ((∑ j ∈ relSet (CRel A (B t)) i, w j) + w i)) +
      (k : ℝ) * ((Fintype.card V : ℝ) + 1) := by
    have h1 : ∑ t : Fin k, ((∑ j ∈ relSet (CRel A (B t)) i, (m j : ℝ)) + (m i : ℝ)) ≤
        ∑ t : Fin k, (((M : ℝ) * (∑ j ∈ relSet (CRel A (B t)) i, w j) + (Fintype.card V : ℝ)) +
          ((M : ℝ) * w i + 1)) :=
      Finset.sum_le_sum fun t _ => add_le_add (hC_ub t) (hm_upper i)
    calc ∑ t : Fin k, ((∑ j ∈ relSet (CRel A (B t)) i, (m j : ℝ)) + (m i : ℝ))
        ≤ ∑ t : Fin k, ((M : ℝ) * ((∑ j ∈ relSet (CRel A (B t)) i, w j) + w i) +
            ((Fintype.card V : ℝ) + 1)) := by
          refine h1.trans_eq (Finset.sum_congr rfl fun t _ => by ring)
      _ = (M : ℝ) * (∑ t : Fin k, ((∑ j ∈ relSet (CRel A (B t)) i, w j) + w i)) +
            (k : ℝ) * ((Fintype.card V : ℝ) + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
  have hMgap : (M : ℝ) * gap i ≤ (k : ℝ) * ((Fintype.card V : ℝ) + 1) := by
    have hcomb := hLHS.trans (hiR.trans hRHS)
    dsimp only [gap]
    linarith
  have hC_ge : (k : ℝ) * ((Fintype.card V : ℝ) + 1) < Cconst := by
    dsimp only [Cconst]
    have hV : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hMδ : Cconst < (M : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hM
  have hMle : (M : ℝ) * δ ≤ (M : ℝ) * gap i :=
    mul_le_mul_of_nonneg_left (hδ_le i) (le_of_lt hM_pos)
  linarith

end WeightedBlowup

/-! ### Oriented Graphs, Digraphs, Seymour, Sullivan, and Full `CH(q)` / Weighted `SNC_q` -/

/-- A simple directed graph (no loops). -/
structure SimpleDigraph (V : Type*) where
  adj : V → V → Prop
  loopless : ∀ v, ¬ adj v v

/-- An oriented graph: a simple digraph with no directed 2-cycles. -/
structure OrientedGraph (V : Type*) extends SimpleDigraph V where
  asym : ∀ u v, adj u v → ¬ adj v u

namespace OrientedGraph

variable {V : Type} [Fintype V] (D : OrientedGraph V)

noncomputable def outNbr (v : V) : Finset V := by
  classical exact Finset.univ.filter (fun u => D.adj v u)

noncomputable def inNbr (v : V) : Finset V := by
  classical exact Finset.univ.filter (fun u => D.adj u v)

noncomputable def secondOutNbr (v : V) : Finset V := by
  classical exact Finset.univ.filter (fun w => ¬ D.adj v w ∧ ∃ u, D.adj v u ∧ D.adj u w)

lemma not_mem_secondOutNbr_self (v : V) : v ∉ D.secondOutNbr v := by
  classical
  simp only [secondOutNbr, mem_filter, mem_univ, true_and, not_and, not_exists]
  intro _ u hvu huv
  exact D.asym v u hvu huv

/-- CFZ Corollary 1.4: Seymour's Second Neighborhood Conjecture from `TwoRelIneq`. -/
theorem seymour_of_twoRelIneq (hCFZ : TwoRelIneq) [Nonempty V] :
    ∃ v : V, (D.outNbr v).card ≤ (D.secondOutNbr v).card := by
  classical
  let A : V → V → Prop := fun u v => u = v ∨ D.adj u v
  have hCompat : Compatible A A := by
    refine ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, ?_⟩
    rintro u v (rfl | huv) (h | hvu)
    · rfl
    · exact (D.loopless u hvu).elim
    · exact (D.loopless v (h ▸ huv)).elim
    · exact (D.asym u v huv hvu).elim
  obtain ⟨v, hv⟩ := hCFZ V A A hCompat
  refine ⟨v, ?_⟩
  have hA_eq : relSet A v = insert v (D.outNbr v) := by
    ext u; simp [mem_relSet, A, outNbr, eq_comm]
  have hA_card : (relSet A v).card = (D.outNbr v).card + 1 := by
    rw [hA_eq, Finset.card_insert_of_notMem (by simp [outNbr, D.loopless])]
  have hC_sub : relSet (CRel A A) v ⊆ insert v (D.outNbr v ∪ D.secondOutNbr v) := by
    intro w hw
    rw [mem_relSet] at hw
    simp only [mem_insert, mem_union, outNbr, secondOutNbr, mem_filter, mem_univ, true_and]
    by_cases hvw : w = v
    · exact Or.inl hvw
    · right
      by_cases hadj : D.adj v w
      · exact Or.inl hadj
      · right; refine ⟨hadj, ?_⟩
        rcases hw with ⟨u, (rfl | hvu), (rfl | huw)⟩ | ⟨u, (rfl | hvu), (rfl | huw)⟩
        · exact (hvw rfl).elim
        · exact (hadj huw).elim
        · exact (hadj hvu).elim
        · exact ⟨u, hvu, huw⟩
        · exact (hvw rfl).elim
        · exact (hadj huw).elim
        · exact (hadj hvu).elim
        · exact ⟨u, hvu, huw⟩
  have hdisj1 : Disjoint (D.outNbr v) (D.secondOutNbr v) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [outNbr, secondOutNbr, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hw2.1 hw1
  have hv_not : v ∉ D.outNbr v ∪ D.secondOutNbr v := by
    simp [outNbr, D.loopless, D.not_mem_secondOutNbr_self]
  have hC_card : (relSet (CRel A A) v).card ≤ (D.outNbr v).card + (D.secondOutNbr v).card + 1 := by
    calc (relSet (CRel A A) v).card
        ≤ (insert v (D.outNbr v ∪ D.secondOutNbr v)).card := Finset.card_le_card hC_sub
      _ = (D.outNbr v ∪ D.secondOutNbr v).card + 1 := Finset.card_insert_of_notMem hv_not
      _ = (D.outNbr v).card + (D.secondOutNbr v).card + 1 := by rw [Finset.card_union_of_disjoint hdisj1]
  omega

/-- CFZ Corollary 1.6 (and Theorem 1.2 for `w ≡ 1`): Weighted Sullivan's Conjecture
from `WeightedKRelIneq 1`. -/
theorem weighted_sullivan_of_weighted_twoRelIneq (hW : WeightedKRelIneq 1) [Nonempty V]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ v : V, ∑ u ∈ D.inNbr v, w u ≤ ∑ u ∈ D.secondOutNbr v, w u := by
  classical
  let A : V → V → Prop := fun v u => v = u ∨ D.adj u v
  let B : V → V → Prop := fun v u => u ∉ D.outNbr v ∧ u ∉ D.secondOutNbr v
  have hCompat : Compatible A B := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · intro v; exact ⟨by simp [outNbr, D.loopless], D.not_mem_secondOutNbr_self v⟩
    · rintro v u (rfl | huv) ⟨hnot1, _⟩
      · rfl
      · exfalso; exact hnot1 (by simp [outNbr, huv])
  have hclaim : ∀ v x, x ∈ D.outNbr v → ¬ CRel A B v x := by
    intro v x hx hC
    simp only [outNbr, mem_filter, mem_univ, true_and] at hx
    rcases hC with ⟨u, (rfl | huv), ⟨hn1, hn2⟩⟩ | ⟨u, ⟨hn1, hn2⟩, (rfl | hxu)⟩
    · exact hn1 (by simp [outNbr, hx])
    · by_cases hux : D.adj u x
      · exact hn1 (by simp [outNbr, hux])
      · exact hn2 (by simp [secondOutNbr, hux]; exact ⟨v, huv, hx⟩)
    · exact hn1 (by simp [outNbr, hx])
    · by_cases hvu : D.adj v u
      · exact hn1 (by simp [outNbr, hvu])
      · exact hn2 (by simp [secondOutNbr, hvu]; exact ⟨x, hx, hxu⟩)
  obtain ⟨v, hv⟩ := hW V A (fun _ : Fin 1 => B) hCompat.toFamily w hw
  simp only [Nat.cast_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton] at hv
  refine ⟨v, ?_⟩
  have hA_eq : relSet A v = insert v (D.inNbr v) := by
    ext u; simp [mem_relSet, A, inNbr, eq_comm]
  have hA_sum : ∑ u ∈ relSet A v, w u = w v + ∑ u ∈ D.inNbr v, w u := by
    rw [hA_eq, Finset.sum_insert (by simp [inNbr, D.loopless])]
  have hB_sub_C : relSet B v ⊆ relSet (CRel A B) v :=
    relSet_mono (fun _ _ h => hCompat.right_sub_cRel h) v
  have hsdiff_sub : relSet (CRel A B) v \ relSet B v ⊆ D.secondOutNbr v := by
    intro x hx
    simp only [mem_sdiff, mem_relSet, B, not_and_or, not_not] at hx
    rcases hx.2 with hx1 | hx2
    · exact (hclaim v x hx1 hx.1).elim
    · exact hx2
  have hC_minus_B : ∑ u ∈ relSet (CRel A B) v, w u - ∑ u ∈ relSet B v, w u ≤
      ∑ u ∈ D.secondOutNbr v, w u := by
    have hsplit : ∑ u ∈ relSet (CRel A B) v \ relSet B v, w u + ∑ u ∈ relSet B v, w u =
        ∑ u ∈ relSet (CRel A B) v, w u := Finset.sum_sdiff hB_sub_C
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub (fun u _ _ => hw u)
    linarith
  linarith

/-- CFZ Theorem 1.2: Sullivan's Conjecture from `TwoRelIneq`. -/
theorem sullivan_of_twoRelIneq (hCFZ : TwoRelIneq) [Nonempty V] :
    ∃ v : V, (D.inNbr v).card ≤ (D.secondOutNbr v).card := by
  have hW := weighted_kRelIneq_of_kRelIneq (twoRelIneq_iff_kRelIneq_one.mp hCFZ)
  obtain ⟨v, hv⟩ := D.weighted_sullivan_of_weighted_twoRelIneq hW (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hv
  exact ⟨v, by exact_mod_cast hv⟩

end OrientedGraph

/-! ### Full Unrestricted `CH(q)` and Weighted `SNC_q` (All `q ≥ 2`) from `KRelIneq (q - 1)` -/

section CaccettaHaggkvist

variable {V : Type}

/-- `m`-step reflexive reachability `A^m` for a reflexive relation `A`. -/
def RelPow (A : V → V → Prop) : ℕ → V → V → Prop
  | 0 => fun i j => i = j
  | m + 1 => CompRel (RelPow A m) A

lemma relPow_refl {A : V → V → Prop} (hA : ∀ i, A i i) : ∀ m i, RelPow A m i i
  | 0, _ => rfl
  | m + 1, i => ⟨i, relPow_refl hA m i, hA i⟩

lemma relPow_one {A : V → V → Prop} (i j : V) : RelPow A 1 i j ↔ A i j := by
  simp [RelPow, CompRel]

lemma relPow_comp_right {A : V → V → Prop} (m : ℕ) :
    CompRel (RelPow A m) A = RelPow A (m + 1) := rfl

lemma relPow_comp_left {A : V → V → Prop} :
    ∀ m i k, CompRel A (RelPow A m) i k ↔ RelPow A (m + 1) i k
  | 0, i, k => by simp [RelPow, CompRel]
  | m + 1, i, k => by
    constructor
    · rintro ⟨j, hij, ⟨l, hjl, hlk⟩⟩
      exact ⟨l, (relPow_comp_left m i l).mp ⟨j, hij, hjl⟩, hlk⟩
    · rintro ⟨l, hil, hlk⟩
      rcases (relPow_comp_left m i l).mpr hil with ⟨j, hij, hjl⟩
      exact ⟨j, hij, ⟨l, hjl, hlk⟩⟩

lemma cRel_relPow {A : V → V → Prop} (m : ℕ) (i k : V) :
    CRel A (RelPow A m) i k ↔ RelPow A (m + 1) i k := by
  simp only [CRel, relPow_comp_left, relPow_comp_right, or_self]

lemma relPow_mono_step {A : V → V → Prop} (hA : ∀ i, A i i) {m : ℕ} {i j : V}
    (h : RelPow A m i j) : RelPow A (m + 1) i j :=
  ⟨j, h, hA j⟩

lemma relPow_mono {A : V → V → Prop} (hA : ∀ i, A i i) {a b : ℕ} (hab : a ≤ b) {i j : V}
    (h : RelPow A a i j) : RelPow A b i j := by
  induction hab with
  | refl => exact h
  | step _ ih => exact relPow_mono_step hA ih

/-- Closed adjacency relation `A(u, v) ↔ u = v ∨ D.adj u v` of a simple digraph `D`. -/
def SimpleDigraph.closedAdj (D : SimpleDigraph V) : V → V → Prop :=
  fun u v => u = v ∨ D.adj u v

/-- A simple digraph `D` is `C_q`-free (has girth `> q`) if `A` and `A^{q-1}` are compatible,
equivalently no directed arc `u → v` closes a directed walk of length `≤ q - 1` back to `u`. -/
def SimpleDigraph.IsGirthGt (D : SimpleDigraph V) (q : ℕ) : Prop :=
  ∀ u v : V, D.adj u v → ¬ RelPow D.closedAdj (q - 1) v u

lemma SimpleDigraph.compatFamily_relPow (D : SimpleDigraph V) {q : ℕ} (_hq : 2 ≤ q)
    (hg : D.IsGirthGt q) :
    CompatFamily D.closedAdj (fun t : Fin (q - 1) => RelPow D.closedAdj (t.val + 1)) := by
  have hrefl : ∀ i, D.closedAdj i i := fun _ => Or.inl rfl
  refine ⟨hrefl, fun t i => relPow_refl hrefl (t.val + 1) i, ?_⟩
  rintro t i j (rfl | hij) hji
  · rfl
  · exfalso
    have hle : t.val + 1 ≤ q - 1 := t.isLt
    exact hg i j hij (relPow_mono hrefl hle hji)

/-- Weighted `SNC_q` for all `q ≥ 2` deduced unconditionally from `KRelIneq (q - 1)`:
for any `C_q`-free digraph `D` and nonnegative weights `w : V → ℝ`, there exists `v ∈ V` with
`q * w(N^+[v]) ≤ w(N^{≤q}[v]) + (q - 1) * w(v)`. -/
theorem weighted_snc_q_of_kRelIneq {q : ℕ} (hq : 2 ≤ q) (hK : KRelIneq (q - 1))
    [Fintype V] [Nonempty V] (D : SimpleDigraph V) (hg : D.IsGirthGt q)
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ v : V,
      (q : ℝ) * (∑ j ∈ relSet D.closedAdj v, w j) ≤
      (∑ j ∈ relSet (RelPow D.closedAdj q) v, w j) + ((q - 1 : ℕ) : ℝ) * w v := by
  classical
  let k := q - 1
  have hqk : k + 1 = q := Nat.sub_add_cancel (by omega)
  have hW := weighted_kRelIneq_of_kRelIneq hK
  let B : Fin k → V → V → Prop := fun t => RelPow D.closedAdj (t.val + 1)
  obtain ⟨v, hv⟩ := hW V D.closedAdj B (D.compatFamily_relPow hq hg) w hw
  refine ⟨v, ?_⟩
  let f : ℕ → ℝ := fun m => ∑ j ∈ relSet (RelPow D.closedAdj m) v, w j
  have hf1 : f 1 = ∑ j ∈ relSet D.closedAdj v, w j := by
    simp only [f]
    congr 1; ext j; simp [mem_relSet, relPow_one]
  have hCeq : ∀ t : Fin k, ∑ j ∈ relSet (CRel D.closedAdj (B t)) v, w j = f (t.val + 2) := fun t => by
    simp only [f, B]
    congr 1; ext j; simp [mem_relSet, cRel_relPow]
  have hBeq : ∀ t : Fin k, ∑ j ∈ relSet (B t) v, w j = f (t.val + 1) := fun _ => rfl
  -- Telescoping sum: `∑_{t < k} (f (t + 2) - f (t + 1)) = f (k + 1) - f 1`.
  have htelesc : (∑ t : Fin (q - 1), f (t.val + 2)) - (∑ t : Fin (q - 1), f (t.val + 1)) =
      f (k + 1) - f 1 := by
    rw [← Finset.sum_sub_distrib]
    have hfin : ∑ t : Fin (q - 1), (f (t.val + 2) - f (t.val + 1)) =
        ∑ m ∈ Finset.range (q - 1), (f ((m + 1) + 1) - f (m + 1)) :=
      Fin.sum_univ_eq_sum_range (fun m => f (m + 2) - f (m + 1)) (q - 1)
    rw [hfin, Finset.sum_range_sub (fun m => f (m + 1)) (q - 1)]
  simp only [hCeq, hBeq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hv
  have hfq : f (k + 1) = ∑ j ∈ relSet (RelPow D.closedAdj q) v, w j := by rw [hqk]
  have hk_eq : ((q - 1 : ℕ) : ℝ) = (k : ℝ) := rfl
  have hqR : (q : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hqk.symm
  rw [hk_eq] at hv ⊢
  rw [hqR, add_mul, one_mul]
  linarith

/-- Out-neighborhood Finset `N^+(v)` of a simple digraph `D`. -/
noncomputable def SimpleDigraph.outNbr [Fintype V] (D : SimpleDigraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter (fun u => D.adj v u)

/-- Full Unrestricted Caccetta–Häggkvist Conjecture `CH(q)` for all `q ≥ 2` deduced
unconditionally from `KRelIneq (q - 1)`: every `C_q`-free digraph on `n ≥ 1` vertices has a
vertex `v` with `q * d^+(v) < n`. -/
theorem ch_q_of_kRelIneq {q : ℕ} (hq : 2 ≤ q) (hK : KRelIneq (q - 1))
    [Fintype V] [Nonempty V] (D : SimpleDigraph V) (hg : D.IsGirthGt q) :
    ∃ v : V, q * (D.outNbr v).card < Fintype.card V := by
  classical
  obtain ⟨v, hv⟩ := weighted_snc_q_of_kRelIneq hq hK D hg (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  refine ⟨v, ?_⟩
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hv
  have hclosed : relSet D.closedAdj v = insert v (D.outNbr v) := by
    ext u; simp [mem_relSet, SimpleDigraph.closedAdj, SimpleDigraph.outNbr, eq_comm]
  have hcard_closed : (relSet D.closedAdj v).card = (D.outNbr v).card + 1 := by
    rw [hclosed, Finset.card_insert_of_notMem (by simp [SimpleDigraph.outNbr, D.loopless])]
  have hAq_le : ((relSet (RelPow D.closedAdj q) v).card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_le_univ _
  have hv_nat : q * ((D.outNbr v).card + 1) ≤ Fintype.card V + (q - 1) := by
    have hv' : (q : ℝ) * (((D.outNbr v).card + 1 : ℕ) : ℝ) ≤
        (Fintype.card V : ℝ) + ((q - 1 : ℕ) : ℝ) := by
      rw [← hcard_closed]; linarith
    exact_mod_cast hv'
  rw [mul_add, mul_one] at hv_nat
  omega

end CaccettaHaggkvist

end LeanCH.CFZ
