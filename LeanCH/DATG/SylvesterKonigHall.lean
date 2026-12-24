/-
  LeanCH/DATG/SylvesterKonigHall.lean
  Stage `§5.18` (Cycle 1) Pure-`CH`-Closure Modular Leaf Module #1:
  - **Lemma 1 (Unique-Monomial Leibniz & König–Hall Rank Lemma — `Cycle 1 Gap A`):**
    `genericMat`, `HasMatchingRank`, `generic_matrix_det_ne_zero_iff_matching`,
    `generic_matrix_hasMatchingRank`, `generic_matrix_supp` (arbitrary field `𝕜`,
    arbitrary characteristic, both identity and generic diagonal indeterminates,
    untied or tied `X = Y`).
  - **Theorem 1(a) (Exact Full-Support Generic König–Hall Support-Cut Identity — `Cycle 1 Gap A`):**
    `konig_hall_full_support_cut_identity` and `konig_hall_full_support_cut_lower_bound`.
  - **Theorem 2 (Unconditional All-Rank Gap A Closure — `Cycle 1 Gap A`):**
    `eulerian_sylvester_overlap_defect_primal`, `eulerian_sylvester_overlap_defect_bound`,
    `eulerian_sylvester_near_disjoint_impossible`,
    `eulerian_sylvester_disjoint_support_impossible`,
    `eulerian_sylvester_overlap_sum_ge_four`, and
    `eulerian_generic_sylvester_disjoint_support_impossible`.
  - **Theorem 3 (All-Rank Reachability-Refined König–Hall Overlap Exclusion — `Cycle 1 Gap B`):**
    `OrientedDigraph.reachIn`, `eulerian_sylvester_reach_cut_primal`,
    `eulerian_sylvester_reach_cut_dual`, `eulerian_sylvester_reachability_refined_exclusion`,
    and `eulerian_sylvester_qfree_escape_has_long_cycle`.
  - **Theorem 4 (All-Rank `QFree(q)` Complete-Flag Overlap Classification — `Cycle 1 Gap B Thm 2`):**
    `qfree_overlap_nonspanning` and `qfree_overlap_complete_flag`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.ClosureReductions

open scoped BigOperators Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.18A. König–Hall Support-Cut Identity, Unconditional All-Rank Gap A
            Closure, Reachability-Refined Exclusion, & Complete-Flag Overlap
    ========================================================================== -/

/-! ### Basic Digraph & Support Definitions -/

lemma OrientedDigraph.rev_isEulerian {n : ℕ} {G : OrientedDigraph n} (hEul : G.IsEulerian) :
    G.rev.IsEulerian :=
  fun v => (hEul v).symm

/-- Exterior in-boundary `∂^- S = {v ∈ V \ S : ∃ u ∈ S, v → u}`. -/
def OrientedDigraph.extInBdry {n : ℕ} (G : OrientedDigraph n) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter fun v => v ∉ S ∧ ∃ u ∈ S, G.adj v u = true

/-- Exterior out-boundary `∂^+ S = {v ∈ V \ S : ∃ u ∈ S, u → v}`. -/
def OrientedDigraph.extOutBdry {n : ℕ} (G : OrientedDigraph n) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  G.rev.extInBdry S

lemma OrientedDigraph.disjoint_extInBdry {n : ℕ} (G : OrientedDigraph n) (S : Finset (Fin n)) :
    Disjoint S (G.extInBdry S) :=
  Finset.disjoint_right.mpr fun _ hv => (Finset.mem_filter.mp hv).2.1

/-- Forward reachability inside an induced vertex set `T` starting from `S0`. -/
noncomputable def OrientedDigraph.reachIn {n : ℕ} (G : OrientedDigraph n)
    (T S0 : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v =>
    v ∈ T ∧ ∃ u ∈ S0, Relation.ReflTransGen (fun a b => a ∈ T ∧ b ∈ T ∧ G.adj a b = true) u v

lemma OrientedDigraph.reachIn_subset {n : ℕ} (G : OrientedDigraph n) (T S0 : Finset (Fin n)) :
    G.reachIn T S0 ⊆ T :=
  fun _ hv => (Finset.mem_filter.mp hv).2.1

lemma OrientedDigraph.inter_subset_reachIn {n : ℕ} (G : OrientedDigraph n) (T S0 : Finset (Fin n)) :
    T ∩ S0 ⊆ G.reachIn T S0 := fun v hv =>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hv).1, v,
    (Finset.mem_inter.mp hv).2, Relation.ReflTransGen.refl⟩

lemma OrientedDigraph.reachIn_outClosed {n : ℕ} (G : OrientedDigraph n) (T S0 : Finset (Fin n))
    {u v : Fin n} (hu : u ∈ G.reachIn T S0) (hv : v ∈ T) (huv : G.adj u v = true) :
    v ∈ G.reachIn T S0 := by
  obtain ⟨huT, s, hs0, hrt⟩ := (Finset.mem_filter.mp hu).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, s, hs0,
    Relation.ReflTransGen.tail hrt ⟨huT, hv, huv⟩⟩

/-- Support of a vector `v : Fin n → L`. -/
noncomputable def vecSupp {n : ℕ} {L : Type*} [Zero L] (v : Fin n → L) : Finset (Fin n) :=
  Finset.univ.filter fun i => v i ≠ 0

/-- Row support of a matrix `Z : Matrix (Fin n) (Fin n) L`. -/
noncomputable def rowSupp {n : ℕ} {L : Type*} [Zero L] (Z : Matrix (Fin n) (Fin n) L) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ j : Fin n, Z i j ≠ 0

/-- Column support of a matrix `Z : Matrix (Fin n) (Fin n) L`. -/
noncomputable def colSupp {n : ℕ} {L : Type*} [Zero L] (Z : Matrix (Fin n) (Fin n) L) :
    Finset (Fin n) :=
  Finset.univ.filter fun j => ∃ i : Fin n, Z i j ≠ 0

lemma mem_vecSupp {n : ℕ} {L : Type*} [Zero L] {v : Fin n → L} {i : Fin n} :
    i ∈ vecSupp v ↔ v i ≠ 0 := by
  simp [vecSupp]

lemma rowSupp_transpose {n : ℕ} {L : Type*} [Zero L] (Z : Matrix (Fin n) (Fin n) L) :
    rowSupp Z.transpose = colSupp Z := by
  ext i
  unfold rowSupp colSupp
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [Matrix.transpose_apply]

lemma colSupp_transpose {n : ℕ} {L : Type*} [Zero L] (Z : Matrix (Fin n) (Fin n) L) :
    colSupp Z.transpose = rowSupp Z := by
  ext i
  unfold rowSupp colSupp
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [Matrix.transpose_apply]

/-- Cut balance on any Eulerian digraph: `e(T, Tᶜ) = e(Tᶜ, T)`. -/
private lemma eulerian_cut_eq {n : ℕ} (G : OrientedDigraph n) (hEul : G.IsEulerian)
    (T : Finset (Fin n)) :
    ∑ a ∈ T, ∑ b ∈ Tᶜ, (if G.adj a b = true then 1 else 0) =
      ∑ b ∈ Tᶜ, ∑ a ∈ T, (if G.adj b a = true then 1 else 0) := by
  have hdeg : ∑ a ∈ T, (G.outNbrs a).card = ∑ a ∈ T, (G.inNbrs a).card :=
    Finset.sum_congr rfl fun a _ => hEul a
  have ho : ∑ a ∈ T, (G.outNbrs a).card =
      (∑ a ∈ T, ∑ b ∈ T, if G.adj a b = true then 1 else 0) +
      ∑ a ∈ T, ∑ b ∈ Tᶜ, if G.adj a b = true then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [OrientedDigraph.outNbrs, Finset.card_filter, ← Finset.sum_add_sum_compl T]
  have hi : ∑ a ∈ T, (G.inNbrs a).card =
      (∑ a ∈ T, ∑ b ∈ T, if G.adj b a = true then 1 else 0) +
      ∑ a ∈ T, ∑ b ∈ Tᶜ, if G.adj b a = true then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [OrientedDigraph.inNbrs, Finset.card_filter, ← Finset.sum_add_sum_compl T]
  have hTT : ∑ a ∈ T, ∑ b ∈ T, (if G.adj a b = true then 1 else 0) =
      ∑ a ∈ T, ∑ b ∈ T, (if G.adj b a = true then 1 else 0) := Finset.sum_comm
  have hTC : ∑ a ∈ T, ∑ b ∈ Tᶜ, (if G.adj b a = true then 1 else 0) =
      ∑ b ∈ Tᶜ, ∑ a ∈ T, (if G.adj b a = true then 1 else 0) := Finset.sum_comm
  omega

/-! ### Part 1 — Lemma 1: Unique-Monomial Leibniz & König–Hall Rank Lemma -/

/-- Generic matrix supported on `diag ∪ A(G)` over `MvPolynomial (Fin n × Fin n) 𝕜`.
    When `diagVar = false`, diagonals are `1`; when `diagVar = true`, diagonals are
    independent indeterminates `X (i, i)`. -/
noncomputable def genericMat {n : ℕ} (G : OrientedDigraph n) (𝕜 : Type*) [CommRing 𝕜]
    (diagVar : Bool) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) 𝕜) :=
  Matrix.of fun i j =>
    if i = j then (if diagVar then MvPolynomial.X (i, i) else 1)
    else if G.adj i j = true then MvPolynomial.X (i, j)
    else 0

lemma genericMat_supp {n : ℕ} (G : OrientedDigraph n) (𝕜 L : Type*) [CommRing 𝕜] [CommRing L]
    (diagVar : Bool) (φ : MvPolynomial (Fin n × Fin n) 𝕜 →+* L)
    (i j : Fin n) (hne : i ≠ j) (hadj : G.adj i j = false) :
    ((genericMat G 𝕜 diagVar).map φ) i j = 0 := by
  simp [genericMat, hne, hadj]

/-- Matching-rank condition on `X`: every `k × k` submatrix whose bipartite support graph
    `w = u ∨ G.adj w u` contains a perfect matching is nonsingular. -/
def HasMatchingRank {n : ℕ} {L : Type*} [Field L] (G : OrientedDigraph n)
    (X : Matrix (Fin n) (Fin n) L) : Prop :=
  ∀ (k : ℕ) (row col : Fin k → Fin n),
    Function.Injective row → Function.Injective col →
    (∃ σ : Equiv.Perm (Fin k), ∀ a : Fin k, row (σ a) = col a ∨ G.adj (row (σ a)) (col a) = true) →
    (X.submatrix row col).det ≠ 0

lemma HasMatchingRank.rev_transpose {n : ℕ} {L : Type*} [Field L] {G : OrientedDigraph n}
    {X : Matrix (Fin n) (Fin n) L} (hX : HasMatchingRank G X) :
    HasMatchingRank G.rev X.transpose := by
  intro k row col hrow hcol ⟨σ, hσ⟩
  have heq : (X.transpose.submatrix row col).det = (X.submatrix col row).det := by
    rw [← Matrix.det_transpose]
    congr 1
  rw [heq]
  refine hX k col row hcol hrow ⟨σ⁻¹, fun a => ?_⟩
  have h := hσ (σ⁻¹ a)
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
  rcases h with h1 | h2
  · exact Or.inl h1.symm
  · exact Or.inr h2

/-- **Lemma 1 (`Cycle 1 Gap A`, Unique-Monomial Leibniz Lemma):**
    Over ANY field `𝕜` of ANY characteristic, with either identity diagonals (`diagVar = false`)
    or independent diagonal indeterminates (`diagVar = true`), a `k × k` submatrix of `genericMat`
    has nonzero determinant iff its bipartite support graph contains a perfect matching! -/
theorem generic_matrix_det_ne_zero_iff_matching {n : ℕ} (G : OrientedDigraph n)
    (𝕜 : Type*) [Field 𝕜] (diagVar : Bool) (k : ℕ) (row col : Fin k → Fin n)
    (hrow : Function.Injective row) (hcol : Function.Injective col) :
    ((genericMat G 𝕜 diagVar).submatrix row col).det ≠ 0 ↔
      ∃ σ : Equiv.Perm (Fin k), ∀ a : Fin k,
        row (σ a) = col a ∨ G.adj (row (σ a)) (col a) = true := by
  let M := (genericMat G 𝕜 diagVar).submatrix row col
  let supp : Fin n → Fin n → Prop := fun i j => i = j ∨ G.adj i j = true
  let expEntry : Fin n → Fin n → ((Fin n × Fin n) →₀ ℕ) := fun i j =>
    if i = j then (if diagVar then Finsupp.single (i, i) 1 else 0)
    else Finsupp.single (i, j) 1
  have hentry_eq : ∀ i j, supp i j →
      genericMat G 𝕜 diagVar i j = MvPolynomial.monomial (expEntry i j) (1 : 𝕜) := by
    intro i j hs
    dsimp only [genericMat, Matrix.of_apply, expEntry]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      cases diagVar <;> simp [MvPolynomial.X, MvPolynomial.monomial_zero']
    · have hadj : G.adj i j = true := hs.resolve_left hij
      simp [hij, hadj, MvPolynomial.X]
  have hentry_zero : ∀ i j, ¬supp i j → genericMat G 𝕜 diagVar i j = 0 := by
    intro i j hns
    dsimp only [supp] at hns
    push Not at hns
    dsimp only [genericMat, Matrix.of_apply]
    simp [hns.1, hns.2]
  constructor
  · intro hdet
    rw [Matrix.det_apply] at hdet
    by_contra hno
    push Not at hno
    apply hdet
    refine Finset.sum_eq_zero fun σ _ => ?_
    obtain ⟨a, ha⟩ := hno σ
    have hprod0 : ∏ i : Fin k, M (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (hentry_zero _ _ (by simpa [supp] using ha))
    change Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i = 0
    rw [hprod0, smul_zero]
  · rintro ⟨σ0, hσ0⟩
    let d : (Fin n × Fin n) →₀ ℕ := ∑ a : Fin k, expEntry (row (σ0 a)) (col a)
    have hterm_coeff : ∀ σ : Equiv.Perm (Fin k),
        (∏ a : Fin k, M (σ a) a).coeff d = if σ = σ0 then 1 else 0 := by
      intro σ
      by_cases hmatch : ∀ a : Fin k, supp (row (σ a)) (col a)
      · have hprod : ∏ a : Fin k, M (σ a) a =
            MvPolynomial.monomial (∑ a : Fin k, expEntry (row (σ a)) (col a)) (1 : 𝕜) := by
          have h1 : ∀ a : Fin k, M (σ a) a =
              MvPolynomial.monomial (expEntry (row (σ a)) (col a)) (1 : 𝕜) :=
            fun a => hentry_eq (row (σ a)) (col a) (hmatch a)
          calc ∏ a : Fin k, M (σ a) a
              = ∏ a : Fin k, MvPolynomial.monomial (expEntry (row (σ a)) (col a)) (1 : 𝕜) :=
                  Finset.prod_congr rfl fun a _ => h1 a
            _ = MvPolynomial.monomial (∑ a : Fin k, expEntry (row (σ a)) (col a))
                  (∏ _a : Fin k, (1 : 𝕜)) := by
                  induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
                  | empty => simp [MvPolynomial.monomial_zero']
                  | cons a s ha ih =>
                      rw [Finset.prod_cons, Finset.sum_cons, Finset.prod_cons, ih,
                        MvPolynomial.monomial_mul_monomial, one_mul]
            _ = _ := by simp
        rw [hprod, MvPolynomial.coeff_monomial]
        have hiff : (∑ a : Fin k, expEntry (row (σ a)) (col a)) = d ↔ σ = σ0 := by
          constructor
          · intro heq
            have hne_imp : ∀ (τ₁ τ₂ : Equiv.Perm (Fin k)),
                (∑ a : Fin k, expEntry (row (τ₁ a)) (col a)) =
                (∑ a : Fin k, expEntry (row (τ₂ a)) (col a)) →
                ∀ a : Fin k, row (τ₁ a) ≠ col a → τ₁ a = τ₂ a := by
              intro τ₁ τ₂ hsum a hne
              let p : Fin n × Fin n := (row (τ₁ a), col a)
              have hpos1 : 1 ≤ (∑ x : Fin k, expEntry (row (τ₁ x)) (col x)) p := by
                rw [Finsupp.finsetSum_apply]
                refine le_trans ?_ (Finset.single_le_sum
                  (f := fun x => expEntry (row (τ₁ x)) (col x) p)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
                simp [expEntry, hne, p]
              have hpos2 : 0 < (∑ x : Fin k, expEntry (row (τ₂ x)) (col x)) p := by
                rw [← hsum]; omega
              rw [Finsupp.finsetSum_apply] at hpos2
              obtain ⟨b, _, hb⟩ : ∃ b ∈ Finset.univ, 0 < expEntry (row (τ₂ b)) (col b) p := by
                by_contra hall; push Not at hall
                have : ∑ x : Fin k, expEntry (row (τ₂ x)) (col x) p = 0 :=
                  Finset.sum_eq_zero fun x hx => Nat.le_zero.mp (hall x hx)
                omega
              have hpair : (row (τ₂ b), col b) = p := by
                dsimp only [expEntry] at hb
                by_cases hbe : row (τ₂ b) = col b
                · rw [ite_eq_left hbe] at hb
                  cases diagVar
                  · simp at hb
                  · simp only [↓reduceIte, Finsupp.single_apply] at hb
                    by_contra hne'; rw [← hbe] at hne'; rw [ite_eq_right hne'] at hb; omega
                · rw [ite_eq_right hbe, Finsupp.single_apply] at hb
                  by_contra hne'; rw [ite_eq_right hne'] at hb; omega
              have hba : b = a := hcol (congrArg Prod.snd hpair)
              subst hba
              exact hrow (congrArg Prod.fst hpair).symm
            apply Equiv.ext; intro a
            by_cases h1 : row (σ a) ≠ col a
            · exact hne_imp σ σ0 heq a h1
            · push Not at h1
              by_cases h2 : row (σ0 a) ≠ col a
              · exact (hne_imp σ0 σ heq.symm a h2).symm
              · push Not at h2
                exact hrow (h1.trans h2.symm)
          · rintro rfl; rfl
        simp only [hiff]
      · push Not at hmatch
        obtain ⟨a, ha⟩ := hmatch
        have hne : σ ≠ σ0 := fun heq => by subst heq; exact ha (hσ0 a)
        have hprod0 : ∏ x : Fin k, M (σ x) x = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a) (hentry_zero _ _ ha)
        rw [hprod0, ite_eq_right hne, AddMonoidAlgebra.coeff_zero]; rfl
    intro hdet0
    have hc : M.det.coeff d = 0 := by rw [hdet0, AddMonoidAlgebra.coeff_zero]; rfl
    rw [Matrix.det_apply, MvPolynomial.coeff_sum] at hc
    have hsum_eq : ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ • ∏ a : Fin k, M (σ a) a).coeff d =
        ((Equiv.Perm.sign σ0 : ℤ) : 𝕜) := by
      rw [Finset.sum_eq_single_of_mem σ0 (Finset.mem_univ σ0)]
      · rw [Units.smul_def, MvPolynomial.coeff_smul, hterm_coeff σ0]
        simp
      · intro σ _ hne
        rw [Units.smul_def, MvPolynomial.coeff_smul, hterm_coeff σ]
        simp [hne]
    rw [hsum_eq] at hc
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ0) with h1 | h1 <;> rw [h1] at hc <;> simp at hc

/-- Any injective embedding `φ : MvPolynomial (Fin n × Fin n) 𝕜 →+* L` into a field `L`
    sends `genericMat G 𝕜 diagVar` to a matrix satisfying `HasMatchingRank G`. -/
theorem generic_matrix_hasMatchingRank {n : ℕ} (G : OrientedDigraph n)
    (𝕜 L : Type*) [Field 𝕜] [Field L] (diagVar : Bool)
    (φ : MvPolynomial (Fin n × Fin n) 𝕜 →+* L) (hφ : Function.Injective φ) :
    HasMatchingRank G ((genericMat G 𝕜 diagVar).map φ) := by
  intro k row col hrow hcol hmatch hdet0
  have hmap_det : φ ((genericMat G 𝕜 diagVar).submatrix row col).det =
      (((genericMat G 𝕜 diagVar).map φ).submatrix row col).det := by
    rw [RingHom.map_det]; congr 1
  have h0 : ((genericMat G 𝕜 diagVar).submatrix row col).det = 0 :=
    hφ (by rw [hmap_det, hdet0, map_zero])
  exact ((generic_matrix_det_ne_zero_iff_matching G 𝕜 diagVar k row col hrow hcol).mpr hmatch) h0

/-- Helper: Hall's condition from `T` to `W` implies `X[W, T]` has injective `mulVec`. -/
private lemma mulVec_injective_of_hall {n : ℕ} {L : Type*} [Field L] {G : OrientedDigraph n}
    {X : Matrix (Fin n) (Fin n) L} (hX : HasMatchingRank G X)
    (W T : Finset (Fin n))
    (hhall : ∀ S ⊆ T, S.card ≤ (S.biUnion fun u => W.filter fun w => w = u ∨ G.adj w u = true).card) :
    Function.Injective (X.submatrix (Subtype.val : ↥W → Fin n) (Subtype.val : ↥T → Fin n)).mulVec := by
  let nbr : ↥T → Finset (Fin n) := fun u => W.filter fun w => w = u.val ∨ G.adj w u.val = true
  have hhall' : ∀ s : Finset ↥T, s.card ≤ (s.biUnion nbr).card := by
    intro s
    have hsub : s.image Subtype.val ⊆ T := fun x hx => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact u.property
    have h := hhall (s.image Subtype.val) hsub
    rw [Finset.card_image_of_injective s Subtype.val_injective] at h
    have hbi : (s.image Subtype.val).biUnion (fun u => W.filter fun w => w = u ∨ G.adj w u = true) =
        s.biUnion nbr := by ext w; simp [nbr]
    rwa [hbi] at h
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hhall'
  let eT : Fin T.card ≃ ↥T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let row : Fin T.card → Fin n := fun a => f (eT a)
  let col : Fin T.card → Fin n := fun a => (eT a).val
  have hdet : (X.submatrix row col).det ≠ 0 :=
    hX T.card row col (hf_inj.comp eT.injective) (Subtype.val_injective.comp eT.injective)
      ⟨1, fun a => (Finset.mem_filter.mp (hf_mem (eT a))).2⟩
  intro v1 v2 heq
  have hsub0 : (X.submatrix (Subtype.val : ↥W → Fin n) (Subtype.val : ↥T → Fin n)).mulVec (v1 - v2) = 0 := by
    rw [Matrix.mulVec_sub, heq, sub_self]
  let wv : Fin T.card → L := fun a => (v1 - v2) (eT a)
  have hsq0 : (X.submatrix row col).mulVec wv = 0 := by
    ext a
    have haW : f (eT a) ∈ W := (Finset.mem_filter.mp (hf_mem (eT a))).1
    have hrow0 := congrFun hsub0 ⟨f (eT a), haW⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at hrow0 ⊢
    rw [← hrow0]
    exact Equiv.sum_comp eT (fun u : ↥T => X (f (eT a)) u.val * (v1 - v2) u)
  have hwv0 : wv = 0 := by
    have hunit : IsUnit (X.submatrix row col).det := isUnit_iff_ne_zero.mpr hdet
    have h1 := congrArg (X.submatrix row col)⁻¹.mulVec hsq0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  ext u
  have hu := congrFun hwv0 (eT.symm u)
  simp only [wv, eT.apply_symm_apply, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hu
  exact hu

/-- Helper: Hall's condition from `W` to `T` implies `X[W, T]` has surjective `mulVec`. -/
private lemma mulVec_surjective_of_hall {n : ℕ} {L : Type*} [Field L] {G : OrientedDigraph n}
    {X : Matrix (Fin n) (Fin n) L} (hX : HasMatchingRank G X)
    (W T : Finset (Fin n))
    (hhall : ∀ U ⊆ W, U.card ≤ (U.biUnion fun w => T.filter fun u => w = u ∨ G.adj w u = true).card) :
    Function.Surjective (X.submatrix (Subtype.val : ↥W → Fin n) (Subtype.val : ↥T → Fin n)).mulVec := by
  let nbr : ↥W → Finset (Fin n) := fun w => T.filter fun u => w.val = u ∨ G.adj w.val u = true
  have hhall' : ∀ s : Finset ↥W, s.card ≤ (s.biUnion nbr).card := by
    intro s
    have hsub : s.image Subtype.val ⊆ W := fun x hx => by
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx; exact w.property
    have h := hhall (s.image Subtype.val) hsub
    rw [Finset.card_image_of_injective s Subtype.val_injective] at h
    have hbi : (s.image Subtype.val).biUnion (fun w => T.filter fun u => w = u ∨ G.adj w u = true) =
        s.biUnion nbr := by ext u; simp [nbr]
    rwa [hbi] at h
  obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hhall'
  let eW : Fin W.card ≃ ↥W := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
  let row : Fin W.card → Fin n := fun a => (eW a).val
  let col : Fin W.card → Fin n := fun a => g (eW a)
  have hdet : (X.submatrix row col).det ≠ 0 :=
    hX W.card row col (Subtype.val_injective.comp eW.injective) (hg_inj.comp eW.injective)
      ⟨1, fun a => (Finset.mem_filter.mp (hg_mem (eW a))).2⟩
  have hunit : IsUnit (X.submatrix row col).det := isUnit_iff_ne_zero.mpr hdet
  intro y
  let z : Fin W.card → L := (X.submatrix row col)⁻¹.mulVec (fun a => y (eW a))
  let v : ↥T → L := fun u =>
    if h : ∃ a : Fin W.card, col a = u.val then z h.choose else 0
  refine ⟨v, ?_⟩
  ext w
  let a0 := eW.symm w
  have hsum : (X.submatrix (Subtype.val : ↥W → Fin n) (Subtype.val : ↥T → Fin n)).mulVec v w =
      (X.submatrix row col).mulVec z a0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    have hcol_mem : ∀ a : Fin W.card, col a ∈ T := fun a => (Finset.mem_filter.mp (hg_mem (eW a))).1
    let emb : Fin W.card → ↥T := fun a => ⟨col a, hcol_mem a⟩
    have hemb_inj : Function.Injective emb := fun a b h =>
      hg_inj.comp eW.injective (congrArg Subtype.val h)
    have hsupp : ∑ u : ↥T, X w.val u.val * v u = ∑ a : Fin W.card, X w.val (col a) * z a := by
      calc ∑ u : ↥T, X w.val u.val * v u
          = ∑ u ∈ Finset.univ.image emb, X w.val u.val * v u := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
              have hno : ¬∃ a : Fin W.card, col a = u.val := fun ⟨a, ha⟩ =>
                hu (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, Subtype.ext ha⟩)
              simp [v, hno]
        _ = ∑ a : Fin W.card, X w.val (col a) * v (emb a) :=
              Finset.sum_image fun _ _ _ _ h => hemb_inj h
        _ = ∑ a : Fin W.card, X w.val (col a) * z a := Finset.sum_congr rfl fun a _ => by
              have hex : ∃ b : Fin W.card, col b = (emb a).val := ⟨a, rfl⟩
              have hch : hex.choose = a := hg_inj.comp eW.injective hex.choose_spec
              simp only [v, dite_eq_left hex, hch]
    rw [hsupp]
    have hw_eq : w.val = row a0 := by
      dsimp only [row, a0]; exact (congrArg Subtype.val (eW.apply_symm_apply w)).symm
    rw [hw_eq]
  rw [hsum]
  have hmul : (X.submatrix row col).mulVec z = fun a => y (eW a) := by
    dsimp only [z]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  rw [hmul]; simp [a0]

/-! ### Part 2 — Theorem 1(a): Exact Full-Support Generic König–Hall Support-Cut Identity -/

/-- **Theorem 1(a) (`Cycle 1 Gap A`, Exact Full-Support König–Hall Support-Cut Identity):**
    For any finite simple digraph `G`, any matrix `X` supported on `diag ∪ A(G)` satisfying
    `HasMatchingRank G X`, and any nonzero vector `z : Fin n → L`, letting `A_z = supp(z)`,
    `R_z = supp(X z)`, and `Z_A = (A_z ∪ ∂^- A_z) \ R_z`, we have
    `|(A_z ∪ ∂^- A_z) ∩ R_z| = |∂^- A_z| + finrank_L ker(X[Z_A, A_z]) ≥ |∂^- A_z| + 1`. -/
theorem konig_hall_full_support_cut_identity {n : ℕ} {L : Type*} [Field L]
    (G : OrientedDigraph n) (X : Matrix (Fin n) (Fin n) L)
    (hXsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → X i j = 0)
    (hX : HasMatchingRank G X)
    (z : Fin n → L) (hz : z ≠ 0) :
    let A := vecSupp z
    let R := vecSupp (X.mulVec z)
    let Z_A := (A ∪ G.extInBdry A) \ R
    let M := X.submatrix (Subtype.val : ↥Z_A → Fin n) (Subtype.val : ↥A → Fin n)
    ((A ∪ G.extInBdry A) ∩ R).card =
      (G.extInBdry A).card + Module.finrank L (LinearMap.ker M.mulVecLin) ∧
    (G.extInBdry A).card + 1 ≤ ((A ∪ G.extInBdry A) ∩ R).card ∧
    (G.extInBdry A).card + 1 ≤ R.card := by
  intro A R Z_A M
  let adjRel : Fin n → Fin n → Prop := fun w u => w = u ∨ G.adj w u = true
  let NW : Finset (Fin n) → Finset (Fin n) := fun S =>
    S.biUnion fun u => Z_A.filter fun w => adjRel w u
  have hNW_A : NW A = Z_A := by
    ext w; constructor
    · intro hw
      obtain ⟨_, _, hw'⟩ := Finset.mem_biUnion.mp hw
      exact (Finset.mem_filter.mp hw').1
    · intro hw
      have hmem : w ∈ A ∪ G.extInBdry A := (Finset.mem_sdiff.mp hw).1
      rcases Finset.mem_union.mp hmem with hA | hB
      · exact Finset.mem_biUnion.mpr ⟨w, hA, Finset.mem_filter.mpr ⟨hw, Or.inl rfl⟩⟩
      · obtain ⟨u, huA, hwu⟩ := (Finset.mem_filter.mp hB).2.2
        exact Finset.mem_biUnion.mpr ⟨u, huA, Finset.mem_filter.mpr ⟨hw, Or.inr hwu⟩⟩
  -- Pick `S* ⊆ A` maximizing Hall deficiency `|S| - |NW S|`.
  let defic : Finset (Fin n) → ℤ := fun S => (S.card : ℤ) - ((NW S).card : ℤ)
  obtain ⟨Sstar, hSstar_mem, hSstar_max⟩ :=
    A.powerset.exists_max_image defic ⟨∅, Finset.empty_mem_powerset A⟩
  have hSstar_sub : Sstar ⊆ A := Finset.mem_powerset.mp hSstar_mem
  have hSstar_eq_A : Sstar = A := by
    let T' := A \ Sstar
    let W' := Z_A \ NW Sstar
    have hhall' : ∀ K ⊆ T',
        K.card ≤ (K.biUnion fun u => W'.filter fun w => adjRel w u).card := by
      intro K hKT
      have hKA : K ⊆ A := hKT.trans Finset.sdiff_subset
      have hdisjKS : Disjoint Sstar K := Finset.disjoint_sdiff.mono_right hKT
      have hmax := hSstar_max (Sstar ∪ K) (Finset.mem_powerset.mpr (Finset.union_subset hSstar_sub hKA))
      have hNW_sub : NW Sstar ⊆ NW (Sstar ∪ K) := fun w hw => by
        obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hw
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_union_left K hu, hwu⟩
      have hdiff_eq : NW (Sstar ∪ K) \ NW Sstar =
          K.biUnion fun u => W'.filter fun w => adjRel w u := by
        ext w; constructor
        · intro hw
          obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.mp hw
          obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hw1
          rcases Finset.mem_union.mp hu with hS | hK
          · exact absurd (Finset.mem_biUnion.mpr ⟨u, hS, hwu⟩) hw2
          · exact Finset.mem_biUnion.mpr ⟨u, hK,
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hwu).1, hw2⟩,
                (Finset.mem_filter.mp hwu).2⟩⟩
        · intro hw
          obtain ⟨u, huK, hwu⟩ := Finset.mem_biUnion.mp hw
          obtain ⟨hwW', hrel⟩ := Finset.mem_filter.mp hwu
          obtain ⟨hwZ, hwNot⟩ := Finset.mem_sdiff.mp hwW'
          exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨u, Finset.mem_union_right Sstar huK,
              Finset.mem_filter.mpr ⟨hwZ, hrel⟩⟩, hwNot⟩
      have hcard_u : (NW (Sstar ∪ K)).card =
          (NW Sstar).card + (K.biUnion fun u => W'.filter fun w => adjRel w u).card := by
        rw [← hdiff_eq, add_comm, Finset.card_sdiff_add_card_eq_card hNW_sub]
      have hcard_SK : (Sstar ∪ K).card = Sstar.card + K.card := Finset.card_union_of_disjoint hdisjKS
      dsimp only [defic] at hmax
      omega
    have hinj := mulVec_injective_of_hall hX W' T' hhall'
    let zT' : ↥T' → L := fun u => z u.val
    have hmul0 : (X.submatrix (Subtype.val : ↥W' → Fin n) (Subtype.val : ↥T' → Fin n)).mulVec zT' = 0 := by
      ext w
      have hwZ : w.val ∈ Z_A := (Finset.mem_sdiff.mp w.property).1
      have hwNotR : w.val ∉ R := (Finset.mem_sdiff.mp hwZ).2
      have hXz0 : (X.mulVec z) w.val = 0 := by
        by_contra hne; exact hwNotR (mem_vecSupp.mpr hne)
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, zT', Pi.zero_apply] at hXz0 ⊢
      rw [← hXz0]
      have hsum_A : ∑ u : Fin n, X w.val u * z u = ∑ u ∈ A, X w.val u * z u := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
        have hzu0 : z u = 0 := by by_contra hne; exact hu (mem_vecSupp.mpr hne)
        simp [hzu0]
      rw [hsum_A]
      have hT'_eq : ∑ u ∈ A, X w.val u * z u = ∑ u ∈ T', X w.val u * z u := by
        symm; refine Finset.sum_subset Finset.sdiff_subset fun u huA huT' => ?_
        have huS : u ∈ Sstar := by
          by_contra hns; exact huT' (Finset.mem_sdiff.mpr ⟨huA, hns⟩)
        have hnot_rel : ¬adjRel w.val u := fun hrel =>
          (Finset.mem_sdiff.mp w.property).2
            (Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_filter.mpr ⟨hwZ, hrel⟩⟩)
        dsimp only [adjRel] at hnot_rel; push Not at hnot_rel
        have hX0 : X w.val u = 0 := hXsupp w.val u hnot_rel.1 (Bool.eq_false_iff.mpr hnot_rel.2)
        simp [hX0]
      rw [hT'_eq]
      exact Finset.sum_coe_sort T' (fun u => X w.val u * z u)
    have hzT'0 : zT' = 0 := hinj (by rw [hmul0, Matrix.mulVec_zero])
    by_contra hne
    have hT'_ne : T'.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      exact hne (Finset.Subset.antisymm hSstar_sub fun x hx => by
        by_contra hxs; have : x ∈ T' := Finset.mem_sdiff.mpr ⟨hx, hxs⟩; simp [he] at this)
    obtain ⟨u, huT'⟩ := hT'_ne
    exact (mem_vecSupp.mp (Finset.mem_sdiff.mp huT').1) (congrFun hzT'0 ⟨u, huT'⟩)
  -- Since `S* = A` and `NW A = Z_A`, Hall's condition holds from `Z_A` to `A`!
  have hhall_rev : ∀ U ⊆ Z_A,
      U.card ≤ (U.biUnion fun w => A.filter fun u => adjRel w u).card := by
    intro U hUZ
    let NU : Finset (Fin n) := U.biUnion fun w => A.filter fun u => adjRel w u
    let S : Finset (Fin n) := A \ NU
    have hS_sub : S ⊆ A := Finset.sdiff_subset
    have hmax := hSstar_max S (Finset.mem_powerset.mpr hS_sub)
    rw [hSstar_eq_A] at hmax
    dsimp only [defic] at hmax
    rw [hNW_A] at hmax
    have hNW_sub_compl : NW S ⊆ Z_A \ U := by
      intro w hw
      obtain ⟨u, huS, hwu⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨hwZ, hrel⟩ := Finset.mem_filter.mp hwu
      refine Finset.mem_sdiff.mpr ⟨hwZ, fun hwU => ?_⟩
      have huNU : u ∈ NU :=
        Finset.mem_biUnion.mpr ⟨w, hwU, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huS).1, hrel⟩⟩
      exact (Finset.mem_sdiff.mp huS).2 huNU
    have hNW_le : (NW S).card ≤ Z_A.card - U.card := by
      have h1 := Finset.card_le_card hNW_sub_compl
      have h2 := Finset.card_sdiff_add_card_eq_card hUZ
      omega
    have hS_card : S.card + NU.card = A.card := Finset.card_sdiff_add_card_eq_card (by
      intro u hu; obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hu; exact (Finset.mem_filter.mp h).1)
    have hU_le : U.card ≤ Z_A.card := Finset.card_le_card hUZ
    change U.card ≤ NU.card
    omega
  have hsurj : Function.Surjective M.mulVecLin := mulVec_surjective_of_hall hX Z_A A hhall_rev
  have hrank : Module.finrank L (LinearMap.range M.mulVecLin) = Z_A.card := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_coe]
  have hrank_null := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hrank, Module.finrank_pi, Fintype.card_coe] at hrank_null
  have hpart : Z_A.card + ((A ∪ G.extInBdry A) ∩ R).card = (A ∪ G.extInBdry A).card := by
    simp [Z_A]
  have hunion : (A ∪ G.extInBdry A).card = A.card + (G.extInBdry A).card :=
    Finset.card_union_of_disjoint (G.disjoint_extInBdry A)
  have hident : ((A ∪ G.extInBdry A) ∩ R).card =
      (G.extInBdry A).card + Module.finrank L (LinearMap.ker M.mulVecLin) := by
    omega
  -- `z|_A` is a nonzero element of `ker M.mulVecLin`, so `finrank ker ≥ 1`.
  have hker_pos : 1 ≤ Module.finrank L (LinearMap.ker M.mulVecLin) := by
    let zA : ↥A → L := fun u => z u.val
    have hzA_mem : zA ∈ LinearMap.ker M.mulVecLin := by
      rw [LinearMap.mem_ker]
      ext w
      have hwNotR : w.val ∉ R := (Finset.mem_sdiff.mp w.property).2
      have hXz0 : (X.mulVec z) w.val = 0 := by
        by_contra hne; exact hwNotR (mem_vecSupp.mpr hne)
      change (M.mulVec zA) w = 0
      simp only [M, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, zA] at hXz0 ⊢
      rw [← hXz0]
      refine (Finset.sum_coe_sort A (fun u => X w.val u * z u)).trans ?_
      exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
        have hzu0 : z u = 0 := by by_contra hne; exact hu (mem_vecSupp.mpr hne)
        simp [hzu0]
    have hzA_ne : zA ≠ 0 := by
      intro h0
      obtain ⟨i, hi⟩ : ∃ i : Fin n, z i ≠ 0 := by
        by_contra hall; push Not at hall; exact hz (funext hall)
      exact hi (congrFun h0 ⟨i, mem_vecSupp.mpr hi⟩)
    have hnt : Nontrivial (LinearMap.ker M.mulVecLin) :=
      ⟨⟨⟨zA, hzA_mem⟩, 0, fun heq => hzA_ne (congrArg Subtype.val heq)⟩⟩
    exact Nat.pos_of_ne_zero (Module.finrank_pos.ne')
  have hle_inter : (G.extInBdry A).card + 1 ≤ ((A ∪ G.extInBdry A) ∩ R).card := by omega
  have hle_R : (G.extInBdry A).card + 1 ≤ R.card :=
    hle_inter.trans (Finset.card_le_card Finset.inter_subset_right)
  exact ⟨hident, hle_inter, hle_R⟩

/-- Convenience corollary: `|∂^- supp(z)| + 1 ≤ |supp(X z)|`. -/
theorem konig_hall_full_support_cut_lower_bound {n : ℕ} {L : Type*} [Field L]
    (G : OrientedDigraph n) (X : Matrix (Fin n) (Fin n) L)
    (hXsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → X i j = 0)
    (hX : HasMatchingRank G X)
    (z : Fin n → L) (hz : z ≠ 0) :
    (G.extInBdry (vecSupp z)).card + 1 ≤ (vecSupp (X.mulVec z)).card :=
  (konig_hall_full_support_cut_identity G X hXsupp hX z hz).2.2

/-! ### Part 3 — Theorem 2: Unconditional All-Rank Gap A Closure -/

/-- Helper: primal half of Theorem 2 (`|R_j| ≥ m_U + 1 - max(0, |A_j ∩ O| - 1)` in `ℕ`). -/
theorem eulerian_sylvester_overlap_defect_primal {n : ℕ} {L : Type*} [Field L]
    (G : OrientedDigraph n) (hEul : G.IsEulerian)
    (X Y Z : Matrix (Fin n) (Fin n) L)
    (hXsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → X i j = 0)
    (hX : HasMatchingRank G X)
    (hZYsupp : ∀ i j : Fin n, G.adj i j = false → (Z * Y) i j = 0)
    (mU : ℕ) (hmU : ∀ i ∈ rowSupp Z, mU ≤ (vecSupp (fun v => (Z * Y) i v)).card)
    (j : Fin n) (hj : j ∈ colSupp Z) :
    let I := rowSupp Z
    let S := colSupp (Z * Y)
    let O := I ∩ S
    let Aj := vecSupp (fun i => Z i j)
    let Rj := vecSupp (fun i => (X * Z) i j)
    mU + 1 ≤ Rj.card + ((Aj ∩ O).card - 1) := by
  intro I S O Aj Rj
  let z : Fin n → L := fun i => Z i j
  have hz_ne : z ≠ 0 := fun h0 => by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2
    exact hi (congrFun h0 i)
  have hkh : (G.extInBdry Aj).card + 1 ≤ Rj.card := by
    have hmul : X.mulVec z = fun i => (X * Z) i j := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, z]
    have h := konig_hall_full_support_cut_lower_bound G X hXsupp hX z hz_ne
    simpa [Aj, Rj, z, hmul] using h
  have hAj_ne : 0 < Aj.card := by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2
    exact Finset.card_pos.mpr ⟨i, mem_vecSupp.mpr hi⟩
  -- Eulerian cut bound: `e(Aj, Ajᶜ) = e(Ajᶜ, Aj) ≤ |Aj| * |∂^- Aj|`.
  have hcut_up : ∑ a ∈ Aj, ∑ b ∈ Ajᶜ, (if G.adj a b = true then 1 else 0) ≤
      Aj.card * (G.extInBdry Aj).card := by
    rw [eulerian_cut_eq G hEul Aj]
    calc ∑ b ∈ Ajᶜ, ∑ a ∈ Aj, (if G.adj b a = true then 1 else 0)
        = ∑ b ∈ G.extInBdry Aj, ∑ a ∈ Aj, (if G.adj b a = true then 1 else 0) := by
            symm; refine Finset.sum_subset (fun b hb => Finset.mem_compl.mpr (Finset.mem_filter.mp hb).2.1)
              fun b hb hnot => Finset.sum_eq_zero fun a ha => ?_
            have hfalse : G.adj b a = false := Bool.eq_false_iff.mpr fun hba =>
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp hb, a, ha, hba⟩)
            simp [hfalse]
      _ ≤ ∑ _b ∈ G.extInBdry Aj, Aj.card :=
            Finset.sum_le_sum fun _ _ =>
              calc ∑ a ∈ Aj, (if G.adj _ a = true then 1 else 0)
                  ≤ ∑ _a ∈ Aj, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
                _ = Aj.card := by simp
      _ = Aj.card * (G.extInBdry Aj).card := by simp [mul_comm]
  -- Lower bound `e(Aj, Ajᶜ) ≥ ∑_{i ∈ Aj} (|S_i| - |S_i ∩ Aj|)`.
  have hSi_arc : ∀ i ∈ Aj, ∀ v ∈ vecSupp (fun w => (Z * Y) i w), G.adj i v = true :=
    fun i _ v hv => by
      by_contra hnot
      exact (mem_vecSupp.mp hv) (hZYsupp i v (Bool.eq_false_iff.mpr hnot))
  have hSi_sub_O : ∀ i ∈ Aj, vecSupp (fun w => (Z * Y) i w) ∩ Aj ⊆ Aj ∩ O := fun i _ v hv => by
    obtain ⟨hvS, hvA⟩ := Finset.mem_inter.mp hv
    have hvZ : Z v j ≠ 0 := (mem_vecSupp (v := fun u => Z u j)).mp hvA
    have hvI : v ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hvZ⟩
    have hvSC : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, mem_vecSupp.mp hvS⟩
    exact Finset.mem_inter.mpr ⟨hvA, Finset.mem_inter.mpr ⟨hvI, hvSC⟩⟩
  have hcut_lo : ∑ i ∈ Aj, (vecSupp (fun w => (Z * Y) i w) \ Aj).card ≤
      ∑ a ∈ Aj, ∑ b ∈ Ajᶜ, (if G.adj a b = true then 1 else 0) :=
    Finset.sum_le_sum fun i hi => by
      rw [← Finset.card_filter]
      refine Finset.card_le_card fun v hv => ?_
      obtain ⟨hvS, hvNot⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hvNot, hSi_arc i hi v hvS⟩
  set k : ℕ := (Aj ∩ O).card
  have hsum_lo : Aj.card * mU ≤
      (∑ i ∈ Aj, (vecSupp (fun w => (Z * Y) i w) \ Aj).card) +
      ∑ i ∈ Aj, (vecSupp (fun w => (Z * Y) i w) ∩ Aj).card := by
    rw [← Finset.sum_add_distrib]
    calc Aj.card * mU = ∑ _i ∈ Aj, mU := by simp
      _ ≤ ∑ i ∈ Aj, (vecSupp (fun w => (Z * Y) i w)).card :=
            Finset.sum_le_sum fun i hi =>
              hmU i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j,
                (mem_vecSupp (v := fun u => Z u j)).mp hi⟩)
      _ = _ := Finset.sum_congr rfl fun i _ =>
            (Finset.card_sdiff_add_card_inter _ _).symm
  by_cases hk0 : k = 0
  · have hinter0 : ∑ i ∈ Aj, (vecSupp (fun w => (Z * Y) i w) ∩ Aj).card = 0 :=
      Finset.sum_eq_zero fun i hi =>
        Nat.le_zero.mp ((Finset.card_le_card (hSi_sub_O i hi)).trans_eq hk0)
    have hmul : Aj.card * mU ≤ Aj.card * (G.extInBdry Aj).card := by omega
    have hbdry : mU ≤ (G.extInBdry Aj).card := Nat.le_of_mul_le_mul_left hmul hAj_ne
    omega
  · have hstrict : ∑ i ∈ Aj, (vecSupp (fun w => (Z * Y) i w) ∩ Aj).card + k ≤ Aj.card * k := by
      have hpt : ∀ i ∈ Aj,
          (vecSupp (fun w => (Z * Y) i w) ∩ Aj).card + (if i ∈ Aj ∩ O then 1 else 0) ≤ k := by
        intro i hi
        by_cases hiO : i ∈ Aj ∩ O
        · simp only [hiO, ↓reduceIte]
          have hsub : vecSupp (fun w => (Z * Y) i w) ∩ Aj ⊆ (Aj ∩ O).erase i := fun v hv =>
            Finset.mem_erase.mpr
              ⟨(fun hvi => by
                  subst hvi
                  have hloop := hSi_arc v hi v (Finset.mem_inter.mp hv).1
                  rw [G.irrefl] at hloop; cases hloop),
               hSi_sub_O i hi hv⟩
          have hc := Finset.card_le_card hsub
          have he := Finset.card_erase_add_one hiO
          omega
        · simp only [hiO, ↓reduceIte, add_zero]
          exact Finset.card_le_card (hSi_sub_O i hi)
      have hs := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hs
      have hcardO : ∑ i ∈ Aj, (if i ∈ Aj ∩ O then 1 else 0) = k := by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr Finset.inter_subset_left]
      omega
    have hlt : Aj.card * mU < Aj.card * ((G.extInBdry Aj).card + k) := by
      rw [mul_add]; omega
    have hbdry_lt : mU < (G.extInBdry Aj).card + k := Nat.lt_of_mul_lt_mul_left hlt
    omega

/-- **Theorem 2(a) (`Cycle 1 Gap A`, Exact Primal & Dual Overlap-Defect Bounds):**
    On ANY finite Eulerian simple digraph (no `QFree` required, untied or tied `X = Y`,
    arbitrary field/characteristic), every nonzero Sylvester kernel `Z ≠ 0` obeys
    `|R_j| ≥ m_U + 1 - max(0, |A_j ∩ O| - 1)` and `|S_i| ≥ m_V + 1 - max(0, |B_i ∩ O'| - 1)`. -/
theorem eulerian_sylvester_overlap_defect_bound {n : ℕ} {L : Type*} [Field L]
    (G : OrientedDigraph n) (hEul : G.IsEulerian)
    (X Y Z : Matrix (Fin n) (Fin n) L)
    (hXsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → X i j = 0)
    (hYsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → Y i j = 0)
    (hX : HasMatchingRank G X) (hY : HasMatchingRank G.rev Y.transpose)
    (hXZsupp : ∀ i j : Fin n, G.adj i j = false → (X * Z) i j = 0)
    (hZYsupp : ∀ i j : Fin n, G.adj i j = false → (Z * Y) i j = 0)
    (mU mV : ℕ)
    (hmU : ∀ i ∈ rowSupp Z, mU ≤ (vecSupp (fun v => (Z * Y) i v)).card)
    (hmV : ∀ j ∈ colSupp Z, mV ≤ (vecSupp (fun u => (X * Z) u j)).card) :
    (∀ j ∈ colSupp Z,
      mU + 1 ≤ (vecSupp (fun u => (X * Z) u j)).card +
        ((vecSupp (fun u => Z u j) ∩ (rowSupp Z ∩ colSupp (Z * Y))).card - 1)) ∧
    (∀ i ∈ rowSupp Z,
      mV + 1 ≤ (vecSupp (fun v => (Z * Y) i v)).card +
        ((vecSupp (fun v => Z i v) ∩ (colSupp Z ∩ rowSupp (X * Z))).card - 1)) := by
  refine ⟨fun j hj => eulerian_sylvester_overlap_defect_primal G hEul X Y Z hXsupp hX hZYsupp mU hmU j hj, ?_⟩
  intro i hi
  have hYtsupp : ∀ a b : Fin n, a ≠ b → G.rev.adj a b = false → Y.transpose a b = 0 :=
    fun a b hne hba => hYsupp b a hne.symm hba
  have hZtXt : ∀ a b : Fin n, G.rev.adj a b = false → (Z.transpose * X.transpose) a b = 0 :=
    fun a b hba => by rw [← Matrix.transpose_mul]; exact hXZsupp b a hba
  have hmV' : ∀ a ∈ rowSupp Z.transpose,
      mV ≤ (vecSupp (fun v => (Z.transpose * X.transpose) a v)).card := fun a ha => by
    rw [rowSupp_transpose] at ha
    have h := hmV a ha
    have heq : (fun v => (Z.transpose * X.transpose) a v) = fun u => (X * Z) u a := by
      ext u; rw [← Matrix.transpose_mul]; rfl
    rwa [heq]
  have hi' : i ∈ colSupp Z.transpose := by rwa [colSupp_transpose]
  have hres := eulerian_sylvester_overlap_defect_primal G.rev (G.rev_isEulerian hEul)
    Y.transpose X.transpose Z.transpose hYtsupp hY hZtXt mV hmV' i hi'
  have h1 : (fun u => (Y.transpose * Z.transpose) u i) = fun v => (Z * Y) i v := by
    ext v; rw [← Matrix.transpose_mul]; rfl
  have h2 : (fun u => Z.transpose u i) = fun v => Z i v := rfl
  have h3 : colSupp (Z.transpose * X.transpose) = rowSupp (X * Z) := by
    rw [← Matrix.transpose_mul, colSupp_transpose]
  rwa [h1, h2, rowSupp_transpose, h3] at hres

/-- **Theorem 2(c) (`Cycle 1 Gap A`, Sharp Near-Disjoint Exclusion — All Ranks `r ≥ 1`):**
    No nonzero Sylvester kernel exists on any Eulerian simple digraph whenever the sum of
    minimum overlap defects is `≤ 1` (in particular forbidding `|O| + |O'| ≤ 3`). -/
theorem eulerian_sylvester_near_disjoint_impossible {n : ℕ} {L : Type*} [Field L]
    (G : OrientedDigraph n) (hEul : G.IsEulerian)
    (X Y Z : Matrix (Fin n) (Fin n) L)
    (hXsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → X i j = 0)
    (hYsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → Y i j = 0)
    (hX : HasMatchingRank G X) (hY : HasMatchingRank G.rev Y.transpose)
    (hXZsupp : ∀ i j : Fin n, G.adj i j = false → (X * Z) i j = 0)
    (hZYsupp : ∀ i j : Fin n, G.adj i j = false → (Z * Y) i j = 0)
    (hZ : Z ≠ 0) :
    let I := rowSupp Z
    let J := colSupp Z
    let R := rowSupp (X * Z)
    let S := colSupp (Z * Y)
    let O := I ∩ S
    let O' := J ∩ R
    ∀ (mU mV : ℕ),
      (∀ i ∈ I, mU ≤ (vecSupp (fun v => (Z * Y) i v)).card) →
      (∀ j ∈ J, mV ≤ (vecSupp (fun u => (X * Z) u j)).card) →
      ∀ j0 ∈ J, (vecSupp (fun u => (X * Z) u j0)).card = mV →
      ∀ i0 ∈ I, (vecSupp (fun v => (Z * Y) i0 v)).card = mU →
      2 ≤ ((vecSupp (fun u => Z u j0) ∩ O).card - 1) +
          ((vecSupp (fun v => Z i0 v) ∩ O').card - 1) := by
  intro I J R S O O' mU mV hmU hmV j0 hj0 hRj0 i0 hi0 hSi0
  have _ := hZ
  obtain ⟨hp, hd⟩ := eulerian_sylvester_overlap_defect_bound G hEul X Y Z
    hXsupp hYsupp hX hY hXZsupp hZYsupp mU mV hmU hmV
  have h1 := hp j0 hj0
  have h2 := hd i0 hi0
  dsimp only [O, O', I, J, R, S] at *
  omega

/-- **Theorem 2(b) (`Cycle 1 Gap A` CLOSED FOR ALL RANKS `r ≥ 1`):**
    No nonzero Sylvester kernel `Z` (of ANY rank `r ≥ 1`, untied or tied `X = Y`,
    arbitrary field & characteristic, NO `QFree` needed!) exists on any finite Eulerian
    simple digraph with disjoint supports `I ∩ S = ∅` and `J ∩ R = ∅`. -/
theorem eulerian_sylvester_disjoint_support_impossible {n : ℕ} {L : Type*} [Field L]
    (G : OrientedDigraph n) (hEul : G.IsEulerian)
    (X Y Z : Matrix (Fin n) (Fin n) L)
    (hXsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → X i j = 0)
    (hYsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → Y i j = 0)
    (hX : HasMatchingRank G X) (hY : HasMatchingRank G.rev Y.transpose)
    (hXZsupp : ∀ i j : Fin n, G.adj i j = false → (X * Z) i j = 0)
    (hZYsupp : ∀ i j : Fin n, G.adj i j = false → (Z * Y) i j = 0)
    (hO : rowSupp Z ∩ colSupp (Z * Y) = ∅)
    (hO' : colSupp Z ∩ rowSupp (X * Z) = ∅) :
    Z = 0 := by
  by_contra hZ
  have hne : ∃ i j : Fin n, Z i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hZ (Matrix.ext fun i j => hall i j)
  obtain ⟨i1, j1, h1⟩ := hne
  have hIne : (rowSupp Z).Nonempty := ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j1, h1⟩⟩
  have hJne : (colSupp Z).Nonempty := ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i1, h1⟩⟩
  obtain ⟨i0, hi0, hminU⟩ :=
    (rowSupp Z).exists_min_image (fun i => (vecSupp (fun v => (Z * Y) i v)).card) hIne
  obtain ⟨j0, hj0, hminV⟩ :=
    (colSupp Z).exists_min_image (fun j => (vecSupp (fun u => (X * Z) u j)).card) hJne
  have hge2 := eulerian_sylvester_near_disjoint_impossible G hEul X Y Z
    hXsupp hYsupp hX hY hXZsupp hZYsupp hZ
    (vecSupp (fun v => (Z * Y) i0 v)).card (vecSupp (fun u => (X * Z) u j0)).card
    hminU hminV j0 hj0 rfl i0 hi0 rfl
  simp [hO, hO'] at hge2

/-- **Theorem 2(d) (`|O| + |O'| ≥ 3`, and `≥ 4` whenever both `O` and `O'` are nonempty):**
    Every nonzero Sylvester kernel on any Eulerian simple digraph satisfies
    `3 ≤ |I ∩ S| + |J ∩ R|`, and `4 ≤ |I ∩ S| + |J ∩ R|` whenever both overlaps are nonempty.
    (Note: `max(0, |O| - 1) + max(0, |O'| - 1) ≥ 2` directly implies `|O| + |O'| ≥ 3`, and
    `≥ 4` when `|O|, |O'| ≥ 1`.) -/
theorem eulerian_sylvester_overlap_sum_ge_three {n : ℕ} {L : Type*} [Field L]
    (G : OrientedDigraph n) (hEul : G.IsEulerian)
    (X Y Z : Matrix (Fin n) (Fin n) L)
    (hXsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → X i j = 0)
    (hYsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → Y i j = 0)
    (hX : HasMatchingRank G X) (hY : HasMatchingRank G.rev Y.transpose)
    (hXZsupp : ∀ i j : Fin n, G.adj i j = false → (X * Z) i j = 0)
    (hZYsupp : ∀ i j : Fin n, G.adj i j = false → (Z * Y) i j = 0)
    (hZ : Z ≠ 0) :
    3 ≤ (rowSupp Z ∩ colSupp (Z * Y)).card + (colSupp Z ∩ rowSupp (X * Z)).card := by
  have hne : ∃ i j : Fin n, Z i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hZ (Matrix.ext fun i j => hall i j)
  obtain ⟨i1, j1, h1⟩ := hne
  have hIne : (rowSupp Z).Nonempty := ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j1, h1⟩⟩
  have hJne : (colSupp Z).Nonempty := ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i1, h1⟩⟩
  obtain ⟨i0, hi0, hminU⟩ :=
    (rowSupp Z).exists_min_image (fun i => (vecSupp (fun v => (Z * Y) i v)).card) hIne
  obtain ⟨j0, hj0, hminV⟩ :=
    (colSupp Z).exists_min_image (fun j => (vecSupp (fun u => (X * Z) u j)).card) hJne
  have hge2 := eulerian_sylvester_near_disjoint_impossible G hEul X Y Z
    hXsupp hYsupp hX hY hXZsupp hZYsupp hZ
    (vecSupp (fun v => (Z * Y) i0 v)).card (vecSupp (fun u => (X * Z) u j0)).card
    hminU hminV j0 hj0 rfl i0 hi0 rfl
  have hc1 : (vecSupp (fun u => Z u j0) ∩ (rowSupp Z ∩ colSupp (Z * Y))).card ≤
      (rowSupp Z ∩ colSupp (Z * Y)).card := Finset.card_le_card Finset.inter_subset_right
  have hc2 : (vecSupp (fun v => Z i0 v) ∩ (colSupp Z ∩ rowSupp (X * Z))).card ≤
      (colSupp Z ∩ rowSupp (X * Z)).card := Finset.card_le_card Finset.inter_subset_right
  omega

theorem eulerian_sylvester_overlap_sum_ge_four_of_both_nonempty {n : ℕ} {L : Type*} [Field L]
    (G : OrientedDigraph n) (hEul : G.IsEulerian)
    (X Y Z : Matrix (Fin n) (Fin n) L)
    (hXsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → X i j = 0)
    (hYsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → Y i j = 0)
    (hX : HasMatchingRank G X) (hY : HasMatchingRank G.rev Y.transpose)
    (hXZsupp : ∀ i j : Fin n, G.adj i j = false → (X * Z) i j = 0)
    (hZYsupp : ∀ i j : Fin n, G.adj i j = false → (Z * Y) i j = 0)
    (hZ : Z ≠ 0)
    (hO : (rowSupp Z ∩ colSupp (Z * Y)).Nonempty)
    (hO' : (colSupp Z ∩ rowSupp (X * Z)).Nonempty) :
    4 ≤ (rowSupp Z ∩ colSupp (Z * Y)).card + (colSupp Z ∩ rowSupp (X * Z)).card := by
  have hne : ∃ i j : Fin n, Z i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hZ (Matrix.ext fun i j => hall i j)
  obtain ⟨i1, j1, h1⟩ := hne
  have hIne : (rowSupp Z).Nonempty := ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j1, h1⟩⟩
  have hJne : (colSupp Z).Nonempty := ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i1, h1⟩⟩
  obtain ⟨i0, hi0, hminU⟩ :=
    (rowSupp Z).exists_min_image (fun i => (vecSupp (fun v => (Z * Y) i v)).card) hIne
  obtain ⟨j0, hj0, hminV⟩ :=
    (colSupp Z).exists_min_image (fun j => (vecSupp (fun u => (X * Z) u j)).card) hJne
  have hge2 := eulerian_sylvester_near_disjoint_impossible G hEul X Y Z
    hXsupp hYsupp hX hY hXZsupp hZYsupp hZ
    (vecSupp (fun v => (Z * Y) i0 v)).card (vecSupp (fun u => (X * Z) u j0)).card
    hminU hminV j0 hj0 rfl i0 hi0 rfl
  have hc1 : (vecSupp (fun u => Z u j0) ∩ (rowSupp Z ∩ colSupp (Z * Y))).card ≤
      (rowSupp Z ∩ colSupp (Z * Y)).card := Finset.card_le_card Finset.inter_subset_right
  have hc2 : (vecSupp (fun v => Z i0 v) ∩ (colSupp Z ∩ rowSupp (X * Z))).card ≤
      (colSupp Z ∩ rowSupp (X * Z)).card := Finset.card_le_card Finset.inter_subset_right
  have hpos1 := hO.card_pos
  have hpos2 := hO'.card_pos
  omega

/-- Convenience specialization of Gap A closure directly to generic `MvPolynomial` matrices
    embedded into ANY field extension `L` (covers both untied `X, Y` AND tied `X = Y`,
    both identity and generic diagonal indeterminates, all characteristics!). -/
theorem eulerian_generic_sylvester_disjoint_support_impossible {n : ℕ}
    (G : OrientedDigraph n) (hEul : G.IsEulerian)
    (𝕜 L : Type*) [Field 𝕜] [Field L] (diagX diagY : Bool)
    (φX : MvPolynomial (Fin n × Fin n) 𝕜 →+* L) (hφX : Function.Injective φX)
    (φY : MvPolynomial (Fin n × Fin n) 𝕜 →+* L) (hφY : Function.Injective φY)
    (Z : Matrix (Fin n) (Fin n) L)
    (hXZsupp : ∀ i j : Fin n, G.adj i j = false →
      (((genericMat G 𝕜 diagX).map φX) * Z) i j = 0)
    (hZYsupp : ∀ i j : Fin n, G.adj i j = false →
      (Z * ((genericMat G.rev 𝕜 diagY).map φY).transpose) i j = 0)
    (hO : rowSupp Z ∩ colSupp (Z * ((genericMat G.rev 𝕜 diagY).map φY).transpose) = ∅)
    (hO' : colSupp Z ∩ rowSupp (((genericMat G 𝕜 diagX).map φX) * Z) = ∅) :
    Z = 0 := by
  refine eulerian_sylvester_disjoint_support_impossible G hEul
    ((genericMat G 𝕜 diagX).map φX) (((genericMat G.rev 𝕜 diagY).map φY).transpose) Z
    (genericMat_supp G 𝕜 L diagX φX)
    (fun i j hne hG => genericMat_supp G.rev 𝕜 L diagY φY j i hne.symm hG)
    (generic_matrix_hasMatchingRank G 𝕜 L diagX φX hφX)
    (by
      rw [Matrix.transpose_transpose]
      exact generic_matrix_hasMatchingRank G.rev 𝕜 L diagY φY hφY)
    hXZsupp hZYsupp hO hO'

/-! ### Part 4 — Theorem 3: Reachability-Refined König–Hall Overlap Exclusion (`Cycle 1 Gap B`) -/

/-- **Theorem 3(1) (`Cycle 1 Gap B`, 4-Line Primal Reachability-Cut Bound):**
    For every `j ∈ J`, if `R_{A_j}(A_j ∩ O) ⊂ A_j`, then `|R_j| ≥ |∂^- A_j| + 1 ≥ m_U + 1`. -/
theorem eulerian_sylvester_reach_cut_primal {n : ℕ} {L : Type*} [Field L]
    (G : OrientedDigraph n) (hEul : G.IsEulerian)
    (X Y Z : Matrix (Fin n) (Fin n) L)
    (hXsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → X i j = 0)
    (hX : HasMatchingRank G X)
    (hZYsupp : ∀ i j : Fin n, G.adj i j = false → (Z * Y) i j = 0)
    (mU : ℕ) (hmU : ∀ i ∈ rowSupp Z, mU ≤ (vecSupp (fun v => (Z * Y) i v)).card)
    (j : Fin n) (hj : j ∈ colSupp Z)
    (hstrict : G.reachIn (vecSupp (fun i => Z i j)) (vecSupp (fun i => Z i j) ∩ (rowSupp Z ∩ colSupp (Z * Y))) ⊂
      vecSupp (fun i => Z i j)) :
    mU ≤ (G.extInBdry (vecSupp (fun i => Z i j))).card ∧
    mU + 1 ≤ (vecSupp (fun i => (X * Z) i j)).card := by
  let Aj := vecSupp (fun i => Z i j)
  let O := rowSupp Z ∩ colSupp (Z * Y)
  let Kj := G.reachIn Aj (Aj ∩ O)
  let Tj := Aj \ Kj
  have hTj_ne : 0 < Tj.card := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr fun h =>
    hstrict.not_subset h)
  -- `e(Kj, Tj) = 0`, so `e(Ajᶜ, Tj) = e(Tjᶜ, Tj) = e(Tj, Tjᶜ)`.
  have he_KT : ∑ u ∈ Kj, ∑ v ∈ Tj, (if G.adj u v = true then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
      have hvAj : v ∈ Aj := (Finset.mem_sdiff.mp hv).1
      have hvNotK : v ∉ Kj := (Finset.mem_sdiff.mp hv).2
      have hfalse : G.adj u v = false := Bool.eq_false_iff.mpr fun huv =>
        hvNotK (G.reachIn_outClosed Aj (Aj ∩ O) hu hvAj huv)
      simp [hfalse]
  have hTj_compl : Tjᶜ = Ajᶜ ∪ Kj := by
    ext v; simp only [Tj, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_union]
    by_cases hv : v ∈ Aj <;> simp [hv]
  have hdisj_AK : Disjoint Ajᶜ Kj :=
    Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_compl.mp hv1) (G.reachIn_subset Aj (Aj ∩ O) hv2)
  have hcut_eq : ∑ u ∈ Tj, ∑ v ∈ Tjᶜ, (if G.adj u v = true then 1 else 0) =
      ∑ u ∈ Ajᶜ, ∑ v ∈ Tj, (if G.adj u v = true then 1 else 0) := by
    rw [eulerian_cut_eq G hEul Tj, hTj_compl, Finset.sum_union hdisj_AK, he_KT, add_zero]
  have hup : ∑ u ∈ Ajᶜ, ∑ v ∈ Tj, (if G.adj u v = true then 1 else 0) ≤
      Tj.card * (G.extInBdry Aj).card := by
    calc ∑ u ∈ Ajᶜ, ∑ v ∈ Tj, (if G.adj u v = true then 1 else 0)
        = ∑ u ∈ G.extInBdry Aj, ∑ v ∈ Tj, (if G.adj u v = true then 1 else 0) := by
            symm; refine Finset.sum_subset (fun u hu => Finset.mem_compl.mpr (Finset.mem_filter.mp hu).2.1)
              fun u hu hnot => Finset.sum_eq_zero fun v hv => by
                have hfalse : G.adj u v = false := Bool.eq_false_iff.mpr fun huv =>
                  hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp hu, v,
                    (Finset.mem_sdiff.mp hv).1, huv⟩)
                simp [hfalse]
      _ ≤ ∑ _u ∈ G.extInBdry Aj, Tj.card :=
            Finset.sum_le_sum fun _ _ =>
              calc ∑ v ∈ Tj, (if G.adj _ v = true then 1 else 0)
                  ≤ ∑ _v ∈ Tj, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
                _ = Tj.card := by simp
      _ = Tj.card * (G.extInBdry Aj).card := by simp [mul_comm]
  have hlo : Tj.card * mU ≤ ∑ u ∈ Tj, ∑ v ∈ Tjᶜ, (if G.adj u v = true then 1 else 0) := by
    calc Tj.card * mU = ∑ _u ∈ Tj, mU := by simp
      _ ≤ ∑ u ∈ Tj, (vecSupp (fun v => (Z * Y) u v)).card :=
            Finset.sum_le_sum fun u hu =>
              hmU u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j,
                (mem_vecSupp (v := fun x => Z x j)).mp (Finset.mem_sdiff.mp hu).1⟩)
      _ ≤ ∑ u ∈ Tj, ∑ v ∈ Tjᶜ, (if G.adj u v = true then 1 else 0) :=
            Finset.sum_le_sum fun u hu => by
              rw [← Finset.card_filter]
              refine Finset.card_le_card fun v hv => ?_
              have huv : G.adj u v = true := by
                by_contra hnot; exact (mem_vecSupp.mp hv) (hZYsupp u v (Bool.eq_false_iff.mpr hnot))
              have hvNotT : v ∉ Tj := fun hvT => by
                have hvA : v ∈ Aj := (Finset.mem_sdiff.mp hvT).1
                have hvI : v ∈ rowSupp Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j,
                  (mem_vecSupp (v := fun x => Z x j)).mp hvA⟩
                have hvS : v ∈ colSupp (Z * Y) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, mem_vecSupp.mp hv⟩
                have hvK : v ∈ Kj := G.inter_subset_reachIn Aj (Aj ∩ O)
                  (Finset.mem_inter.mpr ⟨hvA, Finset.mem_inter.mpr ⟨hvA, Finset.mem_inter.mpr ⟨hvI, hvS⟩⟩⟩)
                exact (Finset.mem_sdiff.mp hvT).2 hvK
              exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hvNotT, huv⟩
  have hbdry : mU ≤ (G.extInBdry Aj).card := Nat.le_of_mul_le_mul_left (by omega) hTj_ne
  have hkh : (G.extInBdry Aj).card + 1 ≤ (vecSupp (fun i => (X * Z) i j)).card := by
    let z : Fin n → L := fun i => Z i j
    have hz_ne : z ≠ 0 := fun h0 => by
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2; exact hi (congrFun h0 i)
    have hmul : X.mulVec z = fun i => (X * Z) i j := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, z]
    simpa [Aj, z, hmul] using konig_hall_full_support_cut_lower_bound G X hXsupp hX z hz_ne
  exact ⟨hbdry, by omega⟩

/-- **Theorem 3(1) Dual (`Cycle 1 Gap B`, 4-Line Dual Reachability-Cut Bound):**
    For every `i ∈ I`, if `R^{rev}_{B_i}(B_i ∩ O') ⊂ B_i`, then `|S_i| ≥ |∂^+ B_i| + 1 ≥ m_V + 1`. -/
theorem eulerian_sylvester_reach_cut_dual {n : ℕ} {L : Type*} [Field L]
    (G : OrientedDigraph n) (hEul : G.IsEulerian)
    (X Y Z : Matrix (Fin n) (Fin n) L)
    (hYsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → Y i j = 0)
    (hY : HasMatchingRank G.rev Y.transpose)
    (hXZsupp : ∀ i j : Fin n, G.adj i j = false → (X * Z) i j = 0)
    (mV : ℕ) (hmV : ∀ j ∈ colSupp Z, mV ≤ (vecSupp (fun u => (X * Z) u j)).card)
    (i : Fin n) (hi : i ∈ rowSupp Z)
    (hstrict : G.rev.reachIn (vecSupp (fun j => Z i j))
        (vecSupp (fun j => Z i j) ∩ (colSupp Z ∩ rowSupp (X * Z))) ⊂
      vecSupp (fun j => Z i j)) :
    mV ≤ (G.extOutBdry (vecSupp (fun j => Z i j))).card ∧
    mV + 1 ≤ (vecSupp (fun j => (Z * Y) i j)).card := by
  have hYtsupp : ∀ a b : Fin n, a ≠ b → G.rev.adj a b = false → Y.transpose a b = 0 :=
    fun a b hne hba => hYsupp b a hne.symm hba
  have hZtXt : ∀ a b : Fin n, G.rev.adj a b = false → (Z.transpose * X.transpose) a b = 0 :=
    fun a b hba => by rw [← Matrix.transpose_mul]; exact hXZsupp b a hba
  have hmV' : ∀ a ∈ rowSupp Z.transpose,
      mV ≤ (vecSupp (fun v => (Z.transpose * X.transpose) a v)).card := fun a ha => by
    rw [rowSupp_transpose] at ha
    have heq : (fun v => (Z.transpose * X.transpose) a v) = fun u => (X * Z) u a := by
      ext u; rw [← Matrix.transpose_mul]; rfl
    rw [heq]; exact hmV a ha
  have hi' : i ∈ colSupp Z.transpose := by rwa [colSupp_transpose]
  have h3 : colSupp (Z.transpose * X.transpose) = rowSupp (X * Z) := by
    rw [← Matrix.transpose_mul, colSupp_transpose]
  have hres := eulerian_sylvester_reach_cut_primal G.rev (G.rev_isEulerian hEul)
    Y.transpose X.transpose Z.transpose hYtsupp hY hZtXt mV hmV' i hi'
    (by rwa [rowSupp_transpose, h3])
  have h1 : (fun u => (Y.transpose * Z.transpose) u i) = fun v => (Z * Y) i v := by
    ext v; rw [← Matrix.transpose_mul]; rfl
  rwa [h1] at hres

/-- **Theorem 3(2) (`Cycle 1 Gap B`, Unconditional All-Rank Reachability-Refined Exclusion):**
    No nonzero Sylvester kernel `Z` (of ANY rank `r ≥ 1`, untied or tied `X = Y`, no `QFree`!)
    exists whenever every minimizer `j ∈ J_min` fails to be covered by
    `reachIn A_j (A_j ∩ O)` and every minimizer `i ∈ I_min` fails to be covered by
    `rev.reachIn B_i (B_i ∩ O')`. -/
theorem eulerian_sylvester_reachability_refined_exclusion {n : ℕ} {L : Type*} [Field L]
    (G : OrientedDigraph n) (hEul : G.IsEulerian)
    (X Y Z : Matrix (Fin n) (Fin n) L)
    (hXsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → X i j = 0)
    (hYsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → Y i j = 0)
    (hX : HasMatchingRank G X) (hY : HasMatchingRank G.rev Y.transpose)
    (hXZsupp : ∀ i j : Fin n, G.adj i j = false → (X * Z) i j = 0)
    (hZYsupp : ∀ i j : Fin n, G.adj i j = false → (Z * Y) i j = 0)
    (hJesc : ∀ j ∈ colSupp Z,
      (∀ j' ∈ colSupp Z, (vecSupp (fun u => (X * Z) u j)).card ≤ (vecSupp (fun u => (X * Z) u j')).card) →
      G.reachIn (vecSupp (fun u => Z u j))
        (vecSupp (fun u => Z u j) ∩ (rowSupp Z ∩ colSupp (Z * Y))) ⊂
      vecSupp (fun u => Z u j))
    (hIesc : ∀ i ∈ rowSupp Z,
      (∀ i' ∈ rowSupp Z, (vecSupp (fun v => (Z * Y) i v)).card ≤ (vecSupp (fun v => (Z * Y) i' v)).card) →
      G.rev.reachIn (vecSupp (fun v => Z i v))
        (vecSupp (fun v => Z i v) ∩ (colSupp Z ∩ rowSupp (X * Z))) ⊂
      vecSupp (fun v => Z i v)) :
    Z = 0 := by
  by_contra hZ
  obtain ⟨i1, j1, h1⟩ : ∃ i j : Fin n, Z i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hZ (Matrix.ext fun i j => hall i j)
  have hIne : (rowSupp Z).Nonempty := ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j1, h1⟩⟩
  have hJne : (colSupp Z).Nonempty := ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i1, h1⟩⟩
  obtain ⟨i0, hi0, hminU⟩ :=
    (rowSupp Z).exists_min_image (fun i => (vecSupp (fun v => (Z * Y) i v)).card) hIne
  obtain ⟨j0, hj0, hminV⟩ :=
    (colSupp Z).exists_min_image (fun j => (vecSupp (fun u => (X * Z) u j)).card) hJne
  have hprimal := (eulerian_sylvester_reach_cut_primal G hEul X Y Z hXsupp hX hZYsupp
    (vecSupp (fun v => (Z * Y) i0 v)).card hminU j0 hj0 (hJesc j0 hj0 hminV)).2
  have hdual := (eulerian_sylvester_reach_cut_dual G hEul X Y Z hYsupp hY hXZsupp
    (vecSupp (fun u => (X * Z) u j0)).card hminV i0 hi0 (hIesc i0 hi0 hminU)).2
  omega

/-- Helper: a `ReflTransGen` step sequence inside `T` gives a simple directed walk in `G[T]`
    (by taking minimum length). -/
private lemma reflTransGen_exists_simple_walk {n : ℕ} (G : OrientedDigraph n) (T : Finset (Fin n))
    {u v : Fin n} (hu : u ∈ T)
    (h : Relation.ReflTransGen (fun a b => a ∈ T ∧ b ∈ T ∧ G.adj a b = true) u v) :
    ∃ (t : ℕ) (f : Fin (t + 1) → Fin n),
      f ⟨0, Nat.succ_pos t⟩ = u ∧ f ⟨t, Nat.lt_succ_self t⟩ = v ∧
      (∀ i : Fin (t + 1), f i ∈ T) ∧
      (∀ i : Fin t, G.adj (f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self t)⟩)
        (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = true) ∧
      Function.Injective f := by
  have hex : ∃ (t : ℕ), ∃ (f : Fin (t + 1) → Fin n),
      f ⟨0, Nat.succ_pos t⟩ = u ∧ f ⟨t, Nat.lt_succ_self t⟩ = v ∧
      (∀ i : Fin (t + 1), f i ∈ T) ∧
      (∀ i : Fin t, G.adj (f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self t)⟩)
        (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = true) := by
    induction h with
    | refl => exact ⟨0, fun _ => u, rfl, rfl, fun _ => hu, fun i => Fin.elim0 i⟩
    | @tail b c _ hbc ih =>
        obtain ⟨t, f, hf0, hft, hfT, hfa⟩ := ih
        refine ⟨t + 1, fun i => if hi : i.val ≤ t then f ⟨i.val, Nat.lt_succ_of_le hi⟩ else c,
          by simpa [Fin.zero_eta] using hf0, by simp, fun i => ?_, fun i => ?_⟩
        · by_cases hi : i.val ≤ t
          · simp [hi, hfT]
          · simp [hi, hbc.2.1]
        · by_cases hi : i.val < t
          · simp only [show i.val ≤ t by omega, show i.val + 1 ≤ t by omega, ↓reduceDIte]
            exact hfa ⟨i.val, hi⟩
          · have hit : i.val = t := by omega
            simp only [show i.val ≤ t by omega, show ¬(i.val + 1 ≤ t) by omega, ↓reduceDIte]
            have : f ⟨i.val, by omega⟩ = f ⟨t, by omega⟩ := congrArg f (Fin.ext hit)
            rw [this, hft]; exact hbc.2.2
  let t0 := Nat.find hex
  obtain ⟨f, hf0, hft, hfT, hfa⟩ := Nat.find_spec hex
  refine ⟨t0, f, hf0, hft, hfT, hfa, ?_⟩
  have hshort : ∀ (a b : Fin (t0 + 1)), a.val < b.val → f a ≠ f b := fun a b hlt heq => by
    let d := b.val - a.val
    let t' := t0 - d
    let g : Fin (t' + 1) → Fin n := fun i =>
      if hi : i.val ≤ a.val then f ⟨i.val, by omega⟩
      else f ⟨i.val + d, by omega⟩
    have hg0 : g ⟨0, Nat.succ_pos t'⟩ = u := by
      dsimp only [g]; rw [dite_eq_left (Nat.zero_le a.val)]; exact hf0
    have hgt : g ⟨t', Nat.lt_succ_self t'⟩ = v := by
      dsimp only [g]
      by_cases h1 : t' ≤ a.val
      · have hba : b.val = t0 := by omega
        have haeq : t' = a.val := by omega
        simp only [h1, ↓reduceDIte]
        have : f ⟨t', by omega⟩ = f a := congrArg f (Fin.ext haeq)
        rw [this, heq]
        exact (congrArg f (Fin.ext hba)).trans hft
      · simp only [h1, ↓reduceDIte]
        have : f ⟨t' + d, by omega⟩ = f ⟨t0, by omega⟩ := congrArg f (Fin.ext (by dsimp; omega))
        rw [this, hft]
    have hgT : ∀ i : Fin (t' + 1), g i ∈ T := fun i => by dsimp only [g]; split_ifs <;> exact hfT _
    have hga : ∀ i : Fin t', G.adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩) = true := by
      intro i; dsimp only [g]
      by_cases h1 : i.val < a.val
      · simp only [show i.val ≤ a.val by omega, show i.val + 1 ≤ a.val by omega, ↓reduceDIte]
        exact hfa ⟨i.val, by omega⟩
      · by_cases h2 : i.val = a.val
        · simp only [show i.val ≤ a.val by omega, show ¬(i.val + 1 ≤ a.val) by omega, ↓reduceDIte]
          have hL : f ⟨i.val, by omega⟩ = f b := (congrArg f (Fin.ext h2)).trans heq
          have hR : f ⟨i.val + 1 + d, by omega⟩ = f ⟨b.val + 1, by omega⟩ :=
            congrArg f (Fin.ext (by dsimp; omega))
          rw [hL, hR]; exact hfa ⟨b.val, by omega⟩
        · simp only [show ¬(i.val ≤ a.val) by omega, show ¬(i.val + 1 ≤ a.val) by omega, ↓reduceDIte]
          have hR : f ⟨i.val + 1 + d, by omega⟩ = f ⟨i.val + d + 1, by omega⟩ :=
            congrArg f (Fin.ext (by dsimp; omega))
          rw [hR]; exact hfa ⟨i.val + d, by omega⟩
    exact Nat.find_min hex (by omega : t' < t0) ⟨g, hg0, hgt, hgT, hga⟩
  intro a b heq
  rcases lt_trichotomy a.val b.val with hlt | he | hgt
  · exact absurd heq (hshort a b hlt)
  · exact Fin.ext he
  · exact absurd heq.symm (hshort b a hgt)

/-- Helper: build a walk `G.hasWalk t u v` from a path function `f : Fin (t + 1) → Fin n`. -/
private lemma path_to_hasWalk {n : ℕ} (G : OrientedDigraph n) :
    ∀ (t : ℕ) (f : Fin (t + 1) → Fin n),
      (∀ i : Fin t, G.adj (f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self t)⟩)
        (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = true) →
      G.hasWalk t (f ⟨0, Nat.succ_pos t⟩) (f ⟨t, Nat.lt_succ_self t⟩)
  | 0, _, _ => rfl
  | t + 1, f, hfa => by
      refine ⟨f ⟨1, by omega⟩, hfa ⟨0, by omega⟩, ?_⟩
      exact path_to_hasWalk G t (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => hfa ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- **Theorem 3(3) (`Cycle 1 Gap B`, `QFree(q)` Girth-Escape Lower Bound):**
    If `G` is Eulerian and `QFree(q)`, and `Z ≠ 0`, then either some `j ∈ J_min` has
    `reachIn A_j (A_j ∩ O) = A_j` (and whenever some `u ∈ A_j ∩ O` reaches `w ∈ A_j` inside
    `G[A_j]` with forced arc `w → u`, we get `q + 1 ≤ |A_j|` and a directed cycle in `G[A_j]`
    of length `L ∈ [q + 1, |A_j|]`), or symmetrically on some `i ∈ I_min`. -/
theorem eulerian_sylvester_qfree_escape_has_long_cycle {n q : ℕ} {L : Type*} [Field L]
    (G : OrientedDigraph n) (hEul : G.IsEulerian) (hfree : ¬G.hasDirectedCycleLe q)
    (X Y Z : Matrix (Fin n) (Fin n) L)
    (hXsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → X i j = 0)
    (hYsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → Y i j = 0)
    (hX : HasMatchingRank G X) (hY : HasMatchingRank G.rev Y.transpose)
    (hXZsupp : ∀ i j : Fin n, G.adj i j = false → (X * Z) i j = 0)
    (hZYsupp : ∀ i j : Fin n, G.adj i j = false → (Z * Y) i j = 0)
    (hZ : Z ≠ 0) :
    (∃ j ∈ colSupp Z,
      (∀ j' ∈ colSupp Z, (vecSupp (fun u => (X * Z) u j)).card ≤ (vecSupp (fun u => (X * Z) u j')).card) ∧
      G.reachIn (vecSupp (fun u => Z u j))
        (vecSupp (fun u => Z u j) ∩ (rowSupp Z ∩ colSupp (Z * Y))) = vecSupp (fun u => Z u j) ∧
      (∀ u ∈ vecSupp (fun u => Z u j) ∩ (rowSupp Z ∩ colSupp (Z * Y)),
        ∀ w ∈ vecSupp (fun u => Z u j),
          Relation.ReflTransGen
            (fun a b => a ∈ vecSupp (fun x => Z x j) ∧ b ∈ vecSupp (fun x => Z x j) ∧ G.adj a b = true)
            u w →
          G.adj w u = true →
          q + 1 ≤ (vecSupp (fun u => Z u j)).card ∧
          ∃ t : ℕ, q + 1 ≤ t ∧ t ≤ (vecSupp (fun u => Z u j)).card ∧ G.hasWalk t u u)) ∨
    (∃ i ∈ rowSupp Z,
      (∀ i' ∈ rowSupp Z, (vecSupp (fun v => (Z * Y) i v)).card ≤ (vecSupp (fun v => (Z * Y) i' v)).card) ∧
      G.rev.reachIn (vecSupp (fun v => Z i v))
        (vecSupp (fun v => Z i v) ∩ (colSupp Z ∩ rowSupp (X * Z))) = vecSupp (fun v => Z i v) ∧
      (∀ u ∈ vecSupp (fun v => Z i v) ∩ (colSupp Z ∩ rowSupp (X * Z)),
        ∀ w ∈ vecSupp (fun v => Z i v),
          Relation.ReflTransGen
            (fun a b => a ∈ vecSupp (fun x => Z i x) ∧ b ∈ vecSupp (fun x => Z i x) ∧ G.rev.adj a b = true)
            u w →
          G.adj u w = true →
          q + 1 ≤ (vecSupp (fun v => Z i v)).card ∧
          ∃ t : ℕ, q + 1 ≤ t ∧ t ≤ (vecSupp (fun v => Z i v)).card ∧ G.rev.hasWalk t u u)) := by
  have hlong : ∀ (H : OrientedDigraph n), ¬H.hasDirectedCycleLe q →
      ∀ (T : Finset (Fin n)) (u w : Fin n), u ∈ T → w ∈ T →
      Relation.ReflTransGen (fun a b => a ∈ T ∧ b ∈ T ∧ H.adj a b = true) u w →
      H.adj w u = true →
      q + 1 ≤ T.card ∧ ∃ t : ℕ, q + 1 ≤ t ∧ t ≤ T.card ∧ H.hasWalk t u u := by
    intro H hHf T u w hu _ hrt hwu
    obtain ⟨t, f, hf0, hft, hfT, hfa, hfinj⟩ := reflTransGen_exists_simple_walk H T hu hrt
    have hwk : H.hasWalk t u w := by
      have h := path_to_hasWalk H t f hfa
      rwa [hf0, hft] at h
    have hcyc : H.hasWalk (t + 1) u u := H.hasWalk_trans hwk ⟨u, hwu, rfl⟩
    have ht_ge : q + 1 ≤ t + 1 := by
      by_contra hlt; push Not at hlt
      exact hHf ⟨t + 1, by omega, by omega, u, hcyc⟩
    have hcard : t + 1 ≤ T.card := by
      calc t + 1 = (Finset.univ.image f).card := by
              rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
        _ ≤ T.card := Finset.card_le_card fun x hx => by
              obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact hfT a
    exact ⟨ht_ge.trans hcard, t + 1, ht_ge, hcard, hcyc⟩
  obtain ⟨i1, j1, h1⟩ : ∃ i j : Fin n, Z i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hZ (Matrix.ext fun i j => hall i j)
  have hIne : (rowSupp Z).Nonempty := ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j1, h1⟩⟩
  have hJne : (colSupp Z).Nonempty := ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i1, h1⟩⟩
  obtain ⟨i0, hi0, hminU⟩ :=
    (rowSupp Z).exists_min_image (fun i => (vecSupp (fun v => (Z * Y) i v)).card) hIne
  obtain ⟨j0, hj0, hminV⟩ :=
    (colSupp Z).exists_min_image (fun j => (vecSupp (fun u => (X * Z) u j)).card) hJne
  by_cases hJ : G.reachIn (vecSupp (fun u => Z u j0))
      (vecSupp (fun u => Z u j0) ∩ (rowSupp Z ∩ colSupp (Z * Y))) = vecSupp (fun u => Z u j0)
  · left
    refine ⟨j0, hj0, hminV, hJ, fun u hu w hw hrt hwu =>
      hlong G hfree _ u w (Finset.mem_inter.mp hu).1 hw hrt hwu⟩
  · have hJss : G.reachIn (vecSupp (fun u => Z u j0))
        (vecSupp (fun u => Z u j0) ∩ (rowSupp Z ∩ colSupp (Z * Y))) ⊂ vecSupp (fun u => Z u j0) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨G.reachIn_subset _ _, hJ⟩
    by_cases hI : G.rev.reachIn (vecSupp (fun v => Z i0 v))
        (vecSupp (fun v => Z i0 v) ∩ (colSupp Z ∩ rowSupp (X * Z))) = vecSupp (fun v => Z i0 v)
    · right
      refine ⟨i0, hi0, hminU, hI, fun u hu w hw hrt huw =>
        hlong G.rev (G.rev_not_hasDirectedCycleLe hfree) _ u w (Finset.mem_inter.mp hu).1 hw hrt huw⟩
    · have hIss : G.rev.reachIn (vecSupp (fun v => Z i0 v))
          (vecSupp (fun v => Z i0 v) ∩ (colSupp Z ∩ rowSupp (X * Z))) ⊂ vecSupp (fun v => Z i0 v) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨G.rev.reachIn_subset _ _, hI⟩
      have hp := (eulerian_sylvester_reach_cut_primal G hEul X Y Z hXsupp hX hZYsupp
        (vecSupp (fun v => (Z * Y) i0 v)).card hminU j0 hj0 hJss).2
      have hd := (eulerian_sylvester_reach_cut_dual G hEul X Y Z hYsupp hY hXZsupp
        (vecSupp (fun u => (X * Z) u j0)).card hminV i0 hi0 hIss).2
      omega

/-! ### Part 5 — Theorem 4 (`Cycle 1 Gap B Thm 2`): Complete-Flag Overlap Classification -/

/-- **Theorem 4(a) (`Cycle 1 Gap B Thm 2`, Non-Spanning Overlap on `QFree(q)`):**
    For any `r ≤ q` and any `QFree(q)` digraph `G`, if a subset `O` carries vectors `U v` and
    proper subspaces `H v < V` (`finrank V = r`) with forced arcs `U u ∉ H v → G.adj u v = true`,
    then `finrank (span (U '' O)) < r`. -/
theorem qfree_overlap_nonspanning {n r q : ℕ} {L V : Type*}
    [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (hr : 1 ≤ r) (hdim : Module.finrank L V = r) (hrq : r ≤ q)
    (G : OrientedDigraph n) (hfree : ¬G.hasDirectedCycleLe q)
    (O : Finset (Fin n)) (U : Fin n → V) (H : Fin n → Submodule L V)
    (hH_proper : ∀ v ∈ O, H v ≠ ⊤)
    (hforced : ∀ u ∈ O, ∀ v ∈ O, U u ∉ H v → G.adj u v = true) :
    Module.finrank L (Submodule.span L (U '' (O : Set (Fin n)))) < r := by
  by_contra hge; push Not at hge
  have hspan_top : Submodule.span L (U '' (O : Set (Fin n))) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hle := Submodule.finrank_le (Submodule.span L (U '' (O : Set (Fin n))))
    omega
  -- Extract a basis `s ⊆ U '' O` of `V` and lift each basis vector to a vertex in `O`.
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent L (U '' (O : Set (Fin n)))
  have hspan_s : Submodule.span L s = ⊤ := hs_span.trans hspan_top
  let b := Module.Basis.mk hs_li (by rw [Subtype.range_coe_subtype]; exact le_of_eq hspan_s.symm)
  have hfin_s : Fintype s := Set.Finite.fintype (Set.Finite.subset (O.finite_toSet.image U) hs_sub)
  have hs_card : s.toFinset.card = r := by
    rw [Set.toFinset_card, ← Module.finrank_eq_card_basis b, hdim]
  let lift : s → Fin n := fun x => (hs_sub x.property).choose
  have hlift_mem : ∀ x : s, lift x ∈ O := fun x => (hs_sub x.property).choose_spec.1
  have hlift_eq : ∀ x : s, U (lift x) = x.val := fun x => (hs_sub x.property).choose_spec.2
  have hlift_inj : Function.Injective lift := fun x y heq =>
    Subtype.ext (by rw [← hlift_eq x, heq, hlift_eq y])
  let liftSub : {x // x ∈ s.toFinset} → Fin n := fun x => lift ⟨x.val, Set.mem_toFinset.mp x.property⟩
  let O0 : Finset (Fin n) := s.toFinset.attach.image liftSub
  have hO0_sub : O0 ⊆ O := fun v hv => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact hlift_mem _
  have hO0_card : O0.card = r := by
    have hinj : Function.Injective liftSub := fun x y h =>
      Subtype.ext (congrArg (fun z : s => z.val) (hlift_inj h))
    rw [show O0 = s.toFinset.attach.image liftSub from rfl,
      Finset.card_image_of_injective _ hinj]
    simp [hs_card]
  have hO0_ne : O0.Nonempty := Finset.card_pos.mp (by omega)
  have hdeg_rev : ∀ v ∈ O0, ∃ u ∈ O0, G.rev.adj v u = true := by
    intro v hv
    by_contra hno; push Not at hno
    have hs_in_Hv : s ⊆ (H v : Set V) := fun x hx => by
      have hux : lift ⟨x, hx⟩ ∈ O0 :=
        Finset.mem_image.mpr ⟨⟨x, Set.mem_toFinset.mpr hx⟩, Finset.mem_attach _ _, rfl⟩
      by_contra hnot
      have hadj := hforced (lift ⟨x, hx⟩) (hO0_sub hux) v (hO0_sub hv) (by rwa [hlift_eq])
      exact hno _ hux hadj
    have htop_le : (⊤ : Submodule L V) ≤ H v := by
      rw [← hspan_s]; exact Submodule.span_le.mpr hs_in_Hv
    exact hH_proper v (hO0_sub hv) (top_le_iff.mp htop_le)
  obtain ⟨t, ht1, htr, v0, hcyc⟩ := exists_cycle_of_min_outdeg_pos G.rev O0 hO0_ne hdeg_rev
  exact G.rev_not_hasDirectedCycleLe hfree ⟨t, ht1, htr.trans (by omega), v0, hcyc⟩

/-- **Theorem 4(b) (`Cycle 1 Gap B Thm 2`, Complete-Flag Overlap Theorem):**
    For every `1 ≤ r ≤ q` and every `QFree(q)` digraph `G`, if a subset `O` carries nonzero
    vectors `U v ∈ V \ {0}` (`finrank V = r`) and proper subspaces `H v < V` with `U v ∈ H v`
    and forced arcs `U u ∉ H v → G.adj u v = true`, then there exists a complete flag
    `0 = F 0 < F 1 < ... < F r = V` (`finrank (F k) = k`) such that every `v ∈ O` satisfies:
    1. `U v ∈ F (r - 1)` (non-spanning);
    2. `∃ k, 1 ≤ k ∧ k < r ∧ U v ∈ F k ∧ U v ∉ F (k - 1) ∧ F k ≤ H v`;
    3. Every forced arc `u → v` (`u, v ∈ O`, `U u ∉ H v`) goes strictly down the flag (`k(v) < k(u)`). -/
theorem qfree_overlap_complete_flag :
    ∀ (r : ℕ) {n q : ℕ} {L V : Type*}
      [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V],
      1 ≤ r → Module.finrank L V = r → r ≤ q →
      ∀ (G : OrientedDigraph n), ¬G.hasDirectedCycleLe q →
      ∀ (O : Finset (Fin n)) (U : Fin n → V) (H : Fin n → Submodule L V),
        (∀ v ∈ O, U v ≠ 0) →
        (∀ v ∈ O, H v ≠ ⊤) →
        (∀ v ∈ O, U v ∈ H v) →
        (∀ u ∈ O, ∀ v ∈ O, U u ∉ H v → G.adj u v = true) →
        ∃ F : Fin (r + 1) → Submodule L V,
          F ⟨0, by omega⟩ = ⊥ ∧
          F ⟨r, by omega⟩ = ⊤ ∧
          Monotone F ∧
          (∀ k : Fin (r + 1), Module.finrank L (F k) = k.val) ∧
          (∀ v ∈ O, U v ∈ F ⟨r - 1, by omega⟩) ∧
          (∀ v ∈ O, ∃ k : ℕ, ∃ hk : k < r, 1 ≤ k ∧
            U v ∈ F ⟨k, by omega⟩ ∧
            U v ∉ F ⟨k - 1, by omega⟩ ∧
            F ⟨k, by omega⟩ ≤ H v) := by
  intro r
  induction r with
  | zero => intro _ _ _ _ _ _ _ h1; omega
  | succ r' ih =>
      intro n q L V _ _ _ _ _ hdim hrq G hfree O U H hUne hHprop hUH hforced
      by_cases hr0 : r' = 0
      · subst hr0
        have hO_empty : O = ∅ := by
          by_contra hne
          obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hHbot : H v = ⊥ := by
            by_contra hnb
            have hpos : 0 < Module.finrank L (H v) :=
              Nat.pos_of_ne_zero (by intro hz; exact hnb (Submodule.finrank_eq_zero.mp hz))
            have hle := Submodule.finrank_le (H v)
            exact hHprop v hv (Submodule.eq_top_of_finrank_eq (by omega))
          exact hUne v hv (by rw [← Submodule.mem_bot (R := L), ← hHbot]; exact hUH v hv)
        let F : Fin 2 → Submodule L V := fun k => if k.val = 0 then ⊥ else ⊤
        refine ⟨F, by simp [F], by simp [F],
          fun a b hab => by
            dsimp only [F]
            by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;> simp [ha, hb]
            omega,
          fun k => by
            have hcongr : ∀ (A B : Submodule L V), A = B →
                Module.finrank L A = Module.finrank L B := fun _ _ h => by subst h; rfl
            by_cases hk : k.val = 0
            · have hFk : F k = ⊥ := ite_eq_left hk
              rw [hcongr _ _ hFk, finrank_bot, hk]
            · have hFk : F k = ⊤ := ite_eq_right hk
              rw [hcongr _ _ hFk, finrank_top, hdim]; have := k.isLt; omega,
          fun v hv => by rw [hO_empty] at hv; exact absurd hv (Finset.notMem_empty _),
          fun v hv => by rw [hO_empty] at hv; exact absurd hv (Finset.notMem_empty _)⟩
      · have hr'_pos : 1 ≤ r' := by omega
        -- Step 1: `S = span (U '' O)` has `finrank S ≤ r' < r' + 1`.
        let S : Submodule L V := Submodule.span L (U '' (O : Set (Fin n)))
        have hS_lt : Module.finrank L S ≤ r' := by
          have := qfree_overlap_nonspanning (by omega) hdim hrq G hfree O U H hHprop hforced
          change Module.finrank L S < r' + 1 at this
          omega
        -- Extend `S` to a hyperplane `W` of dimension `r'`.
        have hW_ex : ∃ W : Submodule L V, S ≤ W ∧ Module.finrank L W = r' := by
          have hstep : ∀ (d : ℕ) (K : Submodule L V), Module.finrank L K + d = r' →
              ∃ W : Submodule L V, K ≤ W ∧ Module.finrank L W = r' := by
            intro d; induction d with
            | zero => intro K hK; exact ⟨K, le_rfl, by omega⟩
            | succ d ihd =>
                intro K hK
                have hKne : K ≠ ⊤ := fun ht => by
                  rw [ht, finrank_top, hdim] at hK; omega
                obtain ⟨x, hx⟩ : ∃ x : V, x ∉ K := by
                  by_contra hall; push Not at hall
                  exact hKne (eq_top_iff.mpr fun x _ => hall x)
                let K' : Submodule L V := K ⊔ Submodule.span L {x}
                have hlt : Module.finrank L K < Module.finrank L K' :=
                  Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun heq =>
                    hx (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))
                have hle : Module.finrank L K' ≤ Module.finrank L K + 1 := by
                  have hmod : Module.finrank L K' + Module.finrank L (K ⊓ Submodule.span L {x} : Submodule L V) =
                      Module.finrank L K + Module.finrank L (Submodule.span L {x}) :=
                    Submodule.finrank_sup_add_finrank_inf_eq K (Submodule.span L {x})
                  have hspan_le : Module.finrank L (Submodule.span L {x}) ≤ 1 := by
                    simpa using finrank_span_le_card ({x} : Set V)
                  omega
                obtain ⟨W, hKW, hWdim⟩ := ihd K' (by omega)
                exact ⟨W, le_sup_left.trans hKW, hWdim⟩
          exact hstep (r' - Module.finrank L S) S (by omega)
        obtain ⟨W, hSW, hWdim⟩ := hW_ex
        have hU_in_W : ∀ v ∈ O, U v ∈ W := fun v hv =>
          hSW (Submodule.subset_span ⟨v, hv, rfl⟩)
        -- Step 2: Partition `O` into `O1` (`H v = W`) and `O2` (`H v ≠ W`), and apply IH to `O2` inside `W`!
        let O2 : Finset (Fin n) := O.filter fun v => H v ≠ W
        let U' : Fin n → ↥W := fun v => if hv : v ∈ O then ⟨U v, hU_in_W v hv⟩ else 0
        let H' : Fin n → Submodule L ↥W := fun v => (H v).comap W.subtype
        have hH'_prop : ∀ v ∈ O2, H' v ≠ ⊤ := fun v hv ht => by
          have hvO := (Finset.mem_filter.mp hv).1
          have hneW := (Finset.mem_filter.mp hv).2
          have hW_le : W ≤ H v := fun x hx => by
            have : (⟨x, hx⟩ : ↥W) ∈ H' v := by rw [ht]; trivial
            exact this
          have hHv_le : Module.finrank L (H v) ≤ r' := by
            by_contra hgt; push Not at hgt
            have hle := Submodule.finrank_le (H v)
            exact hHprop v hvO (Submodule.eq_top_of_finrank_eq (by omega))
          have hWeq : W = H v := Submodule.eq_of_le_of_finrank_eq hW_le
            (le_antisymm (Submodule.finrank_mono hW_le) (by rw [hWdim]; exact hHv_le))
          exact hneW hWeq.symm
        obtain ⟨Gflag, hG0, hGtop, hGmono, hGdim, _, hGflag⟩ :=
          ih hr'_pos hWdim (by omega : r' ≤ q) G hfree O2 U' H'
            (fun v hv => by
              have hvO := (Finset.mem_filter.mp hv).1
              simp only [U', dite_eq_left hvO]; intro h0
              exact hUne v hvO (congrArg Subtype.val h0))
            hH'_prop
            (fun v hv => by
              have hvO := (Finset.mem_filter.mp hv).1
              simp only [U', dite_eq_left hvO, H', Submodule.mem_comap, Submodule.coe_subtype]
              exact hUH v hvO)
            (fun u hu v hv hnot => by
              have huO := (Finset.mem_filter.mp hu).1
              have hvO := (Finset.mem_filter.mp hv).1
              simp only [U', dite_eq_left huO, H', Submodule.mem_comap, Submodule.coe_subtype] at hnot
              exact hforced u huO v hvO hnot)
        -- Step 3: Lift `Gflag` to `F : Fin (r' + 2) → Submodule L V`.
        let F : Fin (r' + 2) → Submodule L V := fun k =>
          if hk : k.val < r' + 1 then (Gflag ⟨k.val, hk⟩).map W.subtype else ⊤
        have hF0 : F ⟨0, by omega⟩ = ⊥ := by
          change (if hk : (0 : ℕ) < r' + 1 then (Gflag ⟨0, hk⟩).map W.subtype else ⊤) = ⊥
          rw [dite_eq_left (by omega : 0 < r' + 1), hG0, Submodule.map_bot]
        have hFtop : F ⟨r' + 1, by omega⟩ = ⊤ := by simp [F]
        have hFr' : F ⟨r', by omega⟩ = W := by
          simp only [F, show r' < r' + 1 by omega, ↓reduceDIte, hGtop]
          exact Submodule.map_subtype_top W
        have hFmono : Monotone F := fun a b hab => by
          dsimp only [F]
          by_cases hb : b.val < r' + 1
          · have ha : a.val < r' + 1 := by omega
            simp only [ha, hb, ↓reduceDIte]
            exact Submodule.map_mono (hGmono (show (⟨a.val, ha⟩ : Fin (r' + 1)) ≤ ⟨b.val, hb⟩ from hab))
          · simp only [hb, ↓reduceDIte]; exact le_top
        have hFdim : ∀ k : Fin (r' + 2), Module.finrank L (F k) = k.val := fun k => by
          have hcongr : ∀ (A B : Submodule L V), A = B →
              Module.finrank L A = Module.finrank L B := fun _ _ h => by subst h; rfl
          by_cases hk : k.val < r' + 1
          · have hFk : F k = (Gflag ⟨k.val, hk⟩).map W.subtype := dite_eq_left hk
            rw [hcongr _ _ hFk, Submodule.finrank_map_subtype_eq, hGdim ⟨k.val, hk⟩]
          · have hFk : F k = ⊤ := dite_eq_right hk
            rw [hcongr _ _ hFk, finrank_top, hdim]; have := k.isLt; omega
        refine ⟨F, hF0, hFtop, hFmono, hFdim,
          fun v hv => by
            have heq : (⟨r' + 1 - 1, by omega⟩ : Fin (r' + 2)) = ⟨r', by omega⟩ := rfl
            rw [heq, hFr']; exact hU_in_W v hv, ?_⟩
        intro v hv
        by_cases hH : H v = W
        · -- `v ∈ O1`: pick minimal `k` with `U v ∈ F k`.
          have hex : ∃ k : ℕ, ∃ hk : k < r' + 1, U v ∈ F ⟨k, by omega⟩ :=
            ⟨r', by omega, by rw [hFr']; exact hU_in_W v hv⟩
          let k0 := Nat.find hex
          obtain ⟨hk0_lt, hmem_k0⟩ := Nat.find_spec hex
          have hk0_pos : 1 ≤ k0 := by
            by_contra h0
            have hkz : k0 = 0 := by omega
            have hmem0 : U v ∈ F ⟨0, by omega⟩ := by
              have heq : (⟨Nat.find hex, by omega⟩ : Fin (r' + 2)) = ⟨0, by omega⟩ := Fin.ext hkz
              rwa [← heq]
            rw [hF0] at hmem0
            exact hUne v hv ((Submodule.mem_bot L).mp hmem0)
          have hnot_prev : U v ∉ F ⟨k0 - 1, by omega⟩ := fun hm =>
            Nat.find_min hex (by omega : k0 - 1 < k0) ⟨by omega, hm⟩
          have hle_Hv : F ⟨k0, by omega⟩ ≤ H v := by
            have h1 : F ⟨k0, by omega⟩ ≤ W :=
              (hFmono (show (⟨k0, by omega⟩ : Fin (r' + 2)) ≤ ⟨r', by omega⟩ by
                change k0 ≤ r'; omega)).trans_eq hFr'
            exact h1.trans_eq hH.symm
          exact ⟨k0, hk0_lt, hk0_pos, hmem_k0, hnot_prev, hle_Hv⟩
        · -- `v ∈ O2`: lift directly from `hGflag`!
          have hvO2 : v ∈ O2 := Finset.mem_filter.mpr ⟨hv, hH⟩
          obtain ⟨k, hk_lt, hk1, hmem, hnot, hle⟩ := hGflag v hvO2
          refine ⟨k, by omega, hk1, ?_, ?_, ?_⟩
          · simp only [F, show k < r' + 1 by omega, ↓reduceDIte]
            refine ⟨U' v, hmem, by simp [U', hv]⟩
          · simp only [F, show k - 1 < r' + 1 by omega, ↓reduceDIte]
            rintro ⟨w, hwG, hweq⟩
            apply hnot
            have hw_eq' : w = U' v := Subtype.ext (by simpa [U', hv] using hweq)
            rwa [← hw_eq']
          · simp only [F, show k < r' + 1 by omega, ↓reduceDIte]
            rintro _ ⟨w, hwG, rfl⟩
            exact hle hwG

end DATG.Capstone


