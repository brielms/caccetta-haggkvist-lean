/-
  LeanCH/DATG/GapComplex.lean
  §§5.9–5.11: Deterministic half-codomain kernel theorem, bilateral equalizer & coupling-cone congruence, and 4-vector gap cochain complex.
  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.OAIAndMinimalCE

open scoped BigOperators
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.9. Deterministic Half-Codomain Kernel Theorem, Bilateral Equalizer &
          Coupling-Cone Congruence, Minimal-CE Strict Cuts & C4-Coverage, and
          General Median-Order / Weighted-CSS DATG Infrastructure
    ========================================================================== -/

/-! ### Part A — Deterministic Triangle-Free Half-Codomain Kernel Theorem -/

/-- Ordered gap predicate on `D`: distinct vertices with no arc in either direction. -/
def OrientedDigraph.isGap {n : ℕ} (D : OrientedDigraph n) (i j : Fin n) : Bool :=
  decide (i ≠ j) && !D.adj i j && !D.adj j i

@[simp] lemma OrientedDigraph.isGap_eq_true_iff {n : ℕ} (D : OrientedDigraph n) (i j : Fin n) :
    D.isGap i j = true ↔ i ≠ j ∧ D.adj i j = false ∧ D.adj j i = false := by
  simp [OrientedDigraph.isGap, Bool.and_eq_true, and_assoc]

lemma OrientedDigraph.isGap_symm {n : ℕ} (D : OrientedDigraph n) (i j : Fin n) :
    D.isGap i j = D.isGap j i := by
  apply Bool.eq_iff_iff.mpr
  simp only [OrientedDigraph.isGap_eq_true_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩

@[simp] lemma OrientedDigraph.isGap_irrefl {n : ℕ} (D : OrientedDigraph n) (i : Fin n) :
    D.isGap i i = false := by
  simp [OrientedDigraph.isGap]

lemma OrientedDigraph.isGap_iff_mem_gapNbrs {n : ℕ} (D : OrientedDigraph n) (i j : Fin n) :
    D.isGap i j = true ↔ j ∈ D.gapNbrs i := by
  simp only [OrientedDigraph.isGap_eq_true_iff, OrientedDigraph.gapNbrs,
    Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- Total number of ordered gaps in `D`. -/
def gapCount {n : ℕ} (D : OrientedDigraph n) : ℕ :=
  ∑ i : Fin n, (D.gapNbrs i).card

lemma arcCount_eq_sum_ite {n : ℕ} (D : OrientedDigraph n) :
    arcCount D = ∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then 1 else 0 := by
  unfold arcCount OrientedDigraph.outNbrs
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.card_filter]

lemma gapCount_eq_sum_ite {n : ℕ} (D : OrientedDigraph n) :
    gapCount D = ∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then 1 else 0 := by
  unfold gapCount
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_filter]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, D.isGap_iff_mem_gapNbrs]

/-- Real `0/1` ordered gap matrix of `D`. -/
noncomputable def OrientedDigraph.gapMat {n : ℕ} (D : OrientedDigraph n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if D.isGap i j = true then 1 else 0

lemma OrientedDigraph.gapMat_eq {n : ℕ} (D : OrientedDigraph n) (i j : Fin n) :
    D.gapMat i j = if i = j then 0 else 1 - D.adjMat i j - D.adjMat j i := by
  simp only [OrientedDigraph.gapMat, OrientedDigraph.adjMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases h1 : D.adj i j = true
    · have h2 : D.adj j i = false := D.antisymm i j h1
      simp [hij, h1, h2]
    · have h1f : D.adj i j = false := Bool.eq_false_iff.mpr h1
      by_cases h2 : D.adj j i = true
      · simp [hij, h1f, h2]
      · have h2f : D.adj j i = false := Bool.eq_false_iff.mpr h2
        simp [hij, h1f, h2f]

/-- Block matrix space supported on a Boolean relation `R` with row block sizes `r`
    and column block sizes `c` over `𝔽`. -/
abbrev BlockMat {n : ℕ} (R : Fin n → Fin n → Bool) (r c : Fin n → ℕ) (𝔽 : Type*) :=
  ∀ p : { e : Fin n × Fin n // R e.1 e.2 = true }, Matrix (Fin (r p.1.1)) (Fin (c p.1.2)) 𝔽

/-- Extract the `(i, j)` block of a relation-supported block matrix (zero off support). -/
def blockMatGet {n : ℕ} {R : Fin n → Fin n → Bool} {r c : Fin n → ℕ} {𝔽 : Type*} [Zero 𝔽]
    (M : BlockMat R r c 𝔽) (i j : Fin n) : Matrix (Fin (r i)) (Fin (c j)) 𝔽 :=
  if h : R i j = true then M ⟨(i, j), h⟩ else 0

@[simp] lemma blockMatGet_add {n : ℕ} {R : Fin n → Fin n → Bool} {r c : Fin n → ℕ}
    {𝔽 : Type*} [AddZeroClass 𝔽] (M₁ M₂ : BlockMat R r c 𝔽) (i j : Fin n) :
    blockMatGet (M₁ + M₂) i j = blockMatGet M₁ i j + blockMatGet M₂ i j := by
  dsimp only [blockMatGet]; split_ifs <;> simp

@[simp] lemma blockMatGet_smul {n : ℕ} {R : Fin n → Fin n → Bool} {r c : Fin n → ℕ}
    {𝔽 : Type*} [Semiring 𝔽] (k : 𝔽) (M : BlockMat R r c 𝔽) (i j : Fin n) :
    blockMatGet (k • M) i j = k • blockMatGet M i j := by
  dsimp only [blockMatGet]; split_ifs <;> simp

lemma blockMatGet_eq_zero {n : ℕ} {R : Fin n → Fin n → Bool} {r c : Fin n → ℕ}
    {𝔽 : Type*} [Zero 𝔽] (M : BlockMat R r c 𝔽) {i j : Fin n} (h : R i j = false) :
    blockMatGet M i j = 0 := by
  dsimp only [blockMatGet]; simp [h]

lemma sum_subtype_prod_eq {n : ℕ} {α : Type*} [AddCommMonoid α]
    (R : Fin n → Fin n → Bool) (f : Fin n → Fin n → α) :
    (∑ p : { e : Fin n × Fin n // R e.1 e.2 = true }, f p.1.1 p.1.2) =
      ∑ i : Fin n, ∑ j : Fin n, if R i j = true then f i j else 0 := by
  have h1 : (∑ p : { e : Fin n × Fin n // R e.1 e.2 = true }, f p.1.1 p.1.2) =
      ∑ e ∈ Finset.univ.filter (fun e : Fin n × Fin n => R e.1 e.2 = true), f e.1 e.2 :=
    Finset.sum_bij (fun p _ => p.1)
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [h1, Finset.sum_filter, Fintype.sum_prod_type]

lemma finrank_BlockMat {n : ℕ} (R : Fin n → Fin n → Bool) (r c : Fin n → ℕ)
    (𝔽 : Type*) [Field 𝔽] :
    Module.finrank 𝔽 (BlockMat R r c 𝔽) =
      ∑ i : Fin n, ∑ j : Fin n, if R i j = true then r i * c j else 0 := by
  rw [Module.finrank_pi_fintype]
  have h1 : ∀ p : { e : Fin n × Fin n // R e.1 e.2 = true },
      Module.finrank 𝔽 (Matrix (Fin (r p.1.1)) (Fin (c p.1.2)) 𝔽) = r p.1.1 * c p.1.2 :=
    fun p => by simp [Module.finrank_matrix]
  simp_rw [h1]
  exact sum_subtype_prod_eq R (fun i j => r i * c j)

/-- Left gap projection `L_U : Mat_{a,b}(A) →ₗ[𝔽] Mat_{b,b}(G)`, `B ↦ π_G(U B)`. -/
def leftGapMap {n : ℕ} (D : OrientedDigraph n) (a b : Fin n → ℕ) {𝔽 : Type*} [CommSemiring 𝔽]
    (U : BlockMat D.adj b a 𝔽) :
    BlockMat D.adj a b 𝔽 →ₗ[𝔽] BlockMat D.isGap b b 𝔽 where
  toFun B p := ∑ i : Fin n, blockMatGet U p.1.1 i * blockMatGet B i p.1.2
  map_add' B₁ B₂ := by
    funext p; rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [blockMatGet_add, Matrix.mul_add]
  map_smul' k B := by
    funext p; simp only [Pi.smul_apply, blockMatGet_smul, Matrix.mul_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- Right gap projection `R_U : Mat_{a,b}(A) →ₗ[𝔽] Mat_{a,a}(G)`, `B ↦ π_G(B U)`. -/
def rightGapMap {n : ℕ} (D : OrientedDigraph n) (a b : Fin n → ℕ) {𝔽 : Type*} [CommSemiring 𝔽]
    (U : BlockMat D.adj b a 𝔽) :
    BlockMat D.adj a b 𝔽 →ₗ[𝔽] BlockMat D.isGap a a 𝔽 where
  toFun B p := ∑ j : Fin n, blockMatGet B p.1.1 j * blockMatGet U j p.1.2
  map_add' B₁ B₂ := by
    funext p; rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [blockMatGet_add, Matrix.add_mul]
  map_smul' k B := by
    funext p; simp only [Pi.smul_apply, blockMatGet_smul, Matrix.smul_mul, Finset.smul_sum,
      RingHom.id_apply]

/-- Left reverse-arc projection `L̃_U : Mat_{a,a}(G) →ₗ[𝔽] Mat_{b,a}(A^T)`, `Z ↦ π_{A^T}(U Z)`. -/
def leftAdjMap {n : ℕ} (D : OrientedDigraph n) (a b : Fin n → ℕ) {𝔽 : Type*} [CommSemiring 𝔽]
    (U : BlockMat D.adj b a 𝔽) :
    BlockMat D.isGap a a 𝔽 →ₗ[𝔽] BlockMat (fun x y => D.adj y x) b a 𝔽 where
  toFun Z p := ∑ i : Fin n, blockMatGet U p.1.1 i * blockMatGet Z i p.1.2
  map_add' Z₁ Z₂ := by
    funext p; rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [blockMatGet_add, Matrix.mul_add]
  map_smul' k Z := by
    funext p; simp only [Pi.smul_apply, blockMatGet_smul, Matrix.mul_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- Right reverse-arc projection `R̃_U : Mat_{b,b}(G) →ₗ[𝔽] Mat_{b,a}(A^T)`, `Z ↦ π_{A^T}(Z U)`. -/
def rightAdjMap {n : ℕ} (D : OrientedDigraph n) (a b : Fin n → ℕ) {𝔽 : Type*} [CommSemiring 𝔽]
    (U : BlockMat D.adj b a 𝔽) :
    BlockMat D.isGap b b 𝔽 →ₗ[𝔽] BlockMat (fun x y => D.adj y x) b a 𝔽 where
  toFun Z p := ∑ j : Fin n, blockMatGet Z p.1.1 j * blockMatGet U j p.1.2
  map_add' Z₁ Z₂ := by
    funext p; rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [blockMatGet_add, Matrix.add_mul]
  map_smul' k Z := by
    funext p; simp only [Pi.smul_apply, blockMatGet_smul, Matrix.smul_mul, Finset.smul_sum,
      RingHom.id_apply]

/-- Stacked gap-projection map `K_U : Mat_{a,b}(A) →ₗ[𝔽] Mat_{b,b}(G) × Mat_{a,a}(G)`. -/
def stackedGapMap {n : ℕ} (D : OrientedDigraph n) (a b : Fin n → ℕ) {𝔽 : Type*} [CommSemiring 𝔽]
    (U : BlockMat D.adj b a 𝔽) :
    BlockMat D.adj a b 𝔽 →ₗ[𝔽] BlockMat D.isGap b b 𝔽 × BlockMat D.isGap a a 𝔽 :=
  (leftGapMap D a b U).prod (rightGapMap D a b U)

/-- **Exact `C_3`-Free 3-Step Sandwich Double Factorization (`neon_oai_ch3_closure` Eq. 6):**
    `R̃_U ∘ L_U = L̃_U ∘ R_U` deterministically for every `U` over any commutative semiring `𝔽`. -/
theorem sandwich_double_factorization {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle) (a b : Fin n → ℕ) {𝔽 : Type*} [CommSemiring 𝔽]
    (U : BlockMat D.adj b a 𝔽) :
    (rightAdjMap D a b U).comp (leftGapMap D a b U) =
      (leftAdjMap D a b U).comp (rightGapMap D a b U) := by
  refine LinearMap.ext fun B => funext fun p => ?_
  rcases p with ⟨⟨r, c⟩, hcr⟩
  change (∑ j : Fin n, blockMatGet (leftGapMap D a b U B) r j * blockMatGet U j c) =
    (∑ i : Fin n, blockMatGet U r i * blockMatGet (rightGapMap D a b U B) i c)
  have hL : ∑ j : Fin n, blockMatGet (leftGapMap D a b U B) r j * blockMatGet U j c =
      ∑ j : Fin n, ∑ i : Fin n, blockMatGet U r i * blockMatGet B i j * blockMatGet U j c := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hgap : D.isGap r j = true
    · have hg : blockMatGet (leftGapMap D a b U B) r j =
          ∑ i : Fin n, blockMatGet U r i * blockMatGet B i j := by
        simp only [blockMatGet, hgap, ↓reduceDIte]; rfl
      rw [hg, Matrix.sum_mul]
    · rw [blockMatGet_eq_zero _ (Bool.eq_false_iff.mpr hgap), Matrix.zero_mul]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hri : D.adj r i = true
      · by_cases hij : D.adj i j = true
        · by_cases hjc : D.adj j c = true
          · exfalso; apply hgap
            rw [D.isGap_eq_true_iff]
            refine ⟨?_, ?_, ?_⟩
            · intro hrj; subst hrj; rw [D.antisymm r i hri] at hij; exact Bool.false_ne_true hij
            · cases h : D.adj r j
              · rfl
              · exact absurd ⟨r, j, c, h, hjc, hcr⟩ hfree
            · cases h : D.adj j r
              · rfl
              · exact absurd ⟨r, i, j, hri, hij, h⟩ hfree
          · rw [blockMatGet_eq_zero U (Bool.eq_false_iff.mpr hjc), Matrix.mul_zero]
        · rw [blockMatGet_eq_zero B (Bool.eq_false_iff.mpr hij), Matrix.mul_zero, Matrix.zero_mul]
      · rw [blockMatGet_eq_zero U (Bool.eq_false_iff.mpr hri), Matrix.zero_mul, Matrix.zero_mul]
  have hR : ∑ i : Fin n, blockMatGet U r i * blockMatGet (rightGapMap D a b U B) i c =
      ∑ i : Fin n, ∑ j : Fin n, blockMatGet U r i * blockMatGet B i j * blockMatGet U j c := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : blockMatGet U r i * (∑ j : Fin n, blockMatGet B i j * blockMatGet U j c) =
        ∑ j : Fin n, blockMatGet U r i * blockMatGet B i j * blockMatGet U j c := by
      rw [Matrix.mul_sum]; exact Finset.sum_congr rfl fun j _ => (Matrix.mul_assoc _ _ _).symm
    by_cases hgap : D.isGap i c = true
    · have hg : blockMatGet (rightGapMap D a b U B) i c =
          ∑ j : Fin n, blockMatGet B i j * blockMatGet U j c := by
        simp only [blockMatGet, hgap, ↓reduceDIte]; rfl
      rw [hg, hmul]
    · rw [blockMatGet_eq_zero _ (Bool.eq_false_iff.mpr hgap), Matrix.mul_zero]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hri : D.adj r i = true
      · by_cases hij : D.adj i j = true
        · by_cases hjc : D.adj j c = true
          · exfalso; apply hgap
            rw [D.isGap_eq_true_iff]
            refine ⟨?_, ?_, ?_⟩
            · intro hic; subst hic; rw [D.antisymm i j hij] at hjc; exact Bool.false_ne_true hjc
            · cases h : D.adj i c
              · rfl
              · exact absurd ⟨r, i, c, hri, h, hcr⟩ hfree
            · cases h : D.adj c i
              · rfl
              · exact absurd ⟨i, j, c, hij, hjc, h⟩ hfree
          · rw [blockMatGet_eq_zero U (Bool.eq_false_iff.mpr hjc), Matrix.mul_zero]
        · rw [blockMatGet_eq_zero B (Bool.eq_false_iff.mpr hij), Matrix.mul_zero, Matrix.zero_mul]
      · rw [blockMatGet_eq_zero U (Bool.eq_false_iff.mpr hri), Matrix.zero_mul, Matrix.zero_mul]
  rw [hL, hR, Finset.sum_comm]

/-- Nondegenerate Frobenius trace duality equivalence between `BlockMat R r c 𝔽`
    and the dual of `BlockMat Rᵀ c r 𝔽`. -/
noncomputable def blockPairEquiv {n : ℕ} (R : Fin n → Fin n → Bool)
    (r c : Fin n → ℕ) (𝔽 : Type*) [Field 𝔽] :
    BlockMat R r c 𝔽 ≃ₗ[𝔽] Module.Dual 𝔽 (BlockMat (fun x y => R y x) c r 𝔽) := by
  let Φ : BlockMat R r c 𝔽 →ₗ[𝔽] Module.Dual 𝔽 (BlockMat (fun x y => R y x) c r 𝔽) :=
    { toFun := fun M =>
        { toFun := fun N =>
            ∑ p : { e : Fin n × Fin n // R e.1 e.2 = true },
              (M p * N ⟨(p.1.2, p.1.1), p.2⟩).trace
          map_add' := fun N₁ N₂ => by
            calc ∑ p : { e : Fin n × Fin n // R e.1 e.2 = true },
                    (M p * (N₁ ⟨(p.1.2, p.1.1), p.2⟩ + N₂ ⟨(p.1.2, p.1.1), p.2⟩)).trace
                = ∑ p : { e : Fin n × Fin n // R e.1 e.2 = true },
                    ((M p * N₁ ⟨(p.1.2, p.1.1), p.2⟩).trace +
                     (M p * N₂ ⟨(p.1.2, p.1.1), p.2⟩).trace) :=
                    Finset.sum_congr rfl fun p _ => by rw [Matrix.mul_add, Matrix.trace_add]
              _ = _ := Finset.sum_add_distrib
          map_smul' := fun k N => by
            simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
              Finset.mul_sum, RingHom.id_apply] }
      map_add' := fun M₁ M₂ => LinearMap.ext fun N => by
        change ∑ p : { e : Fin n × Fin n // R e.1 e.2 = true },
            ((M₁ p + M₂ p) * N ⟨(p.1.2, p.1.1), p.2⟩).trace =
          (∑ p : { e : Fin n × Fin n // R e.1 e.2 = true },
            (M₁ p * N ⟨(p.1.2, p.1.1), p.2⟩).trace) +
          (∑ p : { e : Fin n × Fin n // R e.1 e.2 = true },
            (M₂ p * N ⟨(p.1.2, p.1.1), p.2⟩).trace)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by rw [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun k M => LinearMap.ext fun N => by
        change ∑ p : { e : Fin n × Fin n // R e.1 e.2 = true },
            ((k • M p) * N ⟨(p.1.2, p.1.1), p.2⟩).trace =
          k * ∑ p : { e : Fin n × Fin n // R e.1 e.2 = true },
            (M p * N ⟨(p.1.2, p.1.1), p.2⟩).trace
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro M hM
    funext ⟨⟨i, j⟩, hij⟩; apply Matrix.ext; intro α β
    let E : Matrix (Fin (c j)) (Fin (r i)) 𝔽 :=
      Matrix.of fun x y => if x = β ∧ y = α then 1 else 0
    let N : BlockMat (fun x y => R y x) c r 𝔽 := fun q =>
      if h : q.1.1 = j ∧ q.1.2 = i then
        h.1 ▸ h.2 ▸ E
      else 0
    have h0 : Φ M N = 0 := by rw [hM]; rfl
    change ∑ p : { e : Fin n × Fin n // R e.1 e.2 = true },
      (M p * N ⟨(p.1.2, p.1.1), p.2⟩).trace = 0 at h0
    have hsingle : ∑ p : { e : Fin n × Fin n // R e.1 e.2 = true },
        (M p * N ⟨(p.1.2, p.1.1), p.2⟩).trace = (M ⟨(i, j), hij⟩ * E).trace := by
      have hNE : N ⟨(j, i), hij⟩ = E := by dsimp only [N]; simp
      calc ∑ p : { e : Fin n × Fin n // R e.1 e.2 = true },
              (M p * N ⟨(p.1.2, p.1.1), p.2⟩).trace
          = (M ⟨(i, j), hij⟩ * N ⟨(j, i), hij⟩).trace := by
              refine Finset.sum_eq_single (⟨(i, j), hij⟩ : { e : Fin n × Fin n // R e.1 e.2 = true }) ?_
                (fun h => absurd (Finset.mem_univ _) h)
              intro p _ hne
              have hnot : ¬(p.1.2 = j ∧ p.1.1 = i) := fun ⟨h1, h2⟩ =>
                hne (Subtype.ext (Prod.ext h2 h1))
              have hNz : N ⟨(p.1.2, p.1.1), p.2⟩ = 0 := by dsimp only [N]; rw [dite_eq_right hnot]
              rw [hNz, Matrix.mul_zero, Matrix.trace_zero]
        _ = (M ⟨(i, j), hij⟩ * E).trace := by rw [hNE]
    have htr : (M ⟨(i, j), hij⟩ * E).trace = M ⟨(i, j), hij⟩ α β := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, E, Matrix.of_apply]
      have hrow : ∀ x : Fin (r i),
          (∑ y : Fin (c j), M ⟨(i, j), hij⟩ x y * if y = β ∧ x = α then (1 : 𝔽) else 0) =
            if x = α then M ⟨(i, j), hij⟩ α β else 0 := fun x => by
        by_cases hx : x = α
        · subst hx; simp
        · simp [hx]
      simp_rw [hrow]; simp
    rw [hsingle, htr] at h0
    exact h0
  have hdim : Module.finrank 𝔽 (BlockMat R r c 𝔽) =
      Module.finrank 𝔽 (Module.Dual 𝔽 (BlockMat (fun x y => R y x) c r 𝔽)) := by
    rw [Subspace.dual_finrank_eq, finrank_BlockMat, finrank_BlockMat, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : R i j = true <;> simp [mul_comm]
  exact LinearEquiv.ofBijective Φ
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Exact Frobenius transpose rank identity: `rk(L̃_U) = rk(R_U)` over every field `𝔽`. -/
theorem finrank_range_leftAdjMap_eq_rightGapMap {n : ℕ} (D : OrientedDigraph n)
    (a b : Fin n → ℕ) {𝔽 : Type*} [Field 𝔽] (U : BlockMat D.adj b a 𝔽) :
    Module.finrank 𝔽 (LinearMap.range (leftAdjMap D a b U)) =
      Module.finrank 𝔽 (LinearMap.range (rightGapMap D a b U)) := by
  let eG : BlockMat D.isGap a a 𝔽 ≃ₗ[𝔽] Module.Dual 𝔽 (BlockMat D.isGap a a 𝔽) :=
    (blockPairEquiv D.isGap a a 𝔽).trans
      (LinearEquiv.dualMap
        { toFun := fun Z p => Z ⟨p.1, show D.isGap p.1.1 p.1.2 = true by
            have hp : D.isGap p.1.2 p.1.1 = true := p.2; rwa [D.isGap_symm] at hp⟩
          invFun := fun Z p => Z ⟨p.1, show D.isGap p.1.2 p.1.1 = true by
            have hp : D.isGap p.1.1 p.1.2 = true := p.2; rwa [D.isGap_symm] at hp⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl })
  let eA : BlockMat (fun x y => D.adj y x) b a 𝔽 ≃ₗ[𝔽]
      Module.Dual 𝔽 (BlockMat D.adj a b 𝔽) :=
    blockPairEquiv (fun x y => D.adj y x) b a 𝔽
  have hcomm : eA.toLinearMap.comp (leftAdjMap D a b U) =
      (rightGapMap D a b U).dualMap.comp eG.toLinearMap := by
    refine LinearMap.ext fun Z => LinearMap.ext fun B => ?_
    change ∑ p : { e : Fin n × Fin n // D.adj e.2 e.1 = true },
        ((leftAdjMap D a b U Z p) * B ⟨(p.1.2, p.1.1), p.2⟩).trace =
      ∑ q : { e : Fin n × Fin n // D.isGap e.1 e.2 = true },
        (Z q * (rightGapMap D a b U B ⟨(q.1.2, q.1.1), by rw [D.isGap_symm]; exact q.2⟩)).trace
    have hL : ∑ p : { e : Fin n × Fin n // D.adj e.2 e.1 = true },
          ((leftAdjMap D a b U Z p) * B ⟨(p.1.2, p.1.1), p.2⟩).trace =
        ∑ r : Fin n, ∑ c : Fin n, ∑ i : Fin n,
          (blockMatGet U r i * blockMatGet Z i c * blockMatGet B c r).trace := by
      trans ∑ p : { e : Fin n × Fin n // (fun r c => D.adj c r) e.1 e.2 = true },
          ((∑ i : Fin n, blockMatGet U p.1.1 i * blockMatGet Z i p.1.2) *
            blockMatGet B p.1.2 p.1.1).trace
      · exact Finset.sum_congr rfl fun p _ => by
          have hp : D.adj p.1.2 p.1.1 = true := p.2
          simp only [blockMatGet, hp, ↓reduceDIte]; rfl
      rw [sum_subtype_prod_eq (fun r c => D.adj c r)
        (fun r c => ((∑ i : Fin n, blockMatGet U r i * blockMatGet Z i c) * blockMatGet B c r).trace)]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases h : D.adj c r = true
      · rw [ite_eq_left h, Matrix.sum_mul, Matrix.trace_sum]
      · have hf : D.adj c r = false := Bool.eq_false_iff.mpr h
        rw [ite_eq_right h, blockMatGet_eq_zero B hf]
        simp only [Matrix.mul_zero, Matrix.trace_zero, Finset.sum_const_zero]
    have hR : ∑ q : { e : Fin n × Fin n // D.isGap e.1 e.2 = true },
          (Z q * (rightGapMap D a b U B ⟨(q.1.2, q.1.1), by rw [D.isGap_symm]; exact q.2⟩)).trace =
        ∑ i : Fin n, ∑ c : Fin n, ∑ r : Fin n,
          (blockMatGet Z i c * blockMatGet B c r * blockMatGet U r i).trace := by
      trans ∑ q : { e : Fin n × Fin n // D.isGap e.1 e.2 = true },
          (blockMatGet Z q.1.1 q.1.2 *
            ∑ r : Fin n, blockMatGet B q.1.2 r * blockMatGet U r q.1.1).trace
      · exact Finset.sum_congr rfl fun q _ => by
          have hq : D.isGap q.1.1 q.1.2 = true := q.2
          simp only [blockMatGet, hq, ↓reduceDIte]; rfl
      rw [sum_subtype_prod_eq D.isGap
        (fun i c => (blockMatGet Z i c * ∑ r : Fin n, blockMatGet B c r * blockMatGet U r i).trace)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases h : D.isGap i c = true
      · rw [ite_eq_left h, Matrix.mul_sum, Matrix.trace_sum]
        exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.mul_assoc]
      · have hf : D.isGap i c = false := Bool.eq_false_iff.mpr h
        rw [ite_eq_right h, blockMatGet_eq_zero Z hf]
        simp only [Matrix.zero_mul, Matrix.trace_zero, Finset.sum_const_zero]
    rw [hL, hR]
    calc ∑ r : Fin n, ∑ c : Fin n, ∑ i : Fin n,
            (blockMatGet U r i * blockMatGet Z i c * blockMatGet B c r).trace
        = ∑ r : Fin n, ∑ i : Fin n, ∑ c : Fin n,
            (blockMatGet Z i c * blockMatGet B c r * blockMatGet U r i).trace :=
            Finset.sum_congr rfl fun r _ => by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
              rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
      _ = ∑ i : Fin n, ∑ r : Fin n, ∑ c : Fin n,
            (blockMatGet Z i c * blockMatGet B c r * blockMatGet U r i).trace := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ c : Fin n, ∑ r : Fin n,
            (blockMatGet Z i c * blockMatGet B c r * blockMatGet U r i).trace :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h1 : Module.finrank 𝔽 (LinearMap.range (leftAdjMap D a b U)) =
      Module.finrank 𝔽 (LinearMap.range (eA.toLinearMap.comp (leftAdjMap D a b U))) := by
    rw [LinearMap.range_comp]
    exact (LinearEquiv.finrank_map_eq eA _).symm
  have h2 : Module.finrank 𝔽 (LinearMap.range ((rightGapMap D a b U).dualMap.comp eG.toLinearMap)) =
      Module.finrank 𝔽 (LinearMap.range (rightGapMap D a b U).dualMap) := by
    rw [LinearMap.range_comp, eG.range, Submodule.map_top]
  rw [h1, hcomm, h2, LinearMap.finrank_range_dualMap_eq_finrank_range]

/-- Exact Frobenius transpose rank identity: `rk(R̃_U) = rk(L_U)` over every field `𝔽`. -/
theorem finrank_range_rightAdjMap_eq_leftGapMap {n : ℕ} (D : OrientedDigraph n)
    (a b : Fin n → ℕ) {𝔽 : Type*} [Field 𝔽] (U : BlockMat D.adj b a 𝔽) :
    Module.finrank 𝔽 (LinearMap.range (rightAdjMap D a b U)) =
      Module.finrank 𝔽 (LinearMap.range (leftGapMap D a b U)) := by
  let eG : BlockMat D.isGap b b 𝔽 ≃ₗ[𝔽] Module.Dual 𝔽 (BlockMat D.isGap b b 𝔽) :=
    (blockPairEquiv D.isGap b b 𝔽).trans
      (LinearEquiv.dualMap
        { toFun := fun Z p => Z ⟨p.1, show D.isGap p.1.1 p.1.2 = true by
            have hp : D.isGap p.1.2 p.1.1 = true := p.2; rwa [D.isGap_symm] at hp⟩
          invFun := fun Z p => Z ⟨p.1, show D.isGap p.1.2 p.1.1 = true by
            have hp : D.isGap p.1.1 p.1.2 = true := p.2; rwa [D.isGap_symm] at hp⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl })
  let eA : BlockMat (fun x y => D.adj y x) b a 𝔽 ≃ₗ[𝔽]
      Module.Dual 𝔽 (BlockMat D.adj a b 𝔽) :=
    blockPairEquiv (fun x y => D.adj y x) b a 𝔽
  have hcomm : eA.toLinearMap.comp (rightAdjMap D a b U) =
      (leftGapMap D a b U).dualMap.comp eG.toLinearMap := by
    refine LinearMap.ext fun Z => LinearMap.ext fun B => ?_
    change ∑ p : { e : Fin n × Fin n // D.adj e.2 e.1 = true },
        ((rightAdjMap D a b U Z p) * B ⟨(p.1.2, p.1.1), p.2⟩).trace =
      ∑ q : { e : Fin n × Fin n // D.isGap e.1 e.2 = true },
        (Z q * (leftGapMap D a b U B ⟨(q.1.2, q.1.1), by rw [D.isGap_symm]; exact q.2⟩)).trace
    have hL : ∑ p : { e : Fin n × Fin n // D.adj e.2 e.1 = true },
          ((rightAdjMap D a b U Z p) * B ⟨(p.1.2, p.1.1), p.2⟩).trace =
        ∑ r : Fin n, ∑ c : Fin n, ∑ j : Fin n,
          (blockMatGet Z r j * blockMatGet U j c * blockMatGet B c r).trace := by
      trans ∑ p : { e : Fin n × Fin n // (fun r c => D.adj c r) e.1 e.2 = true },
          ((∑ j : Fin n, blockMatGet Z p.1.1 j * blockMatGet U j p.1.2) *
            blockMatGet B p.1.2 p.1.1).trace
      · exact Finset.sum_congr rfl fun p _ => by
          have hp : D.adj p.1.2 p.1.1 = true := p.2
          simp only [blockMatGet, hp, ↓reduceDIte]; rfl
      rw [sum_subtype_prod_eq (fun r c => D.adj c r)
        (fun r c => ((∑ j : Fin n, blockMatGet Z r j * blockMatGet U j c) * blockMatGet B c r).trace)]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases h : D.adj c r = true
      · rw [ite_eq_left h, Matrix.sum_mul, Matrix.trace_sum]
      · have hf : D.adj c r = false := Bool.eq_false_iff.mpr h
        rw [ite_eq_right h, blockMatGet_eq_zero B hf]
        simp only [Matrix.mul_zero, Matrix.trace_zero, Finset.sum_const_zero]
    have hR : ∑ q : { e : Fin n × Fin n // D.isGap e.1 e.2 = true },
          (Z q * (leftGapMap D a b U B ⟨(q.1.2, q.1.1), by rw [D.isGap_symm]; exact q.2⟩)).trace =
        ∑ r : Fin n, ∑ j : Fin n, ∑ c : Fin n,
          (blockMatGet Z r j * blockMatGet U j c * blockMatGet B c r).trace := by
      trans ∑ q : { e : Fin n × Fin n // D.isGap e.1 e.2 = true },
          (blockMatGet Z q.1.1 q.1.2 *
            ∑ c : Fin n, blockMatGet U q.1.2 c * blockMatGet B c q.1.1).trace
      · exact Finset.sum_congr rfl fun q _ => by
          have hq : D.isGap q.1.1 q.1.2 = true := q.2
          simp only [blockMatGet, hq, ↓reduceDIte]; rfl
      rw [sum_subtype_prod_eq D.isGap
        (fun r j => (blockMatGet Z r j * ∑ c : Fin n, blockMatGet U j c * blockMatGet B c r).trace)]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : D.isGap r j = true
      · rw [ite_eq_left h, Matrix.mul_sum, Matrix.trace_sum]
        exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.mul_assoc]
      · have hf : D.isGap r j = false := Bool.eq_false_iff.mpr h
        rw [ite_eq_right h, blockMatGet_eq_zero Z hf]
        simp only [Matrix.zero_mul, Matrix.trace_zero, Finset.sum_const_zero]
    rw [hL, hR]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h1 : Module.finrank 𝔽 (LinearMap.range (rightAdjMap D a b U)) =
      Module.finrank 𝔽 (LinearMap.range (eA.toLinearMap.comp (rightAdjMap D a b U))) := by
    rw [LinearMap.range_comp]
    exact (LinearEquiv.finrank_map_eq eA _).symm
  have h2 : Module.finrank 𝔽 (LinearMap.range ((leftGapMap D a b U).dualMap.comp eG.toLinearMap)) =
      Module.finrank 𝔽 (LinearMap.range (leftGapMap D a b U).dualMap) := by
    rw [LinearMap.range_comp, eG.range, Submodule.map_top]
  rw [h1, hcomm, h2, LinearMap.finrank_range_dualMap_eq_finrank_range]

/-- **Sylvester's Rank Inequality** for linear maps between finite-dimensional vector spaces:
    `rk(f) + rk(g) ≤ dim(M₂) + rk(f ∘ g)`. -/
theorem sylvester_rank_ineq {𝔽 M₁ M₂ M₃ : Type*} [Field 𝔽]
    [AddCommGroup M₁] [Module 𝔽 M₁] [FiniteDimensional 𝔽 M₁]
    [AddCommGroup M₂] [Module 𝔽 M₂] [FiniteDimensional 𝔽 M₂]
    [AddCommGroup M₃] [Module 𝔽 M₃] [FiniteDimensional 𝔽 M₃]
    (g : M₁ →ₗ[𝔽] M₂) (f : M₂ →ₗ[𝔽] M₃) :
    Module.finrank 𝔽 (LinearMap.range f) + Module.finrank 𝔽 (LinearMap.range g) ≤
      Module.finrank 𝔽 M₂ + Module.finrank 𝔽 (LinearMap.range (f.comp g)) := by
  let fR := f.domRestrict (LinearMap.range g)
  have hrng : LinearMap.range fR = LinearMap.range (f.comp g) := by
    ext z; simp only [fR, LinearMap.mem_range, LinearMap.domRestrict_apply, LinearMap.comp_apply]
    constructor
    · rintro ⟨⟨y, ⟨x, rfl⟩⟩, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨⟨g x, ⟨x, rfl⟩⟩, rfl⟩
  have hker_le : Module.finrank 𝔽 (LinearMap.ker fR) ≤ Module.finrank 𝔽 (LinearMap.ker f) := by
    let ι : LinearMap.ker fR →ₗ[𝔽] LinearMap.ker f :=
      { toFun := fun v => ⟨v.1.1, v.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hι : Function.Injective ι := fun v₁ v₂ h =>
      Subtype.ext (Subtype.ext (congrArg (fun w : LinearMap.ker f => w.1) h))
    exact LinearMap.finrank_le_finrank_of_injective hι
  have h1 := LinearMap.finrank_range_add_finrank_ker fR
  rw [hrng] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  omega

/-- Abstract double-factorization Half-Codomain Kernel Theorem. -/
theorem abstract_half_codomain_kernel_bound {𝔽 M N₁ N₂ P : Type*} [Field 𝔽]
    [AddCommGroup M] [Module 𝔽 M] [FiniteDimensional 𝔽 M]
    [AddCommGroup N₁] [Module 𝔽 N₁] [FiniteDimensional 𝔽 N₁]
    [AddCommGroup N₂] [Module 𝔽 N₂] [FiniteDimensional 𝔽 N₂]
    [AddCommGroup P] [Module 𝔽 P] [FiniteDimensional 𝔽 P]
    (L : M →ₗ[𝔽] N₁) (R : M →ₗ[𝔽] N₂) (Lt : N₂ →ₗ[𝔽] P) (Rt : N₁ →ₗ[𝔽] P)
    (hfac : Rt.comp L = Lt.comp R)
    (hLt : Module.finrank 𝔽 (LinearMap.range Lt) = Module.finrank 𝔽 (LinearMap.range R))
    (hRt : Module.finrank 𝔽 (LinearMap.range Rt) = Module.finrank 𝔽 (LinearMap.range L)) :
    2 * Module.finrank 𝔽 (LinearMap.range (L.prod R)) ≤
      Module.finrank 𝔽 N₁ + Module.finrank 𝔽 N₂ ∧
    2 * Module.finrank 𝔽 M ≤
      2 * Module.finrank 𝔽 (LinearMap.ker (L.prod R)) +
        (Module.finrank 𝔽 N₁ + Module.finrank 𝔽 N₂) := by
  let K := L.prod R
  let S := Rt.comp L
  have hS_eq : S = Lt.comp R := hfac
  have hsylv1 : 2 * Module.finrank 𝔽 (LinearMap.range L) ≤
      Module.finrank 𝔽 N₁ + Module.finrank 𝔽 (LinearMap.range S) := by
    have h := sylvester_rank_ineq L Rt
    rw [hRt] at h; change _ ≤ _ + Module.finrank 𝔽 (LinearMap.range S) at h; omega
  have hsylv2 : 2 * Module.finrank 𝔽 (LinearMap.range R) ≤
      Module.finrank 𝔽 N₂ + Module.finrank 𝔽 (LinearMap.range S) := by
    have h := sylvester_rank_ineq R Lt
    rw [hLt, ← hS_eq] at h; omega
  -- Bound `rk(K) + rk(S) ≤ rk(R) + rk(L)` by projecting `range K` onto `range R`.
  let π₂ := (LinearMap.snd 𝔽 N₁ N₂).domRestrict (LinearMap.range K)
  have hπ₂_rng : LinearMap.range π₂ = LinearMap.range R := by
    ext y; simp only [π₂, LinearMap.mem_range, LinearMap.domRestrict_apply, LinearMap.snd_apply]
    constructor
    · rintro ⟨⟨⟨x, y'⟩, ⟨B, hB⟩⟩, rfl⟩
      exact ⟨B, congrArg Prod.snd hB⟩
    · rintro ⟨B, rfl⟩
      exact ⟨⟨K B, ⟨B, rfl⟩⟩, rfl⟩
  let RtL := Rt.domRestrict (LinearMap.range L)
  have hRtL_rng : LinearMap.range RtL = LinearMap.range S := by
    ext z; simp only [RtL, S, LinearMap.mem_range, LinearMap.domRestrict_apply, LinearMap.comp_apply]
    constructor
    · rintro ⟨⟨x, ⟨B, rfl⟩⟩, rfl⟩; exact ⟨B, rfl⟩
    · rintro ⟨B, rfl⟩; exact ⟨⟨L B, ⟨B, rfl⟩⟩, rfl⟩
  have hker_le : Module.finrank 𝔽 (LinearMap.ker π₂) ≤ Module.finrank 𝔽 (LinearMap.ker RtL) := by
    let ι : LinearMap.ker π₂ →ₗ[𝔽] LinearMap.ker RtL :=
      { toFun := fun v =>
          ⟨⟨v.1.1.1, by
              obtain ⟨B, hB⟩ := v.1.2
              exact ⟨B, congrArg Prod.fst hB⟩⟩,
           by
              obtain ⟨B, hB⟩ := v.1.2
              have hLB : L B = v.1.1.1 := congrArg Prod.fst hB
              have hRB : R B = 0 := (congrArg Prod.snd hB).trans v.2
              change Rt v.1.1.1 = 0
              rw [← hLB]
              have hcomp := LinearMap.congr_fun hfac B
              simp only [LinearMap.comp_apply] at hcomp
              rw [hcomp, hRB, map_zero]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hι : Function.Injective ι := fun v₁ v₂ h => by
      apply Subtype.ext; apply Subtype.ext
      have h1 : v₁.1.1.1 = v₂.1.1.1 := congrArg (fun w => w.1.1) h
      have h2 : v₁.1.1.2 = 0 := v₁.2
      have h3 : v₂.1.1.2 = 0 := v₂.2
      exact Prod.ext h1 (h2.trans h3.symm)
    exact LinearMap.finrank_le_finrank_of_injective hι
  have hrn1 := LinearMap.finrank_range_add_finrank_ker π₂
  rw [hπ₂_rng] at hrn1
  have hrn2 := LinearMap.finrank_range_add_finrank_ker RtL
  rw [hRtL_rng] at hrn2
  have hK_le : Module.finrank 𝔽 (LinearMap.range K) + Module.finrank 𝔽 (LinearMap.range S) ≤
      Module.finrank 𝔽 (LinearMap.range R) + Module.finrank 𝔽 (LinearMap.range L) := by omega
  have hrange : 2 * Module.finrank 𝔽 (LinearMap.range K) ≤
      Module.finrank 𝔽 N₁ + Module.finrank 𝔽 N₂ := by omega
  have hrnK := LinearMap.finrank_range_add_finrank_ker K
  change Module.finrank 𝔽 (LinearMap.range K) + Module.finrank 𝔽 (LinearMap.ker (L.prod R)) =
    Module.finrank 𝔽 M at hrnK
  exact ⟨hrange, by omega⟩

/-- **Deterministic Triangle-Free Half-Codomain Kernel Theorem (`neon_oai_ch3_closure` Thm 3,
    strengthened to `V = U`):** Holds deterministically for EVERY matrix `U`, EVERY field `𝔽`,
    and ALL block dimensions `a, b : Fin n → ℕ` (no generic-polynomial or Zariski hypotheses). -/
theorem deterministic_half_codomain_kernel_bound {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle) (a b : Fin n → ℕ) {𝔽 : Type*} [Field 𝔽]
    (U : BlockMat D.adj b a 𝔽) :
    let gA : ℕ := ∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then a i * a j else 0
    let gB : ℕ := ∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then b i * b j else 0
    let mAB : ℕ := ∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then a i * b j else 0
    2 * Module.finrank 𝔽 (LinearMap.range (stackedGapMap D a b U)) ≤ gA + gB ∧
    2 * mAB ≤ 2 * Module.finrank 𝔽 (LinearMap.ker (stackedGapMap D a b U)) + (gA + gB) := by
  intro gA gB mAB
  have ⟨hr, hk⟩ := abstract_half_codomain_kernel_bound
    (leftGapMap D a b U) (rightGapMap D a b U)
    (leftAdjMap D a b U) (rightAdjMap D a b U)
    (sandwich_double_factorization D hfree a b U)
    (finrank_range_leftAdjMap_eq_rightGapMap D a b U)
    (finrank_range_rightAdjMap_eq_leftGapMap D a b U)
  have h1 : Module.finrank 𝔽 (BlockMat D.isGap b b 𝔽) = gB := finrank_BlockMat D.isGap b b 𝔽
  have h2 : Module.finrank 𝔽 (BlockMat D.isGap a a 𝔽) = gA := finrank_BlockMat D.isGap a a 𝔽
  have h3 : Module.finrank 𝔽 (BlockMat D.adj a b 𝔽) = mAB := finrank_BlockMat D.adj a b 𝔽
  rw [h1, h2] at hr
  rw [h1, h2, h3] at hk
  change 2 * Module.finrank 𝔽 (LinearMap.range (stackedGapMap D a b U)) ≤ gB + gA at hr
  change 2 * mAB ≤ 2 * Module.finrank 𝔽 (LinearMap.ker (stackedGapMap D a b U)) + (gB + gA) at hk
  exact ⟨by omega, by omega⟩

/-- **Unweighted Deterministic Half-Codomain Kernel Theorem (`a = b = 1`):**
    `rk(K_U) ≤ g` and `m ≤ dim ker(K_U) + g` for every `U` over every field `𝔽`. -/
theorem deterministic_half_codomain_kernel_bound_unweighted {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle) {𝔽 : Type*} [Field 𝔽]
    (U : BlockMat D.adj (fun _ => 1) (fun _ => 1) 𝔽) :
    Module.finrank 𝔽 (LinearMap.range (stackedGapMap D (fun _ => 1) (fun _ => 1) U)) ≤
      gapCount D ∧
    arcCount D ≤
      Module.finrank 𝔽 (LinearMap.ker (stackedGapMap D (fun _ => 1) (fun _ => 1) U)) +
        gapCount D := by
  have ⟨hr, hk⟩ := deterministic_half_codomain_kernel_bound D hfree (fun _ => 1) (fun _ => 1) U
  have hm : (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then 1 * 1 else 0) = arcCount D := by
    rw [arcCount_eq_sum_ite]
  have hg : (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then 1 * 1 else 0) = gapCount D := by
    rw [gapCount_eq_sum_ite]
  rw [hg] at hr
  rw [hm, hg] at hk
  exact ⟨by omega, by omega⟩

/-! ### Part B — Bilateral Equalizer, Coupling-Cone Congruence, & Minimal-CE Strict Cuts -/

/-- **General-`t` Bilateral Equalizer Quadratic Identity (`neon_oai_ch3_closure` Eq. 10):**
    If `C_t x = (1 + δ) 1`, `C_tᵀ p = (1 + δ) 1`, and `∑ x = ∑ p = 1`, then
    `pᵀ A x - (pᵀ G p + xᵀ G x) / 2 = δ + (1 - t) pᵀ (A - Aᵀ) x / 3 + ‖p - x‖² / 6`. -/
theorem bilateral_equalizer_quad_identity {n : ℕ} (D : OrientedDigraph n)
    (t δ : ℝ) (x p : Fin n → ℝ)
    (hx : ∑ i : Fin n, x i = 1) (hp : ∑ i : Fin n, p i = 1)
    (heq_x : ∀ i : Fin n,
      ∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) + (2 + t) * D.adjMat i j +
        (1 - t) * D.adjMat j i) * x j = 1 + δ)
    (heq_p : ∀ i : Fin n,
      ∑ j : Fin n, ((if j = i then (1 : ℝ) else 0) + (2 + t) * D.adjMat j i +
        (1 - t) * D.adjMat i j) * p j = 1 + δ) :
    (∑ i : Fin n, ∑ j : Fin n, p i * D.adjMat i j * x j) -
      ((∑ i : Fin n, ∑ j : Fin n, p i * D.gapMat i j * p j) +
       (∑ i : Fin n, ∑ j : Fin n, x i * D.gapMat i j * x j)) / 2 =
      δ + (1 - t) * (∑ i : Fin n, ∑ j : Fin n, p i * (D.adjMat i j - D.adjMat j i) * x j) / 3 +
        (∑ i : Fin n, (p i - x i) ^ 2) / 6 := by
  have hlock := astra3_bilateral_lock_identity D.adjMat D.adjMat_diag t (1 + δ) x p hx hp
    (by simpa [ctOp, Matrix.of_apply] using heq_x)
    (by simpa [ctOp, Matrix.of_apply] using heq_p)
  dsimp only at hlock
  have hGp : ∑ i : Fin n, ∑ j : Fin n, p i * D.gapMat i j * p j =
      ∑ i : Fin n, ∑ j : Fin n, p i * (if i = j then 0 else 1 - D.adjMat i j - D.adjMat j i) * p j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [D.gapMat_eq]
  have hGx : ∑ i : Fin n, ∑ j : Fin n, x i * D.gapMat i j * x j =
      ∑ i : Fin n, ∑ j : Fin n, x i * (if i = j then 0 else 1 - D.adjMat i j - D.adjMat j i) * x j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [D.gapMat_eq]
  rw [hGp, hGx]
  linarith [hlock]

/-- **`t = 1` Bilateral Equalizer Quadratic Identity (`neon_oai_ch3_closure` Eq. 10 at `t = 1`):**
    If `(I + 3 A) x = (1 + δ) 1`, `(I + 3 Aᵀ) p = (1 + δ) 1`, and `∑ x = ∑ p = 1`, then
    `pᵀ A x - (pᵀ G p + xᵀ G x) / 2 = δ + (∑ i, (p i - x i)²) / 6`. -/
theorem bilateral_equalizer_quad_identity_one {n : ℕ} (D : OrientedDigraph n)
    (δ : ℝ) (x p : Fin n → ℝ)
    (hx : ∑ i : Fin n, x i = 1) (hp : ∑ i : Fin n, p i = 1)
    (heq_x : ∀ i : Fin n, x i + 3 * ∑ j ∈ D.outNbrs i, x j = 1 + δ)
    (heq_p : ∀ i : Fin n, p i + 3 * ∑ j ∈ D.inNbrs i, p j = 1 + δ) :
    (∑ i : Fin n, ∑ j : Fin n, p i * D.adjMat i j * x j) -
      ((∑ i : Fin n, ∑ j : Fin n, p i * D.gapMat i j * p j) +
       (∑ i : Fin n, ∑ j : Fin n, x i * D.gapMat i j * x j)) / 2 =
      δ + (∑ i : Fin n, (p i - x i) ^ 2) / 6 := by
  have hx' : ∀ i : Fin n,
      ∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) + (2 + 1) * D.adjMat i j +
        (1 - 1) * D.adjMat j i) * x j = 1 + δ := fun i => by
    have he : ∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) + (2 + 1) * D.adjMat i j +
        (1 - 1) * D.adjMat j i) * x j = x i + 3 * ∑ j ∈ D.outNbrs i, x j := by
      have h1 : x i = ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * x j := by simp
      have h2 : ∑ j ∈ D.outNbrs i, x j = ∑ j : Fin n, D.adjMat i j * x j := by
        rw [OrientedDigraph.outNbrs, Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => by
          dsimp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
      rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [he]; exact heq_x i
  have hp' : ∀ i : Fin n,
      ∑ j : Fin n, ((if j = i then (1 : ℝ) else 0) + (2 + 1) * D.adjMat j i +
        (1 - 1) * D.adjMat i j) * p j = 1 + δ := fun i => by
    have he : ∑ j : Fin n, ((if j = i then (1 : ℝ) else 0) + (2 + 1) * D.adjMat j i +
        (1 - 1) * D.adjMat i j) * p j = p i + 3 * ∑ j ∈ D.inNbrs i, p j := by
      have h1 : p i = ∑ j : Fin n, (if j = i then (1 : ℝ) else 0) * p j := by simp
      have h2 : ∑ j ∈ D.inNbrs i, p j = ∑ j : Fin n, D.adjMat j i * p j := by
        rw [OrientedDigraph.inNbrs, Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => by
          dsimp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
      rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [he]; exact heq_p i
  have h := bilateral_equalizer_quad_identity D 1 δ x p hx hp hx' hp'
  simpa using h

/-- **Coupling-Cone Congruence (`neon_oai_ch3_closure` Eq. 11):**
    If `(I + 3 A - J) Π = δ I` with column sums `p_i = ∑_k Π_{ki}`, then
    `Πᵀ (A - G) Π = (δ / 3) (Π + 2 Πᵀ)`. -/
theorem coupling_cone_congruence_one {n : ℕ} (D : OrientedDigraph n)
    (δ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → ℝ) (hp : ∀ i : Fin n, p i = ∑ k : Fin n, P k i)
    (hinv : ((1 : Matrix (Fin n) (Fin n) ℝ) + (3 : ℝ) • D.adjMat -
      Matrix.of fun _ _ => (1 : ℝ)) * P = δ • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    P.transpose * (D.adjMat - D.gapMat) * P =
      (δ / 3) • (P + (2 : ℝ) • P.transpose) := by
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  have hct1 : ctOp D.adjMat 1 = (1 : Matrix (Fin n) (Fin n) ℝ) + (3 : ℝ) • D.adjMat := by
    ext i j; simp only [ctOp, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  have ⟨hsym, hskew⟩ := coupling_matrix_congruences D 1 δ P p hp (by rw [hct1]; exact hinv)
  have hG_eq : (Matrix.of fun i j => if i = j then (0 : ℝ) else 1 - D.adjMat i j - D.adjMat j i) =
      D.gapMat := by ext i j; exact (D.gapMat_eq i j).symm
  rw [hG_eq] at hsym
  have hPJP : P.transpose * J * P = Matrix.vecMulVec p p := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.of_apply, mul_one,
      Matrix.vecMulVec_apply, hp i, hp j]
    rw [← Finset.mul_sum]
  have hdecomp : D.adjMat - D.gapMat =
      (1 / 2 : ℝ) • ((J - ((1 : Matrix (Fin n) (Fin n) ℝ) + (3 : ℝ) • D.gapMat)) +
        (D.adjMat - D.adjMat.transpose)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.one_apply, J, Matrix.of_apply, smul_eq_mul, D.gapMat_eq]
    by_cases h : i = j
    · subst h; simp [D.adjMat_diag]
    · simp only [h, ↓reduceIte]; ring
  rw [hdecomp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, hPJP, hsym]
  ext i j
  have hsk := congrFun (congrFun hskew i) j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
    smul_eq_mul] at hsk ⊢
  linarith

/-- **Coupling-Cone Quadratic Form (`neon_oai_ch3_closure` Eq. 11 corollary):**
    `(Π z)ᵀ (A - G) (Π z) = δ · zᵀ Π z` for every vector `z` (and in particular every `z ∈ Δ_n`). -/
theorem coupling_cone_quad_one {n : ℕ} (D : OrientedDigraph n)
    (δ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → ℝ) (hp : ∀ i : Fin n, p i = ∑ k : Fin n, P k i)
    (hinv : ((1 : Matrix (Fin n) (Fin n) ℝ) + (3 : ℝ) • D.adjMat -
      Matrix.of fun _ _ => (1 : ℝ)) * P = δ • (1 : Matrix (Fin n) (Fin n) ℝ))
    (z : Fin n → ℝ) (_hz : ∑ i : Fin n, z i = 1) :
    ∑ i : Fin n, ∑ j : Fin n,
      (P.mulVec z) i * (D.adjMat i j - D.gapMat i j) * (P.mulVec z) j =
      δ * ∑ i : Fin n, ∑ j : Fin n, z i * P i j * z j := by
  have hcong := coupling_cone_congruence_one D δ P p hp hinv
  have hlhs : ∑ i : Fin n, ∑ j : Fin n,
        (P.mulVec z) i * (D.adjMat i j - D.gapMat i j) * (P.mulVec z) j =
      ∑ a : Fin n, ∑ b : Fin n, z a * (P.transpose * (D.adjMat - D.gapMat) * P) a b * z b := by
    calc ∑ i : Fin n, ∑ j : Fin n,
            (P.mulVec z) i * (D.adjMat i j - D.gapMat i j) * (P.mulVec z) j
        = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
            z a * (P i a * (D.adjMat i j - D.gapMat i j) * P j b) * z b :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              simp only [Matrix.mulVec, dotProduct]
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            z a * (P i a * (D.adjMat i j - D.gapMat i j) * P j b) * z b := by
            trans ∑ i : Fin n, ∑ a : Fin n, ∑ j : Fin n, ∑ b : Fin n,
              z a * (P i a * (D.adjMat i j - D.gapMat i j) * P j b) * z b
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            trans ∑ i : Fin n, ∑ b : Fin n, ∑ j : Fin n,
              z a * (P i a * (D.adjMat i j - D.gapMat i j) * P j b) * z b
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            exact Finset.sum_comm
      _ = ∑ a : Fin n, ∑ b : Fin n, z a * (P.transpose * (D.adjMat - D.gapMat) * P) a b * z b :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply]
              rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  rw [hlhs, hcong]
  have hswap : ∑ a : Fin n, ∑ b : Fin n, z a * P b a * z b =
      ∑ a : Fin n, ∑ b : Fin n, z a * P a b * z b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hexp : ∑ a : Fin n, ∑ b : Fin n,
        z a * (((δ / 3) • (P + (2 : ℝ) • P.transpose)) a b) * z b =
      (δ / 3) * ((∑ a : Fin n, ∑ b : Fin n, z a * P a b * z b) +
        2 * (∑ a : Fin n, ∑ b : Fin n, z a * P b a * z b)) := by
    have hpt : ∀ a b : Fin n,
        z a * (((δ / 3) • (P + (2 : ℝ) • P.transpose)) a b) * z b =
        (δ / 3) * (z a * P a b * z b) + (δ / 3) * (2 * (z a * P b a * z b)) := fun a b => by
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hexp, hswap]; ring

/-- Out-boundary `O(S) \ S` of a vertex subset `S`. -/
def OrientedDigraph.outBoundary {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter fun j => j ∉ S ∧ ∃ i ∈ S, D.adj i j = true

/-- **Strict Subset Cut Inequality (`oai_rank_report` §3 Eq. 6):**
    On any `MinimalWeightedCH3CE`, every nonempty proper subset `S` satisfies
    `∑ p < 1 ≤ p(S) + 3 p(O(S) \ S)`. -/
theorem minimal_weighted_CE_strict_cut {n : ℕ} {D : OrientedDigraph n} {p : Fin n → ℝ}
    (hMin : MinimalWeightedCH3CE n D p) :
    ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      1 ≤ (∑ i ∈ S, p i) + 3 * (∑ j ∈ D.outBoundary S, p j) := by
  intro S hSne hSne_univ
  obtain ⟨_, hnt, hp, hrow, _⟩ := hMin.1
  have hSlt : S.card < n := by
    have hle : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
    refine lt_of_le_of_ne hle fun heq => hSne_univ ?_
    exact Finset.eq_univ_of_card S (by simpa using heq)
  let pS : ℝ := ∑ i ∈ S, p i
  have hpS_pos : 0 < pS := Finset.sum_pos (fun i _ => hp i) hSne
  have hex_i : ∃ i ∈ S, p i + 3 * ∑ j ∈ D.outNbrs i ∩ S, p j ≤ pS := by
    by_contra hall; push Not at hall
    obtain ⟨imin, himin, himin_le⟩ :=
      Finset.exists_min_image S (fun i => p i + 3 * ∑ j ∈ D.outNbrs i ∩ S, p j) hSne
    let c : ℝ := (pS + (p imin + 3 * ∑ j ∈ D.outNbrs imin ∩ S, p j)) / 2
    have hc_gt : pS < c := by dsimp only [c]; linarith [hall imin himin]
    have hc_pos : 0 < c := lt_trans hpS_pos hc_gt
    have hc_le : ∀ i ∈ S, c ≤ p i + 3 * ∑ j ∈ D.outNbrs i ∩ S, p j := fun i hi => by
      dsimp only [c]; linarith [hall imin himin, himin_le i hi]
    let eS : Fin S.card ≃ { x // x ∈ S } := S.equivFin.symm
    let DS : OrientedDigraph S.card :=
      { adj := fun u v => D.adj (eS u).1 (eS v).1
        irrefl := fun u => D.irrefl (eS u).1
        antisymm := fun u v h => D.antisymm (eS u).1 (eS v).1 h }
    let q : Fin S.card → ℝ := fun u => p (eS u).1 / c
    have hntS : ¬DS.hasDirectedTriangle := fun ⟨u, v, w, huv, hvw, hwu⟩ =>
      hnt ⟨(eS u).1, (eS v).1, (eS w).1, huv, hvw, hwu⟩
    have hq_pos : ∀ u : Fin S.card, 0 < q u := fun u => div_pos (hp (eS u).1) hc_pos
    have hq_row : ∀ u : Fin S.card, 1 ≤ q u + 3 * ∑ v ∈ DS.outNbrs u, q v := fun u => by
      have hsum_eq : ∑ v ∈ DS.outNbrs u, q v = (∑ x ∈ D.outNbrs (eS u).1 ∩ S, p x) / c := by
        rw [Finset.sum_div]
        refine Finset.sum_bij (fun v _ => (eS v).1) ?_ ?_ ?_ ?_
        · intro v hv
          simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, (eS v).2⟩
        · intro v₁ _ v₂ _ h; exact eS.injective (Subtype.ext h)
        · intro x hx
          obtain ⟨hxO, hxS⟩ := Finset.mem_inter.mp hx
          have hxadj : D.adj (eS u).1 x = true := (Finset.mem_filter.mp hxO).2
          refine ⟨eS.symm ⟨x, hxS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          change D.adj (eS u).1 (eS (eS.symm ⟨x, hxS⟩)).1 = true
          simpa using hxadj
        · intro _ _; rfl
      rw [hsum_eq]; dsimp only [q]
      rw [show p (eS u).1 / c + 3 * ((∑ x ∈ D.outNbrs (eS u).1 ∩ S, p x) / c) =
          (p (eS u).1 + 3 * ∑ x ∈ D.outNbrs (eS u).1 ∩ S, p x) / c by ring, one_le_div hc_pos]
      exact hc_le (eS u).1 (eS u).2
    have hq_sum : ∑ u : Fin S.card, q u < 1 := by
      have hsum_eq : ∑ u : Fin S.card, q u = pS / c := by
        dsimp only [q, pS]; rw [Finset.sum_div]
        refine Finset.sum_bij (fun u _ => (eS u).1) (fun u _ => (eS u).2)
          (fun u₁ _ u₂ _ h => eS.injective (Subtype.ext h))
          (fun x hx => ⟨eS.symm ⟨x, hx⟩, Finset.mem_univ _, by simp⟩)
          (fun _ _ => rfl)
      rw [hsum_eq, div_lt_one hc_pos]; exact hc_gt
    exact hMin.2 S.card hSlt DS q ⟨Finset.card_pos.mpr hSne, hntS, hq_pos, hq_row, hq_sum⟩
  obtain ⟨i, hiS, hi_le⟩ := hex_i
  have hsplit : ∑ j ∈ D.outNbrs i, p j =
      (∑ j ∈ D.outNbrs i ∩ S, p j) + (∑ j ∈ D.outNbrs i \ S, p j) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
    congr 1; ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hsub_bd : D.outNbrs i \ S ⊆ D.outBoundary S := fun j hj => by
    obtain ⟨hjO, hjnotS⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, hjnotS, i, hiS, (Finset.mem_filter.mp hjO).2⟩
  have hbd_ge : ∑ j ∈ D.outNbrs i \ S, p j ≤ ∑ j ∈ D.outBoundary S, p j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_bd fun j _ _ => le_of_lt (hp j)
  linarith [hrow i, hsplit, hi_le, hbd_ge]

/-- Edge-reversed oriented digraph `D^T`. -/
def OrientedDigraph.rev {n : ℕ} (D : OrientedDigraph n) : OrientedDigraph n where
  adj i j := D.adj j i
  irrefl i := D.irrefl i
  antisymm i j h := D.antisymm j i h

lemma OrientedDigraph.rev_not_triangle {n : ℕ} {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedTriangle) : ¬D.rev.hasDirectedTriangle :=
  fun ⟨u, v, w, huv, hvw, hwu⟩ => hfree ⟨w, v, u, hvw, huv, hwu⟩

lemma OrientedDigraph.rev_outNbrs {n : ℕ} (D : OrientedDigraph n) (i : Fin n) :
    D.rev.outNbrs i = D.inNbrs i := rfl

lemma OrientedDigraph.rev_inNbrs {n : ℕ} (D : OrientedDigraph n) (i : Fin n) :
    D.rev.inNbrs i = D.outNbrs i := rfl

/-- **Existence of a Strictly Positive Bilateral Equalizer on Every `MinimalWeightedCH3CE`:**
    Produces `q, x > 0` with `q_i + 3 q(O_i) = 1`, `x_i + 3 x(I_i) = 1`, `∑ q = ∑ x < 1`,
    such that `MinimalWeightedCH3CE n D q` and `MinimalWeightedCH3CE n D.rev x`. -/
theorem minimal_weighted_CE_exists_bilateral_equalizer {n : ℕ}
    {D : OrientedDigraph n} {p : Fin n → ℝ} (hMin : MinimalWeightedCH3CE n D p) :
    ∃ (q x : Fin n → ℝ),
      MinimalWeightedCH3CE n D q ∧
      MinimalWeightedCH3CE n D.rev x ∧
      (∀ i : Fin n, q i + 3 * ∑ j ∈ D.outNbrs i, q j = 1) ∧
      (∀ i : Fin n, x i + 3 * ∑ j ∈ D.inNbrs i, x j = 1) ∧
      (∑ i : Fin n, q i) = (∑ i : Fin n, x i) := by
  obtain ⟨hn, hnt, hp, hrow, hP_lt⟩ := hMin.1
  let B : Fin n → Fin n → ℝ := fun i j => (if i = j then 1 else 0) + 3 * D.adjMat i j
  have hB_nn : ∀ i j : Fin n, 0 ≤ B i j := fun i j => by
    dsimp only [B]; have := D.adjMat_nonneg i j; split_ifs <;> linarith
  have hB_mul : ∀ (v : Fin n → ℝ) (i : Fin n),
      ∑ j : Fin n, B i j * v j = v i + 3 * ∑ j ∈ D.outNbrs i, v j := fun v i => by
    dsimp only [B]
    have h1 : ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * v j = v i := by simp
    have h2 : ∑ j : Fin n, D.adjMat i j * v j = ∑ j ∈ D.outNbrs i, v j := by
      rw [OrientedDigraph.outNbrs, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by
        dsimp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
    rw [← h1, ← h2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hBT_mul : ∀ (v : Fin n → ℝ) (j : Fin n),
      ∑ i : Fin n, v i * B i j = v j + 3 * ∑ i ∈ D.inNbrs j, v i := fun v j => by
    dsimp only [B]
    have h1 : ∑ i : Fin n, v i * (if i = j then (1 : ℝ) else 0) = v j := by simp
    have h2 : ∑ i : Fin n, v i * D.adjMat i j = ∑ i ∈ D.inNbrs j, v i := by
      rw [OrientedDigraph.inNbrs, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by
        dsimp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
    rw [← h1, ← h2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- Minimize `∑ q` over compact feasible set `F = { q ∈ [0,1]^n | B q ≥ 1 ∧ ∑ q ≤ 1 }`.
  let F : Set (Fin n → ℝ) :=
    { q | (∀ i : Fin n, 0 ≤ q i) ∧ (∀ i : Fin n, 1 ≤ ∑ j : Fin n, B i j * q j) ∧
      (∑ i : Fin n, q i ≤ 1) }
  have hp_mem : p ∈ F :=
    ⟨fun i => le_of_lt (hp i), fun i => by rw [hB_mul]; exact hrow i, le_of_lt hP_lt⟩
  have hF_sub : F ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1 := fun q hq i _ =>
    ⟨hq.1 i, (Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ i)).trans hq.2.2⟩
  have hF_closed : IsClosed F := by
    have hEq : F = (⋂ i : Fin n, { q : Fin n → ℝ | 0 ≤ q i }) ∩
        ((⋂ i : Fin n, { q : Fin n → ℝ | 1 ≤ ∑ j : Fin n, B i j * q j }) ∩
         { q : Fin n → ℝ | ∑ i : Fin n, q i ≤ 1 }) := by
      ext q; simp [F]
    rw [hEq]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
      (IsClosed.inter
        (isClosed_iInter fun i => isClosed_le continuous_const
          (continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)))
        (isClosed_le (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const))
  have hF_comp : IsCompact F :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hF_closed hF_sub
  obtain ⟨q, hq_mem, hq_min⟩ :=
    hF_comp.exists_isMinOn ⟨p, hp_mem⟩
      (continuous_finsetSum Finset.univ fun i _ => continuous_apply i).continuousOn
  set lam : ℝ := ∑ i : Fin n, q i
  have hlam_lt : lam < 1 := lt_of_le_of_lt (hq_min hp_mem) hP_lt
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => by
    by_contra hle; push Not at hle
    have hqi0 : q i = 0 := le_antisymm hle (hq_mem.1 i)
    let S : Finset (Fin n) := Finset.univ.filter fun j => 0 < q j
    have hSne : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ j : Fin n, q j = 0 := fun j => by
        by_contra hne
        have : j ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, lt_of_le_of_ne (hq_mem.1 j) (Ne.symm hne)⟩
        rw [hempty] at this; simp at this
      have h1 := hq_mem.2.1 ⟨0, hn⟩
      simp_rw [hall0, mul_zero, Finset.sum_const_zero] at h1; norm_num at h1
    have hSlt : S.card < n := by
      have hi_not : i ∉ S := by simp [S, hqi0]
      calc S.card < Finset.univ.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, fun heq =>
                hi_not (heq ▸ Finset.mem_univ i)⟩)
        _ = n := by simp
    let eS : Fin S.card ≃ { x // x ∈ S } := S.equivFin.symm
    let DS : OrientedDigraph S.card :=
      { adj := fun u v => D.adj (eS u).1 (eS v).1
        irrefl := fun u => D.irrefl (eS u).1
        antisymm := fun u v h => D.antisymm (eS u).1 (eS v).1 h }
    let qS : Fin S.card → ℝ := fun u => q (eS u).1
    have hqS_row : ∀ u : Fin S.card, 1 ≤ qS u + 3 * ∑ v ∈ DS.outNbrs u, qS v := fun u => by
      have hsum_eq : ∑ v ∈ DS.outNbrs u, qS v = ∑ j ∈ D.outNbrs (eS u).1, q j := by
        have h1 : ∑ v ∈ DS.outNbrs u, qS v = ∑ j ∈ D.outNbrs (eS u).1 ∩ S, q j :=
          Finset.sum_bij (fun v _ => (eS v).1)
            (fun v hv => Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, (eS v).2⟩)
            (fun v₁ _ v₂ _ h => eS.injective (Subtype.ext h))
            (fun j hj => ⟨eS.symm ⟨j, (Finset.mem_inter.mp hj).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                change D.adj (eS u).1 (eS (eS.symm ⟨j, (Finset.mem_inter.mp hj).2⟩)).1 = true
                simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2⟩, by simp⟩)
            (fun _ _ => rfl)
        rw [h1]
        refine Finset.sum_subset Finset.inter_subset_left fun j hj hnot => ?_
        by_contra hne
        exact hnot (Finset.mem_inter.mpr ⟨hj, Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, lt_of_le_of_ne (hq_mem.1 j) (Ne.symm hne)⟩⟩)
      rw [hsum_eq]; dsimp only [qS]
      have h := hq_mem.2.1 (eS u).1; rwa [hB_mul] at h
    have hqS_sum : ∑ u : Fin S.card, qS u < 1 := by
      have hsum_eq : ∑ u : Fin S.card, qS u = ∑ j ∈ S, q j :=
        Finset.sum_bij (fun u _ => (eS u).1) (fun u _ => (eS u).2)
          (fun u₁ _ u₂ _ h => eS.injective (Subtype.ext h))
          (fun j hj => ⟨eS.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩)
          (fun _ _ => rfl)
      rw [hsum_eq]
      exact lt_of_le_of_lt (Finset.sum_le_univ_sum_of_nonneg hq_mem.1) hlam_lt
    exact hMin.2 S.card hSlt DS qS
      ⟨Finset.card_pos.mpr hSne,
       fun ⟨u, v, w, huv, hvw, hwu⟩ => hnt ⟨(eS u).1, (eS v).1, (eS w).1, huv, hvw, hwu⟩,
       fun u => (Finset.mem_filter.mp (eS u).2).2, hqS_row, hqS_sum⟩
  have hlam_pos : 0 < lam := Finset.sum_pos (fun i _ => hq_pos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  -- Dual cone `K = { u | ∃ y ∈ Δ_n, ∀ j, (Bᵀ y)_j ≤ u_j }` is convex and closed; show `lam⁻¹ • 1 ∈ K`.
  let Δ : Set (Fin n → ℝ) := { y | (∀ i : Fin n, 0 ≤ y i) ∧ ∑ i : Fin n, y i = 1 }
  let K : Set (Fin n → ℝ) := { u | ∃ y ∈ Δ, ∀ j : Fin n, ∑ i : Fin n, y i * B i j ≤ u j }
  have hΔ_comp : IsCompact Δ := by
    have hsub : Δ ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1 := fun y hy i _ =>
      ⟨hy.1 i, (Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)).trans (le_of_eq hy.2)⟩
    have hcl : IsClosed Δ := by
      have hEq : Δ = (⋂ i : Fin n, { y : Fin n → ℝ | 0 ≤ y i }) ∩
          { y : Fin n → ℝ | ∑ i : Fin n, y i = 1 } := by
        ext y; simp [Δ]
      rw [hEq]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const)
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub
  have hK_conv : Convex ℝ K := by
    rintro u₁ ⟨y₁, hy₁, h1⟩ u₂ ⟨y₂, hy₂, h2⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, ⟨fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hy₁.1 i, hy₂.1 i],
      by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hy₁.2, hy₂.2]; linarith⟩,
      fun j => by
        have hL : ∑ i : Fin n, (a • y₁ + b • y₂) i * B i j =
            a * (∑ i : Fin n, y₁ i * B i j) + b * (∑ i : Fin n, y₂ i * B i j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hL]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [h1 j, h2 j]⟩
  have hK_closed : IsClosed K := by
    rw [← isSeqClosed_iff_isClosed]
    intro us u hus hlim
    choose ys hys_mem hys_le using hus
    obtain ⟨y, hy_mem, φ, hφ_mono, hφ_lim⟩ := hΔ_comp.tendsto_subseq hys_mem
    refine ⟨y, hy_mem, fun j => ?_⟩
    have hL : Filter.Tendsto (fun m => ∑ i : Fin n, ys (φ m) i * B i j) Filter.atTop
        (nhds (∑ i : Fin n, y i * B i j)) :=
      tendsto_finsetSum Finset.univ fun i _ => ((tendsto_pi_nhds.mp hφ_lim) i).mul_const (B i j)
    have hR : Filter.Tendsto (fun m => us (φ m) j) Filter.atTop (nhds (u j)) :=
      (tendsto_pi_nhds.mp hlim j).comp hφ_mono.tendsto_atTop
    exact le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun m => hys_le (φ m) j)
  have hc_mem : (fun _ : Fin n => lam⁻¹) ∈ K := by
    by_contra hnot
    obtain ⟨f, α, hsep_pt, hsep_K⟩ :=
      geometric_hahn_banach_point_closed hK_conv hK_closed hnot
    let r : Fin n → ℝ := fun j => f (Pi.single j 1)
    have hf_eq : ∀ v : Fin n → ℝ, f v = ∑ j : Fin n, v j * r j := fun v => by
      have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by simp [r, smul_eq_mul]
    have hy0_mem : (Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ) ∈ Δ :=
      ⟨fun i => by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
    have hr_nn : ∀ j : Fin n, 0 ≤ r j := fun j => by
      by_contra hneg; push Not at hneg
      let t : ℝ := max 0 ((f (fun k => B ⟨0, hn⟩ k) - α) / (-r j)) + 1
      have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
      have hu_mem : (fun k => B ⟨0, hn⟩ k + t * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) ∈ K :=
        ⟨Pi.single ⟨0, hn⟩ 1, hy0_mem, fun k => by
          have hsum : ∑ i : Fin n, (Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ) i * B i k =
              B ⟨0, hn⟩ k := by
            rw [Finset.sum_eq_single ⟨0, hn⟩]
            · simp
            · intro i _ hi; simp [Pi.single_eq_of_ne hi]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hpk : 0 ≤ (Pi.single j (1 : ℝ) : Fin n → ℝ) k := by
            simp only [Pi.single_apply]; split_ifs <;> norm_num
          have hnn : 0 ≤ t * (Pi.single j (1 : ℝ) : Fin n → ℝ) k := mul_nonneg ht_nn hpk
          dsimp only; linarith⟩
      have hgt := hsep_K _ hu_mem
      have hf_add : f (fun k => B ⟨0, hn⟩ k + t * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) =
          f (fun k => B ⟨0, hn⟩ k) + t * r j := by
        rw [hf_eq, hf_eq]
        have h1 : r j = ∑ k : Fin n, (Pi.single j (1 : ℝ) : Fin n → ℝ) k * r k := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        calc ∑ k : Fin n, (B ⟨0, hn⟩ k + t * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) * r k
            = (∑ k : Fin n, B ⟨0, hn⟩ k * r k) +
              t * (∑ k : Fin n, (Pi.single j (1 : ℝ) : Fin n → ℝ) k * r k) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun k _ => by ring
          _ = _ := by rw [← h1]
      rw [hf_add] at hgt
      have htm : (f (fun k => B ⟨0, hn⟩ k) - α) / (-r j) < t := by
        dsimp only [t]; linarith [le_max_right 0 ((f (fun k => B ⟨0, hn⟩ k) - α) / (-r j))]
      have hmul := mul_lt_mul_of_pos_right htm (by linarith : 0 < -r j)
      rw [div_mul_cancel₀ _ (by linarith : -r j ≠ 0)] at hmul
      linarith
    have hBr_gt : ∀ i : Fin n, α < ∑ j : Fin n, B i j * r j := fun i => by
      have hi_mem : (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ Δ :=
        ⟨fun k => by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
      have hu_mem : (fun j => B i j) ∈ K := ⟨Pi.single i 1, hi_mem, fun j => by
        have hsum : ∑ k : Fin n, (Pi.single i (1 : ℝ) : Fin n → ℝ) k * B k j = B i j := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact le_of_eq hsum⟩
      have h := hsep_K _ hu_mem
      rwa [hf_eq] at h
    have hf_pt : lam⁻¹ * ∑ j : Fin n, r j < α := by
      have h := hsep_pt
      rw [hf_eq, ← Finset.mul_sum] at h
      exact h
    have hα_pos : 0 < α := by
      have hr_sum_nn : 0 ≤ ∑ j : Fin n, r j := Finset.sum_nonneg fun j _ => hr_nn j
      have hinv_nn : 0 ≤ lam⁻¹ := inv_nonneg.mpr (le_of_lt hlam_pos)
      exact lt_of_le_of_lt (mul_nonneg hinv_nn hr_sum_nn) hf_pt
    let q' : Fin n → ℝ := fun j => r j / α
    have hq'_row : ∀ i : Fin n, 1 ≤ ∑ j : Fin n, B i j * q' j := fun i => by
      have h := hBr_gt i
      have hdiv : ∑ j : Fin n, B i j * q' j = (∑ j : Fin n, B i j * r j) / α := by
        dsimp only [q']; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hdiv, one_le_div hα_pos]; exact le_of_lt h
    have hq'_sum_lt : ∑ j : Fin n, q' j < lam := by
      dsimp only [q']; rw [← Finset.sum_div, div_lt_iff₀ hα_pos]
      have hmul := mul_lt_mul_of_pos_left hf_pt hlam_pos
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam_pos), one_mul] at hmul
      linarith
    have hq'_mem : q' ∈ F :=
      ⟨fun j => div_nonneg (hr_nn j) (le_of_lt hα_pos), hq'_row,
       le_of_lt (lt_trans hq'_sum_lt hlam_lt)⟩
    have hge : lam ≤ ∑ j : Fin n, q' j := hq_min hq'_mem
    linarith
  obtain ⟨y0, hy0_mem, hy0_le⟩ := hc_mem
  let x : Fin n → ℝ := fun i => lam * y0 i
  have hx_nn : ∀ i : Fin n, 0 ≤ x i := fun i => mul_nonneg (le_of_lt hlam_pos) (hy0_mem.1 i)
  have hx_sum : ∑ i : Fin n, x i = lam := by
    dsimp only [x]; rw [← Finset.mul_sum, hy0_mem.2, mul_one]
  have hx_le : ∀ j : Fin n, ∑ i : Fin n, x i * B i j ≤ 1 := fun j => by
    have hL : ∑ i : Fin n, x i * B i j = lam * ∑ i : Fin n, y0 i * B i j := by
      dsimp only [x]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hL]
    calc lam * ∑ i : Fin n, y0 i * B i j
        ≤ lam * lam⁻¹ := mul_le_mul_of_nonneg_left (hy0_le j) (le_of_lt hlam_pos)
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hlam_pos)
  -- Complementary slackness forces `Bᵀ x = 1`, then minimality forces `x > 0`, then `B q = 1`.
  have hcomp_eq : ∑ j : Fin n, (1 - ∑ i : Fin n, x i * B i j) * q j = 0 ∧
      ∑ i : Fin n, x i * ((∑ j : Fin n, B i j * q j) - 1) = 0 := by
    have hswap : ∑ j : Fin n, (∑ i : Fin n, x i * B i j) * q j =
        ∑ i : Fin n, x i * (∑ j : Fin n, B i j * q j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h1 : 0 ≤ ∑ j : Fin n, (1 - ∑ i : Fin n, x i * B i j) * q j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (sub_nonneg.mpr (hx_le j)) (le_of_lt (hq_pos j))
    have h2 : 0 ≤ ∑ i : Fin n, x i * ((∑ j : Fin n, B i j * q j) - 1) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hx_nn i) (sub_nonneg.mpr (hq_mem.2.1 i))
    have hsum1 : ∑ j : Fin n, (1 - ∑ i : Fin n, x i * B i j) * q j =
        lam - ∑ j : Fin n, (∑ i : Fin n, x i * B i j) * q j := by
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]; rfl
    have hsum2 : ∑ i : Fin n, x i * ((∑ j : Fin n, B i j * q j) - 1) =
        (∑ i : Fin n, x i * (∑ j : Fin n, B i j * q j)) - lam := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hx_sum]
    exact ⟨by linarith, by linarith⟩
  have hx_eq : ∀ j : Fin n, x j + 3 * ∑ i ∈ D.inNbrs j, x i = 1 := fun j => by
    rw [← hBT_mul x j]
    have hterm0 : (1 - ∑ i : Fin n, x i * B i j) * q j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        mul_nonneg (sub_nonneg.mpr (hx_le k)) (le_of_lt (hq_pos k)))).mp hcomp_eq.1 j
        (Finset.mem_univ j)
    rcases mul_eq_zero.mp hterm0 with h | h
    · linarith
    · linarith [hq_pos j]
  have hx_pos : ∀ i : Fin n, 0 < x i := fun i => by
    by_contra hle; push Not at hle
    have hxi0 : x i = 0 := le_antisymm hle (hx_nn i)
    let S : Finset (Fin n) := Finset.univ.filter fun j => 0 < x j
    have hSne : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ j : Fin n, x j = 0 := fun j => by
        by_contra hne
        have : j ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, lt_of_le_of_ne (hx_nn j) (Ne.symm hne)⟩
        rw [hempty] at this; simp at this
      simp_rw [hall0, Finset.sum_const_zero] at hx_sum; linarith
    have hSlt : S.card < n := by
      have hi_not : i ∉ S := by simp [S, hxi0]
      calc S.card < Finset.univ.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, fun heq =>
                hi_not (heq ▸ Finset.mem_univ i)⟩)
        _ = n := by simp
    let eS : Fin S.card ≃ { x // x ∈ S } := S.equivFin.symm
    let DS : OrientedDigraph S.card :=
      { adj := fun u v => D.rev.adj (eS u).1 (eS v).1
        irrefl := fun u => D.rev.irrefl (eS u).1
        antisymm := fun u v h => D.rev.antisymm (eS u).1 (eS v).1 h }
    let xS : Fin S.card → ℝ := fun u => x (eS u).1
    have hxS_row : ∀ u : Fin S.card, 1 ≤ xS u + 3 * ∑ v ∈ DS.outNbrs u, xS v := fun u => by
      have hsum_eq : ∑ v ∈ DS.outNbrs u, xS v = ∑ j ∈ D.inNbrs (eS u).1, x j := by
        have h1 : ∑ v ∈ DS.outNbrs u, xS v = ∑ j ∈ D.inNbrs (eS u).1 ∩ S, x j :=
          Finset.sum_bij (fun v _ => (eS v).1)
            (fun v hv => Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, (eS v).2⟩)
            (fun v₁ _ v₂ _ h => eS.injective (Subtype.ext h))
            (fun j hj => ⟨eS.symm ⟨j, (Finset.mem_inter.mp hj).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                change D.adj (eS (eS.symm ⟨j, (Finset.mem_inter.mp hj).2⟩)).1 (eS u).1 = true
                simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2⟩, by simp⟩)
            (fun _ _ => rfl)
        rw [h1]
        refine Finset.sum_subset Finset.inter_subset_left fun j hj hnot => ?_
        by_contra hne
        exact hnot (Finset.mem_inter.mpr ⟨hj, Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, lt_of_le_of_ne (hx_nn j) (Ne.symm hne)⟩⟩)
      rw [hsum_eq]; dsimp only [xS]; rw [hx_eq (eS u).1]
    have hxS_sum : ∑ u : Fin S.card, xS u < 1 := by
      have hsum_eq : ∑ u : Fin S.card, xS u = ∑ j ∈ S, x j :=
        Finset.sum_bij (fun u _ => (eS u).1) (fun u _ => (eS u).2)
          (fun u₁ _ u₂ _ h => eS.injective (Subtype.ext h))
          (fun j hj => ⟨eS.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩)
          (fun _ _ => rfl)
      rw [hsum_eq]
      exact lt_of_le_of_lt (Finset.sum_le_univ_sum_of_nonneg hx_nn) (by linarith)
    exact hMin.2 S.card hSlt DS xS
      ⟨Finset.card_pos.mpr hSne,
       fun ⟨u, v, w, huv, hvw, hwu⟩ => D.rev_not_triangle hnt ⟨(eS u).1, (eS v).1, (eS w).1, huv, hvw, hwu⟩,
       fun u => (Finset.mem_filter.mp (eS u).2).2, hxS_row, hxS_sum⟩
  have hq_eq : ∀ i : Fin n, q i + 3 * ∑ j ∈ D.outNbrs i, q j = 1 := fun i => by
    rw [← hB_mul q i]
    have hterm0 : x i * ((∑ j : Fin n, B i j * q j) - 1) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        mul_nonneg (hx_nn k) (sub_nonneg.mpr (hq_mem.2.1 k)))).mp hcomp_eq.2 i
        (Finset.mem_univ i)
    rcases mul_eq_zero.mp hterm0 with h | h
    · linarith [hx_pos i]
    · linarith
  refine ⟨q, x,
    ⟨⟨hn, hnt, hq_pos, fun i => le_of_eq (hq_eq i).symm, hlam_lt⟩, hMin.2⟩,
    ⟨⟨hn, D.rev_not_triangle hnt, hx_pos, fun i => le_of_eq (hx_eq i).symm, by linarith⟩, hMin.2⟩,
    hq_eq, hx_eq, hx_sum.symm⟩

/-- **Minimal-Cut Gap Expansion (`neon_oai_ch3_closure` Eq. 4):**
    For any `MinimalWeightedCH3CE` equalizer `p` (`p_i + 3 p(O_i) = 1`), every vertex `v`
    and every nonempty `S ⊆ O_v` satisfy `2 p(S) + p_v ≤ 3 p(G_v ∩ O(S))`. -/
theorem minimal_weighted_CE_gap_expansion {n : ℕ} {D : OrientedDigraph n} {p : Fin n → ℝ}
    (hMin : MinimalWeightedCH3CE n D p)
    (heq : ∀ i : Fin n, p i + 3 * ∑ j ∈ D.outNbrs i, p j = 1) :
    ∀ (v : Fin n) (S : Finset (Fin n)), S ⊆ D.outNbrs v → S.Nonempty →
      2 * (∑ u ∈ S, p u) + p v ≤
        3 * ∑ w ∈ (D.gapNbrs v).filter (fun w => ∃ u ∈ S, D.adj u w = true), p w := by
  intro v S hS_sub hSne
  obtain ⟨_, hnt, hp, _, _⟩ := hMin.1
  have hv_not_S : v ∉ S := fun hv => by
    have hself := (Finset.mem_filter.mp (hS_sub hv)).2
    rw [D.irrefl v] at hself; exact Bool.false_ne_true hself
  have hS_ne_univ : S ≠ Finset.univ := fun huniv => hv_not_S (huniv ▸ Finset.mem_univ v)
  have hcut := minimal_weighted_CE_strict_cut hMin S hSne hS_ne_univ
  have hbd_sub : D.outBoundary S ⊆
      (D.outNbrs v \ S) ∪ (D.gapNbrs v).filter (fun w => ∃ u ∈ S, D.adj u w = true) := by
    intro w hw
    obtain ⟨hw_not_S, u, huS, huw⟩ := (Finset.mem_filter.mp hw).2
    have hvu : D.adj v u = true := (Finset.mem_filter.mp (hS_sub huS)).2
    by_cases hvw : D.adj v w = true
    · exact Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw⟩, hw_not_S⟩)
    · have hvw_f : D.adj v w = false := Bool.eq_false_iff.mpr hvw
      have hwv_ne : w ≠ v := fun h => by
        rw [h, D.antisymm v u hvu] at huw; exact Bool.false_ne_true huw
      have hwv_f : D.adj w v = false := by
        cases h : D.adj w v
        · rfl
        · exact absurd ⟨v, u, w, hvu, huw, h⟩ hnt
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv_ne, hvw_f, hwv_f⟩, u, huS, huw⟩)
  have hbd_le : ∑ w ∈ D.outBoundary S, p w ≤
      (∑ w ∈ D.outNbrs v \ S, p w) +
      (∑ w ∈ (D.gapNbrs v).filter (fun w => ∃ u ∈ S, D.adj u w = true), p w) := by
    calc ∑ w ∈ D.outBoundary S, p w
        ≤ ∑ w ∈ (D.outNbrs v \ S) ∪
            (D.gapNbrs v).filter (fun w => ∃ u ∈ S, D.adj u w = true), p w :=
            Finset.sum_le_sum_of_subset_of_nonneg hbd_sub fun w _ _ => le_of_lt (hp w)
      _ ≤ _ := by
          have hui := Finset.sum_union_inter (s₁ := D.outNbrs v \ S)
            (s₂ := (D.gapNbrs v).filter (fun w => ∃ u ∈ S, D.adj u w = true)) (f := p)
          have hnn : 0 ≤ ∑ w ∈ (D.outNbrs v \ S) ∩
              (D.gapNbrs v).filter (fun w => ∃ u ∈ S, D.adj u w = true), p w :=
            Finset.sum_nonneg fun w _ => le_of_lt (hp w)
          linarith
  have hOv_split : ∑ w ∈ D.outNbrs v, p w =
      (∑ u ∈ S, p u) + (∑ w ∈ D.outNbrs v \ S, p w) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS_sub]
  linarith [heq v, hcut, hbd_le, hOv_split]

/-- **No Dominated In-Neighborhoods (`oai_rank_report` §3):**
    On any `MinimalWeightedCH3CE`, no distinct vertices `u ≠ v` satisfy `I(u) ⊆ I(v)`. -/
theorem minimal_weighted_CE_no_in_domination {n : ℕ} {D : OrientedDigraph n} {p : Fin n → ℝ}
    (hMin : MinimalWeightedCH3CE n D p) :
    ∀ u v : Fin n, u ≠ v → ¬(D.inNbrs u ⊆ D.inNbrs v) := by
  intro u v huv hsub
  obtain ⟨_, hnt, hp, hrow, hP_lt⟩ := hMin.1
  have hvu_false : D.adj v u = false := by
    cases h : D.adj v u
    · rfl
    · have hv_in : v ∈ D.inNbrs u := Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
      have hv_self := (Finset.mem_filter.mp (hsub hv_in)).2
      rw [D.irrefl v] at hv_self; exact absurd hv_self (by decide)
  let S : Finset (Fin n) := Finset.univ.erase u
  have hScard : S.card < n := by
    have : S.card = n - 1 := by simp [S]
    have hpos : 0 < n := hMin.1.1
    omega
  have hvS : v ∈ S := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  let eS : Fin S.card ≃ { x // x ∈ S } := S.equivFin.symm
  let DS : OrientedDigraph S.card :=
    { adj := fun a b => D.adj (eS a).1 (eS b).1
      irrefl := fun a => D.irrefl (eS a).1
      antisymm := fun a b h => D.antisymm (eS a).1 (eS b).1 h }
  let qf : Fin n → ℝ := fun x => if x = v then p v + p u else p x
  let q : Fin S.card → ℝ := fun a => qf (eS a).1
  have hq_pos : ∀ a : Fin S.card, 0 < q a := fun a => by
    dsimp only [q, qf]; split_ifs
    · linarith [hp v, hp u]
    · exact hp _
  have hq_sum : ∑ a : Fin S.card, q a < 1 := by
    have h1 : ∑ a : Fin S.card, q a = ∑ x ∈ S, qf x :=
      Finset.sum_bij (fun a _ => (eS a).1) (fun a _ => (eS a).2)
        (fun a₁ _ a₂ _ h => eS.injective (Subtype.ext h))
        (fun x hx => ⟨eS.symm ⟨x, hx⟩, Finset.mem_univ _, by simp⟩)
        (fun _ _ => rfl)
    have h2 : ∑ x ∈ S, qf x = ∑ x : Fin n, p x := by
      have hsplit : ∑ x ∈ S, qf x = p u + ∑ x ∈ S, p x := by
        have hdiff : ∑ x ∈ S, qf x - ∑ x ∈ S, p x = ∑ x ∈ S, (if x = v then p u else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => by dsimp only [qf]; split_ifs with h <;> [rw [h]; skip] <;> ring
        have hite : ∑ x ∈ S, (if x = v then p u else 0) = p u := by simp [hvS]
        linarith
      rw [hsplit]
      exact Finset.add_sum_erase Finset.univ p (Finset.mem_univ u)
    rw [h1, h2]; exact hP_lt
  have hq_row : ∀ a : Fin S.card, 1 ≤ q a + 3 * ∑ b ∈ DS.outNbrs a, q b := fun a => by
    set w : Fin n := (eS a).1
    have hw_ne_u : w ≠ u := (Finset.mem_erase.mp (eS a).2).1
    have hsum_eq : ∑ b ∈ DS.outNbrs a, q b = ∑ x ∈ D.outNbrs w ∩ S, qf x :=
      Finset.sum_bij (fun b _ => (eS b).1)
        (fun b hb => Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, (eS b).2⟩)
        (fun b₁ _ b₂ _ h => eS.injective (Subtype.ext h))
        (fun x hx => ⟨eS.symm ⟨x, (Finset.mem_inter.mp hx).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change D.adj w (eS (eS.symm ⟨x, (Finset.mem_inter.mp hx).2⟩)).1 = true
            simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2⟩, by simp⟩)
        (fun _ _ => rfl)
    rw [hsum_eq]
    have hge_p : ∑ x ∈ D.outNbrs w, p x ≤ ∑ x ∈ D.outNbrs w ∩ S, qf x := by
      by_cases huw : u ∈ D.outNbrs w
      · have hwu : D.adj w u = true := (Finset.mem_filter.mp huw).2
        have hwv : D.adj w v = true := (Finset.mem_filter.mp
          (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu⟩))).2
        have hv_in : v ∈ D.outNbrs w ∩ S :=
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hwv⟩, hvS⟩
        have hdiff : ∑ x ∈ D.outNbrs w ∩ S, qf x - ∑ x ∈ D.outNbrs w ∩ S, p x = p u := by
          rw [← Finset.sum_sub_distrib]
          have hpt : ∀ x ∈ D.outNbrs w ∩ S, qf x - p x = if x = v then p u else 0 :=
            fun x _ => by dsimp only [qf]; split_ifs with h <;> [rw [h]; skip] <;> ring
          rw [Finset.sum_congr rfl hpt]; simp [hv_in]
        have hsplit : ∑ x ∈ D.outNbrs w, p x = p u + ∑ x ∈ D.outNbrs w ∩ S, p x := by
          have heq_er : D.outNbrs w ∩ S = (D.outNbrs w).erase u := by
            ext x; simp [S, and_comm]
          rw [heq_er]
          exact (Finset.add_sum_erase (D.outNbrs w) p huw).symm
        linarith
      · have heq_inter : D.outNbrs w ∩ S = D.outNbrs w := by
          ext x; simp only [Finset.mem_inter, S, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => h.1, fun h => ⟨h, fun hxu => huw (hxu ▸ h)⟩⟩
        rw [heq_inter]
        exact Finset.sum_le_sum fun x _ => by
          dsimp only [qf]; split_ifs with h <;> [rw [h]; skip] <;> linarith [hp u]
    have hq_ge_p : p w ≤ q a := by
      dsimp only [q, qf]; split_ifs with h
      · have hwv : w = v := h; rw [hwv]; linarith [hp u]
      · linarith [hp u]
    linarith [hrow w, hq_ge_p, hge_p]
  exact hMin.2 S.card hScard DS q
    ⟨Finset.card_pos.mpr ⟨v, hvS⟩,
     fun ⟨a, b, c, hab, hbc, hca⟩ => hnt ⟨(eS a).1, (eS b).1, (eS c).1, hab, hbc, hca⟩,
     hq_pos, hq_row, hq_sum⟩

/-- **Every Arc Lies on a Directed `C_4` (`oai_rank_report` §3):**
    On any `MinimalWeightedCH3CE` with `IsSaturatedTF D`, every arc `u → v` extends to a
    4-vertex directed cycle `u → v → t → z → u`. -/
theorem minimal_weighted_CE_arc_on_C4 {n : ℕ} {D : OrientedDigraph n} {p : Fin n → ℝ}
    (hMin : MinimalWeightedCH3CE n D p) (hSat : IsSaturatedTF D) :
    ∀ u v : Fin n, D.adj u v = true →
      ∃ z t : Fin n, z ≠ u ∧ z ≠ v ∧ t ≠ u ∧ t ≠ v ∧ z ≠ t ∧
        D.adj v t = true ∧ D.adj t z = true ∧ D.adj z u = true := by
  intro u v huv
  have huv_ne : u ≠ v := fun h => by
    subst h; rw [D.irrefl u] at huv; exact Bool.false_ne_true huv
  have hnot_sub := minimal_weighted_CE_no_in_domination hMin u v huv_ne
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨z, hzu_mem, hzv_not⟩ := hnot_sub
  have hzu : D.adj z u = true := (Finset.mem_filter.mp hzu_mem).2
  have hzv_f : D.adj z v = false := by
    cases h : D.adj z v
    · rfl
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩) hzv_not
  have hzu_ne : z ≠ u := fun h => by
    subst h; rw [D.irrefl z] at hzu; exact Bool.false_ne_true hzu
  have hzv_ne : z ≠ v := fun h => by
    subst h; rw [D.antisymm u z huv] at hzu; exact Bool.false_ne_true hzu
  have hvz_f : D.adj v z = false := by
    cases h : D.adj v z
    · rfl
    · exact absurd ⟨u, v, z, huv, h, hzu⟩ hMin.1.2.1
  have hz_sec := hSat v z hzv_ne.symm hvz_f hzv_f
  obtain ⟨t, ht_out, htz⟩ := (Finset.mem_filter.mp hz_sec).2.2.2.2
  have hvt : D.adj v t = true := (Finset.mem_filter.mp ht_out).2
  have htu_ne : t ≠ u := fun h => by
    subst h; rw [D.antisymm t v huv] at hvt; exact Bool.false_ne_true hvt
  have htv_ne : t ≠ v := fun h => by
    subst h; rw [D.irrefl t] at hvt; exact Bool.false_ne_true hvt
  have hzt_ne : z ≠ t := fun h => by
    subst h; rw [D.irrefl z] at htz; exact Bool.false_ne_true htz
  exact ⟨z, t, hzu_ne, hzv_ne, htu_ne, htv_ne, hzt_ne, hvt, htz, hzu⟩

/-- **Strict Positive Stacked Kernel Bound from Bilateral Equalizers (`neon_oai_ch3_closure` Thm 3):**
    For any normalized bilateral equalizer pair `(x, p)` with `(I + 3 A) x = (1 + δ) 1`,
    `(I + 3 Aᵀ) p = (1 + δ) 1`, `δ ≥ 0`, and any positive scaling `M > 0` with integer block
    dimensions `a i = M * p i`, `b i = M * x i`, EVERY stacked map `K_U` over ANY field `𝔽` obeys
    `M² * (δ + ‖p - x‖² / 6) ≤ dim ker(K_U)` (strictly positive whenever `δ > 0` or `p ≠ x`). -/
theorem bilateral_equalizer_pos_stacked_kernel {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle)
    (δ : ℝ) (hδ : 0 ≤ δ) (x p : Fin n → ℝ)
    (hx : ∑ i : Fin n, x i = 1) (hp : ∑ i : Fin n, p i = 1)
    (heq_x : ∀ i : Fin n, x i + 3 * ∑ j ∈ D.outNbrs i, x j = 1 + δ)
    (heq_p : ∀ i : Fin n, p i + 3 * ∑ j ∈ D.inNbrs i, p j = 1 + δ)
    (M : ℝ) (hM : 0 < M) (a b : Fin n → ℕ)
    (ha : ∀ i : Fin n, (a i : ℝ) = M * p i) (hb : ∀ i : Fin n, (b i : ℝ) = M * x i)
    {𝔽 : Type*} [Field 𝔽] (U : BlockMat D.adj b a 𝔽) :
    M ^ 2 * (δ + (∑ i : Fin n, (p i - x i) ^ 2) / 6) ≤
      (Module.finrank 𝔽 (LinearMap.ker (stackedGapMap D a b U)) : ℝ) ∧
    (0 < δ ∨ p ≠ x → 0 < Module.finrank 𝔽 (LinearMap.ker (stackedGapMap D a b U))) := by
  have ⟨_, hk⟩ := deterministic_half_codomain_kernel_bound D hfree a b U
  have hkR : 2 * ((∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then a i * b j else 0 : ℕ) : ℝ) ≤
      2 * (Module.finrank 𝔽 (LinearMap.ker (stackedGapMap D a b U)) : ℝ) +
      (((∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then a i * a j else 0 : ℕ) : ℝ) +
       ((∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then b i * b j else 0 : ℕ) : ℝ)) := by
    exact_mod_cast hk
  have hcastA : ((∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then a i * b j else 0 : ℕ) : ℝ) =
      M ^ 2 * ∑ i : Fin n, ∑ j : Fin n, p i * D.adjMat i j * x j := by
    push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [OrientedDigraph.adjMat, Matrix.of_apply]
    by_cases h : D.adj i j = true <;> simp [h, ha i, hb j]; ring
  have hcastGa : ((∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then a i * a j else 0 : ℕ) : ℝ) =
      M ^ 2 * ∑ i : Fin n, ∑ j : Fin n, p i * D.gapMat i j * p j := by
    push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [OrientedDigraph.gapMat, Matrix.of_apply]
    by_cases h : D.isGap i j = true <;> simp [h, ha i, ha j]; ring
  have hcastGb : ((∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then b i * b j else 0 : ℕ) : ℝ) =
      M ^ 2 * ∑ i : Fin n, ∑ j : Fin n, x i * D.gapMat i j * x j := by
    push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [OrientedDigraph.gapMat, Matrix.of_apply]
    by_cases h : D.isGap i j = true <;> simp [h, hb i, hb j]; ring
  rw [hcastA, hcastGa, hcastGb] at hkR
  have hid := bilateral_equalizer_quad_identity_one D δ x p hx hp heq_x heq_p
  have hbound : M ^ 2 * (δ + (∑ i : Fin n, (p i - x i) ^ 2) / 6) ≤
      (Module.finrank 𝔽 (LinearMap.ker (stackedGapMap D a b U)) : ℝ) := by
    have hmul := congrArg (M ^ 2 * ·) hid
    linarith [hkR, hmul]
  refine ⟨hbound, fun hstrict => ?_⟩
  have hpos : 0 < δ + (∑ i : Fin n, (p i - x i) ^ 2) / 6 := by
    rcases hstrict with hδp | hne
    · have : 0 ≤ ∑ i : Fin n, (p i - x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    · have hex : ∃ i : Fin n, p i ≠ x i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      have hsq : 0 < (p i - x i) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi)
      have hsum : 0 < ∑ j : Fin n, (p j - x j) ^ 2 :=
        lt_of_lt_of_le hsq (Finset.single_le_sum (fun j _ => sq_nonneg (p j - x j))
          (Finset.mem_univ i))
      linarith
  have hreal_pos : (0 : ℝ) < (Module.finrank 𝔽 (LinearMap.ker (stackedGapMap D a b U)) : ℝ) :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos hM) hpos) hbound
  exact_mod_cast hreal_pos

/-! ### Part C — General Median-Order & Weighted-CSS DATG Machinery (`paradigm_median_css`) -/

/-- Relabeling of `D` by a vertex permutation `π` (placing vertex `π i` at position `i`). -/
def OrientedDigraph.relabel {n : ℕ} (D : OrientedDigraph n) (π : Equiv.Perm (Fin n)) :
    OrientedDigraph n where
  adj i j := D.adj (π i) (π j)
  irrefl i := D.irrefl (π i)
  antisymm i j h := D.antisymm (π i) (π j) h

lemma OrientedDigraph.relabel_not_triangle {n : ℕ} {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedTriangle) (π : Equiv.Perm (Fin n)) :
    ¬(D.relabel π).hasDirectedTriangle :=
  fun ⟨u, v, w, huv, hvw, hwu⟩ => hfree ⟨π u, π v, π w, huv, hvw, hwu⟩

/-- Simultaneously reverse vertex order and arc orientations (preserves backward arcs). -/
def OrientedDigraph.revOrder {n : ℕ} (D : OrientedDigraph n) : OrientedDigraph n where
  adj i j := D.adj (Fin.rev j) (Fin.rev i)
  irrefl i := D.irrefl (Fin.rev i)
  antisymm i j h := D.antisymm (Fin.rev j) (Fin.rev i) h

/-- Backward arcs `B_π = {(k, i) ∈ A : i < k}` in the canonical `Fin n` order. -/
def OrientedDigraph.backwardArcs {n : ℕ} (D : OrientedDigraph n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.2 < e.1 ∧ D.adj e.1 e.2 = true

/-- Forward arcs `F_π = {(i, j) ∈ A : i < j}` in the canonical `Fin n` order. -/
def OrientedDigraph.forwardArcs {n : ℕ} (D : OrientedDigraph n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ D.adj e.1 e.2 = true

/-- Support of `F_π²`: pairs `(i, k)` with a forward 2-path `i → j → k` (`i < j < k`). -/
def OrientedDigraph.forwardTwoStep {n : ℕ} (D : OrientedDigraph n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e =>
    ∃ j : Fin n, e.1 < j ∧ j < e.2 ∧ D.adj e.1 j = true ∧ D.adj j e.2 = true

/-- Weighted feedback-arc-set cost `β_w(D) = ∑_{(k,i) ∈ B} w_k w_i` in the canonical `Fin n` order. -/
def weightedFAS {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) : ℝ :=
  ∑ e ∈ D.backwardArcs, w e.1 * w e.2

lemma weightedFAS_const_one {n : ℕ} (D : OrientedDigraph n) :
    weightedFAS D (fun _ => (1 : ℝ)) = (D.backwardArcs.card : ℝ) := by
  simp [weightedFAS]

/-- The canonical `Fin n` ordering is a weighted median order for `(D, w)`. -/
def IsWeightedMedianOrder {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) : Prop :=
  ∀ π : Equiv.Perm (Fin n), weightedFAS D w ≤ weightedFAS (D.relabel π) (w ∘ π)

/-- The canonical `Fin n` ordering is an unweighted median order for `D`. -/
def IsMedianOrder {n : ℕ} (D : OrientedDigraph n) : Prop :=
  IsWeightedMedianOrder D (fun _ => (1 : ℝ))

lemma isMedianOrder_iff_card {n : ℕ} (D : OrientedDigraph n) :
    IsMedianOrder D ↔ ∀ π : Equiv.Perm (Fin n), D.backwardArcs.card ≤ (D.relabel π).backwardArcs.card := by
  unfold IsMedianOrder IsWeightedMedianOrder
  constructor
  · intro h π
    have hπ := h π
    simp only [Function.comp_def, weightedFAS_const_one] at hπ
    exact_mod_cast hπ
  · intro h π
    have hπ : (D.backwardArcs.card : ℝ) ≤ ((D.relabel π).backwardArcs.card : ℝ) := by exact_mod_cast h π
    change weightedFAS D (fun _ => (1 : ℝ)) ≤ weightedFAS (D.relabel π) (fun _ => (1 : ℝ))
    rw [weightedFAS_const_one, weightedFAS_const_one]; exact hπ

theorem exists_weighted_median_order {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) :
    ∃ π : Equiv.Perm (Fin n), IsWeightedMedianOrder (D.relabel π) (w ∘ π) := by
  obtain ⟨π, _, hπ⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin n)))
      (fun σ => weightedFAS (D.relabel σ) (w ∘ σ)) ⟨Equiv.refl _, Finset.mem_univ _⟩
  refine ⟨π, fun τ => ?_⟩
  have h := hπ (π * τ) (Finset.mem_univ _)
  have hrel : (D.relabel π).relabel τ = D.relabel (π * τ) := rfl
  have hw : (w ∘ π) ∘ τ = w ∘ (π * τ) := rfl
  rw [hrel, hw]; exact h

theorem exists_median_order {n : ℕ} (D : OrientedDigraph n) :
    ∃ π : Equiv.Perm (Fin n), IsMedianOrder (D.relabel π) :=
  exists_weighted_median_order D (fun _ => (1 : ℝ))

private def moveLeftPerm {n : ℕ} (i k : Fin n) (hik : i < k) : Equiv.Perm (Fin n) where
  toFun j :=
    if h1 : j < i then j
    else if h2 : j = i then k
    else if h3 : j ≤ k then ⟨j.val - 1, by omega⟩
    else j
  invFun j :=
    if h1 : j < i then j
    else if h2 : j = k then i
    else if h3 : j < k then ⟨j.val + 1, by omega⟩
    else j
  left_inv j := by
    have hikv : i.val < k.val := hik
    by_cases h1 : j < i
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : j = i
      · subst h2
        have hki : ¬(k < j) := not_lt_of_gt hik
        simp only [show ¬(j < j) from lt_irrefl j, ↓reduceDIte, hki]
      · by_cases h3 : j ≤ k
        · have hj1 : i.val < j.val := by
            have := Fin.val_ne_of_ne h2; have := not_lt.mp h1; omega
          have hj2 : j.val ≤ k.val := h3
          simp only [h1, h2, h3, ↓reduceDIte]
          have ha : ¬((⟨j.val - 1, by omega⟩ : Fin n) < i) := by
            change ¬(j.val - 1 < i.val); omega
          have hb : (⟨j.val - 1, by omega⟩ : Fin n) ≠ k := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hc : (⟨j.val - 1, by omega⟩ : Fin n) < k := by
            change j.val - 1 < k.val; omega
          simp only [ha, hb, hc, ↓reduceDIte]
          exact Fin.ext (show j.val - 1 + 1 = j.val by omega)
        · have hj3 : k.val < j.val := not_le.mp h3
          simp only [h1, h2, h3, ↓reduceDIte]
          have hb : j ≠ k := fun h => by rw [h] at hj3; omega
          have hc : ¬(j < k) := by change ¬(j.val < k.val); omega
          simp only [hb, hc, ↓reduceDIte]
  right_inv j := by
    have hikv : i.val < k.val := hik
    by_cases h1 : j < i
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : j = k
      · subst h2
        have hki : ¬(j < i) := not_lt_of_gt hik
        simp only [hki, ↓reduceDIte, show ¬(i < i) from lt_irrefl i]
      · by_cases h3 : j < k
        · have hj1 : i.val ≤ j.val := not_lt.mp h1
          have hj2 : j.val < k.val := h3
          simp only [h1, h2, h3, ↓reduceDIte]
          have ha : ¬((⟨j.val + 1, by omega⟩ : Fin n) < i) := by
            change ¬(j.val + 1 < i.val); omega
          have hb : (⟨j.val + 1, by omega⟩ : Fin n) ≠ i := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hc : (⟨j.val + 1, by omega⟩ : Fin n) ≤ k := by
            change j.val + 1 ≤ k.val; omega
          simp only [ha, hb, hc, ↓reduceDIte]
          exact Fin.ext (show j.val + 1 - 1 = j.val by omega)
        · have hj3 : k.val < j.val := by
            have := Fin.val_ne_of_ne h2; have := not_lt.mp h3; omega
          simp only [h1, h2, h3, ↓reduceDIte]
          have hb : j ≠ i := fun h => by rw [h] at hj3; omega
          have hc : ¬(j ≤ k) := by change ¬(j.val ≤ k.val); omega
          simp only [hb, hc, ↓reduceDIte]

/-- **Weighted Median Left-Move Inequality:** Moving `k` just before `i` (`i < k`) gives
    `w(O(k) ∩ [i, k)) ≤ w(I(k) ∩ [i, k))`. -/
theorem median_left_move_ineq {n : ℕ} {D : OrientedDigraph n} {w : Fin n → ℝ}
    (hmed : IsWeightedMedianOrder D w) (i k : Fin n) (hik : i < k) (hwk : 0 < w k) :
    let J : Finset (Fin n) := Finset.univ.filter fun u => i ≤ u ∧ u < k
    ∑ u ∈ D.outNbrs k ∩ J, w u ≤ ∑ u ∈ D.inNbrs k ∩ J, w u := by
  intro J
  let π := moveLeftPerm i k hik
  have hle := hmed π
  have hrel_sum : weightedFAS (D.relabel π) (w ∘ π) =
      ∑ u : Fin n, ∑ v : Fin n,
        if π.symm v < π.symm u ∧ D.adj u v = true then w u * w v else 0 := by
    unfold weightedFAS OrientedDigraph.backwardArcs
    rw [Finset.sum_filter]
    have hbij : ∑ e : Fin n × Fin n,
          (if e.2 < e.1 ∧ (D.relabel π).adj e.1 e.2 = true then (w ∘ π) e.1 * (w ∘ π) e.2 else 0) =
        ∑ e : Fin n × Fin n,
          (if π.symm e.2 < π.symm e.1 ∧ D.adj e.1 e.2 = true then w e.1 * w e.2 else 0) :=
      Fintype.sum_equiv (Equiv.prodCongr π π) _ _ fun e => by
        change (if e.2 < e.1 ∧ D.adj (π e.1) (π e.2) = true then w (π e.1) * w (π e.2) else 0) =
          if π.symm (π e.2) < π.symm (π e.1) ∧ D.adj (π e.1) (π e.2) = true
          then w (π e.1) * w (π e.2) else 0
        rw [π.symm_apply_apply, π.symm_apply_apply]
    rw [hbij, Fintype.sum_prod_type]
  have hold_sum : weightedFAS D w =
      ∑ u : Fin n, ∑ v : Fin n, if v < u ∧ D.adj u v = true then w u * w v else 0 := by
    unfold weightedFAS OrientedDigraph.backwardArcs
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hdiff : weightedFAS (D.relabel π) (w ∘ π) - weightedFAS D w =
      w k * ((∑ u ∈ D.inNbrs k ∩ J, w u) - (∑ u ∈ D.outNbrs k ∩ J, w u)) := by
    rw [hrel_sum, hold_sum, ← Finset.sum_sub_distrib]
    have hpt : ∀ u v : Fin n,
        (if π.symm v < π.symm u ∧ D.adj u v = true then w u * w v else 0) -
        (if v < u ∧ D.adj u v = true then w u * w v else 0) =
        (if v = k ∧ u ∈ J ∧ D.adj u k = true then w k * w u else 0) -
        (if u = k ∧ v ∈ J ∧ D.adj k v = true then w k * w v else 0) := fun u v => by
      have hflip : ∀ a b : Fin n, (π.symm b < π.symm a) ↔
          if a = k ∧ i ≤ b ∧ b < k then False
          else if b = k ∧ i ≤ a ∧ a < k then True
          else b < a := fun a b => by
        have hval : ∀ x : Fin n, (π.symm x).val =
            if x.val < i.val then x.val
            else if x.val = k.val then i.val
            else if x.val < k.val then x.val + 1
            else x.val := fun x => by
          dsimp only [π, moveLeftPerm, Equiv.symm_mk, Equiv.coe_fn_mk]
          by_cases hx1 : x < i
          · simp only [hx1, ↓reduceDIte, show x.val < i.val from hx1, ↓reduceIte]
          · by_cases hx2 : x = k
            · subst hx2
              simp only [hx1, ↓reduceDIte, show ¬(x.val < i.val) from hx1, ↓reduceIte]
            · by_cases hx3 : x < k
              · simp only [hx1, hx2, hx3, ↓reduceDIte, show ¬(x.val < i.val) from hx1,
                  Fin.val_ne_of_ne hx2, show x.val < k.val from hx3, ↓reduceIte]
              · simp only [hx1, hx2, hx3, ↓reduceDIte, show ¬(x.val < i.val) from hx1,
                  Fin.val_ne_of_ne hx2, show ¬(x.val < k.val) from hx3, ↓reduceIte]
        change (π.symm b).val < (π.symm a).val ↔ _
        rw [hval a, hval b]
        have hikv : i.val < k.val := hik
        by_cases c1 : a = k ∧ i ≤ b ∧ b < k
        · have hav : a.val = k.val := congrArg Fin.val c1.1
          have hb1v : i.val ≤ b.val := c1.2.1
          have hb2v : b.val < k.val := c1.2.2
          rw [ite_eq_left c1]; simp only [iff_false, not_lt]; split_ifs <;> omega
        · by_cases c2 : b = k ∧ i ≤ a ∧ a < k
          · have hbv : b.val = k.val := congrArg Fin.val c2.1
            have ha1v : i.val ≤ a.val := c2.2.1
            have ha2v : a.val < k.val := c2.2.2
            rw [ite_eq_right c1, ite_eq_left c2]; simp only [iff_true]; split_ifs <;> omega
          · rw [ite_eq_right c1, ite_eq_right c2]
            have hna : a.val = k.val → ¬(i.val ≤ b.val ∧ b.val < k.val) :=
              fun ha ⟨h1, h2⟩ => c1 ⟨Fin.ext ha, h1, h2⟩
            have hnb : b.val = k.val → ¬(i.val ≤ a.val ∧ a.val < k.val) :=
              fun hb ⟨h1, h2⟩ => c2 ⟨Fin.ext hb, h1, h2⟩
            change _ ↔ b.val < a.val
            split_ifs <;> omega
      have h := hflip u v
      by_cases hadj : D.adj u v = true
      · by_cases h1 : u = k ∧ i ≤ v ∧ v < k
        · rw [ite_eq_left h1] at h
          have hvJ : v ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1.2.1, h1.2.2⟩
          have hnot_vk : v ≠ k := ne_of_lt h1.2.2
          have hf_l : ¬(π.symm v < π.symm u) := by rwa [iff_false] at h
          rw [h1.1] at hf_l hadj ⊢
          simp [hf_l, h1.2.2, hvJ, hnot_vk, hadj]
        · by_cases h2 : v = k ∧ i ≤ u ∧ u < k
          · rw [ite_eq_right h1, ite_eq_left h2] at h
            have huJ : u ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ u, h2.2.1, h2.2.2⟩
            have hnot_ku : ¬(k < u) := not_lt.mpr (le_of_lt h2.2.2)
            have hnot_uk : u ≠ k := ne_of_lt h2.2.2
            have ht_l : π.symm v < π.symm u := h.mpr trivial
            rw [h2.1] at ht_l hadj ⊢
            simp [ht_l, hnot_ku, huJ, hnot_uk, hadj, mul_comm]
          · rw [ite_eq_right h1, ite_eq_right h2] at h
            have hn1 : ¬(v = k ∧ u ∈ J ∧ D.adj u k = true) := fun ⟨hv, hu, _⟩ =>
              h2 ⟨hv, (Finset.mem_filter.mp hu).2.1, (Finset.mem_filter.mp hu).2.2⟩
            have hn2 : ¬(u = k ∧ v ∈ J ∧ D.adj k v = true) := fun ⟨hu, hv, _⟩ =>
              h1 ⟨hu, (Finset.mem_filter.mp hv).2.1, (Finset.mem_filter.mp hv).2.2⟩
            simp [h, hn1, hn2]
      · have hff : D.adj u v = false := Bool.eq_false_iff.mpr hadj
        simp only [hff, Bool.false_eq_true, and_false, ↓reduceIte, sub_self]
        have hn1 : ¬(v = k ∧ u ∈ J ∧ D.adj u k = true) := fun ⟨hv, _, h'⟩ => hadj (hv ▸ h')
        have hn2 : ¬(u = k ∧ v ∈ J ∧ D.adj k v = true) := fun ⟨hu, _, h'⟩ => hadj (hu ▸ h')
        simp [hn1, hn2]
    have hsum_pt : (∑ u : Fin n,
          ((∑ v : Fin n, if π.symm v < π.symm u ∧ D.adj u v = true then w u * w v else 0) -
           (∑ v : Fin n, if v < u ∧ D.adj u v = true then w u * w v else 0))) =
        (∑ u : Fin n, ∑ v : Fin n, if v = k ∧ u ∈ J ∧ D.adj u k = true then w k * w u else 0) -
        (∑ u : Fin n, ∑ v : Fin n, if u = k ∧ v ∈ J ∧ D.adj k v = true then w k * w v else 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => hpt u v
    rw [hsum_pt]
    have hA : (∑ u : Fin n, ∑ v : Fin n,
          if v = k ∧ u ∈ J ∧ D.adj u k = true then w k * w u else 0) =
        w k * ∑ u ∈ D.inNbrs k ∩ J, w u := by
      have h1 : ∀ u : Fin n,
          (∑ v : Fin n, if v = k ∧ u ∈ J ∧ D.adj u k = true then w k * w u else 0) =
          if u ∈ D.inNbrs k ∩ J then w k * w u else 0 := fun u => by
        by_cases hu : u ∈ D.inNbrs k ∩ J
        · obtain ⟨hI, hJ⟩ := Finset.mem_inter.mp hu
          have hadj : D.adj u k = true := (Finset.mem_filter.mp hI).2
          simp [hu, hJ, hadj]
        · have hnot : ¬(u ∈ J ∧ D.adj u k = true) := fun ⟨hJ, hadj⟩ =>
            hu (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj⟩, hJ⟩)
          simp [hu, hnot]
      simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.mul_sum]
    have hB : (∑ u : Fin n, ∑ v : Fin n,
          if u = k ∧ v ∈ J ∧ D.adj k v = true then w k * w v else 0) =
        w k * ∑ v ∈ D.outNbrs k ∩ J, w v := by
      rw [Finset.sum_comm]
      have h1 : ∀ v : Fin n,
          (∑ u : Fin n, if u = k ∧ v ∈ J ∧ D.adj k v = true then w k * w v else 0) =
          if v ∈ D.outNbrs k ∩ J then w k * w v else 0 := fun v => by
        by_cases hv : v ∈ D.outNbrs k ∩ J
        · obtain ⟨hO, hJ⟩ := Finset.mem_inter.mp hv
          have hadj : D.adj k v = true := (Finset.mem_filter.mp hO).2
          simp [hv, hJ, hadj]
        · have hnot : ¬(v ∈ J ∧ D.adj k v = true) := fun ⟨hJ, hadj⟩ =>
            hv (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj⟩, hJ⟩)
          simp [hv, hnot]
      simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.mul_sum]
    rw [hA, hB]; ring
  nlinarith [hle, hdiff, hwk]

private lemma isWeightedMedianOrder_revOrder {n : ℕ} {D : OrientedDigraph n} {w : Fin n → ℝ}
    (hmed : IsWeightedMedianOrder D w) :
    IsWeightedMedianOrder D.revOrder (w ∘ Fin.rev) := by
  have hfas : ∀ (E : OrientedDigraph n) (u : Fin n → ℝ),
      weightedFAS E.revOrder (u ∘ Fin.rev) = weightedFAS E u := fun E u => by
    unfold weightedFAS OrientedDigraph.backwardArcs
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv
      (Equiv.prodCongr Fin.revPerm Fin.revPerm |>.trans (Equiv.prodComm _ _)) _ _ fun e => ?_
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodComm_apply,
      OrientedDigraph.revOrder, Function.comp_apply]
    by_cases h : e.2 < e.1 ∧ E.adj e.2.rev e.1.rev = true
    · simp [h, mul_comm]
    · simp [h]
  intro π
  rw [hfas D w]
  let σ : Equiv.Perm (Fin n) := Fin.revPerm * π * Fin.revPerm
  have hrel : (D.revOrder).relabel π = (D.relabel σ).revOrder := by
    have hadj : ((D.revOrder).relabel π).adj = ((D.relabel σ).revOrder).adj := by
      funext i j; simp [OrientedDigraph.revOrder, OrientedDigraph.relabel, σ]
    cases h1 : (D.revOrder).relabel π; cases h2 : (D.relabel σ).revOrder
    rw [h1, h2] at hadj; dsimp only at hadj; subst hadj; rfl
  have hw : (w ∘ Fin.rev) ∘ π = (w ∘ σ) ∘ Fin.rev := by
    ext i; simp [σ]
  rw [hrel, hw, hfas (D.relabel σ) (w ∘ σ)]
  exact hmed σ

/-- **Weighted Median Right-Move Inequality:** Moving `i` just after `k` (`i < k`) gives
    `w(I(i) ∩ (i, k]) ≤ w(O(i) ∩ (i, k])`. -/
theorem median_right_move_ineq {n : ℕ} {D : OrientedDigraph n} {w : Fin n → ℝ}
    (hmed : IsWeightedMedianOrder D w) (i k : Fin n) (hik : i < k) (hwi : 0 < w i) :
    let J : Finset (Fin n) := Finset.univ.filter fun u => i < u ∧ u ≤ k
    ∑ u ∈ D.inNbrs i ∩ J, w u ≤ ∑ u ∈ D.outNbrs i ∩ J, w u := by
  intro J
  have h := median_left_move_ineq (isWeightedMedianOrder_revOrder hmed)
    (Fin.rev k) (Fin.rev i) (Fin.rev_lt_rev.mpr hik) (by simpa using hwi)
  dsimp only at h
  have hL : ∑ u ∈ D.revOrder.outNbrs (Fin.rev i) ∩
        (Finset.univ.filter fun u => Fin.rev k ≤ u ∧ u < Fin.rev i), w (Fin.rev u) =
      ∑ v ∈ D.inNbrs i ∩ J, w v :=
    Finset.sum_bij (fun u _ => Fin.rev u)
      (fun u hu => by
        obtain ⟨hO, hJ⟩ := Finset.mem_inter.mp hu
        have hadj : D.adj (Fin.rev u) i = true := by
          simpa [OrientedDigraph.revOrder] using (Finset.mem_filter.mp hO).2
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hJ).2
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _,
             Fin.rev_lt_rev.mp (show u.rev.rev < i.rev by simpa using h2),
             Fin.rev_le_rev.mp (show k.rev ≤ u.rev.rev by simpa using h1)⟩⟩)
      (fun _ _ _ _ heq => Fin.rev_injective heq)
      (fun v hv => by
        obtain ⟨hI, hJ⟩ := Finset.mem_inter.mp hv
        have hadj : D.adj v i = true := (Finset.mem_filter.mp hI).2
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hJ).2
        exact ⟨Fin.rev v,
          Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
               by simpa [OrientedDigraph.revOrder] using hadj⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.rev_le_rev.mpr h2,
               Fin.rev_lt_rev.mpr h1⟩⟩,
          Fin.rev_rev v⟩)
      (fun _ _ => rfl)
  have hR : ∑ u ∈ D.revOrder.inNbrs (Fin.rev i) ∩
        (Finset.univ.filter fun u => Fin.rev k ≤ u ∧ u < Fin.rev i), w (Fin.rev u) =
      ∑ v ∈ D.outNbrs i ∩ J, w v :=
    Finset.sum_bij (fun u _ => Fin.rev u)
      (fun u hu => by
        obtain ⟨hI, hJ⟩ := Finset.mem_inter.mp hu
        have hadj : D.adj i (Fin.rev u) = true := by
          simpa [OrientedDigraph.revOrder] using (Finset.mem_filter.mp hI).2
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hJ).2
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _,
             Fin.rev_lt_rev.mp (show u.rev.rev < i.rev by simpa using h2),
             Fin.rev_le_rev.mp (show k.rev ≤ u.rev.rev by simpa using h1)⟩⟩)
      (fun _ _ _ _ heq => Fin.rev_injective heq)
      (fun v hv => by
        obtain ⟨hO, hJ⟩ := Finset.mem_inter.mp hv
        have hadj : D.adj i v = true := (Finset.mem_filter.mp hO).2
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hJ).2
        exact ⟨Fin.rev v,
          Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
               by simpa [OrientedDigraph.revOrder] using hadj⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.rev_le_rev.mpr h2,
               Fin.rev_lt_rev.mpr h1⟩⟩,
          Fin.rev_rev v⟩)
      (fun _ _ => rfl)
  simpa [Function.comp_def, hL, hR] using h

/-- **Median-Order Theorem 1 (`paradigm_median_css` Thm 1):**
    Weighted Interval-Gap Law, unweighted span `≥ 3` (`i + 3 ≤ k`), and Global Span-Sum Law. -/
theorem median_backward_span_and_gap_law {n : ℕ} {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedTriangle) {w : Fin n → ℝ}
    (hw_pos : ∀ u : Fin n, 0 < w u) (hmed : IsWeightedMedianOrder D w)
    (i k : Fin n) (hik : i < k) (hki : D.adj k i = true) :
    let I : Finset (Fin n) := Finset.univ.filter fun u => i < u ∧ u < k
    (∑ u ∈ D.outNbrs i ∩ I, w u) + (∑ u ∈ D.inNbrs k ∩ I, w u) ≤ ∑ u ∈ I, w u ∧
    (∑ u ∈ D.inNbrs i ∩ I, w u) + (∑ u ∈ D.outNbrs k ∩ I, w u) + w i + w k ≤
      (∑ u ∈ D.outNbrs i ∩ I, w u) + (∑ u ∈ D.inNbrs k ∩ I, w u) := by
  intro I
  have hdisj : Disjoint (D.outNbrs i ∩ I) (D.inNbrs k ∩ I) :=
    Finset.disjoint_left.mpr fun u hu1 hu2 => by
      have hiu : D.adj i u = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hu1).1).2
      have huk : D.adj u k = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hu2).1).2
      exact hfree ⟨i, u, k, hiu, huk, hki⟩
  have hsub_I : (D.outNbrs i ∩ I) ∪ (D.inNbrs k ∩ I) ⊆ I :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have h1 : (∑ u ∈ D.outNbrs i ∩ I, w u) + (∑ u ∈ D.inNbrs k ∩ I, w u) ≤ ∑ u ∈ I, w u := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_I fun u _ _ => le_of_lt (hw_pos u)
  have hL := median_left_move_ineq hmed i k hik (hw_pos k)
  have hR := median_right_move_ineq hmed i k hik (hw_pos i)
  dsimp only at hL hR
  have hJL_eq : (Finset.univ.filter fun u : Fin n => i ≤ u ∧ u < k) = insert i I := by
    ext u; simp only [I, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h1).elim (fun e => Or.inl e.symm)
        (fun lt => Or.inr ⟨lt, h2⟩),
      fun h => h.elim (fun e => ⟨e ▸ le_rfl, e ▸ hik⟩) (fun ⟨h1, h2⟩ => ⟨le_of_lt h1, h2⟩)⟩
  have hJR_eq : (Finset.univ.filter fun u : Fin n => i < u ∧ u ≤ k) = insert k I := by
    ext u; simp only [I, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h2).elim (fun e => Or.inl e)
        (fun lt => Or.inr ⟨h1, lt⟩),
      fun h => h.elim (fun e => ⟨e ▸ hik, e ▸ le_rfl⟩) (fun ⟨h1, h2⟩ => ⟨h1, le_of_lt h2⟩)⟩
  rw [hJL_eq] at hL
  rw [hJR_eq] at hR
  have hi_not_I : i ∉ I := by simp [I]
  have hk_not_I : k ∉ I := by simp [I]
  have hi_in_Ok : i ∈ D.outNbrs k := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki⟩
  have hi_not_Ik : i ∉ D.inNbrs k := fun h => by
    have := (Finset.mem_filter.mp h).2; rw [D.antisymm k i hki] at this; exact Bool.false_ne_true this
  have hk_in_Ii : k ∈ D.inNbrs i := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki⟩
  have hk_not_Oi : k ∉ D.outNbrs i := fun h => by
    have := (Finset.mem_filter.mp h).2; rw [D.antisymm k i hki] at this; exact Bool.false_ne_true this
  rw [show D.outNbrs k ∩ insert i I = insert i (D.outNbrs k ∩ I) by
        ext u; simp [hi_in_Ok],
      show D.inNbrs k ∩ insert i I = D.inNbrs k ∩ I by
        ext u; simp [hi_not_Ik],
      Finset.sum_insert (fun h => hi_not_I (Finset.mem_inter.mp h).2)] at hL
  rw [show D.inNbrs i ∩ insert k I = insert k (D.inNbrs i ∩ I) by
        ext u; simp [hk_in_Ii],
      show D.outNbrs i ∩ insert k I = D.outNbrs i ∩ I by
        ext u; simp [hk_not_Oi],
      Finset.sum_insert (fun h => hk_not_I (Finset.mem_inter.mp h).2)] at hR
  exact ⟨h1, by linarith⟩

/-- Unweighted Corollary of Theorem 1: every backward arc `(k, i)` has span `k - i ≥ 3`
    and satisfies the Global Span-Sum Inequality. -/
theorem median_backward_span_ge_three_and_sum {n : ℕ} {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedTriangle) (hmed : IsMedianOrder D) :
    (∀ e ∈ D.backwardArcs, e.2.val + 3 ≤ e.1.val) ∧
    (∑ k : Fin n, ((D.outNbrs k).filter (· < k)).card *
        (((D.outNbrs k).filter (· < k)).card + 1) / 2) +
    (∑ i : Fin n, ((D.inNbrs i).filter (i < ·)).card *
        (((D.inNbrs i).filter (i < ·)).card + 1) / 2) ≤
      ∑ e ∈ D.backwardArcs, (e.1.val - e.2.val - 1) := by
  have hI_card : ∀ i k : Fin n, i < k →
      (Finset.univ.filter fun u : Fin n => i < u ∧ u < k).card = k.val - i.val - 1 := by
    intro i k hik
    have heq : (Finset.univ.filter fun u : Fin n => i < u ∧ u < k).image Fin.val =
        Finset.Ioo i.val k.val := by
      ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ioo, Fin.lt_def]
      constructor
      · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨m, by omega⟩, ⟨h1, h2⟩, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Ioo]
  have hpt : ∀ e ∈ D.backwardArcs,
      ((D.inNbrs e.2).filter (fun u => e.2 < u ∧ u < e.1)).card +
      ((D.outNbrs e.1).filter (fun u => e.2 < u ∧ u < e.1)).card + 2 ≤
        e.1.val - e.2.val - 1 := fun ⟨k, i⟩ he => by
    obtain ⟨hik, hki⟩ := (Finset.mem_filter.mp he).2
    have ⟨h1, h2⟩ := median_backward_span_and_gap_law hfree (fun _ => one_pos) hmed i k hik hki
    have hsum_le : ((D.inNbrs i ∩ Finset.univ.filter (fun u => i < u ∧ u < k)).card +
        (D.outNbrs k ∩ Finset.univ.filter (fun u => i < u ∧ u < k)).card + 2 : ℕ) ≤
        (Finset.univ.filter fun u : Fin n => i < u ∧ u < k).card := by
      have hR : (((D.inNbrs i ∩ Finset.univ.filter (fun u => i < u ∧ u < k)).card : ℝ) +
          ((D.outNbrs k ∩ Finset.univ.filter (fun u => i < u ∧ u < k)).card : ℝ) + 2) ≤
          ((Finset.univ.filter fun u : Fin n => i < u ∧ u < k).card : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1 h2
        linarith
      exact_mod_cast hR
    rw [hI_card i k hik] at hsum_le
    have hc1 : ((D.inNbrs i).filter (fun u => i < u ∧ u < k)).card =
        (D.inNbrs i ∩ Finset.univ.filter (fun u => i < u ∧ u < k)).card :=
      congrArg Finset.card (Finset.ext fun u => by simp [Finset.mem_inter])
    have hc2 : ((D.outNbrs k).filter (fun u => i < u ∧ u < k)).card =
        (D.outNbrs k ∩ Finset.univ.filter (fun u => i < u ∧ u < k)).card :=
      congrArg Finset.card (Finset.ext fun u => by simp [Finset.mem_inter])
    rw [hc1, hc2]; exact hsum_le
  have hspan3 : ∀ e ∈ D.backwardArcs, e.2.val + 3 ≤ e.1.val := fun e he => by
    have h := hpt e he; have hlt : e.2.val < e.1.val := (Finset.mem_filter.mp he).2.1; omega
  have hpair_lt : ∀ S : Finset (Fin n),
      (∑ a ∈ S, (S.filter (a < ·)).card) + S.card = S.card * (S.card + 1) / 2 := by
    intro S
    induction hcard : S.card generalizing S with
    | zero =>
        rw [Finset.card_eq_zero.mp hcard]; simp
    | succ m ih =>
        have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        let mx := S.max' hne
        let S' := S.erase mx
        have hmx_mem : mx ∈ S := Finset.max'_mem S hne
        have hS'_card : S'.card = m := by rw [Finset.card_erase_of_mem hmx_mem, hcard]; omega
        have hS_eq : S = insert mx S' := (Finset.insert_erase hmx_mem).symm
        have hmx_filter : S.filter (mx < ·) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun b hb =>
            not_lt_of_ge (Finset.le_max' S b (Finset.mem_filter.mp hb).1)
              (Finset.mem_filter.mp hb).2
        have hS'_filter : ∀ a ∈ S', (S.filter (a < ·)).card = (S'.filter (a < ·)).card + 1 :=
          fun a ha => by
            have halt : a < mx := lt_of_le_of_ne
              (Finset.le_max' S a (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha)
            have heq : S.filter (a < ·) = insert mx (S'.filter (a < ·)) := by
              ext b; simp only [S', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨hbS, hab⟩
                by_cases hbm : b = mx
                · exact Or.inl hbm
                · exact Or.inr ⟨⟨hbm, hbS⟩, hab⟩
              · rintro (rfl | ⟨⟨_, hbS⟩, hab⟩)
                · exact ⟨hmx_mem, halt⟩
                · exact ⟨hbS, hab⟩
            rw [heq, Finset.card_insert_of_notMem (by simp [S'])]
        have hsum_split : ∑ a ∈ S, (S.filter (a < ·)).card =
            (∑ a ∈ S', (S'.filter (a < ·)).card) + m := by
          conv_lhs => rw [hS_eq, Finset.sum_insert (by simp [S'])]
          rw [← hS_eq, hmx_filter, Finset.card_empty, zero_add,
            Finset.sum_congr rfl hS'_filter, Finset.sum_add_distrib]
          simp [hS'_card]
        have hih := ih S' hS'_card
        have htri : m * (m + 1) / 2 + (m + 1) = (m + 1) * (m + 2) / 2 := by
          have h1 := Nat.div_add_mod (m * (m + 1)) 2
          have hmod : m * (m + 1) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self m)
          have h2 := Nat.div_add_mod ((m + 1) * (m + 2)) 2
          have hmod2 : (m + 1) * (m + 2) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self (m + 1))
          have halg : m * (m + 1) + 2 * (m + 1) = (m + 1) * (m + 2) := by ring
          nlinarith
        rw [hsum_split]; change _ = (m + 1) * (m + 2) / 2; omega
  have hsum_O : ∑ e ∈ D.backwardArcs,
        (((D.outNbrs e.1).filter (fun u => e.2 < u ∧ u < e.1)).card + 1) =
      ∑ k : Fin n, ((D.outNbrs k).filter (· < k)).card *
        (((D.outNbrs k).filter (· < k)).card + 1) / 2 := by
    have hgroup : ∑ e ∈ D.backwardArcs,
          (((D.outNbrs e.1).filter (fun u => e.2 < u ∧ u < e.1)).card + 1) =
        ∑ k : Fin n, ∑ i ∈ (D.outNbrs k).filter (· < k),
          ((((D.outNbrs k).filter (· < k)).filter (i < ·)).card + 1) := by
      have h1 : ∀ k : Fin n, ∀ i ∈ (D.outNbrs k).filter (· < k),
          ((D.outNbrs k).filter (fun u => i < u ∧ u < k)).card =
          (((D.outNbrs k).filter (· < k)).filter (i < ·)).card := fun k i _ =>
        congrArg Finset.card (by ext u; simp only [Finset.mem_filter]; tauto)
      rw [← Finset.sum_sigma (s := Finset.univ)
            (t := fun k : Fin n => (D.outNbrs k).filter (· < k))
            (f := fun p => (((D.outNbrs p.1).filter (· < p.1)).filter (p.2 < ·)).card + 1)]
      refine Finset.sum_bij (fun e _ => ⟨e.1, e.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨k, i⟩ he
        obtain ⟨hik, hki⟩ := (Finset.mem_filter.mp he).2
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ k,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki⟩, hik⟩⟩
      · intro ⟨k₁, i₁⟩ _ ⟨k₂, i₂⟩ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro ⟨k, i⟩ h
        have hi := Finset.mem_filter.mp (Finset.mem_sigma.mp h).2
        have hki := (Finset.mem_filter.mp hi.1).2
        exact ⟨(k, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2, hki⟩, rfl⟩
      · intro ⟨k, i⟩ he
        obtain ⟨hik, hki⟩ := (Finset.mem_filter.mp he).2
        dsimp only
        rw [h1 k i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki⟩, hik⟩)]
    rw [hgroup]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    exact hpair_lt ((D.outNbrs k).filter (· < k))
  have hsum_I : ∑ e ∈ D.backwardArcs,
        (((D.inNbrs e.2).filter (fun u => e.2 < u ∧ u < e.1)).card + 1) =
      ∑ i : Fin n, ((D.inNbrs i).filter (i < ·)).card *
        (((D.inNbrs i).filter (i < ·)).card + 1) / 2 := by
    have hpair_gt : ∀ S : Finset (Fin n),
        (∑ a ∈ S, (S.filter (· < a)).card) + S.card = S.card * (S.card + 1) / 2 := fun S => by
      have h := hpair_lt (S.image Fin.rev)
      have hcard : (S.image Fin.rev).card = S.card :=
        Finset.card_image_of_injective S Fin.rev_injective
      have hsum : ∑ a ∈ S.image Fin.rev, ((S.image Fin.rev).filter (a < ·)).card =
          ∑ a ∈ S, (S.filter (· < a)).card := by
        rw [Finset.sum_image (fun _ _ _ _ heq => Fin.rev_injective heq)]
        refine Finset.sum_congr rfl fun a _ => ?_
        have heq : (S.image Fin.rev).filter (Fin.rev a < ·) = (S.filter (· < a)).image Fin.rev := by
          ext b; simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨c, hcS, rfl⟩, hlt⟩; exact ⟨c, ⟨hcS, Fin.rev_lt_rev.mp hlt⟩, rfl⟩
          · rintro ⟨c, ⟨hcS, hlt⟩, rfl⟩; exact ⟨⟨c, hcS, rfl⟩, Fin.rev_lt_rev.mpr hlt⟩
        rw [heq, Finset.card_image_of_injective _ Fin.rev_injective]
      rwa [hcard, hsum] at h
    have hgroup : ∑ e ∈ D.backwardArcs,
          (((D.inNbrs e.2).filter (fun u => e.2 < u ∧ u < e.1)).card + 1) =
        ∑ i : Fin n, ∑ k ∈ (D.inNbrs i).filter (i < ·),
          ((((D.inNbrs i).filter (i < ·)).filter (· < k)).card + 1) := by
      have h1 : ∀ i : Fin n, ∀ k ∈ (D.inNbrs i).filter (i < ·),
          ((D.inNbrs i).filter (fun u => i < u ∧ u < k)).card =
          (((D.inNbrs i).filter (i < ·)).filter (· < k)).card := fun i k _ =>
        congrArg Finset.card (by ext u; simp only [Finset.mem_filter]; tauto)
      rw [← Finset.sum_sigma (s := Finset.univ)
            (t := fun i : Fin n => (D.inNbrs i).filter (i < ·))
            (f := fun p => (((D.inNbrs p.1).filter (p.1 < ·)).filter (· < p.2)).card + 1)]
      refine Finset.sum_bij (fun e _ => ⟨e.2, e.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨k, i⟩ he
        obtain ⟨hik, hki⟩ := (Finset.mem_filter.mp he).2
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ i,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki⟩, hik⟩⟩
      · intro ⟨k₁, i₁⟩ _ ⟨k₂, i₂⟩ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.2 h.1
      · intro ⟨i, k⟩ h
        have hk := Finset.mem_filter.mp (Finset.mem_sigma.mp h).2
        have hki := (Finset.mem_filter.mp hk.1).2
        exact ⟨(k, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2, hki⟩, rfl⟩
      · intro ⟨k, i⟩ he
        obtain ⟨hik, hki⟩ := (Finset.mem_filter.mp he).2
        dsimp only
        rw [h1 i k (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki⟩, hik⟩)]
    rw [hgroup]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    exact hpair_gt ((D.inNbrs i).filter (i < ·))
  have hsum_ineq :
      (∑ e ∈ D.backwardArcs, (((D.outNbrs e.1).filter (fun u => e.2 < u ∧ u < e.1)).card + 1)) +
      (∑ e ∈ D.backwardArcs, (((D.inNbrs e.2).filter (fun u => e.2 < u ∧ u < e.1)).card + 1)) ≤
        ∑ e ∈ D.backwardArcs, (e.1.val - e.2.val - 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e he => by have := hpt e he; omega
  exact ⟨hspan3, by linarith [hsum_O, hsum_I, hsum_ineq]⟩

/-- **Median-Order Theorem 2 (`paradigm_median_css` Thm 2):**
    If the rightmost out-neighbor `h₀` of the last vertex `vlast = n - 1` has no backward
    out-neighbors (in particular whenever `B_π² = 0`), then `∃ v, 3 * d⁺(v) + 1 ≤ n`. -/
theorem median_depth1_implies_CH3 {n : ℕ} (hn : 0 < n) {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedTriangle) (hmed : IsMedianOrder D)
    (hdepth1 : ∀ (h0 : Fin n),
      (∀ u ∈ D.outNbrs ⟨n - 1, by omega⟩, u ≤ h0) →
      D.adj ⟨n - 1, by omega⟩ h0 = true →
      ∀ u : Fin n, u < h0 → D.adj h0 u = false) :
    ∃ v : Fin n, 3 * D.outDeg v + 1 ≤ n := by
  let vlast : Fin n := ⟨n - 1, by omega⟩
  by_cases h0 : (D.outNbrs vlast).Nonempty
  · let h := (D.outNbrs vlast).max' h0
    have h_mem : h ∈ D.outNbrs vlast := Finset.max'_mem _ h0
    have h_adj : D.adj vlast h = true := (Finset.mem_filter.mp h_mem).2
    have h_max : ∀ u ∈ D.outNbrs vlast, u ≤ h := fun u hu => Finset.le_max' _ u hu
    have hno_back : ∀ u : Fin n, u < h → D.adj h u = false := hdepth1 h h_max h_adj
    -- Disjointness of `O(h)`, `O(vlast)`, `I(vlast)`, `{vlast}`.
    have hO_h_v : Disjoint (D.outNbrs h) (D.outNbrs vlast) :=
      Finset.disjoint_left.mpr fun u hu1 hu2 => by
        have hhu : D.adj h u = true := (Finset.mem_filter.mp hu1).2
        have hle : u ≤ h := h_max u hu2
        have hne : u ≠ h := fun heq => by
          rw [heq, D.irrefl h] at hhu; exact Bool.false_ne_true hhu
        rw [hno_back u (lt_of_le_of_ne hle hne)] at hhu; exact Bool.false_ne_true hhu
    have hO_h_Iv : Disjoint (D.outNbrs h) (D.inNbrs vlast) :=
      Finset.disjoint_left.mpr fun u hu1 hu2 =>
        hfree ⟨vlast, h, u, h_adj, (Finset.mem_filter.mp hu1).2, (Finset.mem_filter.mp hu2).2⟩
    have hO_v_Iv : Disjoint (D.outNbrs vlast) (D.inNbrs vlast) :=
      Finset.disjoint_left.mpr fun u hu1 hu2 => by
        have h1 := (Finset.mem_filter.mp hu1).2
        have h2 := (Finset.mem_filter.mp hu2).2
        rw [D.antisymm vlast u h1] at h2; exact Bool.false_ne_true h2
    have hv_not_Oh : vlast ∉ D.outNbrs h := fun hv => by
      have hhv : D.adj h vlast = true := (Finset.mem_filter.mp hv).2
      rw [D.antisymm vlast h h_adj] at hhv; exact Bool.false_ne_true hhv
    have hv_not_Ov : vlast ∉ D.outNbrs vlast := fun hv => by
      have := (Finset.mem_filter.mp hv).2; rw [D.irrefl vlast] at this; exact Bool.false_ne_true this
    have hv_not_Iv : vlast ∉ D.inNbrs vlast := fun hv => by
      have := (Finset.mem_filter.mp hv).2; rw [D.irrefl vlast] at this; exact Bool.false_ne_true this
    have hcard_le : D.outDeg h + D.outDeg vlast + D.inDeg vlast + 1 ≤ n := by
      have hsub : insert vlast (D.outNbrs h ∪ D.outNbrs vlast ∪ D.inNbrs vlast) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hv_not_Oh, hv_not_Ov, hv_not_Iv]),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hO_h_Iv, hO_v_Iv⟩),
        Finset.card_union_of_disjoint hO_h_v, Finset.card_univ, Fintype.card_fin] at hc
      exact hc
    -- Left-move `vlast` to `0` gives `outDeg vlast ≤ inDeg vlast`.
    have hne_v : (⟨0, hn⟩ : Fin n) < vlast := by
      by_contra hle; push Not at hle
      have h0eq : n = 1 := by simp only [vlast, Fin.le_def] at hle; omega
      have hself : h = vlast := Fin.ext (by omega)
      rw [hself, D.irrefl vlast] at h_adj; exact Bool.false_ne_true h_adj
    have hmove := median_left_move_ineq hmed ⟨0, hn⟩ vlast hne_v one_pos
    dsimp only at hmove
    have hJ_eq : (Finset.univ.filter fun u : Fin n => (⟨0, hn⟩ : Fin n) ≤ u ∧ u < vlast) =
        Finset.univ.erase vlast := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Fin.le_def, Fin.lt_def, vlast]
      constructor
      · rintro ⟨_, hlt⟩; exact ⟨fun h => lt_irrefl _ (h ▸ hlt), trivial⟩
      · rintro ⟨hne, _⟩
        exact ⟨Nat.zero_le _, by
          have hv : u.val ≠ n - 1 := fun h => hne (Fin.ext h)
          change u.val < n - 1
          have := u.isLt; omega⟩
    rw [hJ_eq,
      show D.outNbrs vlast ∩ Finset.univ.erase vlast = D.outNbrs vlast by
        ext u; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun x => x.1, fun x => ⟨x, fun heq => hv_not_Ov (heq ▸ x)⟩⟩,
      show D.inNbrs vlast ∩ Finset.univ.erase vlast = D.inNbrs vlast by
        ext u; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun x => x.1, fun x => ⟨x, fun heq => hv_not_Iv (heq ▸ x)⟩⟩] at hmove
    have hdeg_le : D.outDeg vlast ≤ D.inDeg vlast := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hmove
      exact_mod_cast hmove
    by_cases hcmp : D.outDeg h ≤ D.outDeg vlast
    · exact ⟨h, by omega⟩
    · exact ⟨vlast, by omega⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at h0
    exact ⟨vlast, by simp [OrientedDigraph.outDeg, h0]; omega⟩

/-- Corollary of Theorem 2: `B_π² = 0` immediately implies `CH(3)`. -/
theorem median_B_sq_zero_implies_CH3 {n : ℕ} (hn : 0 < n) {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedTriangle) (hmed : IsMedianOrder D)
    (hB2 : ∀ a b c : Fin n, b < a → c < b → D.adj a b = true → D.adj b c = false) :
    ∃ v : Fin n, 3 * D.outDeg v + 1 ≤ n :=
  median_depth1_implies_CH3 hn hfree hmed fun h _ hadj u hu => by
    have hh_lt : h < ⟨n - 1, by omega⟩ := by
      have hne : h ≠ ⟨n - 1, by omega⟩ := fun heq => by
        rw [heq, D.irrefl] at hadj; exact Bool.false_ne_true hadj
      exact lt_of_le_of_ne (by simp only [Fin.le_def]; omega) hne
    exact hB2 ⟨n - 1, by omega⟩ h u hh_lt hu hadj

/-- Helper: every nonempty vertex subset `T` with internal out-degree `≥ k` generates at least
    `k * (k + 1) / 2` internal backward arcs. -/
private lemma fas_lower_of_min_outdeg_on {n : ℕ} (D : OrientedDigraph n)
    (T : Finset (Fin n)) (k : ℕ) (hT : T.Nonempty)
    (hk : ∀ u ∈ T, k ≤ (D.outNbrs u ∩ T).card) :
    k * (k + 1) / 2 ≤ (D.backwardArcs.filter fun e => e.1 ∈ T ∧ e.2 ∈ T).card := by
  induction k generalizing T with
  | zero => simp
  | succ m ih =>
      let mx := T.max' hT
      have hmx_mem : mx ∈ T := Finset.max'_mem T hT
      have hmx_out : m + 1 ≤ (D.outNbrs mx ∩ T).card := hk mx hmx_mem
      let T' := T.erase mx
      have hT'_sub : D.outNbrs mx ∩ T ⊆ T' := fun u hu => by
        obtain ⟨huO, huT⟩ := Finset.mem_inter.mp hu
        have hne : u ≠ mx := fun h => by
          rw [h] at huO; have := (Finset.mem_filter.mp huO).2
          rw [D.irrefl mx] at this; exact Bool.false_ne_true this
        exact Finset.mem_erase.mpr ⟨hne, huT⟩
      have hT'_ne : T'.Nonempty := Finset.card_pos.mp
        (lt_of_lt_of_le (Nat.succ_pos m) (hmx_out.trans (Finset.card_le_card hT'_sub)))
      have hT'_deg : ∀ u ∈ T', m ≤ (D.outNbrs u ∩ T').card := fun u hu => by
        have huT : u ∈ T := Finset.mem_of_mem_erase hu
        have h1 := hk u huT
        have hsub : D.outNbrs u ∩ T ⊆ insert mx (D.outNbrs u ∩ T') := fun w hw => by
          by_cases hwm : w = mx
          · exact Finset.mem_insert.mpr (Or.inl hwm)
          · exact Finset.mem_insert.mpr (Or.inr
              (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
                Finset.mem_erase.mpr ⟨hwm, (Finset.mem_inter.mp hw).2⟩⟩))
        have hc := Finset.card_le_card hsub
        have hni : mx ∉ D.outNbrs u ∩ T' := by simp [T']
        rw [Finset.card_insert_of_notMem hni] at hc
        omega
      have hih := ih T' hT'_ne hT'_deg
      let newArcs : Finset (Fin n × Fin n) := (D.outNbrs mx ∩ T).image (fun u => (mx, u))
      have hnew_card : newArcs.card = (D.outNbrs mx ∩ T).card :=
        Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
      have hnew_sub : newArcs ⊆ D.backwardArcs.filter (fun e => e.1 ∈ T ∧ e.2 ∈ T) := by
        intro e he
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨huO, huT⟩ := Finset.mem_inter.mp hu
        have hmxu : D.adj mx u = true := (Finset.mem_filter.mp huO).2
        have hne : u ≠ mx := fun h => by
          rw [h, D.irrefl mx] at hmxu; exact Bool.false_ne_true hmxu
        have hlt : u < mx := lt_of_le_of_ne (Finset.le_max' T u huT) hne
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hmxu⟩, hmx_mem, huT⟩
      have hold_sub : D.backwardArcs.filter (fun e => e.1 ∈ T' ∧ e.2 ∈ T') ⊆
          D.backwardArcs.filter (fun e => e.1 ∈ T ∧ e.2 ∈ T) := fun e he => by
        obtain ⟨hb, h1, h2⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr
          ⟨hb, Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2⟩
      have hdisj : Disjoint newArcs (D.backwardArcs.filter fun e => e.1 ∈ T' ∧ e.2 ∈ T') :=
        Finset.disjoint_left.mpr fun e he1 he2 => by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he1
          have h1 := (Finset.mem_filter.mp he2).2.1
          exact (Finset.mem_erase.mp h1).1 rfl
      have hc := Finset.card_le_card (Finset.union_subset hnew_sub hold_sub)
      rw [Finset.card_union_of_disjoint hdisj, hnew_card] at hc
      have htri : m * (m + 1) / 2 + (m + 1) = (m + 1) * (m + 2) / 2 := by
        have h1 := Nat.div_add_mod (m * (m + 1)) 2
        have hm1 : m * (m + 1) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self m)
        have h2 := Nat.div_add_mod ((m + 1) * (m + 2)) 2
        have hm2 : (m + 1) * (m + 2) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self (m + 1))
        have halg : m * (m + 1) + 2 * (m + 1) = (m + 1) * (m + 2) := by ring
        nlinarith
      change (m + 1) * (m + 2) / 2 ≤ _
      omega

/-- **Median-Order Theorem 3 (`paradigm_median_css` Thm 3 — Unconditional FAS-Jump Bound):**
    For every `C_3`-free oriented digraph `D` on `n > 0` vertices with `δ⁺(D) ≥ d` in a median order,
    `3 * d + 1 + d * (d + 1) / 2 ≤ n + β(D)`. -/
theorem median_fas_jump_bound {n d : ℕ} (hn : 0 < n) {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedTriangle) (hd : ∀ v : Fin n, d ≤ D.outDeg v)
    (hmed : IsMedianOrder D) :
    3 * d + 1 + d * (d + 1) / 2 ≤ n + D.backwardArcs.card := by
  by_cases hd0 : d = 0
  · subst hd0; simp; omega
  have hd_lt_n : d < n := by
    have h1 := hd ⟨0, hn⟩
    have h2 : D.outDeg ⟨0, hn⟩ < n := by
      have hnot : (⟨0, hn⟩ : Fin n) ∉ D.outNbrs ⟨0, hn⟩ := fun h => by
        have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; exact Bool.false_ne_true this
      calc (D.outNbrs ⟨0, hn⟩).card < Finset.univ.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.subset_univ _, fun heq => hnot (heq ▸ Finset.mem_univ _)⟩)
        _ = n := by simp
    omega
  -- Suffix partition `V = P ⊔ S` where `S = {v : n - d ≤ v}` (`|S| = d`).
  let S : Finset (Fin n) := Finset.univ.filter fun v => n - d ≤ v.val
  let P : Finset (Fin n) := Finset.univ.filter fun v => v.val < n - d
  have hS_card : S.card = d := by
    have heq : S.image Fin.val = Finset.Ico (n - d) n := by
      ext m; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ico]
      exact ⟨fun ⟨v, hv, hm⟩ => ⟨hm ▸ hv, hm ▸ v.isLt⟩,
             fun ⟨h1, h2⟩ => ⟨⟨m, h2⟩, h1, rfl⟩⟩
    rw [← Finset.card_image_of_injective S Fin.val_injective, heq, Nat.card_Ico]; omega
  let eBP := (D.backwardArcs.filter fun e => e.1 ∈ P ∧ e.2 ∈ P).card
  let eBS := (D.backwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card
  let eBSP := (D.backwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ P).card
  let eFS := (D.forwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card
  -- Suffix lower bound: `d * (d + 1) / 2 + eBP + eBS ≤ β(D)`.
  have hbeta_split : eBP + eBS + eBSP ≤ D.backwardArcs.card := by
    have hd1 : Disjoint (D.backwardArcs.filter fun e => e.1 ∈ P ∧ e.2 ∈ P)
        (D.backwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S) :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        have hp := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2.1).2
        have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2.1).2
        omega
    have hd2 : Disjoint ((D.backwardArcs.filter fun e => e.1 ∈ P ∧ e.2 ∈ P) ∪
          (D.backwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S))
        (D.backwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ P) :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        have hs1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2.1).2
        have hp2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2.2).2
        rcases Finset.mem_union.mp h1 with hP | hS
        · have := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).2.1).2; omega
        · have := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).2.2).2; omega
    have hsub : (D.backwardArcs.filter fun e => e.1 ∈ P ∧ e.2 ∈ P) ∪
        (D.backwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S) ∪
        (D.backwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ P) ⊆ D.backwardArcs :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hc
    exact hc
  have hS_out_sum : d * d ≤ eFS + eBS + eBSP := by
    let outS : Finset (Fin n × Fin n) := Finset.univ.filter fun e => e.1 ∈ S ∧ D.adj e.1 e.2 = true
    have houtS_card : outS.card = ∑ v ∈ S, D.outDeg v := by
      have heq : ∑ v ∈ S, D.outDeg v = ∑ v ∈ S, (D.outNbrs v).card := rfl
      rw [heq, ← Finset.card_sigma]
      refine Finset.card_bij (fun e _ => ⟨e.1, e.2⟩) ?_ ?_ ?_
      · intro ⟨u, v⟩ he
        obtain ⟨hu, huv⟩ := (Finset.mem_filter.mp he).2
        exact Finset.mem_sigma.mpr ⟨hu, Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩⟩
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Prod.ext h.1 h.2
      · intro ⟨u, v⟩ h
        obtain ⟨hu, hv⟩ := Finset.mem_sigma.mp h
        exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, (Finset.mem_filter.mp hv).2⟩, rfl⟩
    have hsub : outS ⊆ (D.forwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S) ∪
        (D.backwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S) ∪
        (D.backwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ P) := by
      intro ⟨u, v⟩ he
      obtain ⟨huS, huv⟩ := (Finset.mem_filter.mp he).2
      have hne : u ≠ v := fun h => by
        subst h; rw [D.irrefl u] at huv; exact Bool.false_ne_true huv
      by_cases hvS : v ∈ S
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, huv⟩, huS, hvS⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, huv⟩, huS, hvS⟩))
      · have hvP : v ∈ P := by
          have hnot : ¬(n - d ≤ v.val) := fun h => hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, Nat.lt_of_not_ge hnot⟩
        have hu_ge : n - d ≤ u.val := (Finset.mem_filter.mp huS).2
        have hv_lt : v.val < n - d := (Finset.mem_filter.mp hvP).2
        have hgt : v < u := by simp only [Fin.lt_def]; omega
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, huv⟩, huS, hvP⟩)
    have hsum_ge : d * d ≤ ∑ v ∈ S, D.outDeg v := by
      calc d * d = ∑ _v ∈ S, d := by rw [Finset.sum_const, smul_eq_mul, hS_card]
        _ ≤ ∑ v ∈ S, D.outDeg v := Finset.sum_le_sum fun v _ => hd v
    have hc := Finset.card_le_card hsub
    have hle_u1 := Finset.card_union_le
      ((D.forwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S) ∪
        (D.backwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S))
      (D.backwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ P)
    have hle_u2 := Finset.card_union_le
      (D.forwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S)
      (D.backwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S)
    omega
  have hS_pairs : eFS + eBS ≤ d * (d - 1) / 2 := by
    let upS : Finset (Fin n × Fin n) := Finset.univ.filter fun e => e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2
    let sym_e : Fin n × Fin n → Fin n × Fin n := fun e => if e.1 < e.2 then e else e.swap
    have hdisj : Disjoint (D.forwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S)
        (D.backwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S) :=
      Finset.disjoint_left.mpr fun e h1 h2 =>
        lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
    have himg : ((D.forwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S) ∪
        (D.backwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S)).image sym_e ⊆ upS := by
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      rcases Finset.mem_union.mp he' with hF | hB
      · have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).2.1
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hF).2
        simp only [sym_e, hlt, ↓reduceIte, upS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h1, h2, trivial⟩
      · have hgt := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.1
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hB).2
        simp only [sym_e, not_lt_of_gt hgt, ↓reduceIte, Prod.swap, upS, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨h2, h1, hgt⟩
    have hinj : Set.InjOn sym_e
        (((D.forwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S) ∪
          (D.backwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S) : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
      intro e₁ he₁ e₂ he₂ heq
      rw [Finset.mem_coe, Finset.mem_union] at he₁ he₂
      rcases he₁ with h1F | h1B <;> rcases he₂ with h2F | h2B
      · have hl1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1F).1).2.1
        have hl2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2F).1).2.1
        simpa [sym_e, hl1, hl2] using heq
      · have hl1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1F).1).2.1
        have hg2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2B).1).2.1
        have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1F).1).2.2
        have ha2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2B).1).2.2
        simp only [sym_e, hl1, not_lt_of_gt hg2, ↓reduceIte, Prod.swap] at heq
        have heq' : e₁.1 = e₂.2 ∧ e₁.2 = e₂.1 := Prod.mk.inj heq
        rw [heq'.1, heq'.2] at ha1
        rw [D.antisymm e₂.1 e₂.2 ha2] at ha1; exact absurd ha1 (by decide)
      · have hg1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1B).1).2.1
        have hl2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2F).1).2.1
        have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1B).1).2.2
        have ha2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2F).1).2.2
        simp only [sym_e, not_lt_of_gt hg1, hl2, ↓reduceIte, Prod.swap] at heq
        have heq' : e₁.2 = e₂.1 ∧ e₁.1 = e₂.2 := Prod.mk.inj heq
        rw [heq'.1, heq'.2] at ha1
        rw [D.antisymm e₂.1 e₂.2 ha2] at ha1; exact absurd ha1 (by decide)
      · have hg1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1B).1).2.1
        have hg2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2B).1).2.1
        simp only [sym_e, not_lt_of_gt hg1, not_lt_of_gt hg2, ↓reduceIte] at heq
        exact Prod.swap_injective heq
    have hup_card : upS.card = d * (d - 1) / 2 := by
      have hup_eq : upS = S.offDiag.filter (fun e => e.1 < e.2) := by
        ext e; simp only [upS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
        exact ⟨fun ⟨h1, h2, hlt⟩ => ⟨⟨h1, h2, ne_of_lt hlt⟩, hlt⟩,
               fun ⟨⟨h1, h2, _⟩, hlt⟩ => ⟨h1, h2, hlt⟩⟩
      have hswap_card : (S.offDiag.filter fun e => e.2 < e.1).card =
          (S.offDiag.filter fun e => e.1 < e.2).card := by
        refine Finset.card_bij (fun e _ => e.swap) ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
        · intro ⟨a, b⟩ h
          obtain ⟨⟨ha, hb, hne⟩, hlt⟩ := by simpa [Finset.mem_offDiag] using h
          exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hb, ha, Ne.symm hne⟩, hlt⟩
        · intro ⟨a, b⟩ h
          obtain ⟨⟨ha, hb, hne⟩, hlt⟩ := by simpa [Finset.mem_offDiag] using h
          exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hb, ha, Ne.symm hne⟩, hlt⟩, rfl⟩
      have hpart : S.offDiag = (S.offDiag.filter fun e => e.1 < e.2) ∪
          (S.offDiag.filter fun e => e.2 < e.1) := by
        ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
        exact ⟨fun ⟨h1, h2, hne⟩ => (lt_or_gt_of_ne hne).elim
            (fun h => Or.inl ⟨⟨h1, h2, hne⟩, h⟩) (fun h => Or.inr ⟨⟨h1, h2, hne⟩, h⟩),
          fun h => h.elim (fun x => x.1) (fun x => x.1)⟩
      have hdisj_o : Disjoint (S.offDiag.filter fun e => e.1 < e.2)
          (S.offDiag.filter fun e => e.2 < e.1) :=
        Finset.disjoint_left.mpr fun e h1 h2 =>
          lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hoff_c : S.offDiag.card = d * d - d := by
        rw [Finset.offDiag_card, hS_card]
      rw [hpart, Finset.card_union_of_disjoint hdisj_o, hswap_card] at hoff_c
      have hmul : d * (d - 1) = d * d - d := by rw [Nat.mul_sub_left_distrib, mul_one]
      rw [hup_eq]; omega
    calc eFS + eBS
        = ((D.forwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S) ∪
            (D.backwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S)).card :=
            (Finset.card_union_of_disjoint hdisj).symm
      _ = (((D.forwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S) ∪
            (D.backwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S)).image sym_e).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ upS.card := Finset.card_le_card himg
      _ = d * (d - 1) / 2 := hup_card
  have hsuffix : d * (d + 1) / 2 + eBP + eBS ≤ D.backwardArcs.card := by
    have hsplit_d : d * (d - 1) / 2 + d * (d + 1) / 2 = d * d := by
      have h1 := Nat.div_add_mod (d * (d - 1)) 2
      have h2 := Nat.div_add_mod (d * (d + 1)) 2
      have hm1 : d * (d - 1) % 2 = 0 := by
        have := Nat.even_iff.mp (Nat.even_mul_succ_self (d - 1))
        rw [show d - 1 + 1 = d by omega] at this
        rwa [mul_comm]
      have hm2 : d * (d + 1) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self d)
      have heq : d * (d - 1) + d * (d + 1) = 2 * (d * d) := by
        zify [show 1 ≤ d by omega]; ring
      omega
    omega
  by_cases hch : 3 * d + 1 ≤ n
  · omega
  -- Case `n ≤ 3 * d`: force `q = 3 * d + 1 - n ≤ eBP + eBS`.
  push Not at hch
  let q : ℕ := 3 * d + 1 - n
  let vlast : Fin n := ⟨n - 1, by omega⟩
  have hmove := median_left_move_ineq hmed ⟨0, hn⟩ vlast
    (by simp only [vlast, Fin.lt_def]; omega) one_pos
  dsimp only at hmove
  have hv_not_Ov : vlast ∉ D.outNbrs vlast := fun h => by
    have := (Finset.mem_filter.mp h).2; rw [D.irrefl vlast] at this; exact Bool.false_ne_true this
  have hv_not_Iv : vlast ∉ D.inNbrs vlast := fun h => by
    have := (Finset.mem_filter.mp h).2; rw [D.irrefl vlast] at this; exact Bool.false_ne_true this
  have hJ_eq : (Finset.univ.filter fun u : Fin n => (⟨0, hn⟩ : Fin n) ≤ u ∧ u < vlast) =
      Finset.univ.erase vlast := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      Fin.le_def, Fin.lt_def, vlast]
    exact ⟨fun ⟨_, hlt⟩ => ⟨fun h => lt_irrefl _ (h ▸ hlt), trivial⟩,
           fun ⟨hne, _⟩ => ⟨Nat.zero_le _, by
             have hv : u.val ≠ n - 1 := fun h => hne (Fin.ext h)
             have := u.isLt; omega⟩⟩
  rw [hJ_eq,
    show D.outNbrs vlast ∩ Finset.univ.erase vlast = D.outNbrs vlast by
      ext u; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun x => x.1, fun x => ⟨x, fun heq => hv_not_Ov (heq ▸ x)⟩⟩,
    show D.inNbrs vlast ∩ Finset.univ.erase vlast = D.inNbrs vlast by
      ext u; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun x => x.1, fun x => ⟨x, fun heq => hv_not_Iv (heq ▸ x)⟩⟩] at hmove
  have hIv_ge : d ≤ (D.inNbrs vlast).card := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hmove
    have h1 : D.outDeg vlast ≤ D.inDeg vlast := by exact_mod_cast hmove
    exact (hd vlast).trans h1
  have hOv_ge : d ≤ (D.outNbrs vlast).card := hd vlast
  have hu_int : ∀ u ∈ D.outNbrs vlast, q ≤ (D.outNbrs u ∩ D.outNbrs vlast).card := fun u hu => by
    have hvu : D.adj vlast u = true := (Finset.mem_filter.mp hu).2
    have hdisj1 : Disjoint (D.outNbrs u \ D.outNbrs vlast) (D.outNbrs vlast) :=
      Finset.disjoint_sdiff.symm
    have hdisj2 : Disjoint (D.outNbrs u \ D.outNbrs vlast) (D.inNbrs vlast) :=
      Finset.disjoint_left.mpr fun w hw1 hw2 =>
        hfree ⟨vlast, u, w, hvu, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw1).1).2,
          (Finset.mem_filter.mp hw2).2⟩
    have hdisj3 : Disjoint (D.outNbrs vlast) (D.inNbrs vlast) :=
      Finset.disjoint_left.mpr fun w hw1 hw2 => by
        have h1 := (Finset.mem_filter.mp hw1).2
        have h2 := (Finset.mem_filter.mp hw2).2
        rw [D.antisymm vlast w h1] at h2; exact Bool.false_ne_true h2
    have hvn : vlast ∉ (D.outNbrs u \ D.outNbrs vlast) ∪ D.outNbrs vlast ∪ D.inNbrs vlast := by
      simp only [Finset.mem_union, Finset.mem_sdiff, hv_not_Ov, hv_not_Iv, or_false, not_and,
        not_not]
      intro h; exfalso
      have := (Finset.mem_filter.mp h).2; rw [D.antisymm vlast u hvu] at this
      exact Bool.false_ne_true this
    have hc := Finset.card_le_card (Finset.subset_univ
      (insert vlast ((D.outNbrs u \ D.outNbrs vlast) ∪ D.outNbrs vlast ∪ D.inNbrs vlast)))
    rw [Finset.card_insert_of_notMem hvn,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj2, hdisj3⟩),
      Finset.card_union_of_disjoint hdisj1, Finset.card_univ, Fintype.card_fin] at hc
    have hsp : (D.outNbrs u ∩ D.outNbrs vlast).card + (D.outNbrs u \ D.outNbrs vlast).card =
        (D.outNbrs u).card := Finset.card_inter_add_card_sdiff _ _
    have hu_deg := hd u
    change d ≤ (D.outNbrs u).card at hu_deg
    omega
  let OS := D.outNbrs vlast ∩ S
  let OP := D.outNbrs vlast ∩ P
  have hr_le_eBS : OS.card ≤ eBS := by
    have hv_S : vlast ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [vlast]; omega⟩
    have hsub : OS.image (fun u => (vlast, u)) ⊆
        D.backwardArcs.filter fun e => e.1 ∈ S ∧ e.2 ∈ S := by
      intro e he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨huO, huS⟩ := Finset.mem_inter.mp hu
      have hvu : D.adj vlast u = true := (Finset.mem_filter.mp huO).2
      have hlt : u < vlast := lt_of_le_of_ne (by simp only [Fin.le_def, vlast]; omega)
        (fun h => by subst h; rw [D.irrefl] at hvu; exact Bool.false_ne_true hvu)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hvu⟩, hv_S, huS⟩
    calc OS.card = (OS.image (fun u => (vlast, u))).card :=
          (Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2).symm
      _ ≤ eBS := Finset.card_le_card hsub
  have hq_le : q ≤ eBP + eBS := by
    by_cases hqr : q ≤ OS.card
    · omega
    · have hOP_deg : ∀ u ∈ OP, q - OS.card ≤ (D.outNbrs u ∩ OP).card := fun u hu => by
        have h1 := hu_int u (Finset.mem_inter.mp hu).1
        have hsub : D.outNbrs u ∩ D.outNbrs vlast ⊆ (D.outNbrs u ∩ OP) ∪ OS := fun w hw => by
          obtain ⟨hwu, hwv⟩ := Finset.mem_inter.mp hw
          by_cases hwS : w ∈ S
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwv, hwS⟩)
          · have hwP : w ∈ P := by
              have hnot : ¬(n - d ≤ w.val) := fun h => hwS (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, Nat.lt_of_not_ge hnot⟩
            exact Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨hwu, Finset.mem_inter.mpr ⟨hwv, hwP⟩⟩)
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        omega
      have hOP_ne : OP.Nonempty := by
        have hOS_lt : OS.card < (D.outNbrs vlast).card := by
          have h1 : OS.card ≤ (S.erase vlast).card := Finset.card_le_card fun u hu => by
            obtain ⟨huO, huS⟩ := Finset.mem_inter.mp hu
            exact Finset.mem_erase.mpr ⟨fun heq => hv_not_Ov (heq ▸ huO), huS⟩
          have hv_S : vlast ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [vlast]; omega⟩
          rw [Finset.card_erase_of_mem hv_S, hS_card] at h1
          omega
        have hpart : OS.card + OP.card = (D.outNbrs vlast).card := by
          have hdisj : Disjoint OS OP := Finset.disjoint_left.mpr fun u h1 h2 => by
            have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
            have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
            omega
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1; ext u; simp only [OS, OP, S, P, Finset.mem_union, Finset.mem_inter,
            Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : n - d ≤ u.val <;> simp [h, not_le.mp, show n - d ≤ u.val → ¬(u.val < n - d) by omega]
        exact Finset.card_pos.mp (by omega)
      have hOP_fas := fas_lower_of_min_outdeg_on D OP (q - OS.card) hOP_ne hOP_deg
      have hle_P : (D.backwardArcs.filter fun e => e.1 ∈ OP ∧ e.2 ∈ OP).card ≤ eBP :=
        Finset.card_le_card fun e he => by
          obtain ⟨hb, h1, h2⟩ := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨hb, (Finset.mem_inter.mp h1).2, (Finset.mem_inter.mp h2).2⟩
      have hlin : ∀ t : ℕ, t ≤ t * (t + 1) / 2 := fun t => by
        have h1 := Nat.div_add_mod (t * (t + 1)) 2
        have hm : t * (t + 1) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self t)
        have hsq : 2 * t ≤ t * (t + 1) := by cases t <;> nlinarith
        omega
      have hsub_le := hlin (q - OS.card)
      omega
  omega

/-- Permutation-existential corollary of Theorem 3 (no `IsMedianOrder` hypothesis needed). -/
theorem exists_perm_fas_jump_bound {n d : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle) (hd : ∀ v : Fin n, d ≤ D.outDeg v) :
    ∃ π : Equiv.Perm (Fin n),
      3 * d + 1 + d * (d + 1) / 2 ≤ n + (D.relabel π).backwardArcs.card := by
  obtain ⟨π, hπ⟩ := exists_median_order D
  refine ⟨π, median_fas_jump_bound hn (D.relabel_not_triangle hfree π) (fun v => ?_) hπ⟩
  have hcard : (D.relabel π).outDeg v = D.outDeg (π v) := by
    unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs
    refine Finset.card_bij (fun u _ => π u)
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h => π.injective h)
      (fun w hw => ⟨π.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change D.adj (π v) (π (π.symm w)) = true; simpa using (Finset.mem_filter.mp hw).2⟩, by simp⟩)
  rw [hcard]; exact hd (π v)

/-- **Median-Order Theorem 4 (`paradigm_median_css` Thm 4 — Tight Packing Law):**
    `|B_π| + |supp(F_π²)| ≤ (n - 1) * (n - 2) / 2` and `|supp(F_π²) \ F_π| ≤ γ(D)`. -/
theorem median_tight_packing_law {n : ℕ} {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedTriangle) (hmed : IsMedianOrder D) :
    D.backwardArcs.card + D.forwardTwoStep.card ≤ (n - 1) * (n - 2) / 2 ∧
    (D.forwardTwoStep.filter fun e => D.adj e.1 e.2 = false).card ≤
      (Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ D.isGap e.1 e.2 = true).card := by
  have ⟨hspan3, _⟩ := median_backward_span_ge_three_and_sum hfree hmed
  -- (1) Count pairs `(i, k)` in `Fin n × Fin n` with `i + 2 ≤ k`.
  have hpairs_card : ∀ m : ℕ,
      (Finset.univ.filter fun e : Fin m × Fin m => e.1.val + 2 ≤ e.2.val).card =
        (m - 1) * (m - 2) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        let old := (Finset.univ.filter fun e : Fin (m + 1) × Fin (m + 1) =>
          e.1.val + 2 ≤ e.2.val).filter fun e => e.2.val < m
        let nw := (Finset.univ.filter fun e : Fin (m + 1) × Fin (m + 1) =>
          e.1.val + 2 ≤ e.2.val).filter fun e => e.2.val = m
        have hpart : (Finset.univ.filter fun e : Fin (m + 1) × Fin (m + 1) =>
            e.1.val + 2 ≤ e.2.val) = old ∪ nw := by
          ext e; simp only [old, nw, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; by_cases hm : e.2.val < m
            · exact Or.inl ⟨h, hm⟩
            · exact Or.inr ⟨h, by omega⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        have hdisj : Disjoint old nw :=
          Finset.disjoint_left.mpr fun e h1 h2 => by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hold_c : old.card = (m - 1) * (m - 2) / 2 := by
          rw [← ih]
          refine Finset.card_bij (fun e he =>
            (⟨e.1.val, by have := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
                          have := (Finset.mem_filter.mp he).2; omega⟩,
             ⟨e.2.val, (Finset.mem_filter.mp he).2⟩)) ?_ ?_ ?_
          · intro e he
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩
          · intro e₁ _ e₂ _ h
            have h1 := congrArg (fun p : Fin m × Fin m => p.1.val) h
            have h2 := congrArg (fun p : Fin m × Fin m => p.2.val) h
            exact Prod.ext (Fin.ext h1) (Fin.ext h2)
          · intro e he
            have hle := (Finset.mem_filter.mp he).2
            refine ⟨(⟨e.1.val, by omega⟩, ⟨e.2.val, by omega⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, e.2.isLt⟩,
              Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
        have hnw_c : nw.card = m - 1 := by
          have heq : nw.image (fun e => e.1.val) = Finset.range (m - 1) := by
            ext k; simp only [nw, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨e, ⟨hle, hm⟩, rfl⟩; omega
            · intro hk
              exact ⟨(⟨k, by omega⟩, ⟨m, by omega⟩), ⟨by dsimp; omega, rfl⟩, rfl⟩
          rw [← Finset.card_image_of_injOn (fun e₁ he₁ e₂ he₂ heq => by
                have h1 := (Finset.mem_filter.mp he₁).2
                have h2 := (Finset.mem_filter.mp he₂).2
                exact Prod.ext (Fin.ext heq) (Fin.ext (h1.trans h2.symm))),
              heq, Finset.card_range]
        rw [hpart, Finset.card_union_of_disjoint hdisj, hold_c, hnw_c]
        cases m with
        | zero => simp
        | succ k =>
            have h1 := Nat.div_add_mod (k * (k - 1)) 2
            have hm1 : k * (k - 1) % 2 = 0 := by
              cases k with
              | zero => simp
              | succ r =>
                  have := Nat.even_iff.mp (Nat.even_mul_succ_self r)
                  simpa [mul_comm] using this
            have h2 := Nat.div_add_mod ((k + 1) * k) 2
            have hm2 : (k + 1) * k % 2 = 0 := by
              have := Nat.even_iff.mp (Nat.even_mul_succ_self k)
              simpa [mul_comm] using this
            have hk1 : k + 1 - 2 = k - 1 := by omega
            have hk2 : k + 1 + 1 - 2 = k := by omega
            simp only [Nat.add_sub_cancel, hk1, hk2]
            have halg : k * (k - 1) + 2 * k = (k + 1) * k := by
              cases k with
              | zero => simp
              | succ r => simp only [Nat.add_sub_cancel]; ring
            nlinarith
  have hB_sub : D.backwardArcs.image Prod.swap ⊆
      Finset.univ.filter fun e : Fin n × Fin n => e.1.val + 2 ≤ e.2.val := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    have := hspan3 e' he'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [Prod.swap]; omega⟩
  have hF2_sub : D.forwardTwoStep ⊆
      Finset.univ.filter fun e : Fin n × Fin n => e.1.val + 2 ≤ e.2.val := by
    intro ⟨i, k⟩ he
    obtain ⟨j, hij, hjk, _, _⟩ := (Finset.mem_filter.mp he).2
    have h1 : i.val < j.val := hij
    have h2 : j.val < k.val := hjk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.val + 2 ≤ k.val; omega⟩
  have hdisj : Disjoint (D.backwardArcs.image Prod.swap) D.forwardTwoStep :=
    Finset.disjoint_left.mpr fun ⟨i, k⟩ h1 h2 => by
      obtain ⟨e', he', heq⟩ := Finset.mem_image.mp h1
      have he'_eq : e' = (k, i) := by
        have h := Prod.mk.inj heq; exact Prod.ext h.2 h.1
      rw [he'_eq] at he'
      have hki : D.adj k i = true := (Finset.mem_filter.mp he').2.2
      obtain ⟨j, _, _, hij, hjk⟩ := (Finset.mem_filter.mp h2).2
      exact hfree ⟨i, j, k, hij, hjk, hki⟩
  have hpack1 : D.backwardArcs.card + D.forwardTwoStep.card ≤ (n - 1) * (n - 2) / 2 := by
    calc D.backwardArcs.card + D.forwardTwoStep.card
        = (D.backwardArcs.image Prod.swap).card + D.forwardTwoStep.card := by
            rw [Finset.card_image_of_injective _ Prod.swap_injective]
      _ = ((D.backwardArcs.image Prod.swap) ∪ D.forwardTwoStep).card :=
            (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ.filter fun e : Fin n × Fin n => e.1.val + 2 ≤ e.2.val).card :=
            Finset.card_le_card (Finset.union_subset hB_sub hF2_sub)
      _ = (n - 1) * (n - 2) / 2 := hpairs_card n
  have hpack2 : (D.forwardTwoStep.filter fun e => D.adj e.1 e.2 = false).card ≤
      (Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ D.isGap e.1 e.2 = true).card :=
    Finset.card_le_card fun ⟨i, k⟩ he => by
      obtain ⟨hf2, hik_f⟩ := Finset.mem_filter.mp he
      obtain ⟨j, hij, hjk, h_ij, h_jk⟩ := (Finset.mem_filter.mp hf2).2
      have hki_f : D.adj k i = false := by
        cases h : D.adj k i
        · rfl
        · exact absurd ⟨i, j, k, h_ij, h_jk, h⟩ hfree
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_trans hij hjk,
         (D.isGap_eq_true_iff i k).mpr ⟨ne_of_lt (lt_trans hij hjk), hik_f, hki_f⟩⟩
  exact ⟨hpack1, hpack2⟩

/-- **Median-Order Theorem 5 (`paradigm_median_css` Thm 5 — 5-Line Weighted CSS `β_x ≤ γ_x`):**
    For every `C_3`-free oriented digraph `D` and every nonnegative vertex weight vector `x ≥ 0`,
    there exists a linear ordering `π` with weighted backward arcs `≤` weighted gaps. -/
theorem weighted_css_fas_le_gaps : ∀ (n : ℕ) (D : OrientedDigraph n),
    ¬D.hasDirectedTriangle → ∀ (x : Fin n → ℝ), (∀ i : Fin n, 0 ≤ x i) →
    ∃ π : Equiv.Perm (Fin n),
      weightedFAS (D.relabel π) (x ∘ π) ≤
        (1 / 2) * ∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then x i * x j else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro D hfree x hx_nn
      let gapW {m : ℕ} (E : OrientedDigraph m) (y : Fin m → ℝ) : ℝ :=
        (1 / 2) * ∑ i : Fin m, ∑ j : Fin m, if E.isGap i j = true then y i * y j else 0
      change ∃ π : Equiv.Perm (Fin n), weightedFAS (D.relabel π) (x ∘ π) ≤ gapW D x
      have hgapW_nn : ∀ {m : ℕ} (E : OrientedDigraph m) (y : Fin m → ℝ),
          (∀ i, 0 ≤ y i) → 0 ≤ gapW E y := fun E y hy =>
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => by split_ifs; exact mul_nonneg (hy i) (hy j); norm_num)
      -- Helper: concatenate orderings of a bipartition `A ⊔ Aᶜ` with `A` before `Aᶜ`.
      have hconcat : ∀ (A : Finset (Fin n)), A.Nonempty → A ≠ Finset.univ →
          ∃ π : Equiv.Perm (Fin n),
            weightedFAS (D.relabel π) (x ∘ π) ≤
              gapW D x - (∑ a ∈ A, ∑ b ∈ Aᶜ, if D.isGap a b = true then x a * x b else 0) +
              (∑ a ∈ A, ∑ b ∈ Aᶜ, if D.adj b a = true then x b * x a else 0) := by
        intro A hAne hAne_u
        let B := Aᶜ
        have hAB_sum : A.card + B.card = n := by
          simp [B]
        have hAlt : A.card < n := by
          have hBne : B.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro he
            exact hAne_u (by rwa [Finset.compl_eq_empty_iff] at he)
          have : 0 < B.card := Finset.card_pos.mpr hBne
          omega
        have hBlt : B.card < n := by
          have : 0 < A.card := Finset.card_pos.mpr hAne
          omega
        let eA : Fin A.card ≃ { u // u ∈ A } := A.equivFin.symm
        let eB : Fin B.card ≃ { u // u ∈ B } := B.equivFin.symm
        let DA : OrientedDigraph A.card :=
          { adj := fun u v => D.adj (eA u).1 (eA v).1
            irrefl := fun u => D.irrefl (eA u).1
            antisymm := fun u v h => D.antisymm (eA u).1 (eA v).1 h }
        let DB : OrientedDigraph B.card :=
          { adj := fun u v => D.adj (eB u).1 (eB v).1
            irrefl := fun u => D.irrefl (eB u).1
            antisymm := fun u v h => D.antisymm (eB u).1 (eB v).1 h }
        obtain ⟨πA, hπA⟩ := ih A.card hAlt DA
          (fun ⟨u, v, w, huv, hvw, hwu⟩ => hfree ⟨(eA u).1, (eA v).1, (eA w).1, huv, hvw, hwu⟩)
          (fun u => x (eA u).1) (fun u => hx_nn (eA u).1)
        obtain ⟨πB, hπB⟩ := ih B.card hBlt DB
          (fun ⟨u, v, w, huv, hvw, hwu⟩ => hfree ⟨(eB u).1, (eB v).1, (eB w).1, huv, hvw, hwu⟩)
          (fun u => x (eB u).1) (fun u => hx_nn (eB u).1)
        let fA : Fin A.card → Fin n := fun i => (eA (πA i)).1
        let fB : Fin B.card → Fin n := fun j => (eB (πB j)).1
        let toF : Fin n → Fin n := fun k =>
          if h : k.val < A.card then fA ⟨k.val, h⟩ else fB ⟨k.val - A.card, by omega⟩
        have hinj : Function.Injective toF := fun k₁ k₂ heq => by
          dsimp only [toF] at heq
          by_cases h1 : k₁.val < A.card <;> by_cases h2 : k₂.val < A.card
          · simp only [h1, h2, ↓reduceDIte] at heq
            have hi := πA.injective (eA.injective (Subtype.ext heq))
            exact Fin.ext (by simpa using congrArg Fin.val hi)
          · exfalso; simp only [h1, h2, ↓reduceDIte] at heq
            have hm1 : fA ⟨k₁.val, h1⟩ ∈ A := (eA _).2
            have hm2 : fB ⟨k₂.val - A.card, by omega⟩ ∈ Aᶜ := (eB _).2
            exact (Finset.mem_compl.mp hm2) (heq ▸ hm1)
          · exfalso; simp only [h1, h2, ↓reduceDIte] at heq
            have hm1 : fB ⟨k₁.val - A.card, by omega⟩ ∈ Aᶜ := (eB _).2
            have hm2 : fA ⟨k₂.val, h2⟩ ∈ A := (eA _).2
            exact (Finset.mem_compl.mp hm1) (heq.symm ▸ hm2)
          · simp only [h1, h2, ↓reduceDIte] at heq
            have hj := πB.injective (eB.injective (Subtype.ext heq))
            have hv := congrArg Fin.val hj; dsimp at hv
            exact Fin.ext (by omega)
        let π : Equiv.Perm (Fin n) := Equiv.ofBijective toF (Finite.injective_iff_bijective.mp hinj)
        refine ⟨π, ?_⟩
        -- Split `weightedFAS (D.relabel π) (x ∘ π)` into `AA + BB + BA`.
        have hfas_eq : weightedFAS (D.relabel π) (x ∘ π) =
            weightedFAS (DA.relabel πA) ((fun u => x (eA u).1) ∘ πA) +
            weightedFAS (DB.relabel πB) ((fun u => x (eB u).1) ∘ πB) +
            ∑ a ∈ A, ∑ b ∈ B, if D.adj b a = true then x b * x a else 0 := by
          have hS : ∀ {m : ℕ} (E : OrientedDigraph m) (y : Fin m → ℝ),
              weightedFAS E y =
                ∑ p : Fin m, ∑ q : Fin m, if q < p ∧ E.adj p q = true then y p * y q else 0 :=
            fun E y => by
              unfold weightedFAS OrientedDigraph.backwardArcs
              rw [Finset.sum_filter, Fintype.sum_prod_type]
          have hsplit_sum : ∀ (f : Fin n → ℝ),
              ∑ k : Fin n, f k =
                (∑ i : Fin A.card, f ⟨i.val, by omega⟩) +
                (∑ j : Fin B.card, f ⟨A.card + j.val, by omega⟩) := fun f => by
            let e : Fin A.card ⊕ Fin B.card ≃ Fin n :=
              finSumFinEquiv.trans (finCongr hAB_sum)
            rw [← Fintype.sum_equiv e (fun s => f (e s)) f (fun _ => rfl), Fintype.sum_sum_type]
            congr 1
          rw [hS, hS, hS]
          have hinner : ∀ k : Fin n,
              (∑ l : Fin n, if l < k ∧ D.adj (π k) (π l) = true then x (π k) * x (π l) else 0) =
              (∑ i : Fin A.card, if (⟨i.val, by omega⟩ : Fin n) < k ∧
                  D.adj (π k) (fA i) = true then x (π k) * x (fA i) else 0) +
              (∑ j : Fin B.card, if (⟨A.card + j.val, by omega⟩ : Fin n) < k ∧
                  D.adj (π k) (fB j) = true then x (π k) * x (fB j) else 0) := fun k => by
            rw [hsplit_sum]
            congr 1
            · refine Finset.sum_congr rfl fun i _ => ?_
              have hπi : π ⟨i.val, by omega⟩ = fA i := by
                show toF ⟨i.val, by omega⟩ = fA i; dsimp [toF]; simp [i.isLt]
              simp only [hπi]
            · refine Finset.sum_congr rfl fun j _ => ?_
              have hπj : π ⟨A.card + j.val, by omega⟩ = fB j := by
                show toF ⟨A.card + j.val, by omega⟩ = fB j
                dsimp [toF]; simp [show ¬(A.card + j.val < A.card) by omega]
              simp only [hπj]
          have hre : (∑ p : Fin n, ∑ q : Fin n,
                if q < p ∧ (D.relabel π).adj p q = true then (x ∘ π) p * (x ∘ π) q else 0) =
              ∑ k : Fin n, ∑ l : Fin n,
                if l < k ∧ D.adj (π k) (π l) = true then x (π k) * x (π l) else 0 :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
              by_cases h : q < p ∧ D.adj (π p) (π q) = true
              · simp [OrientedDigraph.relabel, h]
              · simp [OrientedDigraph.relabel, h]
          rw [hre, Finset.sum_congr rfl fun k _ => hinner k, Finset.sum_add_distrib]
          rw [hsplit_sum (fun k => ∑ i : Fin A.card, if (⟨i.val, by omega⟩ : Fin n) < k ∧
                D.adj (π k) (fA i) = true then x (π k) * x (fA i) else 0),
              hsplit_sum (fun k => ∑ j : Fin B.card, if (⟨A.card + j.val, by omega⟩ : Fin n) < k ∧
                D.adj (π k) (fB j) = true then x (π k) * x (fB j) else 0)]
          have hAA : (∑ p : Fin A.card, ∑ i : Fin A.card,
                if (⟨i.val, by omega⟩ : Fin n) < ⟨p.val, by omega⟩ ∧
                  D.adj (π ⟨p.val, by omega⟩) (fA i) = true
                then x (π ⟨p.val, by omega⟩) * x (fA i) else 0) =
              ∑ p : Fin A.card, ∑ q : Fin A.card,
                if q < p ∧ (DA.relabel πA).adj p q = true
                then x (eA (πA p)).1 * x (eA (πA q)).1 else 0 :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
              have hπp : π ⟨p.val, by omega⟩ = fA p := by
                show toF ⟨p.val, by omega⟩ = fA p; dsimp [toF]; simp [p.isLt]
              simp only [hπp, fA, Fin.lt_def]; rfl
          have hAB0 : (∑ p : Fin A.card, ∑ j : Fin B.card,
                if (⟨A.card + j.val, by omega⟩ : Fin n) < ⟨p.val, by omega⟩ ∧
                  D.adj (π ⟨p.val, by omega⟩) (fB j) = true
                then x (π ⟨p.val, by omega⟩) * x (fB j) else 0) = 0 :=
            Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun j _ => by
              have : ¬((⟨A.card + j.val, by omega⟩ : Fin n) < ⟨p.val, by omega⟩) := by
                simp only [Fin.lt_def]; omega
              simp [this]
          have hBA : (∑ q : Fin B.card, ∑ i : Fin A.card,
                if (⟨i.val, by omega⟩ : Fin n) < ⟨A.card + q.val, by omega⟩ ∧
                  D.adj (π ⟨A.card + q.val, by omega⟩) (fA i) = true
                then x (π ⟨A.card + q.val, by omega⟩) * x (fA i) else 0) =
              ∑ a ∈ A, ∑ b ∈ B, if D.adj b a = true then x b * x a else 0 := by
            rw [Finset.sum_comm]
            have h1 : ∀ i : Fin A.card,
                (∑ q : Fin B.card,
                  if (⟨i.val, by omega⟩ : Fin n) < ⟨A.card + q.val, by omega⟩ ∧
                    D.adj (π ⟨A.card + q.val, by omega⟩) (fA i) = true
                  then x (π ⟨A.card + q.val, by omega⟩) * x (fA i) else 0) =
                ∑ b ∈ B, if D.adj b (fA i) = true then x b * x (fA i) else 0 := fun i =>
              Finset.sum_bij (fun q _ => fB q) (fun q _ => (eB _).2)
                (fun _ _ _ _ h => πB.injective (eB.injective (Subtype.ext h)))
                (fun b hb => ⟨πB.symm (eB.symm ⟨b, hb⟩), Finset.mem_univ _, by simp [fB]⟩)
                (fun q _ => by
                  have hπq : π ⟨A.card + q.val, by omega⟩ = fB q := by
                    show toF ⟨A.card + q.val, by omega⟩ = fB q
                    dsimp [toF]; simp [show ¬(A.card + q.val < A.card) by omega]
                  have hlt : (⟨i.val, by omega⟩ : Fin n) < ⟨A.card + q.val, by omega⟩ := by
                    simp only [Fin.lt_def]; omega
                  simp [hπq, hlt])
            simp_rw [h1]
            exact Finset.sum_bij (fun i _ => fA i) (fun i _ => (eA _).2)
              (fun _ _ _ _ h => πA.injective (eA.injective (Subtype.ext h)))
              (fun a ha => ⟨πA.symm (eA.symm ⟨a, ha⟩), Finset.mem_univ _, by simp [fA]⟩)
              (fun _ _ => rfl)
          have hBB : (∑ q : Fin B.card, ∑ j : Fin B.card,
                if (⟨A.card + j.val, by omega⟩ : Fin n) < ⟨A.card + q.val, by omega⟩ ∧
                  D.adj (π ⟨A.card + q.val, by omega⟩) (fB j) = true
                then x (π ⟨A.card + q.val, by omega⟩) * x (fB j) else 0) =
              ∑ p : Fin B.card, ∑ q : Fin B.card,
                if q < p ∧ (DB.relabel πB).adj p q = true
                then x (eB (πB p)).1 * x (eB (πB q)).1 else 0 :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
              have hπp : π ⟨A.card + p.val, by omega⟩ = fB p := by
                show toF ⟨A.card + p.val, by omega⟩ = fB p
                dsimp [toF]; simp [show ¬(A.card + p.val < A.card) by omega]
              simp only [hπp, fB, Fin.lt_def, Nat.add_lt_add_iff_left]; rfl
          rw [hAA, hAB0, hBA, hBB]; simp only [Function.comp_apply]; ring
        -- Split `gapW D x = gapW DA + gapW DB + g(A, B)`.
        have hgap_split : gapW D x =
            gapW DA (fun u => x (eA u).1) + gapW DB (fun u => x (eB u).1) +
            ∑ a ∈ A, ∑ b ∈ B, if D.isGap a b = true then x a * x b else 0 := by
          have hsub_u : ∀ f : Fin n → ℝ, ∑ u : Fin n, f u = (∑ a ∈ A, f a) + (∑ b ∈ B, f b) :=
            fun f => by rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
          have hsym_AB : ∑ b ∈ B, ∑ a ∈ A, (if D.isGap b a = true then x b * x a else 0) =
              ∑ a ∈ A, ∑ b ∈ B, if D.isGap a b = true then x a * x b else 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
              rw [D.isGap_symm]; ring
          have hgA : ∑ i : Fin A.card, ∑ j : Fin A.card,
                (if DA.isGap i j = true then x (eA i).1 * x (eA j).1 else 0) =
              ∑ a ∈ A, ∑ a' ∈ A, if D.isGap a a' = true then x a * x a' else 0 :=
            Finset.sum_bij (fun i _ => (eA i).1) (fun i _ => (eA i).2)
              (fun _ _ _ _ h => eA.injective (Subtype.ext h))
              (fun a ha => ⟨eA.symm ⟨a, ha⟩, Finset.mem_univ _, by simp⟩)
              (fun i _ => Finset.sum_bij (fun j _ => (eA j).1) (fun j _ => (eA j).2)
                (fun _ _ _ _ h => eA.injective (Subtype.ext h))
                (fun a' ha' => ⟨eA.symm ⟨a', ha'⟩, Finset.mem_univ _, by simp⟩)
                (fun j _ => by
                  have hiff : DA.isGap i j = true ↔ D.isGap (eA i).1 (eA j).1 = true := by
                    simp only [OrientedDigraph.isGap_eq_true_iff, ne_eq]
                    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨fun h => h1 (eA.injective (Subtype.ext h)), h2, h3⟩,
                           fun ⟨h1, h2, h3⟩ => ⟨fun h => h1 (congrArg (fun z => (eA z).1) h), h2, h3⟩⟩
                  by_cases h : DA.isGap i j = true
                  · simp [h, hiff.mp h]
                  · have h' : ¬(D.isGap (eA i).1 (eA j).1 = true) := fun hg => h (hiff.mpr hg)
                    simp [h, h']))
          have hgB : ∑ i : Fin B.card, ∑ j : Fin B.card,
                (if DB.isGap i j = true then x (eB i).1 * x (eB j).1 else 0) =
              ∑ b ∈ B, ∑ b' ∈ B, if D.isGap b b' = true then x b * x b' else 0 :=
            Finset.sum_bij (fun i _ => (eB i).1) (fun i _ => (eB i).2)
              (fun _ _ _ _ h => eB.injective (Subtype.ext h))
              (fun b hb => ⟨eB.symm ⟨b, hb⟩, Finset.mem_univ _, by simp⟩)
              (fun i _ => Finset.sum_bij (fun j _ => (eB j).1) (fun j _ => (eB j).2)
                (fun _ _ _ _ h => eB.injective (Subtype.ext h))
                (fun b' hb' => ⟨eB.symm ⟨b', hb'⟩, Finset.mem_univ _, by simp⟩)
                (fun j _ => by
                  have hiff : DB.isGap i j = true ↔ D.isGap (eB i).1 (eB j).1 = true := by
                    simp only [OrientedDigraph.isGap_eq_true_iff, ne_eq]
                    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨fun h => h1 (eB.injective (Subtype.ext h)), h2, h3⟩,
                           fun ⟨h1, h2, h3⟩ => ⟨fun h => h1 (congrArg (fun z => (eB z).1) h), h2, h3⟩⟩
                  by_cases h : DB.isGap i j = true
                  · simp [h, hiff.mp h]
                  · have h' : ¬(D.isGap (eB i).1 (eB j).1 = true) := fun hg => h (hiff.mpr hg)
                    simp [h, h']))
          dsimp only [gapW]
          rw [hgA, hgB]
          have htot : ∑ i : Fin n, ∑ j : Fin n, (if D.isGap i j = true then x i * x j else 0) =
              (∑ a ∈ A, ∑ a' ∈ A, if D.isGap a a' = true then x a * x a' else 0) +
              (∑ a ∈ A, ∑ b ∈ B, if D.isGap a b = true then x a * x b else 0) +
              (∑ b ∈ B, ∑ a ∈ A, if D.isGap b a = true then x b * x a else 0) +
              (∑ b ∈ B, ∑ b' ∈ B, if D.isGap b b' = true then x b * x b' else 0) := by
            rw [hsub_u]
            simp_rw [hsub_u, Finset.sum_add_distrib]
            ring
          rw [htot, hsym_AB]; ring
        change weightedFAS (D.relabel π) (x ∘ π) ≤
          gapW D x - (∑ a ∈ A, ∑ b ∈ B, if D.isGap a b = true then x a * x b else 0) +
          (∑ a ∈ A, ∑ b ∈ B, if D.adj b a = true then x b * x a else 0)
        change weightedFAS (DA.relabel πA) ((fun u => x (eA u).1) ∘ πA) ≤
          gapW DA (fun u => x (eA u).1) at hπA
        change weightedFAS (DB.relabel πB) ((fun u => x (eB u).1) ∘ πB) ≤
          gapW DB (fun u => x (eB u).1) at hπB
        linarith [hfas_eq, hπA, hπB, hgap_split]
      by_cases hn1 : n ≤ 1
      · refine ⟨Equiv.refl _, ?_⟩
        have hB0 : (D.relabel (Equiv.refl _)).backwardArcs = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun ⟨a, b⟩ h => by
            have hlt : b.val < a.val := (Finset.mem_filter.mp h).2.1; omega
        rw [weightedFAS, hB0, Finset.sum_empty]
        exact hgapW_nn D x hx_nn
      · have hn2 : 2 ≤ n := by omega
        by_cases hdeg0 : ∃ v : Fin n, x v = 0 ∨ D.inNbrs v = ∅
        · obtain ⟨v, hv⟩ := hdeg0
          have hv_ne_u : ({v} : Finset (Fin n)) ≠ Finset.univ := fun heq => by
            have := congrArg Finset.card heq; simp at this; omega
          obtain ⟨π, hπ⟩ := hconcat {v} (Finset.singleton_nonempty v) hv_ne_u
          refine ⟨π, ?_⟩
          have hcross0 : (∑ a ∈ ({v} : Finset (Fin n)), ∑ b ∈ ({v} : Finset (Fin n))ᶜ,
              if D.adj b a = true then x b * x a else 0) = 0 := by
            simp only [Finset.sum_singleton]
            refine Finset.sum_eq_zero fun b _ => ?_
            rcases hv with hx0 | hin0
            · simp [hx0]
            · have hf : D.adj b v = false := by
                cases h : D.adj b v
                · rfl
                · exfalso
                  have : b ∈ D.inNbrs v := Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩
                  rw [hin0] at this; simp at this
              simp [hf]
          have hg_nn : 0 ≤ ∑ a ∈ ({v} : Finset (Fin n)), ∑ b ∈ ({v} : Finset (Fin n))ᶜ,
              if D.isGap a b = true then x a * x b else 0 :=
            Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
              split_ifs; exact mul_nonneg (hx_nn a) (hx_nn b); norm_num
          linarith [hπ, hcross0, hg_nn]
        · push Not at hdeg0
          have hx_pos : ∀ v : Fin n, 0 < x v := fun v =>
            lt_of_le_of_ne (hx_nn v) (Ne.symm (hdeg0 v).1)
          -- Exact Weighted Open-2-Path Identity: `∑_v x_v e(G_v → I_v) = ∑_v x_v g(I_v, O_v)`.
          have htriple :
              ∑ v : Fin n, x v * (∑ a ∈ D.inNbrs v, ∑ b ∈ (D.inNbrs v)ᶜ,
                if D.adj b a = true then x b * x a else 0) ≤
              ∑ v : Fin n, x v * (∑ a ∈ D.inNbrs v, ∑ b ∈ (D.inNbrs v)ᶜ,
                if D.isGap a b = true then x a * x b else 0) := by
            have hL_eq : ∑ v : Fin n, x v * (∑ a ∈ D.inNbrs v, ∑ b ∈ (D.inNbrs v)ᶜ,
                  if D.adj b a = true then x b * x a else 0) =
                ∑ v : Fin n, ∑ a : Fin n, ∑ b : Fin n,
                  if D.adj a v = true ∧ D.adj b a = true ∧ D.isGap v b = true
                  then x v * x a * x b else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.mul_sum, OrientedDigraph.inNbrs, Finset.sum_filter]
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases hav : D.adj a v = true
              · simp only [hav, true_and, ↓reduceIte, Finset.mul_sum]
                rw [← Finset.sum_filter]
                have hpt : ∀ b : Fin n,
                    (if b ∈ (D.inNbrs v)ᶜ then x v * (if D.adj b a = true then x b * x a else 0) else 0) =
                    (if D.adj b a = true ∧ D.isGap v b = true then x v * x a * x b else 0) := fun b => by
                  by_cases hba : D.adj b a = true
                  · by_cases hbI : b ∈ (D.inNbrs v)ᶜ
                    · have hbv_f : D.adj b v = false := by
                        cases h : D.adj b v
                        · rfl
                        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
                            (Finset.mem_compl.mp hbI)
                      have hvb_ne : v ≠ b := fun h => by
                        subst h; rw [D.antisymm a v hav] at hba; exact Bool.false_ne_true hba
                      have hvb_f : D.adj v b = false := by
                        cases h : D.adj v b
                        · rfl
                        · exact absurd ⟨a, v, b, hav, h, hba⟩ hfree
                      have hgap : D.isGap v b = true := (D.isGap_eq_true_iff v b).mpr ⟨hvb_ne, hvb_f, hbv_f⟩
                      simp [hbI, hba, hgap]; ring
                    · have hb_in : D.adj b v = true := by
                        have := not_not.mp (mt Finset.mem_compl.mpr hbI)
                        exact (Finset.mem_filter.mp this).2
                      have hnot_gap : ¬(D.isGap v b = true) := fun hg => by
                        have := ((D.isGap_eq_true_iff v b).mp hg).2.2
                        rw [hb_in] at this; exact absurd this (by decide)
                      simp [hbI, hba, hnot_gap]
                  · simp [hba]
                rw [Finset.sum_filter]
                calc ∑ b ∈ (D.inNbrs v)ᶜ, x v * (if D.adj b a = true then x b * x a else 0)
                    = ∑ b : Fin n, if b ∈ (D.inNbrs v)ᶜ then
                        x v * (if D.adj b a = true then x b * x a else 0) else 0 := by
                        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
                  _ = _ := Finset.sum_congr rfl fun b _ => hpt b
              · simp [hav]
            have hR_ge : ∑ v : Fin n, ∑ a : Fin n, ∑ b : Fin n,
                  (if D.adj a v = true ∧ D.adj b a = true ∧ D.isGap v b = true
                   then x v * x a * x b else 0) ≤
                ∑ v : Fin n, x v * (∑ a ∈ D.inNbrs v, ∑ b ∈ (D.inNbrs v)ᶜ,
                  if D.isGap a b = true then x a * x b else 0) := by
              have hswap : ∑ v : Fin n, ∑ a : Fin n, ∑ b : Fin n,
                    (if D.adj a v = true ∧ D.adj b a = true ∧ D.isGap v b = true
                     then x v * x a * x b else 0) =
                  ∑ a : Fin n, x a * (∑ b ∈ D.inNbrs a, ∑ v ∈ D.outNbrs a,
                    if D.isGap b v = true then x b * x v else 0) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum, OrientedDigraph.inNbrs, Finset.sum_filter, Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ => ?_
                by_cases hba : D.adj b a = true
                · simp only [hba, true_and, ↓reduceIte, Finset.mul_sum,
                    OrientedDigraph.outNbrs, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  rw [D.isGap_symm v b]
                  by_cases hav : D.adj a v = true
                  · by_cases hg : D.isGap b v = true
                    · simp [hav, hg]; ring
                    · simp [hav, hg]
                  · simp [hav]
                · simp [hba]
              rw [hswap]
              refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun b _ => ?_) (le_of_lt (hx_pos a))
              have hsub : D.outNbrs a ⊆ (D.inNbrs a)ᶜ := fun v hv =>
                Finset.mem_compl.mpr fun hI => by
                  have h1 := (Finset.mem_filter.mp hv).2
                  have h2 := (Finset.mem_filter.mp hI).2
                  rw [D.antisymm a v h1] at h2; exact Bool.false_ne_true h2
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => by
                split_ifs; exact mul_nonneg (hx_nn b) (hx_nn v); norm_num
            linarith [hL_eq, hR_ge]
          -- Pick a vertex `v` with `e(B_v → A_v) ≤ g(A_v, B_v)`.
          have hex_v : ∃ v : Fin n,
              (∑ a ∈ D.inNbrs v, ∑ b ∈ (D.inNbrs v)ᶜ, if D.adj b a = true then x b * x a else 0) ≤
              (∑ a ∈ D.inNbrs v, ∑ b ∈ (D.inNbrs v)ᶜ, if D.isGap a b = true then x a * x b else 0) := by
            by_contra hall; push Not at hall
            have hlt : ∑ v : Fin n, x v * (∑ a ∈ D.inNbrs v, ∑ b ∈ (D.inNbrs v)ᶜ,
                  if D.isGap a b = true then x a * x b else 0) <
                ∑ v : Fin n, x v * (∑ a ∈ D.inNbrs v, ∑ b ∈ (D.inNbrs v)ᶜ,
                  if D.adj b a = true then x b * x a else 0) :=
              Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
                fun v _ => mul_lt_mul_of_pos_left (hall v) (hx_pos v)
            linarith
          obtain ⟨v, hv⟩ := hex_v
          have hAv_ne : (D.inNbrs v).Nonempty := (hdeg0 v).2
          have hAv_ne_u : D.inNbrs v ≠ Finset.univ := fun heq => by
            have hv_in : v ∈ D.inNbrs v := heq ▸ Finset.mem_univ v
            have := (Finset.mem_filter.mp hv_in).2; rw [D.irrefl v] at this; exact Bool.false_ne_true this
          obtain ⟨π, hπ⟩ := hconcat (D.inNbrs v) hAv_ne hAv_ne_u
          exact ⟨π, by linarith⟩

/-! ==========================================================================
    §5.10. DATG v4 & v5 All-`n` Extensions:
           Part A — 4-Vector Deterministic Gap Complex `C^bullet` & Exact `H^1`
           Part B — Hall-Injective `rightGapMap4`, 10-Line Cohomological
                    `0.342701894` World-Record Bound & Minimal-CE `δ < 1/38`
           Part C — Gap-Graph Connectivity (`SatD = 1`), Pure/Coupled `H^1`
                    Decomposition, Disjoint 1-Arc Linear Bound, `C_4`-Loop
                    Redundancy, & `J_{U,U}^+` Commutator Law
    ========================================================================== -/

/-! ### Part A — Theorem v4-B1: 4-Vector Deterministic Gap Complex `C^bullet` -/

/-- Left gap projection `L_U^{(1)} : Mat_{a,b}(A) →ₗ[𝔽] Mat_{c,b}(G)`, `X ↦ π_G(U X)`. -/
def leftGapMap4 {n : ℕ} (D : OrientedDigraph n) (a b c : Fin n → ℕ) {𝔽 : Type*} [CommSemiring 𝔽]
    (U : BlockMat D.adj c a 𝔽) :
    BlockMat D.adj a b 𝔽 →ₗ[𝔽] BlockMat D.isGap c b 𝔽 where
  toFun X p := ∑ i : Fin n, blockMatGet U p.1.1 i * blockMatGet X i p.1.2
  map_add' X₁ X₂ := by
    funext p; rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [blockMatGet_add, Matrix.mul_add]
  map_smul' k X := by
    funext p; simp only [Pi.smul_apply, blockMatGet_smul, Matrix.mul_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- Right gap projection `R_V^{(1)} : Mat_{a,b}(A) →ₗ[𝔽] Mat_{a,d}(G)`, `X ↦ π_G(X V)`. -/
def rightGapMap4 {n : ℕ} (D : OrientedDigraph n) (a b d : Fin n → ℕ) {𝔽 : Type*} [CommSemiring 𝔽]
    (V : BlockMat D.adj b d 𝔽) :
    BlockMat D.adj a b 𝔽 →ₗ[𝔽] BlockMat D.isGap a d 𝔽 where
  toFun X p := ∑ j : Fin n, blockMatGet X p.1.1 j * blockMatGet V j p.1.2
  map_add' X₁ X₂ := by
    funext p; rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [blockMatGet_add, Matrix.add_mul]
  map_smul' k X := by
    funext p; simp only [Pi.smul_apply, blockMatGet_smul, Matrix.smul_mul, Finset.smul_sum,
      RingHom.id_apply]

/-- Left reverse-arc projection `L̃_U^{(1)} : Mat_{a,d}(G) →ₗ[𝔽] Mat_{c,d}(A^T)`,
    `Z₂ ↦ π_{A^T}(U Z₂)`. -/
def leftAdjMap4 {n : ℕ} (D : OrientedDigraph n) (a c d : Fin n → ℕ) {𝔽 : Type*} [CommSemiring 𝔽]
    (U : BlockMat D.adj c a 𝔽) :
    BlockMat D.isGap a d 𝔽 →ₗ[𝔽] BlockMat (fun x y => D.adj y x) c d 𝔽 where
  toFun Z p := ∑ i : Fin n, blockMatGet U p.1.1 i * blockMatGet Z i p.1.2
  map_add' Z₁ Z₂ := by
    funext p; rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [blockMatGet_add, Matrix.mul_add]
  map_smul' k Z := by
    funext p; simp only [Pi.smul_apply, blockMatGet_smul, Matrix.mul_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- Right reverse-arc projection `R̃_V^{(1)} : Mat_{c,b}(G) →ₗ[𝔽] Mat_{c,d}(A^T)`,
    `Z₁ ↦ π_{A^T}(Z₁ V)`. -/
def rightAdjMap4 {n : ℕ} (D : OrientedDigraph n) (b c d : Fin n → ℕ) {𝔽 : Type*} [CommSemiring 𝔽]
    (V : BlockMat D.adj b d 𝔽) :
    BlockMat D.isGap c b 𝔽 →ₗ[𝔽] BlockMat (fun x y => D.adj y x) c d 𝔽 where
  toFun Z p := ∑ j : Fin n, blockMatGet Z p.1.1 j * blockMatGet V j p.1.2
  map_add' Z₁ Z₂ := by
    funext p; rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [blockMatGet_add, Matrix.add_mul]
  map_smul' k Z := by
    funext p; simp only [Pi.smul_apply, blockMatGet_smul, Matrix.smul_mul, Finset.smul_sum,
      RingHom.id_apply]

/-- 4-vector stacked gap map `K₁ = (L_U^{(1)}, R_V^{(1)}) : Mat_{a,b}(A) →ₗ[𝔽]
    Mat_{c,b}(G) × Mat_{a,d}(G)`. Note `K₂` is `stackedGapMap4 D d c b a V U`. -/
def stackedGapMap4 {n : ℕ} (D : OrientedDigraph n) (a b c d : Fin n → ℕ) {𝔽 : Type*}
    [CommSemiring 𝔽] (U : BlockMat D.adj c a 𝔽) (V : BlockMat D.adj b d 𝔽) :
    BlockMat D.adj a b 𝔽 →ₗ[𝔽] BlockMat D.isGap c b 𝔽 × BlockMat D.isGap a d 𝔽 :=
  (leftGapMap4 D a b c U).prod (rightGapMap4 D a b d V)

/-- Coboundary `d₀ : Mat_{a,b}(A) →ₗ[𝔽] Mat_{c,b}(G) × Mat_{a,d}(G)`, `X ↦ (L_U X, -R_V X)`. -/
def gapComplexD0 {n : ℕ} (D : OrientedDigraph n) (a b c d : Fin n → ℕ) {𝔽 : Type*} [CommRing 𝔽]
    (U : BlockMat D.adj c a 𝔽) (V : BlockMat D.adj b d 𝔽) :
    BlockMat D.adj a b 𝔽 →ₗ[𝔽] BlockMat D.isGap c b 𝔽 × BlockMat D.isGap a d 𝔽 :=
  (leftGapMap4 D a b c U).prod (-rightGapMap4 D a b d V)

/-- Coboundary `d₁ : Mat_{c,b}(G) × Mat_{a,d}(G) →ₗ[𝔽] Mat_{c,d}(A^T)`,
    `(Z₁, Z₂) ↦ R̃_V Z₁ + L̃_U Z₂`. -/
def gapComplexD1 {n : ℕ} (D : OrientedDigraph n) (a b c d : Fin n → ℕ) {𝔽 : Type*} [CommRing 𝔽]
    (U : BlockMat D.adj c a 𝔽) (V : BlockMat D.adj b d 𝔽) :
    BlockMat D.isGap c b 𝔽 × BlockMat D.isGap a d 𝔽 →ₗ[𝔽]
      BlockMat (fun x y => D.adj y x) c d 𝔽 :=
  (rightAdjMap4 D b c d V).coprod (leftAdjMap4 D a c d U)

/-- First cohomology `H¹(C^bullet) = ker(d₁) / im(d₀)` of the 4-vector Gap Complex. -/
abbrev gapComplexH1 {n : ℕ} (D : OrientedDigraph n) (a b c d : Fin n → ℕ) {𝔽 : Type*} [CommRing 𝔽]
    (U : BlockMat D.adj c a 𝔽) (V : BlockMat D.adj b d 𝔽) :=
  LinearMap.ker (gapComplexD1 D a b c d U V) ⧸
    (LinearMap.range (gapComplexD0 D a b c d U V)).comap
      (LinearMap.ker (gapComplexD1 D a b c d U V)).subtype

/-- **4-Vector `C_3`-Free Double Factorization:**
    `R̃_V ∘ L_U = L̃_U ∘ R_V` deterministically for all `a, b, c, d, U, V`. -/
theorem sandwich_double_factorization4 {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle) (a b c d : Fin n → ℕ) {𝔽 : Type*} [CommSemiring 𝔽]
    (U : BlockMat D.adj c a 𝔽) (V : BlockMat D.adj b d 𝔽) :
    (rightAdjMap4 D b c d V).comp (leftGapMap4 D a b c U) =
      (leftAdjMap4 D a c d U).comp (rightGapMap4 D a b d V) := by
  refine LinearMap.ext fun X => funext fun p => ?_
  rcases p with ⟨⟨r, s⟩, hsr⟩
  change (∑ j : Fin n, blockMatGet (leftGapMap4 D a b c U X) r j * blockMatGet V j s) =
    (∑ i : Fin n, blockMatGet U r i * blockMatGet (rightGapMap4 D a b d V X) i s)
  have hL : ∑ j : Fin n, blockMatGet (leftGapMap4 D a b c U X) r j * blockMatGet V j s =
      ∑ j : Fin n, ∑ i : Fin n, blockMatGet U r i * blockMatGet X i j * blockMatGet V j s := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hgap : D.isGap r j = true
    · have hg : blockMatGet (leftGapMap4 D a b c U X) r j =
          ∑ i : Fin n, blockMatGet U r i * blockMatGet X i j := by
        simp only [blockMatGet, hgap, ↓reduceDIte]; rfl
      rw [hg, Matrix.sum_mul]
    · rw [blockMatGet_eq_zero _ (Bool.eq_false_iff.mpr hgap), Matrix.zero_mul]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hri : D.adj r i = true
      · by_cases hij : D.adj i j = true
        · by_cases hjs : D.adj j s = true
          · exfalso; apply hgap
            rw [D.isGap_eq_true_iff]
            refine ⟨?_, ?_, ?_⟩
            · intro hrj; subst hrj; rw [D.antisymm r i hri] at hij; exact Bool.false_ne_true hij
            · cases h : D.adj r j
              · rfl
              · exact absurd ⟨r, j, s, h, hjs, hsr⟩ hfree
            · cases h : D.adj j r
              · rfl
              · exact absurd ⟨r, i, j, hri, hij, h⟩ hfree
          · rw [blockMatGet_eq_zero V (Bool.eq_false_iff.mpr hjs), Matrix.mul_zero]
        · rw [blockMatGet_eq_zero X (Bool.eq_false_iff.mpr hij), Matrix.mul_zero, Matrix.zero_mul]
      · rw [blockMatGet_eq_zero U (Bool.eq_false_iff.mpr hri), Matrix.zero_mul, Matrix.zero_mul]
  have hR : ∑ i : Fin n, blockMatGet U r i * blockMatGet (rightGapMap4 D a b d V X) i s =
      ∑ i : Fin n, ∑ j : Fin n, blockMatGet U r i * blockMatGet X i j * blockMatGet V j s := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : blockMatGet U r i * (∑ j : Fin n, blockMatGet X i j * blockMatGet V j s) =
        ∑ j : Fin n, blockMatGet U r i * blockMatGet X i j * blockMatGet V j s := by
      rw [Matrix.mul_sum]; exact Finset.sum_congr rfl fun j _ => (Matrix.mul_assoc _ _ _).symm
    by_cases hgap : D.isGap i s = true
    · have hg : blockMatGet (rightGapMap4 D a b d V X) i s =
          ∑ j : Fin n, blockMatGet X i j * blockMatGet V j s := by
        simp only [blockMatGet, hgap, ↓reduceDIte]; rfl
      rw [hg, hmul]
    · rw [blockMatGet_eq_zero _ (Bool.eq_false_iff.mpr hgap), Matrix.mul_zero]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hri : D.adj r i = true
      · by_cases hij : D.adj i j = true
        · by_cases hjs : D.adj j s = true
          · exfalso; apply hgap
            rw [D.isGap_eq_true_iff]
            refine ⟨?_, ?_, ?_⟩
            · intro his; subst his; rw [D.antisymm i j hij] at hjs; exact Bool.false_ne_true hjs
            · cases h : D.adj i s
              · rfl
              · exact absurd ⟨r, i, s, hri, h, hsr⟩ hfree
            · cases h : D.adj s i
              · rfl
              · exact absurd ⟨i, j, s, hij, hjs, h⟩ hfree
          · rw [blockMatGet_eq_zero V (Bool.eq_false_iff.mpr hjs), Matrix.mul_zero]
        · rw [blockMatGet_eq_zero X (Bool.eq_false_iff.mpr hij), Matrix.mul_zero, Matrix.zero_mul]
      · rw [blockMatGet_eq_zero U (Bool.eq_false_iff.mpr hri), Matrix.zero_mul, Matrix.zero_mul]
  rw [hL, hR, Finset.sum_comm]

/-- **`gapComplex_d1_comp_d0` (Theorem v4-B1(1)):** `d₁ ∘ d₀ = 0` on every `C_3`-free digraph. -/
theorem gapComplex_d1_comp_d0 {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle) (a b c d : Fin n → ℕ) {𝔽 : Type*} [CommRing 𝔽]
    (U : BlockMat D.adj c a 𝔽) (V : BlockMat D.adj b d 𝔽) :
    (gapComplexD1 D a b c d U V).comp (gapComplexD0 D a b c d U V) = 0 := by
  refine LinearMap.ext fun X => ?_
  have hfac := LinearMap.congr_fun (sandwich_double_factorization4 D hfree a b c d U V) X
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hfac ⊢
  change rightAdjMap4 D b c d V (leftGapMap4 D a b c U X) +
      leftAdjMap4 D a c d U (-rightGapMap4 D a b d V X) = 0
  rw [map_neg, hfac, add_neg_cancel]

private noncomputable def gapSymmEquiv {n : ℕ} (D : OrientedDigraph n)
    (r s : Fin n → ℕ) (𝔽 : Type*) [Field 𝔽] :
    BlockMat D.isGap r s 𝔽 ≃ₗ[𝔽] Module.Dual 𝔽 (BlockMat D.isGap s r 𝔽) :=
  (blockPairEquiv D.isGap r s 𝔽).trans
    (LinearEquiv.dualMap
      { toFun := fun Z p => Z ⟨p.1, show D.isGap p.1.1 p.1.2 = true by
          have hp : D.isGap p.1.2 p.1.1 = true := p.2; rwa [D.isGap_symm] at hp⟩
        invFun := fun Z p => Z ⟨p.1, show D.isGap p.1.2 p.1.1 = true by
          have hp : D.isGap p.1.1 p.1.2 = true := p.2; rwa [D.isGap_symm] at hp⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })

private lemma gapSymmEquiv_apply {n : ℕ} (D : OrientedDigraph n) (r s : Fin n → ℕ)
    {𝔽 : Type*} [Field 𝔽] (Z : BlockMat D.isGap r s 𝔽) (W : BlockMat D.isGap s r 𝔽) :
    gapSymmEquiv D r s 𝔽 Z W =
      ∑ i : Fin n, ∑ j : Fin n, (blockMatGet Z i j * blockMatGet W j i).trace := by
  change ∑ q : { e : Fin n × Fin n // D.isGap e.1 e.2 = true },
      (Z q * W ⟨(q.1.2, q.1.1), by rw [D.isGap_symm]; exact q.2⟩).trace = _
  trans ∑ q : { e : Fin n × Fin n // D.isGap e.1 e.2 = true },
      (blockMatGet Z q.1.1 q.1.2 * blockMatGet W q.1.2 q.1.1).trace
  · refine Finset.sum_congr rfl fun q _ => ?_
    have hq1 : D.isGap q.1.1 q.1.2 = true := q.2
    have hq2 : D.isGap q.1.2 q.1.1 = true := by rw [D.isGap_symm]; exact q.2
    simp only [blockMatGet, hq1, hq2, ↓reduceDIte]
  rw [sum_subtype_prod_eq D.isGap fun i j => (blockMatGet Z i j * blockMatGet W j i).trace]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : D.isGap i j = true
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, blockMatGet_eq_zero Z (Bool.eq_false_iff.mpr h),
      Matrix.zero_mul, Matrix.trace_zero]

private lemma adjTrace_rightAdjMap4 {n : ℕ} (D : OrientedDigraph n) (b c d : Fin n → ℕ)
    {𝔽 : Type*} [Field 𝔽] (V : BlockMat D.adj b d 𝔽)
    (Z₁ : BlockMat D.isGap c b 𝔽) (W : BlockMat D.adj d c 𝔽) :
    blockPairEquiv (fun x y => D.adj y x) c d 𝔽 (rightAdjMap4 D b c d V Z₁) W =
      gapSymmEquiv D c b 𝔽 Z₁ (leftGapMap4 D d c b V W) := by
  rw [gapSymmEquiv_apply]
  have hL : blockPairEquiv (fun x y => D.adj y x) c d 𝔽 (rightAdjMap4 D b c d V Z₁) W =
      ∑ r : Fin n, ∑ s : Fin n, ∑ j : Fin n,
        (blockMatGet Z₁ r j * blockMatGet V j s * blockMatGet W s r).trace := by
    change ∑ p : { e : Fin n × Fin n // D.adj e.2 e.1 = true },
        ((rightAdjMap4 D b c d V Z₁ p) * W ⟨(p.1.2, p.1.1), p.2⟩).trace = _
    trans ∑ p : { e : Fin n × Fin n // (fun r s => D.adj s r) e.1 e.2 = true },
        ((∑ j : Fin n, blockMatGet Z₁ p.1.1 j * blockMatGet V j p.1.2) *
          blockMatGet W p.1.2 p.1.1).trace
    · exact Finset.sum_congr rfl fun p _ => by
        have hp : D.adj p.1.2 p.1.1 = true := p.2
        simp only [blockMatGet, hp, ↓reduceDIte]; rfl
    rw [sum_subtype_prod_eq (fun r s => D.adj s r)
      (fun r s => ((∑ j : Fin n, blockMatGet Z₁ r j * blockMatGet V j s) *
        blockMatGet W s r).trace)]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases h : D.adj s r = true
    · rw [ite_eq_left h, Matrix.sum_mul, Matrix.trace_sum]
    · rw [ite_eq_right h, blockMatGet_eq_zero W (Bool.eq_false_iff.mpr h)]
      simp only [Matrix.mul_zero, Matrix.trace_zero, Finset.sum_const_zero]
  have hR : ∑ r : Fin n, ∑ j : Fin n,
        (blockMatGet Z₁ r j * blockMatGet (leftGapMap4 D d c b V W) j r).trace =
      ∑ r : Fin n, ∑ j : Fin n, ∑ s : Fin n,
        (blockMatGet Z₁ r j * blockMatGet V j s * blockMatGet W s r).trace := by
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : D.isGap r j = true
    · have hjr : D.isGap j r = true := by rw [D.isGap_symm]; exact h
      have hg : blockMatGet (leftGapMap4 D d c b V W) j r =
          ∑ s : Fin n, blockMatGet V j s * blockMatGet W s r := by
        simp only [blockMatGet, hjr, ↓reduceDIte]; rfl
      rw [hg, Matrix.mul_sum, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.mul_assoc]
    · rw [blockMatGet_eq_zero Z₁ (Bool.eq_false_iff.mpr h)]
      simp only [Matrix.zero_mul, Matrix.trace_zero, Finset.sum_const_zero]
  rw [hL, hR]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma adjTrace_leftAdjMap4 {n : ℕ} (D : OrientedDigraph n) (a c d : Fin n → ℕ)
    {𝔽 : Type*} [Field 𝔽] (U : BlockMat D.adj c a 𝔽)
    (Z₂ : BlockMat D.isGap a d 𝔽) (W : BlockMat D.adj d c 𝔽) :
    blockPairEquiv (fun x y => D.adj y x) c d 𝔽 (leftAdjMap4 D a c d U Z₂) W =
      gapSymmEquiv D a d 𝔽 Z₂ (rightGapMap4 D d c a U W) := by
  rw [gapSymmEquiv_apply]
  have hL : blockPairEquiv (fun x y => D.adj y x) c d 𝔽 (leftAdjMap4 D a c d U Z₂) W =
      ∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin n,
        (blockMatGet U r i * blockMatGet Z₂ i s * blockMatGet W s r).trace := by
    change ∑ p : { e : Fin n × Fin n // D.adj e.2 e.1 = true },
        ((leftAdjMap4 D a c d U Z₂ p) * W ⟨(p.1.2, p.1.1), p.2⟩).trace = _
    trans ∑ p : { e : Fin n × Fin n // (fun r s => D.adj s r) e.1 e.2 = true },
        ((∑ i : Fin n, blockMatGet U p.1.1 i * blockMatGet Z₂ i p.1.2) *
          blockMatGet W p.1.2 p.1.1).trace
    · exact Finset.sum_congr rfl fun p _ => by
        have hp : D.adj p.1.2 p.1.1 = true := p.2
        simp only [blockMatGet, hp, ↓reduceDIte]; rfl
    rw [sum_subtype_prod_eq (fun r s => D.adj s r)
      (fun r s => ((∑ i : Fin n, blockMatGet U r i * blockMatGet Z₂ i s) *
        blockMatGet W s r).trace)]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases h : D.adj s r = true
    · rw [ite_eq_left h, Matrix.sum_mul, Matrix.trace_sum]
    · rw [ite_eq_right h, blockMatGet_eq_zero W (Bool.eq_false_iff.mpr h)]
      simp only [Matrix.mul_zero, Matrix.trace_zero, Finset.sum_const_zero]
  have hR : ∑ i : Fin n, ∑ s : Fin n,
        (blockMatGet Z₂ i s * blockMatGet (rightGapMap4 D d c a U W) s i).trace =
      ∑ i : Fin n, ∑ s : Fin n, ∑ r : Fin n,
        (blockMatGet Z₂ i s * blockMatGet W s r * blockMatGet U r i).trace := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases h : D.isGap i s = true
    · have hsi : D.isGap s i = true := by rw [D.isGap_symm]; exact h
      have hg : blockMatGet (rightGapMap4 D d c a U W) s i =
          ∑ r : Fin n, blockMatGet W s r * blockMatGet U r i := by
        simp only [blockMatGet, hsi, ↓reduceDIte]; rfl
      rw [hg, Matrix.mul_sum, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.mul_assoc]
    · rw [blockMatGet_eq_zero Z₂ (Bool.eq_false_iff.mpr h)]
      simp only [Matrix.zero_mul, Matrix.trace_zero, Finset.sum_const_zero]
  rw [hL, hR]
  calc ∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin n,
          (blockMatGet U r i * blockMatGet Z₂ i s * blockMatGet W s r).trace
      = ∑ r : Fin n, ∑ i : Fin n, ∑ s : Fin n,
          (blockMatGet Z₂ i s * blockMatGet W s r * blockMatGet U r i).trace :=
          Finset.sum_congr rfl fun r _ => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
            rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
    _ = ∑ i : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          (blockMatGet Z₂ i s * blockMatGet W s r * blockMatGet U r i).trace := Finset.sum_comm
    _ = ∑ i : Fin n, ∑ s : Fin n, ∑ r : Fin n,
          (blockMatGet Z₂ i s * blockMatGet W s r * blockMatGet U r i).trace :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Exact Frobenius transpose rank identity: `rk(R̃_V^{(1)}) = rk(L_V^{(2)})`. -/
theorem finrank_range_rightAdjMap4_eq_leftGapMap4 {n : ℕ} (D : OrientedDigraph n)
    (b c d : Fin n → ℕ) {𝔽 : Type*} [Field 𝔽] (V : BlockMat D.adj b d 𝔽) :
    Module.finrank 𝔽 (LinearMap.range (rightAdjMap4 D b c d V)) =
      Module.finrank 𝔽 (LinearMap.range (leftGapMap4 D d c b V)) := by
  let eG := gapSymmEquiv D c b 𝔽
  let eA := blockPairEquiv (fun x y => D.adj y x) c d 𝔽
  have hcomm : eA.toLinearMap.comp (rightAdjMap4 D b c d V) =
      (leftGapMap4 D d c b V).dualMap.comp eG.toLinearMap :=
    LinearMap.ext fun Z₁ => LinearMap.ext fun W => adjTrace_rightAdjMap4 D b c d V Z₁ W
  have h1 : Module.finrank 𝔽 (LinearMap.range (rightAdjMap4 D b c d V)) =
      Module.finrank 𝔽 (LinearMap.range (eA.toLinearMap.comp (rightAdjMap4 D b c d V))) := by
    rw [LinearMap.range_comp]; exact (LinearEquiv.finrank_map_eq eA _).symm
  have h2 : Module.finrank 𝔽 (LinearMap.range ((leftGapMap4 D d c b V).dualMap.comp eG.toLinearMap)) =
      Module.finrank 𝔽 (LinearMap.range (leftGapMap4 D d c b V).dualMap) := by
    rw [LinearMap.range_comp, eG.range, Submodule.map_top]
  rw [h1, hcomm, h2, LinearMap.finrank_range_dualMap_eq_finrank_range]

/-- Exact Frobenius transpose rank identity: `rk(L̃_U^{(1)}) = rk(R_U^{(2)})`. -/
theorem finrank_range_leftAdjMap4_eq_rightGapMap4 {n : ℕ} (D : OrientedDigraph n)
    (a c d : Fin n → ℕ) {𝔽 : Type*} [Field 𝔽] (U : BlockMat D.adj c a 𝔽) :
    Module.finrank 𝔽 (LinearMap.range (leftAdjMap4 D a c d U)) =
      Module.finrank 𝔽 (LinearMap.range (rightGapMap4 D d c a U)) := by
  let eG := gapSymmEquiv D a d 𝔽
  let eA := blockPairEquiv (fun x y => D.adj y x) c d 𝔽
  have hcomm : eA.toLinearMap.comp (leftAdjMap4 D a c d U) =
      (rightGapMap4 D d c a U).dualMap.comp eG.toLinearMap :=
    LinearMap.ext fun Z₂ => LinearMap.ext fun W => adjTrace_leftAdjMap4 D a c d U Z₂ W
  have h1 : Module.finrank 𝔽 (LinearMap.range (leftAdjMap4 D a c d U)) =
      Module.finrank 𝔽 (LinearMap.range (eA.toLinearMap.comp (leftAdjMap4 D a c d U))) := by
    rw [LinearMap.range_comp]; exact (LinearEquiv.finrank_map_eq eA _).symm
  have h2 : Module.finrank 𝔽 (LinearMap.range ((rightGapMap4 D d c a U).dualMap.comp eG.toLinearMap)) =
      Module.finrank 𝔽 (LinearMap.range (rightGapMap4 D d c a U).dualMap) := by
    rw [LinearMap.range_comp, eG.range, Submodule.map_top]
  rw [h1, hcomm, h2, LinearMap.finrank_range_dualMap_eq_finrank_range]

/-- **`gapComplex_finrank_range_d1_eq_K2` (Theorem v4-B1(1)):**
    Exact Frobenius duality `finrank (range d₁) = finrank (range K₂)` over every field `𝔽`. -/
theorem gapComplex_finrank_range_d1_eq_K2 {n : ℕ} (D : OrientedDigraph n)
    (a b c d : Fin n → ℕ) {𝔽 : Type*} [Field 𝔽]
    (U : BlockMat D.adj c a 𝔽) (V : BlockMat D.adj b d 𝔽) :
    Module.finrank 𝔽 (LinearMap.range (gapComplexD1 D a b c d U V)) =
      Module.finrank 𝔽 (LinearMap.range (stackedGapMap4 D d c b a V U)) := by
  let e1 := gapSymmEquiv D c b 𝔽
  let e2 := gapSymmEquiv D a d 𝔽
  let eProd : (BlockMat D.isGap c b 𝔽 × BlockMat D.isGap a d 𝔽) ≃ₗ[𝔽]
      Module.Dual 𝔽 (BlockMat D.isGap b c 𝔽 × BlockMat D.isGap d a 𝔽) :=
    (e1.prodCongr e2).trans
      { toFun := fun φ => φ.1.coprod φ.2
        invFun := fun ψ => (ψ.comp (LinearMap.inl 𝔽 _ _), ψ.comp (LinearMap.inr 𝔽 _ _))
        left_inv := fun ⟨φ₁, φ₂⟩ => Prod.ext
          (LinearMap.ext fun x => by simp)
          (LinearMap.ext fun y => by simp)
        right_inv := fun ψ => LinearMap.ext fun ⟨x, y⟩ => by
          change ψ (x, 0) + ψ (0, y) = ψ (x, y)
          rw [← map_add]; congr 1; exact Prod.ext (add_zero x) (zero_add y)
        map_add' := fun φ ψ => LinearMap.ext fun ⟨x, y⟩ => by
          change (φ.1 x + ψ.1 x) + (φ.2 y + ψ.2 y) = (φ.1 x + φ.2 y) + (ψ.1 x + ψ.2 y)
          ring
        map_smul' := fun k φ => LinearMap.ext fun ⟨x, y⟩ => by
          change (k * φ.1 x) + (k * φ.2 y) = k * (φ.1 x + φ.2 y)
          ring }
  let eA := blockPairEquiv (fun x y => D.adj y x) c d 𝔽
  have hcomm : eA.toLinearMap.comp (gapComplexD1 D a b c d U V) =
      (stackedGapMap4 D d c b a V U).dualMap.comp eProd.toLinearMap :=
    LinearMap.ext fun ⟨Z₁, Z₂⟩ => LinearMap.ext fun W => by
      change blockPairEquiv (fun x y => D.adj y x) c d 𝔽
          (rightAdjMap4 D b c d V Z₁ + leftAdjMap4 D a c d U Z₂) W =
        e1 Z₁ (leftGapMap4 D d c b V W) + e2 Z₂ (rightGapMap4 D d c a U W)
      rw [map_add, LinearMap.add_apply,
        adjTrace_rightAdjMap4 D b c d V Z₁ W,
        adjTrace_leftAdjMap4 D a c d U Z₂ W]
  have h1 : Module.finrank 𝔽 (LinearMap.range (gapComplexD1 D a b c d U V)) =
      Module.finrank 𝔽 (LinearMap.range (eA.toLinearMap.comp (gapComplexD1 D a b c d U V))) := by
    rw [LinearMap.range_comp]; exact (LinearEquiv.finrank_map_eq eA _).symm
  have h2 : Module.finrank 𝔽
        (LinearMap.range ((stackedGapMap4 D d c b a V U).dualMap.comp eProd.toLinearMap)) =
      Module.finrank 𝔽 (LinearMap.range (stackedGapMap4 D d c b a V U).dualMap) := by
    rw [LinearMap.range_comp, eProd.range, Submodule.map_top]
  rw [h1, hcomm, h2, LinearMap.finrank_range_dualMap_eq_finrank_range]

private lemma gapComplex_finrank_range_d0_eq_K1 {n : ℕ} (D : OrientedDigraph n)
    (a b c d : Fin n → ℕ) {𝔽 : Type*} [Field 𝔽]
    (U : BlockMat D.adj c a 𝔽) (V : BlockMat D.adj b d 𝔽) :
    Module.finrank 𝔽 (LinearMap.range (gapComplexD0 D a b c d U V)) =
      Module.finrank 𝔽 (LinearMap.range (stackedGapMap4 D a b c d U V)) := by
  let σ : (BlockMat D.isGap c b 𝔽 × BlockMat D.isGap a d 𝔽) ≃ₗ[𝔽]
      (BlockMat D.isGap c b 𝔽 × BlockMat D.isGap a d 𝔽) :=
    (LinearEquiv.refl 𝔽 _).prodCongr (LinearEquiv.neg 𝔽)
  have hcomp : gapComplexD0 D a b c d U V =
      σ.toLinearMap.comp (stackedGapMap4 D a b c d U V) :=
    LinearMap.ext fun _ => rfl
  rw [hcomp, LinearMap.range_comp]
  exact LinearEquiv.finrank_map_eq σ _

private lemma gapCount_weighted_symm {n : ℕ} (D : OrientedDigraph n) (b c : Fin n → ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then c i * b j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then b i * c j else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [D.isGap_symm j i, mul_comm]

/-- **`four_vector_gap_complex_exact_cohomology` (Theorem v4-B1(2)):**
    Exact homological half-codomain identity (zero Sylvester, zero genericity, zero `V = U`):
    - `dim H¹ = finrank (ker d₁) - finrank (range d₀)`,
    - `rk(K₁) + rk(K₂) + dim H¹ = g(a, d) + g(b, c)`,
    - `ker(K₁) + ker(K₂) + g(a, d) + g(b, c) = m(a, b) + m(d, c) + dim H¹`. -/
theorem four_vector_gap_complex_exact_cohomology {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle) (a b c d : Fin n → ℕ) {𝔽 : Type*} [Field 𝔽]
    (U : BlockMat D.adj c a 𝔽) (V : BlockMat D.adj b d 𝔽) :
    let mAB : ℕ := ∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then a i * b j else 0
    let mDC : ℕ := ∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then d i * c j else 0
    let gAD : ℕ := ∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then a i * d j else 0
    let gBC : ℕ := ∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then b i * c j else 0
    let K1 := stackedGapMap4 D a b c d U V
    let K2 := stackedGapMap4 D d c b a V U
    let dimH1 : ℕ := Module.finrank 𝔽 (gapComplexH1 D a b c d U V)
    dimH1 = Module.finrank 𝔽 (LinearMap.ker (gapComplexD1 D a b c d U V)) -
              Module.finrank 𝔽 (LinearMap.range (gapComplexD0 D a b c d U V)) ∧
    Module.finrank 𝔽 (LinearMap.range K1) + Module.finrank 𝔽 (LinearMap.range K2) + dimH1 =
      gAD + gBC ∧
    Module.finrank 𝔽 (LinearMap.ker K1) + Module.finrank 𝔽 (LinearMap.ker K2) + gAD + gBC =
      mAB + mDC + dimH1 := by
  intro mAB mDC gAD gBC K1 K2 dimH1
  let d0 := gapComplexD0 D a b c d U V
  let d1 := gapComplexD1 D a b c d U V
  have hsub : LinearMap.range d0 ≤ LinearMap.ker d1 := by
    rintro _ ⟨X, rfl⟩
    change (d1.comp d0) X = 0
    rw [gapComplex_d1_comp_d0 D hfree a b c d U V]; rfl
  have hmap_eq : ((LinearMap.range d0).comap (LinearMap.ker d1).subtype).map
      (LinearMap.ker d1).subtype = LinearMap.range d0 := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.mpr hsub
  have hcomap_dim : Module.finrank 𝔽 ((LinearMap.range d0).comap (LinearMap.ker d1).subtype) =
      Module.finrank 𝔽 (LinearMap.range d0) := by
    rw [← Submodule.finrank_map_subtype_eq (LinearMap.ker d1)
      ((LinearMap.range d0).comap (LinearMap.ker d1).subtype), hmap_eq]
  have hquot : dimH1 + Module.finrank 𝔽 (LinearMap.range d0) =
      Module.finrank 𝔽 (LinearMap.ker d1) := by
    have h := Submodule.finrank_quotient_add_finrank
      ((LinearMap.range d0).comap (LinearMap.ker d1).subtype)
    rwa [hcomap_dim] at h
  have hrn_d1 := LinearMap.finrank_range_add_finrank_ker d1
  have hrn_K1 := LinearMap.finrank_range_add_finrank_ker K1
  have hrn_K2 := LinearMap.finrank_range_add_finrank_ker K2
  have hdom_d1 : Module.finrank 𝔽 (BlockMat D.isGap c b 𝔽 × BlockMat D.isGap a d 𝔽) = gBC + gAD := by
    rw [Module.finrank_prod, finrank_BlockMat, finrank_BlockMat, gapCount_weighted_symm D b c]
  have hdom_K1 : Module.finrank 𝔽 (BlockMat D.adj a b 𝔽) = mAB := finrank_BlockMat D.adj a b 𝔽
  have hdom_K2 : Module.finrank 𝔽 (BlockMat D.adj d c 𝔽) = mDC := finrank_BlockMat D.adj d c 𝔽
  have hr0 : Module.finrank 𝔽 (LinearMap.range d0) = Module.finrank 𝔽 (LinearMap.range K1) :=
    gapComplex_finrank_range_d0_eq_K1 D a b c d U V
  have hr1 : Module.finrank 𝔽 (LinearMap.range d1) = Module.finrank 𝔽 (LinearMap.range K2) :=
    gapComplex_finrank_range_d1_eq_K2 D a b c d U V
  rw [hdom_d1] at hrn_d1
  rw [hdom_K1] at hrn_K1
  rw [hdom_K2] at hrn_K2
  have h1 : Module.finrank 𝔽 (LinearMap.range K1) + Module.finrank 𝔽 (LinearMap.range K2) + dimH1 =
      gAD + gBC := by
    calc Module.finrank 𝔽 (LinearMap.range K1) + Module.finrank 𝔽 (LinearMap.range K2) + dimH1
        = Module.finrank 𝔽 (LinearMap.range d1) + (dimH1 + Module.finrank 𝔽 (LinearMap.range d0)) := by
            rw [hr0, hr1]; ring
      _ = Module.finrank 𝔽 (LinearMap.range d1) + Module.finrank 𝔽 (LinearMap.ker d1) := by
            rw [hquot]
      _ = gAD + gBC := by rw [hrn_d1, add_comm]
  have h2 : Module.finrank 𝔽 (LinearMap.ker K1) + Module.finrank 𝔽 (LinearMap.ker K2) + gAD + gBC =
      mAB + mDC + dimH1 := by
    calc Module.finrank 𝔽 (LinearMap.ker K1) + Module.finrank 𝔽 (LinearMap.ker K2) + gAD + gBC
        = Module.finrank 𝔽 (LinearMap.ker K1) + Module.finrank 𝔽 (LinearMap.ker K2) + (gAD + gBC) := by
            ring
      _ = Module.finrank 𝔽 (LinearMap.ker K1) + Module.finrank 𝔽 (LinearMap.ker K2) +
            (Module.finrank 𝔽 (LinearMap.range K1) + Module.finrank 𝔽 (LinearMap.range K2) + dimH1) := by
            rw [← h1]
      _ = (Module.finrank 𝔽 (LinearMap.range K1) + Module.finrank 𝔽 (LinearMap.ker K1)) +
            (Module.finrank 𝔽 (LinearMap.range K2) + Module.finrank 𝔽 (LinearMap.ker K2)) + dimH1 := by
            ring
      _ = mAB + mDC + dimH1 := by rw [hrn_K1, hrn_K2]
  exact ⟨Nat.eq_sub_of_add_eq hquot, h1, h2⟩

/-! ### Part B — Theorem v5-B1: Hall-Injective `rightGapMap4`, `0.342701894` & `δ < 1/38` -/

/-- **Hall-Injective Block Matrix Existence:**
    If `(b, d)` satisfies the block Hall expansion condition on every row `i`,
    there exists a single deterministic matrix `V : BlockMat D.adj b d ℚ` such that
    `rightGapMap4 D a b d V` is injective (`ker = ⊥`) for EVERY `a : Fin n → ℕ`. -/
theorem exists_injective_rightGapMap4_of_hall {n : ℕ} (D : OrientedDigraph n)
    (b d : Fin n → ℕ)
    (hHall : ∀ (i : Fin n) (S : Finset (Fin n)), S ⊆ D.outNbrs i →
      ∑ j ∈ S, b j ≤
        ∑ w ∈ (D.gapNbrs i).filter (fun w => ∃ j ∈ S, D.adj j w = true), d w) :
    ∃ V : BlockMat D.adj b d ℚ,
      ∀ (a : Fin n → ℕ), LinearMap.ker (rightGapMap4 D a b d V) = ⊥ := by
  classical
  let L (i : Fin n) := Σ j : { j : Fin n // D.adj i j = true }, Fin (b j.1)
  let R (i : Fin n) := Σ w : { w : Fin n // D.isGap i w = true }, Fin (d w.1)
  let t (i : Fin n) (p : L i) : Finset (R i) :=
    Finset.univ.filter fun q => D.adj p.1.1 q.1.1 = true
  have hmatch : ∀ i : Fin n, ∃ φ : L i → R i,
      Function.Injective φ ∧ ∀ p : L i, D.adj p.1.1 (φ p).1.1 = true := fun i => by
    have hcond : ∀ T : Finset (L i), T.card ≤ (T.biUnion (t i)).card := fun T => by
      let S : Finset (Fin n) := T.image fun p => p.1.1
      have hS_sub : S ⊆ D.outNbrs i := fun j hj => by
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.2⟩
      have hT_le : T.card ≤ ∑ j ∈ S, b j := by
        let big := S.sigma fun j => (Finset.univ : Finset (Fin (b j)))
        have hsub_big : T.image (fun p => (⟨p.1.1, p.2⟩ : Σ j : Fin n, Fin (b j))) ⊆ big := by
          intro x hx
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_univ _⟩
        have hinj : Function.Injective (fun p : L i => (⟨p.1.1, p.2⟩ : Σ j : Fin n, Fin (b j))) := by
          rintro ⟨⟨j₁, h₁⟩, α₁⟩ ⟨⟨j₂, h₂⟩, α₂⟩ heq
          have hj : j₁ = j₂ := congrArg Sigma.fst heq
          subst hj
          have hα : α₁ = α₂ := eq_of_heq (Sigma.mk.inj heq).2
          subst hα; rfl
        calc T.card = (T.image fun p => (⟨p.1.1, p.2⟩ : Σ j : Fin n, Fin (b j))).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ big.card := Finset.card_le_card hsub_big
          _ = ∑ j ∈ S, b j := by simp [big, Finset.card_sigma]
      let W : Finset (Fin n) := (D.gapNbrs i).filter fun w => ∃ j ∈ S, D.adj j w = true
      have hW_le : ∑ w ∈ W, d w ≤ (T.biUnion (t i)).card := by
        let bigW := W.sigma fun w => (Finset.univ : Finset (Fin (d w)))
        have hinjW : Function.Injective (fun q : R i => (⟨q.1.1, q.2⟩ : Σ w : Fin n, Fin (d w))) := by
          rintro ⟨⟨w₁, h₁⟩, γ₁⟩ ⟨⟨w₂, h₂⟩, γ₂⟩ heq
          have hw : w₁ = w₂ := congrArg Sigma.fst heq
          subst hw
          have hγ : γ₁ = γ₂ := eq_of_heq (Sigma.mk.inj heq).2
          subst hγ; rfl
        have hsub_W : bigW ⊆ (T.biUnion (t i)).image fun q => (⟨q.1.1, q.2⟩ : Σ w : Fin n, Fin (d w)) := by
          intro ⟨w, γ⟩ hmem
          have hwW : w ∈ W := (Finset.mem_sigma.mp hmem).1
          obtain ⟨hwG, j, hjS, hjw⟩ := Finset.mem_filter.mp hwW
          obtain ⟨p, hpT, hpj⟩ := Finset.mem_image.mp hjS
          have hwg : D.isGap i w = true := (D.isGap_iff_mem_gapNbrs i w).mpr hwG
          refine Finset.mem_image.mpr ⟨⟨⟨w, hwg⟩, γ⟩, ?_, rfl⟩
          refine Finset.mem_biUnion.mpr ⟨p, hpT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          change D.adj p.1.1 w = true
          rwa [hpj]
        calc ∑ w ∈ W, d w = bigW.card := by simp [bigW, Finset.card_sigma]
          _ ≤ ((T.biUnion (t i)).image fun q => (⟨q.1.1, q.2⟩ : Σ w : Fin n, Fin (d w))).card :=
              Finset.card_le_card hsub_W
          _ = (T.biUnion (t i)).card := Finset.card_image_of_injective _ hinjW
      exact hT_le.trans ((hHall i S hS_sub).trans hW_le)
    obtain ⟨φ, hφ_inj, hφ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (t i)).mp hcond
    exact ⟨φ, hφ_inj, fun p => (Finset.mem_filter.mp (hφ_mem p)).2⟩
  choose φ hφ_inj hφ_adj using hmatch
  let E := Σ e : { e : Fin n × Fin n // D.adj e.1 e.2 = true }, Fin (b e.1.1) × Fin (d e.1.2)
  let P (i : Fin n) : Matrix (L i) (L i) (MvPolynomial E ℚ) :=
    Matrix.of fun p q =>
      if h : D.adj p.1.1 (φ i q).1.1 = true then
        MvPolynomial.X ⟨⟨(p.1.1, (φ i q).1.1), h⟩, (p.2, (φ i q).2)⟩
      else 0
  have hdet_ne : ∀ i : Fin n, (P i).det ≠ 0 := fun i => by
    let σ : E → ℚ := fun ⟨⟨(j, w), _⟩, (β, γ)⟩ =>
      if ∃ (hj : D.adj i j = true) (hw : D.isGap i w = true),
          φ i ⟨⟨j, hj⟩, β⟩ = ⟨⟨w, hw⟩, γ⟩
      then 1 else 0
    have hmap : (MvPolynomial.eval σ).mapMatrix (P i) = (1 : Matrix (L i) (L i) ℚ) := by
      ext p q
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, P, Matrix.of_apply, Matrix.one_apply]
      by_cases hpq : p = q
      · subst hpq
        have hadj : D.adj p.1.1 (φ i p).1.1 = true := hφ_adj i p
        rw [dite_eq_left hadj, MvPolynomial.eval_X, ite_eq_left rfl]
        change (if ∃ (hj : D.adj i p.1.1 = true) (hw : D.isGap i (φ i p).1.1 = true),
            φ i ⟨⟨p.1.1, hj⟩, p.2⟩ = ⟨⟨(φ i p).1.1, hw⟩, (φ i p).2⟩ then (1 : ℚ) else 0) = 1
        exact ite_eq_left ⟨p.1.2, (φ i p).1.2, rfl⟩
      · rw [ite_eq_right hpq]
        by_cases hadj : D.adj p.1.1 (φ i q).1.1 = true
        · rw [dite_eq_left hadj, MvPolynomial.eval_X]
          refine ite_eq_right ?_
          rintro ⟨hj, hw, heq⟩
          have hp_eq : (⟨⟨p.1.1, hj⟩, p.2⟩ : L i) = p := rfl
          have hq_eq : (⟨⟨(φ i q).1.1, hw⟩, (φ i q).2⟩ : R i) = φ i q := rfl
          rw [hp_eq, hq_eq] at heq
          exact hpq (hφ_inj i heq)
        · rw [dite_eq_right hadj, map_zero]
    intro hzero
    have hev : MvPolynomial.eval σ (P i).det = 1 := by
      rw [RingHom.map_det, hmap, Matrix.det_one]
    rw [hzero, map_zero] at hev
    norm_num at hev
  let F : MvPolynomial E ℚ := ∏ i : Fin n, (P i).det
  have hF_ne : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hdet_ne i
  have hex_v : ∃ v : E → ℚ, MvPolynomial.eval v F ≠ 0 := by
    by_contra hall; push Not at hall
    exact hF_ne (MvPolynomial.funext fun v => by rw [map_zero]; exact hall v)
  obtain ⟨v, hv⟩ := hex_v
  have hv_i : ∀ i : Fin n, ((MvPolynomial.eval v).mapMatrix (P i)).det ≠ 0 := fun i => by
    rw [← RingHom.map_det]
    intro h0
    apply hv
    rw [show F = ∏ k : Fin n, (P k).det from rfl, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  let V : BlockMat D.adj b d ℚ := fun e => Matrix.of fun β γ => v ⟨e, (β, γ)⟩
  refine ⟨V, fun a => LinearMap.ker_eq_bot'.mpr fun X hX => ?_⟩
  funext ⟨⟨i, j₀⟩, hij₀⟩
  apply Matrix.ext; intro α β₀
  let x : L i → ℚ := fun p => X ⟨(i, p.1.1), p.1.2⟩ α p.2
  let M : Matrix (L i) (L i) ℚ := (MvPolynomial.eval v).mapMatrix (P i)
  have hvec : Matrix.vecMul x M = 0 := by
    funext q
    have h0 := congrFun (congrFun (congrFun hX ⟨(i, (φ i q).1.1), (φ i q).1.2⟩) α) (φ i q).2
    change (∑ j : Fin n, blockMatGet X i j * blockMatGet V j (φ i q).1.1) α (φ i q).2 = 0 at h0
    rw [Matrix.sum_apply] at h0
    simp only [Matrix.mul_apply] at h0
    have hsum_eq : Matrix.vecMul x M q =
        ∑ j : Fin n, ∑ β : Fin (b j),
          blockMatGet X i j α β * blockMatGet V j (φ i q).1.1 β (φ i q).2 := by
      have hR : ∑ j : Fin n, ∑ β : Fin (b j),
            blockMatGet X i j α β * blockMatGet V j (φ i q).1.1 β (φ i q).2 =
          ∑ p : L i, X ⟨(i, p.1.1), p.1.2⟩ α p.2 *
            blockMatGet V p.1.1 (φ i q).1.1 p.2 (φ i q).2 := by
        have hflt : ∑ j : Fin n, ∑ β : Fin (b j),
              blockMatGet X i j α β * blockMatGet V j (φ i q).1.1 β (φ i q).2 =
            ∑ j : Fin n, if D.adj i j = true then
              ∑ β : Fin (b j), blockMatGet X i j α β * blockMatGet V j (φ i q).1.1 β (φ i q).2
            else 0 :=
          Finset.sum_congr rfl fun j _ => by
            by_cases hj : D.adj i j = true
            · simp [hj]
            · simp [hj, blockMatGet_eq_zero X (Bool.eq_false_iff.mpr hj)]
        rw [hflt, ← Finset.sum_filter]
        refine (Finset.sum_sigma (Finset.univ.filter fun j : Fin n => D.adj i j = true)
          (fun j => (Finset.univ : Finset (Fin (b j))))
          (fun s => blockMatGet X i s.1 α s.2 * blockMatGet V s.1 (φ i q).1.1 s.2 (φ i q).2)).symm.trans ?_
        refine Finset.sum_bij (fun s hs => ⟨⟨s.1, (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).2⟩, s.2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun s₁ hs₁ s₂ hs₂ heq => by
            have h1 : s₁.1 = s₂.1 := congrArg (fun p : L i => p.1.1) heq
            rcases s₁ with ⟨j₁, β₁⟩; rcases s₂ with ⟨j₂, β₂⟩; dsimp at h1; subst h1
            have h2 : β₁ = β₂ := eq_of_heq (Sigma.mk.inj heq).2
            subst h2; rfl)
          (fun p _ => ⟨⟨p.1.1, p.2⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.2⟩, Finset.mem_univ _⟩,
            by rcases p with ⟨⟨j, hj⟩, β⟩; rfl⟩)
          (fun s hs => by
            have hj : D.adj i s.1 = true := (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).2
            simp only [blockMatGet, hj, ↓reduceDIte])
      rw [hR]
      refine Finset.sum_congr rfl fun p _ => ?_
      change X ⟨(i, p.1.1), p.1.2⟩ α p.2 *
          MvPolynomial.eval v (if h : D.adj p.1.1 (φ i q).1.1 = true then
            MvPolynomial.X ⟨⟨(p.1.1, (φ i q).1.1), h⟩, (p.2, (φ i q).2)⟩ else 0) = _
      congr 1
      by_cases hadj : D.adj p.1.1 (φ i q).1.1 = true
      · simp only [blockMatGet, hadj, ↓reduceDIte, MvPolynomial.eval_X, V, Matrix.of_apply]
      · have hf : D.adj p.1.1 (φ i q).1.1 = false := Bool.eq_false_iff.mpr hadj
        simp only [blockMatGet, hf, Bool.false_eq_true, ↓reduceDIte, map_zero, Matrix.zero_apply]
    rw [hsum_eq, h0]; rfl
  have hunit : IsUnit M.det := (isUnit_iff_ne_zero.mpr (hv_i i))
  have hx0 : x = 0 := by
    have hmul := congrArg (fun u => Matrix.vecMul u M⁻¹) hvec
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M hunit, Matrix.vecMul_one,
      Matrix.zero_vecMul] at hmul
    exact hmul
  exact congrFun hx0 ⟨⟨j₀, hij₀⟩, β₀⟩

/-- **Rational Hall Gap-Expansion Quadratic Inequality (Theorem v5-B1 core):**
    If `y > 0`, `γ > 0`, and `γ * y(S) ≤ y(G_i ∩ O(S))` for all `i, S ⊆ O_i`, then
    `2 * γ * (y^T A y) ≤ (1 + γ^2) * (y^T G y)`. -/
theorem hall_gap_expand_quad_bound_rat {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle)
    (y : Fin n → ℚ) (hy_pos : ∀ i : Fin n, 0 < y i)
    (γ : ℚ) (hγ_pos : 0 < γ)
    (hHall : ∀ (i : Fin n) (S : Finset (Fin n)), S ⊆ D.outNbrs i →
      γ * (∑ j ∈ S, y j) ≤
        ∑ w ∈ (D.gapNbrs i).filter (fun w => ∃ j ∈ S, D.adj j w = true), y w) :
    2 * γ * (∑ i : Fin n, ∑ j : Fin n, y i * (if D.adj i j = true then 1 else 0) * y j) ≤
      (1 + γ ^ 2) * (∑ i : Fin n, ∑ j : Fin n, y i * (if D.isGap i j = true then 1 else 0) * y j) := by
  let L : ℕ := ∏ i : Fin n, (y i).den
  have hL_pos : 0 < L := Finset.prod_pos fun i _ => (y i).den_pos
  have hden_dvd : ∀ i : Fin n, (y i).den ∣ L := fun i =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let M : ℕ := γ.den * L
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast Nat.mul_pos γ.den_pos hL_pos
  let a : Fin n → ℕ := fun i => γ.den * (y i).num.toNat * (L / (y i).den)
  let b : Fin n → ℕ := fun i => γ.num.toNat * (y i).num.toNat * (L / (y i).den)
  have hnum_y : ∀ i : Fin n, ((y i).num.toNat : ℚ) = ((y i).num : ℚ) := fun i => by
    have hnn : 0 ≤ (y i).num := le_of_lt (Rat.num_pos.mpr (hy_pos i))
    exact_mod_cast Int.toNat_of_nonneg hnn
  have hnum_γ : (γ.num.toNat : ℚ) = (γ.num : ℚ) := by
    have hnn : 0 ≤ γ.num := le_of_lt (Rat.num_pos.mpr hγ_pos)
    exact_mod_cast Int.toNat_of_nonneg hnn
  have ha_cast : ∀ i : Fin n, (a i : ℚ) = (M : ℚ) * y i := fun i => by
    have hd : ((L / (y i).den : ℕ) : ℚ) * ((y i).den : ℚ) = (L : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hden_dvd i)
    have hq : ((y i).den : ℚ) * y i = ((y i).num : ℚ) := by
      have hd_ne : ((y i).den : ℚ) ≠ 0 := by exact_mod_cast (y i).den_ne_zero
      have h := Rat.num_div_den (y i)
      rw [div_eq_iff hd_ne] at h
      exact (mul_comm _ _).trans h.symm
    calc ((γ.den * (y i).num.toNat * (L / (y i).den) : ℕ) : ℚ)
        = (γ.den : ℚ) * ((y i).num : ℚ) * ((L / (y i).den : ℕ) : ℚ) := by push_cast; rw [hnum_y i]
      _ = (γ.den : ℚ) * (((y i).den : ℚ) * y i) * ((L / (y i).den : ℕ) : ℚ) := by rw [hq]
      _ = (γ.den : ℚ) * (((L / (y i).den : ℕ) : ℚ) * ((y i).den : ℚ)) * y i := by ring
      _ = ((γ.den * L : ℕ) : ℚ) * y i := by rw [hd]; push_cast; ring
  have hb_cast : ∀ i : Fin n, (b i : ℚ) = (M : ℚ) * γ * y i := fun i => by
    have hd : ((L / (y i).den : ℕ) : ℚ) * ((y i).den : ℚ) = (L : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hden_dvd i)
    have hq : ((y i).den : ℚ) * y i = ((y i).num : ℚ) := by
      have hd_ne : ((y i).den : ℚ) ≠ 0 := by exact_mod_cast (y i).den_ne_zero
      have h := Rat.num_div_den (y i)
      rw [div_eq_iff hd_ne] at h
      exact (mul_comm _ _).trans h.symm
    have hg : (γ.den : ℚ) * γ = (γ.num : ℚ) := by
      have hgd_ne : (γ.den : ℚ) ≠ 0 := by exact_mod_cast γ.den_ne_zero
      have h := Rat.num_div_den γ
      rw [div_eq_iff hgd_ne] at h
      exact (mul_comm _ _).trans h.symm
    calc ((γ.num.toNat * (y i).num.toNat * (L / (y i).den) : ℕ) : ℚ)
        = (γ.num : ℚ) * ((y i).num : ℚ) * ((L / (y i).den : ℕ) : ℚ) := by
            push_cast; rw [hnum_γ, hnum_y i]
      _ = ((γ.den : ℚ) * γ) * (((y i).den : ℚ) * y i) * ((L / (y i).den : ℕ) : ℚ) := by
            rw [hg, hq]
      _ = (γ.den : ℚ) * (((L / (y i).den : ℕ) : ℚ) * ((y i).den : ℚ)) * γ * y i := by ring
      _ = ((γ.den * L : ℕ) : ℚ) * γ * y i := by rw [hd]; push_cast; ring
  have hHall_nat : ∀ (i : Fin n) (S : Finset (Fin n)), S ⊆ D.outNbrs i →
      ∑ j ∈ S, b j ≤
        ∑ w ∈ (D.gapNbrs i).filter (fun w => ∃ j ∈ S, D.adj j w = true), a w := fun i S hS => by
    have hQ : (∑ j ∈ S, (b j : ℚ)) ≤
        ∑ w ∈ (D.gapNbrs i).filter (fun w => ∃ j ∈ S, D.adj j w = true), (a w : ℚ) := by
      simp_rw [ha_cast, hb_cast]
      rw [show (∑ j ∈ S, (M : ℚ) * γ * y j) = (M : ℚ) * (γ * ∑ j ∈ S, y j) by
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
          show (∑ w ∈ (D.gapNbrs i).filter (fun w => ∃ j ∈ S, D.adj j w = true), (M : ℚ) * y w) =
            (M : ℚ) * ∑ w ∈ (D.gapNbrs i).filter (fun w => ∃ j ∈ S, D.adj j w = true), y w by
            rw [Finset.mul_sum]]
      exact mul_le_mul_of_nonneg_left (hHall i S hS) (le_of_lt hM_pos)
    exact_mod_cast hQ
  obtain ⟨V, hV⟩ := exists_injective_rightGapMap4_of_hall D b a hHall_nat
  have hker_bot : LinearMap.ker (stackedGapMap4 D a b b a V V) = ⊥ := by
    rw [eq_bot_iff]
    intro X hX
    have hR0 : rightGapMap4 D a b a V X = 0 := congrArg Prod.snd hX
    have : X ∈ LinearMap.ker (rightGapMap4 D a b a V) := hR0
    rw [hV a] at this; exact this
  have ⟨_, _, hchi⟩ := four_vector_gap_complex_exact_cohomology D hfree a b b a V V
  rw [hker_bot, finrank_bot] at hchi
  have hnat : 2 * (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then a i * b j else 0) ≤
      (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then a i * a j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then b i * b j else 0) := by omega
  have hQ : 2 * ((∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then a i * b j else 0 : ℕ) : ℚ) ≤
      ((∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then a i * a j else 0 : ℕ) : ℚ) +
      ((∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then b i * b j else 0 : ℕ) : ℚ) := by
    exact_mod_cast hnat
  have hA : ((∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then a i * b j else 0 : ℕ) : ℚ) =
      (M : ℚ) ^ 2 * γ * ∑ i : Fin n, ∑ j : Fin n, y i * (if D.adj i j = true then 1 else 0) * y j := by
    push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : D.adj i j = true <;> simp [h, ha_cast i, hb_cast j]; ring
  have hGa : ((∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then a i * a j else 0 : ℕ) : ℚ) =
      (M : ℚ) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, y i * (if D.isGap i j = true then 1 else 0) * y j := by
    push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : D.isGap i j = true <;> simp [h, ha_cast i, ha_cast j]; ring
  have hGb : ((∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then b i * b j else 0 : ℕ) : ℚ) =
      (M : ℚ) ^ 2 * γ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, y i * (if D.isGap i j = true then 1 else 0) * y j := by
    push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : D.isGap i j = true <;> simp [h, hb_cast i, hb_cast j]; ring
  rw [hA, hGa, hGb] at hQ
  have hM2_pos : (0 : ℚ) < (M : ℚ) ^ 2 := sq_pos_of_pos hM_pos
  nlinarith [hQ, hM2_pos]

/-- **Real Strict Hall Gap-Expansion Quadratic Inequality (Theorem v5-B1 core):**
    For any real `x > 0`, real `β > 0`, if `β * x(S) < x(G_i ∩ O(S))` for every `i` and
    nonempty `S ⊆ O_i`, then `2 * β * (x^T A x) ≤ (1 + β^2) * (x^T G x)`. -/
theorem hall_gap_expand_quad_bound {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle)
    (x : Fin n → ℝ) (hx_pos : ∀ i : Fin n, 0 < x i)
    (β : ℝ) (hβ_pos : 0 < β)
    (hHall : ∀ (i : Fin n) (S : Finset (Fin n)), S ⊆ D.outNbrs i → S.Nonempty →
      β * (∑ j ∈ S, x j) <
        ∑ w ∈ (D.gapNbrs i).filter (fun w => ∃ j ∈ S, D.adj j w = true), x w) :
    2 * β * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) ≤
      (1 + β ^ 2) * (∑ i : Fin n, ∑ j : Fin n, x i * D.gapMat i j * x j) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0; simp
  let pairs : Finset (Fin n × Finset (Fin n)) :=
    Finset.univ.filter fun p => p.2 ⊆ D.outNbrs p.1 ∧ p.2.Nonempty
  by_cases hp_empty : pairs = ∅
  · have hA0 : ∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        by_cases h : D.adj i j = true
        · exfalso
          have hm : (i, ({j} : Finset (Fin n))) ∈ pairs :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩),
              Finset.singleton_nonempty j⟩
          rw [hp_empty] at hm; simp at hm
        · simp [OrientedDigraph.adjMat, h]
    rw [hA0, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => by
        dsimp only [OrientedDigraph.gapMat, Matrix.of_apply]
        split_ifs
        · exact mul_nonneg (mul_nonneg (le_of_lt (hx_pos i)) (by norm_num)) (le_of_lt (hx_pos j))
        · simp)
  have hp_ne : pairs.Nonempty := Finset.nonempty_iff_ne_empty.mpr hp_empty
  let gapFn : Fin n × Finset (Fin n) → ℝ := fun p =>
    (∑ w ∈ (D.gapNbrs p.1).filter (fun w => ∃ j ∈ p.2, D.adj j w = true), x w) -
      β * (∑ j ∈ p.2, x j)
  obtain ⟨pmin, hpmin, hmin_le⟩ := Finset.exists_min_image pairs gapFn hp_ne
  have hpmin_p := (Finset.mem_filter.mp hpmin).2
  set η : ℝ := gapFn pmin
  have hη_pos : 0 < η := sub_pos.mpr (hHall pmin.1 pmin.2 hpmin_p.1 hpmin_p.2)
  obtain ⟨imin, _, himin_le⟩ := Finset.exists_min_image Finset.univ x
    ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩
  set c0 : ℝ := min (x imin) (min β (η / ((n : ℝ) * (1 + β) + 1)))
  have hc0_pos : 0 < c0 := by
    refine lt_min (hx_pos imin) (lt_min hβ_pos (div_pos hη_pos (by positivity)))
  have happrox : ∀ m : ℕ, ∃ (y : Fin n → ℚ) (γ : ℚ),
      (∀ i : Fin n, 0 < y i) ∧ 0 < γ ∧
      (∀ i : Fin n, |(y i : ℝ) - x i| ≤ c0 / (2 * ((m : ℝ) + 1))) ∧
      |(γ : ℝ) - β| ≤ c0 / (2 * ((m : ℝ) + 1)) ∧
      (∀ i : Fin n, ∀ S : Finset (Fin n), S ⊆ D.outNbrs i →
        γ * (∑ j ∈ S, y j) ≤
          ∑ w ∈ (D.gapNbrs i).filter (fun w => ∃ j ∈ S, D.adj j w = true), y w) := fun m => by
    set δ : ℝ := c0 / (2 * ((m : ℝ) + 1))
    have hδ_pos : 0 < δ := div_pos hc0_pos (by positivity)
    have hδ_lt_c0 : δ < c0 := by
      dsimp only [δ]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [hc0_pos, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hy_ex : ∀ i : Fin n, ∃ q : ℚ, x i - δ < (q : ℝ) ∧ (q : ℝ) < x i + δ :=
      fun i => exists_rat_btwn (by linarith)
    choose y hy_lo hy_hi using hy_ex
    obtain ⟨γ, hγ_lo, hγ_hi⟩ := exists_rat_btwn (show β - δ < β by linarith)
    have hy_pos : ∀ i : Fin n, 0 < y i := fun i => by
      have h1 : c0 ≤ x imin := min_le_left _ _
      have h2 : x imin ≤ x i := himin_le i (Finset.mem_univ i)
      have hR : (0 : ℝ) < (y i : ℝ) := by linarith [hy_lo i]
      exact_mod_cast hR
    have hγ_pos : 0 < γ := by
      have h1 : c0 ≤ β := (min_le_right _ _).trans (min_le_left _ _)
      have hR : (0 : ℝ) < (γ : ℝ) := by linarith
      exact_mod_cast hR
    have hHall_q : ∀ i : Fin n, ∀ S : Finset (Fin n), S ⊆ D.outNbrs i →
        γ * (∑ j ∈ S, y j) ≤
          ∑ w ∈ (D.gapNbrs i).filter (fun w => ∃ j ∈ S, D.adj j w = true), y w := by
      intro i S hS
      by_cases hSne : S.Nonempty
      · have hη_le : η ≤ gapFn (i, S) := hmin_le (i, S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, hSne⟩)
        let W := (D.gapNbrs i).filter fun w => ∃ j ∈ S, D.adj j w = true
        have hS_up : ∑ j ∈ S, (y j : ℝ) ≤ (∑ j ∈ S, x j) + (S.card : ℝ) * δ := by
          calc ∑ j ∈ S, (y j : ℝ)
              ≤ ∑ j ∈ S, (x j + δ) := Finset.sum_le_sum fun j _ => le_of_lt (hy_hi j)
            _ = (∑ j ∈ S, x j) + (S.card : ℝ) * δ := by simp [Finset.sum_add_distrib]
        have hW_lo : (∑ w ∈ W, x w) - (W.card : ℝ) * δ ≤ ∑ w ∈ W, (y w : ℝ) := by
          calc (∑ w ∈ W, x w) - (W.card : ℝ) * δ
              = ∑ w ∈ W, (x w - δ) := by simp [Finset.sum_sub_distrib]
            _ ≤ ∑ w ∈ W, (y w : ℝ) := Finset.sum_le_sum fun w _ => le_of_lt (hy_lo w)
        have hSc : (S.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ S).trans (by simp)
        have hWc : (W.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ W).trans (by simp)
        have hδ_eta : ((n : ℝ) * (1 + β) + 1) * δ ≤ η := by
          have hc : c0 ≤ η / ((n : ℝ) * (1 + β) + 1) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have hden : (0 : ℝ) < (n : ℝ) * (1 + β) + 1 := by positivity
          have := mul_le_mul_of_nonneg_left (le_trans (le_of_lt hδ_lt_c0) hc) (le_of_lt hden)
          rwa [mul_div_cancel₀ _ (ne_of_gt hden)] at this
        have hS_nn : 0 ≤ ∑ j ∈ S, (y j : ℝ) :=
          Finset.sum_nonneg fun j _ => by exact_mod_cast le_of_lt (hy_pos j)
        have hQ : (γ : ℝ) * (∑ j ∈ S, (y j : ℝ)) ≤ ∑ w ∈ W, (y w : ℝ) := by
          have h1 : (γ : ℝ) * (∑ j ∈ S, (y j : ℝ)) ≤ β * ((∑ j ∈ S, x j) + (S.card : ℝ) * δ) :=
            (mul_le_mul_of_nonneg_right (le_of_lt hγ_hi) hS_nn).trans
              (mul_le_mul_of_nonneg_left hS_up (le_of_lt hβ_pos))
          have h2 : (S.card : ℝ) * δ ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_right hSc (le_of_lt hδ_pos)
          have h3 : (W.card : ℝ) * δ ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_right hWc (le_of_lt hδ_pos)
          have h4 : β * ((S.card : ℝ) * δ) ≤ β * ((n : ℝ) * δ) :=
            mul_le_mul_of_nonneg_left h2 (le_of_lt hβ_pos)
          dsimp only [gapFn] at hη_le
          linarith [h1, hW_lo, hη_le, hδ_eta, h3, h4, hδ_pos]
        exact_mod_cast hQ
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        subst hSne
        simp only [Finset.sum_empty, mul_zero]
        exact Finset.sum_nonneg fun w _ => le_of_lt (hy_pos w)
    refine ⟨y, γ, hy_pos, hγ_pos, fun i => ?_, ?_, hHall_q⟩
    · rw [abs_le]; constructor <;> linarith [hy_lo i, hy_hi i]
    · rw [abs_le]; constructor <;> linarith [hγ_lo, hγ_hi]
  choose ys γs hys_pos hγs_pos hys_err hγs_err hHall_s using happrox
  have hδ_lim : Filter.Tendsto (fun m : ℕ => c0 / (2 * ((m : ℝ) + 1))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => (m : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun m : ℕ => 2 * ((m : ℝ) + 1)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) h1
    exact tendsto_const_nhds.div_atTop h2
  have hγ_lim : Filter.Tendsto (fun m : ℕ => (γs m : ℝ)) Filter.atTop (nhds β) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun m => norm_nonneg _) (fun m => by simpa [Real.norm_eq_abs] using hγs_err m) hδ_lim
  have hy_lim : ∀ i : Fin n, Filter.Tendsto (fun m : ℕ => (ys m i : ℝ)) Filter.atTop (nhds (x i)) :=
    fun i => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun m => norm_nonneg _)
        (fun m => by simpa [Real.norm_eq_abs] using hys_err m i) hδ_lim
  have hLHS_lim : Filter.Tendsto (fun m : ℕ =>
      2 * (γs m : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (ys m i : ℝ) * D.adjMat i j * (ys m j : ℝ))
      Filter.atTop
      (nhds (2 * β * ∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j)) :=
    (tendsto_const_nhds.mul hγ_lim).mul
      (tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ =>
          ((hy_lim i).mul_const (D.adjMat i j)).mul (hy_lim j))
  have hRHS_lim : Filter.Tendsto (fun m : ℕ =>
      (1 + (γs m : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, (ys m i : ℝ) * D.gapMat i j * (ys m j : ℝ))
      Filter.atTop
      (nhds ((1 + β ^ 2) * ∑ i : Fin n, ∑ j : Fin n, x i * D.gapMat i j * x j)) :=
    (tendsto_const_nhds.add (hγ_lim.pow 2)).mul
      (tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ =>
          ((hy_lim i).mul_const (D.gapMat i j)).mul (hy_lim j))
  refine le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Filter.Eventually.of_forall fun m => ?_)
  have hq := hall_gap_expand_quad_bound_rat D hfree (ys m) (hys_pos m) (γs m) (hγs_pos m) (hHall_s m)
  have hR : ((2 * γs m * ∑ i : Fin n, ∑ j : Fin n, ys m i * (if D.adj i j = true then (1 : ℚ) else 0) * ys m j : ℚ) : ℝ) ≤
      (((1 + γs m ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ys m i * (if D.isGap i j = true then (1 : ℚ) else 0) * ys m j : ℚ) : ℝ) := by
    exact_mod_cast hq
  push_cast at hR
  simp only [OrientedDigraph.adjMat, OrientedDigraph.gapMat, Matrix.of_apply]
  have hcast_ite : ∀ (p : Prop) [Decidable p],
      (((if p then (1 : ℚ) else 0) : ℚ) : ℝ) = if p then (1 : ℝ) else 0 := fun p _ => by
    split_ifs <;> norm_num
  simpa only [hcast_ite] using hR

private lemma quad_gapMat_eq {n : ℕ} (D : OrientedDigraph n) (x : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, x i * D.gapMat i j * x j) =
      (∑ i : Fin n, x i) ^ 2 - (∑ i : Fin n, (x i) ^ 2) -
        2 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) := by
  have h1 : ∑ i : Fin n, ∑ j : Fin n, x i * D.gapMat i j * x j =
      ∑ i : Fin n, ∑ j : Fin n,
        (x i * x j - (if i = j then (x i) ^ 2 else 0) -
          x i * D.adjMat i j * x j - x i * D.adjMat j i * x j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [D.gapMat_eq]
      by_cases h : i = j
      · subst h; simp [D.adjMat_diag]; ring
      · simp only [h, ↓reduceIte]; ring
  rw [h1]
  simp_rw [Finset.sum_sub_distrib]
  have hJ : ∑ i : Fin n, ∑ j : Fin n, x i * x j = (∑ i : Fin n, x i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hD : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (x i) ^ 2 else 0) =
      ∑ i : Fin n, (x i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by simp
  have hT : ∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat j i * x j =
      ∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hJ, hD, hT]; ring

/-- **Minimal-CE `δ ≤ (1 - ‖q_norm‖²) / 38` (Theorem v5-B1(2)):**
    On any `MinimalWeightedCH3CE` equalizer `q` (`q_i + 3 q(O_i) = 1`),
    `38 * (1 - ∑ q) ≤ (∑ q) - (∑ q²) / (∑ q)` (equivalently `δ ≤ (1 - ‖q_norm‖²) / 38`). -/
theorem minimal_weighted_CE_delta_le_one_sub_sq_div_38 {n : ℕ}
    {D : OrientedDigraph n} {q : Fin n → ℝ}
    (hMin : MinimalWeightedCH3CE n D q)
    (heq : ∀ i : Fin n, q i + 3 * ∑ j ∈ D.outNbrs i, q j = 1) :
    38 * (1 - ∑ i : Fin n, q i) ≤
      (∑ i : Fin n, q i) - (∑ i : Fin n, (q i) ^ 2) / (∑ i : Fin n, q i) := by
  have hGap := minimal_weighted_CE_gap_expansion hMin heq
  have hHall : ∀ (i : Fin n) (S : Finset (Fin n)), S ⊆ D.outNbrs i → S.Nonempty →
      (2 / 3 : ℝ) * (∑ j ∈ S, q j) <
        ∑ w ∈ (D.gapNbrs i).filter (fun w => ∃ j ∈ S, D.adj j w = true), q w :=
    fun i S hS hSne => by linarith [hGap i S hS hSne, hMin.1.2.2.1 i]
  have hq_quad := hall_gap_expand_quad_bound D hMin.1.2.1 q hMin.1.2.2.1 (2 / 3) (by norm_num) hHall
  set Q : ℝ := ∑ i : Fin n, q i
  set S2 : ℝ := ∑ i : Fin n, (q i) ^ 2
  set qAq : ℝ := ∑ i : Fin n, ∑ j : Fin n, q i * D.adjMat i j * q j
  have hQ_pos : 0 < Q := Finset.sum_pos (fun i _ => hMin.1.2.2.1 i)
    ⟨⟨0, hMin.1.1⟩, Finset.mem_univ _⟩
  have h3qAq : 3 * qAq = Q - S2 := by
    have hrow : ∀ i : Fin n,
        q i * (q i + 3 * ∑ j : Fin n, D.adjMat i j * q j) = q i := fun i => by
      have hO : ∑ j : Fin n, D.adjMat i j * q j = ∑ j ∈ D.outNbrs i, q j := by
        rw [OrientedDigraph.outNbrs, Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => by
          dsimp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
      rw [hO, heq i, mul_one]
    have hsum : ∑ i : Fin n, q i * (q i + 3 * ∑ j : Fin n, D.adjMat i j * q j) = Q :=
      Finset.sum_congr rfl fun i _ => hrow i
    have hexp : ∑ i : Fin n, q i * (q i + 3 * ∑ j : Fin n, D.adjMat i j * q j) =
        S2 + 3 * qAq := by
      calc ∑ i : Fin n, q i * (q i + 3 * ∑ j : Fin n, D.adjMat i j * q j)
          = ∑ i : Fin n, ((q i) ^ 2 + 3 * ∑ j : Fin n, q i * D.adjMat i j * q j) :=
            Finset.sum_congr rfl fun i _ => by
              rw [mul_add, ← sq, show q i * (3 * ∑ j, D.adjMat i j * q j) =
                3 * (q i * ∑ j, D.adjMat i j * q j) by ring, Finset.mul_sum]
              congr 2; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = S2 + 3 * qAq := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hqGq := quad_gapMat_eq D q
  have hpoly : S2 ≤ 39 * Q ^ 2 - 38 * Q := by linarith [hq_quad, h3qAq, hqGq]
  have hdiv : S2 / Q ≤ 39 * Q - 38 := by
    rw [div_le_iff₀ hQ_pos]; nlinarith
  linarith

/-- **Minimal-CE `38/39 < ∑ q` (`δ < 1/38`, `4.75×` upgrade over §5.7's `8/9 < ∑ p`):** -/
theorem minimal_weighted_CE_thirty_eight_thirty_ninths {n : ℕ}
    {D : OrientedDigraph n} {q : Fin n → ℝ}
    (hMin : MinimalWeightedCH3CE n D q)
    (heq : ∀ i : Fin n, q i + 3 * ∑ j ∈ D.outNbrs i, q j = 1) :
    38 / 39 < ∑ i : Fin n, q i := by
  have hbound := minimal_weighted_CE_delta_le_one_sub_sq_div_38 hMin heq
  set Q : ℝ := ∑ i : Fin n, q i
  have hQ_pos : 0 < Q := Finset.sum_pos (fun i _ => hMin.1.2.2.1 i)
    ⟨⟨0, hMin.1.1⟩, Finset.mem_univ _⟩
  have hS2_pos : 0 < ∑ i : Fin n, (q i) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (hMin.1.2.2.1 ⟨0, hMin.1.1⟩))
      (Finset.single_le_sum (fun i _ => sq_nonneg (q i)) (Finset.mem_univ _))
  have hdiv_pos : 0 < (∑ i : Fin n, (q i) ^ 2) / Q := div_pos hS2_pos hQ_pos
  linarith

/-- **Theorem v5-B1(1) Unified Weighted `t I + 3 A` Minimax Bound (`t ∈ [0, 1]`):**
    For every `t ∈ [0, 1]` and every `α ∈ (1/3, 1/2)` with `2 α³ - 7 α² + 8 α - 2 ≥ 0`,
    every finite oriented `C_3`-free digraph `D` and every `x ∈ Δ_n` admits a vertex `i`
    with `t * x i + 3 * x(O_i) < 3 * α`. -/
theorem cohomological_weighted_tI_add_3A_lt (t α : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hα_lo : 1 / 3 < α) (hα_hi : α < 1 / 2)
    (hpoly : 0 ≤ 2 * α ^ 3 - 7 * α ^ 2 + 8 * α - 2) :
    ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedTriangle →
      ∀ (x : Fin n → ℝ), (∀ i : Fin n, 0 ≤ x i) → (∑ i : Fin n, x i = 1) →
        ∃ i : Fin n, t * x i + 3 * ∑ j ∈ D.outNbrs i, x j < 3 * α := by
  classical
  let Bad (n : ℕ) : Prop :=
    ∃ (D : OrientedDigraph n) (x : Fin n → ℝ),
      0 < n ∧ ¬D.hasDirectedTriangle ∧ (∀ i : Fin n, 0 ≤ x i) ∧ (∑ i : Fin n, x i = 1) ∧
      ∀ i : Fin n, 3 * α ≤ t * x i + 3 * ∑ j ∈ D.outNbrs i, x j
  by_contra hnot
  push Not at hnot
  have hex : ∃ n : ℕ, Bad n := by
    obtain ⟨n, hn, D, hnt, x, hx_nn, hx_sum, hrow⟩ := hnot
    exact ⟨n, D, x, hn, hnt, hx_nn, hx_sum, hrow⟩
  let n : ℕ := Nat.find hex
  have hmin_bad : Bad n := Nat.find_spec hex
  have hmin_le : ∀ m : ℕ, m < n → ¬Bad m := fun m hm => Nat.find_min hex hm
  obtain ⟨D, x, hn, hnt, hx_nn, hx_sum, hx_row⟩ := hmin_bad
  let B : Fin n → Fin n → ℝ := fun i j => (if i = j then t else 0) + 3 * D.adjMat i j
  have hB_mul : ∀ (v : Fin n → ℝ) (i : Fin n),
      ∑ j : Fin n, B i j * v j = t * v i + 3 * ∑ j ∈ D.outNbrs i, v j := fun v i => by
    dsimp only [B]
    have h1 : ∑ j : Fin n, (if i = j then t else 0) * v j = t * v i := by simp
    have h2 : ∑ j : Fin n, D.adjMat i j * v j = ∑ j ∈ D.outNbrs i, v j := by
      rw [OrientedDigraph.outNbrs, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by
        dsimp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
    rw [← h1, ← h2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hBT_mul : ∀ (v : Fin n → ℝ) (j : Fin n),
      ∑ i : Fin n, v i * B i j = t * v j + 3 * ∑ i ∈ D.inNbrs j, v i := fun v j => by
    dsimp only [B]
    have h1 : ∑ i : Fin n, v i * (if i = j then t else 0) = t * v j := by
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h2 : ∑ i : Fin n, v i * D.adjMat i j = ∑ i ∈ D.inNbrs j, v i := by
      rw [OrientedDigraph.inNbrs, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by
        dsimp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
    rw [← h1, ← h2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hB_le_3 : ∀ i j : Fin n, B i j ≤ 3 := fun i j => by
    dsimp only [B, OrientedDigraph.adjMat, Matrix.of_apply]
    by_cases h : i = j
    · subst h; simp [D.irrefl]; linarith
    · simp only [h, ↓reduceIte, zero_add]; split_ifs <;> norm_num
  have hB_nn : ∀ i j : Fin n, 0 ≤ B i j := fun i j => by
    dsimp only [B]; have := D.adjMat_nonneg i j; split_ifs <;> linarith
  -- Maximize `lam ∈ [0, 3]` over compact feasible set `F = { (lam, y) | y ∈ Δ_n ∧ B y ≥ lam }`.
  let F : Set (ℝ × (Fin n → ℝ)) :=
    { z | 0 ≤ z.1 ∧ z.1 ≤ 3 ∧ (∀ i : Fin n, 0 ≤ z.2 i) ∧ (∑ i : Fin n, z.2 i = 1) ∧
      ∀ i : Fin n, z.1 ≤ ∑ j : Fin n, B i j * z.2 j }
  have hxF : (3 * α, x) ∈ F :=
    ⟨by linarith, by linarith, hx_nn, hx_sum, fun i => by rw [hB_mul]; exact hx_row i⟩
  have hF_sub : F ⊆ Set.Icc (0 : ℝ) 3 ×ˢ Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1 :=
    fun z hz => ⟨⟨hz.1, hz.2.1⟩, fun i _ =>
      ⟨hz.2.2.1 i, (Finset.single_le_sum (fun j _ => hz.2.2.1 j) (Finset.mem_univ i)).trans
        (le_of_eq hz.2.2.2.1)⟩⟩
  have hF_closed : IsClosed F := by
    have hEq : F = { z : ℝ × (Fin n → ℝ) | 0 ≤ z.1 } ∩
        ({ z | z.1 ≤ 3 } ∩
          ((⋂ i : Fin n, { z | 0 ≤ z.2 i }) ∩
            ({ z | ∑ i : Fin n, z.2 i = 1 } ∩
              ⋂ i : Fin n, { z | z.1 ≤ ∑ j : Fin n, B i j * z.2 j }))) := by
      ext z; simp [F]
    rw [hEq]
    refine (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)).inter
          ((isClosed_eq (continuous_finsetSum Finset.univ fun i _ =>
              (continuous_apply i).comp continuous_snd) continuous_const).inter
            (isClosed_iInter fun i => isClosed_le continuous_fst
              (continuous_finsetSum Finset.univ fun j _ =>
                continuous_const.mul ((continuous_apply j).comp continuous_snd))))))
  have hF_comp : IsCompact F :=
    (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)).of_isClosed_subset hF_closed hF_sub
  obtain ⟨⟨lam, y⟩, hly_mem, hly_max⟩ :=
    hF_comp.exists_isMaxOn ⟨(3 * α, x), hxF⟩ continuous_fst.continuousOn
  have hlam_ge : 3 * α ≤ lam := hly_max hxF
  have hy_nn : ∀ i : Fin n, 0 ≤ y i := hly_mem.2.2.1
  have hy_sum : ∑ i : Fin n, y i = 1 := hly_mem.2.2.2.1
  have hy_row : ∀ i : Fin n, lam ≤ ∑ j : Fin n, B i j * y j := hly_mem.2.2.2.2
  -- Full support of `y` by minimality of `n`.
  have hy_pos : ∀ i : Fin n, 0 < y i := fun i => by
    by_contra hle; push Not at hle
    have hyi0 : y i = 0 := le_antisymm hle (hy_nn i)
    let S : Finset (Fin n) := Finset.univ.filter fun j => 0 < y j
    have hSne : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ j : Fin n, y j = 0 := fun j => by
        by_contra hne
        have : j ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, lt_of_le_of_ne (hy_nn j) (Ne.symm hne)⟩
        rw [hempty] at this; simp at this
      simp_rw [hall0, Finset.sum_const_zero] at hy_sum; linarith
    have hSlt : S.card < n := by
      have hi_not : i ∉ S := by simp [S, hyi0]
      calc S.card < Finset.univ.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, fun heq =>
                hi_not (heq ▸ Finset.mem_univ i)⟩)
        _ = n := by simp
    let eS : Fin S.card ≃ { u // u ∈ S } := S.equivFin.symm
    let DS : OrientedDigraph S.card :=
      { adj := fun u v => D.adj (eS u).1 (eS v).1
        irrefl := fun u => D.irrefl (eS u).1
        antisymm := fun u v h => D.antisymm (eS u).1 (eS v).1 h }
    let yS : Fin S.card → ℝ := fun u => y (eS u).1
    have hyS_sum : ∑ u : Fin S.card, yS u = 1 := by
      have h1 : ∑ u : Fin S.card, yS u = ∑ j ∈ S, y j :=
        Finset.sum_bij (fun u _ => (eS u).1) (fun u _ => (eS u).2)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
          (fun j hj => ⟨eS.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩)
          (fun _ _ => rfl)
      rw [h1]
      have h2 : ∑ j ∈ S, y j = ∑ j : Fin n, y j :=
        Finset.sum_subset (Finset.subset_univ S) fun j _ hnot => by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, lt_of_le_of_ne (hy_nn j) (Ne.symm hne)⟩)
      rw [h2, hy_sum]
    have hyS_row : ∀ u : Fin S.card, 3 * α ≤ t * yS u + 3 * ∑ v ∈ DS.outNbrs u, yS v := fun u => by
      have h1 : ∑ v ∈ DS.outNbrs u, yS v = ∑ j ∈ D.outNbrs (eS u).1 ∩ S, y j :=
        Finset.sum_bij (fun v _ => (eS v).1)
          (fun v hv => Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, (eS v).2⟩)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
          (fun j hj => ⟨eS.symm ⟨j, (Finset.mem_inter.mp hj).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change D.adj (eS u).1 (eS (eS.symm ⟨j, (Finset.mem_inter.mp hj).2⟩)).1 = true
              simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2⟩, by simp⟩)
          (fun _ _ => rfl)
      have h2 : ∑ j ∈ D.outNbrs (eS u).1 ∩ S, y j = ∑ j ∈ D.outNbrs (eS u).1, y j :=
        Finset.sum_subset Finset.inter_subset_left fun j hj hnot => by
          by_contra hne
          exact hnot (Finset.mem_inter.mpr ⟨hj, Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, lt_of_le_of_ne (hy_nn j) (Ne.symm hne)⟩⟩)
      rw [h1, h2]
      have h := hy_row (eS u).1; rw [hB_mul] at h; linarith
    exact hmin_le S.card hSlt
      ⟨DS, yS, Finset.card_pos.mpr hSne,
       fun ⟨u, v, w, huv, hvw, hwu⟩ => hnt ⟨(eS u).1, (eS v).1, (eS w).1, huv, hvw, hwu⟩,
       fun u => le_of_lt (Finset.mem_filter.mp (eS u).2).2, hyS_sum, hyS_row⟩
  -- Dual minimax vector `p ∈ Δ_n` with `Bᵀ p ≤ lam` via Hahn–Banach separation.
  let Δ : Set (Fin n → ℝ) := { p | (∀ i : Fin n, 0 ≤ p i) ∧ ∑ i : Fin n, p i = 1 }
  let K : Set (Fin n → ℝ) := { u | ∃ p ∈ Δ, ∀ j : Fin n, ∑ i : Fin n, p i * B i j ≤ u j }
  have hΔ_comp : IsCompact Δ := by
    have hsub : Δ ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1 := fun p hp i _ =>
      ⟨hp.1 i, (Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)).trans (le_of_eq hp.2)⟩
    have hcl : IsClosed Δ := by
      have hEq : Δ = (⋂ i : Fin n, { p : Fin n → ℝ | 0 ≤ p i }) ∩
          { p : Fin n → ℝ | ∑ i : Fin n, p i = 1 } := by ext p; simp [Δ]
      rw [hEq]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const)
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub
  have hK_conv : Convex ℝ K := by
    rintro u₁ ⟨p₁, hp₁, h1⟩ u₂ ⟨p₂, hp₂, h2⟩ a b ha hb hab
    refine ⟨a • p₁ + b • p₂, ⟨fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hp₁.1 i, hp₂.1 i],
      by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hp₁.2, hp₂.2]; linarith⟩,
      fun j => by
        have hL : ∑ i : Fin n, (a • p₁ + b • p₂) i * B i j =
            a * (∑ i : Fin n, p₁ i * B i j) + b * (∑ i : Fin n, p₂ i * B i j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hL]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [h1 j, h2 j]⟩
  have hK_closed : IsClosed K := by
    rw [← isSeqClosed_iff_isClosed]
    intro us u hus hlim
    choose ps hps_mem hps_le using hus
    obtain ⟨p, hp_mem, φ, hφ_mono, hφ_lim⟩ := hΔ_comp.tendsto_subseq hps_mem
    refine ⟨p, hp_mem, fun j => ?_⟩
    have hL : Filter.Tendsto (fun m => ∑ i : Fin n, ps (φ m) i * B i j) Filter.atTop
        (nhds (∑ i : Fin n, p i * B i j)) :=
      tendsto_finsetSum Finset.univ fun i _ => ((tendsto_pi_nhds.mp hφ_lim) i).mul_const (B i j)
    have hR : Filter.Tendsto (fun m => us (φ m) j) Filter.atTop (nhds (u j)) :=
      (tendsto_pi_nhds.mp hlim j).comp hφ_mono.tendsto_atTop
    exact le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun m => hps_le (φ m) j)
  have hlam_mem : (fun _ : Fin n => lam) ∈ K := by
    by_contra hnotK
    obtain ⟨f, c, hsep_pt, hsep_K⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hnotK
    let r : Fin n → ℝ := fun j => f (Pi.single j 1)
    have hf_eq : ∀ v : Fin n → ℝ, f v = ∑ j : Fin n, v j * r j := fun v => by
      have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by simp [r, smul_eq_mul]
    have hp0_mem : (Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ) ∈ Δ :=
      ⟨fun i => by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
    have hr_nn : ∀ j : Fin n, 0 ≤ r j := fun j => by
      by_contra hneg; push Not at hneg
      let s : ℝ := max 0 ((f (fun k => B ⟨0, hn⟩ k) - c) / (-r j)) + 1
      have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
      have hu_mem : (fun k => B ⟨0, hn⟩ k + s * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) ∈ K :=
        ⟨Pi.single ⟨0, hn⟩ 1, hp0_mem, fun k => by
          have hsum : ∑ i : Fin n, (Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ) i * B i k =
              B ⟨0, hn⟩ k := by
            rw [Finset.sum_eq_single ⟨0, hn⟩]
            · simp
            · intro i _ hi; simp [Pi.single_eq_of_ne hi]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hpk : 0 ≤ (Pi.single j (1 : ℝ) : Fin n → ℝ) k := by
            simp only [Pi.single_apply]; split_ifs <;> norm_num
          have hnn : 0 ≤ s * (Pi.single j (1 : ℝ) : Fin n → ℝ) k := mul_nonneg hs_nn hpk
          dsimp only; linarith⟩
      have hgt := hsep_K _ hu_mem
      have hf_add : f (fun k => B ⟨0, hn⟩ k + s * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) =
          f (fun k => B ⟨0, hn⟩ k) + s * r j := by
        rw [hf_eq, hf_eq]
        have h1 : r j = ∑ k : Fin n, (Pi.single j (1 : ℝ) : Fin n → ℝ) k * r k := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        calc ∑ k : Fin n, (B ⟨0, hn⟩ k + s * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) * r k
            = (∑ k : Fin n, B ⟨0, hn⟩ k * r k) +
              s * (∑ k : Fin n, (Pi.single j (1 : ℝ) : Fin n → ℝ) k * r k) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun k _ => by ring
          _ = _ := by rw [← h1]
      rw [hf_add] at hgt
      have hsm : (f (fun k => B ⟨0, hn⟩ k) - c) / (-r j) < s := by
        dsimp only [s]; linarith [le_max_right 0 ((f (fun k => B ⟨0, hn⟩ k) - c) / (-r j))]
      have hmul := mul_lt_mul_of_pos_right hsm (by linarith : 0 < -r j)
      rw [div_mul_cancel₀ _ (by linarith : -r j ≠ 0)] at hmul
      linarith
    have hBr_gt : ∀ i : Fin n, c < ∑ j : Fin n, B i j * r j := fun i => by
      have hi_mem : (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ Δ :=
        ⟨fun k => by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
      have hu_mem : (fun j => B i j) ∈ K := ⟨Pi.single i 1, hi_mem, fun j => by
        have hsum : ∑ k : Fin n, (Pi.single i (1 : ℝ) : Fin n → ℝ) k * B k j = B i j := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact le_of_eq hsum⟩
      have h := hsep_K _ hu_mem
      rwa [hf_eq] at h
    have hf_pt : lam * ∑ j : Fin n, r j < c := by
      have h := hsep_pt; rw [hf_eq, ← Finset.mul_sum] at h; exact h
    have hR_pos : 0 < ∑ j : Fin n, r j := by
      by_contra hle; push Not at hle
      have h0 : ∑ j : Fin n, r j = 0 := le_antisymm hle (Finset.sum_nonneg fun j _ => hr_nn j)
      have hall0 : ∀ j : Fin n, r j = 0 :=
        fun j => (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hr_nn k).mp h0 j (Finset.mem_univ j)
      have hc0 : 0 < c := by simp [h0] at hf_pt; exact hf_pt
      have hB0 := hBr_gt ⟨0, hn⟩
      simp_rw [hall0, mul_zero, Finset.sum_const_zero] at hB0; linarith
    let y' : Fin n → ℝ := fun j => r j / ∑ k : Fin n, r k
    let lam' : ℝ := c / ∑ k : Fin n, r k
    have hlam'_gt : lam < lam' := by
      dsimp only [lam']; rw [lt_div_iff₀ hR_pos]; exact hf_pt
    have hy'_row : ∀ i : Fin n, lam' ≤ ∑ j : Fin n, B i j * y' j := fun i => by
      dsimp only [lam', y']
      have heq : ∑ j : Fin n, B i j * (r j / ∑ k : Fin n, r k) =
          (∑ j : Fin n, B i j * r j) / ∑ k : Fin n, r k := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [heq]; exact div_le_div_of_nonneg_right (le_of_lt (hBr_gt i)) (le_of_lt hR_pos)
    have hlam'_le_3 : lam' ≤ 3 := by
      calc lam' ≤ ∑ j : Fin n, B ⟨0, hn⟩ j * y' j := hy'_row ⟨0, hn⟩
        _ ≤ ∑ j : Fin n, 3 * y' j := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hB_le_3 ⟨0, hn⟩ j) (div_nonneg (hr_nn j) (le_of_lt hR_pos))
        _ = 3 * ∑ j : Fin n, y' j := (Finset.mul_sum _ _ _).symm
        _ = 3 := by dsimp only [y']; rw [← Finset.sum_div, div_self (ne_of_gt hR_pos), mul_one]
    have hy'_mem : (lam', y') ∈ F :=
      ⟨by linarith [hly_mem.1], hlam'_le_3,
       fun j => div_nonneg (hr_nn j) (le_of_lt hR_pos),
       by dsimp only [y']; rw [← Finset.sum_div, div_self (ne_of_gt hR_pos)],
       hy'_row⟩
    have hle_lam : lam' ≤ lam := hly_max hy'_mem
    linarith
  obtain ⟨p, hp_mem, hp_le⟩ := hlam_mem
  -- Complementary slackness gives `Bᵀ p = lam`, then minimality gives `p > 0`, then `B y = lam`.
  have hcomp : ∑ j : Fin n, (lam - ∑ i : Fin n, p i * B i j) * y j = 0 ∧
      ∑ i : Fin n, p i * ((∑ j : Fin n, B i j * y j) - lam) = 0 := by
    have hswap : ∑ j : Fin n, (∑ i : Fin n, p i * B i j) * y j =
        ∑ i : Fin n, p i * (∑ j : Fin n, B i j * y j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h1 : 0 ≤ ∑ j : Fin n, (lam - ∑ i : Fin n, p i * B i j) * y j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (sub_nonneg.mpr (hp_le j)) (le_of_lt (hy_pos j))
    have h2 : 0 ≤ ∑ i : Fin n, p i * ((∑ j : Fin n, B i j * y j) - lam) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hp_mem.1 i) (sub_nonneg.mpr (hy_row i))
    have hs1 : ∑ j : Fin n, (lam - ∑ i : Fin n, p i * B i j) * y j =
        lam - ∑ j : Fin n, (∑ i : Fin n, p i * B i j) * y j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hy_sum, mul_one]
    have hs2 : ∑ i : Fin n, p i * ((∑ j : Fin n, B i j * y j) - lam) =
        (∑ i : Fin n, p i * (∑ j : Fin n, B i j * y j)) - lam := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_mem.2, one_mul]
    exact ⟨by linarith, by linarith⟩
  have hp_eq : ∀ j : Fin n, t * p j + 3 * ∑ i ∈ D.inNbrs j, p i = lam := fun j => by
    rw [← hBT_mul p j]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (sub_nonneg.mpr (hp_le k)) (le_of_lt (hy_pos k))).mp hcomp.1 j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hterm with h | h <;> linarith [hy_pos j]
  have hp_pos : ∀ i : Fin n, 0 < p i := fun i => by
    by_contra hle; push Not at hle
    have hpi0 : p i = 0 := le_antisymm hle (hp_mem.1 i)
    let S : Finset (Fin n) := Finset.univ.filter fun j => 0 < p j
    have hSne : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ j : Fin n, p j = 0 := fun j => by
        by_contra hne
        have : j ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, lt_of_le_of_ne (hp_mem.1 j) (Ne.symm hne)⟩
        rw [hempty] at this; simp at this
      have hps := hp_mem.2; simp_rw [hall0, Finset.sum_const_zero] at hps; linarith
    have hSlt : S.card < n := by
      have hi_not : i ∉ S := by simp [S, hpi0]
      calc S.card < Finset.univ.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, fun heq =>
                hi_not (heq ▸ Finset.mem_univ i)⟩)
        _ = n := by simp
    let eS : Fin S.card ≃ { u // u ∈ S } := S.equivFin.symm
    let DS : OrientedDigraph S.card :=
      { adj := fun u v => D.rev.adj (eS u).1 (eS v).1
        irrefl := fun u => D.rev.irrefl (eS u).1
        antisymm := fun u v h => D.rev.antisymm (eS u).1 (eS v).1 h }
    let pS : Fin S.card → ℝ := fun u => p (eS u).1
    have hpS_sum : ∑ u : Fin S.card, pS u = 1 := by
      have h1 : ∑ u : Fin S.card, pS u = ∑ j ∈ S, p j :=
        Finset.sum_bij (fun u _ => (eS u).1) (fun u _ => (eS u).2)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
          (fun j hj => ⟨eS.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩)
          (fun _ _ => rfl)
      rw [h1]
      have h2 : ∑ j ∈ S, p j = ∑ j : Fin n, p j :=
        Finset.sum_subset (Finset.subset_univ S) fun j _ hnot => by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, lt_of_le_of_ne (hp_mem.1 j) (Ne.symm hne)⟩)
      rw [h2, hp_mem.2]
    have hpS_row : ∀ u : Fin S.card, 3 * α ≤ t * pS u + 3 * ∑ v ∈ DS.outNbrs u, pS v := fun u => by
      have h1 : ∑ v ∈ DS.outNbrs u, pS v = ∑ j ∈ D.inNbrs (eS u).1 ∩ S, p j :=
        Finset.sum_bij (fun v _ => (eS v).1)
          (fun v hv => Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, (eS v).2⟩)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
          (fun j hj => ⟨eS.symm ⟨j, (Finset.mem_inter.mp hj).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change D.adj (eS (eS.symm ⟨j, (Finset.mem_inter.mp hj).2⟩)).1 (eS u).1 = true
              simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2⟩, by simp⟩)
          (fun _ _ => rfl)
      have h2 : ∑ j ∈ D.inNbrs (eS u).1 ∩ S, p j = ∑ j ∈ D.inNbrs (eS u).1, p j :=
        Finset.sum_subset Finset.inter_subset_left fun j hj hnot => by
          by_contra hne
          exact hnot (Finset.mem_inter.mpr ⟨hj, Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, lt_of_le_of_ne (hp_mem.1 j) (Ne.symm hne)⟩⟩)
      rw [h1, h2]; dsimp only [pS]; linarith [hp_eq (eS u).1]
    exact hmin_le S.card hSlt
      ⟨DS, pS, Finset.card_pos.mpr hSne,
       fun ⟨u, v, w, huv, hvw, hwu⟩ => D.rev_not_triangle hnt ⟨(eS u).1, (eS v).1, (eS w).1, huv, hvw, hwu⟩,
       fun u => le_of_lt (Finset.mem_filter.mp (eS u).2).2, hpS_sum, hpS_row⟩
  have hy_eq : ∀ i : Fin n, t * y i + 3 * ∑ j ∈ D.outNbrs i, y j = lam := fun i => by
    rw [← hB_mul y i]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hp_mem.1 k) (sub_nonneg.mpr (hy_row k))).mp hcomp.2 i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hterm with h | h <;> linarith [hp_pos i]
  -- Generalized strict gap expansion: `(1 - α) * y(S) < y(G_i ∩ O(S))`.
  have hHall : ∀ (i : Fin n) (S : Finset (Fin n)), S ⊆ D.outNbrs i → S.Nonempty →
      (1 - α) * (∑ j ∈ S, y j) <
        ∑ w ∈ (D.gapNbrs i).filter (fun w => ∃ j ∈ S, D.adj j w = true), y w := by
    intro i S hS_sub hSne
    have hi_not_S : i ∉ S := fun hi => by
      have := (Finset.mem_filter.mp (hS_sub hi)).2; rw [D.irrefl] at this; exact Bool.false_ne_true this
    have hSlt : S.card < n := by
      calc S.card < Finset.univ.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, fun heq =>
                hi_not_S (heq ▸ Finset.mem_univ i)⟩)
        _ = n := by simp
    set yS : ℝ := ∑ u ∈ S, y u
    have hyS_pos : 0 < yS := Finset.sum_pos (fun u _ => hy_pos u) hSne
    have hex_u : ∃ u ∈ S, t * y u + 3 * ∑ w ∈ D.outNbrs u ∩ S, y w < 3 * α * yS := by
      by_contra hall; push Not at hall
      let eS : Fin S.card ≃ { u // u ∈ S } := S.equivFin.symm
      let DS : OrientedDigraph S.card :=
        { adj := fun u v => D.adj (eS u).1 (eS v).1
          irrefl := fun u => D.irrefl (eS u).1
          antisymm := fun u v h => D.antisymm (eS u).1 (eS v).1 h }
      let y' : Fin S.card → ℝ := fun u => y (eS u).1 / yS
      have hy'_sum : ∑ u : Fin S.card, y' u = 1 := by
        dsimp only [y']; rw [← Finset.sum_div]
        have h1 : ∑ u : Fin S.card, y (eS u).1 = yS :=
          Finset.sum_bij (fun u _ => (eS u).1) (fun u _ => (eS u).2)
            (fun _ _ _ _ h => eS.injective (Subtype.ext h))
            (fun u hu => ⟨eS.symm ⟨u, hu⟩, Finset.mem_univ _, by simp⟩)
            (fun _ _ => rfl)
        rw [h1, div_self (ne_of_gt hyS_pos)]
      have hy'_row : ∀ u : Fin S.card, 3 * α ≤ t * y' u + 3 * ∑ v ∈ DS.outNbrs u, y' v := fun u => by
        have h1 : ∑ v ∈ DS.outNbrs u, y' v = (∑ w ∈ D.outNbrs (eS u).1 ∩ S, y w) / yS := by
          dsimp only [y']; rw [Finset.sum_div]
          refine Finset.sum_bij (fun v _ => (eS v).1)
            (fun v hv => Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, (eS v).2⟩)
            (fun _ _ _ _ h => eS.injective (Subtype.ext h))
            (fun w hw => ⟨eS.symm ⟨w, (Finset.mem_inter.mp hw).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                change D.adj (eS u).1 (eS (eS.symm ⟨w, (Finset.mem_inter.mp hw).2⟩)).1 = true
                simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2⟩, by simp⟩)
            (fun _ _ => rfl)
        rw [h1]; dsimp only [y']
        rw [show t * (y (eS u).1 / yS) + 3 * ((∑ w ∈ D.outNbrs (eS u).1 ∩ S, y w) / yS) =
            (t * y (eS u).1 + 3 * ∑ w ∈ D.outNbrs (eS u).1 ∩ S, y w) / yS by ring,
          le_div_iff₀ hyS_pos]
        exact hall (eS u).1 (eS u).2
      exact hmin_le S.card hSlt
        ⟨DS, y', Finset.card_pos.mpr hSne,
         fun ⟨u, v, w, huv, hvw, hwu⟩ => hnt ⟨(eS u).1, (eS v).1, (eS w).1, huv, hvw, hwu⟩,
         fun u => div_nonneg (le_of_lt (hy_pos (eS u).1)) (le_of_lt hyS_pos), hy'_sum, hy'_row⟩
    obtain ⟨u, huS, hu_lt⟩ := hex_u
    have hsub_u : D.outNbrs u \ S ⊆
        (D.outNbrs i \ S) ∪ (D.gapNbrs i).filter (fun w => ∃ j ∈ S, D.adj j w = true) := by
      intro w hw
      obtain ⟨hwO, hw_not_S⟩ := Finset.mem_sdiff.mp hw
      have hiu : D.adj i u = true := (Finset.mem_filter.mp (hS_sub huS)).2
      have huw : D.adj u w = true := (Finset.mem_filter.mp hwO).2
      by_cases hiw : D.adj i w = true
      · exact Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hiw⟩, hw_not_S⟩)
      · have hwi_ne : w ≠ i := fun h => by
          rw [h, D.antisymm i u hiu] at huw; exact Bool.false_ne_true huw
        have hwi_f : D.adj w i = false := by
          cases h : D.adj w i
          · rfl
          · exact absurd ⟨i, u, w, hiu, huw, h⟩ hnt
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr
            ⟨(D.isGap_iff_mem_gapNbrs i w).mp
              ((D.isGap_eq_true_iff i w).mpr ⟨hwi_ne.symm, Bool.eq_false_iff.mpr hiw, hwi_f⟩),
             u, huS, huw⟩)
    have hbd_le : ∑ w ∈ D.outNbrs u \ S, y w ≤
        (∑ w ∈ D.outNbrs i \ S, y w) +
        (∑ w ∈ (D.gapNbrs i).filter (fun w => ∃ j ∈ S, D.adj j w = true), y w) := by
      calc ∑ w ∈ D.outNbrs u \ S, y w
          ≤ ∑ w ∈ (D.outNbrs i \ S) ∪
              (D.gapNbrs i).filter (fun w => ∃ j ∈ S, D.adj j w = true), y w :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun w _ _ => le_of_lt (hy_pos w)
        _ ≤ _ := by
            have hui := Finset.sum_union_inter (s₁ := D.outNbrs i \ S)
              (s₂ := (D.gapNbrs i).filter (fun w => ∃ j ∈ S, D.adj j w = true)) (f := y)
            have hnn : 0 ≤ ∑ w ∈ (D.outNbrs i \ S) ∩
                (D.gapNbrs i).filter (fun w => ∃ j ∈ S, D.adj j w = true), y w :=
              Finset.sum_nonneg fun w _ => le_of_lt (hy_pos w)
            linarith
    have hOu_sp : ∑ w ∈ D.outNbrs u, y w =
        (∑ w ∈ D.outNbrs u ∩ S, y w) + (∑ w ∈ D.outNbrs u \ S, y w) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
      congr 1; ext w; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hOi_sp : ∑ w ∈ D.outNbrs i, y w =
        yS + (∑ w ∈ D.outNbrs i \ S, y w) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS_sub]
    have hty_nn : 0 ≤ t * y i := mul_nonneg ht0 (le_of_lt (hy_pos i))
    linarith [hy_eq u, hy_eq i, hu_lt, hbd_le, hOu_sp, hOi_sp, hty_nn]
  -- Apply the 4-Vector Gap Complex quadratic bound with `β = 1 - α`.
  set β : ℝ := 1 - α
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hquad := hall_gap_expand_quad_bound D hnt y hy_pos β hβ_pos hHall
  set S2 : ℝ := ∑ i : Fin n, (y i) ^ 2
  set yAy : ℝ := ∑ i : Fin n, ∑ j : Fin n, y i * D.adjMat i j * y j
  have hS2_pos : 0 < S2 := lt_of_lt_of_le (sq_pos_of_pos (hy_pos ⟨0, hn⟩))
    (Finset.single_le_sum (fun i _ => sq_nonneg (y i)) (Finset.mem_univ _))
  have h3yAy : 3 * yAy = lam - t * S2 := by
    have hrow : ∀ i : Fin n,
        y i * (t * y i + 3 * ∑ j : Fin n, D.adjMat i j * y j) = lam * y i := fun i => by
      have hO : ∑ j : Fin n, D.adjMat i j * y j = ∑ j ∈ D.outNbrs i, y j := by
        rw [OrientedDigraph.outNbrs, Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => by
          dsimp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
      rw [hO, hy_eq i, mul_comm]
    have hsum : ∑ i : Fin n, y i * (t * y i + 3 * ∑ j : Fin n, D.adjMat i j * y j) = lam := by
      rw [Finset.sum_congr rfl fun i _ => hrow i, ← Finset.mul_sum, hy_sum, mul_one]
    have hexp : ∑ i : Fin n, y i * (t * y i + 3 * ∑ j : Fin n, D.adjMat i j * y j) =
        t * S2 + 3 * yAy := by
      calc ∑ i : Fin n, y i * (t * y i + 3 * ∑ j : Fin n, D.adjMat i j * y j)
          = ∑ i : Fin n, (t * (y i) ^ 2 + 3 * ∑ j : Fin n, y i * D.adjMat i j * y j) :=
            Finset.sum_congr rfl fun i _ => by
              rw [mul_add, show y i * (t * y i) = t * (y i) ^ 2 by ring,
                show y i * (3 * ∑ j, D.adjMat i j * y j) = 3 * (y i * ∑ j, D.adjMat i j * y j) by ring,
                Finset.mul_sum]
              congr 2; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = t * S2 + 3 * yAy := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hyGy := quad_gapMat_eq D y
  rw [hy_sum, one_pow] at hyGy
  have hS2_coeff : 0 < 3 * (1 + β ^ 2) - 2 * t * (1 + β + β ^ 2) := by
    have h1 : 1 + β + β ^ 2 > 0 := by nlinarith
    have h2 : 3 * (1 + β ^ 2) - 2 * (1 + β + β ^ 2) = (1 - β) ^ 2 := by ring
    nlinarith [ht1, h1, h2, sq_pos_of_pos (show 0 < 1 - β by dsimp only [β]; linarith)]
  have hcontra1 : 2 * (1 + β + β ^ 2) * lam < 3 * (1 + β ^ 2) := by
    nlinarith [hquad, h3yAy, hyGy, hS2_coeff, hS2_pos]
  have hcontra2 : 3 * (1 + β ^ 2) ≤ 2 * (1 + β + β ^ 2) * (3 * α) := by
    have hid : 2 * (1 + β + β ^ 2) * (3 * α) - 3 * (1 + β ^ 2) =
        3 * (2 * α ^ 3 - 7 * α ^ 2 + 8 * α - 2) := by dsimp only [β]; ring
    linarith
  have hcoeff_pos : 0 < 1 + β + β ^ 2 := by nlinarith
  nlinarith [hcontra1, hcontra2, hlam_ge, hcoeff_pos]

/-- **Theorem v5-B1(1a) — Weighted `v(A) < α` bound (`t = 0`).** -/
theorem cohomological_weighted_adj_lt_alpha (α : ℝ)
    (hα_lo : 1 / 3 < α) (hα_hi : α < 1 / 2)
    (hpoly : 0 ≤ 2 * α ^ 3 - 7 * α ^ 2 + 8 * α - 2) :
    ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedTriangle →
      ∀ (x : Fin n → ℝ), (∀ i : Fin n, 0 ≤ x i) → (∑ i : Fin n, x i = 1) →
        ∃ i : Fin n, ∑ j ∈ D.outNbrs i, x j < α := by
  intro n hn D hnt x hx_nn hx_sum
  obtain ⟨i, hi⟩ := cohomological_weighted_tI_add_3A_lt 0 α le_rfl zero_le_one
    hα_lo hα_hi hpoly n hn D hnt x hx_nn hx_sum
  exact ⟨i, by linarith⟩

/-- **Theorem v5-B1(1b) — Weighted `v(I + 3A) < 3α` bound (`t = 1`).** -/
theorem cohomological_weighted_I_add_3A_lt (α : ℝ)
    (hα_lo : 1 / 3 < α) (hα_hi : α < 1 / 2)
    (hpoly : 0 ≤ 2 * α ^ 3 - 7 * α ^ 2 + 8 * α - 2) :
    ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedTriangle →
      ∀ (x : Fin n → ℝ), (∀ i : Fin n, 0 ≤ x i) → (∑ i : Fin n, x i = 1) →
        ∃ i : Fin n, x i + 3 * ∑ j ∈ D.outNbrs i, x j < 3 * α := by
  intro n hn D hnt x hx_nn hx_sum
  obtain ⟨i, hi⟩ := cohomological_weighted_tI_add_3A_lt 1 α zero_le_one le_rfl
    hα_lo hα_hi hpoly n hn D hnt x hx_nn hx_sum
  exact ⟨i, by linarith⟩

lemma alpha_star_0342701894_poly_nonneg :
    (0 : ℝ) ≤ 2 * (342701894 / 1000000000 : ℝ) ^ 3 -
      7 * (342701894 / 1000000000 : ℝ) ^ 2 +
      8 * (342701894 / 1000000000 : ℝ) - 2 := by
  norm_num

/-- **Theorem v5-B1(1c) — Unconditional Cohomological `0.342701894` World-Record `CH(3)` Bound:**
    Zero flag algebras, zero SDPs, zero saturation/primality hypotheses! -/
theorem literal_CH3_0342701894 :
    ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedTriangle →
      ∃ v : Fin n, ((D.outNbrs v).card : ℝ) < (342701894 / 1000000000 : ℝ) * n - 1 / 3 := by
  intro n hn D hnt
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨v, hv⟩ := cohomological_weighted_I_add_3A_lt (342701894 / 1000000000)
    (by norm_num) (by norm_num) alpha_star_0342701894_poly_nonneg n hn D hnt
    (fun _ => (1 : ℝ) / n) (fun _ => by positivity)
    (by simp [ne_of_gt hnR])
  refine ⟨v, ?_⟩
  simp only [Finset.sum_const, nsmul_eq_mul] at hv
  have hmul := mul_lt_mul_of_pos_right hv hnR
  have hne : (n : ℝ) ≠ 0 := ne_of_gt hnR
  field_simp [hne] at hmul
  linarith

/-! ### Part C — Theorems v4-A1 (`SatD = 1`), v5-C1, v5-A1, and v4-B2 -/

private lemma gap_disconnected_side_independent {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle) (hSat : IsSaturatedTF D) (hPrime : IsPrimeDigraph D)
    (hNoInDom : ∀ u v : Fin n, u ≠ v → ¬(D.inNbrs u ⊆ D.inNbrs v))
    (A : Finset (Fin n)) (_hA_ne : A.Nonempty) (hA_ne_u : A ≠ Finset.univ)
    (hNoGap : ∀ u ∈ A, ∀ v ∉ A, D.isGap u v = false) :
    ∀ u ∈ A, ∀ u' ∈ A, D.adj u u' = false := by
  intro u1 hu1 u2 hu2
  by_contra hne
  have h12 : D.adj u1 u2 = true := Bool.eq_true_of_not_eq_false hne
  let A' : Finset (Fin n) := A.filter fun u => ∃ u' ∈ A, D.adj u u' = true ∨ D.adj u' u = true
  have hA'_ne : A'.Nonempty := ⟨u1, Finset.mem_filter.mpr ⟨hu1, u2, hu2, Or.inl h12⟩⟩
  let step (x y : Fin n) : Prop := x ∈ A ∧ y ∈ A ∧ D.adj x y = true
  let Reach := Relation.ReflTransGen step
  have hmono_step : ∀ x y : Fin n, step x y → ∀ v ∉ A, D.adj v x = true → D.adj v y = true := by
    intro x y ⟨_, hyA, hxy⟩ v hvA hvx
    have hng := hNoGap y hyA v hvA
    have hvy_ne : y ≠ v := fun h => hvA (h ▸ hyA)
    by_cases hy_v : D.adj y v = true
    · exact absurd ⟨x, y, v, hxy, hy_v, hvx⟩ hfree
    · cases hvy : D.adj v y
      · exfalso
        have : D.isGap y v = true := (D.isGap_eq_true_iff y v).mpr
          ⟨hvy_ne, Bool.eq_false_iff.mpr hy_v, hvy⟩
        rw [hng] at this; exact Bool.false_ne_true this
      · rfl
  have hmono : ∀ a b : Fin n, Reach a b → ∀ v ∉ A, D.adj v a = true → D.adj v b = true := by
    intro a b hr
    induction hr with
    | refl => exact fun _ _ h => h
    | tail _ hst ih => exact fun v hv h => hmono_step _ _ hst v hv (ih v hv h)
  classical
  let anc (u : Fin n) : Finset (Fin n) := A'.filter fun x => Reach x u
  obtain ⟨u0, hu0A', hu0_min⟩ := Finset.exists_min_image A' (fun u => (anc u).card) hA'_ne
  let S : Finset (Fin n) := anc u0
  have hu0S : u0 ∈ S := Finset.mem_filter.mpr ⟨hu0A', Relation.ReflTransGen.refl⟩
  have hS_sub_A : S ⊆ A := fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have hS_back : ∀ x ∈ A, ∀ y ∈ S, D.adj x y = true → x ∈ S := fun x hxA y hyS hxy => by
    have hyA : y ∈ A := hS_sub_A hyS
    have hxA' : x ∈ A' := Finset.mem_filter.mpr ⟨hxA, y, hyA, Or.inl hxy⟩
    exact Finset.mem_filter.mpr ⟨hxA', Relation.ReflTransGen.head ⟨hxA, hyA, hxy⟩
      (Finset.mem_filter.mp hyS).2⟩
  have hS_scc : ∀ a ∈ S, ∀ b ∈ S, Reach a b := fun a haS b hbS => by
    have hanc_b_sub : anc b ⊆ S := fun x hx =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
        (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hbS).2⟩
    have hanc_b_eq : anc b = S :=
      Finset.eq_of_subset_of_card_le hanc_b_sub (hu0_min b (Finset.mem_filter.mp hbS).1)
    have hmem : a ∈ anc b := hanc_b_eq.symm ▸ haS
    exact (Finset.mem_filter.mp hmem).2
  have hS_ext : ∀ a ∈ S, ∀ b ∈ S, ∀ v ∉ A, D.adj v a = D.adj v b ∧ D.adj a v = D.adj b v := by
    intro a haS b hbS v hvA
    have hin : D.adj v a = D.adj v b := Bool.eq_iff_iff.mpr
      ⟨hmono a b (hS_scc a haS b hbS) v hvA, hmono b a (hS_scc b hbS a haS) v hvA⟩
    have hflip : ∀ u ∈ A, D.adj u v = !D.adj v u := fun u huA => by
      have hng := hNoGap u huA v hvA
      have hne : u ≠ v := fun h => hvA (h ▸ huA)
      cases h1 : D.adj u v <;> cases h2 : D.adj v u
      · exfalso
        have := (D.isGap_eq_true_iff u v).mpr ⟨hne, h1, h2⟩
        rw [hng] at this; exact Bool.false_ne_true this
      · rfl
      · rfl
      · exfalso; rw [D.antisymm u v h1] at h2; exact Bool.false_ne_true h2
    exact ⟨hin, by rw [hflip a (hS_sub_A haS), hflip b (hS_sub_A hbS), hin]⟩
  have hS_card1 : S.card = 1 := by
    by_contra hne1
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨u0, hu0S⟩
    have hge2 : 2 ≤ S.card := by omega
    have hlt_n : S.card < n := by
      have hA_lt : A.card < n := by
        have hle : A.card ≤ n := (Finset.card_le_univ A).trans_eq (by simp)
        exact lt_of_le_of_ne hle fun heq => hA_ne_u (Finset.eq_univ_of_card A (by simpa using heq))
      exact lt_of_le_of_lt (Finset.card_le_card hS_sub_A) hA_lt
    obtain ⟨z, hzS, a, haS, b, hbS, hdiff⟩ := hPrime S hge2 hlt_n
    have hzA : z ∈ A := by
      by_contra hz_not_A
      have ⟨h1, h2⟩ := hS_ext a haS b hbS z hz_not_A
      exact hdiff.elim (fun h => h h1) (fun h => h h2)
    have hza : D.adj z a = false := by
      cases h : D.adj z a with
      | false => rfl
      | true => exact absurd (hS_back z hzA a haS h) hzS
    have hzb : D.adj z b = false := by
      cases h : D.adj z b with
      | false => rfl
      | true => exact absurd (hS_back z hzA b hbS h) hzS
    have hout_diff : D.adj a z ≠ D.adj b z := hdiff.elim (fun h => absurd (hza.trans hzb.symm) h) id
    have hcontra_case : ∀ x ∈ S, ∀ y ∈ S, D.adj x z = true → D.adj y z = false → D.adj z y = false → False := by
      intro x hxS y hyS hxz hyz hzy
      have hne_zy : z ≠ y := fun h => hzS (h ▸ hyS)
      have hsec := hSat z y hne_zy hzy hyz
      obtain ⟨w, hw_out, hwy⟩ := (Finset.mem_filter.mp hsec).2.2.2.2
      have hzw : D.adj z w = true := (Finset.mem_filter.mp hw_out).2
      have hw_not_A : w ∉ A := fun hwA => hzS (hS_back z hzA w (hS_back w hwA y hyS hwy) hzw)
      have hwx : D.adj w x = true := by
        rw [(hS_ext y hyS x hxS w hw_not_A).1.symm]; exact hwy
      exact hfree ⟨x, z, w, hxz, hzw, hwx⟩
    cases h1 : D.adj a z <;> cases h2 : D.adj b z
    · rw [h1, h2] at hout_diff; exact hout_diff rfl
    · exact hcontra_case b hbS a haS h2 h1 hza
    · exact hcontra_case a haS b hbS h1 h2 hzb
    · rw [h1, h2] at hout_diff; exact hout_diff rfl
  have hS_eq : S = {u0} := by
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hS_card1
    have : u0 = v := Finset.mem_singleton.mp (hv ▸ hu0S)
    rwa [← this] at hv
  obtain ⟨u', hu'A, hor⟩ := (Finset.mem_filter.mp hu0A').2
  have h0_u' : D.adj u0 u' = true := by
    rcases hor with h | h
    · exact h
    · exfalso
      have : u' ∈ ({u0} : Finset (Fin n)) := hS_eq ▸ hS_back u' hu'A u0 hu0S h
      rw [Finset.mem_singleton.mp this, D.irrefl] at h
      exact Bool.false_ne_true h
  have hne_0u' : u0 ≠ u' := fun h => by
    rw [h, D.irrefl] at h0_u'; exact Bool.false_ne_true h0_u'
  have hsub : D.inNbrs u0 ⊆ D.inNbrs u' := fun v hv => by
    have hvu0 : D.adj v u0 = true := (Finset.mem_filter.mp hv).2
    have hv_not_A : v ∉ A := fun hvA => by
      have : v ∈ ({u0} : Finset (Fin n)) := hS_eq ▸ hS_back v hvA u0 hu0S hvu0
      rw [Finset.mem_singleton.mp this, D.irrefl] at hvu0
      exact Bool.false_ne_true hvu0
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, hmono_step u0 u' ⟨hS_sub_A hu0S, hu'A, h0_u'⟩ v hv_not_A hvu0⟩
  exact hNoInDom u0 u' hne_0u' hsub

/-- **Theorem v4-A1 (Gap-Disconnected Digraphs Are Bipartite & Transitive-Triple-Free):** -/
theorem gap_disconnected_implies_bipartite_and_TT_free {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle) (hSat : IsSaturatedTF D) (hPrime : IsPrimeDigraph D)
    (hNoInDom : ∀ u v : Fin n, u ≠ v → ¬(D.inNbrs u ⊆ D.inNbrs v))
    (V1 : Finset (Fin n)) (hV1_ne : V1.Nonempty) (hV1_ne_u : V1 ≠ Finset.univ)
    (hNoGap : ∀ u ∈ V1, ∀ v ∉ V1, D.isGap u v = false) :
    (∀ u ∈ V1, ∀ u' ∈ V1, D.adj u u' = false) ∧
    (∀ v ∈ V1ᶜ, ∀ v' ∈ V1ᶜ, D.adj v v' = false) ∧
    (∀ a b c : Fin n, D.adj a b = true → D.adj b c = true → D.adj a c = false) := by
  have hV2_ne : V1ᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he
    exact hV1_ne_u (by rwa [Finset.compl_eq_empty_iff] at he)
  have hV2_ne_u : V1ᶜ ≠ Finset.univ := fun he => by
    obtain ⟨u, hu⟩ := hV1_ne
    have : u ∈ V1ᶜ := he ▸ Finset.mem_univ u
    exact (Finset.mem_compl.mp this) hu
  have hNoGap2 : ∀ v ∈ V1ᶜ, ∀ u ∉ V1ᶜ, D.isGap v u = false := fun v hv u hu => by
    rw [D.isGap_symm]
    exact hNoGap u (by simpa using hu) v (Finset.mem_compl.mp hv)
  have h1 := gap_disconnected_side_independent D hfree hSat hPrime hNoInDom V1 hV1_ne hV1_ne_u hNoGap
  have h2 := gap_disconnected_side_independent D hfree hSat hPrime hNoInDom V1ᶜ hV2_ne hV2_ne_u hNoGap2
  refine ⟨h1, h2, fun a b c hab hbc => ?_⟩
  by_cases ha : a ∈ V1
  · have hb : b ∈ V1ᶜ := Finset.mem_compl.mpr fun hb1 => by
      rw [h1 a ha b hb1] at hab; exact Bool.false_ne_true hab
    have hc : c ∈ V1 := by
      by_contra hc1
      rw [h2 b hb c (Finset.mem_compl.mpr hc1)] at hbc; exact Bool.false_ne_true hbc
    exact h1 a ha c hc
  · have ha2 : a ∈ V1ᶜ := Finset.mem_compl.mpr ha
    have hb1 : b ∈ V1 := by
      by_contra hb
      rw [h2 a ha2 b (Finset.mem_compl.mpr hb)] at hab; exact Bool.false_ne_true hab
    have hc2 : c ∈ V1ᶜ := Finset.mem_compl.mpr fun hc1 => by
      rw [h1 b hb1 c hc1] at hbc; exact Bool.false_ne_true hbc
    exact h2 a ha2 c hc2

/-- **Theorem v4-A1 Corollary (`SatD = 1` on Every `SaturatedPrimeMinimalCH3CE`):**
    The undirected gap graph of every minimal prime saturated weighted `CH(3)` counterexample
    is connected! -/
theorem minimal_prime_saturated_CH3_CE_gap_connected {n : ℕ}
    {D : OrientedDigraph n} {p : Fin n → ℝ}
    (h : SaturatedPrimeMinimalCH3CE n D p) :
    ∀ V1 : Finset (Fin n), V1.Nonempty → V1 ≠ Finset.univ →
      ∃ u ∈ V1, ∃ v ∉ V1, D.isGap u v = true := by
  intro V1 hV1_ne hV1_ne_u
  by_contra hno
  push Not at hno
  have hNoGap : ∀ u ∈ V1, ∀ v ∉ V1, D.isGap u v = false :=
    fun u hu v hv => Bool.eq_false_iff.mpr (hno u hu v hv)
  have hNoInDom := minimal_weighted_CE_no_in_domination h.1
  have ⟨_, _, htf⟩ := gap_disconnected_implies_bipartite_and_TT_free D h.1.1.2.1 h.2.1 h.2.2.1
    hNoInDom V1 hV1_ne hV1_ne_u hNoGap
  have hP_pos : 0 < ∑ i : Fin n, p i :=
    Finset.sum_pos (fun i _ => h.1.1.2.2.1 i) ⟨⟨0, h.1.1.1⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := no_transitive_triple_TF_weighted_CH3 D h.1.1.2.1 htf
    (fun j => p j / ∑ k : Fin n, p k)
    (fun j => div_nonneg (le_of_lt (h.1.1.2.2.1 j)) (le_of_lt hP_pos))
    (by rw [← Finset.sum_div, div_self (ne_of_gt hP_pos)])
  simp_rw [← Finset.sum_div] at hi
  have hmul := mul_le_mul_of_nonneg_right hi (le_of_lt hP_pos)
  have hpne := ne_of_gt hP_pos
  field_simp [hpne] at hmul
  linarith [h.1.1.2.2.2.1 i, h.1.1.2.2.2.2]

/-- Pure left-summand cohomology `H¹_L ⊆ H¹(C^bullet)` (Theorem v5-C1). -/
abbrev gapComplexH1L {n : ℕ} (D : OrientedDigraph n) (a b c d : Fin n → ℕ) {𝔽 : Type*} [CommRing 𝔽]
    (U : BlockMat D.adj c a 𝔽) (V : BlockMat D.adj b d 𝔽) :
    Submodule 𝔽 (gapComplexH1 D a b c d U V) :=
  (((LinearMap.ker (rightAdjMap4 D b c d V)).prod (⊥ : Submodule 𝔽 (BlockMat D.isGap a d 𝔽))).comap
      (LinearMap.ker (gapComplexD1 D a b c d U V)).subtype).map
    ((LinearMap.range (gapComplexD0 D a b c d U V)).comap
      (LinearMap.ker (gapComplexD1 D a b c d U V)).subtype).mkQ

/-- Pure right-summand cohomology `H¹_R ⊆ H¹(C^bullet)` (Theorem v5-C1). -/
abbrev gapComplexH1R {n : ℕ} (D : OrientedDigraph n) (a b c d : Fin n → ℕ) {𝔽 : Type*} [CommRing 𝔽]
    (U : BlockMat D.adj c a 𝔽) (V : BlockMat D.adj b d 𝔽) :
    Submodule 𝔽 (gapComplexH1 D a b c d U V) :=
  (((⊥ : Submodule 𝔽 (BlockMat D.isGap c b 𝔽)).prod (LinearMap.ker (leftAdjMap4 D a c d U))).comap
      (LinearMap.ker (gapComplexD1 D a b c d U V)).subtype).map
    ((LinearMap.range (gapComplexD0 D a b c d U V)).comap
      (LinearMap.ker (gapComplexD1 D a b c d U V)).subtype).mkQ

/-- Coupled cohomology quotient `H¹_coup = H¹ / (H¹_L + H¹_R)` (Theorem v5-C1). -/
abbrev gapComplexH1Coup {n : ℕ} (D : OrientedDigraph n) (a b c d : Fin n → ℕ) {𝔽 : Type*} [CommRing 𝔽]
    (U : BlockMat D.adj c a 𝔽) (V : BlockMat D.adj b d 𝔽) :=
  gapComplexH1 D a b c d U V ⧸ (gapComplexH1L D a b c d U V ⊔ gapComplexH1R D a b c d U V)

private lemma finrank_map_mkQ_eq {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    [FiniteDimensional 𝔽 V] (A B : Submodule 𝔽 V) :
    Module.finrank 𝔽 (A.map B.mkQ) + Module.finrank 𝔽 (A ⊓ B : Submodule 𝔽 V) =
      Module.finrank 𝔽 A := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (B.mkQ.domRestrict A)
  have hrng : LinearMap.range (B.mkQ.domRestrict A) = A.map B.mkQ := by
    ext q; simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map,
      Subtype.exists]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
  have hker_eq : (LinearMap.ker (B.mkQ.domRestrict A)).map A.subtype = A ⊓ B := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_inf,
      Submodule.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨a, ha, hb, hax⟩ => hax ▸ ⟨ha, hb⟩, fun ⟨ha, hb⟩ => ⟨x, ha, hb, rfl⟩⟩
  have hker_dim : Module.finrank 𝔽 (LinearMap.ker (B.mkQ.domRestrict A)) =
      Module.finrank 𝔽 (A ⊓ B : Submodule 𝔽 V) := by
    rw [← hker_eq]; exact (Submodule.finrank_map_subtype_eq A _).symm
  rw [hrng, hker_dim] at hrn; exact hrn

/-- **Theorem v5-C1 (Exact 4-Term Pure/Coupled `H¹` Filtration Identities):** -/
theorem pure_coupled_H1_filtration {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle) (a b c d : Fin n → ℕ) {𝔽 : Type*} [Field 𝔽]
    (U : BlockMat D.adj c a 𝔽) (V : BlockMat D.adj b d 𝔽) :
    let gAD : ℕ := ∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then a i * d j else 0
    let gBC : ℕ := ∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then b i * c j else 0
    let r1 := Module.finrank 𝔽 (LinearMap.range (rightGapMap4 D a b d V))
    let l1 := Module.finrank 𝔽 (LinearMap.range (leftGapMap4 D a b c U))
    let r2 := Module.finrank 𝔽 (LinearMap.range (rightGapMap4 D d c a U))
    let l2 := Module.finrank 𝔽 (LinearMap.range (leftGapMap4 D d c b V))
    let k1 := Module.finrank 𝔽 (LinearMap.range (stackedGapMap4 D a b c d U V))
    let k2 := Module.finrank 𝔽 (LinearMap.range (stackedGapMap4 D d c b a V U))
    let t1 := Module.finrank 𝔽 (LinearMap.range
      ((rightAdjMap4 D b c d V).comp (leftGapMap4 D a b c U)))
    let hL := Module.finrank 𝔽 (gapComplexH1L D a b c d U V)
    let hR := Module.finrank 𝔽 (gapComplexH1R D a b c d U V)
    let hInt := Module.finrank 𝔽 (gapComplexH1L D a b c d U V ⊓ gapComplexH1R D a b c d U V :
      Submodule 𝔽 (gapComplexH1 D a b c d U V))
    let hCoup := Module.finrank 𝔽 (gapComplexH1Coup D a b c d U V)
    hL + l2 + k1 = gBC + r1 ∧
    hR + r2 + k1 = gAD + l1 ∧
    hInt + t1 + k1 = r1 + l1 ∧
    hCoup + t1 + k2 = r2 + l2 := by
  intro gAD gBC r1 l1 r2 l2 k1 k2 t1 hL hR hInt hCoup
  let L1 := leftGapMap4 D a b c U
  let R1 := rightGapMap4 D a b d V
  let Lt1 := leftAdjMap4 D a c d U
  let Rt1 := rightAdjMap4 D b c d V
  let d0 := gapComplexD0 D a b c d U V
  let d1 := gapComplexD1 D a b c d U V
  let K1 := stackedGapMap4 D a b c d U V
  let S1 := Rt1.comp L1
  have hfac : S1 = Lt1.comp R1 := sandwich_double_factorization4 D hfree a b c d U V
  have hd0_sub : LinearMap.range d0 ≤ LinearMap.ker d1 := by
    rintro _ ⟨X, rfl⟩
    change (d1.comp d0) X = 0
    rw [gapComplex_d1_comp_d0 D hfree a b c d U V]; rfl
  let Z := LinearMap.ker d1
  let B := (LinearMap.range d0).comap Z.subtype
  let AL0 : Submodule 𝔽 (BlockMat D.isGap c b 𝔽 × BlockMat D.isGap a d 𝔽) :=
    (LinearMap.ker Rt1).prod ⊥
  let AR0 : Submodule 𝔽 (BlockMat D.isGap c b 𝔽 × BlockMat D.isGap a d 𝔽) :=
    (⊥ : Submodule 𝔽 _).prod (LinearMap.ker Lt1)
  have hAL0_sub : AL0 ≤ Z := by
    rintro ⟨z1, z2⟩ ⟨hz1, hz2⟩
    have hz20 : z2 = 0 := hz2
    change Rt1 z1 + Lt1 z2 = 0
    rw [hz1, hz20, map_zero, add_zero]
  have hAR0_sub : AR0 ≤ Z := by
    rintro ⟨z1, z2⟩ ⟨hz1, hz2⟩
    have hz10 : z1 = 0 := hz1
    change Rt1 z1 + Lt1 z2 = 0
    rw [hz10, hz2, map_zero, zero_add]
  let AL := AL0.comap Z.subtype
  let AR := AR0.comap Z.subtype
  have hcomap_dim : ∀ P : Submodule 𝔽 _, P ≤ Z →
      Module.finrank 𝔽 (P.comap Z.subtype) = Module.finrank 𝔽 P := fun P hP => by
    have hm : (P.comap Z.subtype).map Z.subtype = P := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hP]
    rw [← Submodule.finrank_map_subtype_eq Z (P.comap Z.subtype), hm]
  have hdim_range_d0 : Module.finrank 𝔽 (LinearMap.range d0) = k1 :=
    gapComplex_finrank_range_d0_eq_K1 D a b c d U V
  have hker_d0_eq_K1 : LinearMap.ker d0 = LinearMap.ker K1 := by
    ext X
    simp only [LinearMap.mem_ker]
    change (L1 X, -R1 X) = (0, 0) ↔ (L1 X, R1 X) = (0, 0)
    simp
  have hdim_d0_kerR1 : Module.finrank 𝔽 (AL0 ⊓ LinearMap.range d0 : Submodule 𝔽 _) + r1 = k1 := by
    have heq_sub : AL0 ⊓ LinearMap.range d0 = (LinearMap.ker R1).map d0 := by
      ext ⟨z1, z2⟩; constructor
      · rintro ⟨⟨hz1, hz2⟩, ⟨X, hX⟩⟩
        have hLX : L1 X = z1 := congrArg Prod.fst hX
        have hRX : -R1 X = z2 := congrArg Prod.snd hX
        have hz20 : z2 = 0 := hz2
        exact ⟨X, neg_eq_zero.mp (hRX.trans hz20), hX⟩
      · rintro ⟨X, hRX, hX⟩
        rw [← hX]
        refine ⟨⟨?_, by change -R1 X = 0; rw [hRX, neg_zero]⟩, ⟨X, rfl⟩⟩
        change Rt1 (L1 X) = 0
        have := LinearMap.congr_fun hfac X
        change Rt1 (L1 X) = Lt1 (R1 X) at this
        rw [this, hRX, map_zero]
    rw [heq_sub]
    let π2 := (LinearMap.snd 𝔽 (BlockMat D.isGap c b 𝔽) (BlockMat D.isGap a d 𝔽)).domRestrict
      (LinearMap.range d0)
    have hπ2_rng : LinearMap.range π2 = LinearMap.range R1 := by
      ext y; constructor
      · rintro ⟨⟨_, ⟨X, rfl⟩⟩, rfl⟩
        exact ⟨-X, by change R1 (-X) = -R1 X; exact map_neg R1 X⟩
      · rintro ⟨X, rfl⟩
        exact ⟨⟨d0 (-X), ⟨-X, rfl⟩⟩, by change -R1 (-X) = R1 X; rw [map_neg, neg_neg]⟩
    have hπ2_ker : (LinearMap.ker π2).map (LinearMap.range d0).subtype =
        (LinearMap.ker R1).map d0 := by
      ext ⟨z1, z2⟩; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
        Subtype.exists]
      constructor
      · rintro ⟨⟨z1', z2'⟩, ⟨X, hX⟩, hz20, heq⟩
        have hRX : -R1 X = z2' := congrArg Prod.snd hX
        exact ⟨X, neg_eq_zero.mp (hRX.trans hz20), hX.trans heq⟩
      · rintro ⟨X, hRX, hX⟩
        exact ⟨d0 X, ⟨X, rfl⟩, by change -R1 X = 0; rw [hRX, neg_zero], hX⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker π2
    have hπ2_rng_dim : Module.finrank 𝔽 (LinearMap.range π2) = r1 := by rw [hπ2_rng]
    rw [hπ2_rng_dim, hdim_range_d0, ← (Submodule.finrank_map_subtype_eq (LinearMap.range d0) _),
      hπ2_ker] at hrn
    omega
  have hdim_d0_kerL1 : Module.finrank 𝔽 (AR0 ⊓ LinearMap.range d0 : Submodule 𝔽 _) + l1 = k1 := by
    have heq_sub : AR0 ⊓ LinearMap.range d0 = (LinearMap.ker L1).map d0 := by
      ext ⟨z1, z2⟩; constructor
      · rintro ⟨⟨hz1, hz2⟩, ⟨X, hX⟩⟩
        have hLX : L1 X = z1 := congrArg Prod.fst hX
        have hz10 : z1 = 0 := hz1
        exact ⟨X, hLX.trans hz10, hX⟩
      · rintro ⟨X, hLX, hX⟩
        rw [← hX]
        refine ⟨⟨hLX, ?_⟩, ⟨X, rfl⟩⟩
        change Lt1 (-R1 X) = 0
        rw [map_neg]
        have := LinearMap.congr_fun hfac X
        change Rt1 (L1 X) = Lt1 (R1 X) at this
        rw [← this, hLX, map_zero, neg_zero]
    rw [heq_sub]
    let π1 := (LinearMap.fst 𝔽 (BlockMat D.isGap c b 𝔽) (BlockMat D.isGap a d 𝔽)).domRestrict
      (LinearMap.range d0)
    have hπ1_rng : LinearMap.range π1 = LinearMap.range L1 := by
      ext y; constructor
      · rintro ⟨⟨_, ⟨X, rfl⟩⟩, rfl⟩; exact ⟨X, rfl⟩
      · rintro ⟨X, rfl⟩; exact ⟨⟨d0 X, ⟨X, rfl⟩⟩, rfl⟩
    have hπ1_ker : (LinearMap.ker π1).map (LinearMap.range d0).subtype =
        (LinearMap.ker L1).map d0 := by
      ext ⟨z1, z2⟩; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
        Subtype.exists]
      constructor
      · rintro ⟨⟨z1', z2'⟩, ⟨X, hX⟩, hz10, heq⟩
        have hLX : L1 X = z1' := congrArg Prod.fst hX
        exact ⟨X, hLX.trans hz10, hX.trans heq⟩
      · rintro ⟨X, hLX, hX⟩
        exact ⟨d0 X, ⟨X, rfl⟩, hLX, hX⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker π1
    have hπ1_rng_dim : Module.finrank 𝔽 (LinearMap.range π1) = l1 := by rw [hπ1_rng]
    rw [hπ1_rng_dim, hdim_range_d0, ← (Submodule.finrank_map_subtype_eq (LinearMap.range d0) _),
      hπ1_ker] at hrn
    omega
  have hdim_d0_kerS1 :
      Module.finrank 𝔽 ((AL0 ⊔ AR0) ⊓ LinearMap.range d0 : Submodule 𝔽 _) + t1 = k1 := by
    have heq_sub : (AL0 ⊔ AR0) ⊓ LinearMap.range d0 = (LinearMap.ker S1).map d0 := by
      ext ⟨z1, z2⟩; constructor
      · rintro ⟨hmem, ⟨X, hX⟩⟩
        obtain ⟨⟨a1, a2⟩, ⟨ha1, ha2⟩, ⟨b1, b2⟩, ⟨hb1, hb2⟩, hab⟩ := Submodule.mem_sup.mp hmem
        have h1 : a1 + b1 = z1 := congrArg Prod.fst hab
        have h2 : a2 + b2 = z2 := congrArg Prod.snd hab
        have ha20 : a2 = 0 := ha2
        have hb10 : b1 = 0 := hb1
        have hz1 : z1 ∈ LinearMap.ker Rt1 := by rwa [← h1, hb10, add_zero]
        have hLX : L1 X = z1 := congrArg Prod.fst hX
        exact ⟨X, by change Rt1 (L1 X) = 0; rw [hLX]; exact hz1, hX⟩
      · rintro ⟨X, hSX, hX⟩
        rw [← hX]
        have h1 : L1 X ∈ LinearMap.ker Rt1 := hSX
        have h2 : -R1 X ∈ LinearMap.ker Lt1 := by
          change Lt1 (-R1 X) = 0
          rw [map_neg]
          have := LinearMap.congr_fun hfac X
          change Rt1 (L1 X) = Lt1 (R1 X) at this
          rw [← this, h1, neg_zero]
        refine ⟨Submodule.mem_sup.mpr ⟨(L1 X, 0), ⟨h1, rfl⟩, (0, -R1 X), ⟨rfl, h2⟩,
          Prod.ext (add_zero _) (zero_add _)⟩, ⟨X, rfl⟩⟩
    rw [heq_sub]
    let πS := (Rt1.comp (LinearMap.fst 𝔽 _ _)).domRestrict (LinearMap.range d0)
    have hπS_rng : LinearMap.range πS = LinearMap.range S1 := by
      ext y; constructor
      · rintro ⟨⟨_, ⟨X, rfl⟩⟩, rfl⟩; exact ⟨X, rfl⟩
      · rintro ⟨X, rfl⟩; exact ⟨⟨d0 X, ⟨X, rfl⟩⟩, rfl⟩
    have hπS_ker : (LinearMap.ker πS).map (LinearMap.range d0).subtype =
        (LinearMap.ker S1).map d0 := by
      ext ⟨z1, z2⟩; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
        Subtype.exists]
      constructor
      · rintro ⟨⟨z1', z2'⟩, ⟨X, hX⟩, hz10, heq⟩
        have hLX : L1 X = z1' := congrArg Prod.fst hX
        exact ⟨X, by change Rt1 (L1 X) = 0; rw [hLX]; exact hz10, hX.trans heq⟩
      · rintro ⟨X, hSX, hX⟩
        exact ⟨d0 X, ⟨X, rfl⟩, hSX, hX⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker πS
    have hπS_rng_dim : Module.finrank 𝔽 (LinearMap.range πS) = t1 := by rw [hπS_rng]
    rw [hπS_rng_dim, hdim_range_d0, ← (Submodule.finrank_map_subtype_eq (LinearMap.range d0) _),
      hπS_ker] at hrn
    omega
  have hAL_dim : Module.finrank 𝔽 AL + l2 = gBC := by
    rw [hcomap_dim AL0 hAL0_sub]
    have hp : Module.finrank 𝔽 AL0 = Module.finrank 𝔽 (LinearMap.ker Rt1) := by
      let e : AL0 ≃ₗ[𝔽] LinearMap.ker Rt1 :=
        { toFun := fun z => ⟨z.1.1, z.2.1⟩
          invFun := fun z => ⟨(z.1, 0), ⟨z.2, rfl⟩⟩
          left_inv := fun ⟨⟨z1, z2⟩, ⟨_, hz2⟩⟩ => Subtype.ext (Prod.ext rfl (Eq.symm hz2))
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    rw [hp]
    have hrn := LinearMap.finrank_range_add_finrank_ker Rt1
    rw [finrank_BlockMat, gapCount_weighted_symm D b c,
      finrank_range_rightAdjMap4_eq_leftGapMap4 D b c d V] at hrn
    omega
  have hAR_dim : Module.finrank 𝔽 AR + r2 = gAD := by
    rw [hcomap_dim AR0 hAR0_sub]
    have hp : Module.finrank 𝔽 AR0 = Module.finrank 𝔽 (LinearMap.ker Lt1) := by
      let e : AR0 ≃ₗ[𝔽] LinearMap.ker Lt1 :=
        { toFun := fun z => ⟨z.1.2, z.2.2⟩
          invFun := fun z => ⟨(0, z.1), ⟨rfl, z.2⟩⟩
          left_inv := fun ⟨⟨z1, z2⟩, ⟨hz1, _⟩⟩ => Subtype.ext (Prod.ext (Eq.symm hz1) rfl)
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    rw [hp]
    have hrn := LinearMap.finrank_range_add_finrank_ker Lt1
    rw [finrank_BlockMat, finrank_range_leftAdjMap4_eq_rightGapMap4 D a c d U] at hrn
    omega
  have hAL_B : Module.finrank 𝔽 (AL ⊓ B : Submodule 𝔽 Z) =
      Module.finrank 𝔽 (AL0 ⊓ LinearMap.range d0 : Submodule 𝔽 _) := by
    have : AL ⊓ B = (AL0 ⊓ LinearMap.range d0).comap Z.subtype := rfl
    rw [this]; exact hcomap_dim _ (inf_le_of_left_le hAL0_sub)
  have hAR_B : Module.finrank 𝔽 (AR ⊓ B : Submodule 𝔽 Z) =
      Module.finrank 𝔽 (AR0 ⊓ LinearMap.range d0 : Submodule 𝔽 _) := by
    have : AR ⊓ B = (AR0 ⊓ LinearMap.range d0).comap Z.subtype := rfl
    rw [this]; exact hcomap_dim _ (inf_le_of_left_le hAR0_sub)
  have hSup_B : Module.finrank 𝔽 ((AL ⊔ AR) ⊓ B : Submodule 𝔽 Z) =
      Module.finrank 𝔽 ((AL0 ⊔ AR0) ⊓ LinearMap.range d0 : Submodule 𝔽 _) := by
    have hsup_c : (AL ⊔ AR : Submodule 𝔽 Z) = (AL0 ⊔ AR0).comap Z.subtype := by
      ext z; simp only [Submodule.mem_sup, Submodule.mem_comap, AL, AR]
      constructor
      · rintro ⟨a, ha, b, hb, hab⟩
        exact ⟨a.1, ha, b.1, hb, congrArg Subtype.val hab⟩
      · rintro ⟨a, ha, b, hb, hab⟩
        exact ⟨⟨a, hAL0_sub ha⟩, ha, ⟨b, hAR0_sub hb⟩, hb, Subtype.ext hab⟩
    have : (AL ⊔ AR) ⊓ B = ((AL0 ⊔ AR0) ⊓ LinearMap.range d0).comap Z.subtype := by
      rw [hsup_c]; rfl
    rw [this]; exact hcomap_dim _ (inf_le_of_left_le (sup_le hAL0_sub hAR0_sub))
  have hhL : hL + l2 + k1 = gBC + r1 := by
    have hm := finrank_map_mkQ_eq AL B
    change hL + Module.finrank 𝔽 (AL ⊓ B : Submodule 𝔽 Z) = Module.finrank 𝔽 AL at hm
    rw [hAL_B] at hm; omega
  have hhR : hR + r2 + k1 = gAD + l1 := by
    have hm := finrank_map_mkQ_eq AR B
    change hR + Module.finrank 𝔽 (AR ⊓ B : Submodule 𝔽 Z) = Module.finrank 𝔽 AR at hm
    rw [hAR_B] at hm; omega
  have hhSup_eq : Module.finrank 𝔽 (gapComplexH1L D a b c d U V ⊔ gapComplexH1R D a b c d U V :
      Submodule 𝔽 (gapComplexH1 D a b c d U V)) +
      Module.finrank 𝔽 ((AL0 ⊔ AR0) ⊓ LinearMap.range d0 : Submodule 𝔽 _) =
      Module.finrank 𝔽 AL + Module.finrank 𝔽 AR := by
    have hmap_sup : gapComplexH1L D a b c d U V ⊔ gapComplexH1R D a b c d U V =
        (AL ⊔ AR).map B.mkQ := (Submodule.map_sup AL AR B.mkQ).symm
    have hm := finrank_map_mkQ_eq (AL ⊔ AR) B
    rw [← hmap_sup, hSup_B] at hm
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq AL AR
    have hdisj : AL ⊓ AR = ⊥ := by
      ext z; simp only [Submodule.mem_inf, Submodule.mem_bot, AL, AR, AL0, AR0,
        Submodule.mem_comap, Submodule.mem_prod]
      exact ⟨fun ⟨⟨_, h2⟩, ⟨h1, _⟩⟩ => Subtype.ext (Prod.ext h1 h2),
        fun h => by subst h; exact ⟨⟨map_zero _, rfl⟩, ⟨rfl, map_zero _⟩⟩⟩
    rw [hdisj, finrank_bot, add_zero] at hmod
    rw [hmod] at hm
    exact hm
  have hmod_H1 := Submodule.finrank_sup_add_finrank_inf_eq
    (gapComplexH1L D a b c d U V) (gapComplexH1R D a b c d U V)
  change Module.finrank 𝔽 (gapComplexH1L D a b c d U V ⊔ gapComplexH1R D a b c d U V :
      Submodule 𝔽 (gapComplexH1 D a b c d U V)) + hInt = hL + hR at hmod_H1
  have hhInt : hInt + t1 + k1 = r1 + l1 := by
    have h1 := congrArg (· + hInt) hhSup_eq
    have h2 := congrArg (· + Module.finrank 𝔽 ((AL0 ⊔ AR0) ⊓ LinearMap.range d0 : Submodule 𝔽 _)) hmod_H1
    have h3 : (hL + hR) + Module.finrank 𝔽 ((AL0 ⊔ AR0) ⊓ LinearMap.range d0 : Submodule 𝔽 _) =
        (Module.finrank 𝔽 AL + Module.finrank 𝔽 AR) + hInt := by
      linarith [h1, h2]
    omega
  have ⟨_, hH1_eq, _⟩ := four_vector_gap_complex_exact_cohomology D hfree a b c d U V
  have hqCoup := Submodule.finrank_quotient_add_finrank
    (gapComplexH1L D a b c d U V ⊔ gapComplexH1R D a b c d U V)
  change hCoup + Module.finrank 𝔽 (gapComplexH1L D a b c d U V ⊔ gapComplexH1R D a b c d U V :
      Submodule 𝔽 (gapComplexH1 D a b c d U V)) =
      Module.finrank 𝔽 (gapComplexH1 D a b c d U V) at hqCoup
  have hhCoup : hCoup + t1 + k2 = r2 + l2 := by
    have h1 : hCoup + (Module.finrank 𝔽 AL + Module.finrank 𝔽 AR) =
        Module.finrank 𝔽 (gapComplexH1 D a b c d U V) +
        Module.finrank 𝔽 ((AL0 ⊔ AR0) ⊓ LinearMap.range d0 : Submodule 𝔽 _) := by
      linarith [hqCoup, hhSup_eq]
    omega
  exact ⟨hhL, hhR, hhInt, hhCoup⟩

/-- **Theorem v5-C1 (Self-Dual Asymmetric Rank Sharpening):**
    `rk(K_U) ≤ min (r₁ + g_B - l₁) (l₁ + g_A - r₁)` deterministically for every `U`. -/
theorem pure_coupled_H1_asymmetric_rank_bound {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle) (a b : Fin n → ℕ) {𝔽 : Type*} [Field 𝔽]
    (U : BlockMat D.adj b a 𝔽) :
    let gA : ℕ := ∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then a i * a j else 0
    let gB : ℕ := ∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then b i * b j else 0
    let r1 := Module.finrank 𝔽 (LinearMap.range (rightGapMap D a b U))
    let l1 := Module.finrank 𝔽 (LinearMap.range (leftGapMap D a b U))
    let k := Module.finrank 𝔽 (LinearMap.range (stackedGapMap D a b U))
    k ≤ min (r1 + gB - l1) (l1 + gA - r1) ∧
    Module.finrank 𝔽 (gapComplexH1 D a b b a U U) =
      Module.finrank 𝔽 (gapComplexH1L D a b b a U U) +
        Module.finrank 𝔽 (gapComplexH1R D a b b a U U) := by
  intro gA gB r1 l1 k
  have ⟨hhL, hhR, _, _⟩ := pure_coupled_H1_filtration D hfree a b b a U U
  have ⟨_, hH1_eq, _⟩ := four_vector_gap_complex_exact_cohomology D hfree a b b a U U
  have hl_eq : Module.finrank 𝔽 (LinearMap.range (leftGapMap4 D a b b U)) = l1 := rfl
  have hr_eq : Module.finrank 𝔽 (LinearMap.range (rightGapMap4 D a b a U)) = r1 := rfl
  have hk_eq : Module.finrank 𝔽 (LinearMap.range (stackedGapMap4 D a b b a U U)) = k := rfl
  rw [hl_eq, hr_eq, hk_eq] at hhL hhR
  rw [hk_eq] at hH1_eq
  exact ⟨by omega, by omega⟩

/-- **Theorem v5-A1 (Exact Disjoint 1-Arc `hGapExpand` Linear-Form Bound):**
    For any arc `(i, j)` obeying 1-arc `hGapExpand`, the four sets `{i}, {j}, G_j ∩ I_i, G_i ∩ O_j`
    are pairwise disjoint, `s_in + s_out ≤ (Δ_i - Δ_j)/3 + Δ(G_j ∩ I_i) - Δ(G_i ∩ O_j)`, and
    `max s_in 0 * max s_out 0 ≤ (1/4) * (2/9 + |G_j ∩ I_i| + |G_i ∩ O_j|) * ∑ Δ_k²`. -/
theorem disjoint_one_arc_gap_expand_linear_bound {n : ℕ} (D : OrientedDigraph n)
    (p x : Fin n → ℝ) (i j : Fin n) (hij : D.adj i j = true)
    (hOut : 2 * x j + x i ≤ 3 * ∑ w ∈ (D.gapNbrs i).filter (fun w => D.adj j w = true), x w)
    (hIn : 2 * p i + p j ≤ 3 * ∑ u ∈ (D.gapNbrs j).filter (fun u => D.adj u i = true), p u) :
    let Ain : Finset (Fin n) := (D.gapNbrs j).filter fun u => D.adj u i = true
    let Aout : Finset (Fin n) := (D.gapNbrs i).filter fun w => D.adj j w = true
    let Δ : Fin n → ℝ := fun k => p k - x k
    let sIn : ℝ := p i - ∑ u ∈ Ain, x u
    let sOut : ℝ := x j - ∑ w ∈ Aout, p w
    i ≠ j ∧ i ∉ Ain ∧ i ∉ Aout ∧ j ∉ Ain ∧ j ∉ Aout ∧ Disjoint Ain Aout ∧
    sIn + sOut ≤ (Δ i - Δ j) / 3 + (∑ u ∈ Ain, Δ u) - (∑ w ∈ Aout, Δ w) ∧
    max sIn 0 * max sOut 0 ≤
      (1 / 4) * ((2 / 9 : ℝ) + (Ain.card : ℝ) + (Aout.card : ℝ)) * ∑ k : Fin n, (Δ k) ^ 2 := by
  intro Ain Aout Δ sIn sOut
  have hne : i ≠ j := fun h => by
    subst h; rw [D.irrefl] at hij; exact Bool.false_ne_true hij
  have hi_not_Ain : i ∉ Ain := fun h => by
    have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; exact Bool.false_ne_true this
  have hi_not_Aout : i ∉ Aout := fun h => by
    have := ((D.isGap_eq_true_iff i i).mp ((D.isGap_iff_mem_gapNbrs i i).mpr (Finset.mem_filter.mp h).1)).1
    exact this rfl
  have hj_not_Ain : j ∉ Ain := fun h => by
    have := ((D.isGap_eq_true_iff j j).mp ((D.isGap_iff_mem_gapNbrs j j).mpr (Finset.mem_filter.mp h).1)).1
    exact this rfl
  have hj_not_Aout : j ∉ Aout := fun h => by
    have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; exact Bool.false_ne_true this
  have hdisj : Disjoint Ain Aout := Finset.disjoint_left.mpr fun w hw1 hw2 => by
    have hwi : D.adj w i = true := (Finset.mem_filter.mp hw1).2
    have hgiw : D.isGap i w = true := (D.isGap_iff_mem_gapNbrs i w).mpr (Finset.mem_filter.mp hw2).1
    have hwi_f : D.adj w i = false := ((D.isGap_eq_true_iff i w).mp hgiw).2.2
    rw [hwi] at hwi_f; exact Bool.false_ne_true hwi_f.symm
  have hlin : sIn + sOut ≤ (Δ i - Δ j) / 3 + (∑ u ∈ Ain, Δ u) - (∑ w ∈ Aout, Δ w) := by
    have hΔin : ∑ u ∈ Ain, Δ u = (∑ u ∈ Ain, p u) - (∑ u ∈ Ain, x u) := Finset.sum_sub_distrib _ _
    have hΔout : ∑ w ∈ Aout, Δ w = (∑ w ∈ Aout, p w) - (∑ w ∈ Aout, x w) := Finset.sum_sub_distrib _ _
    dsimp only [sIn, sOut, Δ]; linarith
  have hprod : max sIn 0 * max sOut 0 ≤
      (1 / 4) * ((2 / 9 : ℝ) + (Ain.card : ℝ) + (Aout.card : ℝ)) * ∑ k : Fin n, (Δ k) ^ 2 := by
    set R : ℝ := (Δ i - Δ j) / 3 + (∑ u ∈ Ain, Δ u) - (∑ w ∈ Aout, Δ w)
    have hpos_le : max sIn 0 * max sOut 0 ≤ (1 / 4) * (max R 0) ^ 2 := by
      by_cases h1 : 0 ≤ sIn <;> by_cases h2 : 0 ≤ sOut
      · rw [max_eq_left h1, max_eq_left h2, max_eq_left (by linarith)]
        nlinarith [sq_nonneg (sIn - sOut), hlin]
      · rw [max_eq_right (le_of_not_ge h2), mul_zero]; positivity
      · rw [max_eq_right (le_of_not_ge h1), zero_mul]; positivity
      · rw [max_eq_right (le_of_not_ge h1), zero_mul]; positivity
    let c : Fin n → ℝ := fun k =>
      if k = i then 1 / 3
      else if k = j then -(1 / 3)
      else if k ∈ Ain then 1
      else if k ∈ Aout then -1
      else 0
    have hR_eq : R = ∑ k : Fin n, c k * Δ k := by
      have h1 : ∀ k : Fin n, c k * Δ k =
          (if k = i then Δ i / 3 else 0) +
          (if k = j then -(Δ j / 3) else 0) +
          (if k ∈ Ain then Δ k else 0) +
          (if k ∈ Aout then -Δ k else 0) := fun k => by
        dsimp only [c]
        by_cases hki : k = i
        · subst hki; simp [hne, hi_not_Ain, hi_not_Aout]; ring
        · by_cases hkj : k = j
          · subst hkj; simp [hne.symm, hj_not_Ain, hj_not_Aout]; ring
          · by_cases hka : k ∈ Ain
            · have hko : k ∉ Aout := Finset.disjoint_left.mp hdisj hka
              simp [hki, hkj, hka, hko]
            · by_cases hko : k ∈ Aout
              · simp [hki, hkj, hka, hko]
              · simp [hki, hkj, hka, hko]
      simp_rw [h1, Finset.sum_add_distrib]
      have s1 : ∑ k : Fin n, (if k = i then Δ i / 3 else 0) = Δ i / 3 := by simp
      have s2 : ∑ k : Fin n, (if k = j then -(Δ j / 3) else 0) = -(Δ j / 3) := by simp
      have s3 : ∑ k : Fin n, (if k ∈ Ain then Δ k else 0) = ∑ k ∈ Ain, Δ k := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have s4 : ∑ k : Fin n, (if k ∈ Aout then -Δ k else 0) = -(∑ k ∈ Aout, Δ k) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_neg_distrib]
      rw [s1, s2, s3, s4]; dsimp only [R]; ring
    have hc2_eq : ∑ k : Fin n, (c k) ^ 2 = (2 / 9 : ℝ) + (Ain.card : ℝ) + (Aout.card : ℝ) := by
      have h1 : ∀ k : Fin n, (c k) ^ 2 =
          (if k = i then (1 / 9 : ℝ) else 0) +
          (if k = j then (1 / 9 : ℝ) else 0) +
          (if k ∈ Ain then (1 : ℝ) else 0) +
          (if k ∈ Aout then (1 : ℝ) else 0) := fun k => by
        dsimp only [c]
        by_cases hki : k = i
        · subst hki; simp [hne, hi_not_Ain, hi_not_Aout]; norm_num
        · by_cases hkj : k = j
          · subst hkj; simp [hne.symm, hj_not_Ain, hj_not_Aout]; norm_num
          · by_cases hka : k ∈ Ain
            · have hko : k ∉ Aout := Finset.disjoint_left.mp hdisj hka
              simp [hki, hkj, hka, hko]
            · by_cases hko : k ∈ Aout
              · simp [hki, hkj, hka, hko]
              · simp [hki, hkj, hka, hko]
      simp_rw [h1, Finset.sum_add_distrib]
      have s1 : ∑ k : Fin n, (if k = i then (1 / 9 : ℝ) else 0) = 1 / 9 := by simp
      have s2 : ∑ k : Fin n, (if k = j then (1 / 9 : ℝ) else 0) = 1 / 9 := by simp
      have s3 : ∑ k : Fin n, (if k ∈ Ain then (1 : ℝ) else 0) = (Ain.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
      have s4 : ∑ k : Fin n, (if k ∈ Aout then (1 : ℝ) else 0) = (Aout.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
      rw [s1, s2, s3, s4]; ring
    have hcs : R ^ 2 ≤ ((2 / 9 : ℝ) + (Ain.card : ℝ) + (Aout.card : ℝ)) * ∑ k : Fin n, (Δ k) ^ 2 := by
      rw [hR_eq, ← hc2_eq]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c Δ
    have hmax_sq : (max R 0) ^ 2 ≤ R ^ 2 := by
      by_cases hR : 0 ≤ R
      · rw [max_eq_left hR]
      · rw [max_eq_right (le_of_not_ge hR)]; simp; exact sq_nonneg R
    linarith [hpos_le, hmax_sq, hcs]
  exact ⟨hne, hi_not_Ain, hi_not_Aout, hj_not_Ain, hj_not_Aout, hdisj, hlin, hprod⟩

/-- **Theorem v4-B2(3) (Exact `C_4`-Loop Diagonal Redundancy Identity):**
    `diag(W U B V) = diag(π_G(W U) π_G(B V))` on every `C_3`-free digraph, proving `C4Ex` adds
    identically zero rank to `K_{U,V}`. -/
theorem c4_loop_diag_redundancy {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle) (a : Fin n → ℕ) {𝔽 : Type*} [CommSemiring 𝔽]
    (W U B V : BlockMat D.adj a a 𝔽) (i : Fin n) :
    (∑ j : Fin n, (∑ k : Fin n, blockMatGet W i k * blockMatGet U k j) *
        (∑ l : Fin n, blockMatGet B j l * blockMatGet V l i)) =
    ∑ j : Fin n, if D.isGap i j = true then
      (∑ k : Fin n, blockMatGet W i k * blockMatGet U k j) *
      (∑ l : Fin n, blockMatGet B j l * blockMatGet V l i)
    else 0 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hgap : D.isGap i j = true
  · simp [hgap]
  · have hf : D.isGap i j = false := Bool.eq_false_iff.mpr hgap
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : ∃ k : Fin n, D.adj i k = true ∧ D.adj k j = true
    · obtain ⟨k, hik, hkj⟩ := h1
      have h2_zero : (∑ l : Fin n, blockMatGet B j l * blockMatGet V l i) = 0 :=
        Finset.sum_eq_zero fun l _ => by
          by_cases hjl : D.adj j l = true
          · by_cases hli : D.adj l i = true
            · exfalso; apply hgap
              rw [D.isGap_eq_true_iff]
              refine ⟨?_, ?_, ?_⟩
              · intro hij; subst hij; rw [D.antisymm i k hik] at hkj; exact Bool.false_ne_true hkj
              · cases h : D.adj i j
                · rfl
                · exact absurd ⟨i, j, l, h, hjl, hli⟩ hfree
              · cases h : D.adj j i
                · rfl
                · exact absurd ⟨i, k, j, hik, hkj, h⟩ hfree
            · rw [blockMatGet_eq_zero V (Bool.eq_false_iff.mpr hli), Matrix.mul_zero]
          · rw [blockMatGet_eq_zero B (Bool.eq_false_iff.mpr hjl), Matrix.zero_mul]
      rw [h2_zero, Matrix.mul_zero]
    · push Not at h1
      have h1_zero : (∑ k : Fin n, blockMatGet W i k * blockMatGet U k j) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          by_cases hik : D.adj i k = true
          · rw [blockMatGet_eq_zero U (Bool.eq_false_iff.mpr (h1 k hik)), Matrix.mul_zero]
          · rw [blockMatGet_eq_zero W (Bool.eq_false_iff.mpr hik), Matrix.zero_mul]
      rw [h1_zero, Matrix.zero_mul]

/-- **Theorem v4-B2(2) (Exact Diagonal-Commutator `SatD` Law for `J_{U,U}^+`):**
    `J_U^+(E U - U E) = π_G(E U² - U² E) = -SatD_U(E)` for every block-diagonal `E`. -/
theorem J_UU_plus_commutator_eq_neg_SatD {n : ℕ} (D : OrientedDigraph n)
    (a : Fin n → ℕ) {𝔽 : Type*} [CommRing 𝔽]
    (U : BlockMat D.adj a a 𝔽)
    (E : ∀ i : Fin n, Matrix (Fin (a i)) (Fin (a i)) 𝔽) :
    let BE : BlockMat D.adj a a 𝔽 := fun p => E p.1.1 * U p - U p * E p.1.2
    leftGapMap D a a U BE + rightGapMap D a a U BE =
      fun p => E p.1.1 * (∑ k : Fin n, blockMatGet U p.1.1 k * blockMatGet U k p.1.2) -
               (∑ k : Fin n, blockMatGet U p.1.1 k * blockMatGet U k p.1.2) * E p.1.2 := by
  intro BE
  funext ⟨⟨i, j⟩, hij⟩
  change (∑ k : Fin n, blockMatGet U i k * blockMatGet BE k j) +
         (∑ k : Fin n, blockMatGet BE i k * blockMatGet U k j) =
    E i * (∑ k : Fin n, blockMatGet U i k * blockMatGet U k j) -
      (∑ k : Fin n, blockMatGet U i k * blockMatGet U k j) * E j
  have hBE_get : ∀ r s : Fin n,
      blockMatGet BE r s = E r * blockMatGet U r s - blockMatGet U r s * E s := fun r s => by
    dsimp only [blockMatGet]
    split_ifs with h
    · rfl
    · simp
  simp_rw [hBE_get, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib,
    Matrix.mul_sum, Matrix.sum_mul]
  have hassoc1 : ∀ k : Fin n,
      blockMatGet U i k * (E k * blockMatGet U k j) =
      (blockMatGet U i k * E k) * blockMatGet U k j := fun k => (Matrix.mul_assoc _ _ _).symm
  have hassoc2 : ∀ k : Fin n,
      blockMatGet U i k * (blockMatGet U k j * E j) =
      blockMatGet U i k * blockMatGet U k j * E j := fun k => (Matrix.mul_assoc _ _ _).symm
  have hassoc3 : ∀ k : Fin n,
      E i * blockMatGet U i k * blockMatGet U k j =
      E i * (blockMatGet U i k * blockMatGet U k j) := fun k => Matrix.mul_assoc _ _ _
  simp_rw [hassoc1, hassoc2, hassoc3]
  abel

/-! ==========================================================================
    §5.11. DATG v6–v7 Pure-Algebraic & Structural Theorems:
           Part A — Minimal-CE Nonnegative Coupling Matrix & Vertex Floor
           Part B — Upgraded Gap Expansion & Cubic Ceiling `δ < 0.023880349`
           Part C — General Two-Free-Vector Hall Deficit Inequality on `C^bullet`
           Part D — Two-Free-Vector Cut Marginals & Exact Global Error Budget
           Part E — Coupling Cut-Cardinality Theorem
           Part F — Strict Vertex-Coupling Trace Obstruction
    ========================================================================== -/

/-! ### Helpers — `ctOp` at `t = 1`, `gapOut`, `rightHallDeficit`, and `det(I.updateCol j 1)` -/

private lemma ctOp_one_eq {n : ℕ} (D : OrientedDigraph n) :
    ctOp D.adjMat 1 = (1 : Matrix (Fin n) (Fin n) ℝ) + (3 : ℝ) • D.adjMat := by
  ext i j
  simp only [ctOp, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul]
  norm_num

private lemma ctOp_one_mulVec_apply {n : ℕ} (D : OrientedDigraph n) (v : Fin n → ℝ) (i : Fin n) :
    ((ctOp D.adjMat 1).mulVec v) i = v i + 3 * ∑ j ∈ D.outNbrs i, v j := by
  rw [ctOp_one_eq]
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * v j = v i := by simp
  have h2 : ∑ j : Fin n, (3 * D.adjMat i j) * v j = 3 * ∑ j ∈ D.outNbrs i, v j := by
    rw [OrientedDigraph.outNbrs, Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      dsimp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
  rw [h1, h2]

private lemma ctOp_one_vecMul_apply {n : ℕ} (D : OrientedDigraph n) (v : Fin n → ℝ) (j : Fin n) :
    (Matrix.vecMul v (ctOp D.adjMat 1)) j = v j + 3 * ∑ i ∈ D.inNbrs j, v i := by
  rw [ctOp_one_eq]
  simp only [Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, v i * (if i = j then (1 : ℝ) else 0) = v j := by simp
  have h2 : ∑ i : Fin n, v i * (3 * D.adjMat i j) = 3 * ∑ i ∈ D.inNbrs j, v i := by
    rw [OrientedDigraph.inNbrs, Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      dsimp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
  rw [h1, h2]

private lemma det_ctOp_one_ne_zero {n : ℕ} (D : OrientedDigraph n) :
    (ctOp D.adjMat 1).det ≠ 0 := by
  rw [ctOp_one_eq]; exact det_one_add_three_adjMat_ne_zero D

lemma det_one_updateCol_ones {m : ℕ} {R : Type*} [CommRing R] (j : Fin m) :
    ((1 : Matrix (Fin m) (Fin m) R).updateCol j (fun _ => 1)).det = 1 := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp [Matrix.updateCol_apply]
  · intro σ _ hσ
    have hex : ∃ r : Fin m, r ≠ j ∧ σ r ≠ r := by
      by_contra hall; push Not at hall
      apply hσ; ext r
      by_cases hr : r = j
      · subst hr
        by_contra hne
        have hne' : σ r ≠ r := fun h => hne (by simp [h])
        have hmem := hall (σ r) hne'
        exact hne' (σ.injective hmem)
      · exact congrArg Fin.val (hall r hr)
    obtain ⟨r, hrj, hσr⟩ := hex
    have hprod : ∏ k : Fin m, ((1 : Matrix (Fin m) (Fin m) R).updateCol j (fun _ => 1)) (σ k) k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hrj, hσr])
    simp [hprod]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Gap-out-neighborhood `Y_i(S) = G_i ∩ O(S)` of a subset `S` relative to root `i`. -/
def gapOut {n : ℕ} (D : OrientedDigraph n) (i : Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  (D.gapNbrs i).filter fun k => ∃ j ∈ S, D.adj j k = true

/-- Right Hall deficit `D_i(u, v) = max_{S ⊆ O_i} (u(S) - v(Y_i(S)))` (`≥ 0` since `∅ ⊆ O_i`). -/
def rightHallDeficit {n : ℕ} (D : OrientedDigraph n) (i : Fin n) (u v : Fin n → ℝ) : ℝ :=
  (D.outNbrs i).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩
    fun S => (∑ j ∈ S, u j) - (∑ k ∈ gapOut D i S, v k)

/-- Natural-number right Hall deficit (truncated subtraction) for block-matrix Hall matching. -/
def rightHallDeficitNat {n : ℕ} (D : OrientedDigraph n) (i : Fin n) (u v : Fin n → ℕ) : ℕ :=
  (D.outNbrs i).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩
    fun S => (∑ j ∈ S, u j) - (∑ k ∈ gapOut D i S, v k)

lemma rightHallDeficit_nonneg {n : ℕ} (D : OrientedDigraph n) (i : Fin n) (u v : Fin n → ℝ) :
    0 ≤ rightHallDeficit D i u v := by
  have h := Finset.le_sup' (f := fun S => (∑ j ∈ S, u j) - (∑ k ∈ gapOut D i S, v k))
    (Finset.empty_mem_powerset (D.outNbrs i))
  have hgap_empty : gapOut D i ∅ = ∅ := by simp [gapOut]
  rw [hgap_empty, Finset.sum_empty, Finset.sum_empty, sub_self] at h
  exact h

lemma le_rightHallDeficit {n : ℕ} (D : OrientedDigraph n) (i : Fin n) (u v : Fin n → ℝ)
    {S : Finset (Fin n)} (hS : S ⊆ D.outNbrs i) :
    (∑ j ∈ S, u j) - (∑ k ∈ gapOut D i S, v k) ≤ rightHallDeficit D i u v :=
  Finset.le_sup' (f := fun S => (∑ j ∈ S, u j) - (∑ k ∈ gapOut D i S, v k))
    (Finset.mem_powerset.mpr hS)

lemma le_add_rightHallDeficitNat {n : ℕ} (D : OrientedDigraph n) (i : Fin n) (u v : Fin n → ℕ)
    {S : Finset (Fin n)} (hS : S ⊆ D.outNbrs i) :
    ∑ j ∈ S, u j ≤ (∑ k ∈ gapOut D i S, v k) + rightHallDeficitNat D i u v := by
  have h := Finset.le_sup' (f := fun S => (∑ j ∈ S, u j) - (∑ k ∈ gapOut D i S, v k))
    (Finset.mem_powerset.mpr hS)
  change (∑ j ∈ S, u j) - (∑ k ∈ gapOut D i S, v k) ≤ rightHallDeficitNat D i u v at h
  omega

/-! ### Part A — Minimal-CE Nonnegative Coupling Matrix & Vertex Floor (DATG v6 §2) -/

private lemma bilateral_equalizer_pos_of_min {n : ℕ} {D : OrientedDigraph n} {q x : Fin n → ℝ}
    (hMin : MinimalWeightedCH3CE n D q)
    (hx_eq : ∀ i : Fin n, x i + 3 * ∑ j ∈ D.inNbrs i, x j = 1) :
    ∀ i : Fin n, 0 < x i := by
  obtain ⟨_, x', _, hMinX', _, hx'_eq, _⟩ := minimal_weighted_CE_exists_bilateral_equalizer hMin
  have hunitT : IsUnit (ctOp D.adjMat 1).transpose.det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr (det_ctOp_one_ne_zero D)
  have hvec : Matrix.vecMul x (ctOp D.adjMat 1) = Matrix.vecMul x' (ctOp D.adjMat 1) := by
    funext j; rw [ctOp_one_vecMul_apply, ctOp_one_vecMul_apply, hx_eq j, hx'_eq j]
  have hmul : (ctOp D.adjMat 1).transpose.mulVec x = (ctOp D.adjMat 1).transpose.mulVec x' := by
    simpa [Matrix.mulVec_transpose] using hvec
  have heq : x = x' := by
    have := congrArg ((ctOp D.adjMat 1).transpose⁻¹.mulVec) hmul
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunitT, Matrix.one_mulVec] at this
    exact this
  rw [heq]; exact hMinX'.1.2.2.1

/-- **Minimal-CE Nonnegative Coupling Matrix Existence (DATG v6 §2):**
    On any `MinimalWeightedCH3CE` with bilateral equalizers `q, x` (`B q = 1`, `Bᵀ x = 1`,
    `P = ∑ q = ∑ x < 1`, `δ = 1 / P - 1 > 0`, `q_n = q / P`, `x_n = x / P`), the Sherman–Morrison
    matrix `Pmat = δ • B⁻¹ + (1 / (1 + δ)) • vecMulVec q_n x_n` satisfies:
    `(B - J) Pmat = δ I`, `Pmat (B - J) = δ I`, row sums `q_n`, column sums `x_n`, total sum `1`,
    and **entrywise nonnegativity `0 ≤ Pmat i j`**. -/
theorem minimal_weighted_CE_exists_nonneg_coupling {n : ℕ}
    {D : OrientedDigraph n} {q x : Fin n → ℝ}
    (hMin : MinimalWeightedCH3CE n D q)
    (hq_eq : ∀ i : Fin n, q i + 3 * ∑ j ∈ D.outNbrs i, q j = 1)
    (hx_eq : ∀ i : Fin n, x i + 3 * ∑ j ∈ D.inNbrs i, x j = 1)
    (hqx_sum : (∑ i : Fin n, q i) = (∑ i : Fin n, x i)) :
    let P : ℝ := ∑ i : Fin n, q i
    let δ : ℝ := 1 / P - 1
    let q_n : Fin n → ℝ := fun i => q i / P
    let x_n : Fin n → ℝ := fun i => x i / P
    let B : Matrix (Fin n) (Fin n) ℝ := ctOp D.adjMat 1
    let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => (1 : ℝ)
    ∃ Pmat : Matrix (Fin n) (Fin n) ℝ,
      (B - J) * Pmat = δ • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      Pmat * (B - J) = δ • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      (∀ i : Fin n, ∑ j : Fin n, Pmat i j = q_n i) ∧
      (∀ j : Fin n, ∑ i : Fin n, Pmat i j = x_n j) ∧
      (∑ i : Fin n, ∑ j : Fin n, Pmat i j = 1) ∧
      (∀ i j : Fin n, 0 ≤ Pmat i j) := by
  intro P δ q_n x_n B J
  have hn : 0 < n := hMin.1.1
  have hq_pos : ∀ i : Fin n, 0 < q i := hMin.1.2.2.1
  have hx_pos : ∀ i : Fin n, 0 < x i := bilateral_equalizer_pos_of_min hMin hx_eq
  have hP_pos : 0 < P := Finset.sum_pos (fun i _ => hq_pos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hP_lt : P < 1 := hMin.1.2.2.2.2
  have h1d : 1 + δ = 1 / P := by dsimp only [δ]; ring
  have h1d_pos : 0 < 1 + δ := by rw [h1d]; positivity
  have h1d_ne : 1 + δ ≠ 0 := ne_of_gt h1d_pos
  have hδ_pos : 0 < δ := by
    have : 1 < 1 / P := by rwa [one_lt_div hP_pos]
    dsimp only [δ]; linarith
  have hqn_pos : ∀ i : Fin n, 0 < q_n i := fun i => div_pos (hq_pos i) hP_pos
  have hxn_pos : ∀ i : Fin n, 0 < x_n i := fun i => div_pos (hx_pos i) hP_pos
  have hqn_sum : ∑ i : Fin n, q_n i = 1 := by
    dsimp only [q_n]; rw [← Finset.sum_div, div_self (ne_of_gt hP_pos)]
  have hxn_sum : ∑ i : Fin n, x_n i = 1 := by
    dsimp only [x_n]; rw [← Finset.sum_div, ← hqx_sum, div_self (ne_of_gt hP_pos)]
  have hBqn : B.mulVec q_n = fun _ => 1 + δ := by
    funext i; rw [ctOp_one_mulVec_apply]
    dsimp only [q_n]; rw [← Finset.sum_div, h1d]
    have h := hq_eq i; field_simp [ne_of_gt hP_pos]; linarith
  have hxnB : Matrix.vecMul x_n B = fun _ => 1 + δ := by
    funext j; rw [ctOp_one_vecMul_apply]
    dsimp only [x_n]; rw [← Finset.sum_div, h1d]
    have h := hx_eq j; field_simp [ne_of_gt hP_pos]; linarith
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr (det_ctOp_one_ne_zero D)
  have hBinv_one : B⁻¹.mulVec (fun _ => 1) = (1 / (1 + δ)) • q_n := by
    have h := congrArg (B⁻¹.mulVec) hBqn
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at h
    have hsmul : B⁻¹.mulVec (fun _ => 1 + δ) = (1 + δ) • B⁻¹.mulVec (fun _ => 1) := by
      rw [← Matrix.mulVec_smul]; congr 1; funext _; simp
    rw [hsmul] at h
    funext i
    have hi := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    field_simp [h1d_ne]; linarith
  have hone_Binv : Matrix.vecMul (fun _ => 1) B⁻¹ = (1 / (1 + δ)) • x_n := by
    have h := congrArg (fun v => Matrix.vecMul v B⁻¹) hxnB
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hunit, Matrix.vecMul_one] at h
    have hsmul : Matrix.vecMul (fun _ => 1 + δ) B⁻¹ =
        (1 + δ) • Matrix.vecMul (fun _ => 1) B⁻¹ := by
      rw [← Matrix.smul_vecMul]; congr 1; funext _; simp
    rw [hsmul] at h
    funext j
    have hj := congrFun h j
    simp only [Pi.smul_apply, smul_eq_mul] at hj ⊢
    field_simp [h1d_ne]; linarith
  let Pmat : Matrix (Fin n) (Fin n) ℝ :=
    δ • B⁻¹ + (1 / (1 + δ)) • Matrix.vecMulVec q_n x_n
  have hrow : ∀ i : Fin n, ∑ j : Fin n, Pmat i j = q_n i := fun i => by
    have h1 : ∑ j : Fin n, B⁻¹ i j = (1 / (1 + δ)) * q_n i := by
      have hi := congrFun hBinv_one i
      simpa [Matrix.mulVec, dotProduct] using hi
    calc ∑ j : Fin n, Pmat i j
        = δ * (∑ j : Fin n, B⁻¹ i j) + (1 / (1 + δ)) * q_n i * (∑ j : Fin n, x_n j) := by
            simp only [Pmat, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
              smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = δ * ((1 / (1 + δ)) * q_n i) + (1 / (1 + δ)) * q_n i * 1 := by rw [h1, hxn_sum]
      _ = q_n i := by field_simp [h1d_ne]; ring
  have hcol : ∀ j : Fin n, ∑ i : Fin n, Pmat i j = x_n j := fun j => by
    have h1 : ∑ i : Fin n, B⁻¹ i j = (1 / (1 + δ)) * x_n j := by
      have hj := congrFun hone_Binv j
      simpa [Matrix.vecMul, dotProduct] using hj
    calc ∑ i : Fin n, Pmat i j
        = δ * (∑ i : Fin n, B⁻¹ i j) + (1 / (1 + δ)) * (∑ i : Fin n, q_n i) * x_n j := by
            simp only [Pmat, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
              smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
            congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = δ * ((1 / (1 + δ)) * x_n j) + (1 / (1 + δ)) * 1 * x_n j := by rw [h1, hqn_sum]
      _ = x_n j := by field_simp [h1d_ne]; ring
  have hsum : ∑ i : Fin n, ∑ j : Fin n, Pmat i j = 1 := by
    simp_rw [hrow]; exact hqn_sum
  have hleft : (B - J) * Pmat = δ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    have hBP : (B * Pmat) i j = δ * (1 : Matrix (Fin n) (Fin n) ℝ) i j + x_n j := by
      change (B * (δ • B⁻¹ + (1 / (1 + δ)) • Matrix.vecMulVec q_n x_n)) i j = _
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hunit]
      have hterm : (B * Matrix.vecMulVec q_n x_n) i j = (1 + δ) * x_n j := by
        have hBi := congrFun hBqn i
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
        calc ∑ k : Fin n, B i k * (q_n k * x_n j)
            = (∑ k : Fin n, B i k * q_n k) * x_n j := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = (1 + δ) * x_n j := by simpa [Matrix.mulVec, dotProduct] using congrArg (· * x_n j) hBi
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hterm]
      field_simp [h1d_ne]
    have hJP : (J * Pmat) i j = x_n j := by
      simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul]; exact hcol j
    rw [Matrix.sub_mul, Matrix.sub_apply, hBP, hJP]; simp
  have hright : Pmat * (B - J) = δ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    have hPB : (Pmat * B) i j = δ * (1 : Matrix (Fin n) (Fin n) ℝ) i j + q_n i := by
      change ((δ • B⁻¹ + (1 / (1 + δ)) • Matrix.vecMulVec q_n x_n) * B) i j = _
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hunit]
      have hterm : (Matrix.vecMulVec q_n x_n * B) i j = q_n i * (1 + δ) := by
        have hBj := congrFun hxnB j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
        calc ∑ k : Fin n, q_n i * x_n k * B k j
            = q_n i * (∑ k : Fin n, x_n k * B k j) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = q_n i * (1 + δ) := by simpa [Matrix.vecMul, dotProduct] using congrArg (q_n i * ·) hBj
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hterm]
      field_simp [h1d_ne]
    have hPJ : (Pmat * J) i j = q_n i := by
      simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one]; exact hrow i
    rw [Matrix.mul_sub, Matrix.sub_apply, hPB, hPJ]; simp
  have hnn : ∀ i j : Fin n, 0 ≤ Pmat i j := by
    intro j₀ k
    by_contra hneg; push Not at hneg
    let μ : Fin n → ℝ := fun j => Pmat j k / x_n k
    have hμ_neg : μ j₀ < 0 := div_neg_of_neg_of_pos hneg (hxn_pos k)
    have hμ_sum : ∑ j : Fin n, μ j = 1 := by
      dsimp only [μ]; rw [← Finset.sum_div, hcol k, div_self (ne_of_gt (hxn_pos k))]
    have hBμ_ge : ∀ i : Fin n, 1 ≤ (B.mulVec μ) i := fun i => by
      have hrow_eq : (B * Pmat) i k = x_n k + δ * (1 : Matrix (Fin n) (Fin n) ℝ) i k := by
        have h := congrFun (congrFun hleft i) k
        rw [Matrix.sub_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
        have hJ : (J * Pmat) i k = x_n k := by
          simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul]; exact hcol k
        linarith
      have hdiv : (B.mulVec μ) i = ((B * Pmat) i k) / x_n k := by
        dsimp only [μ, Matrix.mulVec, dotProduct]; simp only [Matrix.mul_apply]
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hdiv, hrow_eq, one_le_div (hxn_pos k)]
      have h1nn : 0 ≤ (1 : Matrix (Fin n) (Fin n) ℝ) i k := by
        simp only [Matrix.one_apply]; split_ifs <;> norm_num
      nlinarith [hδ_pos]
    obtain ⟨jstar, _, hjstar_max⟩ :=
      Finset.exists_max_image Finset.univ (fun j => -μ j / q_n j)
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    set tstar : ℝ := -μ jstar / q_n jstar
    have htstar_pos : 0 < tstar :=
      lt_of_lt_of_le (div_pos (by linarith) (hqn_pos j₀)) (hjstar_max j₀ (Finset.mem_univ _))
    let w : Fin n → ℝ := fun j => (μ j + tstar * q_n j) / (1 + tstar)
    have hw_nn : ∀ j : Fin n, 0 ≤ w j := fun j => by
      have hle : -μ j / q_n j ≤ tstar := hjstar_max j (Finset.mem_univ _)
      rw [div_le_iff₀ (hqn_pos j)] at hle
      exact div_nonneg (by linarith) (by linarith)
    have hw_zero : w jstar = 0 := by
      dsimp only [w, tstar]
      rw [div_mul_cancel₀ _ (ne_of_gt (hqn_pos jstar))]; simp
    have hw_sum : ∑ j : Fin n, w j = 1 := by
      dsimp only [w]
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hμ_sum, hqn_sum, mul_one,
        div_self (by linarith)]
    set c : ℝ := 1 + tstar * δ / (1 + tstar)
    have hc_gt : 1 < c := by
      dsimp only [c]; linarith [div_pos (mul_pos htstar_pos hδ_pos) (show 0 < 1 + tstar by linarith)]
    have hw_row : ∀ i : Fin n, c ≤ w i + 3 * ∑ j ∈ D.outNbrs i, w j := fun i => by
      rw [← ctOp_one_mulVec_apply D w i]
      have hlin : (B.mulVec w) i = ((B.mulVec μ) i + tstar * (B.mulVec q_n) i) / (1 + tstar) := by
        dsimp only [w, Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hlin, congrFun hBqn i]
      have h1 := hBμ_ge i
      dsimp only [c]
      rw [show 1 + tstar * δ / (1 + tstar) = (1 + tstar * (1 + δ)) / (1 + tstar) by
        field_simp [show (1 + tstar : ℝ) ≠ 0 by linarith]; ring]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    let w' : Fin n → ℝ := fun j => w j / c
    have hw'_nn : ∀ j : Fin n, 0 ≤ w' j := fun j => div_nonneg (hw_nn j) (by linarith)
    have hw'_zero : w' jstar = 0 := by simp [w', hw_zero]
    have hw'_sum : ∑ j : Fin n, w' j < 1 := by
      dsimp only [w']; rw [← Finset.sum_div, hw_sum, div_lt_one (by linarith)]; exact hc_gt
    have hw'_row : ∀ i : Fin n, 1 ≤ w' i + 3 * ∑ j ∈ D.outNbrs i, w' j := fun i => by
      dsimp only [w']; rw [← Finset.sum_div]
      rw [show w i / c + 3 * ((∑ j ∈ D.outNbrs i, w j) / c) =
          (w i + 3 * ∑ j ∈ D.outNbrs i, w j) / c by ring, one_le_div (by linarith)]
      exact hw_row i
    let S : Finset (Fin n) := Finset.univ.filter fun j => 0 < w' j
    have hSne : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ j : Fin n, w' j = 0 := fun j => by
        by_contra hne
        have : j ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, lt_of_le_of_ne (hw'_nn j) (Ne.symm hne)⟩
        rw [hempty] at this; simp at this
      have h1 := hw'_row ⟨0, hn⟩
      simp_rw [hall0, Finset.sum_const_zero] at h1; norm_num at h1
    have hSlt : S.card < n := by
      have hnot : jstar ∉ S := by simp [S, hw'_zero]
      calc S.card < Finset.univ.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, fun heq =>
                hnot (heq ▸ Finset.mem_univ jstar)⟩)
        _ = n := by simp
    let eS : Fin S.card ≃ { r // r ∈ S } := S.equivFin.symm
    let DS : OrientedDigraph S.card :=
      { adj := fun u v => D.adj (eS u).1 (eS v).1
        irrefl := fun u => D.irrefl (eS u).1
        antisymm := fun u v h => D.antisymm (eS u).1 (eS v).1 h }
    let wS : Fin S.card → ℝ := fun u => w' (eS u).1
    have hwS_row : ∀ u : Fin S.card, 1 ≤ wS u + 3 * ∑ v ∈ DS.outNbrs u, wS v := fun u => by
      have h1 : ∑ v ∈ DS.outNbrs u, wS v = ∑ j ∈ D.outNbrs (eS u).1 ∩ S, w' j :=
        Finset.sum_bij (fun v _ => (eS v).1)
          (fun v hv => Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, (eS v).2⟩)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
          (fun j hj => ⟨eS.symm ⟨j, (Finset.mem_inter.mp hj).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change D.adj (eS u).1 (eS (eS.symm ⟨j, (Finset.mem_inter.mp hj).2⟩)).1 = true
              simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2⟩, by simp⟩)
          (fun _ _ => rfl)
      have h2 : ∑ j ∈ D.outNbrs (eS u).1 ∩ S, w' j = ∑ j ∈ D.outNbrs (eS u).1, w' j :=
        Finset.sum_subset Finset.inter_subset_left fun j hj hnot => by
          by_contra hne
          exact hnot (Finset.mem_inter.mpr ⟨hj, Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, lt_of_le_of_ne (hw'_nn j) (Ne.symm hne)⟩⟩)
      rw [h1, h2]; exact hw'_row (eS u).1
    have hwS_sum : ∑ u : Fin S.card, wS u < 1 := by
      have h1 : ∑ u : Fin S.card, wS u = ∑ j ∈ S, w' j :=
        Finset.sum_bij (fun u _ => (eS u).1) (fun u _ => (eS u).2)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
          (fun j hj => ⟨eS.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩)
          (fun _ _ => rfl)
      rw [h1]
      exact lt_of_le_of_lt (Finset.sum_le_univ_sum_of_nonneg hw'_nn) hw'_sum
    exact hMin.2 S.card hSlt DS wS
      ⟨Finset.card_pos.mpr hSne,
       fun ⟨u, v, t, huv, hvt, htu⟩ => hMin.1.2.1 ⟨(eS u).1, (eS v).1, (eS t).1, huv, hvt, htu⟩,
       fun u => (Finset.mem_filter.mp (eS u).2).2, hwS_row, hwS_sum⟩
  exact ⟨Pmat, hleft, hright, hrow, hcol, hsum, hnn⟩

/-- **Minimal-CE Vertex & `L²` Equalizer Floor (DATG v6 §2):**
    For normalized bilateral equalizers `q_n = q / P`, `x_n = x / P` with `δ = 1 / P - 1`,
    every vertex satisfies `δ / 2 ≤ q_n i` and `δ / 2 ≤ x_n i`, hence
    `δ / 2 ≤ ∑ (q_n i)^2` and `δ / 2 ≤ ∑ (x_n i)^2`. -/
theorem minimal_weighted_CE_equalizer_ge_delta_div_two {n : ℕ}
    {D : OrientedDigraph n} {q x : Fin n → ℝ}
    (hMin : MinimalWeightedCH3CE n D q)
    (hq_eq : ∀ i : Fin n, q i + 3 * ∑ j ∈ D.outNbrs i, q j = 1)
    (hx_eq : ∀ i : Fin n, x i + 3 * ∑ j ∈ D.inNbrs i, x j = 1)
    (hqx_sum : (∑ i : Fin n, q i) = (∑ i : Fin n, x i)) :
    let P : ℝ := ∑ i : Fin n, q i
    let δ : ℝ := 1 / P - 1
    let q_n : Fin n → ℝ := fun i => q i / P
    let x_n : Fin n → ℝ := fun i => x i / P
    (∀ i : Fin n, δ / 2 ≤ q_n i) ∧
    (∀ i : Fin n, δ / 2 ≤ x_n i) ∧
    δ / 2 ≤ ∑ i : Fin n, (q_n i) ^ 2 ∧
    δ / 2 ≤ ∑ i : Fin n, (x_n i) ^ 2 := by
  intro P δ q_n x_n
  obtain ⟨Pmat, hleft, hright, hrow, hcol, _, hnn⟩ :=
    minimal_weighted_CE_exists_nonneg_coupling hMin hq_eq hx_eq hqx_sum
  have hP_pos : 0 < P := Finset.sum_pos (fun i _ => hMin.1.2.2.1 i) ⟨⟨0, hMin.1.1⟩, Finset.mem_univ _⟩
  have hqn_sum : ∑ i : Fin n, q_n i = 1 := by
    dsimp only [q_n]; rw [← Finset.sum_div, div_self (ne_of_gt hP_pos)]
  have hxn_sum : ∑ i : Fin n, x_n i = 1 := by
    dsimp only [x_n]; rw [← Finset.sum_div, ← hqx_sum, div_self (ne_of_gt hP_pos)]
  have hqn_nn : ∀ i : Fin n, 0 ≤ q_n i := fun i => div_nonneg (le_of_lt (hMin.1.2.2.1 i)) (le_of_lt hP_pos)
  have hxn_nn : ∀ i : Fin n, 0 ≤ x_n i := fun i =>
    div_nonneg (le_of_lt (bilateral_equalizer_pos_of_min hMin hx_eq i)) (le_of_lt hP_pos)
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  have hq_floor : ∀ i : Fin n, δ / 2 ≤ q_n i := fun i => by
    have hdiag : (Pmat * ctOp D.adjMat 1) i i = q_n i + δ := by
      have h := congrFun (congrFun hright i) i
      rw [Matrix.mul_sub, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq] at h
      have hJ : (Pmat * J) i i = q_n i := by
        simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one]; exact hrow i
      linarith
    have hexp : (Pmat * ctOp D.adjMat 1) i i = Pmat i i + 3 * ∑ j ∈ D.inNbrs i, Pmat i j := by
      have h := ctOp_one_vecMul_apply D (fun r => Pmat i r) i
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using h
    have hsub : Pmat i i + 3 * ∑ j ∈ D.inNbrs i, Pmat i j ≤ 3 * ∑ j : Fin n, Pmat i j := by
      have h3 : Pmat i i + ∑ j ∈ D.inNbrs i, Pmat i j ≤ ∑ j : Fin n, Pmat i j := by
        have hi_not : i ∉ D.inNbrs i := by simp [OrientedDigraph.inNbrs, D.irrefl]
        have hins : ∑ j ∈ insert i (D.inNbrs i), Pmat i j = Pmat i i + ∑ j ∈ D.inNbrs i, Pmat i j :=
          Finset.sum_insert hi_not
        rw [← hins]; exact Finset.sum_le_univ_sum_of_nonneg fun j => hnn i j
      linarith [hnn i i]
    linarith [hdiag, hexp, hsub, hrow i]
  have hx_floor : ∀ i : Fin n, δ / 2 ≤ x_n i := fun i => by
    have hdiag : (ctOp D.adjMat 1 * Pmat) i i = x_n i + δ := by
      have h := congrFun (congrFun hleft i) i
      rw [Matrix.sub_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq] at h
      have hJ : (J * Pmat) i i = x_n i := by
        simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul]; exact hcol i
      linarith
    have hexp : (ctOp D.adjMat 1 * Pmat) i i = Pmat i i + 3 * ∑ j ∈ D.outNbrs i, Pmat j i := by
      have h := ctOp_one_mulVec_apply D (fun r => Pmat r i) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    have hsub : Pmat i i + 3 * ∑ j ∈ D.outNbrs i, Pmat j i ≤ 3 * ∑ j : Fin n, Pmat j i := by
      have h3 : Pmat i i + ∑ j ∈ D.outNbrs i, Pmat j i ≤ ∑ j : Fin n, Pmat j i := by
        have hi_not : i ∉ D.outNbrs i := by simp [OrientedDigraph.outNbrs, D.irrefl]
        have hins : ∑ j ∈ insert i (D.outNbrs i), Pmat j i = Pmat i i + ∑ j ∈ D.outNbrs i, Pmat j i :=
          Finset.sum_insert hi_not
        rw [← hins]; exact Finset.sum_le_univ_sum_of_nonneg fun j => hnn j i
      linarith [hnn i i]
    linarith [hdiag, hexp, hsub, hcol i]
  have hq_sq : δ / 2 ≤ ∑ i : Fin n, (q_n i) ^ 2 := by
    calc δ / 2 = (δ / 2) * ∑ i : Fin n, q_n i := by rw [hqn_sum, mul_one]
      _ = ∑ i : Fin n, (δ / 2) * q_n i := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin n, (q_n i) ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hq_floor i) (hqn_nn i)
  have hx_sq : δ / 2 ≤ ∑ i : Fin n, (x_n i) ^ 2 := by
    calc δ / 2 = (δ / 2) * ∑ i : Fin n, x_n i := by rw [hxn_sum, mul_one]
      _ = ∑ i : Fin n, (δ / 2) * x_n i := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin n, (x_n i) ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hx_floor i) (hxn_nn i)
  exact ⟨hq_floor, hx_floor, hq_sq, hx_sq⟩

/-! ### Part B — Upgraded Gap Expansion & Cubic Ceiling `δ < 0.023880349` (DATG v6 §2) -/

/-- **Minimal-CE Upgraded Gap Expansion (DATG v6 §2):**
    With `q_n = q / P` and `δ = 1 / P - 1`, every vertex `i` and nonempty `S ⊆ O_i` satisfy
    `(2 / 3 + δ / (2 + δ)) * q_n(S) ≤ q_n(G_i ∩ O(S))`. -/
theorem minimal_weighted_CE_upgraded_gap_expansion {n : ℕ}
    {D : OrientedDigraph n} {q x : Fin n → ℝ}
    (hMin : MinimalWeightedCH3CE n D q)
    (hq_eq : ∀ i : Fin n, q i + 3 * ∑ j ∈ D.outNbrs i, q j = 1)
    (hx_eq : ∀ i : Fin n, x i + 3 * ∑ j ∈ D.inNbrs i, x j = 1)
    (hqx_sum : (∑ i : Fin n, q i) = (∑ i : Fin n, x i)) :
    let P : ℝ := ∑ i : Fin n, q i
    let δ : ℝ := 1 / P - 1
    let q_n : Fin n → ℝ := fun i => q i / P
    ∀ (i : Fin n) (S : Finset (Fin n)), S ⊆ D.outNbrs i → S.Nonempty →
      (2 / 3 + δ / (2 + δ)) * (∑ j ∈ S, q_n j) ≤ ∑ k ∈ gapOut D i S, q_n k := by
  intro P δ q_n i S hS hSne
  have hP_pos : 0 < P := Finset.sum_pos (fun j _ => hMin.1.2.2.1 j) ⟨⟨0, hMin.1.1⟩, Finset.mem_univ _⟩
  have hP_lt : P < 1 := hMin.1.2.2.2.2
  have hδ_pos : 0 < δ := by
    have : 1 < 1 / P := by rwa [one_lt_div hP_pos]
    dsimp only [δ]; linarith
  have hqn_pos : ∀ j : Fin n, 0 < q_n j := fun j => div_pos (hMin.1.2.2.1 j) hP_pos
  have ⟨hq_floor, _, _, _⟩ :=
    minimal_weighted_CE_equalizer_ge_delta_div_two hMin hq_eq hx_eq hqx_sum
  have hGap : 2 * (∑ j ∈ S, q_n j) + q_n i ≤ 3 * ∑ k ∈ gapOut D i S, q_n k := by
    have h := minimal_weighted_CE_gap_expansion hMin hq_eq i S hS hSne
    change 2 * (∑ j ∈ S, q j) + q i ≤ 3 * ∑ k ∈ gapOut D i S, q k at h
    dsimp only [q_n]
    rw [← Finset.sum_div, ← Finset.sum_div]
    have hdiv := div_le_div_of_nonneg_right h (le_of_lt hP_pos)
    rw [show (2 * ∑ j ∈ S, q j + q i) / P = 2 * ((∑ j ∈ S, q j) / P) + q i / P by ring,
        show (3 * ∑ k ∈ gapOut D i S, q k) / P = 3 * ((∑ k ∈ gapOut D i S, q k) / P) by ring] at hdiv
    exact hdiv
  have hqn_eq : q_n i + 3 * ∑ j ∈ D.outNbrs i, q_n j = 1 + δ := by
    dsimp only [q_n, δ]; rw [← Finset.sum_div]
    have h := hq_eq i; field_simp [ne_of_gt hP_pos]; linarith
  have hS_le : 3 * ∑ j ∈ S, q_n j ≤ 1 + δ - q_n i := by
    have hsub : ∑ j ∈ S, q_n j ≤ ∑ j ∈ D.outNbrs i, q_n j :=
      Finset.sum_le_sum_of_subset_of_nonneg hS fun j _ _ => le_of_lt (hqn_pos j)
    linarith
  have hS_pos : 0 < ∑ j ∈ S, q_n j := Finset.sum_pos (fun j _ => hqn_pos j) hSne
  have hqi_floor : δ / 2 ≤ q_n i := hq_floor i
  have hden_pos : 0 < 2 + δ := by linarith
  have hextra : δ / (2 + δ) * (3 * ∑ j ∈ S, q_n j) ≤ q_n i := by
    have h1 : δ * (3 * ∑ j ∈ S, q_n j) ≤ δ * (1 + δ - q_n i) :=
      mul_le_mul_of_nonneg_left hS_le (le_of_lt hδ_pos)
    have h2 : δ * (1 + δ - q_n i) ≤ (2 + δ) * q_n i := by nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    linarith
  linarith

private lemma hall_gap_expand_quad_bound_weak {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle)
    (y : Fin n → ℝ) (hy_pos : ∀ i : Fin n, 0 < y i)
    (γ : ℝ) (hγ_pos : 0 < γ)
    (hHall : ∀ (i : Fin n) (S : Finset (Fin n)), S ⊆ D.outNbrs i → S.Nonempty →
      γ * (∑ j ∈ S, y j) ≤ ∑ k ∈ gapOut D i S, y k) :
    2 * γ * (∑ i : Fin n, ∑ j : Fin n, y i * D.adjMat i j * y j) ≤
      (1 + γ ^ 2) * (∑ i : Fin n, ∑ j : Fin n, y i * D.gapMat i j * y j) := by
  let γs : ℕ → ℝ := fun m => γ * ((m : ℝ) + 1) / ((m : ℝ) + 2)
  have hγs_lim : Filter.Tendsto γs Filter.atTop (nhds γ) := by
    have hsub : ∀ m : ℕ, γs m - γ = -γ / ((m : ℝ) + 2) := fun m => by
      dsimp only [γs]; field_simp [show (m : ℝ) + 2 ≠ 0 by positivity]; ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Filter.Tendsto (fun m : ℕ => γ / ((m : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) h0
    rw [Real.norm_eq_abs, hsub m, abs_div, abs_neg, abs_of_pos hγ_pos,
      abs_of_pos (show (0 : ℝ) < (m : ℝ) + 2 by positivity)]
  have hL : Filter.Tendsto (fun m : ℕ =>
      2 * γs m * ∑ i : Fin n, ∑ j : Fin n, y i * D.adjMat i j * y j) Filter.atTop
      (nhds (2 * γ * ∑ i : Fin n, ∑ j : Fin n, y i * D.adjMat i j * y j)) :=
    (tendsto_const_nhds.mul hγs_lim).mul tendsto_const_nhds
  have hR : Filter.Tendsto (fun m : ℕ =>
      (1 + (γs m) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, y i * D.gapMat i j * y j) Filter.atTop
      (nhds ((1 + γ ^ 2) * ∑ i : Fin n, ∑ j : Fin n, y i * D.gapMat i j * y j)) :=
    (tendsto_const_nhds.add (hγs_lim.pow 2)).mul tendsto_const_nhds
  refine le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun m => ?_)
  have hγm_pos : 0 < γs m := by dsimp only [γs]; positivity
  have hγm_lt : γs m < γ := by
    dsimp only [γs]; rw [div_lt_iff₀ (by positivity)]
    nlinarith [hγ_pos, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  refine hall_gap_expand_quad_bound D hfree y hy_pos (γs m) hγm_pos fun i S hS hSne => ?_
  have hS_pos : 0 < ∑ j ∈ S, y j := Finset.sum_pos (fun j _ => hy_pos j) hSne
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hγm_lt hS_pos) (hHall i S hS hSne)

/-- **Minimal-CE Cubic Ceiling (DATG v6 §2):**
    `50 * δ^3 + 114 * δ^2 + 81 * δ - 2 ≤ 0` for `δ = 1 / ∑ q - 1`. -/
theorem minimal_weighted_CE_cubic_delta_bound {n : ℕ}
    {D : OrientedDigraph n} {q x : Fin n → ℝ}
    (hMin : MinimalWeightedCH3CE n D q)
    (hq_eq : ∀ i : Fin n, q i + 3 * ∑ j ∈ D.outNbrs i, q j = 1)
    (hx_eq : ∀ i : Fin n, x i + 3 * ∑ j ∈ D.inNbrs i, x j = 1)
    (hqx_sum : (∑ i : Fin n, q i) = (∑ i : Fin n, x i)) :
    let δ : ℝ := 1 / (∑ i : Fin n, q i) - 1
    50 * δ ^ 3 + 114 * δ ^ 2 + 81 * δ - 2 ≤ 0 := by
  intro δ
  set P : ℝ := ∑ i : Fin n, q i
  set q_n : Fin n → ℝ := fun i => q i / P
  have hP_pos : 0 < P := Finset.sum_pos (fun j _ => hMin.1.2.2.1 j) ⟨⟨0, hMin.1.1⟩, Finset.mem_univ _⟩
  have hP_lt : P < 1 := hMin.1.2.2.2.2
  have hδ_pos : 0 < δ := by
    have : 1 < 1 / P := by rwa [one_lt_div hP_pos]
    dsimp only [δ]; linarith
  have hqn_pos : ∀ j : Fin n, 0 < q_n j := fun j => div_pos (hMin.1.2.2.1 j) hP_pos
  have hqn_sum : ∑ i : Fin n, q_n i = 1 := by
    dsimp only [q_n]; rw [← Finset.sum_div, div_self (ne_of_gt hP_pos)]
  have ⟨_, _, hq_sq, _⟩ :=
    minimal_weighted_CE_equalizer_ge_delta_div_two hMin hq_eq hx_eq hqx_sum
  have hUp := minimal_weighted_CE_upgraded_gap_expansion hMin hq_eq hx_eq hqx_sum
  set γ : ℝ := 2 / 3 + δ / (2 + δ)
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hquad := hall_gap_expand_quad_bound_weak D hMin.1.2.1 q_n hqn_pos γ hγ_pos hUp
  set S2 : ℝ := ∑ i : Fin n, (q_n i) ^ 2
  set qAq : ℝ := ∑ i : Fin n, ∑ j : Fin n, q_n i * D.adjMat i j * q_n j
  have h3qAq : 3 * qAq = 1 + δ - S2 := by
    have hrow : ∀ i : Fin n,
        q_n i * (q_n i + 3 * ∑ j : Fin n, D.adjMat i j * q_n j) = (1 + δ) * q_n i := fun i => by
      have hO : ∑ j : Fin n, D.adjMat i j * q_n j = ∑ j ∈ D.outNbrs i, q_n j := by
        rw [OrientedDigraph.outNbrs, Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => by
          dsimp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
      have heq_n : q_n i + 3 * ∑ j ∈ D.outNbrs i, q_n j = 1 + δ := by
        dsimp only [q_n, δ]; rw [← Finset.sum_div]
        rw [show q i / P + 3 * ((∑ j ∈ D.outNbrs i, q j) / P) =
            (q i + 3 * ∑ j ∈ D.outNbrs i, q j) / P by ring, hq_eq i]
        ring
      rw [hO, heq_n]; ring
    have hsum : ∑ i : Fin n, q_n i * (q_n i + 3 * ∑ j : Fin n, D.adjMat i j * q_n j) = 1 + δ := by
      calc ∑ i : Fin n, q_n i * (q_n i + 3 * ∑ j : Fin n, D.adjMat i j * q_n j)
          = ∑ i : Fin n, (1 + δ) * q_n i := Finset.sum_congr rfl fun i _ => hrow i
        _ = (1 + δ) * ∑ i : Fin n, q_n i := (Finset.mul_sum _ _ _).symm
        _ = 1 + δ := by rw [hqn_sum, mul_one]
    have hexp : ∑ i : Fin n, q_n i * (q_n i + 3 * ∑ j : Fin n, D.adjMat i j * q_n j) =
        S2 + 3 * qAq := by
      calc ∑ i : Fin n, q_n i * (q_n i + 3 * ∑ j : Fin n, D.adjMat i j * q_n j)
          = ∑ i : Fin n, ((q_n i) ^ 2 + 3 * ∑ j : Fin n, q_n i * D.adjMat i j * q_n j) :=
            Finset.sum_congr rfl fun i _ => by
              rw [mul_add, ← sq, show q_n i * (3 * ∑ j, D.adjMat i j * q_n j) =
                3 * (q_n i * ∑ j, D.adjMat i j * q_n j) by ring, Finset.mul_sum]
              congr 2; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = S2 + 3 * qAq := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hqGq := quad_gapMat_eq D q_n
  rw [hqn_sum, one_pow] at hqGq
  have hstep1 : 2 * (1 + γ + γ ^ 2) * δ ≤ (1 - γ) ^ 2 * (1 - S2) := by
    nlinarith [hquad, h3qAq, hqGq]
  have hstep2 : 2 * (1 + γ + γ ^ 2) * δ ≤ (1 - γ) ^ 2 * (1 - δ / 2) :=
    hstep1.trans (mul_le_mul_of_nonneg_left (by linarith [hq_sq]) (sq_nonneg _))
  have hden_ne : (2 + δ : ℝ) ≠ 0 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hstep2 (show 0 ≤ 9 * (2 + δ) ^ 2 / 2 by positivity)
  have hident :
      9 * (2 + δ) ^ 2 / 2 * (2 * (1 + γ + γ ^ 2) * δ - (1 - γ) ^ 2 * (1 - δ / 2)) =
      50 * δ ^ 3 + 114 * δ ^ 2 + 81 * δ - 2 := by
    dsimp only [γ]; field_simp [hden_ne]; ring
  linarith

/-- **Minimal-CE Numerical Ceiling (DATG v6 §2):**
    `δ < 0.023880349` and `1000000000 / 1023880349 < ∑ q`. -/
theorem minimal_weighted_CE_delta_lt_0023880349 {n : ℕ}
    {D : OrientedDigraph n} {q x : Fin n → ℝ}
    (hMin : MinimalWeightedCH3CE n D q)
    (hq_eq : ∀ i : Fin n, q i + 3 * ∑ j ∈ D.outNbrs i, q j = 1)
    (hx_eq : ∀ i : Fin n, x i + 3 * ∑ j ∈ D.inNbrs i, x j = 1)
    (hqx_sum : (∑ i : Fin n, q i) = (∑ i : Fin n, x i)) :
    let δ : ℝ := 1 / (∑ i : Fin n, q i) - 1
    δ < 23880349 / 1000000000 ∧ (1000000000 : ℝ) / 1023880349 < ∑ i : Fin n, q i := by
  intro δ
  set P : ℝ := ∑ i : Fin n, q i
  have hP_pos : 0 < P := Finset.sum_pos (fun j _ => hMin.1.2.2.1 j) ⟨⟨0, hMin.1.1⟩, Finset.mem_univ _⟩
  have hP_lt : P < 1 := hMin.1.2.2.2.2
  have hδ_pos : 0 < δ := by
    have : 1 < 1 / P := by rwa [one_lt_div hP_pos]
    dsimp only [δ]; linarith
  have hcubic : 50 * δ ^ 3 + 114 * δ ^ 2 + 81 * δ - 2 ≤ 0 :=
    minimal_weighted_CE_cubic_delta_bound hMin hq_eq hx_eq hqx_sum
  have hδ_lt : δ < 23880349 / 1000000000 := by
    by_contra hge; push Not at hge
    set c : ℝ := 23880349 / 1000000000
    have hfc : 0 < 50 * c ^ 3 + 114 * c ^ 2 + 81 * c - 2 := by dsimp only [c]; norm_num
    have hmono : (δ - c) * (50 * (δ ^ 2 + δ * c + c ^ 2) + 114 * (δ + c) + 81) ≥ 0 :=
      mul_nonneg (sub_nonneg.mpr hge) (by dsimp only [c] at *; nlinarith [hδ_pos])
    nlinarith
  have hP_gt : (1000000000 : ℝ) / 1023880349 < P := by
    have h1 : 1 / P < 1023880349 / 1000000000 := by dsimp only [δ] at hδ_lt; linarith
    rw [div_lt_iff₀ hP_pos] at h1
    linarith
  exact ⟨hδ_lt, hP_gt⟩

/-! ### Part C — General Two-Free-Vector Hall Deficit Inequality (DATG v6 §1.1, Eq. 1) -/

/-- **Hall-Deficit Right-Gap Matrix Existence:**
    For any `b, d : Fin n → ℕ`, there exists a single deterministic `V : BlockMat D.adj b d ℚ`
    such that `finrank (ker (rightGapMap4 D a b d V)) ≤ ∑ i, a i * rightHallDeficitNat D i b d`
    simultaneously for EVERY `a : Fin n → ℕ`. -/
theorem exists_hall_deficit_rightGapMap4 {n : ℕ} (D : OrientedDigraph n)
    (b d : Fin n → ℕ) :
    ∃ V : BlockMat D.adj b d ℚ,
      ∀ (a : Fin n → ℕ),
        Module.finrank ℚ (LinearMap.ker (rightGapMap4 D a b d V)) ≤
          ∑ i : Fin n, a i * rightHallDeficitNat D i b d := by
  classical
  let defn (i : Fin n) : ℕ := rightHallDeficitNat D i b d
  let L (i : Fin n) := Σ j : { j : Fin n // D.adj i j = true }, Fin (b j.1)
  let G (i : Fin n) := Σ w : { w : Fin n // D.isGap i w = true }, Fin (d w.1)
  let R (i : Fin n) := G i ⊕ Fin (defn i)
  let t (i : Fin n) (p : L i) : Finset (R i) :=
    (Finset.univ.filter fun q : G i => D.adj p.1.1 q.1.1 = true).map
      ⟨Sum.inl, Sum.inl_injective⟩ ∪
    Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hmatch : ∀ i : Fin n, ∃ φ : L i → R i,
      Function.Injective φ ∧ ∀ (p : L i) (w : G i), φ p = Sum.inl w → D.adj p.1.1 w.1.1 = true :=
    fun i => by
      have hcond : ∀ T : Finset (L i), T.card ≤ (T.biUnion (t i)).card := fun T => by
        by_cases hT : T.Nonempty
        · let S : Finset (Fin n) := T.image fun p => p.1.1
          have hS_sub : S ⊆ D.outNbrs i := fun j hj => by
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.2⟩
          have hT_le : T.card ≤ ∑ j ∈ S, b j := by
            let big := S.sigma fun j => (Finset.univ : Finset (Fin (b j)))
            have hsub_big : T.image (fun p => (⟨p.1.1, p.2⟩ : Σ j : Fin n, Fin (b j))) ⊆ big := by
              intro x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
              exact Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_univ _⟩
            have hinj : Function.Injective (fun p : L i => (⟨p.1.1, p.2⟩ : Σ j : Fin n, Fin (b j))) := by
              rintro ⟨⟨j₁, h₁⟩, α₁⟩ ⟨⟨j₂, h₂⟩, α₂⟩ heq
              have hj : j₁ = j₂ := congrArg Sigma.fst heq; subst hj
              have hα : α₁ = α₂ := eq_of_heq (Sigma.mk.inj heq).2; subst hα; rfl
            calc T.card = (T.image fun p => (⟨p.1.1, p.2⟩ : Σ j : Fin n, Fin (b j))).card :=
                  (Finset.card_image_of_injective _ hinj).symm
              _ ≤ big.card := Finset.card_le_card hsub_big
              _ = ∑ j ∈ S, b j := by simp [big, Finset.card_sigma]
          let W : Finset (Fin n) := gapOut D i S
          let A_set : Finset (R i) :=
            (Finset.univ.filter fun q : G i => ∃ p ∈ T, D.adj p.1.1 q.1.1 = true).map
              ⟨Sum.inl, Sum.inl_injective⟩
          let B_set : Finset (R i) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
          have hdisj : Disjoint A_set B_set := by
            rw [Finset.disjoint_left]
            intro r hrA hrB
            obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hrA
            obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hrB
            exact Sum.inl_ne_inr heq.symm
          have hAB_sub : A_set ∪ B_set ⊆ T.biUnion (t i) := by
            intro r hr
            rcases Finset.mem_union.mp hr with hrA | hrB
            · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hrA
              obtain ⟨p, hpT, hpw⟩ := (Finset.mem_filter.mp hq).2
              refine Finset.mem_biUnion.mpr ⟨p, hpT, Finset.mem_union_left _ ?_⟩
              exact Finset.mem_map.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw⟩, rfl⟩
            · obtain ⟨p₀, hp₀⟩ := hT
              exact Finset.mem_biUnion.mpr ⟨p₀, hp₀, Finset.mem_union_right _ hrB⟩
          have hW_le_A : ∑ w ∈ W, d w ≤ A_set.card := by
            let bigW := W.sigma fun w => (Finset.univ : Finset (Fin (d w)))
            have hinjW : Function.Injective (fun q : G i => (⟨q.1.1, q.2⟩ : Σ w : Fin n, Fin (d w))) := by
              rintro ⟨⟨w₁, h₁⟩, γ₁⟩ ⟨⟨w₂, h₂⟩, γ₂⟩ heq
              have hw : w₁ = w₂ := congrArg Sigma.fst heq; subst hw
              have hγ : γ₁ = γ₂ := eq_of_heq (Sigma.mk.inj heq).2; subst hγ; rfl
            let G_flt := Finset.univ.filter fun q : G i => ∃ p ∈ T, D.adj p.1.1 q.1.1 = true
            have hsub_W : bigW ⊆ G_flt.image fun q => (⟨q.1.1, q.2⟩ : Σ w : Fin n, Fin (d w)) := by
              intro ⟨w, γ⟩ hmem
              have hwW : w ∈ W := (Finset.mem_sigma.mp hmem).1
              obtain ⟨hwG, j, hjS, hjw⟩ := Finset.mem_filter.mp hwW
              obtain ⟨p, hpT, hpj⟩ := Finset.mem_image.mp hjS
              have hwg : D.isGap i w = true := (D.isGap_iff_mem_gapNbrs i w).mpr hwG
              refine Finset.mem_image.mpr ⟨⟨⟨w, hwg⟩, γ⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hpT, by dsimp; rwa [hpj]⟩, rfl⟩
            calc ∑ w ∈ W, d w = bigW.card := by simp [bigW, Finset.card_sigma]
              _ ≤ (G_flt.image fun q => (⟨q.1.1, q.2⟩ : Σ w : Fin n, Fin (d w))).card :=
                  Finset.card_le_card hsub_W
              _ = G_flt.card := Finset.card_image_of_injective _ hinjW
              _ = A_set.card := (Finset.card_map _).symm
          have hB_card : B_set.card = defn i := by simp [B_set]
          calc T.card ≤ ∑ j ∈ S, b j := hT_le
            _ ≤ (∑ w ∈ W, d w) + defn i := le_add_rightHallDeficitNat D i b d hS_sub
            _ ≤ A_set.card + B_set.card := by rw [hB_card]; omega
            _ = (A_set ∪ B_set).card := (Finset.card_union_of_disjoint hdisj).symm
            _ ≤ (T.biUnion (t i)).card := Finset.card_le_card hAB_sub
        · rw [Finset.not_nonempty_iff_eq_empty] at hT; subst hT; simp
      obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective (t i)).mp hcond
      refine ⟨φ, hφ_inj, fun p w heq => ?_⟩
      have hm := hφ_mem p
      rw [heq] at hm
      rcases Finset.mem_union.mp hm with hl | hr
      · obtain ⟨q, hq, hqw⟩ := Finset.mem_map.mp hl
        have hEq : q = w := Sum.inl_injective hqw
        rw [← hEq]; exact (Finset.mem_filter.mp hq).2
      · obtain ⟨_, _, hne⟩ := Finset.mem_map.mp hr
        exact absurd hne.symm Sum.inl_ne_inr
  choose φ hφ_inj hφ_adj using hmatch
  let E := Σ e : { e : Fin n × Fin n // D.adj e.1 e.2 = true }, Fin (b e.1.1) × Fin (d e.1.2)
  let P (i : Fin n) : Matrix (L i) (L i) (MvPolynomial E ℚ) :=
    Matrix.of fun p q =>
      match hφ : φ i q with
      | Sum.inl w =>
          if h : D.adj p.1.1 w.1.1 = true then
            MvPolynomial.X ⟨⟨(p.1.1, w.1.1), h⟩, (p.2, w.2)⟩
          else 0
      | Sum.inr _ => if p = q then 1 else 0
  have hdet_ne : ∀ i : Fin n, (P i).det ≠ 0 := fun i => by
    let σ : E → ℚ := fun ⟨⟨(j, w), _⟩, (β, γ)⟩ =>
      if ∃ (hj : D.adj i j = true) (hw : D.isGap i w = true),
          φ i ⟨⟨j, hj⟩, β⟩ = Sum.inl ⟨⟨w, hw⟩, γ⟩
      then 1 else 0
    have hmap : (MvPolynomial.eval σ).mapMatrix (P i) = (1 : Matrix (L i) (L i) ℚ) := by
      ext p q
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, P, Matrix.of_apply, Matrix.one_apply]
      cases hφ : φ i q with
      | inr r => simp
      | inl w =>
          dsimp only
          by_cases hpq : p = q
          · subst hpq
            have hadj : D.adj p.1.1 w.1.1 = true := hφ_adj i p w hφ
            rw [dite_eq_left hadj, MvPolynomial.eval_X, ite_eq_left rfl]
            change (if ∃ (hj : D.adj i p.1.1 = true) (hw : D.isGap i w.1.1 = true),
                φ i ⟨⟨p.1.1, hj⟩, p.2⟩ = Sum.inl ⟨⟨w.1.1, hw⟩, w.2⟩ then (1 : ℚ) else 0) = 1
            exact ite_eq_left ⟨p.1.2, w.1.2, hφ⟩
          · rw [ite_eq_right hpq]
            by_cases hadj : D.adj p.1.1 w.1.1 = true
            · rw [dite_eq_left hadj, MvPolynomial.eval_X]
              refine ite_eq_right ?_
              rintro ⟨hj, hw, heq⟩
              have hp_eq : (⟨⟨p.1.1, hj⟩, p.2⟩ : L i) = p := rfl
              have hw_eq : (⟨⟨w.1.1, hw⟩, w.2⟩ : G i) = w := rfl
              rw [hp_eq, hw_eq] at heq
              exact hpq (hφ_inj i (heq.trans hφ.symm))
            · rw [dite_eq_right hadj, map_zero]
    intro hzero
    have hev : MvPolynomial.eval σ (P i).det = 1 := by
      rw [RingHom.map_det, hmap, Matrix.det_one]
    rw [hzero, map_zero] at hev
    norm_num at hev
  let F : MvPolynomial E ℚ := ∏ i : Fin n, (P i).det
  have hF_ne : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hdet_ne i
  have hex_v : ∃ v : E → ℚ, MvPolynomial.eval v F ≠ 0 := by
    by_contra hall; push Not at hall
    exact hF_ne (MvPolynomial.funext fun v => by rw [map_zero]; exact hall v)
  obtain ⟨v, hv⟩ := hex_v
  have hv_i : ∀ i : Fin n, ((MvPolynomial.eval v).mapMatrix (P i)).det ≠ 0 := fun i => by
    rw [← RingHom.map_det]
    intro h0; apply hv
    rw [show F = ∏ k : Fin n, (P k).det from rfl, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  let V : BlockMat D.adj b d ℚ := fun e => Matrix.of fun β γ => v ⟨e, (β, γ)⟩
  refine ⟨V, fun a => ?_⟩
  let S_dum (i : Fin n) := { q : L i // ∃ r : Fin (defn i), φ i q = Sum.inr r }
  let Φ : LinearMap.ker (rightGapMap4 D a b d V) →ₗ[ℚ]
      (∀ i : Fin n, Fin (a i) → S_dum i → ℚ) :=
    { toFun := fun X i α q => X.1 ⟨(i, q.1.1.1), q.1.1.2⟩ α q.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro X hΦ0
    apply Subtype.ext
    funext ⟨⟨i, j₀⟩, hij₀⟩
    apply Matrix.ext; intro α β₀
    let x : L i → ℚ := fun p => X.1 ⟨(i, p.1.1), p.1.2⟩ α p.2
    let M : Matrix (L i) (L i) ℚ := (MvPolynomial.eval v).mapMatrix (P i)
    have hvec : Matrix.vecMul x M = 0 := by
      funext q
      cases hφ : φ i q with
      | inr r =>
          have hsum_eq : Matrix.vecMul x M q = x q := by
            have hMpq : ∀ p : L i, M p q = if p = q then (1 : ℚ) else 0 := fun p => by
              dsimp only [M, P]
              simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
              have hsplit : (match hφ' : φ i q with
                  | Sum.inl w => if h : D.adj p.1.1 w.1.1 = true then
                      MvPolynomial.X (⟨⟨(p.1.1, w.1.1), h⟩, (p.2, w.2)⟩ : E) else 0
                  | Sum.inr _ => if p = q then (1 : MvPolynomial E ℚ) else 0) =
                if p = q then (1 : MvPolynomial E ℚ) else 0 := by
                split <;> rename_i h
                · exact absurd (h.symm.trans hφ) Sum.inl_ne_inr
                · rfl
              rw [hsplit]; split_ifs <;> simp
            change ∑ p : L i, x p * M p q = x q
            rw [Finset.sum_eq_single q]
            · simp [hMpq q]
            · intro p _ hp; simp [hMpq p, hp]
            · intro h; exact absurd (Finset.mem_univ q) h
          rw [hsum_eq]
          exact congrFun (congrFun (congrFun hΦ0 i) α) ⟨q, r, hφ⟩
      | inl w =>
          have h0 := congrFun (congrFun (congrFun X.2 ⟨(i, w.1.1), w.1.2⟩) α) w.2
          change (∑ j : Fin n, blockMatGet X.1 i j * blockMatGet V j w.1.1) α w.2 = 0 at h0
          rw [Matrix.sum_apply] at h0
          simp only [Matrix.mul_apply] at h0
          have hsum_eq : Matrix.vecMul x M q =
              ∑ j : Fin n, ∑ β : Fin (b j),
                blockMatGet X.1 i j α β * blockMatGet V j w.1.1 β w.2 := by
            have hR : ∑ j : Fin n, ∑ β : Fin (b j),
                  blockMatGet X.1 i j α β * blockMatGet V j w.1.1 β w.2 =
                ∑ p : L i, X.1 ⟨(i, p.1.1), p.1.2⟩ α p.2 *
                  blockMatGet V p.1.1 w.1.1 p.2 w.2 := by
              have hflt : ∑ j : Fin n, ∑ β : Fin (b j),
                    blockMatGet X.1 i j α β * blockMatGet V j w.1.1 β w.2 =
                  ∑ j : Fin n, if D.adj i j = true then
                    ∑ β : Fin (b j), blockMatGet X.1 i j α β * blockMatGet V j w.1.1 β w.2
                  else 0 :=
                Finset.sum_congr rfl fun j _ => by
                  by_cases hj : D.adj i j = true
                  · simp [hj]
                  · simp [hj, blockMatGet_eq_zero X.1 (Bool.eq_false_iff.mpr hj)]
              rw [hflt, ← Finset.sum_filter]
              refine (Finset.sum_sigma (Finset.univ.filter fun j : Fin n => D.adj i j = true)
                (fun j => (Finset.univ : Finset (Fin (b j))))
                (fun s => blockMatGet X.1 i s.1 α s.2 * blockMatGet V s.1 w.1.1 s.2 w.2)).symm.trans ?_
              refine Finset.sum_bij
                (fun s hs => ⟨⟨s.1, (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).2⟩, s.2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun s₁ _ s₂ _ heq => by
                  have h1 : s₁.1 = s₂.1 := congrArg (fun p : L i => p.1.1) heq
                  rcases s₁ with ⟨j₁, β₁⟩; rcases s₂ with ⟨j₂, β₂⟩; dsimp at h1; subst h1
                  have h2 : β₁ = β₂ := eq_of_heq (Sigma.mk.inj heq).2; subst h2; rfl)
                (fun p _ => ⟨⟨p.1.1, p.2⟩,
                  Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.2⟩, Finset.mem_univ _⟩,
                  by rcases p with ⟨⟨j, hj⟩, β⟩; rfl⟩)
                (fun s hs => by
                  have hj : D.adj i s.1 = true := (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).2
                  simp only [blockMatGet, hj, ↓reduceDIte])
            rw [hR]
            refine Finset.sum_congr rfl fun p _ => ?_
            have hMpq : M p q = blockMatGet V p.1.1 w.1.1 p.2 w.2 := by
              dsimp only [M, P]
              simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
              have hsplit : (match hφ' : φ i q with
                  | Sum.inl w' => if h : D.adj p.1.1 w'.1.1 = true then
                      MvPolynomial.X (⟨⟨(p.1.1, w'.1.1), h⟩, (p.2, w'.2)⟩ : E) else 0
                  | Sum.inr _ => if p = q then (1 : MvPolynomial E ℚ) else 0) =
                if h : D.adj p.1.1 w.1.1 = true then
                  MvPolynomial.X (⟨⟨(p.1.1, w.1.1), h⟩, (p.2, w.2)⟩ : E) else 0 := by
                split <;> rename_i h
                · have hw_eq : _ = w := Sum.inl_injective (h.symm.trans hφ); subst hw_eq; rfl
                · exact absurd (h.symm.trans hφ) Sum.inr_ne_inl
              rw [hsplit]
              by_cases hadj : D.adj p.1.1 w.1.1 = true
              · simp only [blockMatGet, hadj, ↓reduceDIte, MvPolynomial.eval_X, V, Matrix.of_apply]
              · have hf : D.adj p.1.1 w.1.1 = false := Bool.eq_false_iff.mpr hadj
                simp only [blockMatGet, hf, Bool.false_eq_true, ↓reduceDIte, map_zero, Matrix.zero_apply]
            dsimp only [x]; rw [hMpq]
          rw [hsum_eq, h0]; rfl
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (hv_i i)
    have hx0 : x = 0 := by
      have hmul := congrArg (fun u => Matrix.vecMul u M⁻¹) hvec
      simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M hunit, Matrix.vecMul_one,
        Matrix.zero_vecMul] at hmul
      exact hmul
    exact congrFun hx0 ⟨⟨j₀, hij₀⟩, β₀⟩
  have hcard_dum : ∀ i : Fin n, Fintype.card (S_dum i) ≤ defn i := fun i => by
    let ψ : S_dum i → Fin (defn i) := fun q =>
      match h : φ i q.1 with
      | Sum.inr r => r
      | Sum.inl w => False.elim (by obtain ⟨r, hr⟩ := q.2; rw [hr] at h; exact Sum.inr_ne_inl h)
    have hψ_inj : Function.Injective ψ := by
      intro q₁ q₂ heq
      obtain ⟨r₁, hr₁⟩ := q₁.2
      obtain ⟨r₂, hr₂⟩ := q₂.2
      have h1 : ψ q₁ = r₁ := by dsimp only [ψ]; split <;> [rename_i h; rename_i h]; exact Sum.inr_injective (hr₁.symm.trans h) |>.symm; exfalso; rw [hr₁] at h; exact Sum.inr_ne_inl h
      have h2 : ψ q₂ = r₂ := by dsimp only [ψ]; split <;> [rename_i h; rename_i h]; exact Sum.inr_injective (hr₂.symm.trans h) |>.symm; exfalso; rw [hr₂] at h; exact Sum.inr_ne_inl h
      have hr : r₁ = r₂ := h1.symm.trans (heq.trans h2)
      subst hr
      exact Subtype.ext (hφ_inj i (hr₁.trans hr₂.symm))
    simpa using Fintype.card_le_of_injective ψ hψ_inj
  calc Module.finrank ℚ (LinearMap.ker (rightGapMap4 D a b d V))
      ≤ Module.finrank ℚ (∀ i : Fin n, Fin (a i) → S_dum i → ℚ) :=
          LinearMap.finrank_le_finrank_of_injective hΦ_inj
    _ = ∑ i : Fin n, a i * Fintype.card (S_dum i) := by
          simp [Module.finrank_pi_fintype]
    _ ≤ ∑ i : Fin n, a i * defn i :=
          Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left (a i) (hcard_dum i)

private lemma four_vector_hall_deficit_rat {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle)
    (a b c d : Fin n → ℚ)
    (ha : ∀ i : Fin n, 0 ≤ a i) (hb : ∀ i : Fin n, 0 ≤ b i)
    (hc : ∀ i : Fin n, 0 ≤ c i) (hd : ∀ i : Fin n, 0 ≤ d i) :
    let defQ (i : Fin n) (u v : Fin n → ℚ) : ℚ :=
      (D.outNbrs i).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩
        fun S => (∑ j ∈ S, u j) - (∑ k ∈ gapOut D i S, v k)
    (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then a i * b j else 0) +
    (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then d i * c j else 0) -
    (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then a i * d j else 0) -
    (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then b i * c j else 0) ≤
    (∑ i : Fin n, a i * defQ i b d) + (∑ i : Fin n, d i * defQ i c a) := by
  intro defQ
  let L : ℕ := (∏ i : Fin n, (a i).den) * (∏ i : Fin n, (b i).den) *
      (∏ i : Fin n, (c i).den) * (∏ i : Fin n, (d i).den)
  have hL_pos : 0 < L := by
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_) ?_ <;>
      exact Finset.prod_pos fun i _ => (by positivity : 0 < _)
  have hL_qpos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL_pos
  have ha_dvd : ∀ i : Fin n, (a i).den ∣ L := fun i =>
    dvd_trans (Finset.dvd_prod_of_mem (fun k : Fin n => (a k).den) (Finset.mem_univ i))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  have hb_dvd : ∀ i : Fin n, (b i).den ∣ L := fun i =>
    dvd_trans (Finset.dvd_prod_of_mem (fun k : Fin n => (b k).den) (Finset.mem_univ i))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have hc_dvd : ∀ i : Fin n, (c i).den ∣ L := fun i =>
    dvd_trans (Finset.dvd_prod_of_mem (fun k : Fin n => (c k).den) (Finset.mem_univ i))
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hd_dvd : ∀ i : Fin n, (d i).den ∣ L := fun i =>
    dvd_trans (Finset.dvd_prod_of_mem (fun k : Fin n => (d k).den) (Finset.mem_univ i)) (dvd_mul_left _ _)
  let scale (u : Fin n → ℚ) (i : Fin n) : ℕ := (u i).num.toNat * (L / (u i).den)
  have hscale_cast : ∀ (u : Fin n → ℚ), (∀ i, 0 ≤ u i) → (∀ i, (u i).den ∣ L) →
      ∀ i : Fin n, (scale u i : ℚ) = (L : ℚ) * u i := fun u hu hdvd i => by
    have hnn : 0 ≤ (u i).num := Rat.num_nonneg.mpr (hu i)
    have hnum : ((u i).num.toNat : ℚ) = ((u i).num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnn
    have hd_mul : ((L / (u i).den : ℕ) : ℚ) * ((u i).den : ℚ) = (L : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvd i)
    have hq_mul : ((u i).den : ℚ) * u i = ((u i).num : ℚ) := by
      have hne : ((u i).den : ℚ) ≠ 0 := by exact_mod_cast (u i).den_ne_zero
      have h := Rat.num_div_den (u i)
      rw [div_eq_iff hne] at h; exact (mul_comm _ _).trans h.symm
    calc (scale u i : ℚ) = ((u i).num : ℚ) * ((L / (u i).den : ℕ) : ℚ) := by push_cast [scale]; rw [hnum]
      _ = (((u i).den : ℚ) * u i) * ((L / (u i).den : ℕ) : ℚ) := by rw [hq_mul]
      _ = (((L / (u i).den : ℕ) : ℚ) * ((u i).den : ℚ)) * u i := by ring
      _ = (L : ℚ) * u i := by rw [hd_mul]
  let an := scale a; let bn := scale b; let cn := scale c; let dn := scale d
  have han := hscale_cast a ha ha_dvd
  have hbn := hscale_cast b hb hb_dvd
  have hcn := hscale_cast c hc hc_dvd
  have hdn := hscale_cast d hd hd_dvd
  obtain ⟨V, hV⟩ := exists_hall_deficit_rightGapMap4 D bn dn
  obtain ⟨U, hU⟩ := exists_hall_deficit_rightGapMap4 D cn an
  have hk1 : Module.finrank ℚ (LinearMap.ker (stackedGapMap4 D an bn cn dn U V)) ≤
      ∑ i : Fin n, an i * rightHallDeficitNat D i bn dn := by
    have hle : LinearMap.ker (stackedGapMap4 D an bn cn dn U V) ≤
        LinearMap.ker (rightGapMap4 D an bn dn V) := fun X hX => congrArg Prod.snd hX
    exact (Submodule.finrank_mono hle).trans (hV an)
  have hk2 : Module.finrank ℚ (LinearMap.ker (stackedGapMap4 D dn cn bn an V U)) ≤
      ∑ i : Fin n, dn i * rightHallDeficitNat D i cn an := by
    have hle : LinearMap.ker (stackedGapMap4 D dn cn bn an V U) ≤
        LinearMap.ker (rightGapMap4 D dn cn an U) := fun X hX => congrArg Prod.snd hX
    exact (Submodule.finrank_mono hle).trans (hU dn)
  have ⟨_, _, hchi⟩ := four_vector_gap_complex_exact_cohomology D hfree an bn cn dn U V
  have hnat :
      (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then an i * bn j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then dn i * cn j else 0) ≤
      (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then an i * dn j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then bn i * cn j else 0) +
      (∑ i : Fin n, an i * rightHallDeficitNat D i bn dn) +
      (∑ i : Fin n, dn i * rightHallDeficitNat D i cn an) := by omega
  have hQ :
      ((∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then an i * bn j else 0 : ℕ) : ℚ) +
      ((∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then dn i * cn j else 0 : ℕ) : ℚ) ≤
      ((∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then an i * dn j else 0 : ℕ) : ℚ) +
      ((∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then bn i * cn j else 0 : ℕ) : ℚ) +
      ((∑ i : Fin n, an i * rightHallDeficitNat D i bn dn : ℕ) : ℚ) +
      ((∑ i : Fin n, dn i * rightHallDeficitNat D i cn an : ℕ) : ℚ) := by exact_mod_cast hnat
  have hdef_le : ∀ (u v : Fin n → ℚ), (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
      (∀ i, (u i).den ∣ L) → (∀ i, (v i).den ∣ L) →
      ∀ i : Fin n, (rightHallDeficitNat D i (scale u) (scale v) : ℚ) ≤ (L : ℚ) * defQ i u v :=
    fun u v hu hv hdu hdv i => by
      have hnonneg : (0 : ℚ) ≤ defQ i u v := by
        have h := Finset.le_sup' (f := fun S => (∑ j ∈ S, u j) - (∑ k ∈ gapOut D i S, v k))
          (Finset.empty_mem_powerset (D.outNbrs i))
        have hg : gapOut D i ∅ = ∅ := by simp [gapOut]
        rw [hg, Finset.sum_empty, Finset.sum_empty, sub_self] at h; exact h
      obtain ⟨S, hS_mem, hS_eq⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.empty_mem_powerset _⟩
        (fun S => (∑ j ∈ S, scale u j) - (∑ k ∈ gapOut D i S, scale v k))
      change (rightHallDeficitNat D i (scale u) (scale v) : ℚ) ≤ _
      dsimp only [rightHallDeficitNat]; rw [hS_eq]
      by_cases hle : ∑ j ∈ S, scale u j ≤ ∑ k ∈ gapOut D i S, scale v k
      · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; exact mul_nonneg (le_of_lt hL_qpos) hnonneg
      · push Not at hle
        rw [Nat.cast_sub (le_of_lt hle)]; push_cast
        simp_rw [hscale_cast u hu hdu, hscale_cast v hv hdv, ← Finset.mul_sum, ← mul_sub]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (f := fun T => (∑ j ∈ T, u j) - (∑ k ∈ gapOut D i T, v k)) hS_mem)
          (le_of_lt hL_qpos)
  have hcast_prod : ∀ (R : Fin n → Fin n → Bool) (u v : Fin n → ℚ)
      (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hdu : ∀ i, (u i).den ∣ L) (hdv : ∀ i, (v i).den ∣ L),
      ((∑ i : Fin n, ∑ j : Fin n, if R i j = true then scale u i * scale v j else 0 : ℕ) : ℚ) =
      (L : ℚ) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, if R i j = true then u i * v j else 0 :=
    fun R u v hu hv hdu hdv => by
      push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : R i j = true <;> simp [h, hscale_cast u hu hdu i, hscale_cast v hv hdv j]; ring
  rw [hcast_prod D.adj a b ha hb ha_dvd hb_dvd,
      hcast_prod D.adj d c hd hc hd_dvd hc_dvd,
      hcast_prod D.isGap a d ha hd ha_dvd hd_dvd,
      hcast_prod D.isGap b c hb hc hb_dvd hc_dvd] at hQ
  have hD1 : ((∑ i : Fin n, an i * rightHallDeficitNat D i bn dn : ℕ) : ℚ) ≤
      (L : ℚ) ^ 2 * ∑ i : Fin n, a i * defQ i b d := by
    push_cast; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    rw [han i]
    have hmul := mul_le_mul_of_nonneg_left (hdef_le b d hb hd hb_dvd hd_dvd i)
      (mul_nonneg (le_of_lt hL_qpos) (ha i))
    linarith
  have hD2 : ((∑ i : Fin n, dn i * rightHallDeficitNat D i cn an : ℕ) : ℚ) ≤
      (L : ℚ) ^ 2 * ∑ i : Fin n, d i * defQ i c a := by
    push_cast; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    rw [hdn i]
    have hmul := mul_le_mul_of_nonneg_left (hdef_le c a hc ha hc_dvd ha_dvd i)
      (mul_nonneg (le_of_lt hL_qpos) (hd i))
    linarith
  have hL2_pos : (0 : ℚ) < (L : ℚ) ^ 2 := sq_pos_of_pos hL_qpos
  nlinarith [hQ, hD1, hD2, hL2_pos]

/-- **General Two-Free-Vector Hall Deficit Inequality (DATG v6 §1.1, Eq. 1):**
    For EVERY finite oriented `C_3`-free digraph `D` and ANY four nonnegative real weight
    vectors `a, b, c, d : Fin n → ℝ`:
    `m(a, b) + m(d, c) - g(a, d) - g(b, c) ≤ ∑ i, a i * D_i(b, d) + ∑ i, d i * D_i(c, a)`. -/
theorem four_vector_gap_complex_hall_deficit_bound {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle)
    (a b c d : Fin n → ℝ)
    (ha : ∀ i : Fin n, 0 ≤ a i) (hb : ∀ i : Fin n, 0 ≤ b i)
    (hc : ∀ i : Fin n, 0 ≤ c i) (hd : ∀ i : Fin n, 0 ≤ d i) :
    (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then a i * b j else 0) +
    (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then d i * c j else 0) -
    (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then a i * d j else 0) -
    (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then b i * c j else 0) ≤
    (∑ i : Fin n, a i * rightHallDeficit D i b d) +
    (∑ i : Fin n, d i * rightHallDeficit D i c a) := by
  have happrox : ∀ (u : Fin n → ℝ), (∀ i, 0 ≤ u i) → ∀ m : ℕ,
      ∃ q : Fin n → ℚ, (∀ i, 0 ≤ q i) ∧ ∀ i, u i ≤ (q i : ℝ) ∧ (q i : ℝ) ≤ u i + 1 / ((m : ℝ) + 1) :=
    fun u hu m => by
      have hex : ∀ i : Fin n, ∃ q : ℚ, u i < (q : ℝ) ∧ (q : ℝ) < u i + 1 / ((m : ℝ) + 1) :=
        fun i => exists_rat_btwn (lt_add_of_pos_right (u i) (by positivity))
      choose q hlo hhi using hex
      refine ⟨q, fun i => ?_, fun i => ⟨le_of_lt (hlo i), le_of_lt (hhi i)⟩⟩
      have : (0 : ℝ) ≤ (q i : ℝ) := le_trans (hu i) (le_of_lt (hlo i))
      exact_mod_cast this
  choose aq haq_nn haq_err using happrox a ha
  choose bq hbq_nn hbq_err using happrox b hb
  choose cq hcq_nn hcq_err using happrox c hc
  choose dq hdq_nn hdq_err using happrox d hd
  have hε_lim : Filter.Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hlim : ∀ (u : Fin n → ℝ) (uq : ℕ → Fin n → ℚ),
      (∀ m i, u i ≤ (uq m i : ℝ) ∧ (uq m i : ℝ) ≤ u i + 1 / ((m : ℝ) + 1)) →
      ∀ i : Fin n, Filter.Tendsto (fun m => (uq m i : ℝ)) Filter.atTop (nhds (u i)) :=
    fun u uq herr i => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hε_lim
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(herr m i).1])]
      linarith [(herr m i).2]
  have halim := hlim a aq haq_err
  have hblim := hlim b bq hbq_err
  have hclim := hlim c cq hcq_err
  have hdlim := hlim d dq hdq_err
  have hprod_lim : ∀ (R : Fin n → Fin n → Bool) (u v : Fin n → ℝ) (uq vq : ℕ → Fin n → ℚ),
      (∀ i, Filter.Tendsto (fun m => (uq m i : ℝ)) Filter.atTop (nhds (u i))) →
      (∀ i, Filter.Tendsto (fun m => (vq m i : ℝ)) Filter.atTop (nhds (v i))) →
      Filter.Tendsto (fun m => ∑ i : Fin n, ∑ j : Fin n, if R i j = true then (uq m i : ℝ) * (vq m j : ℝ) else 0)
        Filter.atTop (nhds (∑ i : Fin n, ∑ j : Fin n, if R i j = true then u i * v j else 0)) :=
    fun R u v uq vq hu hv =>
      tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ => by
          by_cases h : R i j = true <;> simp [h]
          exact (hu i).mul (hv j)
  have hLHS_lim :=
    (((hprod_lim D.adj a b aq bq halim hblim).add
      (hprod_lim D.adj d c dq cq hdlim hclim)).sub
      (hprod_lim D.isGap a d aq dq halim hdlim)).sub
      (hprod_lim D.isGap b c bq cq hblim hclim)
  have hdef_up : ∀ (u v : Fin n → ℝ) (uq vq : Fin n → ℚ) (ε : ℝ),
      0 ≤ ε →
      (∀ i, u i ≤ (uq i : ℝ) ∧ (uq i : ℝ) ≤ u i + ε) →
      (∀ i, v i ≤ (vq i : ℝ) ∧ (vq i : ℝ) ≤ v i + ε) →
      ∀ i : Fin n,
        rightHallDeficit D i (fun j => (uq j : ℝ)) (fun k => (vq k : ℝ)) ≤
        rightHallDeficit D i u v + (n : ℝ) * ε :=
    fun u v uq vq ε hε hu hv i => by
      refine Finset.sup'_le _ _ fun S hS => ?_
      have h1 : ∑ j ∈ S, (uq j : ℝ) ≤ (∑ j ∈ S, u j) + (S.card : ℝ) * ε := by
        calc ∑ j ∈ S, (uq j : ℝ) ≤ ∑ j ∈ S, (u j + ε) := Finset.sum_le_sum fun j _ => (hu j).2
          _ = (∑ j ∈ S, u j) + (S.card : ℝ) * ε := by simp [Finset.sum_add_distrib]
      have h2 : ∑ k ∈ gapOut D i S, v k ≤ ∑ k ∈ gapOut D i S, (vq k : ℝ) :=
        Finset.sum_le_sum fun k _ => (hv k).1
      have hSc : (S.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ S).trans (by simp)
      have hle := le_rightHallDeficit D i u v (Finset.mem_powerset.mp hS)
      nlinarith
  have hdefQ_eq : ∀ (u v : Fin n → ℚ) (i : Fin n),
      (((D.outNbrs i).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩
        fun S => (∑ j ∈ S, u j) - (∑ k ∈ gapOut D i S, v k) : ℚ) : ℝ) =
      rightHallDeficit D i (fun j => (u j : ℝ)) (fun k => (v k : ℝ)) := fun u v i => by
    obtain ⟨S, hS_mem, hS_eq⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.empty_mem_powerset _⟩
      (fun S => (∑ j ∈ S, u j) - (∑ k ∈ gapOut D i S, v k))
    rw [hS_eq]; apply le_antisymm
    · push_cast; exact Finset.le_sup'
        (f := fun T => (∑ j ∈ T, (u j : ℝ)) - (∑ k ∈ gapOut D i T, (v k : ℝ))) hS_mem
    · refine Finset.sup'_le _ _ fun T hT => ?_
      have h : (∑ j ∈ T, u j) - (∑ k ∈ gapOut D i T, v k) ≤
          (∑ j ∈ S, u j) - (∑ k ∈ gapOut D i S, v k) := by
        rw [← hS_eq]
        exact Finset.le_sup' (f := fun T => (∑ j ∈ T, u j) - (∑ k ∈ gapOut D i T, v k)) hT
      have hR : (((∑ j ∈ T, u j) - (∑ k ∈ gapOut D i T, v k) : ℚ) : ℝ) ≤
          (((∑ j ∈ S, u j) - (∑ k ∈ gapOut D i S, v k) : ℚ) : ℝ) := by exact_mod_cast h
      push_cast at hR ⊢; exact hR
  have hRHS_lim : Filter.Tendsto (fun m : ℕ =>
      (∑ i : Fin n, (aq m i : ℝ) * (rightHallDeficit D i b d + (n : ℝ) * (1 / ((m : ℝ) + 1)))) +
      (∑ i : Fin n, (dq m i : ℝ) * (rightHallDeficit D i c a + (n : ℝ) * (1 / ((m : ℝ) + 1)))))
      Filter.atTop
      (nhds ((∑ i : Fin n, a i * rightHallDeficit D i b d) +
            (∑ i : Fin n, d i * rightHallDeficit D i c a))) := by
    refine Filter.Tendsto.add ?_ ?_
    · refine tendsto_finsetSum Finset.univ fun i _ => ?_
      have h2 : Filter.Tendsto (fun m : ℕ => rightHallDeficit D i b d + (n : ℝ) * (1 / ((m : ℝ) + 1)))
          Filter.atTop (nhds (rightHallDeficit D i b d + (n : ℝ) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hε_lim)
      simpa using (halim i).mul h2
    · refine tendsto_finsetSum Finset.univ fun i _ => ?_
      have h2 : Filter.Tendsto (fun m : ℕ => rightHallDeficit D i c a + (n : ℝ) * (1 / ((m : ℝ) + 1)))
          Filter.atTop (nhds (rightHallDeficit D i c a + (n : ℝ) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hε_lim)
      simpa using (hdlim i).mul h2
  refine le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Filter.Eventually.of_forall fun m => ?_)
  have hq := four_vector_hall_deficit_rat D hfree (aq m) (bq m) (cq m) (dq m)
    (haq_nn m) (hbq_nn m) (hcq_nn m) (hdq_nn m)
  have hR : (((∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then aq m i * bq m j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then dq m i * cq m j else 0) -
      (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then aq m i * dq m j else 0) -
      (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then bq m i * cq m j else 0) : ℚ) : ℝ) ≤
      (((∑ i : Fin n, aq m i * ((D.outNbrs i).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩
          fun S => (∑ j ∈ S, bq m j) - (∑ k ∈ gapOut D i S, dq m k))) +
        (∑ i : Fin n, dq m i * ((D.outNbrs i).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩
          fun S => (∑ j ∈ S, cq m j) - (∑ k ∈ gapOut D i S, aq m k))) : ℚ) : ℝ) := by
    exact_mod_cast hq
  push_cast at hR
  simp_rw [hdefQ_eq] at hR
  have hcast_ite : ∀ (p : Prop) [Decidable p] (r : ℚ),
      (((if p then r else 0) : ℚ) : ℝ) = if p then (r : ℝ) else 0 := fun p _ r => by
    split_ifs <;> norm_num
  have hLHS_eq :
      (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then (aq m i : ℝ) * (bq m j : ℝ) else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then (dq m i : ℝ) * (cq m j : ℝ) else 0) -
      (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then (aq m i : ℝ) * (dq m j : ℝ) else 0) -
      (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then (bq m i : ℝ) * (cq m j : ℝ) else 0) ≤
      (∑ i : Fin n, (aq m i : ℝ) * rightHallDeficit D i (fun j => (bq m j : ℝ)) (fun k => (dq m k : ℝ))) +
      (∑ i : Fin n, (dq m i : ℝ) * rightHallDeficit D i (fun j => (cq m j : ℝ)) (fun k => (aq m k : ℝ))) := by
    simpa only [hcast_ite, Rat.cast_mul] using hR
  refine hLHS_eq.trans (add_le_add ?_ ?_)
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left
        (hdef_up b d (bq m) (dq m) (1 / ((m : ℝ) + 1)) (by positivity) (hbq_err m) (hdq_err m) i)
        (by exact_mod_cast haq_nn m i)
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left
        (hdef_up c a (cq m) (aq m) (1 / ((m : ℝ) + 1)) (by positivity) (hcq_err m) (haq_err m) i)
        (by exact_mod_cast hdq_nn m i)

/-! ### Part D — Two-Free-Vector Cut Marginals & Exact Global Error Budget (DATG v6 §1.1, v7) -/

/-- **Two-Free-Vector Simultaneous Cut Marginals (DATG v6 Eq. 2, v7 Interfaces):**
    For EVERY finite oriented `C_3`-free digraph `D` and ANY nonnegative `x, b : Fin n → ℝ`
    with `∑ i, x i = 1`, there exists a conditional probability distribution `μ i` on
    `(D.outNbrs i).powerset` such that for every `j : Fin n`:
    - `F_j ≥ x(I_j) - b(G_j)`,
    - `H_j ≤ x(G_j) - b(O_j) + D_j(b, x)`. -/
theorem exists_two_free_vector_cut_marginals {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle)
    (x b : Fin n → ℝ)
    (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hb_nn : ∀ i : Fin n, 0 ≤ b i)
    (_hx_sum : ∑ i : Fin n, x i = 1) :
    ∃ μ : Fin n → Finset (Fin n) → ℝ,
      (∀ i S, 0 ≤ μ i S) ∧
      (∀ i, ∑ S ∈ (D.outNbrs i).powerset, μ i S = 1) ∧
      (∀ j : Fin n,
        (∑ i ∈ D.inNbrs j, x i) - (∑ k ∈ D.gapNbrs j, b k) ≤
          ∑ i : Fin n, x i * ∑ S ∈ (D.outNbrs i).powerset, if j ∈ S then μ i S else 0) ∧
      (∀ j : Fin n,
        (∑ i : Fin n, x i * ∑ S ∈ (D.outNbrs i).powerset, if j ∈ gapOut D i S then μ i S else 0) ≤
          (∑ k ∈ D.gapNbrs j, x k) - (∑ k ∈ D.outNbrs j, b k) + rightHallDeficit D j b x) := by
  let Fmap (μ : Fin n → Finset (Fin n) → ℝ) (j : Fin n) : ℝ :=
    ∑ i : Fin n, x i * ∑ S ∈ (D.outNbrs i).powerset, if j ∈ S then μ i S else 0
  let Hmap (μ : Fin n → Finset (Fin n) → ℝ) (j : Fin n) : ℝ :=
    ∑ i : Fin n, x i * ∑ S ∈ (D.outNbrs i).powerset, if j ∈ gapOut D i S then μ i S else 0
  let lo (j : Fin n) : ℝ := (∑ i ∈ D.inNbrs j, x i) - (∑ k ∈ D.gapNbrs j, b k)
  let hi (j : Fin n) : ℝ :=
    (∑ k ∈ D.gapNbrs j, x k) - (∑ k ∈ D.outNbrs j, b k) + rightHallDeficit D j b x
  let Mset : Set (Fin n → Finset (Fin n) → ℝ) :=
    { μ | (∀ i S, 0 ≤ μ i S) ∧
          (∀ i S, S ∉ (D.outNbrs i).powerset → μ i S = 0) ∧
          (∀ i, ∑ S ∈ (D.outNbrs i).powerset, μ i S = 1) }
  have hM_comp : IsCompact Mset := by
    have hsub : Mset ⊆ Set.pi Set.univ fun _ : Fin n =>
        Set.pi Set.univ fun _ : Finset (Fin n) => Set.Icc (0 : ℝ) 1 := fun μ hμ i _ S _ =>
      ⟨hμ.1 i S, by
        by_cases hS : S ∈ (D.outNbrs i).powerset
        · exact (Finset.single_le_sum (fun T _ => hμ.1 i T) hS).trans (le_of_eq (hμ.2.2 i))
        · rw [hμ.2.1 i S hS]; norm_num⟩
    have hcl : IsClosed Mset := by
      have hEq : Mset =
          (⋂ (i : Fin n) (S : Finset (Fin n)), { μ : Fin n → Finset (Fin n) → ℝ | 0 ≤ μ i S }) ∩
          ((⋂ (i : Fin n) (S : Finset (Fin n)),
              { μ | S ∉ (D.outNbrs i).powerset → μ i S = 0 }) ∩
           (⋂ i : Fin n, { μ | ∑ S ∈ (D.outNbrs i).powerset, μ i S = 1 })) := by
        ext μ; simp [Mset]
      rw [hEq]
      refine IsClosed.inter
        (isClosed_iInter fun i => isClosed_iInter fun S =>
          isClosed_le continuous_const ((continuous_apply S).comp (continuous_apply i)))
        (IsClosed.inter
          (isClosed_iInter fun i => isClosed_iInter fun S => by
            by_cases hS : S ⊆ D.outNbrs i
            · simp [hS]
            · simpa [hS] using isClosed_eq ((continuous_apply S).comp (continuous_apply i)) continuous_const)
          (isClosed_iInter fun i =>
            isClosed_eq (continuous_finsetSum _ fun S _ => (continuous_apply S).comp (continuous_apply i))
              continuous_const))
    exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub
  have hM_ne : Mset.Nonempty :=
    ⟨fun _ S => if S = ∅ then 1 else 0,
     fun _ S => by dsimp only; split_ifs <;> norm_num,
     fun i S hS => by
       have : S ≠ ∅ := fun h => hS (h ▸ Finset.empty_mem_powerset _)
       simp [this],
     fun i => by simp⟩
  let K : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    { uv | ∃ μ ∈ Mset, (∀ j, uv.1 j ≤ Fmap μ j) ∧ (∀ j, Hmap μ j ≤ uv.2 j) }
  have hK_conv : Convex ℝ K := by
    rintro ⟨u₁, v₁⟩ ⟨μ₁, hμ₁, hF₁, hH₁⟩ ⟨u₂, v₂⟩ ⟨μ₂, hμ₂, hF₂, hH₂⟩ s t hs ht hst
    refine ⟨s • μ₁ + t • μ₂, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i S; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hμ₁.1 i S, hμ₂.1 i S]
    · intro i S hS; simp [hμ₁.2.1 i S hS, hμ₂.2.1 i S hS]
    · intro i
      calc ∑ S ∈ (D.outNbrs i).powerset, (s * μ₁ i S + t * μ₂ i S)
          = s * (∑ S ∈ (D.outNbrs i).powerset, μ₁ i S) +
            t * (∑ S ∈ (D.outNbrs i).powerset, μ₂ i S) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 1 := by rw [hμ₁.2.2 i, hμ₂.2.2 i]; linarith
    · intro j
      have hlin : Fmap (s • μ₁ + t • μ₂) j = s * Fmap μ₁ j + t * Fmap μ₂ j := by
        dsimp only [Fmap]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hinner : ∑ S ∈ (D.outNbrs i).powerset, (if j ∈ S then s * μ₁ i S + t * μ₂ i S else 0) =
            s * (∑ S ∈ (D.outNbrs i).powerset, if j ∈ S then μ₁ i S else 0) +
            t * (∑ S ∈ (D.outNbrs i).powerset, if j ∈ S then μ₂ i S else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
        change x i * ∑ S ∈ (D.outNbrs i).powerset, (if j ∈ S then s * μ₁ i S + t * μ₂ i S else 0) = _
        rw [hinner]; ring
      rw [hlin]; simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hF₁ j, hF₂ j]
    · intro j
      have hlin : Hmap (s • μ₁ + t • μ₂) j = s * Hmap μ₁ j + t * Hmap μ₂ j := by
        dsimp only [Hmap]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hinner : ∑ S ∈ (D.outNbrs i).powerset,
              (if j ∈ gapOut D i S then s * μ₁ i S + t * μ₂ i S else 0) =
            s * (∑ S ∈ (D.outNbrs i).powerset, if j ∈ gapOut D i S then μ₁ i S else 0) +
            t * (∑ S ∈ (D.outNbrs i).powerset, if j ∈ gapOut D i S then μ₂ i S else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
        change x i * ∑ S ∈ (D.outNbrs i).powerset,
          (if j ∈ gapOut D i S then s * μ₁ i S + t * μ₂ i S else 0) = _
        rw [hinner]; ring
      rw [hlin]; simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hH₁ j, hH₂ j]
  have hK_closed : IsClosed K := by
    rw [← isSeqClosed_iff_isClosed]
    intro uvs uv huvs hlim
    choose μs hμs_mem hμs_F hμs_H using huvs
    obtain ⟨μ, hμ_mem, φ, hφ_mono, hφ_lim⟩ := hM_comp.tendsto_subseq hμs_mem
    have hμ_lim : ∀ i S, Filter.Tendsto (fun m => μs (φ m) i S) Filter.atTop (nhds (μ i S)) :=
      fun i S => (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hφ_lim) i)) S
    refine ⟨μ, hμ_mem, fun j => ?_, fun j => ?_⟩
    · have hL : Filter.Tendsto (fun m => (uvs (φ m)).1 j) Filter.atTop (nhds (uv.1 j)) :=
        (tendsto_pi_nhds.mp (continuous_fst.continuousAt.tendsto.comp hlim) j).comp hφ_mono.tendsto_atTop
      have hR : Filter.Tendsto (fun m => Fmap (μs (φ m)) j) Filter.atTop (nhds (Fmap μ j)) :=
        tendsto_finsetSum Finset.univ fun i _ =>
          tendsto_const_nhds.mul (tendsto_finsetSum _ fun S _ => by
            by_cases hj : j ∈ S <;> simp [hj, hμ_lim i S])
      exact le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun m => hμs_F (φ m) j)
    · have hL : Filter.Tendsto (fun m => Hmap (μs (φ m)) j) Filter.atTop (nhds (Hmap μ j)) :=
        tendsto_finsetSum Finset.univ fun i _ =>
          tendsto_const_nhds.mul (tendsto_finsetSum _ fun S _ => by
            by_cases hj : j ∈ gapOut D i S <;> simp [hj, hμ_lim i S])
      have hR : Filter.Tendsto (fun m => (uvs (φ m)).2 j) Filter.atTop (nhds (uv.2 j)) :=
        (tendsto_pi_nhds.mp (continuous_snd.continuousAt.tendsto.comp hlim) j).comp hφ_mono.tendsto_atTop
      exact le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun m => hμs_H (φ m) j)
  have hmem : (lo, hi) ∈ K := by
    by_contra hnot
    obtain ⟨f, α, hsep_pt, hsep_K⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hnot
    let c : Fin n → ℝ := fun j => -f (Pi.single j 1, 0)
    let a : Fin n → ℝ := fun j => f (0, Pi.single j 1)
    have hf_eq : ∀ (u v : Fin n → ℝ), f (u, v) = (∑ j : Fin n, a j * v j) - (∑ j : Fin n, c j * u j) :=
      fun u v => by
        have huv : (u, v) = (∑ j : Fin n, u j • (Pi.single j (1 : ℝ), (0 : Fin n → ℝ))) +
            (∑ j : Fin n, v j • ((0 : Fin n → ℝ), Pi.single j (1 : ℝ))) := by
          apply Prod.ext
          · ext j; simp [Prod.fst_sum, Pi.single_apply]
          · ext j; simp [Prod.snd_sum, Pi.single_apply]
        conv_lhs => rw [huv]
        rw [map_add, map_sum, map_sum]
        simp only [map_smul, smul_eq_mul, a, c]
        simp_rw [neg_mul]
        rw [Finset.sum_neg_distrib, sub_neg_eq_add, add_comm]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    obtain ⟨μ₀, hμ₀⟩ := hM_ne
    have hc_nn : ∀ j : Fin n, 0 ≤ c j := fun j => by
      by_contra hneg; push Not at hneg
      let t : ℝ := max 0 ((f (Fmap μ₀, Hmap μ₀) - α) / (-c j)) + 1
      have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
      have hmemK : (Fmap μ₀ - t • Pi.single j (1 : ℝ), Hmap μ₀) ∈ K :=
        ⟨μ₀, hμ₀, fun k => by
          have hk : 0 ≤ (Pi.single j (1 : ℝ) : Fin n → ℝ) k := by
            simp only [Pi.single_apply]; split_ifs <;> norm_num
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; nlinarith,
         fun _ => le_rfl⟩
      have hgt := hsep_K _ hmemK
      rw [hf_eq] at hgt
      have h0 : f (Fmap μ₀, Hmap μ₀) = (∑ k, a k * Hmap μ₀ k) - (∑ k, c k * Fmap μ₀ k) := hf_eq _ _
      have hsum : ∑ k : Fin n, c k * (Fmap μ₀ k - t * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) =
          (∑ k : Fin n, c k * Fmap μ₀ k) - t * c j := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1; rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ j) h
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hgt
      rw [hsum] at hgt
      have htm : (f (Fmap μ₀, Hmap μ₀) - α) / (-c j) < t := by
        dsimp only [t]; linarith [le_max_right 0 ((f (Fmap μ₀, Hmap μ₀) - α) / (-c j))]
      have hmul := mul_lt_mul_of_pos_right htm (by linarith : 0 < -c j)
      rw [div_mul_cancel₀ _ (by linarith : -c j ≠ 0)] at hmul
      linarith
    have ha_nn : ∀ j : Fin n, 0 ≤ a j := fun j => by
      by_contra hneg; push Not at hneg
      let t : ℝ := max 0 ((f (Fmap μ₀, Hmap μ₀) - α) / (-a j)) + 1
      have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
      have hmemK : (Fmap μ₀, Hmap μ₀ + t • Pi.single j (1 : ℝ)) ∈ K :=
        ⟨μ₀, hμ₀, fun _ => le_rfl, fun k => by
          have hk : 0 ≤ (Pi.single j (1 : ℝ) : Fin n → ℝ) k := by
            simp only [Pi.single_apply]; split_ifs <;> norm_num
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith⟩
      have hgt := hsep_K _ hmemK
      rw [hf_eq] at hgt
      have h0 : f (Fmap μ₀, Hmap μ₀) = (∑ k, a k * Hmap μ₀ k) - (∑ k, c k * Fmap μ₀ k) := hf_eq _ _
      have hsum : ∑ k : Fin n, a k * (Hmap μ₀ k + t * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) =
          (∑ k : Fin n, a k * Hmap μ₀ k) + t * a j := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1; rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ j) h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hgt
      rw [hsum] at hgt
      have htm : (f (Fmap μ₀, Hmap μ₀) - α) / (-a j) < t := by
        dsimp only [t]; linarith [le_max_right 0 ((f (Fmap μ₀, Hmap μ₀) - α) / (-a j))]
      have hmul := mul_lt_mul_of_pos_right htm (by linarith : 0 < -a j)
      rw [div_mul_cancel₀ _ (by linarith : -a j ≠ 0)] at hmul
      linarith
    have hmax_ex : ∀ i : Fin n, ∃ S ∈ (D.outNbrs i).powerset,
        (∑ j ∈ S, c j) - (∑ k ∈ gapOut D i S, a k) = rightHallDeficit D i c a := fun i =>
      let ⟨S, hS, heq⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.empty_mem_powerset _⟩
        (fun S => (∑ j ∈ S, c j) - (∑ k ∈ gapOut D i S, a k))
      ⟨S, hS, heq.symm⟩
    choose Sstar hSstar_mem hSstar_eq using hmax_ex
    let μstar : Fin n → Finset (Fin n) → ℝ := fun i S => if S = Sstar i then 1 else 0
    have hμstar_mem : μstar ∈ Mset :=
      ⟨fun _ S => by dsimp only [μstar]; split_ifs <;> norm_num,
       fun i S hS => by
         have : S ≠ Sstar i := fun h => hS (h ▸ hSstar_mem i)
         simp [μstar, this],
       fun i => by simp [μstar, hSstar_mem i]⟩
    have hFH_star : (∑ j : Fin n, c j * Fmap μstar j) - (∑ j : Fin n, a j * Hmap μstar j) =
        ∑ i : Fin n, x i * rightHallDeficit D i c a := by
      have hF : ∑ j : Fin n, c j * Fmap μstar j = ∑ i : Fin n, x i * ∑ j ∈ Sstar i, c j := by
        dsimp only [Fmap, μstar]
        calc ∑ j : Fin n, c j * ∑ i : Fin n, x i * ∑ S ∈ (D.outNbrs i).powerset,
                (if j ∈ S then if S = Sstar i then (1 : ℝ) else 0 else 0)
            = ∑ j : Fin n, ∑ i : Fin n, ∑ S ∈ (D.outNbrs i).powerset,
                c j * (x i * (if j ∈ S then if S = Sstar i then (1 : ℝ) else 0 else 0)) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  simp_rw [Finset.mul_sum]
          _ = ∑ i : Fin n, ∑ j : Fin n, ∑ S ∈ (D.outNbrs i).powerset,
                c j * (x i * (if j ∈ S then if S = Sstar i then (1 : ℝ) else 0 else 0)) := Finset.sum_comm
          _ = ∑ i : Fin n, x i * ∑ j ∈ Sstar i, c j := by
                refine Finset.sum_congr rfl fun i _ => ?_
                have hinner : ∀ j : Fin n,
                    ∑ S ∈ (D.outNbrs i).powerset,
                      c j * (x i * (if j ∈ S then if S = Sstar i then (1 : ℝ) else 0 else 0)) =
                    x i * (if j ∈ Sstar i then c j else 0) := fun j => by
                  rw [Finset.sum_eq_single (Sstar i)]
                  · by_cases hj : j ∈ Sstar i <;> simp [hj]; ring
                  · intro S _ hne; simp [hne]
                  · intro h; exact absurd (hSstar_mem i) h
                calc ∑ j : Fin n, ∑ S ∈ (D.outNbrs i).powerset,
                        c j * (x i * (if j ∈ S then if S = Sstar i then (1 : ℝ) else 0 else 0))
                    = ∑ j : Fin n, x i * (if j ∈ Sstar i then c j else 0) :=
                        Finset.sum_congr rfl fun j _ => hinner j
                  _ = x i * ∑ j ∈ Sstar i, c j := by
                        rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
      have hH : ∑ j : Fin n, a j * Hmap μstar j =
          ∑ i : Fin n, x i * ∑ j ∈ gapOut D i (Sstar i), a j := by
        dsimp only [Hmap, μstar]
        calc ∑ j : Fin n, a j * ∑ i : Fin n, x i * ∑ S ∈ (D.outNbrs i).powerset,
                (if j ∈ gapOut D i S then if S = Sstar i then (1 : ℝ) else 0 else 0)
            = ∑ j : Fin n, ∑ i : Fin n, ∑ S ∈ (D.outNbrs i).powerset,
                a j * (x i * (if j ∈ gapOut D i S then if S = Sstar i then (1 : ℝ) else 0 else 0)) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  simp_rw [Finset.mul_sum]
          _ = ∑ i : Fin n, ∑ j : Fin n, ∑ S ∈ (D.outNbrs i).powerset,
                a j * (x i * (if j ∈ gapOut D i S then if S = Sstar i then (1 : ℝ) else 0 else 0)) := Finset.sum_comm
          _ = ∑ i : Fin n, x i * ∑ j ∈ gapOut D i (Sstar i), a j := by
                refine Finset.sum_congr rfl fun i _ => ?_
                have hinner : ∀ j : Fin n,
                    ∑ S ∈ (D.outNbrs i).powerset,
                      a j * (x i * (if j ∈ gapOut D i S then if S = Sstar i then (1 : ℝ) else 0 else 0)) =
                    x i * (if j ∈ gapOut D i (Sstar i) then a j else 0) := fun j => by
                  rw [Finset.sum_eq_single (Sstar i)]
                  · by_cases hj : j ∈ gapOut D i (Sstar i) <;> simp [hj]; ring
                  · intro S _ hne; simp [hne]
                  · intro h; exact absurd (hSstar_mem i) h
                calc ∑ j : Fin n, ∑ S ∈ (D.outNbrs i).powerset,
                        a j * (x i * (if j ∈ gapOut D i S then if S = Sstar i then (1 : ℝ) else 0 else 0))
                    = ∑ j : Fin n, x i * (if j ∈ gapOut D i (Sstar i) then a j else 0) :=
                        Finset.sum_congr rfl fun j _ => hinner j
                  _ = x i * ∑ j ∈ gapOut D i (Sstar i), a j := by
                        rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hF, hH, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← mul_sub, hSstar_eq i]
    have hlt_star : (∑ j : Fin n, c j * Fmap μstar j) - (∑ j : Fin n, a j * Hmap μstar j) <
        (∑ j : Fin n, c j * lo j) - (∑ j : Fin n, a j * hi j) := by
      have h1 := hsep_pt; have h2 := hsep_K (Fmap μstar, Hmap μstar) ⟨μstar, hμstar_mem, fun _ => le_rfl, fun _ => le_rfl⟩
      rw [hf_eq] at h1 h2; linarith
    have hHall4 := four_vector_gap_complex_hall_deficit_bound D hfree a b c x ha_nn hb_nn hc_nn hx_nn
    have hident : (∑ j : Fin n, c j * lo j) - (∑ j : Fin n, a j * hi j) =
        ((∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then a i * b j else 0) +
         (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then x i * c j else 0) -
         (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then a i * x j else 0) -
         (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then b i * c j else 0)) -
        (∑ i : Fin n, a i * rightHallDeficit D i b x) := by
      have h1 : ∑ j : Fin n, c j * ∑ i ∈ D.inNbrs j, x i =
          ∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then x i * c j else 0 := by
        simp only [OrientedDigraph.inNbrs, Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      have h2 : ∑ j : Fin n, c j * ∑ k ∈ D.gapNbrs j, b k =
          ∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then b i * c j else 0 := by
        simp_rw [OrientedDigraph.gapNbrs, Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : D.isGap i j = true
        · have h' := (D.isGap_eq_true_iff i j).mp h
          simp [h, h'.1, h'.2.1, h'.2.2, mul_comm]
        · have h' : ¬(i ≠ j ∧ D.adj j i = false ∧ D.adj i j = false) := fun hc =>
            h ((D.isGap_eq_true_iff i j).mpr ⟨hc.1, hc.2.2, hc.2.1⟩)
          simp [h, h']
      have h3 : ∑ j : Fin n, a j * ∑ k ∈ D.gapNbrs j, x k =
          ∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then a i * x j else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [OrientedDigraph.gapNbrs, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : D.isGap i j = true
        · have h' := (D.isGap_eq_true_iff i j).mp h
          simp [h, h'.1.symm, h'.2.1, h'.2.2]
        · have h' : ¬(j ≠ i ∧ D.adj i j = false ∧ D.adj j i = false) := fun hc =>
            h ((D.isGap_eq_true_iff i j).mpr ⟨hc.1.symm, hc.2.1, hc.2.2⟩)
          simp [h, h']
      have h4 : ∑ j : Fin n, a j * ∑ k ∈ D.outNbrs j, b k =
          ∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then a i * b j else 0 := by
        exact Finset.sum_congr rfl fun i _ => by
          rw [OrientedDigraph.outNbrs, Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      have hlo_sum : ∑ j : Fin n, c j * lo j =
          (∑ j : Fin n, c j * ∑ i ∈ D.inNbrs j, x i) -
          (∑ j : Fin n, c j * ∑ k ∈ D.gapNbrs j, b k) := by
        dsimp only [lo]; simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hhi_sum : ∑ j : Fin n, a j * hi j =
          (∑ j : Fin n, a j * ∑ k ∈ D.gapNbrs j, x k) -
          (∑ j : Fin n, a j * ∑ k ∈ D.outNbrs j, b k) +
          (∑ j : Fin n, a j * rightHallDeficit D j b x) := by
        dsimp only [hi]; simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hlo_sum, hhi_sum, h1, h2, h3, h4]; ring
    linarith [hFH_star, hlt_star, hHall4, hident]
  obtain ⟨μ, hμ_mem, hF_ge, hH_le⟩ := hmem
  exact ⟨μ, hμ_mem.1, hμ_mem.2.2, hF_ge, hH_le⟩

/-- **Exact Global Error Budget Identity (DATG v6 Eq. 3):**
    When `x` is out-regular of mass `α` (`∑ j ∈ O_i, x j = α`, `∑ x = 1`, `β = 1 - α`)
    and `μ` is a conditional cut distribution on `(D.outNbrs i).powerset`, writing
    `q_j = x(I_j)`, `g_j = x(G_j)`, `u_j = F_j - (q_j - β g_j)`, `w_j = (g_j - β α) - H_j`:
    `𝔼[x(Y) - β x(T)] + ∑ x_j w_j + β ∑ x_j u_j + (1 + β^2) ∑ x_j^2 = 2 - 8 α + 7 α^2 - 2 α^3`. -/
theorem two_free_vector_exact_error_budget {n : ℕ} (D : OrientedDigraph n)
    (x : Fin n → ℝ) (α : ℝ)
    (hx_sum : ∑ i : Fin n, x i = 1)
    (hx_out : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, x j = α)
    (μ : Fin n → Finset (Fin n) → ℝ) :
    let β : ℝ := 1 - α
    let q (j : Fin n) : ℝ := ∑ i ∈ D.inNbrs j, x i
    let g (j : Fin n) : ℝ := ∑ k ∈ D.gapNbrs j, x k
    let F (j : Fin n) : ℝ :=
      ∑ i : Fin n, x i * ∑ S ∈ (D.outNbrs i).powerset, if j ∈ S then μ i S else 0
    let H (j : Fin n) : ℝ :=
      ∑ i : Fin n, x i * ∑ S ∈ (D.outNbrs i).powerset, if j ∈ gapOut D i S then μ i S else 0
    let u (j : Fin n) : ℝ := F j - (q j - β * g j)
    let w (j : Fin n) : ℝ := (g j - β * α) - H j
    let Ed : ℝ := ∑ i : Fin n, x i * ∑ S ∈ (D.outNbrs i).powerset,
      μ i S * ((∑ k ∈ gapOut D i S, x k) - β * (∑ j ∈ S, x j))
    Ed + (∑ j : Fin n, x j * w j) + β * (∑ j : Fin n, x j * u j) +
      (1 + β ^ 2) * (∑ j : Fin n, (x j) ^ 2) =
    2 - 8 * α + 7 * α ^ 2 - 2 * α ^ 3 := by
  intro β q g F H u w Ed
  have hsumF : ∑ j : Fin n, x j * F j =
      ∑ i : Fin n, x i * ∑ S ∈ (D.outNbrs i).powerset, μ i S * (∑ j ∈ S, x j) := by
    dsimp only [F]
    calc ∑ j : Fin n, x j * ∑ i : Fin n, x i * ∑ S ∈ (D.outNbrs i).powerset,
            (if j ∈ S then μ i S else 0)
        = ∑ j : Fin n, ∑ i : Fin n, ∑ S ∈ (D.outNbrs i).powerset,
            x j * (x i * (if j ∈ S then μ i S else 0)) :=
              Finset.sum_congr rfl fun j _ => by simp_rw [Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ S ∈ (D.outNbrs i).powerset,
            x j * (x i * (if j ∈ S then μ i S else 0)) := Finset.sum_comm
      _ = ∑ i : Fin n, x i * ∑ S ∈ (D.outNbrs i).powerset, μ i S * (∑ j ∈ S, x j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => ?_
            calc ∑ j : Fin n, x j * (x i * (if j ∈ S then μ i S else 0))
                = x i * (μ i S * ∑ j : Fin n, if j ∈ S then x j else 0) := by
                    rw [Finset.mul_sum, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
              _ = x i * (μ i S * ∑ j ∈ S, x j) := by rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hsumH : ∑ j : Fin n, x j * H j =
      ∑ i : Fin n, x i * ∑ S ∈ (D.outNbrs i).powerset, μ i S * (∑ k ∈ gapOut D i S, x k) := by
    dsimp only [H]
    calc ∑ j : Fin n, x j * ∑ i : Fin n, x i * ∑ S ∈ (D.outNbrs i).powerset,
            (if j ∈ gapOut D i S then μ i S else 0)
        = ∑ j : Fin n, ∑ i : Fin n, ∑ S ∈ (D.outNbrs i).powerset,
            x j * (x i * (if j ∈ gapOut D i S then μ i S else 0)) :=
              Finset.sum_congr rfl fun j _ => by simp_rw [Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ S ∈ (D.outNbrs i).powerset,
            x j * (x i * (if j ∈ gapOut D i S then μ i S else 0)) := Finset.sum_comm
      _ = ∑ i : Fin n, x i * ∑ S ∈ (D.outNbrs i).powerset, μ i S * (∑ k ∈ gapOut D i S, x k) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => ?_
            calc ∑ j : Fin n, x j * (x i * (if j ∈ gapOut D i S then μ i S else 0))
                = x i * (μ i S * ∑ j : Fin n, if j ∈ gapOut D i S then x j else 0) := by
                    rw [Finset.mul_sum, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
              _ = x i * (μ i S * ∑ j ∈ gapOut D i S, x j) := by rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hEd : Ed = (∑ j : Fin n, x j * H j) - β * (∑ j : Fin n, x j * F j) := by
    rw [hsumF, hsumH, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show β * (x i * ∑ S ∈ (D.outNbrs i).powerset, μ i S * ∑ j ∈ S, x j) =
        x i * ∑ S ∈ (D.outNbrs i).powerset, β * (μ i S * ∑ j ∈ S, x j) by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring,
        ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun S _ => by ring
  have hxq : ∑ j : Fin n, x j * q j = α := by
    dsimp only [q]
    simp only [OrientedDigraph.inNbrs, Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ i : Fin n, ∑ j : Fin n, x j * (if D.adj i j = true then x i else 0)
        = ∑ i : Fin n, x i * ∑ j ∈ D.outNbrs i, x j :=
            Finset.sum_congr rfl fun i _ => by
              rw [OrientedDigraph.outNbrs, Finset.sum_filter, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      _ = α * ∑ i : Fin n, x i := by simp_rw [hx_out]; rw [← Finset.sum_mul, mul_comm]
      _ = α := by rw [hx_sum, mul_one]
  have hpart : ∀ j : Fin n, x j + (∑ k ∈ D.outNbrs j, x k) + q j + g j = 1 := fun j => by
    rw [← hx_sum]
    dsimp only [q, g]
    simp_rw [OrientedDigraph.outNbrs, OrientedDigraph.inNbrs, OrientedDigraph.gapNbrs,
      Finset.sum_filter]
    rw [show x j = ∑ k : Fin n, if k = j then x k else 0 by simp]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hkj : k = j
    · subst hkj
      have h1 : D.adj k k = false := D.irrefl k
      simp [h1]
    · cases h1 : D.adj j k
      · cases h2 : D.adj k j
        · simp [hkj]
        · simp [hkj]
      · simp [hkj, D.antisymm j k h1]
  have hxg : ∑ j : Fin n, x j * g j = 1 - 2 * α - ∑ j : Fin n, (x j) ^ 2 := by
    have hpt : ∀ j : Fin n, x j * g j = β * x j - x j * q j - (x j) ^ 2 := fun j => by
      have h := hpart j; rw [hx_out j] at h
      have hm := congrArg (x j * ·) h
      dsimp only [β]; linarith
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hx_sum, hxq]
    dsimp only [β]; ring
  have hsum_u : ∑ j : Fin n, x j * u j =
      (∑ j : Fin n, x j * F j) - (∑ j : Fin n, x j * q j) + β * (∑ j : Fin n, x j * g j) := by
    dsimp only [u]
    calc ∑ j : Fin n, x j * (F j - (q j - β * g j))
        = ∑ j : Fin n, (x j * F j - x j * q j + β * (x j * g j)) :=
            Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_w : ∑ j : Fin n, x j * w j =
      (∑ j : Fin n, x j * g j) - β * α - (∑ j : Fin n, x j * H j) := by
    dsimp only [w]
    calc ∑ j : Fin n, x j * (g j - β * α - H j)
        = ∑ j : Fin n, (x j * g j - β * α * x j - x j * H j) :=
            Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ j : Fin n, x j * g j) - β * α * (∑ j : Fin n, x j) - (∑ j : Fin n, x j * H j) := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = _ := by rw [hx_sum, mul_one]
  rw [hEd, hsum_u, hsum_w, hxq, hxg]
  dsimp only [β]; ring

/-! ### Part E — Coupling Cut-Cardinality Theorem (DATG v7, lines 222–227) -/

/-- **Coupling Gap-Mass Floor (DATG v7):**
    For any `C_3`-free digraph `D`, nonnegative coupling `Pmat ≥ 0` with `(B - J) Pmat = δ I`,
    row sums `x`, column sums `q`, every `i`, `T ⊆ O_i`, and `k ∈ T` satisfy
    `δ ≤ 3 * ∑ u ∈ gapOut D i T, Pmat u k`. -/
theorem coupling_cut_gap_mass_ge_delta {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle)
    (δ : ℝ) (Pmat : Matrix (Fin n) (Fin n) ℝ)
    (hPmat_nn : ∀ r c : Fin n, 0 ≤ Pmat r c)
    (hleft : (ctOp D.adjMat 1 - Matrix.of fun _ _ => (1 : ℝ)) * Pmat =
      δ • (1 : Matrix (Fin n) (Fin n) ℝ))
    {q : Fin n → ℝ} (hcol : ∀ k : Fin n, ∑ r : Fin n, Pmat r k = q k)
    (i : Fin n) (T : Finset (Fin n)) (hT : T ⊆ D.outNbrs i)
    (k : Fin n) (hk : k ∈ T) :
    δ ≤ 3 * ∑ u ∈ gapOut D i T, Pmat u k := by
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  have hBP : ∀ r c : Fin n,
      Pmat r c + 3 * ∑ u ∈ D.outNbrs r, Pmat u c =
      q c + δ * (1 : Matrix (Fin n) (Fin n) ℝ) r c := fun r c => by
    have h1 := congrFun (congrFun hleft r) c
    rw [Matrix.sub_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1
    have hJ : (J * Pmat) r c = q c := by
      simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul]; exact hcol c
    have hmul : (ctOp D.adjMat 1 * Pmat) r c = Pmat r c + 3 * ∑ u ∈ D.outNbrs r, Pmat u c := by
      have h := ctOp_one_mulVec_apply D (fun u => Pmat u c) r
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    linarith
  have hkO : k ∈ D.outNbrs i := hT hk
  have hik : D.adj i k = true := (Finset.mem_filter.mp hkO).2
  have hik_ne : i ≠ k := fun h => by subst h; rw [D.irrefl] at hik; exact Bool.false_ne_true hik
  have hrow_i := hBP i k
  rw [Matrix.one_apply_ne hik_ne, mul_zero, add_zero] at hrow_i
  have hrow_k := hBP k k
  rw [Matrix.one_apply_eq, mul_one] at hrow_k
  have hsub : D.outNbrs k ⊆ (D.outNbrs i).erase k ∪ gapOut D i T := by
    intro u hu
    have hku : D.adj k u = true := (Finset.mem_filter.mp hu).2
    have huk_ne : u ≠ k := fun h => by subst h; rw [D.irrefl] at hku; exact Bool.false_ne_true hku
    by_cases hiu : D.adj i u = true
    · exact Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨huk_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiu⟩⟩)
    · have hui_ne : i ≠ u := fun h => by
        subst h; rw [D.antisymm i k hik] at hku; exact Bool.false_ne_true hku
      have hui_f : D.adj u i = false := by
        cases h : D.adj u i
        · rfl
        · exact absurd ⟨i, k, u, hik, hku, h⟩ hfree
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr
          ⟨(D.isGap_iff_mem_gapNbrs i u).mp
            ((D.isGap_eq_true_iff i u).mpr ⟨hui_ne, Bool.eq_false_iff.mpr hiu, hui_f⟩),
           k, hk, hku⟩)
  have hsum_k : ∑ u ∈ D.outNbrs k, Pmat u k ≤
      (∑ u ∈ (D.outNbrs i).erase k, Pmat u k) + (∑ u ∈ gapOut D i T, Pmat u k) := by
    calc ∑ u ∈ D.outNbrs k, Pmat u k
        ≤ ∑ u ∈ (D.outNbrs i).erase k ∪ gapOut D i T, Pmat u k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hPmat_nn u k
      _ ≤ _ := by
            have hui := Finset.sum_union_inter (s₁ := (D.outNbrs i).erase k)
              (s₂ := gapOut D i T) (f := fun u => Pmat u k)
            have hnn : 0 ≤ ∑ u ∈ (D.outNbrs i).erase k ∩ gapOut D i T, Pmat u k :=
              Finset.sum_nonneg fun u _ => hPmat_nn u k
            linarith
  have hsplit_i : ∑ u ∈ D.outNbrs i, Pmat u k = Pmat k k + ∑ u ∈ (D.outNbrs i).erase k, Pmat u k :=
    (Finset.add_sum_erase (D.outNbrs i) (fun u => Pmat u k) hkO).symm
  linarith [hrow_i, hrow_k, hsum_k, hsplit_i, hPmat_nn i k, hPmat_nn k k]

/-- **Coupling Cut-Cardinality Bound (DATG v7, line 226):**
    Under the hypotheses of `coupling_cut_gap_mass_ge_delta` plus `Pmat (B - J) = δ I` and row sums `x`,
    for every `i`, `T ⊆ O_i`, and `j ∈ Y = gapOut D i T`:
    `δ * #(T ∩ I_j) ≤ 3 * ∑ u ∈ Y, ∑ k ∈ T ∩ I_j, Pmat u k ≤ x(Y) + δ`. -/
theorem coupling_cut_cardinality_bound {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle)
    (δ : ℝ) (Pmat : Matrix (Fin n) (Fin n) ℝ)
    (hPmat_nn : ∀ r c : Fin n, 0 ≤ Pmat r c)
    (hleft : (ctOp D.adjMat 1 - Matrix.of fun _ _ => (1 : ℝ)) * Pmat =
      δ • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hright : Pmat * (ctOp D.adjMat 1 - Matrix.of fun _ _ => (1 : ℝ)) =
      δ • (1 : Matrix (Fin n) (Fin n) ℝ))
    {x q : Fin n → ℝ}
    (hrow : ∀ u : Fin n, ∑ k : Fin n, Pmat u k = x u)
    (hcol : ∀ k : Fin n, ∑ r : Fin n, Pmat r k = q k)
    (i : Fin n) (T : Finset (Fin n)) (hT : T ⊆ D.outNbrs i)
    (j : Fin n) (hj : j ∈ gapOut D i T) :
    δ * ((T ∩ D.inNbrs j).card : ℝ) ≤
      3 * ∑ u ∈ gapOut D i T, ∑ k ∈ T ∩ D.inNbrs j, Pmat u k ∧
    3 * ∑ u ∈ gapOut D i T, ∑ k ∈ T ∩ D.inNbrs j, Pmat u k ≤
      (∑ u ∈ gapOut D i T, x u) + δ := by
  let Y := gapOut D i T
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  constructor
  · calc δ * ((T ∩ D.inNbrs j).card : ℝ)
        = ∑ _k ∈ T ∩ D.inNbrs j, δ := by simp [mul_comm]
      _ ≤ ∑ k ∈ T ∩ D.inNbrs j, 3 * ∑ u ∈ Y, Pmat u k :=
            Finset.sum_le_sum fun k hk =>
              coupling_cut_gap_mass_ge_delta D hfree δ Pmat hPmat_nn hleft hcol i T hT k
                (Finset.mem_inter.mp hk).1
      _ = 3 * ∑ u ∈ Y, ∑ k ∈ T ∩ D.inNbrs j, Pmat u k := by
            rw [← Finset.mul_sum, Finset.sum_comm]
  · have hrow_ub : ∀ u : Fin n,
        3 * ∑ k ∈ T ∩ D.inNbrs j, Pmat u k ≤ x u + δ * (1 : Matrix (Fin n) (Fin n) ℝ) u j := fun u => by
      have h1 := congrFun (congrFun hright u) j
      rw [Matrix.mul_sub, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1
      have hJ : (Pmat * J) u j = x u := by
        simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one]; exact hrow u
      have hmul : (Pmat * ctOp D.adjMat 1) u j = Pmat u j + 3 * ∑ k ∈ D.inNbrs j, Pmat u k := by
        have h := ctOp_one_vecMul_apply D (fun k => Pmat u k) j
        simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using h
      have hsub : ∑ k ∈ T ∩ D.inNbrs j, Pmat u k ≤ ∑ k ∈ D.inNbrs j, Pmat u k :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun k _ _ => hPmat_nn u k
      linarith [hPmat_nn u j]
    calc 3 * ∑ u ∈ Y, ∑ k ∈ T ∩ D.inNbrs j, Pmat u k
        = ∑ u ∈ Y, 3 * ∑ k ∈ T ∩ D.inNbrs j, Pmat u k := Finset.mul_sum _ _ _
      _ ≤ ∑ u ∈ Y, (x u + δ * (1 : Matrix (Fin n) (Fin n) ℝ) u j) :=
            Finset.sum_le_sum fun u _ => hrow_ub u
      _ = (∑ u ∈ Y, x u) + δ * ∑ u ∈ Y, (1 : Matrix (Fin n) (Fin n) ℝ) u j := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ u ∈ Y, x u) + δ := by
            have h1 : ∑ u ∈ Y, (1 : Matrix (Fin n) (Fin n) ℝ) u j = 1 := by
              rw [Finset.sum_eq_single j]
              · simp
              · intro u _ hu; simp [Matrix.one_apply_ne hu]
              · intro h; exact absurd hj h
            rw [h1, mul_one]

/-! ### Part F — Strict Vertex-Coupling Trace Obstruction (DATG v7) -/

/-- **Strict Vertex-Coupling Trace Obstruction:**
    For ANY finite oriented digraph `D` having at least one arc, if `δ < 0`, `P ≥ 0`,
    `∑ i j, P i j = 1`, `(B - J) * P = δ • 1`, and every column sum is positive,
    then **`0 < 1 + n * δ`** (proven via `coupling_matrix_trace_identity` + mod-3 Cramer). -/
theorem coupling_matrix_neg_delta_trace_pos {n : ℕ} (D : OrientedDigraph n)
    (harc : ∃ i j : Fin n, D.adj i j = true)
    (δ : ℝ) (_hδ : δ < 0) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP_nn : ∀ i j : Fin n, 0 ≤ P i j)
    (hsum : ∑ i : Fin n, ∑ j : Fin n, P i j = 1)
    (hinv : (ctOp D.adjMat 1 - Matrix.of fun _ _ => (1 : ℝ)) * P =
      δ • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hcol_pos : ∀ k : Fin n, 0 < ∑ r : Fin n, P r k) :
    0 < 1 + (n : ℝ) * δ := by
  by_contra hle; push Not at hle
  have htr_id := coupling_matrix_trace_identity D 1 (1 + δ) P hsum
    (by simpa [add_sub_cancel_left] using hinv)
  have htr_eq : 3 * (∑ a : Fin n, ∑ b : Fin n, D.adjMat a b * P b a) + P.trace = 1 + (n : ℝ) * δ := by
    norm_num at htr_id; linarith
  have harc_nn : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, D.adjMat a b * P b a :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (D.adjMat_nonneg a b) (hP_nn b a)
  have htr_nn : 0 ≤ P.trace := Finset.sum_nonneg fun a _ => hP_nn a a
  have htr_zero : P.trace = 0 := by linarith
  have harc_zero : ∑ a : Fin n, ∑ b : Fin n, D.adjMat a b * P b a = 0 := by linarith
  have hdiag_zero : ∀ a : Fin n, P a a = 0 := fun a =>
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hP_nn r r).mp htr_zero a (Finset.mem_univ a)
  have hP_arc_zero : ∀ a b : Fin n, D.adj a b = true → P b a = 0 := fun a b hab => by
    have hrow0 : ∑ c : Fin n, D.adjMat a c * P c a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        Finset.sum_nonneg fun c _ => mul_nonneg (D.adjMat_nonneg r c) (hP_nn c r)).mp
        harc_zero a (Finset.mem_univ a)
    have hterm0 : D.adjMat a b * P b a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
        mul_nonneg (D.adjMat_nonneg a c) (hP_nn c a)).mp hrow0 b (Finset.mem_univ b)
    simpa [OrientedDigraph.adjMat, hab] using hterm0
  obtain ⟨i, j, hij⟩ := harc
  have hji_ne : j ≠ i := fun h => by subst h; rw [D.irrefl] at hij; exact Bool.false_ne_true hij
  have hpi_pos : 0 < ∑ r : Fin n, P r i := hcol_pos i
  set pi : ℝ := ∑ r : Fin n, P r i
  let μ : Fin n → ℝ := fun r => P r i / pi
  have hμi : μ i = 0 := by simp [μ, hdiag_zero i]
  have hμj : μ j = 0 := by simp [μ, hP_arc_zero i j hij]
  have hμ_row : ∀ r : Fin n, r ≠ i → μ r + 3 * ∑ s ∈ D.outNbrs r, μ s = 1 := fun r hri => by
    let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => (1 : ℝ)
    have h1 := congrFun (congrFun hinv r) i
    rw [Matrix.sub_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne hri, mul_zero] at h1
    have hJ : (J * P) r i = pi := by
      simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul]; rfl
    have hmul : (ctOp D.adjMat 1 * P) r i = P r i + 3 * ∑ s ∈ D.outNbrs r, P s i := by
      have h := ctOp_one_mulVec_apply D (fun s => P s i) r
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    have hEq : P r i + 3 * ∑ s ∈ D.outNbrs r, P s i = pi := by
      change (ctOp D.adjMat 1 * P) r i - (J * P) r i = 0 at h1
      linarith
    dsimp only [μ]; rw [← Finset.sum_div]
    rw [show P r i / pi + 3 * ((∑ s ∈ D.outNbrs r, P s i) / pi) =
        (P r i + 3 * ∑ s ∈ D.outNbrs r, P s i) / pi by ring, hEq, div_self (ne_of_gt hpi_pos)]
  let S : Finset (Fin n) := Finset.univ.erase i
  let eS : Fin S.card ≃ { r : Fin n // r ∈ S } := S.equivFin.symm
  let M_S : Matrix (Fin S.card) (Fin S.card) ℤ :=
    Matrix.of fun a b => if D.adj (eS a).1 (eS b).1 = true then 1 else 0
  let B_S : Matrix (Fin S.card) (Fin S.card) ℤ := 1 + (3 : ℤ) • M_S
  let B_R : Matrix (Fin S.card) (Fin S.card) ℝ := B_S.map (Int.cast : ℤ → ℝ)
  let μ_S : Fin S.card → ℝ := fun a => μ (eS a).1
  have hBR_eq : B_R = (1 : Matrix (Fin S.card) (Fin S.card) ℝ) + (3 : ℝ) • M_S.map (Int.cast : ℤ → ℝ) := by
    ext a b
    simp only [B_R, B_S, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    split_ifs <;> simp
  have hdet_ne : B_R.det ≠ 0 := by
    rw [hBR_eq]; exact det_one_add_three_smul_real_ne_zero M_S
  have hmul_one : B_R.mulVec μ_S = fun _ => 1 := by
    funext a
    have ha_ne : (eS a).1 ≠ i := (Finset.mem_erase.mp (eS a).2).1
    have hsum_eq : ∑ b : Fin S.card, (if D.adj (eS a).1 (eS b).1 = true then (1 : ℝ) else 0) * μ_S b =
        ∑ s ∈ D.outNbrs (eS a).1, μ s := by
      have h1 : ∑ b : Fin S.card, (if D.adj (eS a).1 (eS b).1 = true then (1 : ℝ) else 0) * μ_S b =
          ∑ s ∈ S, (if D.adj (eS a).1 s = true then (1 : ℝ) else 0) * μ s :=
        Finset.sum_bij (fun b _ => (eS b).1) (fun b _ => (eS b).2)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
          (fun s hs => ⟨eS.symm ⟨s, hs⟩, Finset.mem_univ _, by simp⟩)
          (fun _ _ => rfl)
      rw [h1]
      have h2 : ∑ s ∈ S, (if D.adj (eS a).1 s = true then (1 : ℝ) else 0) * μ s =
          ∑ s : Fin n, (if D.adj (eS a).1 s = true then (1 : ℝ) else 0) * μ s :=
        Finset.sum_subset (Finset.subset_univ S) fun s _ hnot => by
          have hsi : s = i := by
            by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ s⟩)
          subst hsi; simp [hμi]
      rw [h2, OrientedDigraph.outNbrs, Finset.sum_filter]
      exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    rw [hBR_eq]
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.map_apply, M_S, Matrix.of_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    have hdiag : ∑ b : Fin S.card, (if a = b then (1 : ℝ) else 0) * μ_S b = μ_S a := by simp
    have hcast : ∀ b : Fin S.card, ((if D.adj (eS a).1 (eS b).1 = true then (1 : ℤ) else 0 : ℤ) : ℝ) =
        if D.adj (eS a).1 (eS b).1 = true then (1 : ℝ) else 0 := fun b => by split_ifs <;> norm_num
    simp_rw [hcast, mul_assoc, ← Finset.mul_sum]
    rw [hdiag, hsum_eq]
    exact hμ_row (eS a).1 ha_ne
  let j' : Fin S.card := eS.symm ⟨j, Finset.mem_erase.mpr ⟨hji_ne, Finset.mem_univ j⟩⟩
  have hμj' : μ_S j' = 0 := by dsimp only [μ_S, j']; simpa using hμj
  have hcramer_eq : B_R.cramer (fun _ => 1) = B_R.det • μ_S := by
    have h1 : B_R.mulVec (B_R.cramer (fun _ => 1)) = B_R.mulVec (B_R.det • μ_S) := by
      rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hmul_one]
    have hunit : IsUnit B_R.det := isUnit_iff_ne_zero.mpr hdet_ne
    have h2 := congrArg (B_R⁻¹.mulVec) h1
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at h2
    exact h2
  have hdet_upd_zero : (B_R.updateCol j' (fun _ => 1)).det = 0 := by
    have h := congrFun hcramer_eq j'
    simp only [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul, hμj', mul_zero] at h
    exact h
  let fR : ℤ →+* ℝ := Int.castRingHom ℝ
  have hmapR : fR.mapMatrix (B_S.updateCol j' (fun _ => 1)) = B_R.updateCol j' (fun _ => 1) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, B_R]
    split_ifs <;> simp [fR]
  have hdetZ_zero : (B_S.updateCol j' (fun _ => 1)).det = 0 := by
    apply (Int.cast_eq_zero (α := ℝ)).mp
    have h := fR.map_det (B_S.updateCol j' (fun _ => 1))
    rw [hmapR, hdet_upd_zero] at h
    exact h
  let f3 : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)
  have hmap3 : f3.mapMatrix (B_S.updateCol j' (fun _ => 1)) =
      (1 : Matrix (Fin S.card) (Fin S.card) (ZMod 3)).updateCol j' (fun _ => 1) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, B_S,
      Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    have h3z : (3 : ZMod 3) = 0 := by decide
    by_cases hb : b = j'
    · simp [hb]
    · by_cases hab : a = b
      · simp [hb, hab, h3z]
      · simp [hb, hab, h3z]
  have hdet3 : f3 (B_S.updateCol j' (fun _ => 1)).det = 1 := by
    have h := f3.map_det (B_S.updateCol j' (fun _ => 1))
    rw [hmap3, det_one_updateCol_ones] at h
    exact h
  rw [hdetZ_zero, map_zero] at hdet3
  exact zero_ne_one hdet3


end DATG.Capstone
