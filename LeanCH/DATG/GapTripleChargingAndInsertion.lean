/-
  LeanCH/DATG/GapTripleChargingAndInsertion.lean

  Standalone Lean 4.35 formalization of Turn 53 (DATG Batch 10):
  "Gap triples, descent by vertex insertion and the four-site obstruction"
  (`research/dag_ch/dag_turn53_global_datg.md`).

  Contents:
  1. §1 Second-coordinate identities (`(2)`): `y - u = σ²`, `D = 3y - Z`,
     `2D = 3 ∫ G M - 2Z + 3σ²`.
  2. §2 Non-polynomial reciprocal common-gap triple charging (`(4)–(8)`):
     - Fourth-site vote bound `(5)`
     - Exact triple reciprocal accounting `(6)`
     - Pointwise gap bound `2D ≥ (1 - 4γ) Λ + 3σ²` & `γ ≤ 1/4`, doubly regular `a ≥ 3/8`
     - Unequal-gap local bound `(8)` & mean-gap bound `2D ≥ (1 - 6g + 4g²/(1+g)) Λ`
     - Thresholds `1 - 2a ≤ (√33 - 5)/4` (equalized & arbitrary zero-diagonal row-reduced)
  3. §3.1–3.2 Every finite soft tournament `(9)–(10)` & spectral two-eigenvalue test `(11)`.
  4. §4.2–4.3 No-heavy-site, bidirectional cycle circulation `(16)`, & full row-slack curvature.
  5. §5.2 Uniform improvement by vertex-insertion mixture `(21)–(22)` for both `f_sharp`
     and `f_CH`, weak duality, and mean weight-stationarity control.

  Standalone `import Mathlib`, zero external `.olean` dependencies.
-/
import Mathlib

open scoped Matrix BigOperators

namespace DATG.Batch10.GapTripleInsertion

/-! ## §0. Common Definitions -/

/-- Gap matrix `G = J - C - Cᵀ`. -/
def gapMat {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 1 - C i j - C j i

/-- Skew part `K = (C - Cᵀ) / 2`. -/
noncomputable def skewMat {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (C i j - C j i) / 2

/-- Weighted gap degree `d_i = (G x)_i`. -/
def gapDeg {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, gapMat C i j * x j

/-- Mean weighted gap degree `g = ∑ x_i d_i`. -/
def meanGap {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * gapDeg C x i

/-- Gap-degree variance `σ² = ∑ x_i (d_i - g)²`. -/
def gapVar {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * (gapDeg C x i - meanGap C x) ^ 2

/-- Common-gap mass `t_{ij} = ∑_ℓ x_ℓ G_{iℓ} G_{jℓ}`. -/
def tMass {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ l : Fin n, x l * gapMat C i l * gapMat C j l

/-- Common-exit mass `Y_{ij} = ∑_k x_k C_{ik} C_{jk}`. -/
def exitMass {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k : Fin n, x k * C i k * C j k

/-- Common-predecessor mass `U_{ij} = ∑_k x_k C_{ki} C_{kj}`. -/
def predMass {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k : Fin n, x k * C k i * C k j

/-- Combined common-sign mass `M_{ij} = Y_{ij} + U_{ij}`. -/
def combMass {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  exitMass C x i j + predMass C x i j

/-- Integrated common-exit mass on gaps `y = ∑ x_i x_j G_{ij} Y_{ij}`. -/
def intExit {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * exitMass C x i j

/-- Integrated common-predecessor mass on gaps `u = ∑ x_i x_j G_{ij} U_{ij}`. -/
def intPred {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * predMass C x i j

/-- Triple gap integral `Z = ∑ x_i x_j x_k G_{ij} G_{jk} G_{ki}`. -/
def gapTriple {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i

/-- Rooted 3-cycle trace density `T = tr((C diag x)³)`. -/
noncomputable def traceDensity {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  Matrix.trace ((C * Matrix.diagonal x) ^ 3)

/-- Sharp cubic defect `D = 2T - (3a - 1)²`. -/
noncomputable def sharpDefect {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : ℝ) : ℝ :=
  2 * traceDensity C x - (3 * a - 1) ^ 2

/-- Soft-kernel domain: `C ≥ 0`, `C + Cᵀ ≤ J`, `x ≥ 0`, `∑ x_i = 1`. -/
structure SoftKernel {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop where
  C_nonneg : ∀ i j, 0 ≤ C i j
  pair_le_one : ∀ i j, C i j + C j i ≤ 1
  x_nonneg : ∀ i, 0 ≤ x i
  x_sum : ∑ i : Fin n, x i = 1

/-- Row-equalized condition `(C x)_i = a` for all `i`. -/
def RowEqualized {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : ℝ) : Prop :=
  ∀ i : Fin n, ∑ j : Fin n, C i j * x j = a

/-- Extra vertex gap price `b_i = (d_i - g)² / d_i` (0 when `d_i = 0`). -/
noncomputable def bPrice {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if gapDeg C x i = 0 then 0 else (gapDeg C x i - meanGap C x) ^ 2 / gapDeg C x i

/-- Augmented pair price `B_{ij} = M_{ij} + (b_i + b_j) / 2`. -/
noncomputable def BPrice {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  combMass C x i j + (bPrice C x i + bPrice C x j) / 2

/-- Weighted triple reciprocal sum `Λ = ∫_Δ 1 / max(t_{ij}, t_{jk}, t_{ki})`. -/
noncomputable def Lambda {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
      (let P := max (tMass C x i j) (max (tMass C x j k) (tMass C x k i))
       if P = 0 then 0 else 1 / P)

/-- Row-weighted 3-cycle trace identity as an explicit triple sum. -/
lemma traceDensity_eq_sum {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    traceDensity C x =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * C i j * C j k * C k i := by
  unfold traceDensity Matrix.trace
  rw [show (C * Matrix.diagonal x) ^ 3 =
    (C * Matrix.diagonal x) * (C * Matrix.diagonal x) * (C * Matrix.diagonal x) by
      simp [pow_succ]]
  have hM : ∀ i j : Fin n, (C * Matrix.diagonal x) i j = C i j * x j := fun i j => by
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.diag_apply, Matrix.mul_apply, hM]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- Cyclic swap for triple finite sums: `∑ i j k, f i j k = ∑ k i j, f i j k`. -/
private lemma sum_swap3 {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (f : α → β → γ → M) :
    (∑ i : α, ∑ j : β, ∑ k : γ, f i j k) = ∑ k : γ, ∑ i : α, ∑ j : β, f i j k := by
  calc ∑ i : α, ∑ j : β, ∑ k : γ, f i j k
      = ∑ i : α, ∑ k : γ, ∑ j : β, f i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : γ, ∑ i : α, ∑ j : β, f i j k := Finset.sum_comm

private lemma gapMat_symm {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    gapMat C j i = gapMat C i j := by dsimp [gapMat]; ring

private lemma gapMat_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (i j : Fin n) : 0 ≤ gapMat C i j := by
  dsimp [gapMat]; linarith [h.pair_le_one i j]

private lemma gapMat_le_one {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (i j : Fin n) : gapMat C i j ≤ 1 := by
  dsimp [gapMat]; linarith [h.C_nonneg i j, h.C_nonneg j i]

private lemma tMass_symm {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    tMass C x j i = tMass C x i j :=
  Finset.sum_congr rfl fun l _ => by ring

private lemma tMass_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (i j : Fin n) : 0 ≤ tMass C x i j :=
  Finset.sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (h.x_nonneg l) (gapMat_nonneg h i l)) (gapMat_nonneg h j l)

private lemma tMass_le_gapDeg_left {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (i j : Fin n) : tMass C x i j ≤ gapDeg C x i := by
  unfold tMass gapDeg
  refine Finset.sum_le_sum fun l _ => ?_
  have h1 : 0 ≤ gapMat C i l * x l := mul_nonneg (gapMat_nonneg h i l) (h.x_nonneg l)
  have h2 := mul_le_mul_of_nonneg_left (gapMat_le_one h j l) h1
  linarith

private lemma tMass_le_gapDeg_right {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (i j : Fin n) : tMass C x i j ≤ gapDeg C x j := by
  rw [← tMass_symm]; exact tMass_le_gapDeg_left h j i

private lemma combMass_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (i j : Fin n) : 0 ≤ combMass C x i j :=
  add_nonneg
    (Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (h.x_nonneg k) (h.C_nonneg i k)) (h.C_nonneg j k))
    (Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (h.x_nonneg k) (h.C_nonneg k i)) (h.C_nonneg k j))

private lemma combMass_symm {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    combMass C x j i = combMass C x i j := by
  unfold combMass exitMass predMass
  congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring

private lemma gapDeg_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (i : Fin n) : 0 ≤ gapDeg C x i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (gapMat_nonneg h i j) (h.x_nonneg j)

private lemma meanGap_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) : 0 ≤ meanGap C x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (h.x_nonneg i) (gapDeg_nonneg h i)

private lemma bPrice_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (i : Fin n) : 0 ≤ bPrice C x i := by
  unfold bPrice
  split_ifs with hz
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (lt_of_le_of_ne (gapDeg_nonneg h i) (Ne.symm hz)).le

private lemma BPrice_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (i j : Fin n) : 0 ≤ BPrice C x i j :=
  add_nonneg (combMass_nonneg h i j) (div_nonneg (add_nonneg (bPrice_nonneg h i) (bPrice_nonneg h j)) (by norm_num))

private lemma BPrice_symm {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    BPrice C x j i = BPrice C x i j := by
  unfold BPrice; rw [combMass_symm]; ring

private lemma gapDeg_eq_of_rowEq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (hxsum : ∑ i : Fin n, x i = 1) (heq : RowEqualized C x a) (i : Fin n) :
    gapDeg C x i = 1 - a - ∑ j : Fin n, C j i * x j := by
  unfold gapDeg gapMat; dsimp
  have h1 : ∑ j : Fin n, (1 - C i j - C j i) * x j =
      (∑ j : Fin n, x j) - (∑ j : Fin n, C i j * x j) - (∑ j : Fin n, C j i * x j) := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
  rw [h1, hxsum, heq i]

private lemma meanGap_eq_of_rowEq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (hxsum : ∑ i : Fin n, x i = 1) (heq : RowEqualized C x a) :
    meanGap C x = 1 - 2 * a := by
  have hcol_sum : ∑ i : Fin n, x i * (∑ j : Fin n, C j i * x j) = a := by
    calc ∑ i : Fin n, x i * (∑ j : Fin n, C j i * x j)
        = ∑ j : Fin n, x j * (∑ i : Fin n, C j i * x i) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : Fin n, x j * a := Finset.sum_congr rfl fun j _ => by rw [heq j]
      _ = a := by rw [← Finset.sum_mul, hxsum, one_mul]
  calc meanGap C x
      = ∑ i : Fin n, x i * (1 - a - ∑ j : Fin n, C j i * x j) :=
          Finset.sum_congr rfl fun i _ => by rw [gapDeg_eq_of_rowEq hxsum heq i]
    _ = (∑ i : Fin n, x i) * (1 - a) - ∑ i : Fin n, x i * (∑ j : Fin n, C j i * x j) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ = 1 - 2 * a := by rw [hxsum, hcol_sum]; ring

private lemma gapDeg_le_one_sub_a {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a) (i : Fin n) :
    gapDeg C x i ≤ 1 - a := by
  rw [gapDeg_eq_of_rowEq h.x_sum heq i]
  have hcol : 0 ≤ ∑ j : Fin n, C j i * x j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (h.C_nonneg j i) (h.x_nonneg j)
  linarith

private lemma meanGap_le_third_of_a_gt {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (hxsum : ∑ i : Fin n, x i = 1) (heq : RowEqualized C x a) (ha : 1 / 3 < a) :
    meanGap C x < 1 / 3 := by
  rw [meanGap_eq_of_rowEq hxsum heq]; linarith

/-! ## §1. Second-Coordinate Identities (`T53 §1 (2)`) -/

private lemma intExit_and_intPred_expand {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (a : ℝ) (hxsum : ∑ i : Fin n, x i = 1) (heq : RowEqualized C x a) :
    let c : Fin n → ℝ := fun k => ∑ i : Fin n, C i k * x i
    let p : ℝ := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      x i * x j * x k * C i j * C i k * C j k
    intExit C x = (∑ k : Fin n, x k * c k ^ 2) - 2 * p ∧
    intPred C x = a ^ 2 - 2 * p := by
  intro c p
  have hp_swap : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      x i * x j * x k * C j i * C i k * C j k) = p := by
    dsimp [p]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hp_pred1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      x i * x j * x k * C i j * C k i * C k j) = p := by
    dsimp [p]; rw [sum_swap3]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  have hp_pred2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      x i * x j * x k * C j i * C k i * C k j) = p := by
    dsimp [p]; rw [sum_swap3]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring)
  constructor
  · unfold intExit exitMass gapMat; dsimp
    have hsplit : ∀ i j : Fin n,
        x i * x j * (1 - C i j - C j i) * (∑ k : Fin n, x k * C i k * C j k) =
        (∑ k : Fin n, x i * x j * x k * C i k * C j k) -
        (∑ k : Fin n, x i * x j * x k * C i j * C i k * C j k) -
        (∑ k : Fin n, x i * x j * x k * C j i * C i k * C j k) := fun i j => by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * C i k * C j k) =
        ∑ k : Fin n, x k * c k ^ 2 := by
      rw [sum_swap3]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc ∑ i : Fin n, ∑ j : Fin n, x i * x j * x k * C i k * C j k
          = x k * ((∑ i : Fin n, C i k * x i) * (∑ j : Fin n, C j k * x j)) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ = x k * c k ^ 2 := by dsimp [c]; rw [sq]
    rw [h1, hp_swap]; dsimp [p]; ring
  · unfold intPred predMass gapMat; dsimp
    have hsplit : ∀ i j : Fin n,
        x i * x j * (1 - C i j - C j i) * (∑ k : Fin n, x k * C k i * C k j) =
        (∑ k : Fin n, x i * x j * x k * C k i * C k j) -
        (∑ k : Fin n, x i * x j * x k * C i j * C k i * C k j) -
        (∑ k : Fin n, x i * x j * x k * C j i * C k i * C k j) := fun i j => by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * C k i * C k j) =
        a ^ 2 := by
      rw [sum_swap3]
      have hk : ∀ k : Fin n, (∑ i : Fin n, ∑ j : Fin n, x i * x j * x k * C k i * C k j) =
          x k * a ^ 2 := fun k => by
        have h := heq k
        calc ∑ i : Fin n, ∑ j : Fin n, x i * x j * x k * C k i * C k j
            = x k * ((∑ i : Fin n, C k i * x i) * (∑ j : Fin n, C k j * x j)) := by
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
          _ = x k * a ^ 2 := by rw [h]; ring
      simp_rw [hk, ← Finset.sum_mul, hxsum, one_mul]
    rw [h1, hp_pred1, hp_pred2]; ring

/-- **Theorem 1 (`T53 §1 (2)`): `y - u = σ²` for every equalized kernel.** -/
theorem common_exit_minus_pred_eq_var {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (a : ℝ) (hxsum : ∑ i : Fin n, x i = 1) (heq : RowEqualized C x a) :
    intExit C x - intPred C x = gapVar C x := by
  let c : Fin n → ℝ := fun k => ∑ i : Fin n, C i k * x i
  obtain ⟨hy, hu⟩ := intExit_and_intPred_expand C x a hxsum heq
  have hvar : gapVar C x = (∑ k : Fin n, x k * c k ^ 2) - a ^ 2 := by
    have hpt : ∀ k : Fin n, gapDeg C x k - meanGap C x = a - c k := fun k => by
      rw [gapDeg_eq_of_rowEq hxsum heq k, meanGap_eq_of_rowEq hxsum heq]; dsimp [c]; ring
    have hcsum : ∑ k : Fin n, x k * c k = a := by
      calc ∑ k : Fin n, x k * c k
          = ∑ i : Fin n, x i * (∑ k : Fin n, C i k * x k) := by
              dsimp [c]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ i : Fin n, x i * a := Finset.sum_congr rfl fun i _ => by rw [heq i]
        _ = a := by rw [← Finset.sum_mul, hxsum, one_mul]
    unfold gapVar
    have hexp : ∀ k : Fin n, x k * (gapDeg C x k - meanGap C x) ^ 2 =
        x k * c k ^ 2 - 2 * a * (x k * c k) + x k * a ^ 2 := fun k => by
      rw [hpt k]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hcsum, hxsum]
    ring
  linarith [hy, hu, hvar]

/-- **Theorem 2 (`T53 §1 (2)`): `D = 3y - Z` for every equalized kernel.** -/
theorem defect_eq_three_y_minus_Z {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (a : ℝ) (hxsum : ∑ i : Fin n, x i = 1) (heq : RowEqualized C x a) :
    sharpDefect C x a = 3 * intExit C x - gapTriple C x := by
  let c : Fin n → ℝ := fun k => ∑ i : Fin n, C i k * x i
  let p : ℝ := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    x i * x j * x k * C i j * C i k * C j k
  obtain ⟨hy, _⟩ := intExit_and_intPred_expand C x a hxsum heq
  let S : Fin n → Fin n → ℝ := fun i j => C i j + C j i
  have hS_symm : ∀ i j, S i j = S j i := fun i j => by dsimp [S]; ring
  have hS_row : ∀ i, ∑ j : Fin n, S i j * x j = a + c i := fun i => by
    dsimp [S, c]; simp_rw [add_mul, Finset.sum_add_distrib, heq i]
  have hc_sum : ∑ i : Fin n, x i * c i = a := by
    calc ∑ i : Fin n, x i * c i
        = ∑ j : Fin n, x j * (∑ i : Fin n, C j i * x i) := by
            dsimp [c]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : Fin n, x j * a := Finset.sum_congr rfl fun j _ => by rw [heq j]
      _ = a := by rw [← Finset.sum_mul, hxsum, one_mul]
  have hS_tot : (∑ i : Fin n, ∑ j : Fin n, x i * x j * S i j) = 2 * a := by
    calc ∑ i : Fin n, ∑ j : Fin n, x i * x j * S i j
        = ∑ i : Fin n, x i * (∑ j : Fin n, S i j * x j) :=
            Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin n, (x i * a + x i * c i) :=
            Finset.sum_congr rfl fun i _ => by rw [hS_row i]; ring
      _ = 2 * a := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hxsum, hc_sum]; ring
  have hS_sq : (∑ i : Fin n, x i * (∑ j : Fin n, S i j * x j) ^ 2) =
      3 * a ^ 2 + ∑ k : Fin n, x k * c k ^ 2 := by
    calc ∑ i : Fin n, x i * (∑ j : Fin n, S i j * x j) ^ 2
        = ∑ i : Fin n, (x i * a ^ 2 + 2 * a * (x i * c i) + x i * c i ^ 2) :=
            Finset.sum_congr rfl fun i _ => by rw [hS_row i]; ring
      _ = 3 * a ^ 2 + ∑ k : Fin n, x k * c k ^ 2 := by
            simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hxsum, hc_sum]
            ring
  have hS3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      x i * x j * x k * S i j * S j k * S k i) = 2 * traceDensity C x + 6 * p := by
    have ht_rev : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * C j i * C k j * C i k) = traceDensity C x := by
      rw [traceDensity_eq_sum, sum_swap3]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hp1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * C i j * C j k * C i k) = p := by
      dsimp [p]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    have hp2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * C i j * C k j * C k i) = p := by
      dsimp [p]; rw [sum_swap3]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
    have hp3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * C i j * C k j * C i k) = p := by
      dsimp [p]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring)
    have hp4 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * C j i * C j k * C k i) = p := by
      dsimp [p]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring)
    have hp5 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * C j i * C j k * C i k) = p := by
      dsimp [p]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => by ring
    have hp6 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * C j i * C k j * C k i) = p := by
      dsimp [p]; rw [sum_swap3]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hexp : ∀ i j k : Fin n,
        x i * x j * x k * S i j * S j k * S k i =
        x i * x j * x k * C i j * C j k * C k i +
        x i * x j * x k * C j i * C k j * C i k +
        x i * x j * x k * C i j * C j k * C i k +
        x i * x j * x k * C i j * C k j * C k i +
        x i * x j * x k * C i j * C k j * C i k +
        x i * x j * x k * C j i * C j k * C k i +
        x i * x j * x k * C j i * C j k * C i k +
        x i * x j * x k * C j i * C k j * C k i := fun i j k => by dsimp [S]; ring
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [← traceDensity_eq_sum C x, ht_rev, hp1, hp2, hp3, hp4, hp5, hp6]; ring
  have hZ : gapTriple C x = 1 - 6 * a + 3 * (3 * a ^ 2 + ∑ k : Fin n, x k * c k ^ 2) -
      2 * traceDensity C x - 6 * p := by
    unfold gapTriple
    have hexp : ∀ i j k : Fin n,
        x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i =
        x i * x j * x k -
        x i * x j * x k * S i j -
        x i * x j * x k * S j k -
        x i * x j * x k * S k i +
        x i * x j * x k * S i j * S j k +
        x i * x j * x k * S j k * S k i +
        x i * x j * x k * S k i * S i j -
        x i * x j * x k * S i j * S j k * S k i := fun i j k => by
      dsimp [gapMat, S]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k) = 1 := by
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k
          = ∑ i : Fin n, ∑ j : Fin n, x i * x j * (∑ k : Fin n, x k) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                (Finset.mul_sum _ _ _).symm
        _ = ∑ i : Fin n, x i * (∑ j : Fin n, x j) := by
              simp_rw [hxsum, mul_one]
              exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hxsum, mul_one]
        _ = 1 := by simp_rw [hxsum, mul_one]; exact hxsum
    have hS1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * S i j) = 2 * a := by
      calc _ = ∑ i : Fin n, ∑ j : Fin n, (x i * x j * S i j) * (∑ k : Fin n, x k) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = 2 * a := by simp_rw [hxsum, mul_one]; exact hS_tot
    have hS2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * S j k) = 2 * a := by
      calc _ = ∑ i : Fin n, x i * (∑ j : Fin n, ∑ k : Fin n, x j * x k * S j k) :=
            Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = 2 * a := by rw [hS_tot, ← Finset.sum_mul, hxsum, one_mul]
    have hS3' : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * S k i) = 2 * a := by
      rw [sum_swap3]
      calc _ = ∑ k : Fin n, ∑ i : Fin n, (x k * x i * S k i) * (∑ j : Fin n, x j) :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = 2 * a := by simp_rw [hxsum, mul_one]; exact hS_tot
    have hSS1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * S i j * S j k) =
        3 * a ^ 2 + ∑ k : Fin n, x k * c k ^ 2 := by
      calc _ = ∑ j : Fin n, x j * (∑ i : Fin n, S j i * x i) ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by rw [hS_symm j i]; ring
        _ = _ := hS_sq
    have hSS2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * S j k * S k i) =
        3 * a ^ 2 + ∑ k : Fin n, x k * c k ^ 2 := by
      rw [sum_swap3]
      calc _ = ∑ k : Fin n, x k * (∑ i : Fin n, S k i * x i) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [hS_symm k j]; ring
        _ = _ := hS_sq
    have hSS3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * S k i * S i j) =
        3 * a ^ 2 + ∑ k : Fin n, x k * c k ^ 2 := by
      calc _ = ∑ i : Fin n, x i * (∑ j : Fin n, S i j * x j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by rw [hS_symm i k]; ring
        _ = _ := hS_sq
    have hsplit_all :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          (x i * x j * x k - x i * x j * x k * S i j - x i * x j * x k * S j k - x i * x j * x k * S k i)) =
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * S i j) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * S j k) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * S k i) := by
      simp_rw [Finset.sum_sub_distrib]
    rw [hsplit_all, h1, hS1, hS2, hS3', hSS1, hSS2, hSS3, hS3]; ring
  unfold sharpDefect
  linarith [hy, hZ]

/-- **Theorem 3 (`T53 §1 (2)`): `2D = 3 ∫ G M - 2Z + 3σ²`.** -/
theorem two_defect_eq_M_and_var {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (a : ℝ) (hxsum : ∑ i : Fin n, x i = 1) (heq : RowEqualized C x a) :
    2 * sharpDefect C x a =
      3 * (∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * combMass C x i j) -
      2 * gapTriple C x + 3 * gapVar C x := by
  have h1 := common_exit_minus_pred_eq_var C x a hxsum heq
  have h2 := defect_eq_three_y_minus_Z C x a hxsum heq
  have hM : (∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * combMass C x i j) =
      intExit C x + intPred C x := by
    unfold combMass intExit intPred
    have : ∀ i j : Fin n, x i * x j * gapMat C i j * (exitMass C x i j + predMass C x i j) =
        x i * x j * gapMat C i j * exitMass C x i j + x i * x j * gapMat C i j * predMass C x i j :=
      fun _ _ => by ring
    simp_rw [this, Finset.sum_add_distrib]
  linarith [h1, h2, hM]

/-! ## §2. Non-Polynomial Reciprocal Common-Gap Triple Charging (`T53 §2.1–2.2`) -/

/-- **Theorem 4 (`T53 §2.1 (5)`): Fourth-site three-vote lower bound.** -/
theorem fourth_site_vote_bound {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (i j k : Fin n) :
    1 - gapDeg C x i - gapDeg C x j - gapDeg C x k +
      tMass C x i j + tMass C x j k + tMass C x k i -
      (∑ l : Fin n, x l * gapMat C i l * gapMat C j l * gapMat C k l) ≤
      combMass C x i j + combMass C x j k + combMass C x k i ∧
    1 - gapDeg C x i - gapDeg C x j - gapDeg C x k +
      (tMass C x i j + tMass C x j k + tMass C x k i -
        min (tMass C x i j) (min (tMass C x j k) (tMass C x k i))) ≤
      combMass C x i j + combMass C x j k + combMass C x k i := by
  have hpt : ∀ l : Fin n,
      1 - gapMat C i l - gapMat C j l - gapMat C k l +
        gapMat C i l * gapMat C j l + gapMat C j l * gapMat C k l + gapMat C k l * gapMat C i l -
        gapMat C i l * gapMat C j l * gapMat C k l ≤
      (C i l * C j l + C l i * C l j) +
      (C j l * C k l + C l j * C l k) +
      (C k l * C i l + C l k * C l i) := fun l => by
    set pi := C i l; set qi := C l i; set gi := gapMat C i l
    set pj := C j l; set qj := C l j; set gj := gapMat C j l
    set pk := C k l; set qk := C l k; set gk := gapMat C k l
    have hpi : 0 ≤ pi := h.C_nonneg i l; have hqi : 0 ≤ qi := h.C_nonneg l i
    have hpj : 0 ≤ pj := h.C_nonneg j l; have hqj : 0 ≤ qj := h.C_nonneg l j
    have hpk : 0 ≤ pk := h.C_nonneg k l; have hqk : 0 ≤ qk := h.C_nonneg l k
    have hgi : 0 ≤ gi := gapMat_nonneg h i l
    have hgj : 0 ≤ gj := gapMat_nonneg h j l
    have hgk : 0 ≤ gk := gapMat_nonneg h k l
    have hsi : pi + qi + gi = 1 := by dsimp [pi, qi, gi, gapMat]; ring
    have hsj : pj + qj + gj = 1 := by dsimp [pj, qj, gj, gapMat]; ring
    have hsk : pk + qk + gk = 1 := by dsimp [pk, qk, gk, gapMat]; ring
    have hfac : 1 - gi - gj - gk + gi * gj + gj * gk + gk * gi - gi * gj * gk =
        (pi + qi) * (pj + qj) * (pk + qk) := by
      rw [show pi + qi = 1 - gi by linarith, show pj + qj = 1 - gj by linarith,
          show pk + qk = 1 - gk by linarith]; ring
    rw [hfac]
    have hdiff : ((pi * pj + qi * qj) + (pj * pk + qj * qk) + (pk * pi + qk * qi)) -
        (pi + qi) * (pj + qj) * (pk + qk) =
        pi * pj * gk + qi * qj * gk +
        pj * pk * (1 - qi) + qj * qk * (1 - pi) +
        pk * pi * (1 - qj) + qk * qi * (1 - pj) := by
      have h1 : gk = 1 - pk - qk := by linarith
      rw [h1]; ring
    have h1i : 0 ≤ 1 - qi := by linarith
    have h2i : 0 ≤ 1 - pi := by linarith
    have h1j : 0 ≤ 1 - qj := by linarith
    have h2j : 0 ≤ 1 - pj := by linarith
    nlinarith [mul_nonneg (mul_nonneg hpi hpj) hgk, mul_nonneg (mul_nonneg hqi hqj) hgk,
      mul_nonneg (mul_nonneg hpj hpk) h1i, mul_nonneg (mul_nonneg hqj hqk) h2i,
      mul_nonneg (mul_nonneg hpk hpi) h1j, mul_nonneg (mul_nonneg hqk hqi) h2j]
  have h1 : 1 - gapDeg C x i - gapDeg C x j - gapDeg C x k +
      tMass C x i j + tMass C x j k + tMass C x k i -
      (∑ l : Fin n, x l * gapMat C i l * gapMat C j l * gapMat C k l) ≤
      combMass C x i j + combMass C x j k + combMass C x k i := by
    have hLHS : 1 - gapDeg C x i - gapDeg C x j - gapDeg C x k +
        tMass C x i j + tMass C x j k + tMass C x k i -
        (∑ l : Fin n, x l * gapMat C i l * gapMat C j l * gapMat C k l) =
        ∑ l : Fin n, x l * (1 - gapMat C i l - gapMat C j l - gapMat C k l +
          gapMat C i l * gapMat C j l + gapMat C j l * gapMat C k l + gapMat C k l * gapMat C i l -
          gapMat C i l * gapMat C j l * gapMat C k l) := by
      have hxsum := h.x_sum
      have hexp : ∀ l : Fin n, x l * (1 - gapMat C i l - gapMat C j l - gapMat C k l +
          gapMat C i l * gapMat C j l + gapMat C j l * gapMat C k l + gapMat C k l * gapMat C i l -
          gapMat C i l * gapMat C j l * gapMat C k l) =
          x l - gapMat C i l * x l - gapMat C j l * x l - gapMat C k l * x l +
          x l * gapMat C i l * gapMat C j l + x l * gapMat C j l * gapMat C k l +
          x l * gapMat C k l * gapMat C i l -
          x l * gapMat C i l * gapMat C j l * gapMat C k l := fun _ => by ring
      calc (1 : ℝ) - gapDeg C x i - gapDeg C x j - gapDeg C x k +
              tMass C x i j + tMass C x j k + tMass C x k i -
              (∑ l : Fin n, x l * gapMat C i l * gapMat C j l * gapMat C k l)
          = (∑ l : Fin n, x l) - (∑ l : Fin n, gapMat C i l * x l) -
              (∑ l : Fin n, gapMat C j l * x l) - (∑ l : Fin n, gapMat C k l * x l) +
              (∑ l : Fin n, x l * gapMat C i l * gapMat C j l) +
              (∑ l : Fin n, x l * gapMat C j l * gapMat C k l) +
              (∑ l : Fin n, x l * gapMat C k l * gapMat C i l) -
              (∑ l : Fin n, x l * gapMat C i l * gapMat C j l * gapMat C k l) := by
              rw [hxsum]; unfold gapDeg tMass; rfl
        _ = ∑ l : Fin n, (x l - gapMat C i l * x l - gapMat C j l * x l - gapMat C k l * x l +
              x l * gapMat C i l * gapMat C j l + x l * gapMat C j l * gapMat C k l +
              x l * gapMat C k l * gapMat C i l -
              x l * gapMat C i l * gapMat C j l * gapMat C k l) := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = ∑ l : Fin n, x l * (1 - gapMat C i l - gapMat C j l - gapMat C k l +
              gapMat C i l * gapMat C j l + gapMat C j l * gapMat C k l + gapMat C k l * gapMat C i l -
              gapMat C i l * gapMat C j l * gapMat C k l) :=
              Finset.sum_congr rfl fun l _ => (hexp l).symm
    have hRHS : combMass C x i j + combMass C x j k + combMass C x k i =
        ∑ l : Fin n, x l * ((C i l * C j l + C l i * C l j) +
          (C j l * C k l + C l j * C l k) + (C k l * C i l + C l k * C l i)) := by
      unfold combMass exitMass predMass
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hLHS, hRHS]
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hpt l) (h.x_nonneg l)
  have hG3_le : (∑ l : Fin n, x l * gapMat C i l * gapMat C j l * gapMat C k l) ≤
      min (tMass C x i j) (min (tMass C x j k) (tMass C x k i)) := by
    refine le_min ?_ (le_min ?_ ?_)
    · exact Finset.sum_le_sum fun l _ => by
        have hnn := mul_nonneg (mul_nonneg (h.x_nonneg l) (gapMat_nonneg h i l)) (gapMat_nonneg h j l)
        nlinarith [gapMat_le_one h k l]
    · exact Finset.sum_le_sum fun l _ => by
        have hnn := mul_nonneg (mul_nonneg (h.x_nonneg l) (gapMat_nonneg h j l)) (gapMat_nonneg h k l)
        nlinarith [gapMat_le_one h i l]
    · exact Finset.sum_le_sum fun l _ => by
        have hnn := mul_nonneg (mul_nonneg (h.x_nonneg l) (gapMat_nonneg h k l)) (gapMat_nonneg h i l)
        nlinarith [gapMat_le_one h j l]
  exact ⟨h1, by linarith⟩

/-- **Theorem 5 (`T53 §2.1 (6)`): Exact triple reciprocal pair-price accounting.** -/
theorem triple_reciprocal_accounting {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (B : Fin n → Fin n → ℝ) (hB_symm : ∀ i j, B j i = B i j) :
    let rB : Fin n → Fin n → ℝ := fun i j => if tMass C x i j = 0 then 0 else B i j / tMass C x i j
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
        (rB i j + rB j k + rB k i)) =
    3 * (∑ i : Fin n, ∑ j : Fin n,
      if tMass C x i j = 0 then 0 else x i * x j * gapMat C i j * B i j) := by
  intro rB
  have hone : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i * rB i j) =
      ∑ i : Fin n, ∑ j : Fin n,
        if tMass C x i j = 0 then 0 else x i * x j * gapMat C i j * B i j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases ht : tMass C x i j = 0
    · simp [rB, ht]
    · simp only [rB, ht, ↓reduceIte]
      calc ∑ k : Fin n, x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
              (B i j / tMass C x i j)
          = x i * x j * gapMat C i j * (B i j / tMass C x i j) *
              (∑ k : Fin n, x k * gapMat C i k * gapMat C j k) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
                  rw [gapMat_symm C k i]; ring
        _ = x i * x j * gapMat C i j * B i j := by
                change x i * x j * gapMat C i j * (B i j / tMass C x i j) * tMass C x i j = _
                field_simp [ht]
  have hrB_symm : ∀ i j, rB j i = rB i j := fun i j => by
    dsimp [rB]; rw [tMass_symm, hB_symm]
  have htwo : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i * rB j k) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i * rB i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have hthree : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i * rB k i) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i * rB i j := by
    rw [sum_swap3]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [htwo, hthree, hone]; ring

/-- Helper: positive triple weight implies all three common-gap masses are strictly positive. -/
private lemma tMass_pos_of_triple_pos {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) {i j k : Fin n}
    (hpos : 0 < x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i) :
    0 < tMass C x i j ∧ 0 < tMass C x j k ∧ 0 < tMass C x k i := by
  have hxi : 0 < x i := by
    by_contra hc; push Not at hc
    have : x i = 0 := le_antisymm hc (h.x_nonneg i); simp [this] at hpos
  have hxj : 0 < x j := by
    by_contra hc; push Not at hc
    have : x j = 0 := le_antisymm hc (h.x_nonneg j); simp [this] at hpos
  have hxk : 0 < x k := by
    by_contra hc; push Not at hc
    have : x k = 0 := le_antisymm hc (h.x_nonneg k); simp [this] at hpos
  have hgij : 0 < gapMat C i j := by
    by_contra hc; push Not at hc
    have : gapMat C i j = 0 := le_antisymm hc (gapMat_nonneg h i j); simp [this] at hpos
  have hgjk : 0 < gapMat C j k := by
    by_contra hc; push Not at hc
    have : gapMat C j k = 0 := le_antisymm hc (gapMat_nonneg h j k); simp [this] at hpos
  have hgki : 0 < gapMat C k i := by
    by_contra hc; push Not at hc
    have : gapMat C k i = 0 := le_antisymm hc (gapMat_nonneg h k i); simp [this] at hpos
  have hmem : ∀ (a b c : Fin n), 0 < x c → 0 < gapMat C a c → 0 < gapMat C b c →
      0 < tMass C x a b := fun a b c hxc hac hbc =>
    lt_of_lt_of_le (mul_pos (mul_pos hxc hac) hbc)
      (Finset.single_le_sum (fun l _ =>
        mul_nonneg (mul_nonneg (h.x_nonneg l) (gapMat_nonneg h a l)) (gapMat_nonneg h b l))
        (Finset.mem_univ c))
  refine ⟨hmem i j k hxk ?_ hgjk, hmem j k i hxi ?_ ?_, hmem k i j hxj ?_ ?_⟩
  · rwa [gapMat_symm]
  · rwa [gapMat_symm]
  · exact hgki
  · rwa [gapMat_symm]
  · exact hgij

/-- **Theorem 6 (`T53 §2 (4a)`): Pointwise gap bound `2D ≥ (1 - 4γ) Λ + 3σ²`.** -/
theorem sharp_cubic_pointwise_gap_bound {n : ℕ} (hn : 0 < n)
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a) :
    let γ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (gapDeg C x)
    (1 - 4 * γ) * Lambda C x + 3 * gapVar C x ≤ 2 * sharpDefect C x a := by
  intro γ
  have hle_γ : ∀ i : Fin n, gapDeg C x i ≤ γ := fun i =>
    Finset.le_sup' (gapDeg C x) (Finset.mem_univ i)
  have hM_ge : 3 * (∑ i : Fin n, ∑ j : Fin n,
      if tMass C x i j = 0 then 0 else x i * x j * gapMat C i j * combMass C x i j) ≤
      3 * (∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * combMass C x i j) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
      (by norm_num)
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg i) (h.x_nonneg j))
        (gapMat_nonneg h i j)) (combMass_nonneg h i j)
    · exact le_rfl
  let rM : Fin n → Fin n → ℝ := fun i j =>
    if tMass C x i j = 0 then 0 else combMass C x i j / tMass C x i j
  have hacc := triple_reciprocal_accounting C x (combMass C x) (combMass_symm C x)
  have hpt : ∀ i j k : Fin n,
      x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
        ((1 - 4 * γ) * (let P := max (tMass C x i j) (max (tMass C x j k) (tMass C x k i))
                        if P = 0 then 0 else 1 / P) + 2) ≤
      x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
        (rM i j + rM j k + rM k i) := fun i j k => by
    have hwnn : 0 ≤ x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg i) (h.x_nonneg j))
        (h.x_nonneg k)) (gapMat_nonneg h i j)) (gapMat_nonneg h j k)) (gapMat_nonneg h k i)
    by_cases hpos : 0 < x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i
    · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpos)
      obtain ⟨ht1, ht2, ht3⟩ := tMass_pos_of_triple_pos h hpos
      set t1 := tMass C x i j; set t2 := tMass C x j k; set t3 := tMass C x k i
      set P := max t1 (max t2 t3)
      have hP_pos : 0 < P := lt_of_lt_of_le ht1 (le_max_left _ _)
      have hvote := (fourth_site_vote_bound h i j k).2
      have hsum_PQ : t1 + t2 + t3 - min t1 (min t2 t3) ≥ P := by
        have h1 : t1 ≤ P := le_max_left _ _
        have h2 : t2 ≤ P := le_trans (le_max_left _ _) (le_max_right _ _)
        have h3 : t3 ≤ P := le_trans (le_max_right _ _) (le_max_right _ _)
        have hm1 : min t1 (min t2 t3) ≤ t1 := min_le_left _ _
        have hm2 : min t1 (min t2 t3) ≤ t2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hm3 : min t1 (min t2 t3) ≤ t3 := le_trans (min_le_right _ _) (min_le_right _ _)
        rcases max_choice t1 (max t2 t3) with hp | hp
        · linarith
        · rcases max_choice t2 t3 with hq | hq <;> linarith
      have hP_le_γ : P ≤ γ := max_le (le_trans (tMass_le_gapDeg_left h i j) (hle_γ i))
        (max_le (le_trans (tMass_le_gapDeg_left h j k) (hle_γ j))
                (le_trans (tMass_le_gapDeg_left h k i) (hle_γ k)))
      have hM_sum : 1 - 4 * γ + 2 * P ≤ combMass C x i j + combMass C x j k + combMass C x k i := by
        linarith [hvote, hsum_PQ, hP_le_γ, hle_γ i, hle_γ j, hle_γ k]
      have hratio : (combMass C x i j + combMass C x j k + combMass C x k i) / P ≤
          rM i j + rM j k + rM k i := by
        dsimp [rM]
        rw [ite_eq_right (ne_of_gt ht1), ite_eq_right (ne_of_gt ht2), ite_eq_right (ne_of_gt ht3)]
        have h1 := div_le_div_of_nonneg_left (combMass_nonneg h i j) ht1 (le_max_left t1 (max t2 t3))
        have h2 := div_le_div_of_nonneg_left (combMass_nonneg h j k) ht2
          (le_trans (le_max_left t2 t3) (le_max_right t1 _))
        have h3 := div_le_div_of_nonneg_left (combMass_nonneg h k i) ht3
          (le_trans (le_max_right t2 t3) (le_max_right t1 _))
        rw [add_div, add_div]; linarith
      have hleft : (1 - 4 * γ) * (if P = 0 then 0 else 1 / P) + 2 = (1 - 4 * γ + 2 * P) / P := by
        simp only [ne_of_gt hP_pos, ↓reduceIte]; field_simp [ne_of_gt hP_pos]
      rw [hleft]
      exact le_trans (div_le_div_of_nonneg_right hM_sum (le_of_lt hP_pos)) hratio
    · have hw0 : x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i = 0 :=
        le_antisymm (not_lt.mp hpos) hwnn
      simp [hw0]
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt i j k
  have hLHS : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
        ((1 - 4 * γ) * (let P := max (tMass C x i j) (max (tMass C x j k) (tMass C x k i))
                        if P = 0 then 0 else 1 / P) + 2)) =
      (1 - 4 * γ) * Lambda C x + 2 * gapTriple C x := by
    unfold Lambda gapTriple
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
              ((1 - 4 * γ) * (let P := max (tMass C x i j) (max (tMass C x j k) (tMass C x k i))
                              if P = 0 then 0 else 1 / P) + 2)
        = (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (1 - 4 * γ) * (x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
              (let P := max (tMass C x i j) (max (tMass C x j k) (tMass C x k i))
               if P = 0 then 0 else 1 / P))) +
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i * 2 := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => by ring
      _ = (1 - 4 * γ) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
              (let P := max (tMass C x i j) (max (tMass C x j k) (tMass C x k i))
               if P = 0 then 0 else 1 / P)) +
          2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [hLHS] at hsum_le
  have h2D := two_defect_eq_M_and_var C x a h.x_sum heq
  linarith [hsum_le, hacc, hM_ge, h2D]

private lemma Lambda_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) : 0 ≤ Lambda C x :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
    have hwnn : 0 ≤ x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg i) (h.x_nonneg j))
        (h.x_nonneg k)) (gapMat_nonneg h i j)) (gapMat_nonneg h j k)) (gapMat_nonneg h k i)
    refine mul_nonneg hwnn ?_
    dsimp only; split_ifs with hz
    · exact le_rfl
    · have hP_nn : 0 ≤ max (tMass C x i j) (max (tMass C x j k) (tMass C x k i)) :=
        le_trans (tMass_nonneg h i j) (le_max_left _ _)
      exact div_nonneg (by norm_num) hP_nn

/-- **Theorem 7 (`T53 §2`): Sharp cubic holds whenever `max_i d_i ≤ 1/4`.** -/
theorem sharp_cubic_of_max_gap_le_quarter {n : ℕ} (hn : 0 < n)
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a)
    (hγ : ∀ i : Fin n, gapDeg C x i ≤ 1 / 4) : 0 ≤ sharpDefect C x a := by
  have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
      (gapDeg C x) ≤ 1 / 4 := Finset.sup'_le _ _ fun i _ => hγ i
  have hbd := sharp_cubic_pointwise_gap_bound hn h heq
  have hvar_nn : 0 ≤ gapVar C x :=
    Finset.sum_nonneg fun i _ => mul_nonneg (h.x_nonneg i) (sq_nonneg _)
  have hL_nn : 0 ≤ Lambda C x := Lambda_nonneg h
  nlinarith [hbd, hsup, hvar_nn, hL_nn]

/-- **Theorem 8 (`T53 §2`): Doubly regular kernels with `a ≥ 3/8` satisfy `D ≥ 0`.** -/
theorem sharp_cubic_of_doubly_regular_three_eighths {n : ℕ} (hn : 0 < n)
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a)
    (hdreg : ∀ i : Fin n, gapDeg C x i = meanGap C x) (ha : 3 / 8 ≤ a) :
    0 ≤ sharpDefect C x a := by
  refine sharp_cubic_of_max_gap_le_quarter hn h heq fun i => ?_
  rw [hdreg i, meanGap_eq_of_rowEq h.x_sum heq]; linarith

/-- Helper: ordered local bound for `T53 (8)`. -/
private lemma local_unequal_gap_ordered {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) {i j k : Fin n}
    (ht1 : 0 < tMass C x i j) (ht2 : 0 < tMass C x j k) (ht3 : 0 < tMass C x k i)
    (h12 : tMass C x j k ≤ tMass C x i j) (h13 : tMass C x k i ≤ tMass C x i j) :
    let P := tMass C x i j
    let rB : Fin n → Fin n → ℝ := fun u v =>
      if tMass C x u v = 0 then 0 else BPrice C x u v / tMass C x u v
    1 - 6 * meanGap C x + (meanGap C x) ^ 2 / gapDeg C x k +
      (meanGap C x) ^ 2 / max (gapDeg C x i) (gapDeg C x j) ≤
      P * (rB i j + rB j k + rB k i - 2) := by
  intro P rB
  set g := meanGap C x
  set Q := max (tMass C x j k) (tMass C x k i)
  set R := min (tMass C x j k) (tMass C x k i)
  have hQ_pos : 0 < Q := lt_of_lt_of_le ht2 (le_max_left _ _)
  have hQP : Q ≤ P := max_le h12 h13
  have hP_pos : 0 < P := ht1
  have hdi_pos : 0 < gapDeg C x i := lt_of_lt_of_le ht1 (tMass_le_gapDeg_left h i j)
  have hdj_pos : 0 < gapDeg C x j := lt_of_lt_of_le ht1 (tMass_le_gapDeg_right h i j)
  have hdk_pos : 0 < gapDeg C x k := lt_of_lt_of_le ht2 (tMass_le_gapDeg_right h j k)
  set E := (bPrice C x i + bPrice C x j) / 2 + bPrice C x k
  have hE_nn : 0 ≤ E := add_nonneg
    (div_nonneg (add_nonneg (bPrice_nonneg h i) (bPrice_nonneg h j)) (by norm_num))
    (bPrice_nonneg h k)
  have hsum_PQ : tMass C x i j + tMass C x j k + tMass C x k i -
      min (tMass C x i j) (min (tMass C x j k) (tMass C x k i)) = P + Q := by
    have hmin_eq : min P (min (tMass C x j k) (tMass C x k i)) = R :=
      min_eq_right (le_trans (min_le_left _ _) h12)
    have hQR : Q + R = tMass C x j k + tMass C x k i := max_add_min _ _
    dsimp only [P] at hmin_eq ⊢; linarith
  have hvote := (fourth_site_vote_bound h i j k).2
  rw [hsum_PQ] at hvote
  have hB_eq : P * (rB i j + rB j k + rB k i - 2) ≥
      (combMass C x i j + combMass C x j k + combMass C x k i) +
      (bPrice C x i + bPrice C x j) / 2 + (P / Q) * E - 2 * P := by
    dsimp [rB]
    simp only [ne_of_gt ht1, ne_of_gt ht2, ne_of_gt ht3, ↓reduceIte]
    have h1 : P * (BPrice C x i j / P) = combMass C x i j + (bPrice C x i + bPrice C x j) / 2 := by
      unfold BPrice; field_simp [ne_of_gt ht1]
    have h2 : P * (BPrice C x j k / tMass C x j k) ≥ (P / Q) * BPrice C x j k := by
      rw [show P * (BPrice C x j k / tMass C x j k) = (P / tMass C x j k) * BPrice C x j k by ring]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (le_of_lt hP_pos) ht2 (le_max_left _ _)) (BPrice_nonneg h j k)
    have h3 : P * (BPrice C x k i / tMass C x k i) ≥ (P / Q) * BPrice C x k i := by
      rw [show P * (BPrice C x k i / tMass C x k i) = (P / tMass C x k i) * BPrice C x k i by ring]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (le_of_lt hP_pos) ht3 (le_max_right _ _)) (BPrice_nonneg h k i)
    have hPQ1 : 1 ≤ P / Q := (one_le_div hQ_pos).mpr hQP
    have hM2 : combMass C x j k ≤ (P / Q) * combMass C x j k :=
      le_mul_of_one_le_left (combMass_nonneg h j k) hPQ1
    have hM3 : combMass C x k i ≤ (P / Q) * combMass C x k i :=
      le_mul_of_one_le_left (combMass_nonneg h k i) hPQ1
    have hE_eq : (bPrice C x j + bPrice C x k) / 2 + (bPrice C x k + bPrice C x i) / 2 = E := by
      dsimp [E]; ring
    have hB23 : (P / Q) * (BPrice C x j k + BPrice C x k i) =
        (P / Q) * combMass C x j k + (P / Q) * combMass C x k i + (P / Q) * E := by
      unfold BPrice; rw [← hE_eq]; ring
    linarith [h1, h2, h3, hM2, hM3, hB23]
  have hsub : ∀ l : Fin n, 0 < gapDeg C x l →
      gapDeg C x l - bPrice C x l = 2 * g - g ^ 2 / gapDeg C x l := fun l hdl => by
    unfold bPrice; simp only [ne_of_gt hdl, ↓reduceIte]; field_simp [ne_of_gt hdl]; ring
  have hbracket : P - Q - E * (P / Q - 1) ≤ (max 0 (Real.sqrt P - Real.sqrt E)) ^ 2 := by
    by_cases hEP : P ≤ E
    · have h1 : 0 ≤ P / Q - 1 := sub_nonneg.mpr ((one_le_div hQ_pos).mpr hQP)
      have h2 : P * (P / Q - 1) ≤ E * (P / Q - 1) := mul_le_mul_of_nonneg_right hEP h1
      have h3 : P - Q - P * (P / Q - 1) = -(P - Q) ^ 2 / Q := by
        field_simp [ne_of_gt hQ_pos]; ring
      have h4 : -(P - Q) ^ 2 / Q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hQ_pos)
      exact le_trans (by linarith) (sq_nonneg _)
    · push Not at hEP
      have hsq : Real.sqrt P - Real.sqrt E ≥ 0 := sub_nonneg.mpr (Real.sqrt_le_sqrt (le_of_lt hEP))
      rw [max_eq_right hsq]
      have hdiff : (Real.sqrt P - Real.sqrt E) ^ 2 - (P - Q - E * (P / Q - 1)) =
          (Q - Real.sqrt (P * E)) ^ 2 / Q := by
        have hPsq : Real.sqrt P ^ 2 = P := Real.sq_sqrt (le_of_lt hP_pos)
        have hEsq : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE_nn
        have hPEsq : Real.sqrt (P * E) ^ 2 = P * E := Real.sq_sqrt (mul_nonneg (le_of_lt hP_pos) hE_nn)
        have hPEmul : Real.sqrt (P * E) = Real.sqrt P * Real.sqrt E :=
          Real.sqrt_mul (le_of_lt hP_pos) E
        field_simp [ne_of_gt hQ_pos]
        nlinarith [hPsq, hEsq, hPEsq, hPEmul]
      have hnn : 0 ≤ (Q - Real.sqrt (P * E)) ^ 2 / Q := div_nonneg (sq_nonneg _) (le_of_lt hQ_pos)
      linarith
  set m := min (gapDeg C x i) (gapDeg C x j)
  have hm_pos : 0 < m := lt_min hdi_pos hdj_pos
  have hP_le_m : P ≤ m := le_min (tMass_le_gapDeg_left h i j) (tMass_le_gapDeg_right h i j)
  have hsq_le : (max 0 (Real.sqrt P - Real.sqrt E)) ^ 2 ≤ g ^ 2 / m := by
    have hg_nn : 0 ≤ g := meanGap_nonneg h
    by_cases hmg : g ≤ m
    · have hmono : ∀ z : ℝ, m ≤ z → (m - g) ^ 2 / m ≤ (z - g) ^ 2 / z := fun z hz => by
        have hz_pos : 0 < z := lt_of_lt_of_le hm_pos hz
        have : (z - g) ^ 2 / z - (m - g) ^ 2 / m = (z - m) * (z * m - g ^ 2) / (z * m) := by
          field_simp [ne_of_gt hm_pos, ne_of_gt hz_pos]; ring
        have hprod : 0 ≤ (z - m) * (z * m - g ^ 2) :=
          mul_nonneg (by linarith) (by nlinarith)
        linarith [div_nonneg hprod (le_of_lt (mul_pos hz_pos hm_pos))]
      have hbi : (m - g) ^ 2 / m ≤ bPrice C x i := by
        unfold bPrice; simp only [ne_of_gt hdi_pos, ↓reduceIte]; exact hmono _ (min_le_left _ _)
      have hbj : (m - g) ^ 2 / m ≤ bPrice C x j := by
        unfold bPrice; simp only [ne_of_gt hdj_pos, ↓reduceIte]; exact hmono _ (min_le_right _ _)
      have hE_ge : (m - g) ^ 2 / m ≤ E := by
        dsimp [E]; linarith [bPrice_nonneg h k]
      have hsqrt_le : Real.sqrt P - Real.sqrt E ≤ g / Real.sqrt m := by
        have h1 : Real.sqrt P ≤ Real.sqrt m := Real.sqrt_le_sqrt hP_le_m
        have h2 : (m - g) / Real.sqrt m ≤ Real.sqrt E := by
          have hsq1 : ((m - g) / Real.sqrt m) ^ 2 = (m - g) ^ 2 / m := by
            rw [div_pow, Real.sq_sqrt (le_of_lt hm_pos)]
          have hnn_rhs : 0 ≤ (m - g) / Real.sqrt m :=
            div_nonneg (by linarith) (Real.sqrt_nonneg m)
          rw [← hsq1] at hE_ge
          have := Real.sqrt_le_sqrt hE_ge
          rwa [Real.sqrt_sq hnn_rhs] at this
        have h3 : Real.sqrt m - (m - g) / Real.sqrt m = g / Real.sqrt m := by
          have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
          field_simp [ne_of_gt hsm_pos]; rw [Real.sq_sqrt (le_of_lt hm_pos)]; ring
        linarith
      have hmax_le : max 0 (Real.sqrt P - Real.sqrt E) ≤ g / Real.sqrt m :=
        max_le (div_nonneg hg_nn (Real.sqrt_nonneg m)) hsqrt_le
      calc (max 0 (Real.sqrt P - Real.sqrt E)) ^ 2
          ≤ (g / Real.sqrt m) ^ 2 := by
              rw [sq, sq]
              exact mul_le_mul hmax_le hmax_le (le_max_left _ _)
                (div_nonneg hg_nn (Real.sqrt_nonneg m))
        _ = g ^ 2 / m := by rw [div_pow, Real.sq_sqrt (le_of_lt hm_pos)]
    · push Not at hmg
      have hm_lt : m < g ^ 2 / m := by
        rw [lt_div_iff₀ hm_pos]; nlinarith
      have hmax_le : max 0 (Real.sqrt P - Real.sqrt E) ≤ Real.sqrt P :=
        max_le (Real.sqrt_nonneg P) (by linarith [Real.sqrt_nonneg E])
      calc (max 0 (Real.sqrt P - Real.sqrt E)) ^ 2
          ≤ Real.sqrt P ^ 2 := by
              rw [sq, sq]
              exact mul_le_mul hmax_le hmax_le (le_max_left _ _) (Real.sqrt_nonneg P)
        _ = P := Real.sq_sqrt (le_of_lt hP_pos)
        _ ≤ g ^ 2 / m := le_trans hP_le_m (le_of_lt hm_lt)
  have hdd : g ^ 2 / gapDeg C x i + g ^ 2 / gapDeg C x j - g ^ 2 / m =
      g ^ 2 / max (gapDeg C x i) (gapDeg C x j) := by
    rcases le_total (gapDeg C x i) (gapDeg C x j) with hij | hij
    · rw [show m = gapDeg C x i from min_eq_left hij, max_eq_right hij]; ring
    · rw [show m = gapDeg C x j from min_eq_right hij, max_eq_left hij]; ring
  have hsimp : 1 - (gapDeg C x i - bPrice C x i) - (gapDeg C x j - bPrice C x j) -
      (gapDeg C x k - bPrice C x k) - g ^ 2 / m =
      1 - 6 * g + g ^ 2 / gapDeg C x k + g ^ 2 / max (gapDeg C x i) (gapDeg C x j) := by
    rw [hsub i hdi_pos, hsub j hdj_pos, hsub k hdk_pos]; linarith [hdd]
  have hb_tot : (bPrice C x i + bPrice C x j) / 2 + (P / Q) * E =
      bPrice C x i + bPrice C x j + bPrice C x k + E * (P / Q - 1) := by
    dsimp [E]; ring
  linarith [hB_eq, hvote, hbracket, hsq_le, hsimp, hb_tot]

/-- **Theorem 9 (`T53 §2.2 (8)`): Local unequal-gap bound on every positive triple.** -/
theorem sharp_cubic_unequal_gap_local {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) {i j k : Fin n}
    (ht1 : 0 < tMass C x i j) (ht2 : 0 < tMass C x j k) (ht3 : 0 < tMass C x k i)
    (h12 : tMass C x j k ≤ tMass C x i j) (h13 : tMass C x k i ≤ tMass C x i j) :
    let P := tMass C x i j
    1 - 6 * meanGap C x + (meanGap C x) ^ 2 / gapDeg C x k +
      (meanGap C x) ^ 2 / max (gapDeg C x i) (gapDeg C x j) ≤
      P * (BPrice C x i j / tMass C x i j + BPrice C x j k / tMass C x j k +
           BPrice C x k i / tMass C x k i - 2) := by
  have := local_unequal_gap_ordered h ht1 ht2 ht3 h12 h13
  dsimp only at this
  simp only [ne_of_gt ht1, ne_of_gt ht2, ne_of_gt ht3, ↓reduceIte] at this
  exact this

/-- **Theorem 10 (`T53 §2 (4b)`): Mean-gap bound `2D ≥ (1 - 6g + 4g²/(1+g)) Λ`.** -/
theorem sharp_cubic_mean_gap_bound {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a) :
    (1 - 6 * meanGap C x + 4 * (meanGap C x) ^ 2 / (1 + meanGap C x)) * Lambda C x ≤
      2 * sharpDefect C x a := by
  set g := meanGap C x
  have hg_nn : 0 ≤ g := meanGap_nonneg h
  have hg_eq : g = 1 - 2 * a := meanGap_eq_of_rowEq h.x_sum heq
  have hd_hi : ∀ i : Fin n, gapDeg C x i ≤ (1 + g) / 2 := fun i => by
    have := gapDeg_le_one_sub_a h heq i; linarith [hg_eq]
  have hB_int : (∑ i : Fin n, ∑ j : Fin n,
      if tMass C x i j = 0 then 0 else x i * x j * gapMat C i j * BPrice C x i j) ≤
      (∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * combMass C x i j) + gapVar C x := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n,
        if tMass C x i j = 0 then 0 else x i * x j * gapMat C i j * BPrice C x i j) ≤
        ∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * BPrice C x i j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg i) (h.x_nonneg j))
            (gapMat_nonneg h i j)) (BPrice_nonneg h i j)
        · exact le_rfl
    have h2 : (∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * BPrice C x i j) =
        (∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * combMass C x i j) +
        ∑ i : Fin n, x i * gapDeg C x i * bPrice C x i := by
      unfold BPrice
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      have hsym : (∑ i : Fin n, ∑ j : Fin n,
          x i * x j * gapMat C i j * ((bPrice C x i + bPrice C x j) / 2)) =
          ∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * bPrice C x i := by
        have hswap : (∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * bPrice C x j) =
            ∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * bPrice C x i :=
          Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun i _ => by rw [gapMat_symm]; ring)
        have hadd : ∀ i j : Fin n,
            x i * x j * gapMat C i j * ((bPrice C x i + bPrice C x j) / 2) =
            (x i * x j * gapMat C i j * bPrice C x i +
             x i * x j * gapMat C i j * bPrice C x j) / 2 := fun _ _ => by ring
        simp_rw [hadd, ← Finset.sum_div, Finset.sum_add_distrib, hswap]; ring
      rw [hsym]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold gapDeg; rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h3 : (∑ i : Fin n, x i * gapDeg C x i * bPrice C x i) ≤ gapVar C x := by
      unfold gapVar
      refine Finset.sum_le_sum fun i _ => ?_
      unfold bPrice
      split_ifs with hz
      · simp [hz]; exact mul_nonneg (h.x_nonneg i) (sq_nonneg _)
      · have hmul : gapDeg C x i * ((gapDeg C x i - g) ^ 2 / gapDeg C x i) =
            (gapDeg C x i - g) ^ 2 := mul_div_cancel₀ _ hz
        rw [mul_assoc, hmul]
    linarith [h1, h2, h3]
  let rB : Fin n → Fin n → ℝ := fun i j =>
    if tMass C x i j = 0 then 0 else BPrice C x i j / tMass C x i j
  have hacc := triple_reciprocal_accounting C x (BPrice C x) (BPrice_symm C x)
  have hcoeff : ∀ i j k : Fin n,
      0 < tMass C x i j → 0 < tMass C x j k → 0 < tMass C x k i →
      1 - 6 * g + 4 * g ^ 2 / (1 + g) ≤
        max (tMass C x i j) (max (tMass C x j k) (tMass C x k i)) *
          (rB i j + rB j k + rB k i - 2) := fun i j k ht1 ht2 ht3 => by
    have hinv : ∀ u v w : Fin n,
        0 < tMass C x u v → 0 < tMass C x v w → 0 < tMass C x w u →
        tMass C x v w ≤ tMass C x u v → tMass C x w u ≤ tMass C x u v →
        1 - 6 * g + 4 * g ^ 2 / (1 + g) ≤
          tMass C x u v * (rB u v + rB v w + rB w u - 2) := fun u v w h1 h2 h3 h12 h13 => by
      have hloc := local_unequal_gap_ordered h h1 h2 h3 h12 h13
      dsimp only [rB] at hloc ⊢
      simp only [ne_of_gt h1, ne_of_gt h2, ne_of_gt h3, ↓reduceIte] at hloc ⊢
      have hdw_pos : 0 < gapDeg C x w := lt_of_lt_of_le h2 (tMass_le_gapDeg_right h v w)
      have hdu_pos : 0 < gapDeg C x u := lt_of_lt_of_le h1 (tMass_le_gapDeg_left h u v)
      have hdv_pos : 0 < gapDeg C x v := lt_of_lt_of_le h1 (tMass_le_gapDeg_right h u v)
      have h1g : 0 < (1 + g) / 2 := by linarith
      have hd1 : 2 * g ^ 2 / (1 + g) ≤ g ^ 2 / gapDeg C x w := by
        have := div_le_div_of_nonneg_left (sq_nonneg g) hdw_pos (hd_hi w)
        rwa [show g ^ 2 / ((1 + g) / 2) = 2 * g ^ 2 / (1 + g) by field_simp [ne_of_gt h1g]] at this
      have hd2 : 2 * g ^ 2 / (1 + g) ≤ g ^ 2 / max (gapDeg C x u) (gapDeg C x v) := by
        have hm_pos : 0 < max (gapDeg C x u) (gapDeg C x v) := lt_of_lt_of_le hdu_pos (le_max_left _ _)
        have hm_le : max (gapDeg C x u) (gapDeg C x v) ≤ (1 + g) / 2 := max_le (hd_hi u) (hd_hi v)
        have := div_le_div_of_nonneg_left (sq_nonneg g) hm_pos hm_le
        rwa [show g ^ 2 / ((1 + g) / 2) = 2 * g ^ 2 / (1 + g) by field_simp [ne_of_gt h1g]] at this
      have hg_def : meanGap C x = g := rfl
      rw [hg_def] at hloc
      have hadd : 2 * g ^ 2 / (1 + g) + 2 * g ^ 2 / (1 + g) = 4 * g ^ 2 / (1 + g) := by ring
      linarith [hloc, hd1, hd2, hadd]
    rcases max_choice (tMass C x i j) (max (tMass C x j k) (tMass C x k i)) with hmax | hmax
    · rw [hmax]
      have h12' : tMass C x j k ≤ tMass C x i j := by
        have : max (tMass C x j k) (tMass C x k i) ≤ tMass C x i j := by
          rw [← hmax]; exact le_max_right _ _
        exact le_trans (le_max_left _ _) this
      have h13' : tMass C x k i ≤ tMass C x i j := by
        have : max (tMass C x j k) (tMass C x k i) ≤ tMass C x i j := by
          rw [← hmax]; exact le_max_right _ _
        exact le_trans (le_max_right _ _) this
      exact hinv i j k ht1 ht2 ht3 h12' h13'
    · rcases max_choice (tMass C x j k) (tMass C x k i) with hm2 | hm2
      · rw [hmax, hm2]
        have h21 : tMass C x i j ≤ tMass C x j k := by
          rw [← hm2, ← hmax]; exact le_max_left _ _
        have h23 : tMass C x k i ≤ tMass C x j k := by
          rw [← hm2]; exact le_max_right _ _
        have := hinv j k i ht2 ht3 ht1 h23 h21
        linarith
      · rw [hmax, hm2]
        have h31 : tMass C x i j ≤ tMass C x k i := by
          rw [← hm2, ← hmax]; exact le_max_left _ _
        have h32 : tMass C x j k ≤ tMass C x k i := by
          rw [← hm2]; exact le_max_left _ _
        have := hinv k i j ht3 ht1 ht2 h31 h32
        linarith
  have hpt : ∀ i j k : Fin n,
      x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
        ((1 - 6 * g + 4 * g ^ 2 / (1 + g)) *
          (let P := max (tMass C x i j) (max (tMass C x j k) (tMass C x k i))
           if P = 0 then 0 else 1 / P) + 2) ≤
      x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
        (rB i j + rB j k + rB k i) := fun i j k => by
    have hwnn : 0 ≤ x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg i) (h.x_nonneg j))
        (h.x_nonneg k)) (gapMat_nonneg h i j)) (gapMat_nonneg h j k)) (gapMat_nonneg h k i)
    by_cases hpos : 0 < x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i
    · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpos)
      obtain ⟨ht1, ht2, ht3⟩ := tMass_pos_of_triple_pos h hpos
      set P := max (tMass C x i j) (max (tMass C x j k) (tMass C x k i))
      have hP_pos : 0 < P := lt_of_lt_of_le ht1 (le_max_left _ _)
      have hc := hcoeff i j k ht1 ht2 ht3
      simp only [ne_of_gt hP_pos, ↓reduceIte]
      have hdiv := div_le_div_of_nonneg_right hc (le_of_lt hP_pos)
      have hleft : P * (rB i j + rB j k + rB k i - 2) / P = rB i j + rB j k + rB k i - 2 :=
        mul_div_cancel_left₀ _ (ne_of_gt hP_pos)
      rw [hleft] at hdiv
      linarith [hdiv, show (1 - 6 * g + 4 * g ^ 2 / (1 + g)) * (1 / P) =
        (1 - 6 * g + 4 * g ^ 2 / (1 + g)) / P by ring]
    · have hw0 : x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i = 0 :=
        le_antisymm (not_lt.mp hpos) hwnn
      simp [hw0]
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt i j k
  have hLHS : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
        ((1 - 6 * g + 4 * g ^ 2 / (1 + g)) *
          (let P := max (tMass C x i j) (max (tMass C x j k) (tMass C x k i))
           if P = 0 then 0 else 1 / P) + 2)) =
      (1 - 6 * g + 4 * g ^ 2 / (1 + g)) * Lambda C x + 2 * gapTriple C x := by
    unfold Lambda gapTriple
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
              ((1 - 6 * g + 4 * g ^ 2 / (1 + g)) *
                (let P := max (tMass C x i j) (max (tMass C x j k) (tMass C x k i))
                 if P = 0 then 0 else 1 / P) + 2)
        = (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (1 - 6 * g + 4 * g ^ 2 / (1 + g)) *
              (x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
                (let P := max (tMass C x i j) (max (tMass C x j k) (tMass C x k i))
                 if P = 0 then 0 else 1 / P))) +
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i * 2 := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => by ring
      _ = (1 - 6 * g + 4 * g ^ 2 / (1 + g)) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
              (let P := max (tMass C x i j) (max (tMass C x j k) (tMass C x k i))
               if P = 0 then 0 else 1 / P)) +
          2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [hLHS] at hsum_le
  have h2D := two_defect_eq_M_and_var C x a h.x_sum heq
  linarith [hsum_le, hacc, hB_int, h2D]

/-- **Theorem 11 (`T53 §2`): `1 - 2a ≤ (√33 - 5)/4` implies `D ≥ 0` on all equalized kernels.** -/
theorem sharp_cubic_of_mean_gap_threshold {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a)
    (hg_le : 1 - 2 * a ≤ (Real.sqrt 33 - 5) / 4) : 0 ≤ sharpDefect C x a := by
  set g := meanGap C x
  have hg_eq : g = 1 - 2 * a := meanGap_eq_of_rowEq h.x_sum heq
  have hg_nn : 0 ≤ g := meanGap_nonneg h
  have h1g_pos : 0 < 1 + g := by linarith
  have hpoly : 0 ≤ 1 - 5 * g - 2 * g ^ 2 := by
    have h4g : 4 * g + 5 ≤ Real.sqrt 33 := by linarith [hg_eq, hg_le]
    have hsq : (4 * g + 5) ^ 2 ≤ 33 := by
      have := mul_self_le_mul_self (by linarith) h4g
      rw [show Real.sqrt 33 * Real.sqrt 33 = 33 by exact Real.mul_self_sqrt (by norm_num)] at this
      rwa [sq]
    linarith
  have hc_nn : 0 ≤ 1 - 6 * g + 4 * g ^ 2 / (1 + g) := by
    have : 1 - 6 * g + 4 * g ^ 2 / (1 + g) = (1 - 5 * g - 2 * g ^ 2) / (1 + g) := by
      field_simp [ne_of_gt h1g_pos]; ring
    rw [this]; exact div_nonneg hpoly (le_of_lt h1g_pos)
  have hbd := sharp_cubic_mean_gap_bound h heq
  linarith [mul_nonneg hc_nn (Lambda_nonneg h), hbd]

/-- **Theorem 12 (`T53 intro`): Arbitrary unequalized zero-diagonal soft kernels with
    `min_i (C x)_i ≥ (9 - √33) / 8` satisfy `2T ≥ (3a - 1)²`.** -/
theorem sharp_cubic_arbitrary_soft_kernel_threshold {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (hrow : ∀ i : Fin n, a ≤ ∑ j : Fin n, C i j * x j)
    (ha_lo : (9 - Real.sqrt 33) / 8 ≤ a) : 0 ≤ sharpDefect C x a := by
  have ha_pos : 0 < a := by
    have : Real.sqrt 33 < 9 := by
      have : (33 : ℝ) < 9 ^ 2 := by norm_num
      exact (Real.sqrt_lt' (by norm_num)).mpr this
    linarith
  let r : Fin n → ℝ := fun i => ∑ j : Fin n, C i j * x j
  have hr_pos : ∀ i : Fin n, 0 < r i := fun i => lt_of_lt_of_le ha_pos (hrow i)
  let C' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => C i j * (a / r i)
  have hscale_le : ∀ i : Fin n, a / r i ≤ 1 := fun i => (div_le_one (hr_pos i)).mpr (hrow i)
  have hscale_nn : ∀ i : Fin n, 0 ≤ a / r i := fun i => div_nonneg (le_of_lt ha_pos) (le_of_lt (hr_pos i))
  have hC'_le : ∀ i j : Fin n, C' i j ≤ C i j := fun i j => by
    dsimp [C']; exact mul_le_of_le_one_right (h.C_nonneg i j) (hscale_le i)
  have h' : SoftKernel C' x :=
    { C_nonneg := fun i j => mul_nonneg (h.C_nonneg i j) (hscale_nn i)
      pair_le_one := fun i j => le_trans (add_le_add (hC'_le i j) (hC'_le j i)) (h.pair_le_one i j)
      x_nonneg := h.x_nonneg
      x_sum := h.x_sum }
  have heq' : RowEqualized C' x a := fun i => by
    dsimp [C']
    calc ∑ j : Fin n, C i j * (a / r i) * x j
        = (a / r i) * (∑ j : Fin n, C i j * x j) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = a := div_mul_cancel₀ a (ne_of_gt (hr_pos i))
  have hT_le : traceDensity C' x ≤ traceDensity C x := by
    rw [traceDensity_eq_sum, traceDensity_eq_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => ?_
    have hwx : 0 ≤ x i * x j * x k :=
      mul_nonneg (mul_nonneg (h.x_nonneg i) (h.x_nonneg j)) (h.x_nonneg k)
    have hp1 : C' i j * C' j k ≤ C i j * C j k :=
      mul_le_mul (hC'_le i j) (hC'_le j k) (h'.C_nonneg j k) (h.C_nonneg i j)
    have hp2 : C' i j * C' j k * C' k i ≤ C i j * C j k * C k i :=
      mul_le_mul hp1 (hC'_le k i) (h'.C_nonneg k i) (mul_nonneg (h.C_nonneg i j) (h.C_nonneg j k))
    nlinarith [hwx, hp2]
  have hD' := sharp_cubic_of_mean_gap_threshold h' heq' (by linarith [ha_lo])
  unfold sharpDefect at hD' ⊢; linarith

/-! ## §3.1–3.2. Finite Soft Tournaments & Spectral Two-Eigenvalue Test (`T53 (9)–(11)`) -/

/-- Exact continuum-tournament identity for any zero-gap matrix `C' = J/2 + K'`. -/
private lemma zero_gap_trace_eq {n : ℕ} (C' : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (hxsum : ∑ i : Fin n, x i = 1)
    (hG0 : ∀ i j : Fin n, C' i j + C' j i = 1) :
    let k : Fin n → ℝ := fun i => ∑ j : Fin n, skewMat C' i j * x j
    2 * traceDensity C' x = 1 / 4 - 3 * (∑ i : Fin n, x i * k i ^ 2) := by
  intro k
  let K : Matrix (Fin n) (Fin n) ℝ := skewMat C'
  have hK_ji : ∀ i j, K j i = -K i j := fun i j => by dsimp [K, skewMat]; ring
  have hC_eq : ∀ i j, C' i j = 1 / 2 + K i j := fun i j => by
    dsimp [K, skewMat]; linarith [hG0 i j]
  have hk_mean : ∑ i : Fin n, x i * k i = 0 := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, x i * x j * K i j) =
        -(∑ i : Fin n, ∑ j : Fin n, x i * x j * K i j) := by
      calc ∑ i : Fin n, ∑ j : Fin n, x i * x j * K i j
          = ∑ i : Fin n, ∑ j : Fin n, -(x j * x i * K j i) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                rw [hK_ji i j]; ring
        _ = -(∑ i : Fin n, ∑ j : Fin n, x j * x i * K j i) := by
              simp_rw [Finset.sum_neg_distrib]
        _ = -(∑ j : Fin n, ∑ i : Fin n, x j * x i * K j i) := by rw [Finset.sum_comm]
    have heq : (∑ i : Fin n, x i * k i) = ∑ i : Fin n, ∑ j : Fin n, x i * x j * K i j :=
      Finset.sum_congr rfl fun i _ => by
        dsimp [k, K]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    linarith [h1, heq]
  have hK3 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      x i * x j * x l * K i j * K j l * K l i) = 0 := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        x i * x j * x l * K i j * K j l * K l i) =
        -(∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
          x i * x j * x l * K i j * K j l * K l i) := by
      calc _ = ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
              -(x i * x l * x j * K i l * K l j * K j i) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun l _ => by
                  rw [hK_ji j i, hK_ji l j, hK_ji i l]; ring
        _ = -(∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n,
              x i * x l * x j * K i l * K l j * K j i) := by
              simp_rw [Finset.sum_neg_distrib]
              congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    linarith
  have hKK_sum : ∀ i j l : Fin n,
      x i * x j * x l * C' i j * C' j l * C' l i =
      (1 / 8) * (x i * x j * x l) +
      (1 / 4) * (x i * x j * x l * (K i j + K j l + K l i)) +
      (1 / 2) * (x i * x j * x l * (K i j * K j l + K j l * K l i + K l i * K i j)) +
      x i * x j * x l * K i j * K j l * K l i := fun i j l => by
    rw [hC_eq i j, hC_eq j l, hC_eq l i]; ring
  rw [traceDensity_eq_sum]
  simp_rw [hKK_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x i * x j * x l) = 1 := by
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x i * x j * x l
        = ∑ i : Fin n, ∑ j : Fin n, x i * x j * (∑ l : Fin n, x l) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin n, x i * (∑ j : Fin n, x j) := by
            simp_rw [hxsum, mul_one]
            exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hxsum, mul_one]
      _ = 1 := by simp_rw [hxsum, mul_one]; exact hxsum
  have hK1 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x i * x j * x l * K i j) = 0 := by
    calc _ = ∑ i : Fin n, x i * k i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [k, K]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          calc ∑ l : Fin n, x i * x j * x l * skewMat C' i j
              = (x i * (skewMat C' i j * x j)) * ∑ l : Fin n, x l := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
            _ = x i * (skewMat C' i j * x j) := by rw [hxsum, mul_one]
      _ = 0 := hk_mean
  have hK2 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x i * x j * x l * K j l) = 0 := by
    rw [Finset.sum_comm]
    calc _ = ∑ j : Fin n, ∑ l : Fin n, ∑ i : Fin n, x j * x l * x i * K j l :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm.trans
            (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring)
      _ = 0 := hK1
  have hK3' : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x i * x j * x l * K l i) = 0 := by
    rw [sum_swap3]
    calc _ = ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, x l * x i * x j * K l i :=
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := hK1
  have hKK1 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x i * x j * x l * (K i j * K j l)) =
      -(∑ j : Fin n, x j * k j ^ 2) := by
    rw [Finset.sum_comm]
    calc _ = ∑ j : Fin n, -(x j * k j ^ 2) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hk_j : (∑ i : Fin n, x i * K i j) = -k j := by
            dsimp [k, K]
            calc ∑ i : Fin n, x i * K i j
                = ∑ i : Fin n, -(K j i * x i) := Finset.sum_congr rfl fun i _ => by
                    rw [hK_ji i j]; ring
              _ = -∑ i : Fin n, K j i * x i := Finset.sum_neg_distrib _
          have : ∑ i : Fin n, ∑ l : Fin n, x i * x j * x l * (K i j * K j l) =
              x j * ((∑ i : Fin n, x i * K i j) * (∑ l : Fin n, K j l * x l)) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => by ring
          rw [this, hk_j]; dsimp [k, K]; ring
      _ = -(∑ j : Fin n, x j * k j ^ 2) := Finset.sum_neg_distrib _
  have hKK2 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x i * x j * x l * (K j l * K l i)) =
      -(∑ l : Fin n, x l * k l ^ 2) := by
    rw [sum_swap3]
    calc _ = ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, x i * x l * x j * (K i l * K l j) :=
          Finset.sum_congr rfl fun l _ => Finset.sum_comm.trans
            (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring)
      _ = -(∑ l : Fin n, x l * k l ^ 2) := by rw [← hKK1, Finset.sum_comm]
  have hKK3 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x i * x j * x l * (K l i * K i j)) =
      -(∑ i : Fin n, x i * k i ^ 2) := by
    calc _ = ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n, x l * x i * x j * (K l i * K i j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans
            (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring)
      _ = -(∑ i : Fin n, x i * k i ^ 2) := by rw [← hKK1, Finset.sum_comm]
  have hlin_sum : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x i * x j * x l * (K i j + K j l + K l i)) = 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib, hK1, hK2, hK3']; ring
  have hquad_sum : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      x i * x j * x l * (K i j * K j l + K j l * K l i + K l i * K i j)) =
      -3 * (∑ i : Fin n, x i * k i ^ 2) := by
    simp_rw [mul_add, Finset.sum_add_distrib, hKK1, hKK2, hKK3]; ring
  have h1' : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x i * x j * x l) = 1 := h1
  have hstep : 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      ((1 / 8) * (x i * x j * x l) +
       (1 / 4) * (x i * x j * x l * (K i j + K j l + K l i)) +
       (1 / 2) * (x i * x j * x l * (K i j * K j l + K j l * K l i + K l i * K i j)) +
       x i * x j * x l * K i j * K j l * K l i)) =
      2 * ((1 / 8) * (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x i * x j * x l) +
           (1 / 4) * (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x i * x j * x l * (K i j + K j l + K l i)) +
           (1 / 2) * (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
             x i * x j * x l * (K i j * K j l + K j l * K l i + K l i * K i j)) +
           ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x i * x j * x l * K i j * K j l * K l i) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1', hlin_sum, hquad_sum, hK3] at hstep
  have hL : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      (1 / 8 * (x i * x j * x l) +
       1 / 4 * (x i * x j * x l * (K i j + K j l + K l i)) +
       1 / 2 * (x i * x j * x l * (K i j * K j l + K j l * K l i + K l i * K i j)) +
       x i * x j * x l * K i j * K j l * K l i)) =
      1 / 8 * (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x i * x j * x l) +
      1 / 4 * (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x i * x j * x l * (K i j + K j l + K l i)) +
      1 / 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        x i * x j * x l * (K i j * K j l + K j l * K l i + K l i * K i j)) +
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x i * x j * x l * K i j * K j l * K l i := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  calc 2 * (1 / 8 * (∑ i : Fin n, ∑ i_1 : Fin n, x i * x i_1 * ∑ i, x i) +
            1 / 4 * (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x i * x j * x l * (K i j + K j l + K l i)) +
            1 / 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
              x i * x j * x l * (K i j * K j l + K j l * K l i + K l i * K i j)) +
            ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x i * x j * x l * K i j * K j l * K l i)
      = 1 / 4 - 3 * (∑ i : Fin n, x i * k i ^ 2) := by
          have h1'' : (∑ i : Fin n, ∑ i_1 : Fin n, x i * x i_1 * ∑ i : Fin n, x i) = 1 := by
            simp_rw [hxsum, mul_one]
            calc ∑ i : Fin n, ∑ j : Fin n, x i * x j
                = ∑ i : Fin n, x i * (∑ j : Fin n, x j) :=
                    Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
              _ = 1 := by simp_rw [hxsum, mul_one]; exact hxsum
          rw [h1'', hlin_sum, hquad_sum, hK3]; ring

/-- **Theorem 13 (`T53 §3.1 (9)`): Exact finite soft-tournament trace identity.** -/
theorem finite_soft_tournament_trace_identity {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (hxsum : ∑ i : Fin n, x i = 1)
    (hdiag : ∀ i : Fin n, C i i = 0)
    (htourn : ∀ i j : Fin n, i ≠ j → C i j + C j i = 1) :
    let k : Fin n → ℝ := fun i => ∑ j : Fin n, skewMat C i j * x j
    let s3 : ℝ := ∑ i : Fin n, x i ^ 3
    let p : Fin n → ℝ := fun i => ∑ j : Fin n, C i j * x j * C j i
    2 * traceDensity C x = 1 / 4 - 3 * (∑ i : Fin n, x i * k i ^ 2) - s3 / 4 -
      3 * (∑ i : Fin n, x i ^ 2 * p i) := by
  intro k s3 p
  let C' : Matrix (Fin n) (Fin n) ℝ := C + (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hG0 : ∀ i j : Fin n, C' i j + C' j i = 1 := fun i j => by
    dsimp [C']
    by_cases hij : i = j
    · subst hij; simp [hdiag i]; norm_num
    · simp [hij, Ne.symm hij, htourn i j hij]
  have hskew : skewMat C' = skewMat C := by
    ext i j; dsimp [skewMat, C']
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hzg := zero_gap_trace_eq C' x hxsum hG0
  dsimp only at hzg; rw [hskew] at hzg
  have hCX : C' * Matrix.diagonal x = C * Matrix.diagonal x + (1 / 2 : ℝ) • Matrix.diagonal x := by
    dsimp [C']; rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  let A := C * Matrix.diagonal x
  let E := Matrix.diagonal x
  have hpow : (A + (1 / 2 : ℝ) • E) ^ 3 =
      A ^ 3 + (1 / 2 : ℝ) • (A * A * E + A * E * A + E * A * A) +
      (1 / 4 : ℝ) • (A * E * E + E * A * E + E * E * A) + (1 / 8 : ℝ) • E ^ 3 := by
    rw [show (A + (1 / 2 : ℝ) • E) ^ 3 = (A + (1 / 2 : ℝ) • E) * (A + (1 / 2 : ℝ) • E) * (A + (1 / 2 : ℝ) • E) by simp [pow_succ],
        show A ^ 3 = A * A * A by simp [pow_succ],
        show E ^ 3 = E * E * E by simp [pow_succ]]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have htr_diff : traceDensity C' x = traceDensity C x +
      (3 / 2 : ℝ) * (∑ i : Fin n, x i ^ 2 * p i) + s3 / 8 := by
    unfold traceDensity
    rw [hCX, hpow, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    have c1 : Matrix.trace (A * E * A) = Matrix.trace (A * A * E) := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have c2 : Matrix.trace (E * A * A) = Matrix.trace (A * A * E) := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    have c3 : Matrix.trace (E * A * E) = Matrix.trace (A * E * E) := by
      rw [Matrix.trace_mul_comm (E * A) E, ← Matrix.mul_assoc E E A,
        Matrix.trace_mul_comm (E * E) A, ← Matrix.mul_assoc A E E]
    have c4 : Matrix.trace (E * E * A) = Matrix.trace (A * E * E) := by
      rw [Matrix.trace_mul_comm (E * E) A, ← Matrix.mul_assoc A E E]
    have hAEE : Matrix.trace (A * E * E) = 0 := by
      unfold Matrix.trace
      simp [A, E, Matrix.mul_apply, Matrix.diagonal_apply, hdiag]
    have hAAE : Matrix.trace (A * A * E) = ∑ i : Fin n, x i ^ 2 * p i := by
      unfold Matrix.trace
      simp only [A, E, p, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hE3 : Matrix.trace (E ^ 3) = s3 := by
      unfold Matrix.trace; simp [E, s3, pow_succ]
    simp only [smul_eq_mul, c1, c2, c3, c4, hAEE, hAAE, hE3]; ring
  linarith [hzg, htr_diff]

/-- **Theorem 14 (`T53 §3.1 (10)`): EVERY finite soft tournament with `min_i (Cx)_i > 1/3`
    has strictly positive sharp defect `2T > (3a - 1)²`.** -/
theorem finite_soft_tournament_sharp_cubic {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (hdiag : ∀ i : Fin n, C i i = 0)
    (htourn : ∀ i j : Fin n, i ≠ j → C i j + C j i = 1)
    (ha_gt : 1 / 3 < a) (hrow : ∀ i : Fin n, a ≤ ∑ j : Fin n, C i j * x j) :
    0 < sharpDefect C x a := by
  set m := 1 / 2 - a
  set k : Fin n → ℝ := fun i => ∑ j : Fin n, skewMat C i j * x j
  set s2 : ℝ := ∑ i : Fin n, x i ^ 2
  set s3 : ℝ := ∑ i : Fin n, x i ^ 3
  set p : Fin n → ℝ := fun i => ∑ j : Fin n, C i j * x j * C j i
  have htr := finite_soft_tournament_trace_identity C x h.x_sum hdiag htourn
  dsimp only at htr
  have hC_avg : ∑ i : Fin n, x i * (∑ j : Fin n, C i j * x j) = (1 - s2) / 2 := by
    have hpair : ∀ i j : Fin n, C i j + C j i = 1 - if i = j then 1 else 0 := fun i j => by
      by_cases hij : i = j
      · subst hij; simp [hdiag i]
      · simp [hij, htourn i j hij]
    have hsum2 : 2 * (∑ i : Fin n, ∑ j : Fin n, x i * x j * C i j) = 1 - s2 := by
      have hsw : (∑ i : Fin n, ∑ j : Fin n, x i * x j * C j i) =
          ∑ i : Fin n, ∑ j : Fin n, x i * x j * C i j :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun i _ => by ring)
      calc 2 * (∑ i : Fin n, ∑ j : Fin n, x i * x j * C i j)
          = ∑ i : Fin n, ∑ j : Fin n, x i * x j * (C i j + C j i) := by
              simp_rw [mul_add, Finset.sum_add_distrib, hsw]; ring
        _ = (∑ i : Fin n, ∑ j : Fin n, x i * x j) - s2 := by
              simp_rw [hpair, mul_sub, mul_one, Finset.sum_sub_distrib]
              congr 1; simp [s2, sq]
        _ = 1 - s2 := by
              rw [show (∑ i : Fin n, ∑ j : Fin n, x i * x j) = (∑ i : Fin n, x i) ^ 2 by
                rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm,
                h.x_sum]; ring
    have heq : (∑ i : Fin n, x i * (∑ j : Fin n, C i j * x j)) =
        ∑ i : Fin n, ∑ j : Fin n, x i * x j * C i j :=
      Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    linarith [hsum2, heq]
  have hs2_le : s2 ≤ 2 * m := by
    have hge : a ≤ ∑ i : Fin n, x i * (∑ j : Fin n, C i j * x j) := by
      calc a = ∑ i : Fin n, x i * a := by rw [← Finset.sum_mul, h.x_sum, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (h.x_nonneg i)
    linarith [hC_avg, hge, show m = 1 / 2 - a from rfl]
  have hm_pos : 0 < m := by
    have hs2_nn : 0 ≤ s2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    by_cases h0 : s2 = 0
    · exfalso
      have hx0 : ∀ i : Fin n, x i = 0 := fun i => by
        have hle := Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
        nlinarith [hle, h0]
      have : ∑ i : Fin n, x i = 0 := Finset.sum_eq_zero fun i _ => hx0 i
      linarith [h.x_sum]
    · have : 0 < s2 := lt_of_le_of_ne hs2_nn (Ne.symm h0)
      linarith [hs2_le]
  have hm_lt : m < 1 / 6 := by dsimp [m]; linarith
  have hk_mean : ∑ i : Fin n, x i * k i = 0 := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, x i * x j * skewMat C i j) =
        -(∑ i : Fin n, ∑ j : Fin n, x i * x j * skewMat C i j) := by
      calc _ = ∑ i : Fin n, ∑ j : Fin n, -(x j * x i * skewMat C j i) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                dsimp [skewMat]; ring
        _ = -(∑ i : Fin n, ∑ j : Fin n, x j * x i * skewMat C j i) := by
              simp_rw [Finset.sum_neg_distrib]
        _ = -(∑ j : Fin n, ∑ i : Fin n, x j * x i * skewMat C j i) := by rw [Finset.sum_comm]
    have heq : (∑ i : Fin n, x i * k i) = ∑ i : Fin n, ∑ j : Fin n, x i * x j * skewMat C i j :=
      Finset.sum_congr rfl fun i _ => by
        dsimp [k]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    linarith [h1, heq]
  have h2k : ∀ i : Fin n, 2 * k i = 2 * (∑ j : Fin n, C i j * x j) - (1 - x i) := fun i => by
    dsimp [k, skewMat]
    calc 2 * ∑ j : Fin n, (C i j - C j i) / 2 * x j
        = ∑ j : Fin n, (2 * (C i j * x j) - (C i j + C j i) * x j) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 2 * (∑ j : Fin n, C i j * x j) - ∑ j : Fin n, (1 - if i = j then 1 else 0) * x j := by
            simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun j _ => by
              by_cases hij : i = j
              · subst hij; simp [hdiag i]
              · simp [hij, htourn i j hij]
      _ = 2 * (∑ j : Fin n, C i j * x j) - (1 - x i) := by
            simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, h.x_sum]; simp
  have hxi_le : ∀ i : Fin n, x i ≤ 1 / 2 + m := fun i => by
    have h1 : ∑ j : Fin n, C i j * x j ≤ 1 - x i := by
      calc ∑ j : Fin n, C i j * x j
          ≤ ∑ j : Fin n, (1 - if i = j then 1 else 0) * x j := Finset.sum_le_sum fun j _ => by
              refine mul_le_mul_of_nonneg_right ?_ (h.x_nonneg j)
              by_cases hij : i = j
              · subst hij; simp [hdiag i]
              · simp [hij]; linarith [h.C_nonneg j i, htourn i j hij]
        _ = 1 - x i := by simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, h.x_sum]; simp
    linarith [hrow i, h1, show m = 1 / 2 - a from rfl]
  have hk_sq : ∀ i : Fin n, k i ^ 2 ≤ (1 / 2 - m) * k i + m / 2 - x i / 2 * (m + 1 / 2 - x i / 2) := fun i => by
    have hlo : -m + x i / 2 ≤ k i := by linarith [h2k i, hrow i, show m = 1 / 2 - a from rfl]
    have hhi : k i ≤ 1 / 2 - x i / 2 := by
      have h1 : ∑ j : Fin n, C i j * x j ≤ 1 - x i := by
        calc ∑ j : Fin n, C i j * x j
            ≤ ∑ j : Fin n, (1 - if i = j then 1 else 0) * x j := Finset.sum_le_sum fun j _ => by
                refine mul_le_mul_of_nonneg_right ?_ (h.x_nonneg j)
                by_cases hij : i = j
                · subst hij; simp [hdiag i]
                · simp [hij]; linarith [h.C_nonneg j i, htourn i j hij]
          _ = 1 - x i := by simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, h.x_sum]; simp
      linarith [h2k i, h1]
    nlinarith [hlo, hhi, h.x_nonneg i, hm_pos, hxi_le i]
  have hsum_k2 : (∑ i : Fin n, x i * k i ^ 2) ≤
      m / 2 - (m + 1 / 2) / 2 * s2 + s3 / 4 := by
    calc ∑ i : Fin n, x i * k i ^ 2
        ≤ ∑ i : Fin n, ((1 / 2 - m) * (x i * k i) + (m / 2) * x i -
            ((m + 1 / 2) / 2) * x i ^ 2 + (1 / 4) * x i ^ 3) :=
          Finset.sum_le_sum fun i _ => by
            have := mul_le_mul_of_nonneg_left (hk_sq i) (h.x_nonneg i); linarith
      _ = m / 2 - (m + 1 / 2) / 2 * s2 + s3 / 4 := by
          have hs_x : (∑ i : Fin n, (m / 2) * x i) = m / 2 := by rw [← Finset.mul_sum, h.x_sum, mul_one]
          have hs_k : (∑ i : Fin n, (1 / 2 - m) * (x i * k i)) = 0 := by rw [← Finset.mul_sum, hk_mean, mul_zero]
          have hs_2 : (∑ i : Fin n, ((m + 1 / 2) / 2) * x i ^ 2) = (m + 1 / 2) / 2 * s2 := (Finset.mul_sum _ _ _).symm
          have hs_3 : (∑ i : Fin n, (1 / 4) * x i ^ 3) = s3 / 4 := by rw [← Finset.mul_sum]; dsimp [s3]; ring
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              hs_k, hs_x, hs_2, hs_3]; ring
  have hp_le : ∀ i : Fin n, p i ≤ (1 - x i) / 4 := fun i => by
    dsimp [p]
    calc ∑ j : Fin n, C i j * x j * C j i
        ≤ ∑ j : Fin n, (1 - if i = j then 1 else 0) * x j / 4 := Finset.sum_le_sum fun j _ => by
            by_cases hij : i = j
            · subst hij; simp [hdiag i]
            · simp only [hij, ↓reduceIte, sub_zero, one_mul]
              have hsum := htourn i j hij
              have hfact : C i j * C j i ≤ 1 / 4 := by nlinarith [sq_nonneg (C i j - C j i), hsum]
              have hxj : 0 ≤ x j := h.x_nonneg j
              calc C i j * x j * C j i = x j * (C i j * C j i) := by ring
                _ ≤ x j * (1 / 4) := mul_le_mul_of_nonneg_left hfact hxj
                _ = x j / 4 := by ring
      _ = (1 - x i) / 4 := by
            rw [← Finset.sum_div]; congr 1
            have : ∑ j : Fin n, (1 - if i = j then (1 : ℝ) else 0) * x j =
                (∑ j : Fin n, x j) - ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * x j := by
              have hpt : ∀ j : Fin n, (1 - if i = j then (1 : ℝ) else 0) * x j =
                  x j - (if i = j then (1 : ℝ) else 0) * x j := fun _ => by ring
              simp_rw [hpt, Finset.sum_sub_distrib]
            rw [this, h.x_sum]; simp
  have hsum_p : (∑ i : Fin n, x i ^ 2 * p i) ≤ (s2 - s3) / 4 := by
    calc ∑ i : Fin n, x i ^ 2 * p i
        ≤ ∑ i : Fin n, (x i ^ 2 / 4 - x i ^ 3 / 4) := Finset.sum_le_sum fun i _ => by
            have := mul_le_mul_of_nonneg_left (hp_le i) (sq_nonneg (x i)); linarith
      _ = (s2 - s3) / 4 := by simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div]; dsimp [s2, s3]; ring
  have hD_step : m * (1 / 2 - 3 * m) + (m / 2) * s2 - s3 / 12 ≤ sharpDefect C x a / 3 := by
    unfold sharpDefect; rw [htr]
    have hconst : (3 * a - 1) ^ 2 = (1 / 2 - 3 * m) ^ 2 := by dsimp [m]; ring
    rw [hconst]; linarith [hsum_k2, hsum_p]
  have hs3_le : s3 ≤ (1 / 2 + m) * s2 := by
    dsimp [s2, s3]; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [hxi_le i, sq_nonneg (x i)]
  have hD2 : m * (1 / 2 - 3 * m) + (5 * m - 1 / 2) / 12 * s2 ≤ sharpDefect C x a / 3 := by
    linarith [hD_step, hs3_le]
  have hs2_nn : 0 ≤ s2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_cases hm10 : 1 / 10 ≤ m
  · have hpos1 : 0 < m * (1 / 2 - 3 * m) := mul_pos hm_pos (by linarith)
    have hnn2 : 0 ≤ (5 * m - 1 / 2) / 12 * s2 := mul_nonneg (by linarith) hs2_nn
    linarith
  · push Not at hm10
    have hlow : (5 * m - 1 / 2) / 12 * (2 * m) ≤ (5 * m - 1 / 2) / 12 * s2 :=
      mul_le_mul_of_nonpos_left hs2_le (by linarith)
    have hpos : 0 < m * (1 / 2 - 3 * m) + (5 * m - 1 / 2) / 12 * (2 * m) := by
      have : m * (1 / 2 - 3 * m) + (5 * m - 1 / 2) / 12 * (2 * m) =
          5 * m * (1 - 26 * m / 5) / 12 := by ring
      rw [this]; nlinarith
    linarith

/-- **Theorem 15 (`T53 §3.2 (11a)`): Frobenius skew bound `4 ‖K̃‖_F² ≤ 1 - 2g + tr(G̃²)`.** -/
theorem frobenius_skew_bound {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) :
    let u : Fin n → ℝ := fun i => Real.sqrt (x i)
    let Gtilde : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal u * gapMat C * Matrix.diagonal u
    let Ktilde : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal u * skewMat C * Matrix.diagonal u
    4 * (∑ i : Fin n, ∑ j : Fin n, Ktilde i j ^ 2) ≤
      1 - 2 * meanGap C x + Matrix.trace (Gtilde * Gtilde) := by
  intro u Gtilde Ktilde
  have hu_sq : ∀ i : Fin n, u i * u i = x i := fun i => Real.mul_self_sqrt (h.x_nonneg i)
  have hG_entry : ∀ i j : Fin n, Gtilde i j = u i * u j * gapMat C i j := fun i j => by
    simp [Gtilde, Matrix.mul_apply, Matrix.diagonal_apply]; ring
  have hK_entry : ∀ i j : Fin n, Ktilde i j = u i * u j * skewMat C i j := fun i j => by
    simp [Ktilde, Matrix.mul_apply, Matrix.diagonal_apply]; ring
  have hpt : ∀ i j : Fin n, 4 * Ktilde i j ^ 2 ≤ x i * x j * (1 - gapMat C i j) ^ 2 := fun i j => by
    rw [hK_entry]
    have h4K : 4 * (skewMat C i j) ^ 2 ≤ (1 - gapMat C i j) ^ 2 := by
      dsimp [skewMat, gapMat]
      nlinarith [h.C_nonneg i j, h.C_nonneg j i]
    have hmul := mul_le_mul_of_nonneg_left h4K (mul_nonneg (h.x_nonneg i) (h.x_nonneg j))
    have hlhs : 4 * (u i * u j * skewMat C i j) ^ 2 = x i * x j * (4 * skewMat C i j ^ 2) := by
      linear_combination (4 * skewMat C i j ^ 2 * (u j * u j)) * hu_sq i +
        (4 * skewMat C i j ^ 2 * x i) * hu_sq j
    linarith
  have htrG2 : Matrix.trace (Gtilde * Gtilde) =
      ∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j ^ 2 := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply, hG_entry]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    calc (u i * u j * gapMat C i j) * (u j * u i * gapMat C j i)
        = (u i * u i) * (u j * u j) * (gapMat C i j * gapMat C j i) := by ring
      _ = x i * x j * gapMat C i j ^ 2 := by rw [hu_sq i, hu_sq j, gapMat_symm C j i]; ring
  have hRHS : (∑ i : Fin n, ∑ j : Fin n, x i * x j * (1 - gapMat C i j) ^ 2) =
      1 - 2 * meanGap C x + ∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j ^ 2 := by
    have hexp : ∀ i j : Fin n, x i * x j * (1 - gapMat C i j) ^ 2 =
        x i * x j - 2 * (x i * (gapMat C i j * x j)) + x i * x j * gapMat C i j ^ 2 := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, x i * x j) = 1 := by
      calc _ = ∑ i : Fin n, x i * (∑ j : Fin n, x j) :=
              Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = 1 := by simp_rw [h.x_sum, mul_one]; exact h.x_sum
    have h2 : (∑ i : Fin n, ∑ j : Fin n, x i * (gapMat C i j * x j)) = meanGap C x := by
      unfold meanGap gapDeg; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have h1' : (∑ i : Fin n, x i * ∑ j : Fin n, x j) = 1 := by
      simp_rw [h.x_sum, mul_one]; exact h.x_sum
    have h2' : (∑ i : Fin n, x i * ∑ j : Fin n, gapMat C i j * x j) = meanGap C x := rfl
    rw [h1', h2']
  rw [htrG2, ← hRHS]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hpt i j

/-- Exact `4D = 12 L - Z + 3g(1 - 2g)` identity (from `T53 (1)`). -/
private lemma four_defect_GK_identity {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (a : ℝ) (hx : ∀ i, 0 ≤ x i) (hxsum : ∑ i : Fin n, x i = 1)
    (heq : RowEqualized C x a) :
    let u : Fin n → ℝ := fun i => Real.sqrt (x i)
    let Gtilde : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal u * gapMat C * Matrix.diagonal u
    let Ktilde : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal u * skewMat C * Matrix.diagonal u
    4 * sharpDefect C x a =
      12 * Matrix.trace (Gtilde * Ktildeᵀ * Ktilde) - Matrix.trace (Gtilde ^ 3) +
      3 * meanGap C x * (1 - 2 * meanGap C x) := by
  intro u Gtilde Ktilde
  let c : Fin n → ℝ := fun k => ∑ i : Fin n, C i k * x i
  have hD := defect_eq_three_y_minus_Z C x a hxsum heq
  obtain ⟨hy, _⟩ := intExit_and_intPred_expand C x a hxsum heq
  have hg_eq : meanGap C x = 1 - 2 * a := meanGap_eq_of_rowEq hxsum heq
  have h2D := two_defect_eq_M_and_var C x a hxsum heq
  have hu_sq : ∀ i : Fin n, u i * u i = x i := fun i => Real.mul_self_sqrt (hx i)
  have hG_e : ∀ i j : Fin n, Gtilde i j = u i * u j * gapMat C i j := fun i j => by
    simp [Gtilde, Matrix.mul_apply, Matrix.diagonal_apply]; ring
  have hK_e : ∀ i j : Fin n, Ktilde i j = u i * u j * skewMat C i j := fun i j => by
    simp [Ktilde, Matrix.mul_apply, Matrix.diagonal_apply]; ring
  have hZ_tr : Matrix.trace (Gtilde ^ 3) = gapTriple C x := by
    rw [show Gtilde ^ 3 = Gtilde * Gtilde * Gtilde by simp [pow_succ]]
    unfold Matrix.trace gapTriple
    simp only [Matrix.diag_apply, Matrix.mul_apply, hG_e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      calc (u i * u k * gapMat C i k) * (u k * u j * gapMat C k j) * (u j * u i * gapMat C j i)
          = (u i * u i) * (u j * u j) * (u k * u k) * (gapMat C i k * gapMat C k j * gapMat C j i) := by ring
        _ = x i * x k * x j * gapMat C i k * gapMat C k j * gapMat C j i := by
              rw [hu_sq i, hu_sq j, hu_sq k]; ring
  have hL_tr : Matrix.trace (Gtilde * Ktildeᵀ * Ktilde) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * gapMat C i j * skewMat C j k * skewMat C i k := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, hG_e, hK_e]
    have hstep1 : (∑ i : Fin n, ∑ k : Fin n,
        (∑ j : Fin n, u i * u j * gapMat C i j * (u k * u j * skewMat C k j)) *
        (u k * u i * skewMat C k i)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          x i * x j * x k * gapMat C i j * skewMat C j k * skewMat C i k := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        have h1 : skewMat C k j = -skewMat C j k := by dsimp [skewMat]; ring
        have h2 : skewMat C k i = -skewMat C i k := by dsimp [skewMat]; ring
        rw [h1, h2]
        calc (u i * u j * gapMat C i j * (u k * u j * -skewMat C j k)) * (u k * u i * -skewMat C i k)
            = (u i * u i) * (u j * u j) * (u k * u k) *
                (gapMat C i j * skewMat C j k * skewMat C i k) := by ring
          _ = x i * x j * x k * gapMat C i j * skewMat C j k * skewMat C i k := by
                rw [hu_sq i, hu_sq j, hu_sq k]; ring
    exact hstep1
  rw [hL_tr, hZ_tr]
  have hpt : ∀ i j k : Fin n,
      4 * (skewMat C j k * skewMat C i k) =
      2 * (C i k * C j k + C k i * C k j) - (1 - gapMat C i k) * (1 - gapMat C j k) := fun i j k => by
    dsimp [skewMat, gapMat]; ring
  have h12L : 12 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      x i * x j * x k * gapMat C i j * skewMat C j k * skewMat C i k) =
      6 * (∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * combMass C x i j) -
      3 * (meanGap C x - 2 * (gapVar C x + meanGap C x ^ 2) + gapTriple C x) := by
    have h4L : 4 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * gapMat C i j * skewMat C j k * skewMat C i k) =
        2 * (∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * combMass C x i j) -
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          x i * x j * x k * gapMat C i j * (1 - gapMat C i k) * (1 - gapMat C j k) := by
      rw [Finset.mul_sum]
      calc _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              (2 * (x i * x j * gapMat C i j * (x k * C i k * C j k + x k * C k i * C k j)) -
               x i * x j * x k * gapMat C i j * (1 - gapMat C i k) * (1 - gapMat C j k)) :=
            Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
                  linear_combination (x i * x j * x k * gapMat C i j) * hpt i j k
        _ = _ := by
            simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            congr 1; congr 1
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            unfold combMass exitMass predMass
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
    have hS : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * gapMat C i j * (1 - gapMat C i k) * (1 - gapMat C j k)) =
        meanGap C x - 2 * (gapVar C x + meanGap C x ^ 2) + gapTriple C x := by
      have hexp : ∀ i j k : Fin n,
          x i * x j * x k * gapMat C i j * (1 - gapMat C i k) * (1 - gapMat C j k) =
          x i * x j * x k * gapMat C i j -
          x i * x j * x k * gapMat C i j * gapMat C i k -
          x i * x j * x k * gapMat C i j * gapMat C j k +
          x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i := fun i j k => by
        rw [gapMat_symm C k i]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * gapMat C i j) =
          meanGap C x := by
        unfold meanGap gapDeg
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        calc ∑ k : Fin n, x i * x j * x k * gapMat C i j
            = (x i * (gapMat C i j * x j)) * ∑ k : Fin n, x k := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = x i * (gapMat C i j * x j) := by rw [hxsum, mul_one]
      have h2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          x i * x j * x k * gapMat C i j * gapMat C i k) =
          ∑ i : Fin n, x i * gapDeg C x i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold gapDeg; rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      have h3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          x i * x j * x k * gapMat C i j * gapMat C j k) =
          ∑ j : Fin n, x j * gapDeg C x j ^ 2 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        unfold gapDeg; rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [gapMat_symm C j i]; ring
      have hvar_eq : (∑ i : Fin n, x i * gapDeg C x i ^ 2) = gapVar C x + meanGap C x ^ 2 := by
        unfold gapVar
        have he : ∀ i : Fin n, x i * (gapDeg C x i - meanGap C x) ^ 2 =
            x i * gapDeg C x i ^ 2 - 2 * meanGap C x * (x i * gapDeg C x i) +
            x i * meanGap C x ^ 2 := fun _ => by ring
        simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, hxsum]
        have hmg : (∑ i : Fin n, x i * gapDeg C x i) = meanGap C x := rfl
        rw [hmg]; linarith
      rw [h1, h2, h3, hvar_eq]; unfold gapTriple; ring
    linarith [h4L, hS]
  linarith [h12L, h2D]

/-- Helper: `Gtilde = D_x^{1/2} G D_x^{1/2}` is symmetric / Hermitian. -/
lemma gapMat_tilde_isHermitian {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    let u : Fin n → ℝ := fun k => Real.sqrt (x k)
    (Matrix.diagonal u * gapMat C * Matrix.diagonal u).IsHermitian := by
  ext p q; simp [Matrix.mul_apply, Matrix.diagonal_apply, gapMat_symm]; ring

/-- **Theorem 16 (`T53 §3.2 (11b)`): Spectral two-eigenvalue certificate.** -/
theorem spectral_two_eigenvalue_bound {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a ω : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a) (hω_nn : 0 ≤ ω)
    (hspec : ∀ (i j : Fin n), i ≠ j →
      -ω ≤ (gapMat_tilde_isHermitian C x).eigenvalues i +
           (gapMat_tilde_isHermitian C x).eigenvalues j) :
    let u : Fin n → ℝ := fun i => Real.sqrt (x i)
    let Gtilde : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal u * gapMat C * Matrix.diagonal u
    3 * meanGap C x * (1 - 2 * meanGap C x) - gapTriple C x -
      (3 / 2) * ω * (1 - 2 * meanGap C x + Matrix.trace (Gtilde * Gtilde)) ≤
      4 * sharpDefect C x a := by
  intro u Gtilde
  have hH : Gtilde.IsHermitian := gapMat_tilde_isHermitian C x
  let Ktilde : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal u * skewMat C * Matrix.diagonal u
  have hK_skew : Ktildeᵀ = -Ktilde := by
    ext p q; simp [Ktilde, skewMat, Matrix.mul_apply, Matrix.diagonal_apply]; ring
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  have hU_orth : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hU_orth' : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  let lam := hH.eigenvalues
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal lam
  have hG_diag : Gtilde = U * D * Uᵀ := by
    have hsp := hH.spectral_theorem
    simpa [U, D, lam, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using hsp
  let K' : Matrix (Fin n) (Fin n) ℝ := Uᵀ * Ktilde * U
  have hK'_skew : K'ᵀ = -K' := by
    dsimp [K']
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hK_skew]
    simp [Matrix.mul_assoc]
  have hK'_diag : ∀ i : Fin n, K' i i = 0 := fun i => by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hK'_skew
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this; linarith
  have hL_eq : Matrix.trace (Gtilde * Ktildeᵀ * Ktilde) =
      ∑ i : Fin n, ∑ j : Fin n, lam i * K' i j ^ 2 := by
    have h1 : Matrix.trace (Gtilde * Ktildeᵀ * Ktilde) = Matrix.trace (D * K'ᵀ * K') := by
      rw [hG_diag]
      have hK_eq : Ktilde = U * K' * Uᵀ := by
        dsimp [K']
        calc Ktilde = (U * Uᵀ) * Ktilde * (U * Uᵀ) := by rw [hU_orth', Matrix.one_mul, Matrix.mul_one]
          _ = U * (Uᵀ * Ktilde * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      rw [hK_eq]
      have hKt : (U * K' * Uᵀ)ᵀ = U * K'ᵀ * Uᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [hKt]
      have hprod : U * D * Uᵀ * (U * K'ᵀ * Uᵀ) * (U * K' * Uᵀ) = U * (D * K'ᵀ * K') * Uᵀ := by
        calc U * D * Uᵀ * (U * K'ᵀ * Uᵀ) * (U * K' * Uᵀ)
            = U * D * (Uᵀ * U) * K'ᵀ * (Uᵀ * U) * K' * Uᵀ := by simp only [Matrix.mul_assoc]
          _ = U * (D * K'ᵀ * K') * Uᵀ := by rw [hU_orth]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_orth, Matrix.one_mul]
    rw [h1]; unfold Matrix.trace
    simp only [D, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hji : K' j i = -K' i j := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hK'_skew
      simpa using this
    rw [hji]; ring
  have hL_ge : -(ω / 2) * (∑ i : Fin n, ∑ j : Fin n, K' i j ^ 2) ≤
      Matrix.trace (Gtilde * Ktildeᵀ * Ktilde) := by
    rw [hL_eq]
    have hsym : (∑ i : Fin n, ∑ j : Fin n, lam i * K' i j ^ 2) =
        (∑ i : Fin n, ∑ j : Fin n, (lam i + lam j) / 2 * K' i j ^ 2) := by
      have hsw : (∑ i : Fin n, ∑ j : Fin n, lam j * K' i j ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, lam i * K' i j ^ 2 :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
          have hji : K' j i = -K' i j := by
            have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hK'_skew
            simpa using this
          rw [hji]; ring)
      have : ∀ i j : Fin n, (lam i + lam j) / 2 * K' i j ^ 2 =
          (lam i * K' i j ^ 2 + lam j * K' i j ^ 2) / 2 := fun _ _ => by ring
      simp_rw [this, ← Finset.sum_div, Finset.sum_add_distrib, hsw]; ring
    rw [hsym, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [hK'_diag i]
    · have := hspec i j hij
      nlinarith [sq_nonneg (K' i j)]
  have hfrob_eq : (∑ i : Fin n, ∑ j : Fin n, K' i j ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, Ktilde i j ^ 2 := by
    have h1 : Matrix.trace (K'ᵀ * K') = Matrix.trace (Ktildeᵀ * Ktilde) := by
      dsimp [K']
      have hKt : (Uᵀ * Ktilde * U)ᵀ = Uᵀ * Ktildeᵀ * U := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [hKt]
      calc Matrix.trace (Uᵀ * Ktildeᵀ * U * (Uᵀ * Ktilde * U))
          = Matrix.trace (Uᵀ * Ktildeᵀ * (U * Uᵀ) * Ktilde * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Uᵀ * (Ktildeᵀ * Ktilde) * U) := by
              rw [hU_orth']; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = Matrix.trace (U * Uᵀ * (Ktildeᵀ * Ktilde)) := by
              rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        _ = Matrix.trace (Ktildeᵀ * Ktilde) := by rw [hU_orth', Matrix.one_mul]
    have hnorm : ∀ M : Matrix (Fin n) (Fin n) ℝ,
        Matrix.trace (Mᵀ * M) = ∑ i : Fin n, ∑ j : Fin n, M i j ^ 2 := fun M => by
      unfold Matrix.trace; simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [← hnorm K', ← hnorm Ktilde, h1]
  have hfrob := frobenius_skew_bound h
  have h4D := four_defect_GK_identity C x a h.x_nonneg h.x_sum heq
  have hZ_tr : Matrix.trace (Gtilde ^ 3) = gapTriple C x := by
    have hu_sq : ∀ i : Fin n, u i * u i = x i := fun i => Real.mul_self_sqrt (h.x_nonneg i)
    have hG_e : ∀ i j : Fin n, Gtilde i j = u i * u j * gapMat C i j := fun i j => by
      simp [Gtilde, Matrix.mul_apply, Matrix.diagonal_apply]; ring
    rw [show Gtilde ^ 3 = Gtilde * Gtilde * Gtilde by simp [pow_succ]]
    unfold Matrix.trace gapTriple
    simp only [Matrix.diag_apply, Matrix.mul_apply, hG_e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      calc (u i * u k * gapMat C i k) * (u k * u j * gapMat C k j) * (u j * u i * gapMat C j i)
          = (u i * u i) * (u j * u j) * (u k * u k) * (gapMat C i k * gapMat C k j * gapMat C j i) := by ring
        _ = x i * x k * x j * gapMat C i k * gapMat C k j * gapMat C j i := by
              rw [hu_sq i, hu_sq j, hu_sq k]; ring
  rw [hfrob_eq] at hL_ge
  nlinarith [h4D, hZ_tr, hL_ge, hfrob, hω_nn]

/-- **Theorem 17 (`T53 §3.2`): Positive-semidefinite gap matrix implies `D ≥ 0`.** -/
theorem psd_gap_sharp_cubic {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a) (ha_lo : 1 / 3 < a) (ha_hi : a ≤ 1 / 2)
    (hpsd : (Matrix.diagonal (fun i => Real.sqrt (x i)) * gapMat C *
             Matrix.diagonal (fun i => Real.sqrt (x i))).PosSemidef) :
    0 ≤ sharpDefect C x a := by
  have hg_eq : meanGap C x = 1 - 2 * a := meanGap_eq_of_rowEq h.x_sum heq
  have hg_nn : 0 ≤ meanGap C x := by linarith
  have hg_lt : meanGap C x < 1 / 3 := by linarith
  have hZ_le : gapTriple C x ≤ meanGap C x := by
    unfold gapTriple meanGap gapDeg
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i
        ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * gapMat C i j :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
            have h1 : 0 ≤ x i * x j * x k * gapMat C i j :=
              mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg i) (h.x_nonneg j)) (h.x_nonneg k))
                (gapMat_nonneg h i j)
            have h2 : gapMat C j k * gapMat C k i ≤ 1 := by
              nlinarith [gapMat_nonneg h j k, gapMat_le_one h j k,
                gapMat_nonneg h k i, gapMat_le_one h k i]
            nlinarith
      _ = ∑ i : Fin n, x i * ∑ j : Fin n, gapMat C i j * x j :=
          Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            calc ∑ k : Fin n, x i * x j * x k * gapMat C i j
                = (x i * (gapMat C i j * x j)) * ∑ k : Fin n, x k := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
              _ = x i * (gapMat C i j * x j) := by rw [h.x_sum, mul_one]
  have hspec := spectral_two_eigenvalue_bound h heq le_rfl (fun i j _ => by
    have h1 : 0 ≤ (gapMat_tilde_isHermitian C x).eigenvalues i := hpsd.eigenvalues_nonneg i
    have h2 : 0 ≤ (gapMat_tilde_isHermitian C x).eigenvalues j := hpsd.eigenvalues_nonneg j
    linarith)
  nlinarith [hspec, hZ_le, hg_nn, hg_lt]

/-! ## §4.2–4.3. No-Heavy-Site, Cycle-Clearing & Row-Slack Curvature (`T53 (16)`) -/

/-- **Theorem 18 (`T53 §4.2`): No heavy site (`x_i / 2 ≥ a`) can have negative defect.** -/
theorem no_heavy_site_at_negative_defect {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (hdiag : ∀ i : Fin n, C i i = 1 / 2)
    (ha_lo : 1 / 3 ≤ a) (ha_hi : a ≤ 1 / 2)
    (hheavy : ∃ i : Fin n, a ≤ x i / 2) : 0 ≤ sharpDefect C x a := by
  obtain ⟨i0, hi0⟩ := hheavy
  have hT_ge : x i0 ^ 3 / 8 ≤ traceDensity C x := by
    rw [traceDensity_eq_sum]
    have hterm : x i0 ^ 3 / 8 = x i0 * x i0 * x i0 * C i0 i0 * C i0 i0 * C i0 i0 := by
      rw [hdiag i0]; ring
    rw [hterm]
    refine le_trans (Finset.single_le_sum (f := fun k =>
      x i0 * x i0 * x k * C i0 i0 * C i0 k * C k i0)
      (fun k _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (h.x_nonneg i0) (h.x_nonneg i0)) (h.x_nonneg k)) (h.C_nonneg i0 i0))
        (h.C_nonneg i0 k)) (h.C_nonneg k i0)) (Finset.mem_univ i0)) ?_
    refine le_trans (Finset.single_le_sum (f := fun j => ∑ k,
      x i0 * x j * x k * C i0 j * C j k * C k i0)
      (fun j _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (h.x_nonneg i0) (h.x_nonneg j)) (h.x_nonneg k)) (h.C_nonneg i0 j))
          (h.C_nonneg j k)) (h.C_nonneg k i0)) (Finset.mem_univ i0)) ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, ∑ k,
      x i * x j * x k * C i j * C j k * C k i)
      (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (h.x_nonneg i) (h.x_nonneg j)) (h.x_nonneg k)) (h.C_nonneg i j))
          (h.C_nonneg j k)) (h.C_nonneg k i)) (Finset.mem_univ i0)
  have hx3 : 2 * a ^ 3 ≤ x i0 ^ 3 / 4 := by
    have ha0 : 0 ≤ a := by linarith
    have h2a : 2 * a ≤ x i0 := by linarith
    have : (2 * a) ^ 3 ≤ x i0 ^ 3 := pow_le_pow_left₀ (by linarith) h2a 3
    linarith
  have hpoly : 0 ≤ 2 * a ^ 3 - (3 * a - 1) ^ 2 := by
    have : 2 * a ^ 3 - (3 * a - 1) ^ 2 = (2 * a - 1) * (a ^ 2 - 4 * a + 1) := by ring
    rw [this]
    have h1 : 2 * a - 1 ≤ 0 := by linarith
    have h2 : a ^ 2 - 4 * a + 1 ≤ 0 := by nlinarith
    nlinarith
  unfold sharpDefect; linarith

/-- **Theorem 19 (`T53 §4.3 (16)`): Bidirectional cycle circulation has nonpositive curvature.** -/
theorem bidirectional_cycle_circulation_nonpos {n m : ℕ} (hm : 3 ≤ m)
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (hdiag : ∀ i : Fin n, C i i = 1 / 2)
    (c : Fin m → Fin n) (hc_inj : Function.Injective c) (hc_pos : ∀ r : Fin m, 0 < x (c r)) :
    let next : Fin m → Fin m := fun r => ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    let prev : Fin m → Fin m := fun r => ⟨(r.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
      ∑ r : Fin m, ((if i = c r ∧ j = c (next r) then (1 : ℝ) else 0) -
                    (if i = c (next r) ∧ j = c r then (1 : ℝ) else 0))
    let H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
      if x i = 0 ∨ x j = 0 then 0 else Q i j / (x i * x j)
    let HX := H * Matrix.diagonal x
    (∀ i : Fin n, ∑ j : Fin n, HX i j = 0) ∧
    Matrix.trace (HX ^ 3) = 0 ∧
    6 * Matrix.trace (C * Matrix.diagonal x * HX ^ 2) =
      -6 * (∑ r : Fin m, gapMat C (c (prev r)) (c (next r)) / x (c r)) ∧
    6 * Matrix.trace (C * Matrix.diagonal x * HX ^ 2) ≤ 0 := by
  intro next prev Q H HX
  have hQ_skew : ∀ i j : Fin n, Q j i = -Q i j := fun i j => by
    dsimp [Q]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => by
      have he1 : (j = c r ∧ i = c (next r)) ↔ (i = c (next r) ∧ j = c r) := and_comm
      have he2 : (j = c (next r) ∧ i = c r) ↔ (i = c r ∧ j = c (next r)) := and_comm
      simp only [he1, he2]; ring
  have hQ_row : ∀ i : Fin n, ∑ j : Fin n, Q i j = 0 := fun i => by
    dsimp [Q]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_sub_distrib]
    have h1 : (∑ r : Fin m, ∑ j : Fin n, if i = c r ∧ j = c (next r) then (1 : ℝ) else 0) =
        ∑ r : Fin m, if i = c r then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun r _ => by
        by_cases hi : i = c r <;> simp [hi]
    have h2 : (∑ r : Fin m, ∑ j : Fin n, if i = c (next r) ∧ j = c r then (1 : ℝ) else 0) =
        ∑ r : Fin m, if i = c (next r) then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun r _ => by
        by_cases hi : i = c (next r) <;> simp [hi]
    have hnext_bij : Function.Bijective next := by
      refine (Fintype.bijective_iff_injective_and_card next).mpr ⟨fun r1 r2 heq => ?_, rfl⟩
      have hv := congrArg Fin.val heq; dsimp [next] at hv
      have h1lt := r1.isLt; have h2lt := r2.isLt
      apply Fin.ext
      by_cases ha : r1.val + 1 < m <;> by_cases hb : r2.val + 1 < m
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
      · rw [Nat.mod_eq_of_lt ha, show r2.val + 1 = m by omega, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt hb, show r1.val + 1 = m by omega, Nat.mod_self] at hv; omega
      · omega
    rw [h1, h2]
    have hsh := Equiv.sum_comp (Equiv.ofBijective next hnext_bij) (fun r => if i = c r then (1 : ℝ) else 0)
    change _ - (∑ r : Fin m, if i = c (next r) then (1 : ℝ) else 0) = 0
    rw [← hsh]
    -- Wait: `simp_rw [Finset.sum_sub_distrib]` split inside `∑ r`, rewrite directly!
    exact sub_self _
  have hHX_row : ∀ i : Fin n, ∑ j : Fin n, HX i j = 0 := fun i => by
    have hHX_e : ∀ j : Fin n, HX i j = if x i = 0 ∨ x j = 0 then 0 else Q i j / x i := fun j => by
      simp only [HX, H, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.of_apply]
      by_cases hxi : x i = 0
      · simp [hxi]
      · by_cases hxj : x j = 0
        · simp [hxj]
        · simp only [hxi, hxj, or_self, ↓reduceIte]; field_simp [hxi, hxj]
    have hQ_supp : ∀ j : Fin n, x j = 0 → Q i j = 0 := fun j hxj => by
      dsimp [Q]; refine Finset.sum_eq_zero fun r _ => ?_
      have h1 : j ≠ c (next r) := fun heq => by rw [heq] at hxj; exact ne_of_gt (hc_pos (next r)) hxj
      have h2 : j ≠ c r := fun heq => by rw [heq] at hxj; exact ne_of_gt (hc_pos r) hxj
      simp [h1, h2]
    by_cases hxi : x i = 0
    · simp [hHX_e, hxi]
    · calc ∑ j : Fin n, HX i j
          = ∑ j : Fin n, Q i j / x i := Finset.sum_congr rfl fun j _ => by
              rw [hHX_e j]; by_cases hxj : x j = 0
              · simp [hxj, hQ_supp j hxj]
              · simp [hxi, hxj]
        _ = (∑ j : Fin n, Q i j) / x i := (Finset.sum_div _ _ _).symm
        _ = 0 := by rw [hQ_row i, zero_div]
  let u : Fin n → ℝ := fun i => Real.sqrt (x i)
  have hu_sq : ∀ i : Fin n, u i * u i = x i := fun i => Real.mul_self_sqrt (h.x_nonneg i)
  let A_skew : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal u * H * Matrix.diagonal u
  have hQ_zero_x : ∀ i j : Fin n, x i = 0 ∨ x j = 0 → Q i j = 0 := fun i j hij => by
    dsimp [Q]; refine Finset.sum_eq_zero fun r _ => ?_
    rcases hij with hxi | hxj
    · have h1 : i ≠ c r := fun heq => by rw [heq] at hxi; exact ne_of_gt (hc_pos r) hxi
      have h2 : i ≠ c (next r) := fun heq => by rw [heq] at hxi; exact ne_of_gt (hc_pos (next r)) hxi
      simp [h1, h2]
    · have h1 : j ≠ c (next r) := fun heq => by rw [heq] at hxj; exact ne_of_gt (hc_pos (next r)) hxj
      have h2 : j ≠ c r := fun heq => by rw [heq] at hxj; exact ne_of_gt (hc_pos r) hxj
      simp [h1, h2]
  have hA_e : ∀ i j : Fin n, A_skew i j =
      if x i = 0 ∨ x j = 0 then 0 else Q i j / (u i * u j) := fun i j => by
    have hmul : A_skew i j = u i * H i j * u j := by
      simp only [A_skew, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hmul]; dsimp only [H, Matrix.of_apply]
    by_cases hij : x i = 0 ∨ x j = 0
    · rcases hij with hxi | hxj
      · have hui : u i = 0 := by simp [u, hxi]
        simp [hxi, hui]
      · have huj : u j = 0 := by simp [u, hxj]
        simp [hxj, huj]
    · push Not at hij
      simp only [hij.1, hij.2, or_false, ↓reduceIte]
      have hui : u i ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (h.x_nonneg i) (Ne.symm hij.1)))
      have huj : u j ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (h.x_nonneg j) (Ne.symm hij.2)))
      calc u i * (Q i j / (x i * x j)) * u j
          = u i * (Q i j / ((u i * u i) * (u j * u j))) * u j := by rw [hu_sq i, hu_sq j]
        _ = Q i j / (u i * u j) := by field_simp [hui, huj]
  have hA_skew : A_skewᵀ = -A_skew := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, hA_e]
    by_cases hij : x i = 0 ∨ x j = 0
    · have hji : x j = 0 ∨ x i = 0 := hij.symm
      simp [hij, hji]
    · have hji : ¬(x j = 0 ∨ x i = 0) := fun hc => hij hc.symm
      simp only [hij, hji, ↓reduceIte, hQ_skew i j]; ring
  have hHX3 : Matrix.trace (HX ^ 3) = 0 := by
    have hsim : Matrix.trace (HX ^ 3) = Matrix.trace (A_skew ^ 3) := by
      have hHX_e : ∀ i j : Fin n, HX i j = (if u i = 0 then 0 else A_skew i j / u i) * u j := fun i j => by
        have hmul : HX i j = H i j * x j := by
          simp only [HX, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hmul, hA_e]; dsimp only [H, Matrix.of_apply]
        by_cases hxi : x i = 0
        · simp [hxi]
        · by_cases hxj : x j = 0
          · simp [hxj]
          · have hui : u i ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (h.x_nonneg i) (Ne.symm hxi)))
            have huj : u j ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (h.x_nonneg j) (Ne.symm hxj)))
            simp only [hxi, hxj, or_false, hui, ↓reduceIte]
            calc Q i j / (x i * x j) * x j
                = Q i j / x i := by field_simp [hxi, hxj]
              _ = Q i j / (u i * u i) := by rw [hu_sq i]
              _ = Q i j / (u i * u j) / u i * u j := by field_simp [hui, huj]
      rw [show HX ^ 3 = HX * HX * HX by simp [pow_succ],
          show A_skew ^ 3 = A_skew * A_skew * A_skew by simp [pow_succ]]
      unfold Matrix.trace; simp only [Matrix.diag_apply, Matrix.mul_apply, hHX_e]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases hi : x i = 0
      · simp [hA_e, hi]
      · by_cases hj : x j = 0
        · simp [hA_e, hj]
        · by_cases hk : x k = 0
          · simp [hA_e, hk]
          · have hui : u i ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (h.x_nonneg i) (Ne.symm hi)))
            have huj : u j ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (h.x_nonneg j) (Ne.symm hj)))
            have huk : u k ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (h.x_nonneg k) (Ne.symm hk)))
            simp only [hui, huj, huk, ↓reduceIte]; field_simp [hui, huj, huk]
    rw [hsim, show A_skew ^ 3 = A_skew * A_skew * A_skew by simp [pow_succ]]
    have ht := Matrix.trace_transpose (A_skew * A_skew * A_skew)
    rw [Matrix.transpose_mul (A_skew * A_skew) A_skew, Matrix.transpose_mul A_skew A_skew, hA_skew] at ht
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.trace_neg] at ht
    rw [← Matrix.mul_assoc] at ht; linarith
  have hquad : 6 * Matrix.trace (C * Matrix.diagonal x * HX ^ 2) =
      -6 * (∑ r : Fin m, gapMat C (c (prev r)) (c (next r)) / x (c r)) := by
    have htr_Q : Matrix.trace (C * Matrix.diagonal x * HX ^ 2) =
        ∑ j : Fin n, if x j = 0 then 0 else
          (∑ i : Fin n, ∑ k : Fin n, Q i j * Q j k * C k i) / x j := by
      have hHX_e : ∀ a b : Fin n, HX a b = if x a = 0 ∨ x b = 0 then 0 else Q a b / x a := fun a b => by
        simp only [HX, H, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.of_apply]
        by_cases hxa : x a = 0 <;> by_cases hxb : x b = 0 <;> simp [hxa, hxb]; field_simp [hxa, hxb]
      rw [show HX ^ 2 = HX * HX by simp [pow_succ]]
      unfold Matrix.trace
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hHX_e]
      have hrewrite : ∀ k i : Fin n,
          (C k i * x i) * (∑ j : Fin n,
            if x j = 0 ∨ x k = 0 then (0 : ℝ)
            else (if x i = 0 ∨ x j = 0 then 0 else Q i j / x i) * (Q j k / x j)) =
          ∑ j : Fin n, if x j = 0 then 0 else Q i j * Q j k * C k i / x j := fun k i => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hxj : x j = 0
        · simp [hxj]
        · by_cases hxi : x i = 0
          · simp [hxj, hxi, hQ_zero_x i j (Or.inl hxi)]
          · by_cases hxk : x k = 0
            · simp [hxj, hxk, hQ_zero_x j k (Or.inr hxk)]
            · simp only [hxj, hxi, hxk, or_self, ↓reduceIte]; field_simp [hxi, hxj]
      simp_rw [hrewrite]
      rw [Finset.sum_comm]
      calc ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
              (if x j = 0 then (0 : ℝ) else Q i j * Q j k * C k i / x j)
          = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
              (if x j = 0 then (0 : ℝ) else Q i j * Q j k * C k i / x j) := sum_swap3 _
        _ = ∑ j : Fin n, if x j = 0 then 0 else
              (∑ i : Fin n, ∑ k : Fin n, Q i j * Q j k * C k i) / x j :=
            Finset.sum_congr rfl fun j _ => by
              by_cases hxj : x j = 0
              · simp [hxj]
              · simp only [hxj, ↓reduceIte, Finset.sum_div]
    have hprev_next : ∀ r : Fin m, next (prev r) = r := fun r => Fin.ext <| by
      dsimp [next, prev]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show r.val + m - 1 + 1 = r.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    have hnext_prev : ∀ r : Fin m, prev (next r) = r := fun r => Fin.ext <| by
      dsimp [next, prev]
      by_cases hlt : r.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlt, show r.val + 1 + m - 1 = r.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      · rw [show r.val + 1 = m by omega, Nat.mod_self,
          show 0 + m - 1 = r.val by omega, Nat.mod_eq_of_lt r.isLt]
    have hQ_col : ∀ (i : Fin n) (r : Fin m),
        Q i (c r) = (if i = c (prev r) then (1 : ℝ) else 0) -
                    (if i = c (next r) then (1 : ℝ) else 0) := fun i r => by
      dsimp [Q]
      simp_rw [Finset.sum_sub_distrib]
      have h1 : (∑ s : Fin m, if i = c s ∧ c r = c (next s) then (1 : ℝ) else 0) =
          if i = c (prev r) then (1 : ℝ) else 0 := by
        rw [Finset.sum_eq_single (prev r)]
        · simp [hprev_next r]
        · intro s _ hs
          have hne : c r ≠ c (next s) := fun heq =>
            hs (by rw [← hnext_prev s, ← hc_inj heq])
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have h2 : (∑ s : Fin m, if i = c (next s) ∧ c r = c s then (1 : ℝ) else 0) =
          if i = c (next r) then (1 : ℝ) else 0 := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hs
          have hne : c r ≠ c s := fun heq => hs (hc_inj heq).symm
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [h1, h2]
    have hQ_not : ∀ i j : Fin n, (∀ r : Fin m, j ≠ c r) → Q i j = 0 := fun i j hj => by
      dsimp [Q]; exact Finset.sum_eq_zero fun r _ => by simp [hj r, hj (next r)]
    have hsum_j : (∑ j : Fin n, if x j = 0 then 0 else
        (∑ i : Fin n, ∑ k : Fin n, Q i j * Q j k * C k i) / x j) =
        -(∑ r : Fin m, gapMat C (c (prev r)) (c (next r)) / x (c r)) := by
      have hS_eq : (Finset.univ.filter fun j : Fin n => ∃ r : Fin m, j = c r) =
          Finset.univ.image c := by ext j; simp [eq_comm]
      have hrest : ∀ j ∉ Finset.univ.image c, (if x j = 0 then 0 else
          (∑ i : Fin n, ∑ k : Fin n, Q i j * Q j k * C k i) / x j) = 0 := fun j hj => by
        have hnot : ∀ r : Fin m, j ≠ c r := fun r heq =>
          hj (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, heq.symm⟩)
        split_ifs
        · rfl
        · simp [hQ_not _ j hnot]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image c)) (fun j _ hj => hrest j hj)]
      rw [Finset.sum_image (fun r1 _ r2 _ heq => hc_inj heq), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [ne_of_gt (hc_pos r), ↓reduceIte]
      have hrow_r : ∀ k : Fin n, Q (c r) k = -Q k (c r) := fun k => hQ_skew k (c r)
      have hnum : (∑ i : Fin n, ∑ k : Fin n, Q i (c r) * Q (c r) k * C k i) =
          -gapMat C (c (prev r)) (c (next r)) := by
        simp_rw [hrow_r, hQ_col]
        have hpn_ne : c (prev r) ≠ c (next r) := fun heq => by
          have hv := congrArg Fin.val (hc_inj heq); dsimp [prev, next] at hv
          have hlt := r.isLt
          by_cases h0 : r.val = 0
          · rw [h0] at hv
            rw [show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega : m - 1 < m),
                show 0 + 1 = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < m)] at hv
            omega
          · by_cases hlast : r.val + 1 = m
            · rw [hlast, Nat.mod_self,
                  show r.val + m - 1 = (r.val - 1) + m by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : r.val - 1 < m)] at hv
              omega
            · rw [show r.val + m - 1 = (r.val - 1) + m by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : r.val - 1 < m),
                  Nat.mod_eq_of_lt (by omega : r.val + 1 < m)] at hv
              omega
        have hexp : ∀ i k : Fin n,
            ((if i = c (prev r) then (1 : ℝ) else 0) - (if i = c (next r) then (1 : ℝ) else 0)) *
            -((if k = c (prev r) then (1 : ℝ) else 0) - (if k = c (next r) then (1 : ℝ) else 0)) * C k i =
            -((if i = c (prev r) then (if k = c (prev r) then C k i else 0) -
                                     (if k = c (next r) then C k i else 0) else 0) -
              (if i = c (next r) then (if k = c (prev r) then C k i else 0) -
                                     (if k = c (next r) then C k i else 0) else 0)) := fun i k => by
          have hnp : c (next r) ≠ c (prev r) := Ne.symm hpn_ne
          by_cases hi1 : i = c (prev r)
          · subst hi1; by_cases hk1 : k = c (prev r)
            · subst hk1; simp [hpn_ne]
            · by_cases hk2 : k = c (next r)
              · subst hk2; simp [hpn_ne, hnp]
              · simp [hpn_ne, hk1, hk2]
          · by_cases hi2 : i = c (next r)
            · subst hi2; by_cases hk1 : k = c (prev r)
              · subst hk1; simp [hpn_ne, hnp]
              · by_cases hk2 : k = c (next r)
                · subst hk2; simp [hnp]
                · simp [hnp, hk1, hk2]
            · simp [hi1, hi2]
        calc ∑ i : Fin n, ∑ k : Fin n,
                ((if i = c (prev r) then (1 : ℝ) else 0) - (if i = c (next r) then (1 : ℝ) else 0)) *
                -((if k = c (prev r) then (1 : ℝ) else 0) - (if k = c (next r) then (1 : ℝ) else 0)) * C k i
            = -(C (c (prev r)) (c (prev r)) - C (c (next r)) (c (prev r)) -
                C (c (prev r)) (c (next r)) + C (c (next r)) (c (next r))) := by
                simp_rw [hexp, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
                simp; ring
          _ = -gapMat C (c (prev r)) (c (next r)) := by
                rw [hdiag, hdiag]; dsimp [gapMat]; ring
      rw [hnum, neg_div]
    rw [htr_Q, hsum_j]; ring
  refine ⟨hHX_row, hHX3, hquad, ?_⟩
  rw [hquad]
  have hnn : 0 ≤ ∑ r : Fin m, gapMat C (c (prev r)) (c (next r)) / x (c r) :=
    Finset.sum_nonneg fun r _ => div_nonneg (gapMat_nonneg h _ _) (le_of_lt (hc_pos r))
  linarith

/-- **Theorem 20 (`T53 §4.3`): Full row-slack selector has strictly negative curvature.** -/
theorem full_row_slack_negative_curvature {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (h : SoftKernel C x) (j : Fin n → Fin n) :
    let HX : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => if k = j i then (1 : ℝ) else 0
    Matrix.trace (C * Matrix.diagonal x * HX * HX) = ∑ l : Fin n, x l * C (j (j l)) l ∧
    Matrix.trace (C * Matrix.diagonal x * HX * HX) ≤ 1 ∧
    6 * Matrix.trace (C * Matrix.diagonal x * HX * HX) - 9 ≤ -3 := by
  intro HX
  have heq : Matrix.trace (C * Matrix.diagonal x * HX * HX) =
      ∑ l : Fin n, x l * C (j (j l)) l := by
    rw [Matrix.trace_mul_comm (C * Matrix.diagonal x * HX) HX, ← Matrix.mul_assoc]
    have hHX2 : ∀ a b : Fin n, (HX * HX) a b = if b = j (j a) then (1 : ℝ) else 0 := fun a b => by
      simp only [HX, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (j a)]
      · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hmul_assoc : ∀ l k i : Fin n, HX l i * (C i k * x k) * HX k l =
        (HX l i * HX k l) * (C i k * x k) := fun _ _ _ => by ring
    calc ∑ l : Fin n, ∑ k : Fin n, (∑ i : Fin n, HX l i * (C i k * x k)) * HX k l
        = ∑ l : Fin n, ∑ i : Fin n, ∑ k : Fin n, (HX l i * HX k l) * (C i k * x k) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            simp_rw [Finset.sum_mul, hmul_assoc]; rw [Finset.sum_comm]
      _ = ∑ l : Fin n, x l * C (j (j l)) l := by
            have hsw : ∀ i k : Fin n, (∑ l : Fin n, (HX l i * HX k l) * (C i k * x k)) =
                (HX * HX) k i * (C i k * x k) := fun i k => by
              rw [← Finset.sum_mul]; congr 1
              rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun l _ => by ring
            calc ∑ l : Fin n, ∑ i : Fin n, ∑ k : Fin n, (HX l i * HX k l) * (C i k * x k)
                = ∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n, (HX l i * HX k l) * (C i k * x k) := by
                    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ i : Fin n, ∑ k : Fin n, (if i = j (j k) then (1 : ℝ) else 0) * (C i k * x k) := by
                    simp_rw [hsw, hHX2]
              _ = ∑ k : Fin n, x k * C (j (j k)) k := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
                      ↓reduceIte]; ring
  have hle : (∑ l : Fin n, x l * C (j (j l)) l) ≤ 1 := by
    calc ∑ l : Fin n, x l * C (j (j l)) l
        ≤ ∑ l : Fin n, x l * 1 := Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (by linarith [h.pair_le_one (j (j l)) l, h.C_nonneg l (j (j l))]) (h.x_nonneg l)
      _ = 1 := by simp [h.x_sum]
  exact ⟨heq, by linarith, by linarith⟩

/-! ## §5.2. Uniform Improvement by Vertex-Insertion Mixture (`T53 §5.2 (20)–(22)`) -/

/-- Sharp cubic target function `f_sharp(a) = (3a - 1)_+²`. -/
def fSharp (a : ℝ) : ℝ := (max 0 (3 * a - 1)) ^ 2

/-- Slope proxy `H_sharp(a) = f'_sharp(a) / 6 = (3a - 1)_+`. -/
def HSharp (a : ℝ) : ℝ := max 0 (3 * a - 1)

/-- CH(3)-equivalent sixth-power target function `f_CH(a) = (2/25) * ((a - 1/3)_+ / 4)^6`. -/
noncomputable def fCH (a : ℝ) : ℝ := (2 / 25) * ((max 0 (a - 1 / 3)) / 4) ^ 6

/-- Slope proxy `H_CH(a) = f'_CH(a) / 6 = (1/50) * ((a - 1/3)_+ / 4)^5`. -/
noncomputable def HCH (a : ℝ) : ℝ := (1 / 50) * ((max 0 (a - 1 / 3)) / 4) ^ 5

/-- Objective `D_f(C, x, a) = 2 T(C, x) - f(a)`. -/
noncomputable def objD {n : ℕ} (f : ℝ → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (a : ℝ) : ℝ :=
  2 * traceDensity C x - f a

/-- Admissible target pair `(f, H)` satisfying convexity support & slope cap `0 ≤ H ≤ 1/2`. -/
structure AdmissibleTarget (f H : ℝ → ℝ) : Prop where
  H_nonneg : ∀ a, 0 ≤ a → a ≤ 1 / 2 → 0 ≤ H a
  H_le_half : ∀ a, 0 ≤ a → a ≤ 1 / 2 → H a ≤ 1 / 2
  support : ∀ a a', 0 ≤ a → a ≤ 1 / 2 → f a + 6 * H a * (a' - a) ≤ f a'

/-- **Theorem 21 (`T53 §5.1 (20)`): Both `f_sharp` and `f_CH` are admissible targets.** -/
theorem fSharp_and_fCH_admissible :
    AdmissibleTarget fSharp HSharp ∧ AdmissibleTarget fCH HCH := by
  constructor
  · refine ⟨fun a _ _ => le_max_left _ _, fun a _ ha => max_le (by norm_num) (by linarith),
      fun a a' _ _ => ?_⟩
    unfold fSharp HSharp
    by_cases h1 : 3 * a - 1 ≤ 0
    · rw [max_eq_left h1]; norm_num
    · push Not at h1
      rw [max_eq_right (le_of_lt h1)]
      have hle : 3 * a' - 1 ≤ max 0 (3 * a' - 1) := le_max_right _ _
      nlinarith [sq_nonneg (max 0 (3 * a' - 1) - (3 * a - 1))]
  · refine ⟨fun a _ _ => by unfold HCH; positivity, fun a _ ha => by
        unfold HCH
        have h1 : max 0 (a - 1 / 3) ≤ 1 / 6 := max_le (by norm_num) (by linarith)
        have h2 : (max 0 (a - 1 / 3)) / 4 ≤ 1 := by linarith
        have h3 : ((max 0 (a - 1 / 3)) / 4) ^ 5 ≤ 1 :=
          pow_le_one₀ (by positivity) h2
        linarith,
      fun a a' _ _ => ?_⟩
    unfold fCH HCH
    set u := max 0 (a - 1 / 3) / 4
    set v := max 0 (a' - 1 / 3) / 4
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    have hv_nn : 0 ≤ v := by dsimp [v]; positivity
    by_cases h1 : a - 1 / 3 ≤ 0
    · have hu0 : u = 0 := by dsimp [u]; rw [max_eq_left h1]; norm_num
      rw [hu0]; simp only [zero_pow (by decide : 6 ≠ 0), zero_pow (by decide : 5 ≠ 0),
        mul_zero, zero_mul, add_zero]
      positivity
    · push Not at h1
      have huv : a' - a ≤ 4 * (v - u) := by
        dsimp [u, v]; rw [max_eq_right (le_of_lt h1)]; linarith [le_max_right 0 (a' - 1 / 3)]
      have hbernoulli : u ^ 6 + 6 * u ^ 5 * (v - u) ≤ v ^ 6 := by
        have hfac : v ^ 6 - u ^ 6 - 6 * u ^ 5 * (v - u) =
            (v - u) ^ 2 * (v ^ 4 + 2 * v ^ 3 * u + 3 * v ^ 2 * u ^ 2 +
                           4 * v * u ^ 3 + 5 * u ^ 4) := by ring
        have hnn : 0 ≤ v ^ 4 + 2 * v ^ 3 * u + 3 * v ^ 2 * u ^ 2 + 4 * v * u ^ 3 + 5 * u ^ 4 := by
          positivity
        nlinarith [sq_nonneg (v - u), hnn, hfac]
      nlinarith [pow_nonneg hu_nn 5, huv, hbernoulli]

/-- Cost `c(r, s) = rᵀ X C X s` of an insertion type `(r, s)`. -/
def insCost {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x r s : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * r i * C i j * x j * s j

/-- **Theorem 22 (`T53 §5.2 (21a)`): Copying baseline sites gives nonnegative gain.** -/
theorem insertion_gain_nonneg_of_copies {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a H : ℝ)
    (_hx_nn : ∀ i, 0 ≤ x i) (_hx_sum : ∑ i : Fin n, x i = 1)
    (heq : RowEqualized C x a) (_hH_nn : 0 ≤ H) :
    let E_s : Fin n → ℝ := fun i => ∑ j : Fin n, x j * C i j
    let E_c : ℝ := ∑ j : Fin n, x j * insCost C x (fun i => C j i) (fun i => C i j)
    E_s = (fun _ => a) ∧ E_c = traceDensity C x ∧
    0 ≤ H * a - E_c - (a * H - traceDensity C x) := by
  intro E_s E_c
  have hs : E_s = fun _ => a := funext fun i => by
    dsimp [E_s]; rw [← heq i]; exact Finset.sum_congr rfl fun j _ => by ring
  have hc : E_c = traceDensity C x := by
    dsimp [E_c, insCost]; rw [traceDensity_eq_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  exact ⟨hs, hc, by rw [hc]; linarith⟩

/-- **Theorem 23 (`T53 §5.2 (21b)`): Weak LP duality for insertion mixtures.** -/
theorem insertion_primal_le_dual {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a H : ℝ)
    (r s : Fin m → Fin n → ℝ) (ν : Fin m → ℝ)
    (hν_nn : ∀ k, 0 ≤ ν k) (hν_sum : ∑ k : Fin m, ν k = 1)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin n, w i = H) :
    let σ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
      (fun i => ∑ k : Fin m, ν k * s k i)
    let c_bar := ∑ k : Fin m, ν k * insCost C x (r k) (s k)
    H * σ - c_bar - (a * H - traceDensity C x) ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
        (fun k => (∑ i : Fin n, w i * s k i) - insCost C x (r k) (s k)) -
      (a * H - traceDensity C x) := by
  intro σ c_bar
  have h1 : H * σ ≤ ∑ k : Fin m, ν k * (∑ i : Fin n, w i * s k i) := by
    calc H * σ = ∑ i : Fin n, w i * σ := by rw [← hw_sum, Finset.sum_mul]
      _ ≤ ∑ i : Fin n, w i * (∑ k : Fin m, ν k * s k i) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) (hw_nn i)
      _ = ∑ k : Fin m, ν k * (∑ i : Fin n, w i * s k i) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ k : Fin m, ν k * ((∑ i : Fin n, w i * s k i) - insCost C x (r k) (s k))) ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
        (fun k => (∑ i : Fin n, w i * s k i) - insCost C x (r k) (s k)) := by
    calc _ ≤ ∑ k : Fin m, ν k * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
              (fun k => (∑ i : Fin n, w i * s k i) - insCost C x (r k) (s k)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun k => (∑ i : Fin n, w i * s k i) - insCost C x (r k) (s k))
              (Finset.mem_univ k)) (hν_nn k)
      _ = _ := by rw [← Finset.sum_mul, hν_sum, one_mul]
  have h3 : (∑ k : Fin m, ν k * ((∑ i : Fin n, w i * s k i) - insCost C x (r k) (s k))) =
      (∑ k : Fin m, ν k * (∑ i : Fin n, w i * s k i)) - c_bar := by
    dsimp [c_bar]; simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith [h1, h2, h3]

private lemma sum_two_new_le {N : ℕ} (isNew : Fin N → Bool) (x' : Fin N → ℝ)
    (term : Fin N × Fin N × Fin N → ℝ) (S2 : Finset (Fin N × Fin N × Fin N)) (ε : ℝ)
    (hx'_nn : ∀ u, 0 ≤ x' u) (hx'_sum : ∑ u, x' u = 1)
    (hnew_sum : ∑ u ∈ Finset.univ.filter (fun u => isNew u = true), x' u = ε)
    (hterm_le : ∀ p, term p ≤ x' p.1 * x' p.2.1 * x' p.2.2)
    (hsub_pred : ∀ p ∈ S2,
      (isNew p.1 = true ∧ isNew p.2.1 = true) ∨
      (isNew p.2.1 = true ∧ isNew p.2.2 = true) ∨
      (isNew p.2.2 = true ∧ isNew p.1 = true)) :
    ∑ p ∈ S2, term p ≤ 3 * ε ^ 2 := by
  let New := Finset.univ.filter (fun u : Fin N => isNew u = true)
  let A12 := Finset.univ.filter fun p : Fin N × Fin N × Fin N =>
    isNew p.1 = true ∧ isNew p.2.1 = true
  let A23 := Finset.univ.filter fun p : Fin N × Fin N × Fin N =>
    isNew p.2.1 = true ∧ isNew p.2.2 = true
  let A31 := Finset.univ.filter fun p : Fin N × Fin N × Fin N =>
    isNew p.2.2 = true ∧ isNew p.1 = true
  have hprob_nn : ∀ p : Fin N × Fin N × Fin N, 0 ≤ x' p.1 * x' p.2.1 * x' p.2.2 := fun p =>
    mul_nonneg (mul_nonneg (hx'_nn p.1) (hx'_nn p.2.1)) (hx'_nn p.2.2)
  have hsub : S2 ⊆ A12 ∪ A23 ∪ A31 := fun p hm => by
    simp only [Finset.mem_union, A12, A23, A31, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hsub_pred p hm with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hA12 : ∑ p ∈ A12, x' p.1 * x' p.2.1 * x' p.2.2 = ε ^ 2 := by
    have : A12 = New ×ˢ (New ×ˢ Finset.univ) := by
      ext ⟨u, v, w⟩
      simp only [A12, New, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, and_true]
    rw [this, Finset.sum_product]
    simp_rw [Finset.sum_product]
    calc ∑ u ∈ New, ∑ v ∈ New, ∑ w : Fin N, x' u * x' v * x' w
        = ∑ u ∈ New, ∑ v ∈ New, x' u * x' v :=
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
              rw [← Finset.mul_sum, hx'_sum, mul_one]
      _ = (∑ u ∈ New, x' u) * (∑ v ∈ New, x' v) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      _ = ε ^ 2 := by rw [hnew_sum]; ring
  have hA23 : ∑ p ∈ A23, x' p.1 * x' p.2.1 * x' p.2.2 = ε ^ 2 := by
    rw [← hA12]
    exact Finset.sum_equiv
      { toFun := fun p => (p.2.1, p.2.2, p.1)
        invFun := fun p => (p.2.2, p.1, p.2.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
      (fun ⟨_, _, _⟩ => by
        simp only [A23, A12, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk])
      (fun ⟨_, _, _⟩ _ => by dsimp only [Equiv.coe_fn_mk]; ring)
  have hA31 : ∑ p ∈ A31, x' p.1 * x' p.2.1 * x' p.2.2 = ε ^ 2 := by
    rw [← hA12]
    exact Finset.sum_equiv
      { toFun := fun p => (p.2.2, p.1, p.2.1)
        invFun := fun p => (p.2.1, p.2.2, p.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
      (fun ⟨_, _, _⟩ => by
        simp only [A31, A12, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk])
      (fun ⟨_, _, _⟩ _ => by dsimp only [Equiv.coe_fn_mk]; ring)
  have hunion : ∀ s t : Finset (Fin N × Fin N × Fin N),
      ∑ p ∈ s ∪ t, x' p.1 * x' p.2.1 * x' p.2.2 ≤
        (∑ p ∈ s, x' p.1 * x' p.2.1 * x' p.2.2) + ∑ p ∈ t, x' p.1 * x' p.2.1 * x' p.2.2 := fun s t => by
    have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun p => x' p.1 * x' p.2.1 * x' p.2.2)
    have h2 : 0 ≤ ∑ p ∈ s ∩ t, x' p.1 * x' p.2.1 * x' p.2.2 :=
      Finset.sum_nonneg fun p _ => hprob_nn p
    linarith
  calc ∑ p ∈ S2, term p
      ≤ ∑ p ∈ S2, x' p.1 * x' p.2.1 * x' p.2.2 := Finset.sum_le_sum fun p _ => hterm_le p
    _ ≤ ∑ p ∈ A12 ∪ A23 ∪ A31, x' p.1 * x' p.2.1 * x' p.2.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hprob_nn p
    _ ≤ (∑ p ∈ A12 ∪ A23, x' p.1 * x' p.2.1 * x' p.2.2) +
        ∑ p ∈ A31, x' p.1 * x' p.2.1 * x' p.2.2 :=
        hunion (A12 ∪ A23) A31
    _ ≤ (∑ p ∈ A12, x' p.1 * x' p.2.1 * x' p.2.2) +
        (∑ p ∈ A23, x' p.1 * x' p.2.1 * x' p.2.2) +
        ∑ p ∈ A31, x' p.1 * x' p.2.1 * x' p.2.2 := by
        linarith [hunion A12 A23]
    _ = 3 * ε ^ 2 := by rw [hA12, hA23, hA31]; ring

private lemma insertion_trace_bound {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x)
    (r s : Fin m → Fin n → ℝ) (ν : Fin m → ℝ)
    (hr_nn : ∀ k i, 0 ≤ r k i) (hs_nn : ∀ k i, 0 ≤ s k i)
    (hrs_le : ∀ k i, r k i + s k i ≤ 1)
    (hν_nn : ∀ k, 0 ≤ ν k) (hν_sum : ∑ k : Fin m, ν k = 1)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 3 / 20)
    (x' : Fin (n + m) → ℝ) (C' : Matrix (Fin (n + m)) (Fin (n + m)) ℝ)
    (hx'_nn : ∀ u, 0 ≤ x' u) (hx'_sum : ∑ u, x' u = 1)
    (hC'_nonneg : ∀ u v, 0 ≤ C' u v) (hC'_pair : ∀ u v, C' u v + C' v u ≤ 1)
    (hx'_inl : ∀ i, x' (finSumFinEquiv (m := n) (n := m) (Sum.inl i)) = (1 - ε) * x i)
    (hx'_inr : ∀ k, x' (finSumFinEquiv (m := n) (n := m) (Sum.inr k)) = ε * ν k)
    (hC'_ll : ∀ i j, C' (finSumFinEquiv (m := n) (n := m) (Sum.inl i))
        (finSumFinEquiv (m := n) (n := m) (Sum.inl j)) = C i j)
    (hC'_lr : ∀ i k, C' (finSumFinEquiv (m := n) (n := m) (Sum.inl i))
        (finSumFinEquiv (m := n) (n := m) (Sum.inr k)) = (1 - 2 * ε) * s k i)
    (hC'_rl : ∀ k i, C' (finSumFinEquiv (m := n) (n := m) (Sum.inr k))
        (finSumFinEquiv (m := n) (n := m) (Sum.inl i)) = (1 - 2 * ε) * r k i + 2 * ε) :
    let c_bar := ∑ k : Fin m, ν k * insCost C x (r k) (s k)
    traceDensity C' x' ≤
      traceDensity C x + 3 * ε * (c_bar - traceDensity C x) + 12 * ε ^ 2 := by
  intro c_bar
  have h1ε : 0 ≤ 1 - ε := by linarith
  have h12ε : 0 ≤ 1 - 2 * ε := by linarith
  have hc_nn : 0 ≤ c_bar := Finset.sum_nonneg fun k _ =>
    mul_nonneg (hν_nn k) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg i) (hr_nn k i)) (h.C_nonneg i j))
        (h.x_nonneg j)) (hs_nn k j))
  let e := finSumFinEquiv (m := n) (n := m)
  let term : Fin (n + m) × Fin (n + m) × Fin (n + m) → ℝ := fun ⟨u, v, w⟩ =>
    x' u * x' v * x' w * C' u v * C' v w * C' w u
  have hT_eq : traceDensity C' x' = ∑ p : Fin (n + m) × Fin (n + m) × Fin (n + m), term p := by
    rw [traceDensity_eq_sum]
    simp_rw [Fintype.sum_prod_type]; rfl
  let isNew : Fin (n + m) → Bool := fun u => match e.symm u with | Sum.inl _ => false | Sum.inr _ => true
  let S0 := Finset.univ.filter fun p : Fin (n + m) × Fin (n + m) × Fin (n + m) =>
    isNew p.1 = false ∧ isNew p.2.1 = false ∧ isNew p.2.2 = false
  let S1a := Finset.univ.filter fun p : Fin (n + m) × Fin (n + m) × Fin (n + m) =>
    isNew p.1 = true ∧ isNew p.2.1 = false ∧ isNew p.2.2 = false
  let S1b := Finset.univ.filter fun p : Fin (n + m) × Fin (n + m) × Fin (n + m) =>
    isNew p.1 = false ∧ isNew p.2.1 = true ∧ isNew p.2.2 = false
  let S1c := Finset.univ.filter fun p : Fin (n + m) × Fin (n + m) × Fin (n + m) =>
    isNew p.1 = false ∧ isNew p.2.1 = false ∧ isNew p.2.2 = true
  let S2 := Finset.univ.filter fun p : Fin (n + m) × Fin (n + m) × Fin (n + m) =>
    (if isNew p.1 then 1 else 0) + (if isNew p.2.1 then 1 else 0) +
    (if isNew p.2.2 then 1 else 0) ≥ 2
  have hcov : Finset.univ = S0 ∪ S1a ∪ S1b ∪ S1c ∪ S2 := by
    ext ⟨u, v, w⟩; simp only [Finset.mem_univ, true_iff, Finset.mem_union,
      Finset.mem_filter, S0, S1a, S1b, S1c, S2]
    cases isNew u <;> cases isNew v <;> cases isNew w <;> decide
  have hd01a : Disjoint S0 S1a := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [S0, S1a, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.1] at h2; cases h2.1
  have hd01b : Disjoint (S0 ∪ S1a) S1b := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [Finset.mem_union, S0, S1a, S1b, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h1 | h1 <;> rw [h1.2.1] at h2 <;> cases h2.2.1
  have hd01c : Disjoint (S0 ∪ S1a ∪ S1b) S1c := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [Finset.mem_union, S0, S1a, S1b, S1c, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with (h1 | h1) | h1 <;> rw [h1.2.2] at h2 <;> cases h2.2.2
  have hdAll : Disjoint (S0 ∪ S1a ∪ S1b ∪ S1c) S2 := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [Finset.mem_union, S0, S1a, S1b, S1c, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ((h1 | h1) | h1) | h1 <;> simp [h1.1, h1.2.1, h1.2.2] at h2
  have hS0 : ∑ p ∈ S0, term p = (1 - ε) ^ 3 * traceDensity C x := by
    rw [traceDensity_eq_sum]
    calc ∑ p ∈ S0, term p
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            term (e (Sum.inl i), e (Sum.inl j), e (Sum.inl k)) := by
            rw [show (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
                term (e (Sum.inl i), e (Sum.inl j), e (Sum.inl k))) =
                ∑ q : Fin n × Fin n × Fin n, term (e (Sum.inl q.1), e (Sum.inl q.2.1), e (Sum.inl q.2.2)) by
                  simp_rw [Fintype.sum_prod_type]]
            symm
            refine Finset.sum_bij (fun q _ => (e (Sum.inl q.1), e (Sum.inl q.2.1), e (Sum.inl q.2.2)))
              (fun q _ => by simp [S0, isNew])
              (fun q1 _ q2 _ heq => by
                simp only [Prod.mk.injEq] at heq
                exact Prod.ext (Sum.inl.inj (e.injective heq.1))
                  (Prod.ext (Sum.inl.inj (e.injective heq.2.1)) (Sum.inl.inj (e.injective heq.2.2))))
              (fun ⟨u, v, w⟩ hmem => by
                simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, isNew] at hmem
                cases hu : e.symm u with
                | inr _ => simp [hu] at hmem
                | inl i =>
                  cases hv : e.symm v with
                  | inr _ => simp [hu, hv] at hmem
                  | inl j =>
                    cases hw : e.symm w with
                    | inr _ => simp [hu, hv, hw] at hmem
                    | inl k =>
                      exact ⟨(i, j, k), Finset.mem_univ _, by
                        simp only [Prod.mk.injEq]
                        exact ⟨by rw [← hu, e.apply_symm_apply],
                               by rw [← hv, e.apply_symm_apply],
                               by rw [← hw, e.apply_symm_apply]⟩⟩)
              (fun _ _ => rfl)
      _ = (1 - ε) ^ 3 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            x i * x j * x k * C i j * C j k * C k i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
              dsimp only [term]
              rw [hx'_inl i, hx'_inl j, hx'_inl k, hC'_ll i j, hC'_ll j k, hC'_ll k i]; ring
  have hS1a_bd : ∑ p ∈ S1a, term p ≤ ε * (1 - ε) ^ 2 * (c_bar + 2 * ε) := by
    have heq1 : ∑ p ∈ S1a, term p =
        ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          term (e (Sum.inr k), e (Sum.inl i), e (Sum.inl j)) := by
      rw [show (∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          term (e (Sum.inr k), e (Sum.inl i), e (Sum.inl j))) =
          ∑ q : Fin m × Fin n × Fin n, term (e (Sum.inr q.1), e (Sum.inl q.2.1), e (Sum.inl q.2.2)) by
            simp_rw [Fintype.sum_prod_type]]
      symm
      refine Finset.sum_bij (fun q _ => (e (Sum.inr q.1), e (Sum.inl q.2.1), e (Sum.inl q.2.2)))
        (fun q _ => by simp [S1a, isNew])
        (fun q1 _ q2 _ heq => by
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (Sum.inr.inj (e.injective heq.1))
            (Prod.ext (Sum.inl.inj (e.injective heq.2.1)) (Sum.inl.inj (e.injective heq.2.2))))
        (fun ⟨u, v, w⟩ hmem => by
          simp only [S1a, Finset.mem_filter, Finset.mem_univ, true_and, isNew] at hmem
          cases hu : e.symm u with
          | inl _ => simp [hu] at hmem
          | inr k =>
            cases hv : e.symm v with
            | inr _ => simp [hu, hv] at hmem
            | inl i =>
              cases hw : e.symm w with
              | inr _ => simp [hu, hv, hw] at hmem
              | inl j =>
                exact ⟨(k, i, j), Finset.mem_univ _, by
                  simp only [Prod.mk.injEq]
                  exact ⟨by rw [← hu, e.apply_symm_apply],
                         by rw [← hv, e.apply_symm_apply],
                         by rw [← hw, e.apply_symm_apply]⟩⟩)
        (fun _ _ => rfl)
    rw [heq1]
    have hterm_le : ∀ k i j, term (e (Sum.inr k), e (Sum.inl i), e (Sum.inl j)) ≤
        ε * (1 - ε) ^ 2 * ν k * (x i * r k i * C i j * x j * s k j +
          2 * ε * (x i * x j)) := fun k i j => by
      dsimp only [term]
      rw [hx'_inr k, hx'_inl i, hx'_inl j, hC'_rl k i, hC'_ll i j, hC'_lr j k]
      have h1 : (1 - 2 * ε) ^ 2 ≤ 1 := by
        have : 0 ≤ 1 - (1 - 2 * ε) ^ 2 := by
          rw [show 1 - (1 - 2 * ε) ^ 2 = 4 * ε * (1 - ε) by ring]
          exact mul_nonneg (by linarith) h1ε
        linarith
      have hC_le : C i j ≤ 1 := by linarith [h.pair_le_one i j, h.C_nonneg j i]
      have hs_le : s k j ≤ 1 := by linarith [hrs_le k j, hr_nn k j]
      have ha : 0 ≤ r k i * C i j * s k j :=
        mul_nonneg (mul_nonneg (hr_nn k i) (h.C_nonneg i j)) (hs_nn k j)
      have hb : C i j * s k j ≤ 1 := by
        calc C i j * s k j ≤ 1 * 1 := mul_le_mul hC_le hs_le (hs_nn k j) (by norm_num)
          _ = 1 := one_mul 1
      have hfac : ((1 - 2 * ε) * r k i + 2 * ε) * C i j * ((1 - 2 * ε) * s k j) ≤
          r k i * C i j * s k j + 2 * ε := by
        have h12_le : 1 - 2 * ε ≤ 1 := by linarith
        calc ((1 - 2 * ε) * r k i + 2 * ε) * C i j * ((1 - 2 * ε) * s k j)
            = (1 - 2 * ε) ^ 2 * (r k i * C i j * s k j) +
              2 * ε * (1 - 2 * ε) * (C i j * s k j) := by ring
          _ ≤ 1 * (r k i * C i j * s k j) + 2 * ε * 1 * 1 := by
              refine add_le_add (mul_le_mul_of_nonneg_right h1 ha) ?_
              have h2e : 2 * ε * (1 - 2 * ε) ≤ 2 * ε :=
                mul_le_of_le_one_right (by linarith) h12_le
              calc 2 * ε * (1 - 2 * ε) * (C i j * s k j)
                  ≤ 2 * ε * 1 := mul_le_mul h2e hb (mul_nonneg (h.C_nonneg i j) (hs_nn k j)) (by linarith)
                _ = 2 * ε * 1 * 1 := by ring
          _ = r k i * C i j * s k j + 2 * ε := by ring
      have hwx : 0 ≤ ε * (1 - ε) ^ 2 * ν k * (x i * x j) :=
        mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hε_pos) (sq_nonneg _)) (hν_nn k))
          (mul_nonneg (h.x_nonneg i) (h.x_nonneg j))
      calc (ε * ν k) * ((1 - ε) * x i) * ((1 - ε) * x j) *
            ((1 - 2 * ε) * r k i + 2 * ε) * C i j * ((1 - 2 * ε) * s k j)
          = (ε * (1 - ε) ^ 2 * ν k * (x i * x j)) *
            (((1 - 2 * ε) * r k i + 2 * ε) * C i j * ((1 - 2 * ε) * s k j)) := by ring
        _ ≤ (ε * (1 - ε) ^ 2 * ν k * (x i * x j)) * (r k i * C i j * s k j + 2 * ε) :=
            mul_le_mul_of_nonneg_left hfac hwx
        _ = ε * (1 - ε) ^ 2 * ν k * (x i * r k i * C i j * x j * s k j + 2 * ε * (x i * x j)) := by ring
    calc ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            term (e (Sum.inr k), e (Sum.inl i), e (Sum.inl j))
        ≤ ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            ε * (1 - ε) ^ 2 * ν k * (x i * r k i * C i j * x j * s k j + 2 * ε * (x i * x j)) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => hterm_le k i j
      _ = ε * (1 - ε) ^ 2 * (c_bar + 2 * ε) := by
          have hx2 : (∑ i : Fin n, ∑ j : Fin n, x i * x j) = 1 := by
            calc _ = ∑ i : Fin n, x i * (∑ j : Fin n, x j) :=
                    Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
              _ = 1 := by simp_rw [h.x_sum, mul_one]; exact h.x_sum
          calc ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
                  ε * (1 - ε) ^ 2 * ν k * (x i * r k i * C i j * x j * s k j + 2 * ε * (x i * x j))
              = ∑ k : Fin m, ε * (1 - ε) ^ 2 * (ν k * insCost C x (r k) (s k) + 2 * ε * ν k) :=
                  Finset.sum_congr rfl fun k _ => by
                    have hsum_in : ∑ i : Fin n, ∑ j : Fin n,
                        (x i * r k i * C i j * x j * s k j + 2 * ε * (x i * x j)) =
                        insCost C x (r k) (s k) + 2 * ε := by
                      calc ∑ i : Fin n, ∑ j : Fin n,
                              (x i * r k i * C i j * x j * s k j + 2 * ε * (x i * x j))
                          = (∑ i : Fin n, ∑ j : Fin n, x i * r k i * C i j * x j * s k j) +
                            ∑ i : Fin n, ∑ j : Fin n, 2 * ε * (x i * x j) := by
                              simp_rw [Finset.sum_add_distrib]
                        _ = insCost C x (r k) (s k) + 2 * ε * ∑ i : Fin n, ∑ j : Fin n, x i * x j := by
                              congr 1; simp_rw [← Finset.mul_sum]
                        _ = insCost C x (r k) (s k) + 2 * ε := by rw [hx2, mul_one]
                    calc ∑ i : Fin n, ∑ j : Fin n,
                            ε * (1 - ε) ^ 2 * ν k *
                              (x i * r k i * C i j * x j * s k j + 2 * ε * (x i * x j))
                        = ε * (1 - ε) ^ 2 * ν k * ∑ i : Fin n, ∑ j : Fin n,
                              (x i * r k i * C i j * x j * s k j + 2 * ε * (x i * x j)) := by
                            rw [Finset.mul_sum]
                            exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
                      _ = ε * (1 - ε) ^ 2 * ν k * (insCost C x (r k) (s k) + 2 * ε) := by
                            rw [hsum_in]
                      _ = ε * (1 - ε) ^ 2 * (ν k * insCost C x (r k) (s k) + 2 * ε * ν k) := by
                            ring
            _ = ε * (1 - ε) ^ 2 * (c_bar + 2 * ε) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hν_sum, mul_one]
  have hcyc1b : ∑ p ∈ S1b, term p = ∑ p ∈ S1a, term p :=
    Finset.sum_equiv
      { toFun := fun p => (p.2.1, p.2.2, p.1)
        invFun := fun p => (p.2.2, p.1, p.2.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
      (fun ⟨_, _, _⟩ => by
        simp only [S1b, S1a, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk]
        tauto)
      (fun ⟨_, _, _⟩ _ => by dsimp only [term, Equiv.coe_fn_mk]; ring)
  have hcyc1c : ∑ p ∈ S1c, term p = ∑ p ∈ S1a, term p :=
    Finset.sum_equiv
      { toFun := fun p => (p.2.2, p.1, p.2.1)
        invFun := fun p => (p.2.1, p.2.2, p.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
      (fun ⟨_, _, _⟩ => by
        simp only [S1c, S1a, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk]
        tauto)
      (fun ⟨_, _, _⟩ _ => by dsimp only [term, Equiv.coe_fn_mk]; ring)
  have hS2_bd : ∑ p ∈ S2, term p ≤ 3 * ε ^ 2 := by
    have hnew_sum : ∑ u ∈ Finset.univ.filter (fun u : Fin (n + m) => isNew u = true), x' u = ε := by
      rw [← Finset.sum_bij (fun k _ => e (Sum.inr k))
        (fun k _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, isNew, Equiv.symm_apply_apply])
        (fun k1 _ k2 _ h => Sum.inr.inj (e.injective h))
        (fun u hm => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isNew] at hm
          cases hu : e.symm u with
          | inl _ => simp only [hu] at hm; cases hm
          | inr k => exact ⟨k, Finset.mem_univ k, by rw [← hu, e.apply_symm_apply]⟩)
        (fun _ _ => rfl)]
      calc ∑ k : Fin m, x' (e (Sum.inr k))
          = ∑ k : Fin m, ε * ν k := Finset.sum_congr rfl fun k _ => hx'_inr k
        _ = ε := by rw [← Finset.mul_sum, hν_sum, mul_one]
    have hterm_le_prob : ∀ p, term p ≤ x' p.1 * x' p.2.1 * x' p.2.2 := fun ⟨u, v, w⟩ => by
      dsimp only [term]
      have h1 : C' u v ≤ 1 := by linarith [hC'_pair u v, hC'_nonneg v u]
      have h2 : C' v w ≤ 1 := by linarith [hC'_pair v w, hC'_nonneg w v]
      have h3 : C' w u ≤ 1 := by linarith [hC'_pair w u, hC'_nonneg u w]
      have hp : C' u v * C' v w * C' w u ≤ 1 := by
        have h12 : C' u v * C' v w ≤ 1 := by
          calc C' u v * C' v w ≤ 1 * 1 := mul_le_mul h1 h2 (hC'_nonneg v w) (by norm_num)
            _ = 1 := one_mul 1
        calc C' u v * C' v w * C' w u ≤ 1 * 1 := mul_le_mul h12 h3 (hC'_nonneg w u) (by norm_num)
          _ = 1 := one_mul 1
      calc x' u * x' v * x' w * C' u v * C' v w * C' w u
          = (x' u * x' v * x' w) * (C' u v * C' v w * C' w u) := by ring
        _ ≤ x' u * x' v * x' w :=
            mul_le_of_le_one_right (mul_nonneg (mul_nonneg (hx'_nn u) (hx'_nn v)) (hx'_nn w)) hp
    refine sum_two_new_le isNew x' term S2 ε hx'_nn hx'_sum hnew_sum hterm_le_prob fun ⟨u, v, w⟩ hm => ?_
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    cases h1 : isNew u <;> cases h2 : isNew v <;> cases h3 : isNew w <;>
      simp [h1, h2, h3] at hm ⊢
  have hT_nn : 0 ≤ traceDensity C x := by
    rw [traceDensity_eq_sum]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg i) (h.x_nonneg j))
        (h.x_nonneg k)) (h.C_nonneg i j)) (h.C_nonneg j k)) (h.C_nonneg k i)
  rw [hT_eq, hcov, Finset.sum_union hdAll, Finset.sum_union hd01c, Finset.sum_union hd01b,
    Finset.sum_union hd01a, hS0, hcyc1b, hcyc1c]
  have hT_le_one : traceDensity C x ≤ 1 := by
    rw [traceDensity_eq_sum]
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * C i j * C j k * C k i
        ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
            have hwx : 0 ≤ x i * x j * x k :=
              mul_nonneg (mul_nonneg (h.x_nonneg i) (h.x_nonneg j)) (h.x_nonneg k)
            have hc1 : C i j ≤ 1 := by linarith [h.pair_le_one i j, h.C_nonneg j i]
            have hc2 : C j k ≤ 1 := by linarith [h.pair_le_one j k, h.C_nonneg k j]
            have hc3 : C k i ≤ 1 := by linarith [h.pair_le_one k i, h.C_nonneg i k]
            have h12 : C i j * C j k ≤ 1 := by
              calc C i j * C j k ≤ 1 * 1 := mul_le_mul hc1 hc2 (h.C_nonneg j k) (by norm_num)
                _ = 1 := one_mul 1
            have hp : C i j * C j k * C k i ≤ 1 := by
              calc C i j * C j k * C k i ≤ 1 * 1 := mul_le_mul h12 hc3 (h.C_nonneg k i) (by norm_num)
                _ = 1 := one_mul 1
            calc x i * x j * x k * C i j * C j k * C k i
                = (x i * x j * x k) * (C i j * C j k * C k i) := by ring
              _ ≤ x i * x j * x k := mul_le_of_le_one_right hwx hp
      _ = 1 := by
            calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k
                = ∑ i : Fin n, ∑ j : Fin n, x i * x j * (∑ k : Fin n, x k) :=
                    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                      (Finset.mul_sum _ _ _).symm
              _ = ∑ i : Fin n, x i * (∑ j : Fin n, x j) := by
                    simp_rw [h.x_sum, mul_one]
                    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, h.x_sum, mul_one]
              _ = 1 := by simp_rw [h.x_sum, mul_one]; exact h.x_sum
  have hbound1 : (1 - ε) ^ 3 * traceDensity C x +
      3 * ε * (1 - ε) ^ 2 * (c_bar + 2 * ε) + 3 * ε ^ 2 ≤
      traceDensity C x + 3 * ε * (c_bar - traceDensity C x) + 12 * ε ^ 2 := by
    have hdiff : traceDensity C x + 3 * ε * (c_bar - traceDensity C x) + 12 * ε ^ 2 -
        ((1 - ε) ^ 3 * traceDensity C x + 3 * ε * (1 - ε) ^ 2 * (c_bar + 2 * ε) + 3 * ε ^ 2) =
        ε ^ 2 * (3 * (1 - traceDensity C x) + ε * traceDensity C x +
          3 * (2 - ε) * c_bar + 6 * ε * (2 - ε)) := by
      ring
    have hinner : 0 ≤ 3 * (1 - traceDensity C x) + ε * traceDensity C x +
        3 * (2 - ε) * c_bar + 6 * ε * (2 - ε) := by
      have h1 : 0 ≤ 3 * (1 - traceDensity C x) := by linarith
      have h2 : 0 ≤ ε * traceDensity C x := mul_nonneg (le_of_lt hε_pos) hT_nn
      have h3 : 0 ≤ 3 * (2 - ε) * c_bar := mul_nonneg (by linarith) hc_nn
      have h4 : 0 ≤ 6 * ε * (2 - ε) := mul_nonneg (by linarith) (by linarith)
      linarith
    linarith [hdiff, mul_nonneg (sq_nonneg ε) hinner]
  linarith [hS1a_bd, hS2_bd, hbound1]

/-- **Theorem 24 (`T53 §5.2 (22)`): Uniform improvement by vertex-insertion mixture.** -/
theorem uniform_improvement_by_vertex_insertion {n m : ℕ} (hn : 0 < n)
    {f H : ℝ → ℝ} (hadm : AdmissibleTarget f H)
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (hdiag : ∀ i : Fin n, C i i = 1 / 2)
    (heq : RowEqualized C x a) (ha_lo : 1 / 3 < a) (ha_hi : a ≤ 1 / 2)
    (r s : Fin m → Fin n → ℝ) (ν : Fin m → ℝ)
    (hr_nn : ∀ k i, 0 ≤ r k i) (hs_nn : ∀ k i, 0 ≤ s k i)
    (hrs_le : ∀ k i, r k i + s k i ≤ 1)
    (hr_sum : ∀ k, ∑ i : Fin n, x i * r k i = a)
    (hν_nn : ∀ k, 0 ≤ ν k) (hν_sum : ∑ k : Fin m, ν k = 1)
    (hΔ_pos :
      let σ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        (fun i => ∑ k : Fin m, ν k * s k i)
      let c_bar := ∑ k : Fin m, ν k * insCost C x (r k) (s k)
      0 < H a * σ - c_bar - (a * H a - traceDensity C x)) :
    let σ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
      (fun i => ∑ k : Fin m, ν k * s k i)
    let c_bar := ∑ k : Fin m, ν k * insCost C x (r k) (s k)
    let Δ := H a * σ - c_bar - (a * H a - traceDensity C x)
    let ε := Δ / 10
    let e := finSumFinEquiv (m := n) (n := m)
    let x' : Fin (n + m) → ℝ := fun u =>
      match e.symm u with
      | Sum.inl i => (1 - ε) * x i
      | Sum.inr k => ε * ν k
    let C' : Matrix (Fin (n + m)) (Fin (n + m)) ℝ := Matrix.of fun u v =>
      match e.symm u, e.symm v with
      | Sum.inl i, Sum.inl j => C i j
      | Sum.inl i, Sum.inr k => (1 - 2 * ε) * s k i
      | Sum.inr k, Sum.inl i => (1 - 2 * ε) * r k i + 2 * ε
      | Sum.inr k, Sum.inr l => if k = l then (1 / 2 : ℝ) else 0
    let a' := a + ε * (σ - a) - 2 * ε ^ 2 * σ
    SoftKernel C' x' ∧
    (∀ u : Fin (n + m), C' u u = 1 / 2) ∧
    (∀ u : Fin (n + m), a' ≤ ∑ v : Fin (n + m), C' u v * x' v) ∧
    traceDensity C' x' ≤ traceDensity C x + 3 * ε * (c_bar - traceDensity C x) + 12 * ε ^ 2 ∧
    objD f C' x' a' ≤ objD f C x a - (3 / 10) * Δ ^ 2 := by
  intro σ c_bar Δ ε e x' C' a'
  have hH_nn : 0 ≤ H a := hadm.H_nonneg a (by linarith) ha_hi
  have hH_le : H a ≤ 1 / 2 := hadm.H_le_half a (by linarith) ha_hi
  have hT_le_one : traceDensity C x ≤ 1 := by
    rw [traceDensity_eq_sum]
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * C i j * C j k * C k i
        ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
            have hwx : 0 ≤ x i * x j * x k :=
              mul_nonneg (mul_nonneg (h.x_nonneg i) (h.x_nonneg j)) (h.x_nonneg k)
            have hc1 : C i j ≤ 1 := by linarith [h.pair_le_one i j, h.C_nonneg j i]
            have hc2 : C j k ≤ 1 := by linarith [h.pair_le_one j k, h.C_nonneg k j]
            have hc3 : C k i ≤ 1 := by linarith [h.pair_le_one k i, h.C_nonneg i k]
            have hp : C i j * C j k * C k i ≤ 1 := by
              have h12 : C i j * C j k ≤ 1 := by
                calc C i j * C j k ≤ 1 * 1 := mul_le_mul hc1 hc2 (h.C_nonneg j k) (by norm_num)
                  _ = 1 := one_mul 1
              calc C i j * C j k * C k i ≤ 1 * 1 :=
                  mul_le_mul h12 hc3 (h.C_nonneg k i) (by norm_num)
                _ = 1 := one_mul 1
            calc x i * x j * x k * C i j * C j k * C k i
                = (x i * x j * x k) * (C i j * C j k * C k i) := by ring
              _ ≤ x i * x j * x k := mul_le_of_le_one_right hwx hp
      _ = 1 := by
            calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k
                = ∑ i : Fin n, ∑ j : Fin n, x i * x j * (∑ k : Fin n, x k) :=
                    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                      (Finset.mul_sum _ _ _).symm
              _ = ∑ i : Fin n, x i * (∑ j : Fin n, x j) := by
                    simp_rw [h.x_sum, mul_one]
                    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, h.x_sum, mul_one]
              _ = 1 := by simp_rw [h.x_sum, mul_one]; exact h.x_sum
  have hσ_nn : 0 ≤ σ := Finset.le_inf' _ _ fun i _ =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hν_nn k) (hs_nn k i)
  have hσ_le_one : σ ≤ 1 := by
    have h1 := Finset.inf'_le (fun i => ∑ k : Fin m, ν k * s k i)
      (Finset.mem_univ ⟨0, hn⟩)
    have h2 : ∑ k : Fin m, ν k * s k ⟨0, hn⟩ ≤ 1 := by
      calc _ ≤ ∑ k : Fin m, ν k * 1 := Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (by linarith [hrs_le k ⟨0, hn⟩, hr_nn k ⟨0, hn⟩]) (hν_nn k)
        _ = 1 := by simp [hν_sum]
    linarith
  have hc_nn : 0 ≤ c_bar := Finset.sum_nonneg fun k _ =>
    mul_nonneg (hν_nn k) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg i) (hr_nn k i)) (h.C_nonneg i j))
        (h.x_nonneg j)) (hs_nn k j))
  have hΔ_le : Δ ≤ 3 / 2 := by
    dsimp [Δ]; nlinarith [hH_nn, hH_le, hσ_le_one, hc_nn, hT_le_one, ha_lo]
  have hε_pos : 0 < ε := by dsimp [ε]; linarith [hΔ_pos]
  have hε_le : ε ≤ 1 / 4 := by dsimp [ε]; linarith [hΔ_le]
  have h12ε : 0 ≤ 1 - 2 * ε := by linarith
  have h1ε : 0 ≤ 1 - ε := by linarith
  have hC'_nonneg : ∀ u v, 0 ≤ C' u v := fun u v => by
    dsimp [C']
    cases e.symm u with
    | inl i =>
      cases e.symm v with
      | inl j => exact h.C_nonneg i j
      | inr k => exact mul_nonneg h12ε (hs_nn k i)
    | inr k =>
      cases e.symm v with
      | inl i => exact add_nonneg (mul_nonneg h12ε (hr_nn k i)) (by linarith)
      | inr l => dsimp only; split_ifs <;> norm_num
  have hC'_pair : ∀ u v, C' u v + C' v u ≤ 1 := fun u v => by
    dsimp [C']
    cases e.symm u with
    | inl i =>
      cases e.symm v with
      | inl j => exact h.pair_le_one i j
      | inr k => nlinarith [hrs_le k i, h12ε]
    | inr k =>
      cases e.symm v with
      | inl i => nlinarith [hrs_le k i, h12ε]
      | inr l =>
        by_cases hkl : k = l
        · subst hkl; simp; norm_num
        · have hlk : l ≠ k := Ne.symm hkl
          simp [hkl, hlk]
  have hx'_nn : ∀ u, 0 ≤ x' u := fun u => by
    dsimp [x']; cases e.symm u with
    | inl i => exact mul_nonneg h1ε (h.x_nonneg i)
    | inr k => exact mul_nonneg (le_of_lt hε_pos) (hν_nn k)
  have hx'_sum : ∑ u : Fin (n + m), x' u = 1 := by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hL : (∑ i : Fin n, x' (e (Sum.inl i))) = 1 - ε := by
      calc _ = ∑ i : Fin n, (1 - ε) * x i := Finset.sum_congr rfl fun i _ => by simp [x']
        _ = 1 - ε := by rw [← Finset.mul_sum, h.x_sum, mul_one]
    have hR : (∑ k : Fin m, x' (e (Sum.inr k))) = ε := by
      calc _ = ∑ k : Fin m, ε * ν k := Finset.sum_congr rfl fun k _ => by simp [x']
        _ = ε := by rw [← Finset.mul_sum, hν_sum, mul_one]
    rw [hL, hR]; ring
  have hSK' : SoftKernel C' x' := ⟨hC'_nonneg, hC'_pair, hx'_nn, hx'_sum⟩
  have hdiag' : ∀ u, C' u u = 1 / 2 := fun u => by
    dsimp [C']; cases e.symm u with
    | inl i => exact hdiag i
    | inr k => simp
  have hrow' : ∀ u, a' ≤ ∑ v : Fin (n + m), C' u v * x' v := fun u => by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    cases hu : e.symm u with
    | inl i =>
      have hL : (∑ j : Fin n, C' u (e (Sum.inl j)) * x' (e (Sum.inl j))) = (1 - ε) * a := by
        calc _ = ∑ j : Fin n, (1 - ε) * (C i j * x j) :=
              Finset.sum_congr rfl fun j _ => by simp [C', x', hu]; ring
          _ = (1 - ε) * a := by rw [← Finset.mul_sum, heq i]
      have hR : (∑ k : Fin m, C' u (e (Sum.inr k)) * x' (e (Sum.inr k))) =
          ε * (1 - 2 * ε) * ∑ k : Fin m, ν k * s k i := by
        calc _ = ∑ k : Fin m, ε * (1 - 2 * ε) * (ν k * s k i) :=
              Finset.sum_congr rfl fun k _ => by simp [C', x', hu]; ring
          _ = _ := (Finset.mul_sum _ _ _).symm
      rw [hL, hR]
      have hσi : σ ≤ ∑ k : Fin m, ν k * s k i := Finset.inf'_le _ (Finset.mem_univ i)
      dsimp [a']; nlinarith [mul_le_mul_of_nonneg_left hσi (mul_nonneg (le_of_lt hε_pos) h12ε)]
    | inr k =>
      have hL : (∑ i : Fin n, C' u (e (Sum.inl i)) * x' (e (Sum.inl i))) =
          (1 - ε) * (a + 2 * ε * (1 - a)) := by
        calc _ = ∑ i : Fin n, (1 - ε) * ((1 - 2 * ε) * (x i * r k i) + 2 * ε * x i) :=
              Finset.sum_congr rfl fun i _ => by simp [C', x', hu]; ring
          _ = (1 - ε) * ((1 - 2 * ε) * a + 2 * ε * 1) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
                ← Finset.mul_sum, hr_sum k, h.x_sum]
          _ = (1 - ε) * (a + 2 * ε * (1 - a)) := by ring
      have hR : 0 ≤ ∑ l : Fin m, C' u (e (Sum.inr l)) * x' (e (Sum.inr l)) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (hC'_nonneg _ _) (hx'_nn _)
      rw [hL]; dsimp [a']
      have h1 : a + ε * (σ - a) - 2 * ε ^ 2 * σ ≤ a + ε * (1 - a) - 2 * ε ^ 2 := by
        have hdiff : (a + ε * (1 - a) - 2 * ε ^ 2) - (a + ε * (σ - a) - 2 * ε ^ 2 * σ) =
            ε * (1 - 2 * ε) * (1 - σ) := by ring
        have hnn : 0 ≤ ε * (1 - 2 * ε) * (1 - σ) :=
          mul_nonneg (mul_nonneg (le_of_lt hε_pos) h12ε) (by linarith)
        linarith
      have h2 : a + ε * (1 - a) - 2 * ε ^ 2 ≤ (1 - ε) * (a + 2 * ε * (1 - a)) := by
        have : (1 - ε) * (a + 2 * ε * (1 - a)) - (a + ε * (1 - a) - 2 * ε ^ 2) =
            ε * (1 - 2 * a) + 2 * ε ^ 2 * a := by ring
        nlinarith [hε_pos, ha_lo, ha_hi]
      linarith
  have hT_bd : traceDensity C' x' ≤
      traceDensity C x + 3 * ε * (c_bar - traceDensity C x) + 12 * ε ^ 2 :=
    insertion_trace_bound h r s ν hr_nn hs_nn hrs_le hν_nn hν_sum ε hε_pos
      (by dsimp [ε]; linarith [hΔ_le])
      x' C' hx'_nn hx'_sum hC'_nonneg hC'_pair
      (fun i => by dsimp only [x']; rw [Equiv.symm_apply_apply])
      (fun k => by dsimp only [x']; rw [Equiv.symm_apply_apply])
      (fun i j => by dsimp only [C', Matrix.of_apply]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])
      (fun i k => by dsimp only [C', Matrix.of_apply]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])
      (fun k i => by dsimp only [C', Matrix.of_apply]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])
  have hobj : objD f C' x' a' ≤ objD f C x a - (3 / 10) * Δ ^ 2 := by
    have hsup := hadm.support a a' (by linarith) ha_hi
    have hstep1 : 2 * traceDensity C' x' - f a' ≤
        2 * traceDensity C x - f a - 6 * ε * Δ + 30 * ε ^ 2 := by
      have hdiff_a : a' - a = ε * (σ - a) - 2 * ε ^ 2 * σ := by dsimp [a']; ring
      have h6H : 6 * H a * (2 * ε ^ 2 * σ) ≤ 6 * ε ^ 2 := by
        have hHσ : H a * σ ≤ 1 / 2 := by nlinarith [hH_nn, hH_le, hσ_nn, hσ_le_one]
        nlinarith [hHσ, sq_nonneg ε]
      dsimp [Δ] at *
      linarith [hT_bd, hsup, hdiff_a, h6H]
    have hopt : -6 * ε * Δ + 30 * ε ^ 2 = -(3 / 10) * Δ ^ 2 := by dsimp [ε]; ring
    unfold objD; linarith [hstep1, hopt]
  exact ⟨hSK', hdiag', hrow', hT_bd, hobj⟩

/-- **Theorem 25 (`T53 §5.2`): Mean weight-stationarity error controlled by `2 Δ`.** -/
theorem weight_stationarity_mean_control {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a H Δ : ℝ)
    (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1)
    (heq : RowEqualized C x a)
    (w : Fin n → ℝ) (hw_sum : ∑ i : Fin n, w i = H)
    (hcopy : ∀ j : Fin n,
      (∑ i : Fin n, C i j * w i) - insCost C x (fun i => C j i) (fun i => C i j) -
        (a * H - traceDensity C x) ≤ Δ) :
    let b : Fin n → ℝ := fun j =>
      (∑ i : Fin n, C i j * w i) - insCost C x (fun i => C j i) (fun i => C i j) -
        (a * H - traceDensity C x)
    (∀ j : Fin n, b j ≤ Δ) ∧
    (∑ j : Fin n, x j * b j = 0) ∧
    (∑ j : Fin n, x j * |b j| ≤ 2 * Δ) := by
  intro b
  have h1 : ∀ j, b j ≤ Δ := hcopy
  have h2 : ∑ j : Fin n, x j * b j = 0 := by
    have hCw : ∑ j : Fin n, x j * (∑ i : Fin n, C i j * w i) = a * H := by
      calc _ = ∑ i : Fin n, w i * (∑ j : Fin n, C i j * x j) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin n, w i * a := Finset.sum_congr rfl fun i _ => by rw [heq i]
        _ = a * H := by rw [← Finset.sum_mul, hw_sum]; ring
    have ht : ∑ j : Fin n, x j * insCost C x (fun i => C j i) (fun i => C i j) =
        traceDensity C x := by
      rw [traceDensity_eq_sum]
      exact Finset.sum_congr rfl fun j _ => by
        dsimp [insCost]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    dsimp [b]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hCw, ht, ← Finset.sum_mul, hx_sum, one_mul]
    ring
  have h3 : ∑ j : Fin n, x j * |b j| ≤ 2 * Δ := by
    have hpos_sum : ∑ j : Fin n, x j * |b j| = 2 * ∑ j : Fin n, x j * max 0 (b j) := by
      have hpt : ∀ j : Fin n, x j * |b j| = 2 * (x j * max 0 (b j)) - x j * b j := fun j => by
        by_cases hbj : 0 ≤ b j
        · rw [abs_of_nonneg hbj, max_eq_right hbj]; ring
        · push Not at hbj; rw [abs_of_neg hbj, max_eq_left (le_of_lt hbj)]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, sub_zero]
    have hΔ_nn : 0 ≤ Δ := by
      have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (h1 j) (hx_nn j)
      rw [h2, ← Finset.sum_mul, hx_sum, one_mul] at this; exact this
    rw [hpos_sum]
    have hle : ∑ j : Fin n, x j * max 0 (b j) ≤ Δ := by
      calc _ ≤ ∑ j : Fin n, x j * Δ :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (max_le hΔ_nn (h1 j)) (hx_nn j)
        _ = Δ := by rw [← Finset.sum_mul, hx_sum, one_mul]
    linarith
  exact ⟨h1, h2, h3⟩

end DATG.Batch10.GapTripleInsertion
