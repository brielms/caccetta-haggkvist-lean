import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # Direct Capstone §5.6 (Linear Algebra Engine): Orthonormal Basis, Ellipsoid Spectrum, & Complex Schur

Self-contained pure linear-algebra engine (zero CH-specific dependencies):
symmetric orthonormal-basis / ellipsoid harmonic-spectrum bounds (`EllipsoidSpectral`),
complex Schur triangularization (`ComplexSchur`), and Schur's inequality on `B⁻¹`
driving the pure spectral refutations.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

/-! ### Part 26: Track B — Universal Sign-Change PSD, Generalized Vector-Deletion, Ellipsoid Harmonic-Spectrum Obstruction, All-`K` Deletion, and All-`q` Subset-Boundary Bounds -/

namespace EllipsoidSpectral

open scoped BigOperators Matrix

lemma basis_inner_eq_dot {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.IsHermitian)
    (k j : Fin m) :
    ∑ v : Fin m, (hM.eigenvectorBasis k).ofLp v * (hM.eigenvectorBasis j).ofLp v =
      if k = j then 1 else 0 := by
  have horth := hM.eigenvectorBasis.orthonormal
  have h1 : @inner ℝ _ _ (hM.eigenvectorBasis k) (hM.eigenvectorBasis j) =
      if k = j then 1 else 0 := by
    rw [orthonormal_iff_ite.mp horth k j]
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
  simpa [dotProduct, mul_comm] using h1

private lemma basis_completeness {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.IsHermitian)
    (x : Fin m → ℝ) (v : Fin m) :
    ∑ k : Fin m, (∑ u : Fin m, x u * (hM.eigenvectorBasis k).ofLp u) *
        (hM.eigenvectorBasis k).ofLp v = x v := by
  let xe : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
  have hrepr := hM.eigenvectorBasis.sum_repr xe
  have hv := congrArg (fun z : EuclideanSpace ℝ (Fin m) => z.ofLp v) hrepr
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hv
  have hcoeff : ∀ k : Fin m, (hM.eigenvectorBasis.repr xe) k =
      ∑ u : Fin m, x u * (hM.eigenvectorBasis k).ofLp u := fun k => by
    rw [hM.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, xe]
  simp_rw [hcoeff] at hv
  exact hv

lemma basis_parseval {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.IsHermitian)
    (x y : Fin m → ℝ) :
    ∑ k : Fin m, (∑ u : Fin m, x u * (hM.eigenvectorBasis k).ofLp u) *
        (∑ v : Fin m, y v * (hM.eigenvectorBasis k).ofLp v) =
      ∑ u : Fin m, x u * y u := by
  have h1 : ∑ k : Fin m, (∑ u : Fin m, x u * (hM.eigenvectorBasis k).ofLp u) *
      (∑ v : Fin m, y v * (hM.eigenvectorBasis k).ofLp v) =
      ∑ v : Fin m, y v * ∑ k : Fin m,
        (∑ u : Fin m, x u * (hM.eigenvectorBasis k).ofLp u) * (hM.eigenvectorBasis k).ofLp v := by
    calc ∑ k : Fin m, (∑ u : Fin m, x u * (hM.eigenvectorBasis k).ofLp u) *
          (∑ v : Fin m, y v * (hM.eigenvectorBasis k).ofLp v)
        = ∑ k : Fin m, ∑ v : Fin m, y v *
            ((∑ u : Fin m, x u * (hM.eigenvectorBasis k).ofLp u) * (hM.eigenvectorBasis k).ofLp v) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ v : Fin m, ∑ k : Fin m, y v *
            ((∑ u : Fin m, x u * (hM.eigenvectorBasis k).ofLp u) * (hM.eigenvectorBasis k).ofLp v) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
  rw [h1]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [basis_completeness M hM x v, mul_comm]

lemma basis_quad_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.IsHermitian)
    (x : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, x i * M i j * x j =
      ∑ k : Fin m, hM.eigenvalues k * (∑ u : Fin m, x u * (hM.eigenvectorBasis k).ofLp u) ^ 2 := by
  let a : Fin m → ℝ := fun k => ∑ u : Fin m, x u * (hM.eigenvectorBasis k).ofLp u
  have hx : ∀ v, x v = ∑ k : Fin m, a k * (hM.eigenvectorBasis k).ofLp v :=
    fun v => (basis_completeness M hM x v).symm
  have hMx : ∀ i : Fin m, ∑ j : Fin m, M i j * x j =
      ∑ k : Fin m, (a k * hM.eigenvalues k) * (hM.eigenvectorBasis k).ofLp i := by
    intro i
    calc ∑ j : Fin m, M i j * x j
        = ∑ j : Fin m, M i j * ∑ k : Fin m, a k * (hM.eigenvectorBasis k).ofLp j :=
          Finset.sum_congr rfl fun j _ => by rw [hx j]
      _ = ∑ j : Fin m, ∑ k : Fin m, a k * (M i j * (hM.eigenvectorBasis k).ofLp j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin m, a k * ∑ j : Fin m, M i j * (hM.eigenvectorBasis k).ofLp j := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ k : Fin m, (a k * hM.eigenvalues k) * (hM.eigenvectorBasis k).ofLp i := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have heig := congrFun (hM.mulVec_eigenvectorBasis k) i
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
          rw [heig]; ring
  calc ∑ i : Fin m, ∑ j : Fin m, x i * M i j * x j
      = ∑ i : Fin m, x i * ∑ j : Fin m, M i j * x j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : Fin m, x i * ∑ k : Fin m, (a k * hM.eigenvalues k) * (hM.eigenvectorBasis k).ofLp i :=
        Finset.sum_congr rfl fun i _ => by rw [hMx i]
    _ = ∑ k : Fin m, (a k * hM.eigenvalues k) * ∑ i : Fin m, x i * (hM.eigenvectorBasis k).ofLp i := by
        calc ∑ i : Fin m, x i * ∑ k : Fin m, (a k * hM.eigenvalues k) * (hM.eigenvectorBasis k).ofLp i
            = ∑ i : Fin m, ∑ k : Fin m, (a k * hM.eigenvalues k) * (x i * (hM.eigenvectorBasis k).ofLp i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ k : Fin m, ∑ i : Fin m, (a k * hM.eigenvalues k) * (x i * (hM.eigenvectorBasis k).ofLp i) :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ k : Fin m, hM.eigenvalues k * (a k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => by dsimp only [a]; ring

lemma one_sub_sum_sq_pos {m : ℕ} (hm : 2 ≤ m) (w : Fin m → ℝ)
    (hw_pos : ∀ u, 0 < w u) (hw_sum : ∑ u, w u = 1) :
    0 < 1 - ∑ i : Fin m, (w i) ^ 2 := by
  have hsq : (∑ i : Fin m, w i) ^ 2 = (∑ i : Fin m, (w i) ^ 2) +
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, w i * w j := by
    rw [sq, Finset.sum_mul]
    have h1 : ∀ i, w i * ∑ j, w j = (w i) ^ 2 + ∑ j ∈ Finset.univ.erase i, w i * w j := fun i => by
      rw [Finset.mul_sum]
      have hsp := Finset.add_sum_erase Finset.univ (fun j : Fin m => w i * w j) (Finset.mem_univ i)
      linarith [sq (w i)]
    simp_rw [h1, Finset.sum_add_distrib]
  have h0 : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  have h1 : (⟨1, by omega⟩ : Fin m) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m) :=
    Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
  have hle1 : w ⟨0, by omega⟩ * w ⟨1, by omega⟩ ≤
      ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), w ⟨0, by omega⟩ * w j :=
    Finset.single_le_sum (f := fun j : Fin m => w ⟨0, by omega⟩ * w j)
      (fun j _ => mul_nonneg (hw_pos _).le (hw_pos _).le) h1
  have hle2 : (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), w ⟨0, by omega⟩ * w j) ≤
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, w i * w j :=
    Finset.single_le_sum (f := fun i : Fin m => ∑ j ∈ Finset.univ.erase i, w i * w j)
      (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hw_pos _).le (hw_pos _).le) h0
  rw [hw_sum, one_pow] at hsq
  linarith [mul_pos (hw_pos ⟨0, by omega⟩) (hw_pos ⟨1, by omega⟩)]

/-- **Theorem C2 (Exact Ellipsoid-in-Simplex Harmonic-Spectrum & Trace Obstruction):**
    For any real symmetric PSD matrix `M` on `Fin m` (`m ≥ 2`) with simple nullspace `span {w}`
    (`w > 0`, `∑ w = 1`), and any `c > 0`, `γ > 0` such that every `(m - 1) × (m - 1)` principal
    submatrix of `c M + γ (I - J)` is PSD:
    there exists a unique zero-eigenvalue index `k₀` (all `k ≠ k₀` have `hM.eigenvalues k > 0`),
    and `∑_{k ≠ k₀} 1 / (c * μ_k + γ) ≤ ‖w‖² / (γ * (1 - ‖w‖²))`. -/
theorem ellipsoid_harmonic_spectrum_bound {m : ℕ} (hm : 2 ≤ m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.IsHermitian)
    (hM_psd : ∀ x : Fin m → ℝ, 0 ≤ ∑ i, ∑ j, x i * M i j * x j)
    (w : Fin m → ℝ) (hw_pos : ∀ u, 0 < w u) (hw_sum : ∑ u, w u = 1)
    (hker : ∀ x : Fin m → ℝ, (∑ i, ∑ j, x i * M i j * x j = 0) ↔ ∃ a : ℝ, ∀ u, x u = a * w u)
    {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ c * (∑ i, ∑ j, y i * M i j * y j) + γ * ((∑ u, (y u) ^ 2) - (∑ u, y u) ^ 2)) :
    ∃ k₀ : Fin m, hM.eigenvalues k₀ = 0 ∧ (∀ k, k ≠ k₀ → 0 < hM.eigenvalues k) ∧
      (∑ k ∈ Finset.univ.erase k₀, 1 / (c * hM.eigenvalues k + γ)) ≤
        (∑ u, (w u) ^ 2) / (γ * (1 - ∑ u, (w u) ^ 2)) := by
  let u : Fin m → Fin m → ℝ := fun k v => (hM.eigenvectorBasis k).ofLp v
  have horth : ∀ k j : Fin m, ∑ v : Fin m, u k v * u j v = if k = j then 1 else 0 :=
    fun k j => basis_inner_eq_dot M hM k j
  have heig_nn : ∀ k : Fin m, 0 ≤ hM.eigenvalues k := fun k => by
    have hq := hM_psd (u k)
    rw [basis_quad_eq M hM (u k)] at hq
    have hsimp : ∑ j : Fin m, hM.eigenvalues j * (∑ v, u k v * u j v) ^ 2 = hM.eigenvalues k := by
      rw [Finset.sum_eq_single k]
      · rw [horth k k]; simp
      · intro j _ hjk; rw [horth k j]; simp [hjk.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    linarith
  have hw2_pos : 0 < ∑ i : Fin m, (w i) ^ 2 := by
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    exact Finset.sum_pos (fun i _ => sq_pos_of_pos (hw_pos i)) Finset.univ_nonempty
  have h1mw2_pos : 0 < 1 - ∑ i : Fin m, (w i) ^ 2 := one_sub_sum_sq_pos hm w hw_pos hw_sum
  have hex_k0 : ∃ k₀ : Fin m, hM.eigenvalues k₀ = 0 := by
    by_contra hall; push Not at hall
    have hw_quad : ∑ i, ∑ j, w i * M i j * w j = 0 := (hker w).mpr ⟨1, fun v => by ring⟩
    rw [basis_quad_eq M hM w] at hw_quad
    have hzero_coeff : ∀ k : Fin m, ∑ v, w v * u k v = 0 := fun k => by
      have hterm0 : hM.eigenvalues k * (∑ v, w v * u k v) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (heig_nn j) (sq_nonneg _))).mp
          hw_quad k (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left (hall k))
    have hparse := basis_parseval M hM w w
    have h0 : ∑ k : Fin m, (∑ v, w v * u k v) * (∑ v, w v * u k v) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hzero_coeff k, mul_zero]
    have hw2_eq : ∑ v, w v * w v = ∑ v, (w v) ^ 2 := Finset.sum_congr rfl fun v _ => by ring
    linarith
  obtain ⟨k₀, hk₀⟩ := hex_k0
  have huk0_span : ∃ a : ℝ, ∀ v, u k₀ v = a * w v := by
    apply (hker (u k₀)).mp
    rw [basis_quad_eq M hM (u k₀)]
    rw [Finset.sum_eq_single k₀]
    · rw [hk₀, zero_mul]
    · intro j _ hjk; rw [horth k₀ j]; simp [hjk.symm]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  obtain ⟨a₀, ha₀⟩ := huk0_span
  have ha0_sq : a₀ ^ 2 * ∑ v, (w v) ^ 2 = 1 := by
    have h1 := horth k₀ k₀
    simp only [↓reduceIte] at h1
    have h2 : ∑ v, u k₀ v * u k₀ v = a₀ ^ 2 * ∑ v, (w v) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by rw [ha₀ v]; ring
    linarith
  have hk_pos : ∀ k : Fin m, k ≠ k₀ → 0 < hM.eigenvalues k := by
    intro k hkk0
    refine lt_of_le_of_ne (heig_nn k) (fun heq => ?_)
    have huk_span : ∃ a : ℝ, ∀ v, u k v = a * w v := by
      apply (hker (u k)).mp
      rw [basis_quad_eq M hM (u k)]
      rw [Finset.sum_eq_single k]
      · rw [heq.symm, zero_mul]
      · intro j _ hjk; rw [horth k j]; simp [hjk.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    obtain ⟨ak, hak⟩ := huk_span
    have hak_sq : ak ^ 2 * ∑ v, (w v) ^ 2 = 1 := by
      have h1 := horth k k; simp only [↓reduceIte] at h1
      have h2 : ∑ v, u k v * u k v = ak ^ 2 * ∑ v, (w v) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by rw [hak v]; ring
      linarith
    have horth0 := horth k k₀
    simp only [hkk0, ↓reduceIte] at horth0
    have hprod : ∑ v, u k v * u k₀ v = (ak * a₀) * ∑ v, (w v) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by rw [hak v, ha₀ v]; ring
    have hmul0 : ak * a₀ = 0 := by nlinarith
    rcases mul_eq_zero.mp hmul0 with h1 | h2
    · rw [h1] at hak_sq; norm_num at hak_sq
    · rw [h2] at ha0_sq; norm_num at ha0_sq
  let lam : Fin m → ℝ := fun k => c * hM.eigenvalues k + γ
  have hlam_pos : ∀ k : Fin m, 0 < lam k := fun k => by
    dsimp [lam]; linarith [mul_nonneg hc.le (heig_nn k)]
  let ck : Fin m → ℝ := fun k => ∑ v : Fin m, u k v
  have hck0_sq : (ck k₀) ^ 2 = 1 / ∑ v, (w v) ^ 2 := by
    have hck0 : ck k₀ = a₀ := by
      dsimp [ck]; simp_rw [ha₀, ← Finset.mul_sum, hw_sum, mul_one]
    rw [hck0, eq_div_iff hw2_pos.ne']; exact ha0_sq
  let p : Fin m → ℝ := fun v => ∑ k : Fin m, (ck k / lam k) * u k v
  let s : ℝ := ∑ k : Fin m, (ck k) ^ 2 / lam k
  have hs_pos : 0 < s := by
    have hterm_pos : 0 < (ck k₀) ^ 2 / lam k₀ := by
      rw [hck0_sq]; exact div_pos (one_div_pos.mpr hw2_pos) (hlam_pos k₀)
    have hle : (ck k₀) ^ 2 / lam k₀ ≤ s :=
      Finset.single_le_sum (fun k _ => div_nonneg (sq_nonneg _) (hlam_pos k).le) (Finset.mem_univ k₀)
    linarith
  let qv : Fin m → ℝ := fun v => ∑ k : Fin m, (u k v) ^ 2 / lam k
  have hcoord : ∀ (α : Fin m → ℝ) (k : Fin m),
      ∑ v : Fin m, (∑ j : Fin m, α j * u j v) * u k v = α k := fun α k => by
    calc ∑ v : Fin m, (∑ j : Fin m, α j * u j v) * u k v
        = ∑ v : Fin m, ∑ j : Fin m, α j * (u j v * u k v) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin m, α j * ∑ v : Fin m, u j v * u k v := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = α k := by
          rw [Finset.sum_eq_single k]
          · rw [horth k k]; simp
          · intro j _ hjk; rw [horth j k]; simp [hjk]
          · intro h; exact absurd (Finset.mem_univ k) h
  have hPquad : ∀ (α : Fin m → ℝ),
      let y : Fin m → ℝ := fun v => ∑ j : Fin m, α j * u j v
      c * (∑ i, ∑ j, y i * M i j * y j) + γ * ∑ v, (y v) ^ 2 = ∑ k : Fin m, lam k * (α k) ^ 2 := by
    intro α y
    rw [basis_quad_eq M hM y]
    have hsq : ∑ v, (y v) ^ 2 = ∑ k : Fin m, (α k) ^ 2 := by
      have h1 := basis_parseval M hM y y
      have h2 : ∑ v, y v * y v = ∑ v, (y v) ^ 2 := Finset.sum_congr rfl fun v _ => by ring
      rw [h2] at h1; rw [← h1]
      refine Finset.sum_congr rfl fun k _ => by rw [hcoord α k]; ring
    have hM1 : ∑ k : Fin m, hM.eigenvalues k * (∑ v, y v * u k v) ^ 2 =
        ∑ k : Fin m, hM.eigenvalues k * (α k) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by rw [hcoord α k]
    rw [hM1, hsq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by dsimp [lam]; ring
  have hsum_y : ∀ (α : Fin m → ℝ),
      ∑ v : Fin m, (∑ j : Fin m, α j * u j v) = ∑ k : Fin m, α k * ck k := fun α => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => by dsimp [ck]; rw [← Finset.mul_sum]
  have hper_v : ∀ v : Fin m, (γ * s - 1) * qv v ≤ γ * (p v) ^ 2 := by
    intro v
    set dv : ℝ := qv v - (p v) ^ 2 / s
    have hdv_eq : dv = ∑ k : Fin m, lam k * (u k v / lam k - (p v / s) * (ck k / lam k)) ^ 2 := by
      have hexp : ∀ k : Fin m, lam k * (u k v / lam k - (p v / s) * (ck k / lam k)) ^ 2 =
          (u k v) ^ 2 / lam k - (2 * (p v / s)) * ((ck k / lam k) * u k v) +
          (p v / s) ^ 2 * ((ck k) ^ 2 / lam k) := fun k => by
        have hl := (hlam_pos k).ne'; field_simp [hl]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsne : s ≠ 0 := hs_pos.ne'
      change dv = qv v - 2 * (p v / s) * p v + (p v / s) ^ 2 * s
      dsimp only [dv]; field_simp [hsne]; ring
    have hdv_nn : 0 ≤ dv := by
      rw [hdv_eq]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hlam_pos k).le (sq_nonneg _)
    by_cases hdv0 : dv = 0
    · have hp2 : (p v) ^ 2 = s * qv v := by
        dsimp only [dv] at hdv0
        have hsne : s ≠ 0 := hs_pos.ne'
        have : (p v) ^ 2 / s = qv v := by linarith
        rw [div_eq_iff hsne] at this; linarith
      have hqv_nn : 0 ≤ qv v := Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hlam_pos k).le
      rw [hp2]; nlinarith
    · have hdv_pos : 0 < dv := lt_of_le_of_ne hdv_nn (Ne.symm hdv0)
      let α : Fin m → ℝ := fun k =>
        (ck k / lam k) / s - (p v / (s * dv)) * (u k v / lam k - (p v / s) * (ck k / lam k))
      let y : Fin m → ℝ := fun x => ∑ k : Fin m, α k * u k x
      have hyv : y v = 0 := by
        have h1 : y v = p v / s - (p v / (s * dv)) * (qv v - (p v / s) * p v) := by
          dsimp only [y, α]
          have ht : ∀ k, ((ck k / lam k) / s - (p v / (s * dv)) * (u k v / lam k - (p v / s) * (ck k / lam k))) * u k v =
              (1 / s) * ((ck k / lam k) * u k v) - (p v / (s * dv)) * ((u k v) ^ 2 / lam k) +
              ((p v / (s * dv)) * (p v / s)) * ((ck k / lam k) * u k v) := fun k => by ring
          simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          change (1 / s) * p v - (p v / (s * dv)) * qv v + (p v / (s * dv) * (p v / s)) * p v = _
          ring
        rw [h1]
        have hsne : s ≠ 0 := hs_pos.ne'
        have hdvne : dv ≠ 0 := hdv_pos.ne'
        have hsub : qv v - p v / s * p v = dv := by dsimp only [dv]; ring
        rw [hsub]; field_simp [hsne, hdvne]; ring
      have hy_sum : ∑ x : Fin m, y x = 1 := by
        rw [hsum_y α]
        have ht : ∀ k, α k * ck k =
            (1 / s) * ((ck k) ^ 2 / lam k) - (p v / (s * dv)) * ((ck k / lam k) * u k v) +
            ((p v / (s * dv)) * (p v / s)) * ((ck k) ^ 2 / lam k) := fun k => by dsimp [α]; ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        change (1 / s) * s - (p v / (s * dv)) * p v + (p v / (s * dv) * (p v / s)) * s = 1
        have hsne : s ≠ 0 := hs_pos.ne'
        have hdvne : dv ≠ 0 := hdv_pos.ne'
        field_simp [hsne, hdvne]; ring
      have hpsd := hsub_psd v y hyv
      have hPq := hPquad α
      dsimp only at hPq
      have hPq_val : ∑ k : Fin m, lam k * (α k) ^ 2 = 1 / s + (p v) ^ 2 / (s ^ 2 * dv) := by
        have ht : ∀ k, lam k * (α k) ^ 2 =
            (1 / s ^ 2) * ((ck k) ^ 2 / lam k) -
            (2 * p v / (s ^ 2 * dv)) * ((ck k / lam k) * u k v) +
            (2 * (p v) ^ 2 / (s ^ 3 * dv)) * ((ck k) ^ 2 / lam k) +
            (p v / (s * dv)) ^ 2 * (lam k * (u k v / lam k - (p v / s) * (ck k / lam k)) ^ 2) := fun k => by
          dsimp [α]; have hl := (hlam_pos k).ne'; have hsne := hs_pos.ne'; have hdvne := hdv_pos.ne'
          field_simp [hl, hsne, hdvne]; ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [← hdv_eq]
        change (1 / s ^ 2) * s - (2 * p v / (s ^ 2 * dv)) * p v + (2 * (p v) ^ 2 / (s ^ 3 * dv)) * s +
          (p v / (s * dv)) ^ 2 * dv = _
        have hsne : s ≠ 0 := hs_pos.ne'
        have hdvne : dv ≠ 0 := hdv_pos.ne'
        field_simp [hsne, hdvne]; ring
      have hge_gamma : γ ≤ 1 / s + (p v) ^ 2 / (s ^ 2 * dv) := by
        rw [hy_sum, one_pow] at hpsd; linarith
      have hs2dv_pos : 0 < s ^ 2 * dv := mul_pos (sq_pos_of_pos hs_pos) hdv_pos
      have hmul : γ * (s ^ 2 * dv) ≤ s * dv + (p v) ^ 2 := by
        have h1 : γ * (s ^ 2 * dv) ≤ (1 / s + (p v) ^ 2 / (s ^ 2 * dv)) * (s ^ 2 * dv) :=
          mul_le_mul_of_nonneg_right hge_gamma hs2dv_pos.le
        have h2 : (1 / s + (p v) ^ 2 / (s ^ 2 * dv)) * (s ^ 2 * dv) = s * dv + (p v) ^ 2 := by
          have hsne : s ≠ 0 := hs_pos.ne'; have hdvne : dv ≠ 0 := hdv_pos.ne'
          field_simp [hsne, hdvne]
        linarith
      have hsdv : s * dv = s * qv v - (p v) ^ 2 := by
        dsimp only [dv]; have hsne : s ≠ 0 := hs_pos.ne'; field_simp [hsne]
      have hmul' : γ * s * (s * qv v - (p v) ^ 2) ≤ s * qv v := by
        have hsq : γ * (s ^ 2 * dv) = γ * s * (s * dv) := by ring
        rw [hsq, hsdv] at hmul; linarith
      have hs_fac : s * ((γ * s - 1) * qv v - γ * (p v) ^ 2) ≤ 0 := by linarith
      nlinarith [hs_pos]
  have hsum_ineq := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hper_v v
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_ineq
  have hsum_qv : ∑ v : Fin m, qv v = ∑ k : Fin m, 1 / lam k := by
    dsimp only [qv]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_div]
    have h1 := horth k k; simp only [↓reduceIte] at h1
    have h2 : ∑ v, (u k v) ^ 2 = ∑ v, u k v * u k v := Finset.sum_congr rfl fun v _ => by ring
    rw [h2, h1]
  have hsum_p2 : ∑ v : Fin m, (p v) ^ 2 = ∑ k : Fin m, (ck k) ^ 2 / (lam k) ^ 2 := by
    have h1 := basis_parseval M hM p p
    have h2 : ∑ v, p v * p v = ∑ v, (p v) ^ 2 := Finset.sum_congr rfl fun v _ => by ring
    rw [h2] at h1; rw [← h1]
    refine Finset.sum_congr rfl fun k _ => by
      have hc1 : ∑ v, p v * u k v = ck k / lam k := hcoord (fun j => ck j / lam j) k
      rw [hc1]; ring
  rw [hsum_qv, hsum_p2] at hsum_ineq
  set E : Finset (Fin m) := Finset.univ.erase k₀
  set H : ℝ := ∑ k ∈ E, 1 / lam k
  set C1 : ℝ := ∑ k ∈ E, (ck k) ^ 2 / lam k
  set C2 : ℝ := ∑ k ∈ E, (ck k) ^ 2 / (lam k) ^ 2
  set W2 : ℝ := ∑ v : Fin m, (w v) ^ 2
  have hlam0 : lam k₀ = γ := by dsimp [lam]; rw [hk₀]; ring
  have hs_split : s = 1 / (γ * W2) + C1 := by
    dsimp only [s, C1, E]
    have hsp := Finset.add_sum_erase Finset.univ (fun k => (ck k) ^ 2 / lam k) (Finset.mem_univ k₀)
    rw [← hsp, hlam0, hck0_sq]
    change (1 / W2) / γ + _ = 1 / (γ * W2) + _
    rw [div_div, mul_comm W2 γ]
  have htr_split : ∑ k : Fin m, 1 / lam k = 1 / γ + H := by
    dsimp only [H, E]
    have hsp := Finset.add_sum_erase Finset.univ (fun k => 1 / lam k) (Finset.mem_univ k₀)
    rw [← hsp, hlam0]
  have hp2_split : ∑ k : Fin m, (ck k) ^ 2 / (lam k) ^ 2 = 1 / (γ ^ 2 * W2) + C2 := by
    dsimp only [C2, E]
    have hsp := Finset.add_sum_erase Finset.univ (fun k => (ck k) ^ 2 / (lam k) ^ 2) (Finset.mem_univ k₀)
    rw [← hsp, hlam0, hck0_sq]
    change (1 / W2) / γ ^ 2 + _ = 1 / (γ ^ 2 * W2) + _
    rw [div_div, mul_comm W2 (γ ^ 2)]
  have hγC2_le_C1 : γ * C2 ≤ C1 := by
    dsimp only [C1, C2]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hlam_ge : γ ≤ lam k := by dsimp [lam]; linarith [mul_nonneg hc.le (heig_nn k)]
    have h1 : γ * ((ck k) ^ 2 / (lam k) ^ 2) = (γ / lam k) * ((ck k) ^ 2 / lam k) := by
      have hl := (hlam_pos k).ne'; field_simp [hl]
    rw [h1]
    have hratio : γ / lam k ≤ 1 := (div_le_one (hlam_pos k)).mpr hlam_ge
    have hterm_nn : 0 ≤ (ck k) ^ 2 / lam k := div_nonneg (sq_nonneg _) (hlam_pos k).le
    nlinarith
  have hC1_nn : 0 ≤ C1 := Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hlam_pos k).le
  have hH_nn : 0 ≤ H := Finset.sum_nonneg fun k _ => div_nonneg zero_le_one (hlam_pos k).le
  rw [htr_split, hp2_split] at hsum_ineq
  have hγs_sub : γ * s - 1 = (1 / W2 - 1) + γ * C1 := by
    rw [hs_split]
    have hγne : γ ≠ 0 := hγ.ne'; have hW2ne : W2 ≠ 0 := hw2_pos.ne'
    field_simp [hγne, hW2ne]; ring
  rw [hγs_sub] at hsum_ineq
  have hγ_cancel : γ * (1 / (γ ^ 2 * W2) + C2) = 1 / (γ * W2) + γ * C2 := by
    have hγne : γ ≠ 0 := hγ.ne'; have hW2ne : W2 ≠ 0 := hw2_pos.ne'
    field_simp [hγne, hW2ne]
  have hrhs_expand : ((1 / W2 - 1) + γ * C1) * (1 / γ + H) =
      1 / (γ * W2) - 1 / γ + (1 / W2 - 1) * H + C1 + γ * C1 * H := by
    have hγne : γ ≠ 0 := hγ.ne'; have hW2ne : W2 ≠ 0 := hw2_pos.ne'
    field_simp [hγne, hW2ne]; ring
  rw [hγ_cancel, hrhs_expand] at hsum_ineq
  have hH_bound : (1 / W2 - 1) * H ≤ 1 / γ := by
    have hprod_nn : 0 ≤ γ * C1 * H := mul_nonneg (mul_nonneg hγ.le hC1_nn) hH_nn
    linarith
  refine ⟨k₀, hk₀, hk_pos, ?_⟩
  have h1 : (1 - W2) / W2 * H ≤ 1 / γ := by
    have heq : 1 / W2 - 1 = (1 - W2) / W2 := by field_simp [hw2_pos.ne']
    rw [heq] at hH_bound; exact hH_bound
  have hmul : (1 - W2) * H ≤ W2 / γ := by
    have h2 := mul_le_mul_of_nonneg_left h1 hw2_pos.le
    have h3 : W2 * ((1 - W2) / W2 * H) = (1 - W2) * H := by field_simp [hw2_pos.ne']
    have h4 : W2 * (1 / γ) = W2 / γ := by ring
    linarith
  rw [le_div_iff₀ (mul_pos hγ h1mw2_pos)]
  have h5 := mul_le_mul_of_nonneg_left hmul hγ.le
  have h6 : γ * (W2 / γ) = W2 := by field_simp [hγ.ne']
  linarith

/-- **Corollary C2a (HM-AM Trace Spectral Bound — Zero Eigenvalues in Statement!):** -/
theorem ellipsoid_hmam_trace_bound {m : ℕ} (hm : 2 ≤ m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.IsHermitian)
    (hM_psd : ∀ x : Fin m → ℝ, 0 ≤ ∑ i, ∑ j, x i * M i j * x j)
    (w : Fin m → ℝ) (hw_pos : ∀ u, 0 < w u) (hw_sum : ∑ u, w u = 1)
    (hker : ∀ x : Fin m → ℝ, (∑ i, ∑ j, x i * M i j * x j = 0) ↔ ∃ a : ℝ, ∀ u, x u = a * w u)
    {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ c * (∑ i, ∑ j, y i * M i j * y j) + γ * ((∑ u, (y u) ^ 2) - (∑ u, y u) ^ 2)) :
    γ * (((m : ℝ) - 1) ^ 2 * (1 - ∑ u, (w u) ^ 2) - ((m : ℝ) - 1) * ∑ u, (w u) ^ 2) ≤
      c * (∑ u, (w u) ^ 2) * M.trace := by
  obtain ⟨k₀, hk₀, hk_pos, hharm⟩ :=
    ellipsoid_harmonic_spectrum_bound hm M hM hM_psd w hw_pos hw_sum hker hc hγ hsub_psd
  set E : Finset (Fin m) := Finset.univ.erase k₀
  set W2 : ℝ := ∑ u, (w u) ^ 2
  have h1mw2_pos : 0 < 1 - W2 := one_sub_sum_sq_pos hm w hw_pos hw_sum
  have hE_card : (E.card : ℝ) = (m : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
    have hm1 : 1 ≤ m := by omega
    simpa using (Nat.cast_sub (R := ℝ) hm1)
  have hlam_pos : ∀ k ∈ E, 0 < c * hM.eigenvalues k + γ := fun k hk => by
    have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
    linarith [mul_pos hc (hk_pos k hne)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq E
    (fun k => Real.sqrt (c * hM.eigenvalues k + γ))
    (fun k => 1 / Real.sqrt (c * hM.eigenvalues k + γ))
  have hlhs_cs : ∑ k ∈ E, Real.sqrt (c * hM.eigenvalues k + γ) * (1 / Real.sqrt (c * hM.eigenvalues k + γ)) =
      (m : ℝ) - 1 := by
    have ht : ∀ k ∈ E, Real.sqrt (c * hM.eigenvalues k + γ) * (1 / Real.sqrt (c * hM.eigenvalues k + γ)) = 1 :=
      fun k hk => by
        have hpos := Real.sqrt_pos.mpr (hlam_pos k hk)
        field_simp [hpos.ne']
    rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one, hE_card]
  have hrhs1_cs : ∑ k ∈ E, (Real.sqrt (c * hM.eigenvalues k + γ)) ^ 2 = c * M.trace + ((m : ℝ) - 1) * γ := by
    have ht : ∀ k ∈ E, (Real.sqrt (c * hM.eigenvalues k + γ)) ^ 2 = c * hM.eigenvalues k + γ :=
      fun k hk => Real.sq_sqrt (hlam_pos k hk).le
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hE_card]
    have htr : ∑ k ∈ E, hM.eigenvalues k = M.trace := by
      have h1 := hM.trace_eq_sum_eigenvalues
      have hsp := Finset.add_sum_erase Finset.univ hM.eigenvalues (Finset.mem_univ k₀)
      rw [hk₀, zero_add] at hsp
      rw [h1]; exact hsp
    rw [htr]
  have hrhs2_cs : ∑ k ∈ E, (1 / Real.sqrt (c * hM.eigenvalues k + γ)) ^ 2 =
      ∑ k ∈ E, 1 / (c * hM.eigenvalues k + γ) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [div_pow, one_pow, Real.sq_sqrt (hlam_pos k hk).le]
  rw [hlhs_cs, hrhs1_cs, hrhs2_cs] at hcs
  have hsum_lam_pos : 0 ≤ c * M.trace + ((m : ℝ) - 1) * γ := by
    rw [← hrhs1_cs]; exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hstep : ((m : ℝ) - 1) ^ 2 ≤ (c * M.trace + ((m : ℝ) - 1) * γ) * (W2 / (γ * (1 - W2))) :=
    hcs.trans (mul_le_mul_of_nonneg_left hharm hsum_lam_pos)
  have hden_pos : 0 < γ * (1 - W2) := mul_pos hγ h1mw2_pos
  have hmul := mul_le_mul_of_nonneg_right hstep hden_pos.le
  have hcancel : (c * M.trace + ((m : ℝ) - 1) * γ) * (W2 / (γ * (1 - W2))) * (γ * (1 - W2)) =
      (c * M.trace + ((m : ℝ) - 1) * γ) * W2 := by
    field_simp [hden_pos.ne']
  rw [hcancel] at hmul
  linarith

private lemma diregular_ker_eq_span {m r : ℕ} (hm : m = 3 * r) (hr : 1 ≤ r)
    (A M : Matrix (Fin m) (Fin m) ℝ) (hM_herm : M.IsHermitian)
    (hA01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hrow : ∀ i, ∑ j, A i j = (r : ℝ)) (hcol : ∀ j, ∑ i, A i j = (r : ℝ))
    {q0 c γ : ℝ} (hq0_eq : q0 = ((m : ℝ) - 1) / (r : ℝ)) (hγ_pos : 0 < γ)
    (hM_quad : ∀ x : Fin m → ℝ, ∑ i, ∑ j, x i * M i j * x j =
      q0 ^ 2 * ((∑ i, (∑ j, A i j * x j) ^ 2) - (∑ i, ∑ j, A i j * x j) ^ 2 / ((m : ℝ) - 1)) +
        (∑ i, x i) ^ 2 - ∑ i, (x i) ^ 2)
    (hM_psd : ∀ x : Fin m → ℝ, 0 ≤ ∑ i, ∑ j, x i * M i j * x j)
    (hsub_match : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ c * (∑ i, ∑ j, y i * M i j * y j) + γ * ((∑ u, (y u) ^ 2) - (∑ u, y u) ^ 2)) :
    ∀ x : Fin m → ℝ, (∑ i, ∑ j, x i * M i j * x j = 0) ↔ ∃ a : ℝ, ∀ u, x u = a * (1 / (m : ℝ)) := by
  have hm_eq : (m : ℝ) = 3 * (r : ℝ) := by exact_mod_cast hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
    linarith
  have hq0_pos : 0 < q0 := by rw [hq0_eq]; exact div_pos hm1_pos hr_pos
  have hM1 : ∑ i, ∑ j, (1 : ℝ) * M i j * (1 : ℝ) = 0 := by
    rw [hM_quad (fun _ => 1)]
    have hAx1 : ∀ i, ∑ j, A i j * (1 : ℝ) = (r : ℝ) := fun i => by simp [hrow i]
    simp_rw [hAx1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow, mul_one]
    rw [hq0_eq]; field_simp [hm1_pos.ne', hr_pos.ne']; nlinarith [hm_eq]
  intro x; constructor
  · intro hx0
    by_contra hnot
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    obtain ⟨v₀, _, hv₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) x Finset.univ_nonempty
    let y : Fin m → ℝ := fun u => x v₀ - x u
    have hyv0 : y v₀ = 0 := sub_self _
    have hy_nn : ∀ u, 0 ≤ y u := fun u => sub_nonneg.mpr (hv₀ u (Finset.mem_univ u))
    have hy_not0 : ∃ u₁, 0 < y u₁ := by
      by_contra hall; push Not at hall
      apply hnot; refine ⟨(m : ℝ) * x v₀, fun u => ?_⟩
      have hle1 := hall u; have hle2 := hy_nn u
      have heq : x u = x v₀ := by dsimp [y] at hle1 hle2; linarith
      field_simp [hm_pos.ne']; linarith
    obtain ⟨u₁, hu₁⟩ := hy_not0
    have hexp : ∀ t : ℝ, ∑ i, ∑ j, (x v₀ + t * x i) * M i j * (x v₀ + t * x j) =
        (x v₀) ^ 2 * (∑ i, ∑ j, (1 : ℝ) * M i j * 1) +
        2 * x v₀ * t * (∑ i, ∑ j, (1 : ℝ) * M i j * x j) +
        t ^ 2 * (∑ i, ∑ j, x i * M i j * x j) := fun t => by
      have ht : ∀ i j, (x v₀ + t * x i) * M i j * (x v₀ + t * x j) =
          (x v₀) ^ 2 * ((1 : ℝ) * M i j * 1) +
          (x v₀ * t) * ((1 : ℝ) * M i j * x j) +
          (x v₀ * t) * (x i * M i j * 1) +
          t ^ 2 * (x i * M i j * x j) := fun i j => by ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsym : ∑ i, ∑ j, x i * M i j * (1 : ℝ) = ∑ i, ∑ j, (1 : ℝ) * M i j * x j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have h := congrFun (congrFun hM_herm j) i
        simp only [Matrix.conjTranspose_apply, star_trivial] at h
        rw [h]; ring
      rw [hsym]; ring
    have hcross : x v₀ * (∑ i, ∑ j, (1 : ℝ) * M i j * x j) = 0 := by
      by_contra hne
      have h := hM_psd (fun i => x v₀ + (-1 / (2 * x v₀ * (∑ i, ∑ j, (1 : ℝ) * M i j * x j))) * x i)
      rw [hexp, hM1, hx0] at h
      have h2ne : 2 * x v₀ * (∑ i, ∑ j, (1 : ℝ) * M i j * x j) ≠ 0 := by intro hz; apply hne; linarith
      have hmul : 2 * x v₀ * (-1 / (2 * x v₀ * (∑ i, ∑ j, (1 : ℝ) * M i j * x j))) *
          (∑ i, ∑ j, (1 : ℝ) * M i j * x j) = -1 := by
        have h1 : 2 * x v₀ * (-1 / (2 * x v₀ * (∑ i, ∑ j, (1 : ℝ) * M i j * x j))) *
            (∑ i, ∑ j, (1 : ℝ) * M i j * x j) =
            -(2 * x v₀ * (∑ i, ∑ j, (1 : ℝ) * M i j * x j)) /
              (2 * x v₀ * (∑ i, ∑ j, (1 : ℝ) * M i j * x j)) := by ring
        rw [h1, neg_div, div_self h2ne]
      linarith
    have hMy0 : ∑ i, ∑ j, y i * M i j * y j = 0 := by
      have hy_exp := hexp (-1)
      have heq_y : ∀ i j, (x v₀ + (-1 : ℝ) * x i) * M i j * (x v₀ + (-1 : ℝ) * x j) =
          y i * M i j * y j := fun i j => by dsimp [y]; ring
      simp_rw [heq_y] at hy_exp
      rw [hy_exp, hM1, hx0]; linarith
    have hsub := hsub_match v₀ y hyv0
    rw [hMy0, mul_zero, zero_add] at hsub
    by_cases hother : ∃ u₂, u₂ ≠ u₁ ∧ 0 < y u₂
    · obtain ⟨u₂, hu₂ne, hu₂pos⟩ := hother
      have hsq : (∑ i : Fin m, y i) ^ 2 = (∑ i : Fin m, (y i) ^ 2) +
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, y i * y j := by
        rw [sq, Finset.sum_mul]
        have h1 : ∀ i, y i * ∑ j, y j = (y i) ^ 2 + ∑ j ∈ Finset.univ.erase i, y i * y j := fun i => by
          rw [Finset.mul_sum]
          have hsp := Finset.add_sum_erase Finset.univ (fun j : Fin m => y i * y j) (Finset.mem_univ i)
          linarith [sq (y i)]
        simp_rw [h1, Finset.sum_add_distrib]
      have hle1 : y u₁ * y u₂ ≤ ∑ j ∈ Finset.univ.erase u₁, y u₁ * y j :=
        Finset.single_le_sum (f := fun j : Fin m => y u₁ * y j)
          (fun j _ => mul_nonneg (hy_nn u₁) (hy_nn j))
          (Finset.mem_erase.mpr ⟨hu₂ne, Finset.mem_univ u₂⟩)
      have hle2 : (∑ j ∈ Finset.univ.erase u₁, y u₁ * y j) ≤
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, y i * y j :=
        Finset.single_le_sum (f := fun i : Fin m => ∑ j ∈ Finset.univ.erase i, y i * y j)
          (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hy_nn i) (hy_nn j))
          (Finset.mem_univ u₁)
      have hlt : ∑ u, (y u) ^ 2 < (∑ u, y u) ^ 2 := by linarith [mul_pos hu₁ hu₂pos]
      nlinarith
    · push Not at hother
      have hy_single : ∀ u, y u = if u = u₁ then y u₁ else 0 := fun u => by
        by_cases hu : u = u₁
        · simp [hu]
        · simp only [hu, ↓reduceIte]; linarith [hy_nn u, hother u hu]
      have hMy_pos : 0 < ∑ i, ∑ j, y i * M i j * y j := by
        rw [hM_quad y]
        have hAy : ∀ i, ∑ j, A i j * y j = A i u₁ * y u₁ := fun i => by
          rw [Finset.sum_eq_single u₁]
          · intro j _ hju; rw [hy_single j]; simp [hju]
          · intro h; exact absurd (Finset.mem_univ u₁) h
        have hA2 : ∀ i, (A i u₁) ^ 2 = A i u₁ := fun i => by
          rcases hA01 i u₁ with h0 | h1
          · rw [h0]; norm_num
          · rw [h1]; norm_num
        have hsumA2 : ∑ i, (∑ j, A i j * y j) ^ 2 = (r : ℝ) * (y u₁) ^ 2 := by
          simp_rw [hAy, mul_pow, hA2, ← Finset.sum_mul, hcol u₁]
        have hsumA : ∑ i, ∑ j, A i j * y j = (r : ℝ) * y u₁ := by
          simp_rw [hAy, ← Finset.sum_mul, hcol u₁]
        have hsy : ∑ i, y i = y u₁ := by
          rw [Finset.sum_eq_single u₁]
          · intro j _ hju; rw [hy_single j]; simp [hju]
          · intro h; exact absurd (Finset.mem_univ u₁) h
        have hsy2 : ∑ i, (y i) ^ 2 = (y u₁) ^ 2 := by
          rw [Finset.sum_eq_single u₁]
          · intro j _ hju; rw [hy_single j]; simp [hju]
          · intro h; exact absurd (Finset.mem_univ u₁) h
        rw [hsumA2, hsumA, hsy, hsy2]
        have hfact : q0 ^ 2 * ((r : ℝ) * (y u₁) ^ 2 - ((r : ℝ) * y u₁) ^ 2 / ((m : ℝ) - 1)) +
            (y u₁) ^ 2 - (y u₁) ^ 2 =
            q0 ^ 2 * ((r : ℝ) * ((m : ℝ) - 1 - (r : ℝ)) / ((m : ℝ) - 1)) * (y u₁) ^ 2 := by
          field_simp [hm1_pos.ne']; ring
        rw [hfact]
        have hm1r : 0 < (m : ℝ) - 1 - (r : ℝ) := by
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          linarith
        exact mul_pos (mul_pos (sq_pos_of_pos hq0_pos)
          (div_pos (mul_pos hr_pos hm1r) hm1_pos)) (sq_pos_of_pos hu₁)
      linarith
  · rintro ⟨a, ha⟩
    rw [hM_quad x]
    have hxa : ∀ u, x u = a / (m : ℝ) := fun u => by rw [ha u]; ring
    simp_rw [hxa]
    have hAx : ∀ i, ∑ j, A i j * (a / (m : ℝ)) = (r : ℝ) * (a / (m : ℝ)) := fun i => by
      rw [← Finset.sum_mul, hrow i]
    simp_rw [hAx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hq0_eq]; field_simp [hm_pos.ne', hm1_pos.ne', hr_pos.ne']; nlinarith [hm_eq]

/-- **Theorem C2b (Pure Linear-Algebraic Refutation of `r`-Diregular `3`-Free Order `m = 3r` for ALL `r ≥ 8`, WITHOUT Seymour!):**
    Using ONLY the Ellipsoid Harmonic-Spectrum Bound and `tr(A³) = 0` (`3`-freeness) via 1-line
    Frobenius Cauchy–Schwarz (`σ_max(B) ≥ r / 2`), NO `r`-diregular `3`-free digraph of order
    `m = 3r` (`r ≥ 8`) can satisfy the `PurePSDCriticalObstruction` uniform-weight spectral axioms! -/
theorem no_diregular_3r_spectral_of_r_ge_8 {m r : ℕ} (hm : m = 3 * r) (hr : 8 ≤ r)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hrow : ∀ i, ∑ j, A i j = (r : ℝ))
    (hcol : ∀ j, ∑ i, A i j = (r : ℝ))
    (htr3 : (A * A * A).trace = 0)
    (hM_psd : ∀ x : Fin m → ℝ,
      let q0 : ℝ := 3 * (1 - 1 / (m : ℝ))
      0 ≤ q0 ^ 2 * ((∑ i, (∑ j, A i j * x j) ^ 2) - (∑ i, ∑ j, A i j * x j) ^ 2 / ((m : ℝ) - 1)) +
        (∑ i, x i) ^ 2 - ∑ i, (x i) ^ 2)
    (hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ 9 * ((∑ i, (∑ j, A i j * y j) ^ 2) - (∑ i, ∑ j, A i j * y j) ^ 2 / ((m : ℝ) - 1)) +
        (∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2) :
    False := by
  have hm2 : 2 ≤ m := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm_eq : (m : ℝ) = 3 * (r : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (24 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 24 ≤ m)
    linarith
  set q0 : ℝ := 3 * (1 - 1 / (m : ℝ))
  have hq0_eq : q0 = ((m : ℝ) - 1) / (r : ℝ) := by
    dsimp [q0]; field_simp [hm_pos.ne', hr_pos.ne']; linarith
  have hq0_pos : 0 < q0 := by rw [hq0_eq]; exact div_pos hm1_pos hr_pos
  set c : ℝ := 9 / q0 ^ 2
  set γ : ℝ := 9 / q0 ^ 2 - 1
  have hc_pos : 0 < c := div_pos (by norm_num) (sq_pos_of_pos hq0_pos)
  have hγ_eq : γ = (2 * (m : ℝ) - 1) / ((m : ℝ) - 1) ^ 2 := by
    dsimp [γ]; rw [hq0_eq]; field_simp [hm1_pos.ne', hr_pos.ne']; nlinarith [hm_eq]
  have hγ_pos : 0 < γ := by rw [hγ_eq]; exact div_pos (by linarith) (sq_pos_of_pos hm1_pos)
  let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  let B : Matrix (Fin m) (Fin m) ℝ := A - ((1 / 3 : ℝ) • J)
  let M : Matrix (Fin m) (Fin m) ℝ :=
    (q0 ^ 2) • (Aᵀ * A - ((1 / ((m : ℝ) - 1)) • (Aᵀ * J * A))) + (J - 1)
  have hMij : ∀ i j : Fin m, M i j = q0 ^ 2 * ((∑ k, A k i * A k j) - (r : ℝ) ^ 2 / ((m : ℝ) - 1)) +
      (1 - if i = j then (1 : ℝ) else 0) := fun i j => by
    simp only [M, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.of_apply, Matrix.one_apply]
    have h2 : ∑ x : Fin m, (∑ y : Fin m, A y i * 1) * A x j = (r : ℝ) ^ 2 := by
      have ht : ∀ x : Fin m, (∑ y : Fin m, A y i * (1 : ℝ)) * A x j = (r : ℝ) * A x j := fun x => by
        simp [hcol i]
      simp_rw [ht, ← Finset.mul_sum, hcol j]; ring
    rw [h2]; ring
  have hM_herm : M.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, hMij]
    have h1 : ∑ k : Fin m, A k j * A k i = ∑ k : Fin m, A k i * A k j :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h1]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hM_quad : ∀ x : Fin m → ℝ, ∑ i, ∑ j, x i * M i j * x j =
      q0 ^ 2 * ((∑ i, (∑ j, A i j * x j) ^ 2) - (∑ i, ∑ j, A i j * x j) ^ 2 / ((m : ℝ) - 1)) +
        (∑ i, x i) ^ 2 - ∑ i, (x i) ^ 2 := by
    intro x
    have hterm : ∀ i j, x i * M i j * x j =
        q0 ^ 2 * (∑ k, (A k i * x i) * (A k j * x j)) -
        (q0 ^ 2 * (r : ℝ) ^ 2 / ((m : ℝ) - 1)) * (x i * x j) +
        x i * x j - (if i = j then (x i) ^ 2 else 0) := fun i j => by
      rw [hMij i j]
      have hsum : x i * (∑ k, A k i * A k j) * x j = ∑ k, (A k i * x i) * (A k j * x j) := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have : x i * (q0 ^ 2 * (∑ k, A k i * A k i - (r : ℝ) ^ 2 / ((m : ℝ) - 1)) + (1 - 1)) * x i =
            q0 ^ 2 * (x i * (∑ k, A k i * A k i) * x i) - (q0 ^ 2 * (r : ℝ) ^ 2 / ((m : ℝ) - 1)) * (x i * x i) := by ring
        rw [this, hsum]; ring
      · simp only [hij, ↓reduceIte]
        have : x i * (q0 ^ 2 * (∑ k, A k i * A k j - (r : ℝ) ^ 2 / ((m : ℝ) - 1)) + (1 - 0)) * x j =
            q0 ^ 2 * (x i * (∑ k, A k i * A k j) * x j) - (q0 ^ 2 * (r : ℝ) ^ 2 / ((m : ℝ) - 1)) * (x i * x j) + x i * x j := by ring
        rw [this, hsum]; ring
    simp_rw [hterm]
    have hsplit : ∑ i : Fin m, ∑ j : Fin m,
        (q0 ^ 2 * (∑ k, (A k i * x i) * (A k j * x j)) -
          (q0 ^ 2 * (r : ℝ) ^ 2 / ((m : ℝ) - 1)) * (x i * x j) +
          x i * x j - (if i = j then (x i) ^ 2 else 0)) =
        q0 ^ 2 * (∑ i, ∑ j, ∑ k, (A k i * x i) * (A k j * x j)) -
        (q0 ^ 2 * (r : ℝ) ^ 2 / ((m : ℝ) - 1)) * (∑ i, ∑ j, x i * x j) +
        (∑ i, ∑ j, x i * x j) - (∑ i, ∑ j, if i = j then (x i) ^ 2 else 0) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hS1 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (A k i * x i) * (A k j * x j) =
        ∑ k : Fin m, (∑ j : Fin m, A k j * x j) ^ 2 := by
      calc ∑ i, ∑ j, ∑ k, (A k i * x i) * (A k j * x j)
          = ∑ i, ∑ k, ∑ j, (A k i * x i) * (A k j * x j) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, (A k i * x i) * (A k j * x j) := Finset.sum_comm
        _ = ∑ k, (∑ j, A k j * x j) ^ 2 := Finset.sum_congr rfl fun k _ => by
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hS2 : ∑ i : Fin m, ∑ j : Fin m, x i * x j = (∑ i : Fin m, x i) ^ 2 := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hS3 : ∑ i : Fin m, ∑ j : Fin m, (if i = j then (x i) ^ 2 else 0) = ∑ i : Fin m, (x i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hAx_sum : ∑ k : Fin m, ∑ j : Fin m, A k j * x j = (r : ℝ) * ∑ j : Fin m, x j := by
      rw [Finset.sum_comm]
      have : ∀ j, ∑ k, A k j * x j = (r : ℝ) * x j := fun j => by rw [← Finset.sum_mul, hcol j]
      simp_rw [this, ← Finset.mul_sum]
    rw [hS1, hS2, hS3, hAx_sum]; ring
  have hsub_match : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ c * (∑ i, ∑ j, y i * M i j * y j) + γ * ((∑ u, (y u) ^ 2) - (∑ u, y u) ^ 2) := by
    intro v y hyv
    have h1 := hsub_psd v y hyv
    rw [hM_quad y]
    have hq0ne : q0 ≠ 0 := hq0_pos.ne'
    have heq : c * (q0 ^ 2 * ((∑ i, (∑ j, A i j * y j) ^ 2) - (∑ i, ∑ j, A i j * y j) ^ 2 / ((m : ℝ) - 1)) +
        (∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2) + γ * ((∑ u, (y u) ^ 2) - (∑ u, y u) ^ 2) =
        9 * ((∑ i, (∑ j, A i j * y j) ^ 2) - (∑ i, ∑ j, A i j * y j) ^ 2 / ((m : ℝ) - 1)) +
        (∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2 := by
      dsimp only [c, γ]; field_simp [hq0ne]; ring
    linarith
  let w : Fin m → ℝ := fun _ => 1 / (m : ℝ)
  have hw_pos : ∀ u, 0 < w u := fun _ => one_div_pos.mpr hm_pos
  have hw_sum : ∑ u : Fin m, w u = 1 := by simp [w, hm_pos.ne']
  have hw2 : ∑ u : Fin m, (w u) ^ 2 = 1 / (m : ℝ) := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  have hker := diregular_ker_eq_span hm (by omega) A M hM_herm hA01 hrow hcol hq0_eq hγ_pos
    hM_quad (fun x => by rw [hM_quad]; exact hM_psd x) hsub_match
  obtain ⟨k₀, hk₀, hk_pos, hharm⟩ :=
    ellipsoid_harmonic_spectrum_bound hm2 M hM_herm (fun x => by rw [hM_quad]; exact hM_psd x)
      w hw_pos hw_sum hker hc_pos hγ_pos hsub_match
  have hrhs_eq : (∑ u, (w u) ^ 2) / (γ * (1 - ∑ u, (w u) ^ 2)) = (3 * (r : ℝ) - 1) / (6 * (r : ℝ) - 1) := by
    rw [hw2, hγ_eq, hm_eq]
    have h1 : (3 * (r : ℝ) - 1) ≠ 0 := by linarith
    have h2 : (6 * (r : ℝ) - 1) ≠ 0 := by linarith
    have h3 : (3 * (r : ℝ)) ≠ 0 := by linarith
    field_simp [h1, h2, h3]; ring
  rw [hrhs_eq] at hharm
  set E : Finset (Fin m) := Finset.univ.erase k₀
  have hE_ne : E.Nonempty := by
    have : E.card = m - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
    exact Finset.card_pos.mp (by omega)
  let lam : Fin m → ℝ := fun k => c * hM_herm.eigenvalues k + γ
  obtain ⟨kmax, hkmax_E, hkmax_ge⟩ := Finset.exists_max_image E lam hE_ne
  have hB_op_bound : ∀ x : Fin m → ℝ, (∑ i, x i = 0) →
      9 * (∑ i, (∑ j, B i j * x j) ^ 2) ≤ (lam kmax + 1) * ∑ i, (x i) ^ 2 := by
    intro x hx0
    have hBx : ∀ i, ∑ j, B i j * x j = ∑ j, A i j * x j := fun i => by
      have : ∀ j, B i j * x j = A i j * x j - (1 / 3 : ℝ) * x j := fun j => by
        simp only [B, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, J, Matrix.of_apply]; ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hx0, mul_zero, sub_zero]
    have hAx_sum0 : ∑ i, ∑ j, A i j * x j = 0 := by
      rw [Finset.sum_comm]
      have : ∀ j, ∑ i, A i j * x j = (r : ℝ) * x j := fun j => by rw [← Finset.sum_mul, hcol j]
      simp_rw [this, ← Finset.mul_sum, hx0, mul_zero]
    have hPx : c * (∑ i, ∑ j, x i * M i j * x j) + γ * ∑ i, (x i) ^ 2 =
        9 * (∑ i, (∑ j, B i j * x j) ^ 2) - ∑ i, (x i) ^ 2 := by
      rw [hM_quad x, hx0, hAx_sum0]; simp_rw [hBx]
      dsimp only [c, γ]; field_simp [hq0_pos.ne']; ring
    have ha0 : ∑ v, x v * (hM_herm.eigenvectorBasis k₀).ofLp v = 0 := by
      have huk0 : ∃ a : ℝ, ∀ v, (hM_herm.eigenvectorBasis k₀).ofLp v = a * (1 / (m : ℝ)) := by
        apply (hker (hM_herm.eigenvectorBasis k₀).ofLp).mp
        rw [basis_quad_eq M hM_herm]
        rw [Finset.sum_eq_single k₀]
        · rw [hk₀, zero_mul]
        · intro j _ hjk; rw [basis_inner_eq_dot M hM_herm k₀ j]; simp [hjk.symm]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      obtain ⟨a, ha⟩ := huk0
      have ht : ∀ v, x v * (hM_herm.eigenvectorBasis k₀).ofLp v = (a / (m : ℝ)) * x v := fun v => by
        rw [ha v]; ring
      simp_rw [ht, ← Finset.mul_sum, hx0, mul_zero]
    have hP_eig : c * (∑ i, ∑ j, x i * M i j * x j) + γ * ∑ i, (x i) ^ 2 =
        ∑ k ∈ E, lam k * (∑ v, x v * (hM_herm.eigenvectorBasis k).ofLp v) ^ 2 := by
      rw [basis_quad_eq M hM_herm x]
      have hsq : ∑ i, (x i) ^ 2 = ∑ k : Fin m, (∑ v, x v * (hM_herm.eigenvectorBasis k).ofLp v) ^ 2 := by
        have h1 := basis_parseval M hM_herm x x
        have h2 : ∑ i, x i * x i = ∑ i, (x i) ^ 2 := Finset.sum_congr rfl fun i _ => by ring
        rw [h2] at h1; rw [← h1]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hsp := Finset.add_sum_erase Finset.univ
        (fun k => c * (hM_herm.eigenvalues k * (∑ v, x v * (hM_herm.eigenvectorBasis k).ofLp v) ^ 2) +
          γ * (∑ v, x v * (hM_herm.eigenvectorBasis k).ofLp v) ^ 2) (Finset.mem_univ k₀)
      rw [ha0] at hsp
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_add] at hsp
      rw [← hsp]
      refine Finset.sum_congr rfl fun k _ => by dsimp [lam]; ring
    have hle : ∑ k ∈ E, lam k * (∑ v, x v * (hM_herm.eigenvectorBasis k).ofLp v) ^ 2 ≤
        lam kmax * ∑ i, (x i) ^ 2 := by
      calc ∑ k ∈ E, lam k * (∑ v, x v * (hM_herm.eigenvectorBasis k).ofLp v) ^ 2
          ≤ ∑ k ∈ E, lam kmax * (∑ v, x v * (hM_herm.eigenvectorBasis k).ofLp v) ^ 2 :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hkmax_ge k hk) (sq_nonneg _)
        _ = lam kmax * ∑ k ∈ E, (∑ v, x v * (hM_herm.eigenvectorBasis k).ofLp v) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = lam kmax * ∑ i, (x i) ^ 2 := by
            congr 1
            have h1 := basis_parseval M hM_herm x x
            have h2 : ∑ i, x i * x i = ∑ i, (x i) ^ 2 := Finset.sum_congr rfl fun i _ => by ring
            have h3 : ∑ k : Fin m, (∑ u, x u * (hM_herm.eigenvectorBasis k).ofLp u) *
                (∑ v, x v * (hM_herm.eigenvectorBasis k).ofLp v) =
                ∑ k : Fin m, (∑ v, x v * (hM_herm.eigenvectorBasis k).ofLp v) ^ 2 :=
              Finset.sum_congr rfl fun k _ => by ring
            rw [h2, h3] at h1
            have hsp := Finset.add_sum_erase Finset.univ
              (fun k => (∑ v, x v * (hM_herm.eigenvectorBasis k).ofLp v) ^ 2) (Finset.mem_univ k₀)
            rw [ha0] at hsp; simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hsp
            exact hsp.trans h1
    linarith
  have hB_col0 : ∀ j, ∑ i, B i j = 0 := fun j => by
    simp [B, J, Finset.sum_sub_distrib, hcol j, hm_eq]; ring
  have hB_frob : ∑ i : Fin m, ∑ j : Fin m, (B i j) ^ 2 = 2 * (r : ℝ) ^ 2 := by
    have hA2 : ∀ i j, (A i j) ^ 2 = A i j := fun i j => by rcases hA01 i j with h | h <;> simp [h]
    have ht : ∀ i j, (B i j) ^ 2 = A i j - (2 / 3 : ℝ) * A i j + 1 / 9 := fun i j => by
      have h1 : B i j = A i j - 1 / 3 := by simp [B, J]
      rw [h1]; nlinarith [hA2 i j]
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm_eq]
    ring
  have hAJ : A * J = (r : ℝ) • J := by ext i j; simp [Matrix.mul_apply, J, hrow i]
  have hJA : J * A = (r : ℝ) • J := by ext i j; simp [Matrix.mul_apply, J, hcol j]
  have hJJ : J * J = (3 * (r : ℝ)) • J := by ext i j; simp [Matrix.mul_apply, J, hm_eq]
  have htr_J : J.trace = 3 * (r : ℝ) := by simp [Matrix.trace, Matrix.diag, J, hm_eq]
  have htr_B3 : (B * B * B).trace = -((r : ℝ) ^ 3) := by
    have hB2 : B * B = A * A - ((r : ℝ) / 3) • J := by
      dsimp only [B]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, hAJ, hJA, hJJ]
      ext i j; simp [J]; ring
    have hB3 : B * B * B = A * A * A - ((r : ℝ) ^ 2 / 3) • J := by
      rw [hB2]; dsimp only [B]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_smul, hJA, hJJ]
      have hAAJ : A * A * J = ((r : ℝ) ^ 2) • J := by
        rw [Matrix.mul_assoc, hAJ, Matrix.mul_smul, hAJ, smul_smul]; congr 1; ring
      rw [hAAJ]
      ext i j; simp [J]; ring
    rw [hB3, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr3, htr_J]; ring
  have hB2_frob : 9 * ∑ i : Fin m, ∑ k : Fin m, ((B * B) i k) ^ 2 ≤
      (lam kmax + 1) * (2 * (r : ℝ) ^ 2) := by
    have hcol_bound : ∀ k : Fin m, 9 * ∑ i : Fin m, ((B * B) i k) ^ 2 ≤
        (lam kmax + 1) * ∑ j : Fin m, (B j k) ^ 2 := fun k => by
      have h := hB_op_bound (fun j => B j k) (hB_col0 k)
      simpa [Matrix.mul_apply] using h
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hcol_bound k
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hswap1 : ∑ k : Fin m, ∑ i : Fin m, ((B * B) i k) ^ 2 =
        ∑ i : Fin m, ∑ k : Fin m, ((B * B) i k) ^ 2 := Finset.sum_comm
    have hswap2 : ∑ k : Fin m, ∑ j : Fin m, (B j k) ^ 2 = ∑ i : Fin m, ∑ j : Fin m, (B i j) ^ 2 :=
      Finset.sum_comm
    rw [hswap1, hswap2, hB_frob] at hsum; exact hsum
  have hcs_B3 : ((r : ℝ) ^ 3) ^ 2 ≤ (2 * (r : ℝ) ^ 2) * ∑ i : Fin m, ∑ k : Fin m, ((B * B) i k) ^ 2 := by
    have htr_eq : (B * B * B).trace = ∑ p : Fin m × Fin m, B p.2 p.1 * (B * B) p.1 p.2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin m))
      (fun p => B p.2 p.1) (fun p => (B * B) p.1 p.2)
    rw [← htr_eq, htr_B3, neg_sq] at hcs
    have h1 : ∑ p : Fin m × Fin m, (B p.2 p.1) ^ 2 = 2 * (r : ℝ) ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]; exact hB_frob
    have h2 : ∑ p : Fin m × Fin m, ((B * B) p.1 p.2) ^ 2 = ∑ i, ∑ k, ((B * B) i k) ^ 2 :=
      Fintype.sum_prod_type _
    rw [h1, h2] at hcs; exact hcs
  have hlam_max_ge : (9 / 4 : ℝ) * (r : ℝ) ^ 2 - 1 ≤ lam kmax := by
    have hr4_pos : 0 < (r : ℝ) ^ 4 := pow_pos hr_pos 4
    have h9 := mul_le_mul_of_nonneg_left hcs_B3 (by norm_num : (0 : ℝ) ≤ 9)
    have hmul : 9 * ((r : ℝ) ^ 3) ^ 2 ≤ (2 * (r : ℝ) ^ 2) * ((lam kmax + 1) * (2 * (r : ℝ) ^ 2)) := by
      calc 9 * ((r : ℝ) ^ 3) ^ 2
          ≤ 9 * ((2 * (r : ℝ) ^ 2) * ∑ i, ∑ k, ((B * B) i k) ^ 2) := h9
        _ = (2 * (r : ℝ) ^ 2) * (9 * ∑ i, ∑ k, ((B * B) i k) ^ 2) := by ring
        _ ≤ (2 * (r : ℝ) ^ 2) * ((lam kmax + 1) * (2 * (r : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hB2_frob (by positivity)
    nlinarith
  have hM_trace : M.trace = q0 ^ 2 * (2 * (r : ℝ) ^ 2) - (3 * (r : ℝ) - 1) := by
    have hMii : ∀ i : Fin m, M i i = q0 ^ 2 * ((r : ℝ) - (r : ℝ) ^ 2 / ((m : ℝ) - 1)) := fun i => by
      rw [hMij i i]
      have hA2 : ∀ k, A k i * A k i = A k i := fun k => by rcases hA01 k i with h | h <;> simp [h]
      have h1 : ∑ k, A k i * A k i = (r : ℝ) := by simp_rw [hA2]; exact hcol i
      rw [h1]; simp
    simp only [Matrix.trace, Matrix.diag, hMii, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hm_eq]
    have h3r1 : 3 * (r : ℝ) - 1 ≠ 0 := by linarith
    rw [hq0_eq, hm_eq]; field_simp [h3r1, hr_pos.ne']; ring
  have hsum_lam_E : ∑ k ∈ E, lam k = 18 * (r : ℝ) ^ 2 - 3 * (r : ℝ) + 1 := by
    have hE_card : (E.card : ℝ) = 3 * (r : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
      have hm1 : 1 ≤ m := by omega
      have hsub := Nat.cast_sub (R := ℝ) hm1
      rw [hm_eq] at hsub; simpa using hsub
    have htr_E : ∑ k ∈ E, hM_herm.eigenvalues k = M.trace := by
      have h1 := hM_herm.trace_eq_sum_eigenvalues
      have hsp := Finset.add_sum_erase Finset.univ hM_herm.eigenvalues (Finset.mem_univ k₀)
      rw [hk₀, zero_add] at hsp
      rw [h1]; exact hsp
    dsimp only [lam]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, htr_E, hM_trace, Finset.sum_const,
      nsmul_eq_mul, hE_card]
    dsimp only [c, γ]
    have h3r1 : 3 * (r : ℝ) - 1 ≠ 0 := by linarith
    have hq0_eq' : q0 = (3 * (r : ℝ) - 1) / (r : ℝ) := by rw [hq0_eq, hm_eq]
    rw [hq0_eq']; field_simp [h3r1, hr_pos.ne']; ring
  set E' : Finset (Fin m) := E.erase kmax
  have hE'_card : (E'.card : ℝ) = 3 * (r : ℝ) - 2 := by
    rw [Finset.card_erase_of_mem hkmax_E, Finset.card_erase_of_mem (Finset.mem_univ k₀),
      Finset.card_univ, Fintype.card_fin]
    have hm2' : 2 ≤ m := by omega
    have hsub : ((m - 1 - 1 : ℕ) : ℝ) = (m : ℝ) - 2 := by
      have : m - 1 - 1 = m - 2 := by omega
      rw [this]; simpa using (Nat.cast_sub (R := ℝ) hm2')
    rw [hsub, hm_eq]
  have hlam_pos_E : ∀ k ∈ E, 0 < lam k := fun k hk => by
    dsimp [lam]; linarith [mul_pos hc_pos (hk_pos k (Finset.mem_erase.mp hk).1)]
  have hsum_lam_E' : ∑ k ∈ E', lam k ≤ (63 / 4 : ℝ) * (r : ℝ) ^ 2 - 3 * (r : ℝ) + 2 := by
    have hsp := Finset.add_sum_erase E lam hkmax_E
    linarith
  have hharm_E' : ∑ k ∈ E', 1 / lam k ≤ (3 * (r : ℝ) - 1) / (6 * (r : ℝ) - 1) := by
    have hsp := Finset.add_sum_erase E (fun k => 1 / lam k) hkmax_E
    have hpos : 0 < 1 / lam kmax := one_div_pos.mpr (hlam_pos_E kmax hkmax_E)
    linarith
  have hcs' := Finset.sum_mul_sq_le_sq_mul_sq E'
    (fun k => Real.sqrt (lam k)) (fun k => 1 / Real.sqrt (lam k))
  have hlhs_cs' : ∑ k ∈ E', Real.sqrt (lam k) * (1 / Real.sqrt (lam k)) = 3 * (r : ℝ) - 2 := by
    have ht : ∀ k ∈ E', Real.sqrt (lam k) * (1 / Real.sqrt (lam k)) = 1 := fun k hk => by
      have hp := Real.sqrt_pos.mpr (hlam_pos_E k (Finset.mem_of_mem_erase hk))
      field_simp [hp.ne']
    rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one, hE'_card]
  have hrhs1_cs' : ∑ k ∈ E', (Real.sqrt (lam k)) ^ 2 = ∑ k ∈ E', lam k :=
    Finset.sum_congr rfl fun k hk => Real.sq_sqrt (hlam_pos_E k (Finset.mem_of_mem_erase hk)).le
  have hrhs2_cs' : ∑ k ∈ E', (1 / Real.sqrt (lam k)) ^ 2 = ∑ k ∈ E', 1 / lam k :=
    Finset.sum_congr rfl fun k hk => by
      rw [div_pow, one_pow, Real.sq_sqrt (hlam_pos_E k (Finset.mem_of_mem_erase hk)).le]
  rw [hlhs_cs', hrhs1_cs', hrhs2_cs'] at hcs'
  have hsum_E'_nn : 0 ≤ ∑ k ∈ E', lam k :=
    Finset.sum_nonneg fun k hk => (hlam_pos_E k (Finset.mem_of_mem_erase hk)).le
  have hbound : (3 * (r : ℝ) - 2) ^ 2 ≤
      ((63 / 4 : ℝ) * (r : ℝ) ^ 2 - 3 * (r : ℝ) + 2) * ((3 * (r : ℝ) - 1) / (6 * (r : ℝ) - 1)) := by
    calc (3 * (r : ℝ) - 2) ^ 2
        ≤ (∑ k ∈ E', lam k) * (∑ k ∈ E', 1 / lam k) := hcs'
      _ ≤ (∑ k ∈ E', lam k) * ((3 * (r : ℝ) - 1) / (6 * (r : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hharm_E' hsum_E'_nn
      _ ≤ ((63 / 4 : ℝ) * (r : ℝ) ^ 2 - 3 * (r : ℝ) + 2) * ((3 * (r : ℝ) - 1) / (6 * (r : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hsum_lam_E' (div_nonneg (by linarith) (by linarith))
  have hden_pos : 0 < 6 * (r : ℝ) - 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hbound hden_pos.le
  have hcancel : ((63 / 4 : ℝ) * (r : ℝ) ^ 2 - 3 * (r : ℝ) + 2) * ((3 * (r : ℝ) - 1) / (6 * (r : ℝ) - 1)) *
      (6 * (r : ℝ) - 1) = ((63 / 4 : ℝ) * (r : ℝ) ^ 2 - 3 * (r : ℝ) + 2) * (3 * (r : ℝ) - 1) := by
    rw [mul_assoc, div_mul_cancel₀ _ hden_pos.ne']
  rw [hcancel] at hmul
  have hr8 : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hpoly_pos : 0 < 27 * (r : ℝ) ^ 3 - 225 * (r : ℝ) ^ 2 + 108 * (r : ℝ) - 8 := by
    have hfac : 27 * (r : ℝ) ^ 3 - 225 * (r : ℝ) ^ 2 + 108 * (r : ℝ) - 8 =
        27 * ((r : ℝ) - 8) ^ 3 + 423 * ((r : ℝ) - 8) ^ 2 + 1692 * ((r : ℝ) - 8) + 280 := by ring
    rw [hfac]
    have hd : 0 ≤ (r : ℝ) - 8 := by linarith
    positivity
  linarith

end EllipsoidSpectral


/-! ### Part 27A: Complex Schur Triangularization, Schur's Inequality on `B⁻¹`, and Pure Spectral Refutations (`q = 3, r ≥ 6` and `BCW(4)` `q = 4, r ≥ 8`, Dropping In-Regularity!) -/

namespace ComplexSchur

open scoped BigOperators Matrix

/-- Upper-triangular predicate on `Fin n × Fin n`. -/
def IsUpperTri {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j : Fin n, j < i → T i j = 0

/-- Matrix product of two upper-triangular matrices is upper-triangular, with diagonal products. -/
lemma isUpperTri_mul {n : ℕ} {T₁ T₂ : Matrix (Fin n) (Fin n) ℂ}
    (h₁ : IsUpperTri T₁) (h₂ : IsUpperTri T₂) :
    IsUpperTri (T₁ * T₂) ∧ ∀ i : Fin n, (T₁ * T₂) i i = T₁ i i * T₂ i i := by
  constructor
  · intro i j hji
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k < i
    · rw [h₁ i k hki, zero_mul]
    · have hik : i ≤ k := not_lt.mp hki
      have hjk : j < k := lt_of_lt_of_le hji hik
      rw [h₂ k j hjk, mul_zero]
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [h₁ i k hlt, zero_mul]
      · rw [h₂ k i hgt, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- Powers of an upper-triangular matrix are upper-triangular with `(T^k) i i = (T i i)^k`. -/
lemma isUpperTri_pow {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ} (hT : IsUpperTri T) :
    ∀ k : ℕ, IsUpperTri (T ^ k) ∧ ∀ i : Fin n, (T ^ k) i i = (T i i) ^ k
  | 0 => by
    constructor
    · intro i j hji
      simp [ne_of_gt hji]
    · intro i
      simp
  | k + 1 => by
    obtain ⟨hk_tri, hk_diag⟩ := isUpperTri_pow hT k
    rw [pow_succ]
    obtain ⟨hm_tri, hm_diag⟩ := isUpperTri_mul hk_tri hT
    refine ⟨hm_tri, fun i => ?_⟩
    rw [hm_diag i, hk_diag i, pow_succ]

/-- Right inverse of an upper-triangular matrix is upper-triangular with diagonal `(T i i)⁻¹`. -/
lemma isUpperTri_inv {n : ℕ} {T S : Matrix (Fin n) (Fin n) ℂ}
    (hT : IsUpperTri T) (hTS : T * S = 1) :
    (∀ i : Fin n, T i i ≠ 0) ∧ IsUpperTri S ∧ ∀ i : Fin n, S i i = (T i i)⁻¹ := by
  have hdet : T.det = ∏ i : Fin n, T i i := by
    apply Matrix.det_of_isUpperTriangular
    intro i j hji
    exact hT i j hji
  have hdet_ne : T.det ≠ 0 := by
    intro h0
    have h1 : (T * S).det = 1 := by rw [hTS, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hdiag_ne : ∀ i : Fin n, T i i ≠ 0 := by
    intro i hi
    apply hdet_ne
    rw [hdet]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hS_tri : ∀ d : ℕ, ∀ i j : Fin n, n - 1 - i.val = d → j < i → S i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i j hid hji
      have hentry : (T * S) i j = 0 := by
        rw [hTS]; simp [ne_of_gt hji]
      rw [Matrix.mul_apply] at hentry
      have hsum : ∑ k : Fin n, T i k * S k j = T i i * S i j := by
        rw [Finset.sum_eq_single i]
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · rw [hT i k hlt, zero_mul]
          · have hjk : j < k := lt_trans hji hgt
            have hdk : n - 1 - k.val < d := by omega
            rw [ih (n - 1 - k.val) hdk k j rfl hjk, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsum] at hentry
      exact (mul_eq_zero.mp hentry).resolve_left (hdiag_ne i)
  have hStri : IsUpperTri S := fun i j hji => hS_tri (n - 1 - i.val) i j rfl hji
  refine ⟨hdiag_ne, hStri, fun i => ?_⟩
  have hentry : (T * S) i i = 1 := by rw [hTS, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hentry
  have hsum : ∑ k : Fin n, T i k * S k i = T i i * S i i := by
    rw [Finset.sum_eq_single i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hT i k hlt, zero_mul]
      · rw [hStri k i hgt, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsum] at hentry
  exact eq_inv_of_mul_eq_one_right hentry

/-- **Complex Schur Triangularization:** every `M ∈ ℂ^{n × n}` is unitarily similar to an
    upper-triangular matrix `T`. -/
theorem exists_unitary_upperTriangular :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ),
      ∃ U T : Matrix (Fin n) (Fin n) ℂ,
        Uᴴ * U = 1 ∧ IsUpperTri T ∧ Uᴴ * M * U = T
  | 0, M => ⟨1, 0, by simp, fun i => Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
  | n + 1, M => by
    let E := EuclideanSpace ℂ (Fin (n + 1))
    let f : Module.End ℂ E :=
      (WithLp.linearEquiv 2 ℂ (Fin (n + 1) → ℂ)).symm.toLinearMap.comp
        ((Matrix.toLin' M).comp (WithLp.linearEquiv 2 ℂ (Fin (n + 1) → ℂ)).toLinearMap)
    have hnt : Nontrivial E := by
      refine ⟨⟨WithLp.toLp 2 (fun _ => 0), WithLp.toLp 2 (fun _ => 1), ?_⟩⟩
      intro h
      have h0 := congrArg (fun z : E => z.ofLp 0) h
      simp at h0
    obtain ⟨μ, hμ⟩ := f.exists_eigenvalue
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hfv : f v = μ • v := hv.apply_eq_smul
    have hv_ne : v ≠ 0 := hv.2
    have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let e₀ : E := ((‖v‖ : ℂ)⁻¹) • v
    have he₀_norm : ‖e₀‖ = 1 := by
      dsimp [e₀]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
        inv_mul_cancel₀ hnorm_pos.ne']
    have he₀_inner : @inner ℂ E _ e₀ e₀ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, he₀_norm]; simp
    have hM_e₀ : M *ᵥ e₀.ofLp = μ • e₀.ofLp := by
      have hfe₀ : f e₀ = μ • e₀ := by
        dsimp [e₀]; rw [map_smul, hfv, smul_comm]
      have h1 := congrArg WithLp.ofLp hfe₀
      exact h1
    let S₀ : Submodule ℂ E := Submodule.span ℂ ({e₀} : Set E)
    let K : Submodule ℂ E := S₀ᗮ
    have he₀_ne : e₀ ≠ 0 := by
      intro h; rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
    have hdim_E : Module.finrank ℂ E = n + 1 := by simp [E]
    have hdim_S₀ : Module.finrank ℂ S₀ = 1 := finrank_span_singleton he₀_ne
    have hdim_K : Module.finrank ℂ K = n := by
      have hadd := Submodule.finrank_add_finrank_orthogonal S₀
      change Module.finrank ℂ S₀ + Module.finrank ℂ K = Module.finrank ℂ E at hadd
      omega
    let bK : OrthonormalBasis (Fin n) ℂ K :=
      (stdOrthonormalBasis ℂ K).reindex (finCongr hdim_K)
    let col : Fin (n + 1) → E := Fin.cases e₀ (fun j => (bK j : E))
    have hcol_ortho : ∀ i j : Fin (n + 1), @inner ℂ E _ (col i) (col j) = if i = j then 1 else 0 := by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [col, Fin.cases_zero, ↓reduceIte]; exact he₀_inner
        · simp only [col, Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
          have hmem : (bK j' : E) ∈ S₀ᗮ := (bK j').property
          have he₀_mem : e₀ ∈ S₀ := Submodule.subset_span (Set.mem_singleton e₀)
          rw [Submodule.mem_orthogonal] at hmem
          exact hmem e₀ he₀_mem
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [col, Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte]
          have hmem : (bK i' : E) ∈ S₀ᗮ := (bK i').property
          have he₀_mem : e₀ ∈ S₀ := Submodule.subset_span (Set.mem_singleton e₀)
          rw [Submodule.mem_orthogonal'] at hmem
          exact hmem e₀ he₀_mem
        · simp only [col, Fin.cases_succ, Fin.succ_inj]
          change @inner ℂ K _ (bK i') (bK j') = if i' = j' then 1 else 0
          rw [orthonormal_iff_ite.mp bK.orthonormal]
    let U₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun a j => (col j).ofLp a
    have hU₁_unitary : U₁ᴴ * U₁ = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hinner : ∑ a : Fin (n + 1), U₁ᴴ i a * U₁ a j = @inner ℂ E _ (col i) (col j) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.conjTranspose_apply]; dsimp only [U₁]; rw [mul_comm]
      rw [hinner, hcol_ortho i j]
    let M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := U₁ᴴ * M * U₁
    have hM₁_col0 : ∀ i : Fin (n + 1), M₁ i 0 = if i = 0 then μ else 0 := by
      intro i
      have hMU₁ : ∀ a : Fin (n + 1), (M * U₁) a 0 = μ * e₀.ofLp a := fun a => by
        rw [Matrix.mul_apply]
        have : ∑ k : Fin (n + 1), M a k * U₁ k 0 = (M *ᵥ e₀.ofLp) a := by
          simp [U₁, col, Matrix.mulVec, dotProduct]
        rw [this, hM_e₀, Pi.smul_apply, smul_eq_mul]
      calc M₁ i 0 = (U₁ᴴ * (M * U₁)) i 0 := by dsimp only [M₁]; rw [Matrix.mul_assoc]
        _ = ∑ a : Fin (n + 1), U₁ᴴ i a * (M * U₁) a 0 := by rw [Matrix.mul_apply]
        _ = ∑ a : Fin (n + 1), U₁ᴴ i a * (μ * e₀.ofLp a) := by simp_rw [hMU₁]
        _ = μ * ∑ a : Fin (n + 1), U₁ᴴ i a * U₁ a 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            simp only [U₁, col, Fin.cases_zero]; ring
        _ = μ * (U₁ᴴ * U₁) i 0 := by rw [Matrix.mul_apply]
        _ = μ * (if i = 0 then 1 else 0) := by rw [hU₁_unitary, Matrix.one_apply]
        _ = if i = 0 then μ else 0 := by split_ifs <;> ring
    let M' : Matrix (Fin n) (Fin n) ℂ := fun i j => M₁ i.succ j.succ
    obtain ⟨U', T', hU'_unit, hT'_tri, hU'M'⟩ := exists_unitary_upperTriangular M'
    let U₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (fun j => U' i j))
    have hU₂_00 : U₂ 0 0 = 1 := rfl
    have hU₂_0s : ∀ j : Fin n, U₂ 0 j.succ = 0 := fun _ => rfl
    have hU₂_s0 : ∀ i : Fin n, U₂ i.succ 0 = 0 := fun _ => rfl
    have hU₂_ss : ∀ i j : Fin n, U₂ i.succ j.succ = U' i j := fun _ _ => rfl
    have hU₂_unitary : U₂ᴴ * U₂ = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [Matrix.conjTranspose_apply, hU₂_00, hU₂_s0]
      · simp [Matrix.conjTranspose_apply, hU₂_00, hU₂_0s, hU₂_s0, (Fin.succ_ne_zero j').symm]
      · simp [Matrix.conjTranspose_apply, hU₂_00, hU₂_0s, hU₂_s0, Fin.succ_ne_zero i']
      · simp only [Matrix.conjTranspose_apply, hU₂_0s, star_zero, mul_zero, zero_add, hU₂_ss,
          Fin.succ_inj]
        have h := congrFun (congrFun hU'_unit i') j'
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := U₁ * U₂
    let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Uᴴ * M * U
    have hU_unit : Uᴴ * U = 1 := by
      dsimp only [U]
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U₁ᴴ U₁ U₂,
        hU₁_unitary, Matrix.one_mul, hU₂_unitary]
    have hT_eq : T = U₂ᴴ * M₁ * U₂ := by
      dsimp only [T, U, M₁]
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have hT_tri : IsUpperTri T := by
      intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro j hji
        exact absurd hji (Fin.not_lt_zero j)
      · intro j
        refine Fin.cases ?_ (fun j' => ?_) j
        · intro _
          rw [hT_eq, Matrix.mul_apply, Fin.sum_univ_succ]
          have hrest : ∀ k : Fin n, (U₂ᴴ * M₁) i'.succ k.succ * U₂ k.succ 0 = 0 := fun k => by
            rw [hU₂_s0, mul_zero]
          simp_rw [hrest, Finset.sum_const_zero, add_zero, hU₂_00, mul_one]
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          have h0 : U₂ᴴ i'.succ 0 = 0 := by simp [Matrix.conjTranspose_apply, hU₂_0s]
          have hr : ∀ k : Fin n, U₂ᴴ i'.succ k.succ * M₁ k.succ 0 = 0 := fun k => by
            rw [hM₁_col0 k.succ]; simp
          simp_rw [h0, zero_mul, zero_add, hr, Finset.sum_const_zero]
        · intro hji
          have hji' : j' < i' := Fin.succ_lt_succ_iff.mp hji
          rw [hT_eq]
          have hblock : (U₂ᴴ * M₁ * U₂) i'.succ j'.succ = (U'ᴴ * M' * U') i' j' := by
            rw [Matrix.mul_apply, Fin.sum_univ_succ]
            have h0 : (U₂ᴴ * M₁) i'.succ 0 * U₂ 0 j'.succ = 0 := by rw [hU₂_0s, mul_zero]
            rw [h0, zero_add, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hU₂_ss]
            congr 1
            rw [Matrix.mul_apply, Fin.sum_univ_succ]
            have h0' : U₂ᴴ i'.succ 0 * M₁ 0 k.succ = 0 := by
              simp [Matrix.conjTranspose_apply, hU₂_0s]
            rw [h0', zero_add, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp [Matrix.conjTranspose_apply, hU₂_ss, M']
          rw [hblock, hU'M']
          exact hT'_tri i' j' hji'
    exact ⟨U, T, hU_unit, hT_tri, rfl⟩

/-- Unitary left-inverse implies right-inverse in finite dimension. -/
lemma unitary_mul_conjTranspose {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1) :
    U * Uᴴ = 1 := by
  have hdet : IsUnit U.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 : (Uᴴ * U).det = 1 := by rw [hU, Matrix.det_one]
    rw [Matrix.det_mul, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hinv : Uᴴ = U⁻¹ := by
    calc Uᴴ = Uᴴ * 1 := (Matrix.mul_one _).symm
      _ = Uᴴ * (U * U⁻¹) := by rw [Matrix.mul_nonsing_inv U hdet]
      _ = (Uᴴ * U) * U⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = U⁻¹ := by rw [hU, Matrix.one_mul]
  rw [hinv]
  exact Matrix.mul_nonsing_inv U hdet

/-- Frobenius norm squared of a complex matrix equals `(Mᴴ * M).trace.re`. -/
lemma frobenius_sq_eq_trace_re {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 = (Mᴴ * M).trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  have h1 : ∀ j : Fin n, (Matrix.diag (Mᴴ * M) j).re = ∑ i : Fin n, ‖M i j‖ ^ 2 := fun j => by
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul']
    norm_cast
  simp_rw [h1]
  exact Finset.sum_comm

/-- Unitary similarity preserves Frobenius norm squared. -/
lemma frobenius_sq_unitary_conj {n : ℕ} (M U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1) :
    ∑ i : Fin n, ∑ j : Fin n, ‖(Uᴴ * M * U) i j‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
  have hU' : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  rw [frobenius_sq_eq_trace_re, frobenius_sq_eq_trace_re]
  congr 1
  have h1 : (Uᴴ * M * U)ᴴ * (Uᴴ * M * U) = Uᴴ * (Mᴴ * M) * U := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Uᴴ * (Mᴴ * U) * (Uᴴ * M * U)
        = Uᴴ * Mᴴ * (U * Uᴴ) * M * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * Mᴴ * 1 * M * U := by rw [hU']
      _ = Uᴴ * (Mᴴ * M) * U := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_cycle, hU', Matrix.one_mul]

/-- **Schur's Inequality:** `∑ i, ‖T i i‖^2 ≤ ‖M‖_F^2`. -/
theorem schur_frobenius_le {n : ℕ} {M U T : Matrix (Fin n) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) (hUMU : Uᴴ * M * U = T) :
    ∑ i : Fin n, ‖T i i‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
  rw [← frobenius_sq_unitary_conj M U hU, hUMU]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Finset.single_le_sum (f := fun j : Fin n => ‖T i j‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- **Schur's Inequality on `M⁻¹`:** if `M * N = 1`, then every Schur diagonal entry `T i i ≠ 0`
    and `∑ i, (‖T i i‖^2)⁻¹ ≤ ‖N‖_F^2`. -/
theorem schur_inv_frobenius_le {n : ℕ} {M N U T : Matrix (Fin n) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) (hT : IsUpperTri T) (hUMU : Uᴴ * M * U = T) (hMN : M * N = 1) :
    (∀ i : Fin n, T i i ≠ 0) ∧
    ∑ i : Fin n, (‖T i i‖ ^ 2)⁻¹ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖N i j‖ ^ 2 := by
  have hU' : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  let S : Matrix (Fin n) (Fin n) ℂ := Uᴴ * N * U
  have hTS : T * S = 1 := by
    rw [← hUMU]; dsimp only [S]
    calc Uᴴ * M * U * (Uᴴ * N * U)
        = Uᴴ * M * (U * Uᴴ) * N * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (M * N) * U := by rw [hU']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Uᴴ * U := by rw [hMN, Matrix.mul_one]
      _ = 1 := hU
  obtain ⟨hdiag_ne, _, hS_diag⟩ := isUpperTri_inv hT hTS
  refine ⟨hdiag_ne, ?_⟩
  have hle := schur_frobenius_le hU (rfl : Uᴴ * N * U = S)
  have hdiag_norm : ∀ i : Fin n, ‖S i i‖ ^ 2 = (‖T i i‖ ^ 2)⁻¹ := fun i => by
    rw [hS_diag i, norm_inv, inv_pow]
  have hsum : ∑ i : Fin n, ‖S i i‖ ^ 2 = ∑ i : Fin n, (‖T i i‖ ^ 2)⁻¹ :=
    Finset.sum_congr rfl fun i _ => hdiag_norm i
  linarith

/-- Exact trace power sum formula from Complex Schur: `(M ^ k).trace = ∑ i, (T i i) ^ k`. -/
theorem trace_pow_eq_sum_diag {n : ℕ} {M U T : Matrix (Fin n) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) (hT : IsUpperTri T) (hUMU : Uᴴ * M * U = T) (k : ℕ) :
    (M ^ k).trace = ∑ i : Fin n, (T i i) ^ k := by
  have hU' : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  have hpow : Uᴴ * M ^ k * U = T ^ k := by
    induction k with
    | zero => simp [hU]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih, ← hUMU]
      calc Uᴴ * (M ^ k * M) * U
          = Uᴴ * M ^ k * (U * Uᴴ) * M * U := by rw [hU']; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = Uᴴ * M ^ k * U * (Uᴴ * M * U) := by simp only [Matrix.mul_assoc]
  have htr : (T ^ k).trace = (M ^ k).trace := by
    rw [← hpow, Matrix.trace_mul_cycle, hU', Matrix.one_mul]
  rw [← htr, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.diag_apply]; exact (isUpperTri_pow hT k).2 i

/-- Characteristic polynomial of `M` equals `∏ i, (X - C (T i i))`. -/
theorem charpoly_eq_prod_diag {n : ℕ} {M U T : Matrix (Fin n) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) (hT : IsUpperTri T) (hUMU : Uᴴ * M * U = T) :
    M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (T i i)) := by
  have hU' : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  have hchar_eq : T.charpoly = M.charpoly := by
    rw [← hUMU, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  rw [← hchar_eq, Matrix.charpoly]
  have hctri : (Matrix.charmatrix T).BlockTriangular id := by
    intro i j hji
    have hne : i ≠ j := ne_of_gt hji
    simp [Matrix.charmatrix, hne, hT i j hji]
  rw [Matrix.det_of_isUpperTriangular hctri]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Matrix.charmatrix]

private lemma roots_prod_X_sub_C_fin {n : ℕ} (d : Fin n → ℂ) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (d i))).roots = Finset.univ.val.map d := by
  have h1 : ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i)) =
      ((Finset.univ.val.map d).map (fun a : ℂ => Polynomial.X - Polynomial.C a)).prod := by
    rw [Multiset.map_map]; rfl
  rw [h1, Polynomial.roots_multiset_prod_X_sub_C]

/-- For a real matrix `M_R`, the Complex Schur diagonal multiset is conjugate-invariant. -/
theorem real_matrix_diag_conj_invariant {n : ℕ} {M_R : Matrix (Fin n) (Fin n) ℝ}
    {U T : Matrix (Fin n) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) (hT : IsUpperTri T)
    (hUMU : Uᴴ * M_R.map Complex.ofRealHom * U = T) :
    (Finset.univ.val.map (fun i => T i i)).map (starRingEnd ℂ) =
      Finset.univ.val.map (fun i => T i i) := by
  let p : Polynomial ℂ := (M_R.map Complex.ofRealHom).charpoly
  have hp_prod : p = ∏ i : Fin n, (Polynomial.X - Polynomial.C (T i i)) :=
    charpoly_eq_prod_diag hU hT hUMU
  have hp_real : p = M_R.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map M_R Complex.ofRealHom
  have hp_conj : p.map (starRingEnd ℂ) = p := by
    rw [hp_real, Polynomial.map_map]
    congr 1
    ext x
    simp
  have hp_prod_conj : p = ∏ i : Fin n, (Polynomial.X - Polynomial.C (starRingEnd ℂ (T i i))) := by
    rw [← hp_conj, hp_prod, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => by simp
  have h1 : p.roots = Finset.univ.val.map (fun i => T i i) := by
    rw [hp_prod]; exact roots_prod_X_sub_C_fin (fun i => T i i)
  have h2 : p.roots = Finset.univ.val.map (fun i => starRingEnd ℂ (T i i)) := by
    rw [hp_prod_conj]; exact roots_prod_X_sub_C_fin (fun i => starRingEnd ℂ (T i i))
  rw [Multiset.map_map]
  exact h2.symm.trans h1

/-- Any conjugate-invariant multiset of complex numbers splits into real elements plus
    conjugate pairs `(z, conj z)`. -/
theorem multiset_conj_split :
    ∀ (s : Multiset ℂ), s.map (starRingEnd ℂ) = s →
      ∃ (reals : Multiset ℝ) (pairs : Multiset ℂ),
        s = reals.map Complex.ofReal + pairs + pairs.map (starRingEnd ℂ) := by
  intro s
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h k ih =>
    intro hconj
    by_cases hs : s = 0
    · exact ⟨0, 0, by simp [hs]⟩
    · obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hs
      by_cases him : z.im = 0
      · have hz_eq : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
        have hcz : starRingEnd ℂ z = z := by rw [← hz_eq]; simp
        have hs'_conj : (s.erase z).map (starRingEnd ℂ) = s.erase z := by
          have h1 : (z ::ₘ s.erase z).map (starRingEnd ℂ) = z ::ₘ s.erase z := by
            rw [Multiset.cons_erase hz, hconj]
          rw [Multiset.map_cons, hcz] at h1
          exact (Multiset.cons_inj_right z).mp h1
        have hcard : (s.erase z).card < k := by
          rw [← hn]; exact Multiset.card_erase_lt_of_mem hz
        obtain ⟨reals, pairs, hsp⟩ := ih (s.erase z).card hcard (s.erase z) rfl hs'_conj
        refine ⟨z.re ::ₘ reals, pairs, ?_⟩
        rw [Multiset.map_cons, hz_eq, Multiset.cons_add, Multiset.cons_add, ← hsp]
        exact (Multiset.cons_erase hz).symm
      · have hcz_ne : starRingEnd ℂ z ≠ z := by
          intro h
          have hi := congrArg Complex.im h
          simp at hi
          exact him (by linarith)
        have hcz_mem : starRingEnd ℂ z ∈ s := by
          rw [← hconj]; exact Multiset.mem_map_of_mem _ hz
        have hcz_mem' : starRingEnd ℂ z ∈ s.erase z :=
          (Multiset.mem_erase_of_ne hcz_ne).mpr hcz_mem
        let s' : Multiset ℂ := (s.erase z).erase (starRingEnd ℂ z)
        have hs_eq : s = z ::ₘ (starRingEnd ℂ z ::ₘ s') := by
          dsimp [s']
          rw [Multiset.cons_erase hcz_mem', Multiset.cons_erase hz]
        have hs'_conj : s'.map (starRingEnd ℂ) = s' := by
          have h1 : (z ::ₘ (starRingEnd ℂ z ::ₘ s')).map (starRingEnd ℂ) =
              z ::ₘ (starRingEnd ℂ z ::ₘ s') := by rw [← hs_eq, hconj]
          simp only [Multiset.map_cons, RingHomCompTriple.comp_apply] at h1
          rw [Multiset.cons_swap] at h1
          exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp h1)
        have hcard : s'.card < k := by
          have h2 : s.card = s'.card + 2 := by rw [hs_eq]; simp
          omega
        obtain ⟨reals, pairs, hsp⟩ := ih s'.card hcard s' rfl hs'_conj
        refine ⟨reals, z ::ₘ pairs, ?_⟩
        rw [hs_eq, hsp]
        simp only [Multiset.map_cons, Multiset.add_cons, Multiset.cons_add]
        rw [Multiset.cons_swap]

end ComplexSchur

namespace EllipsoidSpectral

open scoped BigOperators Matrix

/-- **Automatic In-Regularity from Out-Regularity + Critical PSD:**
    On any real `m × m` matrix `A` (`m = q * r`, `q ≥ 2`, `r ≥ 1`) with all row sums `= r`
    and `M̃_{Φ_{q₀}}(A) ⪰ 0` at `q₀ = (m - 1) / r`, EVERY column sum automatically equals `r`. -/
theorem outRegular_psd_implies_inRegular {m q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (hm : m = q * r)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hrow : ∀ i : Fin m, ∑ j : Fin m, A i j = (r : ℝ))
    (hM_psd : ∀ x : Fin m → ℝ,
      let q0 : ℝ := ((m : ℝ) - 1) / (r : ℝ)
      0 ≤ q0 ^ 2 * ((∑ i, (∑ j, A i j * x j) ^ 2) - (∑ i, ∑ j, A i j * x j) ^ 2 / ((m : ℝ) - 1)) +
        (∑ i, x i) ^ 2 - ∑ i, (x i) ^ 2) :
    ∀ j₀ : Fin m, ∑ i : Fin m, A i j₀ = (r : ℝ) := by
  have hm2 : 2 ≤ m := by nlinarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  set q0 : ℝ := ((m : ℝ) - 1) / (r : ℝ)
  have hlin_zero : ∀ a b : ℝ, (∀ ε : ℝ, 0 ≤ a * ε + b * ε ^ 2) → a = 0 := by
    intro a b h
    by_contra ha
    let c : ℝ := |b| + 1
    have hc : 0 < c := by dsimp [c]; linarith [abs_nonneg b]
    have hε := h (-a / (2 * c))
    have hb_le : b ≤ c := by dsimp [c]; linarith [le_abs_self b]
    have hsq_nn : 0 ≤ (-a / (2 * c)) ^ 2 := sq_nonneg _
    have h1 : a * (-a / (2 * c)) + b * (-a / (2 * c)) ^ 2 ≤
        a * (-a / (2 * c)) + c * (-a / (2 * c)) ^ 2 := by nlinarith
    have h2 : a * (-a / (2 * c)) + c * (-a / (2 * c)) ^ 2 = -(a ^ 2) / (4 * c) := by
      field_simp [hc.ne']; ring
    have hneg : -(a ^ 2) / (4 * c) < 0 := by
      have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      rw [neg_div]; exact neg_lt_zero.mpr (div_pos ha2 (by linarith))
    linarith
  intro j₀
  set c_j : ℝ := ∑ i : Fin m, A i j₀
  have hquad_eps : ∀ ε : ℝ,
      0 ≤ (2 * (((m : ℝ) - 1) - q0 * c_j)) * ε +
        (q0 ^ 2 * ((∑ i : Fin m, (A i j₀) ^ 2) - c_j ^ 2 / ((m : ℝ) - 1))) * ε ^ 2 := by
    intro ε
    let x : Fin m → ℝ := fun j => 1 + if j = j₀ then ε else 0
    have h := hM_psd x
    dsimp only at h
    have hAx : ∀ i : Fin m, ∑ j : Fin m, A i j * x j = (r : ℝ) + ε * A i j₀ := fun i => by
      have h1 : ∀ j, A i j * x j = A i j + if j = j₀ then A i j * ε else 0 := fun j => by
        dsimp [x]; split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib, hrow i]
      rw [Finset.sum_ite_eq' Finset.univ j₀ (fun j => A i j * ε)]
      simp [mul_comm]
    have hsum_Ax : ∑ i : Fin m, ∑ j : Fin m, A i j * x j = (m : ℝ) * (r : ℝ) + ε * c_j := by
      simp_rw [hAx, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]; dsimp only [c_j]
    have hsum_Ax2 : ∑ i : Fin m, (∑ j : Fin m, A i j * x j) ^ 2 =
        (m : ℝ) * (r : ℝ) ^ 2 + 2 * (r : ℝ) * c_j * ε + (∑ i : Fin m, (A i j₀) ^ 2) * ε ^ 2 := by
      have h1 : ∀ i, (∑ j, A i j * x j) ^ 2 =
          (r : ℝ) ^ 2 + (2 * (r : ℝ) * ε) * A i j₀ + (A i j₀) ^ 2 * ε ^ 2 := fun i => by
        rw [hAx i]; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      dsimp only [c_j]; ring
    have hsum_x : ∑ i : Fin m, x i = (m : ℝ) + ε := by
      dsimp only [x]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Finset.sum_ite_eq' Finset.univ j₀ (fun _ => ε)]
      simp
    have hsum_x2 : ∑ i : Fin m, (x i) ^ 2 = (m : ℝ) + 2 * ε + ε ^ 2 := by
      have h1 : ∀ i, (x i) ^ 2 = 1 + if i = j₀ then 2 * ε + ε ^ 2 else 0 := fun i => by
        dsimp [x]; split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Finset.sum_ite_eq' Finset.univ j₀ (fun _ => 2 * ε + ε ^ 2)]
      simp [add_assoc]
    rw [hsum_Ax2, hsum_Ax, hsum_x, hsum_x2] at h
    have hexact :
        q0 ^ 2 * ((m : ℝ) * (r : ℝ) ^ 2 + 2 * (r : ℝ) * c_j * ε + (∑ i : Fin m, (A i j₀) ^ 2) * ε ^ 2 -
            ((m : ℝ) * (r : ℝ) + ε * c_j) ^ 2 / ((m : ℝ) - 1)) +
          ((m : ℝ) + ε) ^ 2 - ((m : ℝ) + 2 * ε + ε ^ 2) =
        (2 * (((m : ℝ) - 1) - q0 * c_j)) * ε +
          (q0 ^ 2 * ((∑ i : Fin m, (A i j₀) ^ 2) - c_j ^ 2 / ((m : ℝ) - 1))) * ε ^ 2 := by
      dsimp only [q0]
      field_simp [hr_pos.ne', hm1_pos.ne']
      ring
    linarith
  have h0 := hlin_zero _ _ hquad_eps
  have hq0_eq : q0 * c_j = (m : ℝ) - 1 := by linarith
  have h1 : ((m : ℝ) - 1) * c_j = ((m : ℝ) - 1) * (r : ℝ) := by
    dsimp [q0] at hq0_eq
    have := (div_mul_eq_mul_div _ _ _).symm.trans hq0_eq
    rw [div_eq_iff hr_pos.ne'] at this
    linarith
  exact mul_left_cancel₀ hm1_pos.ne' h1

private lemma diregular_ker_eq_span_allq {m q r : ℕ} (hq : 3 ≤ q) (hm : m = q * r) (hr : 1 ≤ r)
    (A M : Matrix (Fin m) (Fin m) ℝ) (hM_herm : M.IsHermitian)
    (hA01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hrow : ∀ i, ∑ j, A i j = (r : ℝ)) (hcol : ∀ j, ∑ i, A i j = (r : ℝ))
    {q0 c γ : ℝ} (hq0_eq : q0 = ((m : ℝ) - 1) / (r : ℝ)) (hγ_pos : 0 < γ)
    (hM_quad : ∀ x : Fin m → ℝ, ∑ i, ∑ j, x i * M i j * x j =
      q0 ^ 2 * ((∑ i, (∑ j, A i j * x j) ^ 2) - (∑ i, ∑ j, A i j * x j) ^ 2 / ((m : ℝ) - 1)) +
        (∑ i, x i) ^ 2 - ∑ i, (x i) ^ 2)
    (hM_psd : ∀ x : Fin m → ℝ, 0 ≤ ∑ i, ∑ j, x i * M i j * x j)
    (hsub_match : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ c * (∑ i, ∑ j, y i * M i j * y j) + γ * ((∑ u, (y u) ^ 2) - (∑ u, y u) ^ 2)) :
    ∀ x : Fin m → ℝ, (∑ i, ∑ j, x i * M i j * x j = 0) ↔ ∃ a : ℝ, ∀ u, x u = a * (1 / (m : ℝ)) := by
  have hm3 : 3 ≤ m := by nlinarith
  have hm_eq : (m : ℝ) = (q : ℝ) * (r : ℝ) := by exact_mod_cast hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    linarith
  have hq0_pos : 0 < q0 := by rw [hq0_eq]; exact div_pos hm1_pos hr_pos
  have hM1 : ∑ i, ∑ j, (1 : ℝ) * M i j * (1 : ℝ) = 0 := by
    rw [hM_quad (fun _ => 1)]
    have hAx1 : ∀ i, ∑ j, A i j * (1 : ℝ) = (r : ℝ) := fun i => by simp [hrow i]
    simp_rw [hAx1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow, mul_one]
    rw [hq0_eq]; field_simp [hm1_pos.ne', hr_pos.ne']; ring
  intro x; constructor
  · intro hx0
    by_contra hnot
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    obtain ⟨v₀, _, hv₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) x Finset.univ_nonempty
    let y : Fin m → ℝ := fun u => x v₀ - x u
    have hyv0 : y v₀ = 0 := sub_self _
    have hy_nn : ∀ u, 0 ≤ y u := fun u => sub_nonneg.mpr (hv₀ u (Finset.mem_univ u))
    have hy_not0 : ∃ u₁, 0 < y u₁ := by
      by_contra hall; push Not at hall
      apply hnot; refine ⟨(m : ℝ) * x v₀, fun u => ?_⟩
      have hle1 := hall u; have hle2 := hy_nn u
      have heq : x u = x v₀ := by dsimp [y] at hle1 hle2; linarith
      field_simp [hm_pos.ne']; linarith
    obtain ⟨u₁, hu₁⟩ := hy_not0
    have hexp : ∀ t : ℝ, ∑ i, ∑ j, (x v₀ + t * x i) * M i j * (x v₀ + t * x j) =
        (x v₀) ^ 2 * (∑ i, ∑ j, (1 : ℝ) * M i j * 1) +
        2 * x v₀ * t * (∑ i, ∑ j, (1 : ℝ) * M i j * x j) +
        t ^ 2 * (∑ i, ∑ j, x i * M i j * x j) := fun t => by
      have ht : ∀ i j, (x v₀ + t * x i) * M i j * (x v₀ + t * x j) =
          (x v₀) ^ 2 * ((1 : ℝ) * M i j * 1) +
          (x v₀ * t) * ((1 : ℝ) * M i j * x j) +
          (x v₀ * t) * (x i * M i j * 1) +
          t ^ 2 * (x i * M i j * x j) := fun i j => by ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsym : ∑ i, ∑ j, x i * M i j * (1 : ℝ) = ∑ i, ∑ j, (1 : ℝ) * M i j * x j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have h := congrFun (congrFun hM_herm j) i
        simp only [Matrix.conjTranspose_apply, star_trivial] at h
        rw [h]; ring
      rw [hsym]; ring
    have hcross : x v₀ * (∑ i, ∑ j, (1 : ℝ) * M i j * x j) = 0 := by
      by_contra hne
      have h := hM_psd (fun i => x v₀ + (-1 / (2 * x v₀ * (∑ i, ∑ j, (1 : ℝ) * M i j * x j))) * x i)
      rw [hexp, hM1, hx0] at h
      have h2ne : 2 * x v₀ * (∑ i, ∑ j, (1 : ℝ) * M i j * x j) ≠ 0 := by intro hz; apply hne; linarith
      have hmul : 2 * x v₀ * (-1 / (2 * x v₀ * (∑ i, ∑ j, (1 : ℝ) * M i j * x j))) *
          (∑ i, ∑ j, (1 : ℝ) * M i j * x j) = -1 := by
        have h1 : 2 * x v₀ * (-1 / (2 * x v₀ * (∑ i, ∑ j, (1 : ℝ) * M i j * x j))) *
            (∑ i, ∑ j, (1 : ℝ) * M i j * x j) =
            -(2 * x v₀ * (∑ i, ∑ j, (1 : ℝ) * M i j * x j)) /
              (2 * x v₀ * (∑ i, ∑ j, (1 : ℝ) * M i j * x j)) := by ring
        rw [h1, neg_div, div_self h2ne]
      linarith
    have hMy0 : ∑ i, ∑ j, y i * M i j * y j = 0 := by
      have hy_exp := hexp (-1)
      have heq_y : ∀ i j, (x v₀ + (-1 : ℝ) * x i) * M i j * (x v₀ + (-1 : ℝ) * x j) =
          y i * M i j * y j := fun i j => by dsimp [y]; ring
      simp_rw [heq_y] at hy_exp
      rw [hy_exp, hM1, hx0]; linarith
    have hsub := hsub_match v₀ y hyv0
    rw [hMy0, mul_zero, zero_add] at hsub
    by_cases hother : ∃ u₂, u₂ ≠ u₁ ∧ 0 < y u₂
    · obtain ⟨u₂, hu₂ne, hu₂pos⟩ := hother
      have hsq : (∑ i : Fin m, y i) ^ 2 = (∑ i : Fin m, (y i) ^ 2) +
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, y i * y j := by
        rw [sq, Finset.sum_mul]
        have h1 : ∀ i, y i * ∑ j, y j = (y i) ^ 2 + ∑ j ∈ Finset.univ.erase i, y i * y j := fun i => by
          rw [Finset.mul_sum]
          have hsp := Finset.add_sum_erase Finset.univ (fun j : Fin m => y i * y j) (Finset.mem_univ i)
          linarith [sq (y i)]
        simp_rw [h1, Finset.sum_add_distrib]
      have hle1 : y u₁ * y u₂ ≤ ∑ j ∈ Finset.univ.erase u₁, y u₁ * y j :=
        Finset.single_le_sum (f := fun j : Fin m => y u₁ * y j)
          (fun j _ => mul_nonneg (hy_nn u₁) (hy_nn j))
          (Finset.mem_erase.mpr ⟨hu₂ne, Finset.mem_univ u₂⟩)
      have hle2 : (∑ j ∈ Finset.univ.erase u₁, y u₁ * y j) ≤
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, y i * y j :=
        Finset.single_le_sum (f := fun i : Fin m => ∑ j ∈ Finset.univ.erase i, y i * y j)
          (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hy_nn i) (hy_nn j))
          (Finset.mem_univ u₁)
      have hlt : ∑ u, (y u) ^ 2 < (∑ u, y u) ^ 2 := by linarith [mul_pos hu₁ hu₂pos]
      nlinarith
    · push Not at hother
      have hy_single : ∀ u, y u = if u = u₁ then y u₁ else 0 := fun u => by
        by_cases hu : u = u₁
        · simp [hu]
        · simp only [hu, ↓reduceIte]; linarith [hy_nn u, hother u hu]
      have hMy_pos : 0 < ∑ i, ∑ j, y i * M i j * y j := by
        rw [hM_quad y]
        have hAy : ∀ i, ∑ j, A i j * y j = A i u₁ * y u₁ := fun i => by
          rw [Finset.sum_eq_single u₁]
          · intro j _ hju; rw [hy_single j]; simp [hju]
          · intro h; exact absurd (Finset.mem_univ u₁) h
        have hA2 : ∀ i, (A i u₁) ^ 2 = A i u₁ := fun i => by
          rcases hA01 i u₁ with h0 | h1
          · rw [h0]; norm_num
          · rw [h1]; norm_num
        have hsumA2 : ∑ i, (∑ j, A i j * y j) ^ 2 = (r : ℝ) * (y u₁) ^ 2 := by
          simp_rw [hAy, mul_pow, hA2, ← Finset.sum_mul, hcol u₁]
        have hsumA : ∑ i, ∑ j, A i j * y j = (r : ℝ) * y u₁ := by
          simp_rw [hAy, ← Finset.sum_mul, hcol u₁]
        have hsy : ∑ i, y i = y u₁ := by
          rw [Finset.sum_eq_single u₁]
          · intro j _ hju; rw [hy_single j]; simp [hju]
          · intro h; exact absurd (Finset.mem_univ u₁) h
        have hsy2 : ∑ i, (y i) ^ 2 = (y u₁) ^ 2 := by
          rw [Finset.sum_eq_single u₁]
          · intro j _ hju; rw [hy_single j]; simp [hju]
          · intro h; exact absurd (Finset.mem_univ u₁) h
        rw [hsumA2, hsumA, hsy, hsy2]
        have hfact : q0 ^ 2 * ((r : ℝ) * (y u₁) ^ 2 - ((r : ℝ) * y u₁) ^ 2 / ((m : ℝ) - 1)) +
            (y u₁) ^ 2 - (y u₁) ^ 2 =
            q0 ^ 2 * ((r : ℝ) * ((m : ℝ) - 1 - (r : ℝ)) / ((m : ℝ) - 1)) * (y u₁) ^ 2 := by
          field_simp [hm1_pos.ne']; ring
        rw [hfact]
        have hm1r : 0 < (m : ℝ) - 1 - (r : ℝ) := by
          have : r + 1 < m := by nlinarith
          have : ((r + 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast this
          push_cast at this; linarith
        exact mul_pos (mul_pos (sq_pos_of_pos hq0_pos)
          (div_pos (mul_pos hr_pos hm1r) hm1_pos)) (sq_pos_of_pos hu₁)
      linarith
  · rintro ⟨a, ha⟩
    rw [hM_quad x]
    have hxa : ∀ u, x u = a / (m : ℝ) := fun u => by rw [ha u]; ring
    simp_rw [hxa]
    have hAx : ∀ i, ∑ j, A i j * (a / (m : ℝ)) = (r : ℝ) * (a / (m : ℝ)) := fun i => by
      rw [← Finset.sum_mul, hrow i]
    simp_rw [hAx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hq0_eq]; field_simp [hm_pos.ne', hm1_pos.ne', hr_pos.ne']; ring

/-- **All-`q` Reduced-Matrix Complex-Schur Spectral Package:**
    For ANY `q ≥ 3, r ≥ 1, m = q * r` and ANY `r`-out-regular `{0, 1}`-matrix `A` satisfying the
    critical uniform-weight PSD + `(m - 1)`-principal-submatrix PSD axioms (NO in-regularity
    assumed!), extracts the `m - 1` Complex-Schur eigenvalues `d : Fin (m - 1) → ℂ` of
    `B = A - (1/q) J` on `1^⊥`, satisfying:
    1. `0 < ‖d j‖` and `‖d j‖ ≤ r` (Gershgorin),
    2. `∑ ‖d j‖² ≤ (q - 1) r²` (Schur on `B`),
    3. `(1/q²) ∑ ‖d j‖⁻² < (qr - 1)/(2qr - 1)` (Schur on `B⁻¹` + Ellipsoid Harmonic Bound),
    4. `∀ k ≥ 1, ∑ (d j)^k = tr(A^k) - r^k`,
    5. Conjugate-pair invariance of the multiset `Finset.univ.val.map d`. -/
theorem reduced_B_spectral_data {m q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r) (hm : m = q * r)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hrow : ∀ i, ∑ j, A i j = (r : ℝ))
    (hM_psd : ∀ x : Fin m → ℝ,
      let q0 : ℝ := (q : ℝ) * (1 - 1 / (m : ℝ))
      0 ≤ q0 ^ 2 * ((∑ i, (∑ j, A i j * x j) ^ 2) - (∑ i, ∑ j, A i j * x j) ^ 2 / ((m : ℝ) - 1)) +
        (∑ i, x i) ^ 2 - ∑ i, (x i) ^ 2)
    (hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ (q : ℝ) ^ 2 * ((∑ i, (∑ j, A i j * y j) ^ 2) - (∑ i, ∑ j, A i j * y j) ^ 2 / ((m : ℝ) - 1)) +
        (∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2) :
    ∃ d : Fin (m - 1) → ℂ,
      (∀ j, 0 < ‖d j‖) ∧
      (∀ j, ‖d j‖ ≤ (r : ℝ)) ∧
      (∑ j, ‖d j‖ ^ 2 ≤ ((q : ℝ) - 1) * (r : ℝ) ^ 2) ∧
      ((1 / (q : ℝ) ^ 2) * ∑ j, (‖d j‖ ^ 2)⁻¹ < ((q : ℝ) * (r : ℝ) - 1) / (2 * (q : ℝ) * (r : ℝ) - 1)) ∧
      (∀ k, 1 ≤ k → ∑ j, (d j) ^ k = ((A ^ k).trace : ℂ) - ((r : ℂ) ^ k)) ∧
      ((Finset.univ.val.map d).map (starRingEnd ℂ) = Finset.univ.val.map d) := by
  have hm3 : 3 ≤ m := by nlinarith
  have hm2 : 2 ≤ m := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm_eq : (m : ℝ) = (q : ℝ) * (r : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [mul_pos hq_pos hr_pos]
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    linarith
  set q0 : ℝ := ((m : ℝ) - 1) / (r : ℝ)
  have hq0_eq' : (q : ℝ) * (1 - 1 / (m : ℝ)) = q0 := by
    dsimp [q0]; field_simp [hm_pos.ne', hr_pos.ne']; linarith
  have hM_psd' : ∀ x : Fin m → ℝ,
      0 ≤ q0 ^ 2 * ((∑ i, (∑ j, A i j * x j) ^ 2) - (∑ i, ∑ j, A i j * x j) ^ 2 / ((m : ℝ) - 1)) +
        (∑ i, x i) ^ 2 - ∑ i, (x i) ^ 2 := fun x => by
    have h := hM_psd x; dsimp only at h; rwa [hq0_eq'] at h
  -- Automatic in-regularity!
  have hcol : ∀ j : Fin m, ∑ i : Fin m, A i j = (r : ℝ) :=
    outRegular_psd_implies_inRegular (by omega) hr hm A hrow hM_psd'
  have hq0_pos : 0 < q0 := div_pos hm1_pos hr_pos
  set c : ℝ := (q : ℝ) ^ 2 / q0 ^ 2
  set γ : ℝ := (q : ℝ) ^ 2 / q0 ^ 2 - 1
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos hq_pos) (sq_pos_of_pos hq0_pos)
  have hγ_eq : γ = (2 * (m : ℝ) - 1) / ((m : ℝ) - 1) ^ 2 := by
    dsimp [γ, q0]; field_simp [hm1_pos.ne', hr_pos.ne']; nlinarith [hm_eq]
  have hγ_pos : 0 < γ := by rw [hγ_eq]; exact div_pos (by linarith) (sq_pos_of_pos hm1_pos)
  let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  let M : Matrix (Fin m) (Fin m) ℝ :=
    (q0 ^ 2) • (Aᵀ * A - ((1 / ((m : ℝ) - 1)) • (Aᵀ * J * A))) + (J - 1)
  have hMij : ∀ i j : Fin m, M i j = q0 ^ 2 * ((∑ k, A k i * A k j) - (r : ℝ) ^ 2 / ((m : ℝ) - 1)) +
      (1 - if i = j then (1 : ℝ) else 0) := fun i j => by
    simp only [M, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.of_apply, Matrix.one_apply]
    have h2 : ∑ x : Fin m, (∑ y : Fin m, A y i * 1) * A x j = (r : ℝ) ^ 2 := by
      have ht : ∀ x : Fin m, (∑ y : Fin m, A y i * (1 : ℝ)) * A x j = (r : ℝ) * A x j := fun x => by
        simp [hcol i]
      simp_rw [ht, ← Finset.mul_sum, hcol j]; ring
    rw [h2]; ring
  have hM_herm : M.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, hMij]
    have h1 : ∑ k : Fin m, A k j * A k i = ∑ k : Fin m, A k i * A k j :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h1]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hM_quad : ∀ x : Fin m → ℝ, ∑ i, ∑ j, x i * M i j * x j =
      q0 ^ 2 * ((∑ i, (∑ j, A i j * x j) ^ 2) - (∑ i, ∑ j, A i j * x j) ^ 2 / ((m : ℝ) - 1)) +
        (∑ i, x i) ^ 2 - ∑ i, (x i) ^ 2 := by
    intro x
    have hterm : ∀ i j, x i * M i j * x j =
        q0 ^ 2 * (∑ k, (A k i * x i) * (A k j * x j)) -
        (q0 ^ 2 * (r : ℝ) ^ 2 / ((m : ℝ) - 1)) * (x i * x j) +
        x i * x j - (if i = j then (x i) ^ 2 else 0) := fun i j => by
      rw [hMij i j]
      have hsum : x i * (∑ k, A k i * A k j) * x j = ∑ k, (A k i * x i) * (A k j * x j) := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have : x i * (q0 ^ 2 * (∑ k, A k i * A k i - (r : ℝ) ^ 2 / ((m : ℝ) - 1)) + (1 - 1)) * x i =
            q0 ^ 2 * (x i * (∑ k, A k i * A k i) * x i) - (q0 ^ 2 * (r : ℝ) ^ 2 / ((m : ℝ) - 1)) * (x i * x i) := by ring
        rw [this, hsum]; ring
      · simp only [hij, ↓reduceIte]
        have : x i * (q0 ^ 2 * (∑ k, A k i * A k j - (r : ℝ) ^ 2 / ((m : ℝ) - 1)) + (1 - 0)) * x j =
            q0 ^ 2 * (x i * (∑ k, A k i * A k j) * x j) - (q0 ^ 2 * (r : ℝ) ^ 2 / ((m : ℝ) - 1)) * (x i * x j) + x i * x j := by ring
        rw [this, hsum]; ring
    simp_rw [hterm]
    have hsplit : ∑ i : Fin m, ∑ j : Fin m,
        (q0 ^ 2 * (∑ k, (A k i * x i) * (A k j * x j)) -
          (q0 ^ 2 * (r : ℝ) ^ 2 / ((m : ℝ) - 1)) * (x i * x j) +
          x i * x j - (if i = j then (x i) ^ 2 else 0)) =
        q0 ^ 2 * (∑ i, ∑ j, ∑ k, (A k i * x i) * (A k j * x j)) -
        (q0 ^ 2 * (r : ℝ) ^ 2 / ((m : ℝ) - 1)) * (∑ i, ∑ j, x i * x j) +
        (∑ i, ∑ j, x i * x j) - (∑ i, ∑ j, if i = j then (x i) ^ 2 else 0) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hS1 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (A k i * x i) * (A k j * x j) =
        ∑ k : Fin m, (∑ j : Fin m, A k j * x j) ^ 2 := by
      calc ∑ i, ∑ j, ∑ k, (A k i * x i) * (A k j * x j)
          = ∑ i, ∑ k, ∑ j, (A k i * x i) * (A k j * x j) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, (A k i * x i) * (A k j * x j) := Finset.sum_comm
        _ = ∑ k, (∑ j, A k j * x j) ^ 2 := Finset.sum_congr rfl fun k _ => by
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hS2 : ∑ i : Fin m, ∑ j : Fin m, x i * x j = (∑ i : Fin m, x i) ^ 2 := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hS3 : ∑ i : Fin m, ∑ j : Fin m, (if i = j then (x i) ^ 2 else 0) = ∑ i : Fin m, (x i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hAx_sum : ∑ k : Fin m, ∑ j : Fin m, A k j * x j = (r : ℝ) * ∑ j : Fin m, x j := by
      rw [Finset.sum_comm]
      have : ∀ j, ∑ k, A k j * x j = (r : ℝ) * x j := fun j => by rw [← Finset.sum_mul, hcol j]
      simp_rw [this, ← Finset.mul_sum]
    rw [hS1, hS2, hS3, hAx_sum]; ring
  have hsub_match : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ c * (∑ i, ∑ j, y i * M i j * y j) + γ * ((∑ u, (y u) ^ 2) - (∑ u, y u) ^ 2) := by
    intro v y hyv
    have h1 := hsub_psd v y hyv
    rw [hM_quad y]
    have hq0ne : q0 ≠ 0 := hq0_pos.ne'
    have heq : c * (q0 ^ 2 * ((∑ i, (∑ j, A i j * y j) ^ 2) - (∑ i, ∑ j, A i j * y j) ^ 2 / ((m : ℝ) - 1)) +
        (∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2) + γ * ((∑ u, (y u) ^ 2) - (∑ u, y u) ^ 2) =
        (q : ℝ) ^ 2 * ((∑ i, (∑ j, A i j * y j) ^ 2) - (∑ i, ∑ j, A i j * y j) ^ 2 / ((m : ℝ) - 1)) +
        (∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2 := by
      dsimp only [c, γ]; field_simp [hq0ne]; ring
    linarith
  let w : Fin m → ℝ := fun _ => 1 / (m : ℝ)
  have hw_pos : ∀ u, 0 < w u := fun _ => one_div_pos.mpr hm_pos
  have hw_sum : ∑ u : Fin m, w u = 1 := by simp [w, hm_pos.ne']
  have hw2 : ∑ u : Fin m, (w u) ^ 2 = 1 / (m : ℝ) := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  have hker := diregular_ker_eq_span_allq hq hm hr A M hM_herm hA01 hrow hcol rfl hγ_pos
    hM_quad (fun x => by rw [hM_quad]; exact hM_psd' x) hsub_match
  obtain ⟨k₀, hk₀, hk_pos, hharm⟩ :=
    ellipsoid_harmonic_spectrum_bound hm2 M hM_herm (fun x => by rw [hM_quad]; exact hM_psd' x)
      w hw_pos hw_sum hker hc_pos hγ_pos hsub_match
  have hrhs_eq : (∑ u, (w u) ^ 2) / (γ * (1 - ∑ u, (w u) ^ 2)) =
      ((q : ℝ) * (r : ℝ) - 1) / (2 * (q : ℝ) * (r : ℝ) - 1) := by
    rw [hw2, hγ_eq, hm_eq]
    have h1 : ((q : ℝ) * (r : ℝ) - 1) ≠ 0 := by linarith
    have h2 : (2 * (q : ℝ) * (r : ℝ) - 1) ≠ 0 := by linarith
    have h3 : ((q : ℝ) * (r : ℝ)) ≠ 0 := by linarith
    field_simp [h1, h2, h3]
  rw [hrhs_eq] at hharm
  have hu_k0 : ∃ a : ℝ, ∀ v : Fin m, (hM_herm.eigenvectorBasis k₀).ofLp v = a / (m : ℝ) := by
    have h0 : ∑ i, ∑ j, (hM_herm.eigenvectorBasis k₀).ofLp i * M i j *
        (hM_herm.eigenvectorBasis k₀).ofLp j = 0 := by
      rw [basis_quad_eq M hM_herm]
      rw [Finset.sum_eq_single k₀]
      · rw [hk₀, zero_mul]
      · intro j _ hjk; rw [basis_inner_eq_dot M hM_herm k₀ j]; simp [hjk.symm]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    obtain ⟨a, ha⟩ := (hker _).mp h0
    exact ⟨a, fun v => by rw [ha v]; ring⟩
  let lam : Fin m → ℝ := fun k => c * hM_herm.eigenvalues k + γ
  have hlam_pos : ∀ k, k ≠ k₀ → 0 < lam k := fun k hk => by
    dsimp [lam]; nlinarith [hk_pos k hk, hc_pos, hγ_pos]
  let B : Matrix (Fin m) (Fin m) ℝ := A - ((1 / (q : ℝ)) • J)
  have hAJ : A * J = (r : ℝ) • J := by ext i j; simp [Matrix.mul_apply, J, hrow i]
  have hJA : J * A = (r : ℝ) • J := by ext i j; simp [Matrix.mul_apply, J, hcol j]
  have hJJ : J * J = ((q : ℝ) * (r : ℝ)) • J := by ext i j; simp [Matrix.mul_apply, J, hm_eq]
  have hBJ : B * J = 0 := by
    dsimp [B]; rw [Matrix.sub_mul, Matrix.smul_mul, hAJ, hJJ, smul_smul]
    have : (1 / (q : ℝ)) * ((q : ℝ) * (r : ℝ)) = (r : ℝ) := by field_simp [hq_pos.ne']
    rw [this, sub_self]
  have hJB : J * B = 0 := by
    dsimp [B]; rw [Matrix.mul_sub, Matrix.mul_smul, hJA, hJJ, smul_smul]
    have : (1 / (q : ℝ)) * ((q : ℝ) * (r : ℝ)) = (r : ℝ) := by field_simp [hq_pos.ne']
    rw [this, sub_self]
  have hAkJ : ∀ k : ℕ, A ^ k * J = ((r : ℝ) ^ k) • J := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, hAJ, smul_smul, pow_succ',
        mul_comm ((r : ℝ) ^ k) (r : ℝ)]
  have hBk : ∀ k : ℕ, 1 ≤ k → B ^ k = A ^ k - ((r : ℝ) ^ (k - 1) / (q : ℝ)) • J := by
    intro k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction k' with
    | zero => simp [B]
    | succ n ih =>
      have hn : 1 ≤ n + 1 := by omega
      have hprev := ih hn
      rw [pow_succ, hprev]
      dsimp only [B]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_smul, hAkJ, hJA, hJJ, smul_smul, smul_smul, smul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, J, Matrix.of_apply, mul_one,
        pow_succ, Nat.add_sub_cancel]
      field_simp [hq_pos.ne']; ring
  have htr_Bk : ∀ k : ℕ, 1 ≤ k → (B ^ k).trace = (A ^ k).trace - (r : ℝ) ^ k := by
    intro k hk
    rw [hBk k hk, Matrix.trace_sub, Matrix.trace_smul]
    have htrJ : J.trace = (q : ℝ) * (r : ℝ) := by simp [Matrix.trace, J, hm_eq]
    rw [htrJ, smul_eq_mul]
    have hk1 : (r : ℝ) ^ (k - 1) * (r : ℝ) = (r : ℝ) ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    have : (r : ℝ) ^ (k - 1) / (q : ℝ) * ((q : ℝ) * (r : ℝ)) = (r : ℝ) ^ k := by
      field_simp [hq_pos.ne']; exact hk1
    rw [this]
  set E : Finset (Fin m) := Finset.univ.erase k₀
  have hE_card : E.card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
  let e : Fin (m - 1) ≃ {k : Fin m // k ∈ E} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hE_card])).symm
  let Q : Matrix (Fin m) (Fin (m - 1)) ℝ := fun i p => (hM_herm.eigenvectorBasis (e p).1).ofLp i
  have hQTQ : Qᵀ * Q = 1 := by
    ext p₁ p₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := basis_inner_eq_dot M hM_herm (e p₁).1 (e p₂).1
    have hinj : ((e p₁).1 = (e p₂).1) ↔ (p₁ = p₂) := by
      constructor
      · intro h; exact e.injective (Subtype.ext h)
      · intro h; rw [h]
    have htr : ∀ x : Fin m, Qᵀ p₁ x * Q x p₂ =
        (hM_herm.eigenvectorBasis (e p₁).1).ofLp x * (hM_herm.eigenvectorBasis (e p₂).1).ofLp x :=
      fun x => by rw [Matrix.transpose_apply]
    simp_rw [htr]
    simpa [hinj] using h1
  obtain ⟨a₀, ha₀⟩ := hu_k0
  have ha₀_sq : (a₀ / (m : ℝ)) ^ 2 = 1 / (m : ℝ) := by
    have hnorm := basis_inner_eq_dot M hM_herm k₀ k₀
    simp only [↓reduceIte] at hnorm
    simp_rw [ha₀] at hnorm
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hnorm
    have h1 : (m : ℝ) * (a₀ / (m : ℝ)) ^ 2 = 1 := by linarith [sq (a₀ / (m : ℝ))]
    field_simp [hm_pos.ne'] at h1 ⊢; linarith
  have ha₀_ne : a₀ / (m : ℝ) ≠ 0 := by
    intro h0; rw [h0] at ha₀_sq; simp at ha₀_sq; linarith [one_div_pos.mpr hm_pos]
  have hQ_col_sum : ∀ p : Fin (m - 1), ∑ i : Fin m, Q i p = 0 := fun p => by
    have hne : k₀ ≠ (e p).1 := (Finset.mem_erase.mp (e p).2).1.symm
    have h0 := basis_inner_eq_dot M hM_herm k₀ (e p).1
    simp only [hne, ↓reduceIte] at h0
    simp_rw [ha₀, ← Finset.mul_sum] at h0
    exact (mul_eq_zero.mp h0).resolve_left ha₀_ne
  have hQQT : Q * Qᵀ = 1 - ((1 / (m : ℝ)) • J) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, J,
      Matrix.of_apply, mul_one]
    have hcomp := basis_completeness M hM_herm (fun u => if u = i then (1 : ℝ) else 0) j
    have h1 : ∀ k : Fin m, (∑ u : Fin m, (if u = i then (1 : ℝ) else 0) * (hM_herm.eigenvectorBasis k).ofLp u) =
        (hM_herm.eigenvectorBasis k).ofLp i := fun k => by
      rw [Finset.sum_eq_single i]
      · simp
      · intro u _ hui; simp [hui]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [h1] at hcomp
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun k : Fin m => (hM_herm.eigenvectorBasis k).ofLp i * (hM_herm.eigenvectorBasis k).ofLp j)
      (Finset.mem_univ k₀)
    have hbij : ∑ p : Fin (m - 1), Q i p * Qᵀ p j =
        ∑ k ∈ E, (hM_herm.eigenvectorBasis k).ofLp i * (hM_herm.eigenvectorBasis k).ofLp j := by
      have hsum_sub : ∑ k ∈ E, (hM_herm.eigenvectorBasis k).ofLp i * (hM_herm.eigenvectorBasis k).ofLp j =
          ∑ x : {k : Fin m // k ∈ E}, (hM_herm.eigenvectorBasis x.1).ofLp i * (hM_herm.eigenvectorBasis x.1).ofLp j :=
        (Finset.sum_coe_sort E _).symm
      rw [hsum_sub]
      exact Fintype.sum_equiv e _ _ fun p => rfl
    rw [hbij]
    have hk0_prod : (hM_herm.eigenvectorBasis k₀).ofLp i * (hM_herm.eigenvectorBasis k₀).ofLp j = 1 / (m : ℝ) := by
      rw [ha₀ i, ha₀ j, ← sq]; exact ha₀_sq
    have hdelta : (if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
      by_cases hij : i = j <;> simp [hij, eq_comm]
    linarith
  have hQQTB : (Q * Qᵀ) * B = B := by
    rw [hQQT, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJB, smul_zero, sub_zero]
  let B_red : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := Qᵀ * B * Q
  have hBred_pow : ∀ k : ℕ, 1 ≤ k → B_red ^ k = Qᵀ * B ^ k * Q := by
    intro k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction k' with
    | zero => simp [B_red]
    | succ n ih =>
      rw [pow_succ, ih (by omega), pow_succ]
      dsimp only [B_red]
      calc Qᵀ * B ^ (n + 1) * Q * (Qᵀ * B * Q)
          = Qᵀ * B ^ (n + 1) * ((Q * Qᵀ) * B) * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * B ^ (n + 1) * B * Q := by rw [hQQTB]
        _ = Qᵀ * (B ^ (n + 1) * B) * Q := by simp only [Matrix.mul_assoc]
  have hBred_tr : ∀ k : ℕ, 1 ≤ k → (B_red ^ k).trace = (A ^ k).trace - (r : ℝ) ^ k := fun k hk => by
    rw [hBred_pow k hk, Matrix.trace_mul_cycle, Matrix.mul_assoc]
    have h1 : Q * Qᵀ * B ^ k = B ^ k := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [pow_succ', ← Matrix.mul_assoc, hQQTB]
    rw [← Matrix.mul_assoc, h1, htr_Bk k hk]
  have hBTB : Bᵀ * B = Aᵀ * A - ((r : ℝ) / (q : ℝ)) • J := by
    dsimp only [B]
    have hJT : Jᵀ = J := by ext i j; rfl
    rw [Matrix.transpose_sub, Matrix.transpose_smul, hJT, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
    have hATJ : Aᵀ * J = (r : ℝ) • J := by
      ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply, J, hcol i]
    rw [hATJ, hJA, hJJ, smul_smul, smul_smul, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, J, Matrix.of_apply, mul_one]
    field_simp [hq_pos.ne']; ring
  have hBred_gram : B_redᵀ * B_red = Matrix.diagonal (fun p : Fin (m - 1) => (lam (e p).1 + 1) / (q : ℝ) ^ 2) := by
    have h1 : B_redᵀ * B_red = Qᵀ * (Bᵀ * B) * Q := by
      dsimp only [B_red]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc Qᵀ * (Bᵀ * Q) * (Qᵀ * B * Q)
          = Qᵀ * Bᵀ * ((Q * Qᵀ) * B) * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * (Bᵀ * B) * Q := by rw [hQQTB]; simp only [Matrix.mul_assoc]
    rw [h1]
    ext p₁ p₂
    rw [Matrix.diagonal_apply]
    have hcol_eig : ∀ i : Fin m, ((Bᵀ * B) * Q) i p₂ = ((lam (e p₂).1 + 1) / (q : ℝ) ^ 2) * Q i p₂ := by
      intro i
      have hMeig := congrFun (hM_herm.mulVec_eigenvectorBasis (e p₂).1) i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hMeig
      have hMQ : ∑ j : Fin m, M i j * Q j p₂ = q0 ^ 2 * ((Aᵀ * A) * Q) i p₂ - Q i p₂ := by
        have hpt : ∀ j : Fin m, M i j * Q j p₂ =
            q0 ^ 2 * ((∑ k : Fin m, A k i * A k j) * Q j p₂) +
            (1 - q0 ^ 2 * (r : ℝ) ^ 2 / ((m : ℝ) - 1)) * Q j p₂ -
            (if i = j then Q j p₂ else 0) := fun j => by
          rw [hMij i j]; by_cases hij : i = j <;> simp [hij] <;> ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hQ_col_sum p₂,
          mul_zero, add_zero]
        have hdiag : ∑ j : Fin m, (if i = j then Q j p₂ else 0) = Q i p₂ := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji.symm]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hAA : ∑ j : Fin m, (∑ k : Fin m, A k i * A k j) * Q j p₂ = ((Aᵀ * A) * Q) i p₂ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_apply]; rfl
        rw [hdiag, hAA]
      have hJQ0 : (J * Q) i p₂ = 0 := by
        rw [Matrix.mul_apply]; simp [J, hQ_col_sum p₂]
      have hBQ : ((Bᵀ * B) * Q) i p₂ = ((Aᵀ * A) * Q) i p₂ := by
        rw [hBTB, Matrix.sub_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, hJQ0,
          smul_zero, sub_zero]
      have hlam_rel : (lam (e p₂).1 + 1) / (q : ℝ) ^ 2 = (hM_herm.eigenvalues (e p₂).1 + 1) / q0 ^ 2 := by
        dsimp only [lam, c, γ]; field_simp [hq_pos.ne', hq0_pos.ne']; ring
      rw [hlam_rel, hBQ]
      have hMeig' : ∑ j : Fin m, M i j * Q j p₂ = hM_herm.eigenvalues (e p₂).1 * Q i p₂ := hMeig
      rw [hMQ] at hMeig'
      field_simp [hq0_pos.ne']
      linarith
    calc (Qᵀ * (Bᵀ * B) * Q) p₁ p₂
        = (Qᵀ * ((Bᵀ * B) * Q)) p₁ p₂ := by rw [Matrix.mul_assoc]
      _ = ∑ i : Fin m, Qᵀ p₁ i * ((Bᵀ * B) * Q) i p₂ := by rw [Matrix.mul_apply]
      _ = ∑ i : Fin m, Qᵀ p₁ i * (((lam (e p₂).1 + 1) / (q : ℝ) ^ 2) * Q i p₂) := by simp_rw [hcol_eig]
      _ = ((lam (e p₂).1 + 1) / (q : ℝ) ^ 2) * (Qᵀ * Q) p₁ p₂ := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = if p₁ = p₂ then (lam (e p₁).1 + 1) / (q : ℝ) ^ 2 else 0 := by
          rw [hQTQ, Matrix.one_apply]
          by_cases h12 : p₁ = p₂
          · subst h12; simp
          · simp [h12]
  have hBred_frob : ∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (B_red p₁ p₂) ^ 2 =
      ((q : ℝ) - 1) * (r : ℝ) ^ 2 := by
    have hf1 : ∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (B_red p₁ p₂) ^ 2 = (B_redᵀ * B_red).trace := by
      rw [Matrix.trace]
      have : ∀ p₂ : Fin (m - 1), Matrix.diag (B_redᵀ * B_red) p₂ = ∑ p₁ : Fin (m - 1), (B_red p₁ p₂) ^ 2 := fun p₂ => by
        rw [Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun p₁ _ => by rw [Matrix.transpose_apply]; ring
      simp_rw [this]; exact Finset.sum_comm
    have hf2 : (B_redᵀ * B_red).trace = (Bᵀ * B).trace := by
      have h1 : B_redᵀ * B_red = Qᵀ * (Bᵀ * B) * Q := by
        dsimp only [B_red]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
        calc Qᵀ * (Bᵀ * Q) * (Qᵀ * B * Q)
            = Qᵀ * Bᵀ * ((Q * Qᵀ) * B) * Q := by simp only [Matrix.mul_assoc]
          _ = Qᵀ * (Bᵀ * B) * Q := by rw [hQQTB]; simp only [Matrix.mul_assoc]
      have hQBT : Q * Qᵀ * Bᵀ = Bᵀ := by
        rw [hQQT, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
        have hJBT : J * Bᵀ = 0 := by
          have := congrArg Matrix.transpose hBJ
          have hJT : Jᵀ = J := by ext i j; rfl
          simpa [Matrix.transpose_mul, hJT] using this
        rw [hJBT, smul_zero, sub_zero]
      rw [h1, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hQBT]
    have hf3 : (Bᵀ * B).trace = ((q : ℝ) - 1) * (r : ℝ) ^ 2 := by
      rw [hBTB, Matrix.trace_sub, Matrix.trace_smul]
      have htrAA : (Aᵀ * A).trace = (q : ℝ) * (r : ℝ) ^ 2 := by
        rw [Matrix.trace]
        have hpt : ∀ j : Fin m, Matrix.diag (Aᵀ * A) j = (r : ℝ) := fun j => by
          rw [Matrix.diag_apply, Matrix.mul_apply]
          have hsqA : ∀ i, Aᵀ j i * A i j = A i j := fun i => by
            rw [Matrix.transpose_apply]
            rcases hA01 i j with ha0 | ha1
            · simp [ha0]
            · simp [ha1]
          simp_rw [hsqA]; exact hcol j
        simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm_eq]; ring
      have htrJ : J.trace = (q : ℝ) * (r : ℝ) := by simp [Matrix.trace, J, hm_eq]
      rw [htrAA, htrJ, smul_eq_mul]
      field_simp [hq_pos.ne']
    linarith
  let D_inv : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ :=
    Matrix.diagonal (fun p : Fin (m - 1) => (q : ℝ) ^ 2 / (lam (e p).1 + 1))
  let N_red : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := D_inv * B_redᵀ
  have hNB : N_red * B_red = 1 := by
    dsimp only [N_red]
    rw [Matrix.mul_assoc, hBred_gram]
    ext p₁ p₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single p₁]
    · simp only [D_inv, Matrix.diagonal_apply, ↓reduceIte]
      by_cases h12 : p₁ = p₂
      · subst h12; simp only [↓reduceIte]
        have hpos : 0 < lam (e p₁).1 + 1 := by
          have := hlam_pos (e p₁).1 (Finset.mem_erase.mp (e p₁).2).1
          linarith
        field_simp [hq_pos.ne', hpos.ne']
      · simp [h12]
    · intro k _ hkp; simp [D_inv, Matrix.diagonal_apply, hkp.symm]
    · intro h; exact absurd (Finset.mem_univ p₁) h
  have hBN : B_red * N_red = 1 := by
    have hdet : IsUnit B_red.det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      have h1 : (N_red * B_red).det = 1 := by rw [hNB, Matrix.det_one]
      rw [Matrix.det_mul, h0, mul_zero] at h1
      exact zero_ne_one h1
    have hinv : N_red = B_red⁻¹ := by
      calc N_red = N_red * 1 := (Matrix.mul_one _).symm
        _ = N_red * (B_red * B_red⁻¹) := by rw [Matrix.mul_nonsing_inv B_red hdet]
        _ = (N_red * B_red) * B_red⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = B_red⁻¹ := by rw [hNB, Matrix.one_mul]
    rw [hinv]
    exact Matrix.mul_nonsing_inv B_red hdet
  have hNred_frob : (1 / (q : ℝ) ^ 2) * (∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (N_red p₁ p₂) ^ 2) <
      ((q : ℝ) * (r : ℝ) - 1) / (2 * (q : ℝ) * (r : ℝ) - 1) := by
    have hNNT : N_red * N_redᵀ = D_inv := by
      have hNT : N_redᵀ = B_red * D_inv := by
        dsimp only [N_red]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
      rw [hNT, ← Matrix.mul_assoc, hNB, Matrix.one_mul]
    have hsum_tr : ∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (N_red p₁ p₂) ^ 2 = D_inv.trace := by
      rw [← hNNT, Matrix.trace]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p₂ _ => by rw [Matrix.transpose_apply]; ring
    have htrD : (1 / (q : ℝ) ^ 2) * D_inv.trace = ∑ k ∈ E, 1 / (lam k + 1) := by
      rw [Matrix.trace, Finset.mul_sum]
      have h1 : ∑ p : Fin (m - 1), (1 / (q : ℝ) ^ 2) * Matrix.diag D_inv p =
          ∑ p : Fin (m - 1), 1 / (lam (e p).1 + 1) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [D_inv, Matrix.diag_apply, Matrix.diagonal_apply, ↓reduceIte]
        field_simp [hq_pos.ne']
      rw [h1]
      have hsum_sub : ∑ k ∈ E, 1 / (lam k + 1) = ∑ x : {k : Fin m // k ∈ E}, 1 / (lam x.1 + 1) :=
        (Finset.sum_coe_sort E _).symm
      rw [hsum_sub]
      exact Fintype.sum_equiv e _ _ fun p => rfl
    have hE_ne : E.Nonempty := Finset.card_pos.mp (by omega)
    have hstrict : ∑ k ∈ E, 1 / (lam k + 1) < ∑ k ∈ E, 1 / lam k := by
      refine Finset.sum_lt_sum_of_nonempty hE_ne fun k hk => ?_
      have hkp : 0 < lam k := hlam_pos k (Finset.mem_erase.mp hk).1
      exact one_div_lt_one_div_of_lt hkp (by linarith)
    rw [hsum_tr, htrD]
    dsimp only [lam] at hstrict ⊢
    linarith
  let B_redC : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ := B_red.map Complex.ofRealHom
  let N_redC : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ := N_red.map Complex.ofRealHom
  obtain ⟨U, T, hU, hT, hUMU⟩ := ComplexSchur.exists_unitary_upperTriangular B_redC
  have hBNC : B_redC * N_redC = 1 := by
    have := congrArg (Matrix.map · Complex.ofRealHom) hBN
    simpa [B_redC, N_redC, Matrix.map_mul, Matrix.map_one] using this
  obtain ⟨hdiag_ne, hschur_inv⟩ := ComplexSchur.schur_inv_frobenius_le hU hT hUMU hBNC
  have hschur_fwd := ComplexSchur.schur_frobenius_le hU hUMU
  refine ⟨fun j => T j j, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; exact norm_pos_iff.mpr (hdiag_ne j)
  · intro j
    let μ : ℂ := T j j
    have hdet0 : (μ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ) - T).det = 0 := by
      have htri : (μ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ) - T).BlockTriangular id := by
        intro a b hba
        have hne : a ≠ b := ne_of_gt hba
        simp [hne, hT a b hba]
      rw [Matrix.det_of_isUpperTriangular htri]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [μ])
    obtain ⟨y, hy_ne, hy_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hTy : T *ᵥ y = μ • y := by
      have h1 : μ • y - T *ᵥ y = 0 := by
        simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hy_ker
      exact (sub_eq_zero.mp h1).symm
    let v : Fin (m - 1) → ℂ := U *ᵥ y
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hy_ne
      calc y = (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ) *ᵥ y := (Matrix.one_mulVec y).symm
        _ = (Uᴴ * U) *ᵥ y := by rw [hU]
        _ = Uᴴ *ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv0, Matrix.mulVec_zero]
    have hBv : B_redC *ᵥ v = μ • v := by
      have hU' := ComplexSchur.unitary_mul_conjTranspose hU
      calc B_redC *ᵥ v = (1 * B_redC * U) *ᵥ y := by rw [Matrix.one_mul, Matrix.mulVec_mulVec]
        _ = (U * (Uᴴ * B_redC * U)) *ᵥ y := by rw [← hU']; simp only [Matrix.mul_assoc]
        _ = U *ᵥ (T *ᵥ y) := by rw [hUMU, Matrix.mulVec_mulVec]
        _ = μ • v := by rw [hTy, Matrix.mulVec_smul]
    let QC : Matrix (Fin m) (Fin (m - 1)) ℂ := Q.map Complex.ofRealHom
    let BC : Matrix (Fin m) (Fin m) ℂ := B.map Complex.ofRealHom
    let AC : Matrix (Fin m) (Fin m) ℂ := A.map Complex.ofRealHom
    let x : Fin m → ℂ := QC *ᵥ v
    have hx_ne : x ≠ 0 := by
      intro hx0
      apply hv_ne
      have hQTQC : QCᵀ * QC = 1 := by
        have := congrArg (Matrix.map · Complex.ofRealHom) hQTQ
        simpa [QC, Matrix.map_mul, Matrix.map_one, Matrix.transpose_map] using this
      calc v = (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (QCᵀ * QC) *ᵥ v := by rw [hQTQC]
        _ = QCᵀ *ᵥ x := by dsimp only [x]; rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hx0, Matrix.mulVec_zero]
    have hx_sum : ∑ i : Fin m, x i = 0 := by
      have h1 : ∑ i : Fin m, x i = ∑ p : Fin (m - 1), (∑ i : Fin m, QC i p) * v p := by
        simp only [x, Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
      rw [h1]
      refine Finset.sum_eq_zero fun p _ => ?_
      have hqp : ∑ i : Fin m, QC i p = 0 := by
        have := congrArg (Complex.ofReal : ℝ → ℂ) (hQ_col_sum p)
        simpa [QC] using this
      rw [hqp, zero_mul]
    have hAx : AC *ᵥ x = μ • x := by
      have hQQTBC : QC * (QCᵀ * BC * QC) = BC * QC := by
        have h1 : Q * (Qᵀ * B * Q) = B * Q := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQTB]
        have := congrArg (Matrix.map · Complex.ofRealHom) h1
        simpa [QC, BC, Matrix.map_mul, Matrix.transpose_map] using this
      have hBredC_eq : B_redC = QCᵀ * BC * QC := by
        dsimp only [B_redC, B_red]
        simp [QC, BC, Matrix.map_mul, Matrix.transpose_map]
      have hBx : BC *ᵥ x = μ • x := by
        calc BC *ᵥ x = (BC * QC) *ᵥ v := by dsimp only [x]; rw [Matrix.mulVec_mulVec]
          _ = (QC * B_redC) *ᵥ v := by rw [hBredC_eq, ← hQQTBC]
          _ = QC *ᵥ (B_redC *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
          _ = μ • x := by rw [hBv, Matrix.mulVec_smul]
      have hABx : AC *ᵥ x = BC *ᵥ x := by
        ext i
        simp only [AC, BC, B, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, J, Matrix.of_apply, mul_one,
          Complex.ofRealHom_eq_coe, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_natCast, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hx_sum,
          mul_zero, sub_zero]
      rw [hABx, hBx]
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) (fun i => ‖x i‖) Finset.univ_nonempty
    have hxi0_pos : 0 < ‖x i₀‖ := by
      by_contra hle; push Not at hle
      apply hx_ne; ext i
      have h1 := hi₀ i (Finset.mem_univ i)
      exact norm_eq_zero.mp (le_antisymm (h1.trans hle) (norm_nonneg _))
    have hrow_eq := congrFun hAx i₀
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow_eq
    have hnorm_le : ‖μ‖ * ‖x i₀‖ ≤ (r : ℝ) * ‖x i₀‖ := by
      calc ‖μ‖ * ‖x i₀‖ = ‖μ * x i₀‖ := (norm_mul μ (x i₀)).symm
        _ = ‖∑ k : Fin m, AC i₀ k * x k‖ := by rw [hrow_eq]
        _ ≤ ∑ k : Fin m, ‖AC i₀ k * x k‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin m, A i₀ k * ‖x i₀‖ := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hAnn : 0 ≤ A i₀ k := by rcases hA01 i₀ k with h | h <;> linarith
            rw [norm_mul]
            have hAC : ‖AC i₀ k‖ = A i₀ k := by
              simp [AC, Complex.norm_real, Real.norm_of_nonneg hAnn]
            rw [hAC]
            exact mul_le_mul_of_nonneg_left (hi₀ k (Finset.mem_univ k)) hAnn
        _ = (r : ℝ) * ‖x i₀‖ := by rw [← Finset.sum_mul, hrow i₀]
    exact le_of_mul_le_mul_right hnorm_le hxi0_pos
  · have hf : ∑ i : Fin (m - 1), ∑ j : Fin (m - 1), ‖B_redC i j‖ ^ 2 =
        ∑ i : Fin (m - 1), ∑ j : Fin (m - 1), (B_red i j) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [B_redC, Complex.norm_real]
    linarith
  · have hf : ∑ i : Fin (m - 1), ∑ j : Fin (m - 1), ‖N_redC i j‖ ^ 2 =
        ∑ i : Fin (m - 1), ∑ j : Fin (m - 1), (N_red i j) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [N_redC, Complex.norm_real]
    have hq2_nn : (0 : ℝ) ≤ 1 / (q : ℝ) ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hschur_inv hq2_nn
    rw [hf] at h1
    linarith
  · intro k hk
    rw [← ComplexSchur.trace_pow_eq_sum_diag hU hT hUMU k]
    have hpowC : ∀ n : ℕ, B_redC ^ n = (B_red ^ n).map Complex.ofRealHom := by
      intro n
      induction n with
      | zero => simp [Matrix.map_one]
      | succ n ih => rw [pow_succ, pow_succ, ih, Matrix.map_mul]
    rw [hpowC k]
    have htrC : ((B_red ^ k).map Complex.ofRealHom).trace = ((B_red ^ k).trace : ℂ) := by
      simp [Matrix.trace, Matrix.diag_apply]
    rw [htrC, hBred_tr k hk]
    push_cast; rfl
  · exact ComplexSchur.real_matrix_diag_conj_invariant hU hT hUMU

private lemma q3_complex_schur_contradiction {r : ℕ} (hr : 6 ≤ r)
    (d : Fin (3 * r - 1) → ℂ)
    (hd_pos : ∀ j, 0 < ‖d j‖)
    (hd_le : ∀ j, ‖d j‖ ≤ (r : ℝ))
    (hd_sq : ∑ j, ‖d j‖ ^ 2 ≤ 2 * (r : ℝ) ^ 2)
    (hd_inv : (1 / 9 : ℝ) * ∑ j, (‖d j‖ ^ 2)⁻¹ < (3 * (r : ℝ) - 1) / (6 * (r : ℝ) - 1))
    (hd_cube : ∑ j, (d j) ^ 3 = -((r : ℂ) ^ 3)) :
    False := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr6 : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  let t : Fin (3 * r - 1) → ℝ := fun j => ‖d j‖ / (r : ℝ)
  have ht_pos : ∀ j, 0 < t j := fun j => div_pos (hd_pos j) hr_pos
  have ht_le1 : ∀ j, t j ≤ 1 := fun j => (div_le_one hr_pos).mpr (hd_le j)
  have ht_sq : ∑ j, (t j) ^ 2 ≤ 2 := by
    have h1 : ∑ j, (t j) ^ 2 = (∑ j, ‖d j‖ ^ 2) / (r : ℝ) ^ 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by dsimp [t]; ring
    rw [h1, div_le_iff₀ (sq_pos_of_pos hr_pos)]; linarith
  have ht_cube : 1 ≤ ∑ j, (t j) ^ 3 := by
    have hnorm : (r : ℝ) ^ 3 ≤ ∑ j, ‖d j‖ ^ 3 := by
      have h1 : (r : ℝ) ^ 3 = ‖∑ j, (d j) ^ 3‖ := by
        rw [hd_cube, norm_neg, norm_pow, Complex.norm_natCast]
      rw [h1]
      calc ‖∑ j, (d j) ^ 3‖ ≤ ∑ j, ‖(d j) ^ 3‖ := norm_sum_le _ _
        _ = ∑ j, ‖d j‖ ^ 3 := Finset.sum_congr rfl fun j _ => norm_pow _ _
    have h2 : ∑ j, (t j) ^ 3 = (∑ j, ‖d j‖ ^ 3) / (r : ℝ) ^ 3 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by dsimp [t]; ring
    rw [h2, one_le_div (pow_pos hr_pos 3)]; exact hnorm
  have hsum_inv_lt : ∑ j, ((t j) ^ 2)⁻¹ < 9 * (r : ℝ) ^ 2 * ((3 * (r : ℝ) - 1) / (6 * (r : ℝ) - 1)) := by
    have h1 : ∑ j, ((t j) ^ 2)⁻¹ = (r : ℝ) ^ 2 * ∑ j, (‖d j‖ ^ 2)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
        dsimp [t]; rw [div_pow, inv_div]; ring
    rw [h1]
    have hr2_pos : 0 < 9 * (r : ℝ) ^ 2 := by positivity
    nlinarith
  set s : ℝ := Real.sqrt (3 * (r : ℝ) - 2)
  have hs2 : s ^ 2 = 3 * (r : ℝ) - 2 := Real.sq_sqrt (by linarith)
  have hs4 : 4 ≤ s := by
    have h16 : (4 : ℝ) ^ 2 ≤ 3 * (r : ℝ) - 2 := by linarith
    have := Real.sqrt_le_sqrt h16
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] at this
  have hs_pos : 0 < s := by linarith
  have h2s1_pos : 0 < 2 * s + 1 := by linarith
  set t0 : ℝ := 1 / s
  have ht0_pos : 0 < t0 := one_div_pos.mpr hs_pos
  set e : ℝ := 1 / t0 ^ 2
  set dd : ℝ := (2 + t0) / t0 ^ 3
  set B0 : ℝ := 2 * (1 + t0) ^ 2 / (t0 ^ 4 * (2 + t0))
  set A0 : ℝ := (1 + 2 * t0) * B0 - dd
  set C0 : ℝ := -(1 + 2 * t0) * e + (2 * t0 + t0 ^ 2) * dd - t0 ^ 2 * B0
  have hpt : ∀ j : Fin (3 * r - 1), C0 - A0 * (t j) ^ 2 + B0 * (t j) ^ 3 ≤ ((t j) ^ 2)⁻¹ := by
    intro j
    have htj : 0 < t j := ht_pos j
    have htj2 : 0 < (t j) ^ 2 := sq_pos_of_pos htj
    have h2t0 : 0 < 2 + t0 := by linarith
    have he_nn : 0 ≤ e := by dsimp [e]; positivity
    have hd_nn : 0 ≤ dd := by dsimp [dd]; positivity
    have hB_nn : 0 ≤ B0 := by dsimp [B0]; positivity
    have hquint : 1 - C0 * (t j) ^ 2 + A0 * (t j) ^ 4 - B0 * (t j) ^ 5 =
        (1 - t j) * (t j - t0) ^ 2 * (B0 * (t j) ^ 2 + dd * t j + e) := by
      dsimp only [C0, A0, B0, dd, e]
      field_simp [ht0_pos.ne', h2t0.ne']
      ring
    have hnonneg : 0 ≤ 1 - C0 * (t j) ^ 2 + A0 * (t j) ^ 4 - B0 * (t j) ^ 5 := by
      rw [hquint]
      have h1 : 0 ≤ 1 - t j := sub_nonneg.mpr (ht_le1 j)
      have h2 : 0 ≤ (t j - t0) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ B0 * (t j) ^ 2 + dd * t j + e := by positivity
      exact mul_nonneg (mul_nonneg h1 h2) h3
    have hmul : (C0 - A0 * (t j) ^ 2 + B0 * (t j) ^ 3) * (t j) ^ 2 ≤ 1 := by linarith
    rw [inv_eq_one_div, le_div_iff₀ htj2]
    exact hmul
  have hA0_pos : 0 < A0 := by
    have h2t0 : 0 < 2 + t0 := by linarith
    have h1 : A0 = (2 + 4 * t0 + 6 * t0 ^ 2 + 3 * t0 ^ 3) / (t0 ^ 4 * (2 + t0)) := by
      dsimp only [A0, B0, dd]; field_simp [ht0_pos.ne', h2t0.ne']; ring
    rw [h1]; positivity
  have hB0_pos : 0 < B0 := by
    have h2t0 : 0 < 2 + t0 := by linarith
    dsimp only [B0]; positivity
  have hsum_lb : ((3 * r - 1 : ℕ) : ℝ) * C0 - 2 * A0 + B0 ≤ ∑ j : Fin (3 * r - 1), ((t j) ^ 2)⁻¹ := by
    have hs1 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin (3 * r - 1)))) => hpt j
    have hexp : ∑ j : Fin (3 * r - 1), (C0 - A0 * (t j) ^ 2 + B0 * (t j) ^ 3) =
        ((3 * r - 1 : ℕ) : ℝ) * C0 - A0 * (∑ j, (t j) ^ 2) + B0 * (∑ j, (t j) ^ 3) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hexp] at hs1
    nlinarith [ht_sq, ht_cube, hA0_pos, hB0_pos]
  have hcard_eq : ((3 * r - 1 : ℕ) : ℝ) = s ^ 2 + 1 := by
    have h1 : 1 ≤ 3 * r := by omega
    rw [Nat.cast_sub h1]; push_cast; linarith [hs2]
  have hcomb_eq : ((3 * r - 1 : ℕ) : ℝ) * C0 - 2 * A0 + B0 =
      (2 * s ^ 5 - s ^ 4 - 4 * s ^ 3 - 2 * s ^ 2 + 2 * s + 1) / (2 * s + 1) := by
    rw [hcard_eq]
    dsimp only [C0, A0, B0, dd, e, t0]
    field_simp [hs_pos.ne', h2s1_pos.ne']
    ring
  have hrhs_eq : 9 * (r : ℝ) ^ 2 * ((3 * (r : ℝ) - 1) / (6 * (r : ℝ) - 1)) =
      (s ^ 2 + 2) ^ 2 * (s ^ 2 + 1) / (2 * s ^ 2 + 3) := by
    have h6 : 6 * (r : ℝ) - 1 = 2 * s ^ 2 + 3 := by linarith [hs2]
    have h3 : 3 * (r : ℝ) - 1 = s ^ 2 + 1 := by linarith [hs2]
    have h9 : 9 * (r : ℝ) ^ 2 = (s ^ 2 + 2) ^ 2 := by nlinarith [hs2]
    rw [h6, h3, h9]; ring
  have hlt_s : (2 * s ^ 5 - s ^ 4 - 4 * s ^ 3 - 2 * s ^ 2 + 2 * s + 1) / (2 * s + 1) <
      (s ^ 2 + 2) ^ 2 * (s ^ 2 + 1) / (2 * s ^ 2 + 3) := by
    linarith [hsum_lb, hsum_inv_lt, hcomb_eq, hrhs_eq]
  have h2s2_pos : 0 < 2 * s ^ 2 + 3 := by positivity
  rw [div_lt_div_iff₀ h2s1_pos h2s2_pos] at hlt_s
  set δ : ℝ := s - 4
  have hδ : 0 ≤ δ := by dsimp [δ]; linarith
  have hs_sub : s = δ + 4 := by dsimp [δ]; ring
  have hdiff : (2 * s ^ 5 - s ^ 4 - 4 * s ^ 3 - 2 * s ^ 2 + 2 * s + 1) * (2 * s ^ 2 + 3) -
      (s ^ 2 + 2) ^ 2 * (s ^ 2 + 1) * (2 * s + 1) =
      2 * δ ^ 7 + 53 * δ ^ 6 + 588 * δ ^ 5 + 3508 * δ ^ 4 + 11944 * δ ^ 3 +
        22356 * δ ^ 2 + 19230 * δ + 3383 := by
    rw [hs_sub]; ring
  have hdiff_pos : 0 < 2 * δ ^ 7 + 53 * δ ^ 6 + 588 * δ ^ 5 + 3508 * δ ^ 4 + 11944 * δ ^ 3 +
      22356 * δ ^ 2 + 19230 * δ + 3383 := by positivity
  linarith

/-- **Theorem D1 (Pure Spectral Refutation of `r`-Out-Regular `3`-Free Order `m = 3r`, ALL `r ≥ 6`, NO In-Regularity, NO Normality, NO Seymour!):**
    Strengthens `no_diregular_3r_spectral_of_r_ge_8` from `r ≥ 8` to `r ≥ 6` AND removes the
    in-regularity hypothesis `hcol` completely via Complex Schur + Schur-on-`B⁻¹` + exact quintic! -/
theorem no_outRegular_3r_spectral_of_r_ge_6 {m r : ℕ} (hm : m = 3 * r) (hr : 6 ≤ r)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hrow : ∀ i, ∑ j, A i j = (r : ℝ))
    (htr3 : (A ^ 3).trace = 0)
    (hM_psd : ∀ x : Fin m → ℝ,
      let q0 : ℝ := 3 * (1 - 1 / (m : ℝ))
      0 ≤ q0 ^ 2 * ((∑ i, (∑ j, A i j * x j) ^ 2) - (∑ i, ∑ j, A i j * x j) ^ 2 / ((m : ℝ) - 1)) +
        (∑ i, x i) ^ 2 - ∑ i, (x i) ^ 2)
    (hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ 9 * ((∑ i, (∑ j, A i j * y j) ^ 2) - (∑ i, ∑ j, A i j * y j) ^ 2 / ((m : ℝ) - 1)) +
        (∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2) :
    False := by
  subst hm
  obtain ⟨d, hd_pos, hd_le, hd_sq, hd_inv, hd_pow, _⟩ :=
    reduced_B_spectral_data (q := 3) (r := r) (le_refl 3) (by omega) rfl A hA01 hrow
      (by simpa using hM_psd) (by intro v y hyv; have h := hsub_psd v y hyv; norm_num at h ⊢; linarith)
  have hcube : ∑ j, (d j) ^ 3 = -((r : ℂ) ^ 3) := by
    have h := hd_pow 3 (by decide)
    rw [htr3] at h; simpa using h
  have hsq' : ∑ j, ‖d j‖ ^ 2 ≤ 2 * (r : ℝ) ^ 2 := by norm_num at hd_sq; linarith
  have hinv' : (1 / 9 : ℝ) * ∑ j, (‖d j‖ ^ 2)⁻¹ < (3 * (r : ℝ) - 1) / (6 * (r : ℝ) - 1) := by
    norm_num at hd_inv
    have : 2 * (3 * (r : ℝ)) - 1 = 6 * (r : ℝ) - 1 := by ring
    linarith [hd_inv, this]
  exact q3_complex_schur_contradiction hr d hd_pos hd_le hsq' hinv' hcube

private lemma multiset_cauchy_inv :
    ∀ (m : Multiset ℝ), (∀ a ∈ m, 0 < a) →
      (m.card : ℝ) ^ 2 ≤ m.sum * (m.map Inv.inv).sum := by
  intro m
  induction m using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro hpos
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have hs_pos : ∀ b ∈ s, 0 < b := fun b hb => hpos b (Multiset.mem_cons_of_mem hb)
    have hih := ih hs_pos
    have hsum_nn : 0 ≤ s.sum := Multiset.sum_nonneg fun b hb => (hs_pos b hb).le
    have hinv_nn : 0 ≤ (s.map Inv.inv).sum :=
      Multiset.sum_nonneg fun y hy => by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hy
        exact inv_nonneg.mpr (hs_pos b hb).le
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.sum_cons, Multiset.map_cons]
    have hcross : 2 * (s.card : ℝ) ≤ a * (s.map Inv.inv).sum + a⁻¹ * s.sum := by
      have hsq : 0 ≤ (Real.sqrt (a * (s.map Inv.inv).sum) - Real.sqrt (a⁻¹ * s.sum)) ^ 2 := sq_nonneg _
      have h1 : 0 ≤ a * (s.map Inv.inv).sum := mul_nonneg ha.le hinv_nn
      have h2 : 0 ≤ a⁻¹ * s.sum := mul_nonneg (inv_nonneg.mpr ha.le) hsum_nn
      have hmul : Real.sqrt (a * (s.map Inv.inv).sum) * Real.sqrt (a⁻¹ * s.sum) =
          Real.sqrt (s.sum * (s.map Inv.inv).sum) := by
        rw [← Real.sqrt_mul h1]
        congr 1
        have : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
        calc a * (s.map Inv.inv).sum * (a⁻¹ * s.sum)
            = (a * a⁻¹) * (s.sum * (s.map Inv.inv).sum) := by ring
          _ = s.sum * (s.map Inv.inv).sum := by rw [this, one_mul]
      have hle_sqrt : (s.card : ℝ) ≤ Real.sqrt (s.sum * (s.map Inv.inv).sum) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg s.card)]
        exact Real.sqrt_le_sqrt hih
      have hexp : (Real.sqrt (a * (s.map Inv.inv).sum) - Real.sqrt (a⁻¹ * s.sum)) ^ 2 =
          a * (s.map Inv.inv).sum + a⁻¹ * s.sum - 2 * Real.sqrt (s.sum * (s.map Inv.inv).sum) := by
        rw [sub_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, mul_assoc, hmul]; ring
      linarith
    have haa : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
    have hexp2 : (a + s.sum) * (a⁻¹ + (s.map Inv.inv).sum) =
        1 + (a * (s.map Inv.inv).sum + a⁻¹ * s.sum) + s.sum * (s.map Inv.inv).sum := by
      calc (a + s.sum) * (a⁻¹ + (s.map Inv.inv).sum)
          = a * a⁻¹ + (a * (s.map Inv.inv).sum + a⁻¹ * s.sum) + s.sum * (s.map Inv.inv).sum := by ring
        _ = 1 + (a * (s.map Inv.inv).sum + a⁻¹ * s.sum) + s.sum * (s.map Inv.inv).sum := by rw [haa]
    nlinarith

private lemma q4_complex_schur_contradiction {r : ℕ} (hr : 8 ≤ r)
    (d : Fin (4 * r - 1) → ℂ)
    (hd_pos : ∀ j, 0 < ‖d j‖)
    (hd_le : ∀ j, ‖d j‖ ≤ (r : ℝ))
    (hd_sq : ∑ j, ‖d j‖ ^ 2 ≤ 3 * (r : ℝ) ^ 2)
    (hd_inv : (1 / 16 : ℝ) * ∑ j, (‖d j‖ ^ 2)⁻¹ < (4 * (r : ℝ) - 1) / (8 * (r : ℝ) - 1))
    (hd_fourth : ∑ j, (d j) ^ 4 = -((r : ℂ) ^ 4))
    (hd_conj : (Finset.univ.val.map d).map (starRingEnd ℂ) = Finset.univ.val.map d) :
    False := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := sq_pos_of_pos hr_pos
  have hr4_pos : (0 : ℝ) < (r : ℝ) ^ 4 := pow_pos hr_pos 4
  have hr8 : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h8r1_pos : (0 : ℝ) < 8 * (r : ℝ) - 1 := by linarith
  set s : Multiset ℂ := Finset.univ.val.map d
  obtain ⟨reals, pairs, hs_eq⟩ := ComplexSchur.multiset_conj_split s hd_conj
  have hmem_s : ∀ z ∈ s, 0 < ‖z‖ ∧ ‖z‖ ≤ (r : ℝ) := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hz
    exact ⟨hd_pos j, hd_le j⟩
  have hreals_mem : ∀ x ∈ reals, 0 < |x| ∧ |x| ≤ (r : ℝ) := by
    intro x hx
    have hzx : (x : ℂ) ∈ s := by
      rw [hs_eq]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ hx))))
    simpa [Complex.norm_real] using hmem_s (x : ℂ) hzx
  have hpairs_mem : ∀ z ∈ pairs, 0 < ‖z‖ ∧ ‖z‖ ≤ (r : ℝ) := by
    intro z hz
    have hzs : z ∈ s := by
      rw [hs_eq]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hz)))
    exact hmem_s z hzs
  have hcard : reals.card + 2 * pairs.card = 4 * r - 1 := by
    have h1 : s.card = 4 * r - 1 := by simp [s]
    have h2 : s.card = reals.card + pairs.card + pairs.card := by
      rw [hs_eq]; simp
    omega
  have hsum_s : ∀ (f : ℂ → ℝ), (∑ j : Fin (4 * r - 1), f (d j)) =
      (reals.map (fun x : ℝ => f (x : ℂ))).sum +
      (pairs.map (fun z => f z + f (starRingEnd ℂ z))).sum := by
    intro f
    have h1 : (∑ j : Fin (4 * r - 1), f (d j)) = (s.map f).sum := by
      change (Finset.univ.val.map (f ∘ d)).sum = (s.map f).sum
      dsimp only [s]; rw [Multiset.map_map]
    rw [h1, hs_eq, Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add,
      Multiset.map_map, Multiset.map_map]
    have h2 : (pairs.map f).sum + (pairs.map (f ∘ starRingEnd ℂ)).sum =
        (pairs.map (fun z => f z + f (starRingEnd ℂ z))).sum := by
      clear hs_eq hd_conj hcard hreals_mem hpairs_mem hmem_s
      induction pairs using Multiset.induction_on with
      | empty => simp
      | cons a p ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Function.comp_apply]
        change (p.map f).sum + (p.map (fun x => f (starRingEnd ℂ x))).sum = _ at ih
        linarith
    rw [add_assoc, h2]; rfl
  let af : ℝ → ℝ := fun x => x ^ 2 / (r : ℝ) ^ 2
  let uf : ℂ → ℝ := fun z => 2 * ‖z‖ ^ 2 / (r : ℝ) ^ 2
  have ha_pos : ∀ x ∈ reals, 0 < af x := fun x hx => by
    have hx0 : x ≠ 0 := abs_pos.mp (hreals_mem x hx).1
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
    dsimp [af]; positivity
  have hu_pos : ∀ z ∈ pairs, 0 < uf z := fun z hz => by
    have := (hpairs_mem z hz).1
    dsimp [uf]; positivity
  have hu_le2 : ∀ z ∈ pairs, uf z ≤ 2 := fun z hz => by
    have h1 := (hpairs_mem z hz).2
    have h2 : ‖z‖ ^ 2 ≤ (r : ℝ) ^ 2 := by nlinarith [norm_nonneg z]
    dsimp [uf]; rw [div_le_iff₀ hr2_pos]; linarith
  have hsum_au : (reals.map af).sum + (pairs.map uf).sum ≤ 3 := by
    have h1 := hsum_s (fun z => ‖z‖ ^ 2 / (r : ℝ) ^ 2)
    have hlhs : ∑ j : Fin (4 * r - 1), ‖d j‖ ^ 2 / (r : ℝ) ^ 2 ≤ 3 := by
      rw [← Finset.sum_div, div_le_iff₀ hr2_pos]; linarith
    have hre : reals.map (fun x : ℝ => ‖(x : ℂ)‖ ^ 2 / (r : ℝ) ^ 2) = reals.map af := by
      refine Multiset.map_congr rfl fun x _ => ?_
      simp [af, Complex.norm_real]
    have hpa : pairs.map (fun z : ℂ => ‖z‖ ^ 2 / (r : ℝ) ^ 2 + ‖starRingEnd ℂ z‖ ^ 2 / (r : ℝ) ^ 2) =
        pairs.map uf := by
      refine Multiset.map_congr rfl fun z _ => ?_
      simp only [uf, Complex.norm_conj]; ring
    rw [hre, hpa] at h1
    linarith
  have hsum_u2 : 2 ≤ (pairs.map (fun z => (uf z) ^ 2)).sum := by
    have hre4 : ∑ j : Fin (4 * r - 1), ((d j) ^ 4).re = -((r : ℝ) ^ 4) := by
      have h := congrArg Complex.re hd_fourth
      rw [Complex.re_sum] at h
      have hr4c : (-((r : ℂ) ^ 4)).re = -((r : ℝ) ^ 4) := by
        rw [Complex.neg_re]; norm_cast
      linarith
    have hsp4 := hsum_s (fun z => (z ^ 4).re)
    rw [hre4] at hsp4
    have hre_nn : 0 ≤ (reals.map (fun x : ℝ => ((x : ℂ) ^ 4).re)).sum := by
      refine Multiset.sum_nonneg fun y hy => ?_
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hy
      have : ((x : ℂ) ^ 4).re = x ^ 4 := by norm_cast
      rw [this]; positivity
    have hpa_ge : -(((r : ℝ) ^ 4) / 2) * (pairs.map (fun z => (uf z) ^ 2)).sum ≤
        (pairs.map (fun z : ℂ => (z ^ 4).re + ((starRingEnd ℂ z) ^ 4).re)).sum := by
      have hpt : ∀ z ∈ pairs, -(((r : ℝ) ^ 4) / 2) * (uf z) ^ 2 ≤
          (z ^ 4).re + ((starRingEnd ℂ z) ^ 4).re := fun z _ => by
        have h1 : -(‖z‖ ^ 4) ≤ (z ^ 4).re := by
          have habs := Complex.abs_re_le_norm (z ^ 4)
          rw [norm_pow] at habs
          linarith [neg_abs_le ((z ^ 4).re)]
        have h2 : ((starRingEnd ℂ z) ^ 4).re = (z ^ 4).re := by
          rw [← map_pow, Complex.conj_re]
        have h3 : -(((r : ℝ) ^ 4) / 2) * (uf z) ^ 2 = -(2 * ‖z‖ ^ 4) := by
          dsimp [uf]; field_simp [hr_pos.ne']
        linarith
      clear hs_eq hd_conj hcard hreals_mem hpairs_mem hmem_s hsum_s hsum_au hsp4 hre_nn hu_pos hu_le2
      induction pairs using Multiset.induction_on with
      | empty => simp
      | cons a p ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have ha := hpt a (Multiset.mem_cons_self a p)
        have hp := ih fun z hz => hpt z (Multiset.mem_cons_of_mem hz)
        linarith
    nlinarith
  have hsum_inv : (reals.map (fun x => (af x)⁻¹)).sum + (pairs.map (fun z => 4 / uf z)).sum <
      16 * (r : ℝ) ^ 2 * ((4 * (r : ℝ) - 1) / (8 * (r : ℝ) - 1)) := by
    have h1 := hsum_s (fun z => (r : ℝ) ^ 2 * (‖z‖ ^ 2)⁻¹)
    have hre : reals.map (fun x : ℝ => (r : ℝ) ^ 2 * (‖(x : ℂ)‖ ^ 2)⁻¹) =
        reals.map (fun x => (af x)⁻¹) := by
      refine Multiset.map_congr rfl fun x _ => ?_
      simp only [af, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_div]; ring
    have hpa : pairs.map (fun z : ℂ => (r : ℝ) ^ 2 * (‖z‖ ^ 2)⁻¹ + (r : ℝ) ^ 2 * (‖starRingEnd ℂ z‖ ^ 2)⁻¹) =
        pairs.map (fun z => 4 / uf z) := by
      refine Multiset.map_congr rfl fun z _ => ?_
      simp only [uf, Complex.norm_conj]
      field_simp [hr_pos.ne']; ring
    rw [hre, hpa] at h1
    have hlhs : ∑ j : Fin (4 * r - 1), (r : ℝ) ^ 2 * (‖d j‖ ^ 2)⁻¹ =
        (r : ℝ) ^ 2 * ∑ j : Fin (4 * r - 1), (‖d j‖ ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
    rw [hlhs] at h1
    nlinarith
  by_cases hbig : ∃ z₀ ∈ pairs, (4 / 3 : ℝ) < uf z₀
  · obtain ⟨z₀, hz₀, hu₀_gt⟩ := hbig
    have hu₀_pos : 0 < uf z₀ := hu_pos z₀ hz₀
    have hu₀_le2 : uf z₀ ≤ 2 := hu_le2 z₀ hz₀
    have h4u0 : 2 ≤ 4 / uf z₀ := by rw [le_div_iff₀ hu₀_pos]; linarith
    let pairs' : Multiset ℂ := pairs.erase z₀
    have hpairs_eq : pairs = z₀ ::ₘ pairs' := (Multiset.cons_erase hz₀).symm
    let rem : Multiset ℝ := reals.map af + pairs'.map (fun z => uf z / 2) + pairs'.map (fun z => uf z / 2)
    have hrem_pos : ∀ a ∈ rem, 0 < a := by
      intro a ha
      simp only [rem, Multiset.mem_add] at ha
      rcases ha with (ha | ha) | ha
      · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha; exact ha_pos x hx
      · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ha
        exact div_pos (hu_pos z (Multiset.mem_of_mem_erase hz)) (by norm_num)
      · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ha
        exact div_pos (hu_pos z (Multiset.mem_of_mem_erase hz)) (by norm_num)
    have hrem_card : (rem.card : ℝ) = 4 * (r : ℝ) - 3 := by
      have hc1 : pairs.card = pairs'.card + 1 := by rw [hpairs_eq]; simp
      have hc2 : rem.card = reals.card + 2 * pairs'.card := by dsimp [rem]; simp; omega
      have hc3 : rem.card = 4 * r - 3 := by omega
      rw [hc3, Nat.cast_sub (by omega : 3 ≤ 4 * r)]; push_cast; ring
    have hrem_sum : rem.sum < 5 / 3 := by
      have h1 : rem.sum = (reals.map af).sum + (pairs'.map uf).sum := by
        dsimp [rem]
        rw [Multiset.sum_add, Multiset.sum_add, add_assoc]
        congr 1
        clear hs_eq hd_conj hcard hreals_mem hpairs_mem hmem_s hsum_s hsum_au hsum_u2 hsum_inv hpairs_eq
        induction pairs' using Multiset.induction_on with
        | empty => simp
        | cons a p ih => simp only [Multiset.map_cons, Multiset.sum_cons]; linarith
      have h2 : (pairs.map uf).sum = uf z₀ + (pairs'.map uf).sum := by
        rw [hpairs_eq, Multiset.map_cons, Multiset.sum_cons]
      linarith
    have hrem_sum_pos : 0 < rem.sum := by
      have hne : rem ≠ 0 := by
        intro h0
        have hc : (rem.card : ℝ) = 0 := by rw [h0]; simp
        linarith
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
      have hle : a ≤ rem.sum := by
        have hsp : rem = a ::ₘ rem.erase a := (Multiset.cons_erase ha).symm
        rw [hsp, Multiset.sum_cons]
        have hnn : 0 ≤ (rem.erase a).sum :=
          Multiset.sum_nonneg fun b hb => (hrem_pos b (Multiset.mem_of_mem_erase hb)).le
        linarith
      linarith [hrem_pos a ha]
    have hrem_inv : (rem.map Inv.inv).sum =
        (reals.map (fun x => (af x)⁻¹)).sum + (pairs'.map (fun z => 4 / uf z)).sum := by
      dsimp [rem]
      rw [Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add, add_assoc,
        Multiset.map_map, Multiset.map_map]
      congr 1
      clear hs_eq hd_conj hcard hreals_mem hpairs_mem hmem_s hsum_s hsum_au hsum_u2 hsum_inv hpairs_eq
      induction pairs' using Multiset.induction_on with
      | empty => simp
      | cons a p ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Function.comp_apply]
        change (p.map (fun x => (uf x / 2)⁻¹)).sum + (p.map (fun x => (uf x / 2)⁻¹)).sum = _ at ih
        have : (uf a / 2)⁻¹ + (uf a / 2)⁻¹ = 4 / uf a := by rw [inv_div]; ring
        linarith
    have hcs := multiset_cauchy_inv rem hrem_pos
    rw [hrem_card] at hcs
    have hrem_inv_gt : (3 / 5 : ℝ) * (4 * (r : ℝ) - 3) ^ 2 ≤ (rem.map Inv.inv).sum := by
      have hnn : 0 ≤ (rem.map Inv.inv).sum :=
        Multiset.sum_nonneg fun y hy => by
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hy
          exact inv_nonneg.mpr (hrem_pos a ha).le
      nlinarith
    have htot_lb : 2 + (3 / 5 : ℝ) * (4 * (r : ℝ) - 3) ^ 2 ≤
        (reals.map (fun x => (af x)⁻¹)).sum + (pairs.map (fun z => 4 / uf z)).sum := by
      have h2 : (pairs.map (fun z => 4 / uf z)).sum = 4 / uf z₀ + (pairs'.map (fun z => 4 / uf z)).sum := by
        rw [hpairs_eq, Multiset.map_cons, Multiset.sum_cons]
      linarith
    have hlt1 : 2 + (3 / 5 : ℝ) * (4 * (r : ℝ) - 3) ^ 2 <
        16 * (r : ℝ) ^ 2 * ((4 * (r : ℝ) - 1) / (8 * (r : ℝ) - 1)) := by linarith
    have hmul1 : (2 + (3 / 5 : ℝ) * (4 * (r : ℝ) - 3) ^ 2) * (8 * (r : ℝ) - 1) <
        16 * (r : ℝ) ^ 2 * (4 * (r : ℝ) - 1) := by
      have h1 := mul_lt_mul_of_pos_right hlt1 h8r1_pos
      have h2 : 16 * (r : ℝ) ^ 2 * ((4 * (r : ℝ) - 1) / (8 * (r : ℝ) - 1)) * (8 * (r : ℝ) - 1) =
          16 * (r : ℝ) ^ 2 * (4 * (r : ℝ) - 1) := by
        rw [mul_assoc, div_mul_cancel₀ _ h8r1_pos.ne']
      linarith
    set δ : ℝ := (r : ℝ) - 8
    have hδ : 0 ≤ δ := by dsimp [δ]; linarith
    have hr_sub : (r : ℝ) = δ + 8 := by dsimp [δ]; ring
    have hpoly : 5 * ((2 + (3 / 5 : ℝ) * (4 * (r : ℝ) - 3) ^ 2) * (8 * (r : ℝ) - 1) -
        16 * (r : ℝ) ^ 2 * (4 * (r : ℝ) - 1)) =
        64 * δ ^ 3 + 992 * δ ^ 2 + 3952 * δ + 859 := by rw [hr_sub]; ring
    have hpos : 0 < 64 * δ ^ 3 + 992 * δ ^ 2 + 3952 * δ + 859 := by positivity
    linarith
  · push Not at hbig
    set u0 : ℝ := 6 / (8 * (r : ℝ) - 11)
    have h8r11_pos : (0 : ℝ) < 8 * (r : ℝ) - 11 := by linarith
    have hu0_pos : 0 < u0 := div_pos (by norm_num) h8r11_pos
    set B0 : ℝ := 3 / u0 ^ 2
    set C0 : ℝ := 4 / u0 + 3 / 2
    set A0 : ℝ := 4 / u0 ^ 2 + 6 / u0
    have hA0_pos : 0 < A0 := by dsimp [A0]; positivity
    have hB0_pos : 0 < B0 := by dsimp [B0]; positivity
    have hpair_pt : ∀ z ∈ pairs, 2 * C0 - A0 * uf z + B0 * (uf z) ^ 2 ≤ 4 / uf z := by
      intro z hz
      have hu : 0 < uf z := hu_pos z hz
      have hule : uf z ≤ 4 / 3 := hbig z hz
      have hid : 4 / uf z + A0 * uf z - B0 * (uf z) ^ 2 - 2 * C0 =
          B0 * (4 / 3 - uf z) * (uf z - u0) ^ 2 / uf z := by
        dsimp only [A0, B0, C0]; field_simp [hu.ne', hu0_pos.ne']; ring
      have hnn : 0 ≤ B0 * (4 / 3 - uf z) * (uf z - u0) ^ 2 / uf z := by
        have h1 : 0 ≤ 4 / 3 - uf z := sub_nonneg.mpr hule
        positivity
      linarith
    have hreal_pt : ∀ x ∈ reals, C0 - A0 * af x ≤ (af x)⁻¹ := by
      intro x hx
      have ha : 0 < af x := ha_pos x hx
      have hdisc : 0 < A0 - C0 ^ 2 / 4 := by
        have h1 : A0 - C0 ^ 2 / 4 = 4 * (r : ℝ) - 97 / 16 := by
          dsimp only [A0, C0, u0]; field_simp [h8r11_pos.ne']; ring
        linarith
      have hid : (af x)⁻¹ + A0 * af x - C0 =
          ((1 - C0 * af x / 2) ^ 2 + (A0 - C0 ^ 2 / 4) * (af x) ^ 2) / af x := by
        field_simp [ha.ne']; ring
      have hnn : 0 ≤ ((1 - C0 * af x / 2) ^ 2 + (A0 - C0 ^ 2 / 4) * (af x) ^ 2) / af x := by
        positivity
      linarith
    have hsum_re : (reals.card : ℝ) * C0 - A0 * (reals.map af).sum ≤
        (reals.map (fun x => (af x)⁻¹)).sum := by
      clear hs_eq hd_conj hcard hreals_mem hpairs_mem hmem_s hsum_s hsum_au hsum_u2 hsum_inv hbig hpair_pt ha_pos
      induction reals using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons, Multiset.sum_cons]
        have ha := hreal_pt a (Multiset.mem_cons_self a s)
        have hs := ih fun x hx => hreal_pt x (Multiset.mem_cons_of_mem hx)
        linarith
    have hsum_pa : (2 * (pairs.card : ℝ)) * C0 - A0 * (pairs.map uf).sum +
        B0 * (pairs.map (fun z => (uf z) ^ 2)).sum ≤ (pairs.map (fun z => 4 / uf z)).sum := by
      clear hs_eq hd_conj hcard hreals_mem hpairs_mem hmem_s hsum_s hsum_au hsum_u2 hsum_inv hbig hreal_pt hsum_re hu_pos hu_le2
      induction pairs using Multiset.induction_on with
      | empty => simp
      | cons a p ih =>
        simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons, Multiset.sum_cons]
        have ha := hpair_pt a (Multiset.mem_cons_self a p)
        have hp := ih fun z hz => hpair_pt z (Multiset.mem_cons_of_mem hz)
        linarith
    have hcard_r : (reals.card : ℝ) + 2 * (pairs.card : ℝ) = 4 * (r : ℝ) - 1 := by
      have h1 : ((reals.card + 2 * pairs.card : ℕ) : ℝ) = ((4 * r - 1 : ℕ) : ℝ) := by rw [hcard]
      rw [Nat.cast_sub (by omega : 1 ≤ 4 * r)] at h1
      push_cast at h1; linarith
    have hcomb_lt : (4 * (r : ℝ) - 1) * C0 - 3 * A0 + 2 * B0 <
        16 * (r : ℝ) ^ 2 * ((4 * (r : ℝ) - 1) / (8 * (r : ℝ) - 1)) := by
      have hcC : (reals.card : ℝ) * C0 + 2 * (pairs.card : ℝ) * C0 = (4 * (r : ℝ) - 1) * C0 := by
        linarith [congrArg (· * C0) hcard_r]
      have h1 : (4 * (r : ℝ) - 1) * C0 - 3 * A0 + 2 * B0 ≤
          ((reals.card : ℝ) * C0 - A0 * (reals.map af).sum) +
          ((2 * (pairs.card : ℝ)) * C0 - A0 * (pairs.map uf).sum +
            B0 * (pairs.map (fun z => (uf z) ^ 2)).sum) := by
        nlinarith [hcC, hsum_au, hsum_u2, hA0_pos, hB0_pos]
      linarith
    have hlhs2_eq : (4 * (r : ℝ) - 1) * C0 - 3 * A0 + 2 * B0 =
        (32 * (r : ℝ) ^ 2 - 70 * (r : ℝ) + 56) / 3 := by
      dsimp only [C0, A0, B0, u0]; field_simp [h8r11_pos.ne']; ring
    rw [hlhs2_eq] at hcomb_lt
    have hmul2 : ((32 * (r : ℝ) ^ 2 - 70 * (r : ℝ) + 56) / 3) * (8 * (r : ℝ) - 1) <
        16 * (r : ℝ) ^ 2 * (4 * (r : ℝ) - 1) := by
      have h1 := mul_lt_mul_of_pos_right hcomb_lt h8r1_pos
      have h2 : 16 * (r : ℝ) ^ 2 * ((4 * (r : ℝ) - 1) / (8 * (r : ℝ) - 1)) * (8 * (r : ℝ) - 1) =
          16 * (r : ℝ) ^ 2 * (4 * (r : ℝ) - 1) := by
        rw [mul_assoc, div_mul_cancel₀ _ h8r1_pos.ne']
      linarith
    set δ : ℝ := (r : ℝ) - 8
    have hδ : 0 ≤ δ := by dsimp [δ]; linarith
    have hr_sub : (r : ℝ) = δ + 8 := by dsimp [δ]; ring
    have hpoly2 : (3 / 2 : ℝ) * (((32 * (r : ℝ) ^ 2 - 70 * (r : ℝ) + 56) / 3) * (8 * (r : ℝ) - 1) -
        16 * (r : ℝ) ^ 2 * (4 * (r : ℝ) - 1)) =
        32 * δ ^ 3 + 496 * δ ^ 2 + 2051 * δ + 1020 := by rw [hr_sub]; ring
    have hpos2 : 0 < 32 * δ ^ 3 + 496 * δ ^ 2 + 2051 * δ + 1020 := by positivity
    linarith

/-- **Theorem D2 (First Pure Linear-Algebraic Refutation of the `BCW(4)` Regime: `r`-Out-Regular `4`-Free Order `m = 4r`, ALL `r ≥ 8`, NO In-Regularity, NO Normality, NO Seymour!):**
    Using Complex Schur triangularization, Schur's inequality on `B⁻¹`, conjugate-pair splitting
    of the real characteristic polynomial, and the exact `u₁ = 4/3` two-case dual certificate,
    NO `r`-out-regular `4`-free digraph of order `m = 4r` (`r ≥ 8`) can satisfy the critical
    uniform-weight PSD + `(m - 1)`-principal-submatrix PSD axioms! -/
theorem no_outRegular_4r_spectral_of_r_ge_8 {m r : ℕ} (hm : m = 4 * r) (hr : 8 ≤ r)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hrow : ∀ i, ∑ j, A i j = (r : ℝ))
    (htr4 : (A ^ 4).trace = 0)
    (hM_psd : ∀ x : Fin m → ℝ,
      let q0 : ℝ := 4 * (1 - 1 / (m : ℝ))
      0 ≤ q0 ^ 2 * ((∑ i, (∑ j, A i j * x j) ^ 2) - (∑ i, ∑ j, A i j * x j) ^ 2 / ((m : ℝ) - 1)) +
        (∑ i, x i) ^ 2 - ∑ i, (x i) ^ 2)
    (hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ 16 * ((∑ i, (∑ j, A i j * y j) ^ 2) - (∑ i, ∑ j, A i j * y j) ^ 2 / ((m : ℝ) - 1)) +
        (∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2) :
    False := by
  subst hm
  obtain ⟨d, hd_pos, hd_le, hd_sq, hd_inv, hd_pow, hd_conj⟩ :=
    reduced_B_spectral_data (q := 4) (r := r) (by decide) (by omega) rfl A hA01 hrow
      (by simpa using hM_psd) (by intro v y hyv; have h := hsub_psd v y hyv; norm_num at h ⊢; linarith)
  have hfourth : ∑ j, (d j) ^ 4 = -((r : ℂ) ^ 4) := by
    have h := hd_pow 4 (by decide)
    rw [htr4] at h; simpa using h
  have hsq' : ∑ j, ‖d j‖ ^ 2 ≤ 3 * (r : ℝ) ^ 2 := by norm_num at hd_sq; linarith
  have hinv' : (1 / 16 : ℝ) * ∑ j, (‖d j‖ ^ 2)⁻¹ < (4 * (r : ℝ) - 1) / (8 * (r : ℝ) - 1) := by
    norm_num at hd_inv
    have : 2 * (4 * (r : ℝ)) - 1 = 8 * (r : ℝ) - 1 := by ring
    linarith [hd_inv, this]
  exact q4_complex_schur_contradiction hr d hd_pos hd_le hsq' hinv' hfourth hd_conj

/-- **Orthonormal Basis of `1⊥` in `ℝ^m` (`m ≥ 2`):**
    Extracted from `J.IsHermitian` with `Qᵀ * Q = 1`, `Q * Qᵀ = 1 - (1/m) • J`, and column sums `0`. -/
theorem exists_orthonormal_compl_ones {m : ℕ} (hm : 2 ≤ m) :
    ∃ Q : Matrix (Fin m) (Fin (m - 1)) ℝ,
      Qᵀ * Q = 1 ∧
      Q * Qᵀ = 1 - ((1 / (m : ℝ)) • Matrix.of fun _ _ : Fin m => (1 : ℝ)) ∧
      (∀ p : Fin (m - 1), ∑ i : Fin m, Q i p = 0) := by
  let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  have hJ : J.IsHermitian := by ext i j; simp [J]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let u : Fin m → Fin m → ℝ := fun k i => (hJ.eigenvectorBasis k).ofLp i
  have heig_eq : ∀ k : Fin m, hJ.eigenvalues k = (∑ i : Fin m, u k i) ^ 2 := fun k => by
    have hq := basis_quad_eq J hJ (u k)
    have hlhs : ∑ i : Fin m, ∑ j : Fin m, u k i * J i j * u k j = (∑ i : Fin m, u k i) ^ 2 := by
      simp only [J, Matrix.of_apply, mul_one]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hrhs : ∑ j : Fin m, hJ.eigenvalues j * (∑ i : Fin m, u k i * u j i) ^ 2 = hJ.eigenvalues k := by
      rw [Finset.sum_eq_single k]
      · rw [basis_inner_eq_dot J hJ k k]; simp
      · intro j _ hjk; rw [basis_inner_eq_dot J hJ k j]; simp [hjk.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    linarith
  let c : Fin m → ℝ := fun k => (∑ i : Fin m, u k i) ^ 2 / (m : ℝ)
  have hc_sum : ∑ k : Fin m, c k = 1 := by
    have hp := basis_parseval J hJ (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hp
    have hsum_sq : ∑ k : Fin m, (∑ i : Fin m, u k i) ^ 2 = (m : ℝ) := by
      have : ∀ k : Fin m, (∑ i : Fin m, u k i) ^ 2 = (∑ i : Fin m, u k i) * (∑ i : Fin m, u k i) :=
        fun k => sq _
      simp_rw [this]; exact hp
    dsimp only [c]; rw [← Finset.sum_div, hsum_sq, div_self hm_pos.ne']
  have hc_sq_sum : ∑ k : Fin m, (c k) ^ 2 = 1 := by
    have hq := basis_quad_eq J hJ (fun _ => (1 : ℝ))
    have hlhs : ∑ i : Fin m, ∑ j : Fin m, (1 : ℝ) * J i j * (1 : ℝ) = (m : ℝ) ^ 2 := by
      simp [J, sq]
    simp only [one_mul, mul_one] at hlhs hq
    simp_rw [heig_eq] at hq
    have hsum4 : ∑ k : Fin m, (∑ i : Fin m, u k i) ^ 4 = (m : ℝ) ^ 2 := by
      have : ∀ k : Fin m, (∑ i : Fin m, u k i) ^ 4 =
          (∑ i : Fin m, u k i) ^ 2 * (∑ i : Fin m, u k i) ^ 2 := fun k => by ring
      simp_rw [this]
      change ∑ k : Fin m, (∑ i : Fin m, u k i) ^ 2 * (∑ i : Fin m, (hJ.eigenvectorBasis k).ofLp i) ^ 2 = (m : ℝ) ^ 2
      linarith
    have hdiv : ∑ k : Fin m, (c k) ^ 2 = (∑ k : Fin m, (∑ i : Fin m, u k i) ^ 4) / (m : ℝ) ^ 2 := by
      dsimp only [c]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hdiv, hsum4, div_self (sq_pos_of_pos hm_pos).ne']
  have hc_nn : ∀ k : Fin m, 0 ≤ c k := fun k => div_nonneg (sq_nonneg _) hm_pos.le
  have hc_le1 : ∀ k : Fin m, c k ≤ 1 := fun k => by
    rw [← hc_sum]; exact Finset.single_le_sum (fun j _ => hc_nn j) (Finset.mem_univ k)
  have hc_01 : ∀ k : Fin m, c k = 0 ∨ c k = 1 := fun k => by
    have hdiff : ∑ j : Fin m, c j * (1 - c j) = 0 := by
      have ht : ∀ j : Fin m, c j * (1 - c j) = c j - (c j) ^ 2 := fun j => by ring
      simp_rw [ht, Finset.sum_sub_distrib, hc_sum, hc_sq_sum, sub_self]
    have hterm : c k * (1 - c k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hc_nn j) (by linarith [hc_le1 j])).mp
        hdiff k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hterm with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hex_k0 : ∃ k₀ : Fin m, c k₀ = 1 := by
    by_contra hall; push Not at hall
    have h0 : ∀ k : Fin m, c k = 0 := fun k => (hc_01 k).resolve_right (hall k)
    have : ∑ k : Fin m, c k = 0 := Finset.sum_eq_zero fun k _ => h0 k
    linarith
  obtain ⟨k₀, hk₀⟩ := hex_k0
  have hother0 : ∀ k : Fin m, k ≠ k₀ → ∑ i : Fin m, u k i = 0 := by
    intro k hkk0
    have hsp := Finset.add_sum_erase Finset.univ c (Finset.mem_univ k₀)
    rw [hk₀, hc_sum] at hsp
    have hsum0 : ∑ j ∈ Finset.univ.erase k₀, c j = 0 := by linarith
    have hck0 : c k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hc_nn j).mp hsum0 k
        (Finset.mem_erase.mpr ⟨hkk0, Finset.mem_univ k⟩)
    dsimp only [c] at hck0
    exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hck0).resolve_right hm_pos.ne')
  have huk0_const : ∀ i j : Fin m, u k₀ i * u k₀ j = 1 / (m : ℝ) := by
    have hcs_eq : (∑ i : Fin m, u k₀ i) ^ 2 = (m : ℝ) * ∑ i : Fin m, (u k₀ i) ^ 2 := by
      have h1 : (∑ i : Fin m, u k₀ i) ^ 2 = (m : ℝ) := by
        dsimp only [c] at hk₀; rw [div_eq_iff hm_pos.ne'] at hk₀; linarith
      have h2 := basis_inner_eq_dot J hJ k₀ k₀
      simp only [↓reduceIte] at h2
      have h3 : ∑ i : Fin m, (u k₀ i) ^ 2 = 1 := by
        have : ∀ i, (u k₀ i) ^ 2 = u k₀ i * u k₀ i := fun i => sq _
        simp_rw [this]; exact h2
      rw [h1, h3, mul_one]
    have hvar0 : ∑ i : Fin m, (u k₀ i - (∑ v : Fin m, u k₀ v) / (m : ℝ)) ^ 2 = 0 := by
      set s0 : ℝ := ∑ v : Fin m, u k₀ v
      have ht : ∀ i : Fin m, (u k₀ i - s0 / (m : ℝ)) ^ 2 =
          (u k₀ i) ^ 2 - (2 * (s0 / (m : ℝ))) * u k₀ i + (s0 / (m : ℝ)) ^ 2 := fun i => by ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (∑ i : Fin m, (u k₀ i) ^ 2) - 2 * (s0 / (m : ℝ)) * s0 + (m : ℝ) * (s0 / (m : ℝ)) ^ 2 = 0
      field_simp [hm_pos.ne']; linarith
    have hall_eq : ∀ i : Fin m, u k₀ i = (∑ v : Fin m, u k₀ v) / (m : ℝ) := fun i => by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg _).mp hvar0 i (Finset.mem_univ i)
      linarith [sq_eq_zero_iff.mp h0]
    intro i j
    rw [hall_eq i, hall_eq j]
    have h1 : (∑ v : Fin m, u k₀ v) ^ 2 = (m : ℝ) := by
      dsimp only [c] at hk₀; rw [div_eq_iff hm_pos.ne'] at hk₀; linarith
    field_simp [hm_pos.ne']; linarith
  set E : Finset (Fin m) := Finset.univ.erase k₀
  have hE_card : E.card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
  let e : Fin (m - 1) ≃ {k : Fin m // k ∈ E} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hE_card])).symm
  let Q : Matrix (Fin m) (Fin (m - 1)) ℝ := fun i p => u (e p).1 i
  refine ⟨Q, ?_, ?_, ?_⟩
  · ext p₁ p₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := basis_inner_eq_dot J hJ (e p₁).1 (e p₂).1
    have hinj : ((e p₁).1 = (e p₂).1) ↔ (p₁ = p₂) :=
      ⟨fun h => e.injective (Subtype.ext h), fun h => by rw [h]⟩
    have htr : ∀ i : Fin m, Qᵀ p₁ i * Q i p₂ = u (e p₁).1 i * u (e p₂).1 i := fun i => rfl
    simp_rw [htr]; simpa [hinj] using h1
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, mul_one]
    have hcomp := basis_completeness J hJ (fun v => if v = i then (1 : ℝ) else 0) j
    have h1 : ∀ k : Fin m, (∑ v : Fin m, (if v = i then (1 : ℝ) else 0) * (hJ.eigenvectorBasis k).ofLp v) = u k i := fun k => by
      rw [Finset.sum_eq_single i]
      · simp [u]
      · intro v _ hvi; simp [hvi]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [h1] at hcomp
    have hsplit := Finset.add_sum_erase Finset.univ (fun k : Fin m => u k i * u k j) (Finset.mem_univ k₀)
    have hbij : ∑ p : Fin (m - 1), Q i p * Qᵀ p j = ∑ k ∈ E, u k i * u k j := by
      have hsub : ∑ k ∈ E, u k i * u k j = ∑ x : {k : Fin m // k ∈ E}, u x.1 i * u x.1 j :=
        (Finset.sum_coe_sort E _).symm
      rw [hsub]
      exact Fintype.sum_equiv e (fun p => Q i p * Qᵀ p j) (fun x => u x.1 i * u x.1 j) fun p => rfl
    rw [hbij]
    have hdelta : (if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
      by_cases hij : i = j <;> simp [hij, eq_comm]
    rw [huk0_const i j] at hsplit
    rw [hdelta] at hcomp
    linarith
  · intro p
    exact hother0 (e p).1 (Finset.mem_erase.mp (e p).2).1

/-- **Non-Uniform `B_red⁻¹` Frobenius-Trace Bound via Cauchy-Schwarz in `G`'s Eigenbasis:**
    If `Qᵀ G Q ≼ 9 • (B_redᵀ B_red)` for `G = c M + (γ + 1) I ≻ 0`, then `B_red` is invertible
    and `‖B_red⁻¹‖_F² ≤ 9 * ((1 - 1 / (m * W2)) / (γ + 1) + ∑_{k ≠ k₀} 1 / (c * μ k + γ))`. -/
theorem Bred_inv_frob_le_of_G_dom {m : ℕ} (hm : 2 ≤ m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.IsHermitian)
    (k₀ : Fin m) (hk₀ : hM.eigenvalues k₀ = 0)
    (hμ_nn : ∀ k : Fin m, 0 ≤ hM.eigenvalues k)
    (c γ W2 : ℝ) (hc : 0 < c) (hγ : 0 < γ)
    (hck0_sq : (∑ i : Fin m, (hM.eigenvectorBasis k₀).ofLp i) ^ 2 = 1 / W2)
    (Q : Matrix (Fin m) (Fin (m - 1)) ℝ)
    (hQTQ : Qᵀ * Q = 1)
    (hQQT : Q * Qᵀ = 1 - ((1 / (m : ℝ)) • Matrix.of fun _ _ : Fin m => (1 : ℝ)))
    (B_red : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)
    (hdom : ∀ y : Fin (m - 1) → ℝ,
      let z : Fin m → ℝ := Q *ᵥ y
      c * (∑ i, ∑ j, z i * M i j * z j) + (γ + 1) * (∑ i, (z i) ^ 2) ≤
        9 * ∑ p : Fin (m - 1), ((B_red *ᵥ y) p) ^ 2) :
    ∃ N_red : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ,
      B_red * N_red = 1 ∧
      ∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (N_red p₁ p₂) ^ 2 ≤
        9 * ((1 - 1 / ((m : ℝ) * W2)) / (γ + 1) +
          ∑ k ∈ Finset.univ.erase k₀, 1 / (c * hM.eigenvalues k + γ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let u : Fin m → Fin m → ℝ := fun k i => (hM.eigenvectorBasis k).ofLp i
  let g_eig : Fin m → ℝ := fun k => c * hM.eigenvalues k + γ + 1
  have hg_pos : ∀ k : Fin m, 0 < g_eig k := fun k => by
    dsimp [g_eig]; linarith [mul_nonneg hc.le (hμ_nn k)]
  have hQz_sq : ∀ y : Fin (m - 1) → ℝ, ∑ i : Fin m, ((Q *ᵥ y) i) ^ 2 = ∑ p : Fin (m - 1), (y p) ^ 2 := fun y => by
    have h1 : ∑ i : Fin m, ((Q *ᵥ y) i) ^ 2 = dotProduct y ((Qᵀ * Q) *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hQTQ, Matrix.one_mulVec]; simp only [dotProduct]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hdet_ne : B_red.det ≠ 0 := by
    intro hdet0
    obtain ⟨y, hy_ne, hy_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hdom_y := hdom y
    dsimp only at hdom_y
    rw [hy_ker] at hdom_y
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero] at hdom_y
    have hM_nn : 0 ≤ ∑ i, ∑ j, ((Q *ᵥ y) i) * M i j * ((Q *ᵥ y) j) := by
      rw [basis_quad_eq M hM (Q *ᵥ y)]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hμ_nn k) (sq_nonneg _)
    have hy2_pos : 0 < ∑ p : Fin (m - 1), (y p) ^ 2 := by
      have hex : ∃ p, y p ≠ 0 := by
        by_contra hall; push Not at hall; exact hy_ne (funext hall)
      obtain ⟨p₀, hp₀⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hp₀)
        (Finset.single_le_sum (fun p _ => sq_nonneg (y p)) (Finset.mem_univ p₀))
    rw [hQz_sq y] at hdom_y
    nlinarith only [hdom_y, hM_nn, hc, hγ, hy2_pos]
  have hdet_unit : IsUnit B_red.det := isUnit_iff_ne_zero.mpr hdet_ne
  let N_red : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := B_red⁻¹
  have hBN : B_red * N_red = 1 := Matrix.mul_nonsing_inv B_red hdet_unit
  let Hinv : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := N_red * N_redᵀ
  have hdiag_le : ∀ j : Fin (m - 1),
      Hinv j j ≤ 9 * ∑ k : Fin m, (∑ i : Fin m, Q i j * u k i) ^ 2 / g_eig k := by
    intro j
    let ej : Fin (m - 1) → ℝ := fun p => if p = j then 1 else 0
    let xj : Fin (m - 1) → ℝ := Hinv *ᵥ ej
    have hxj_eq : ∀ p, xj p = Hinv p j := fun p => by
      simp [xj, ej, Matrix.mulVec, dotProduct]
    have hBxj : B_red *ᵥ xj = N_redᵀ *ᵥ ej := by
      dsimp only [xj, Hinv]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hBN, Matrix.one_mul]
    have hBxj_norm : ∑ p : Fin (m - 1), ((B_red *ᵥ xj) p) ^ 2 = Hinv j j := by
      rw [hBxj]
      have h1 : ∀ p : Fin (m - 1), (N_redᵀ *ᵥ ej) p = N_red j p := fun p => by
        simp [ej, Matrix.mulVec, dotProduct]
      simp_rw [h1]
      dsimp only [Hinv]; rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ => by rw [Matrix.transpose_apply]; ring
    have hHjj_nn : 0 ≤ Hinv j j := by
      rw [← hBxj_norm]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hH0 : Hinv j j = 0
    · rw [hH0]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hg_pos k).le)
    · have hHjj_pos : 0 < Hinv j j := lt_of_le_of_ne hHjj_nn (Ne.symm hH0)
      have hdot : ∑ k : Fin m, (∑ i : Fin m, Q i j * u k i) *
          (∑ i : Fin m, ((Q *ᵥ xj) i) * u k i) = Hinv j j := by
        rw [basis_parseval M hM (fun i => Q i j) (Q *ᵥ xj)]
        have hQej : ∀ v : Fin m, Q v j = (Q *ᵥ ej) v := fun v => by simp [ej, Matrix.mulVec, dotProduct]
        simp_rw [hQej]
        have h2 : ∑ i : Fin m, ((Q *ᵥ ej) i) * ((Q *ᵥ xj) i) = dotProduct ej ((Qᵀ * Q) *ᵥ xj) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]; rfl
        rw [h2, hQTQ, Matrix.one_mulVec]
        simp [ej, dotProduct, hxj_eq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun k => (∑ i : Fin m, Q i j * u k i) / Real.sqrt (g_eig k))
        (fun k => Real.sqrt (g_eig k) * (∑ i : Fin m, ((Q *ᵥ xj) i) * u k i))
      have hcs_lhs : ∑ k : Fin m,
          ((∑ i : Fin m, Q i j * u k i) / Real.sqrt (g_eig k)) *
          (Real.sqrt (g_eig k) * (∑ i : Fin m, ((Q *ᵥ xj) i) * u k i)) = Hinv j j := by
        rw [← hdot]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsp := (Real.sqrt_pos.mpr (hg_pos k)).ne'
        field_simp [hsp]
      have hcs_r1 : ∑ k : Fin m, ((∑ i : Fin m, Q i j * u k i) / Real.sqrt (g_eig k)) ^ 2 =
          ∑ k : Fin m, (∑ i : Fin m, Q i j * u k i) ^ 2 / g_eig k :=
        Finset.sum_congr rfl fun k _ => by rw [div_pow, Real.sq_sqrt (hg_pos k).le]
      have hcs_r2 : ∑ k : Fin m, (Real.sqrt (g_eig k) * (∑ i : Fin m, ((Q *ᵥ xj) i) * u k i)) ^ 2 =
          c * (∑ i, ∑ l, ((Q *ᵥ xj) i) * M i l * ((Q *ᵥ xj) l)) + (γ + 1) * (∑ i, ((Q *ᵥ xj) i) ^ 2) := by
        have hsq : ∀ k : Fin m, (Real.sqrt (g_eig k) * (∑ i : Fin m, ((Q *ᵥ xj) i) * u k i)) ^ 2 =
            c * (hM.eigenvalues k * (∑ i : Fin m, ((Q *ᵥ xj) i) * u k i) ^ 2) +
            (γ + 1) * (∑ i : Fin m, ((Q *ᵥ xj) i) * u k i) ^ 2 := fun k => by
          rw [mul_pow, Real.sq_sqrt (hg_pos k).le]; dsimp [g_eig]; ring
        simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [← basis_quad_eq M hM (Q *ᵥ xj)]
        have hp := basis_parseval M hM (Q *ᵥ xj) (Q *ᵥ xj)
        have h2 : ∑ k : Fin m, (∑ i : Fin m, ((Q *ᵥ xj) i) * u k i) ^ 2 = ∑ i : Fin m, ((Q *ᵥ xj) i) ^ 2 := by
          simp_rw [sq]; exact hp
        rw [h2]
      rw [hcs_lhs, hcs_r1, hcs_r2] at hcs
      have hdom_x := hdom xj
      dsimp only at hdom_x
      rw [hBxj_norm] at hdom_x
      have hG_nn : 0 ≤ ∑ k : Fin m, (∑ i : Fin m, Q i j * u k i) ^ 2 / g_eig k :=
        Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hg_pos k).le
      have hprod : (Hinv j j) ^ 2 ≤
          (∑ k : Fin m, (∑ i : Fin m, Q i j * u k i) ^ 2 / g_eig k) * (9 * Hinv j j) :=
        hcs.trans (mul_le_mul_of_nonneg_left hdom_x hG_nn)
      nlinarith only [hprod, hHjj_pos]
  have hsum_Q : ∀ k : Fin m,
      ∑ j : Fin (m - 1), (∑ i : Fin m, Q i j * u k i) ^ 2 = 1 - (∑ i : Fin m, u k i) ^ 2 / (m : ℝ) := by
    intro k
    have h1 : ∑ j : Fin (m - 1), (∑ i : Fin m, Q i j * u k i) ^ 2 =
        dotProduct (u k) ((Q * Qᵀ) *ᵥ (u k)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      simp only [dotProduct, Matrix.vecMul, Matrix.mulVec]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1' : ∑ i : Fin m, u k i * Q i j = ∑ i : Fin m, Q i j * u k i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      have h2' : ∑ i : Fin m, Qᵀ j i * u k i = ∑ i : Fin m, Q i j * u k i :=
        Finset.sum_congr rfl fun i _ => rfl
      rw [h1', h2', sq]
    rw [h1, hQQT, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    have hnorm : dotProduct (u k) (u k) = 1 := by
      simpa [dotProduct] using basis_inner_eq_dot M hM k k
    have hJuk : dotProduct (u k) ((Matrix.of fun _ _ : Fin m => (1 : ℝ)) *ᵥ u k) =
        (∑ i : Fin m, u k i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
    rw [hnorm, hJuk]; ring
  have hfrob_eq : ∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (N_red p₁ p₂) ^ 2 = ∑ j : Fin (m - 1), Hinv j j := by
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    dsimp only [Hinv]; rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p₂ _ => by rw [Matrix.transpose_apply]; ring
  refine ⟨N_red, hBN, ?_⟩
  rw [hfrob_eq]
  calc ∑ j : Fin (m - 1), Hinv j j
      ≤ ∑ j : Fin (m - 1), 9 * ∑ k : Fin m, (∑ i : Fin m, Q i j * u k i) ^ 2 / g_eig k :=
        Finset.sum_le_sum fun j _ => hdiag_le j
    _ = 9 * ∑ k : Fin m, (∑ j : Fin (m - 1), (∑ i : Fin m, Q i j * u k i) ^ 2) / g_eig k := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_div]
    _ = 9 * ∑ k : Fin m, (1 - (∑ i : Fin m, u k i) ^ 2 / (m : ℝ)) / g_eig k := by
        congr 1; refine Finset.sum_congr rfl fun k _ => by rw [hsum_Q k]
    _ ≤ 9 * ((1 - 1 / ((m : ℝ) * W2)) / (γ + 1) +
          ∑ k ∈ Finset.univ.erase k₀, 1 / (c * hM.eigenvalues k + γ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
        have hk0_term : (1 - (∑ i : Fin m, u k₀ i) ^ 2 / (m : ℝ)) / g_eig k₀ =
            (1 - 1 / ((m : ℝ) * W2)) / (γ + 1) := by
          dsimp only [g_eig]; rw [hk₀, mul_zero, zero_add, hck0_sq]
          rw [div_div, mul_comm W2 (m : ℝ)]
        rw [hk0_term]
        refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
        have hnum_le : 1 - (∑ i : Fin m, u k i) ^ 2 / (m : ℝ) ≤ 1 := by
          have : 0 ≤ (∑ i : Fin m, u k i) ^ 2 / (m : ℝ) := div_nonneg (sq_nonneg _) hm_pos.le
          linarith
        have hlam_pos : 0 < c * hM.eigenvalues k + γ := by linarith [mul_nonneg hc.le (hμ_nn k)]
        calc (1 - (∑ i : Fin m, u k i) ^ 2 / (m : ℝ)) / g_eig k
            ≤ 1 / g_eig k := div_le_div_of_nonneg_right hnum_le (hg_pos k).le
          _ ≤ 1 / (c * hM.eigenvalues k + γ) :=
              one_div_le_one_div_of_le hlam_pos (by dsimp [g_eig]; linarith)

/-- Helper exposing `basis_inner_eq_dot` and `basis_quad_eq` to `PurePSDCriticalCore` for proving `hck0_sq`. -/
lemma kernel_unit_vec_sum_sq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.IsHermitian)
    (k₀ : Fin m) (hk₀ : hM.eigenvalues k₀ = 0)
    (w : Fin m → ℝ) (hw_sum : ∑ u, w u = 1) (hW2_pos : 0 < ∑ u, (w u) ^ 2)
    (hker : ∀ x : Fin m → ℝ, (∑ i, ∑ j, x i * M i j * x j = 0) ↔ ∃ a : ℝ, ∀ u, x u = a * w u) :
    (∑ i : Fin m, (hM.eigenvectorBasis k₀).ofLp i) ^ 2 = 1 / ∑ u : Fin m, (w u) ^ 2 := by
  have h0 : ∑ i, ∑ j, (hM.eigenvectorBasis k₀).ofLp i * M i j * (hM.eigenvectorBasis k₀).ofLp j = 0 := by
    rw [basis_quad_eq M hM]
    rw [Finset.sum_eq_single k₀]
    · rw [hk₀, zero_mul]
    · intro j _ hjk; rw [basis_inner_eq_dot M hM k₀ j]; simp [hjk.symm]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  obtain ⟨a₀, ha₀⟩ := (hker _).mp h0
  have ha0_sq : a₀ ^ 2 * ∑ u, (w u) ^ 2 = 1 := by
    have hnorm := basis_inner_eq_dot M hM k₀ k₀
    simp only [↓reduceIte] at hnorm
    have h2 : ∑ v : Fin m, (hM.eigenvectorBasis k₀).ofLp v * (hM.eigenvectorBasis k₀).ofLp v =
        a₀ ^ 2 * ∑ v : Fin m, (w v) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by rw [ha₀ v]; ring
    linarith
  have hsum : ∑ i : Fin m, (hM.eigenvectorBasis k₀).ofLp i = a₀ := by
    simp_rw [ha₀, ← Finset.mul_sum, hw_sum, mul_one]
  rw [hsum, eq_div_iff hW2_pos.ne']
  exact ha0_sq

/-- **Universal Barycenter-Ellipsoid Trace Theorem (Zero `w`, Zero `q₀`, Zero `hM_psd`!):**
    Let `Mq` be symmetric on `Fin m` (`m ≥ 3`) with `1ᵀ Mq 1 < 0` and all `(m - 1) × (m - 1)`
    principal submatrices PSD (`hsub_psd`). Let `Q` be an orthonormal basis of `1⊥`.
    Then `Pperp := Qᵀ * Mq * Q` is strictly positive definite on `ℝ^{m - 1}` and
    `tr(Pperp⁻¹) = ∑ k, 1 / λ_k ≤ m / (-1ᵀ Mq 1)`! -/
theorem barycenter_ellipsoid_trace_bound {m : ℕ} (hm : 3 ≤ m)
    (Mq : Matrix (Fin m) (Fin m) ℝ) (hMq : Mq.IsHermitian)
    (hones_neg : ∑ i : Fin m, ∑ j : Fin m, Mq i j < 0)
    (hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 → 0 ≤ ∑ i, ∑ j, y i * Mq i j * y j)
    (Q : Matrix (Fin m) (Fin (m - 1)) ℝ)
    (hQTQ : Qᵀ * Q = 1)
    (hQQT : Q * Qᵀ = 1 - ((1 / (m : ℝ)) • Matrix.of fun _ _ : Fin m => (1 : ℝ)))
    (hQ_col : ∀ p : Fin (m - 1), ∑ i : Fin m, Q i p = 0) :
    ∃ hP : (Qᵀ * Mq * Q).IsHermitian,
      (∀ k : Fin (m - 1), 0 < hP.eigenvalues k) ∧
      (∑ k : Fin (m - 1), 1 / hP.eigenvalues k) ≤ (m : ℝ) / (-(∑ i : Fin m, ∑ j : Fin m, Mq i j)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hMq_symm : ∀ i j : Fin m, Mq i j = Mq j i := fun i j => by
    have h := congrFun (congrFun hMq i) j
    simpa [Matrix.conjTranspose_apply] using h.symm
  let Pperp : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := Qᵀ * Mq * Q
  have hP : Pperp.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [Pperp]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hMqT : Mqᵀ = Mq := by ext i j; exact hMq_symm j i
    rw [hMqT, Matrix.mul_assoc]
  have hquad_P : ∀ y : Fin (m - 1) → ℝ,
      ∑ p₁, ∑ p₂, y p₁ * Pperp p₁ p₂ * y p₂ =
        ∑ i, ∑ j, ((Q *ᵥ y) i) * Mq i j * ((Q *ᵥ y) j) := fun y => by
    have hl : ∑ p₁, ∑ p₂, y p₁ * Pperp p₁ p₂ * y p₂ = dotProduct y (Pperp *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
    have hr : ∑ i, ∑ j, ((Q *ᵥ y) i) * Mq i j * ((Q *ᵥ y) j) = dotProduct (Q *ᵥ y) (Mq *ᵥ (Q *ᵥ y)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hl, hr]
    calc dotProduct y (Pperp *ᵥ y)
        = dotProduct y (Qᵀ *ᵥ (Mq *ᵥ (Q *ᵥ y))) := by
            dsimp only [Pperp]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct (Q *ᵥ y) (Mq *ᵥ (Q *ᵥ y)) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hQz_sum : ∀ y : Fin (m - 1) → ℝ, ∑ i : Fin m, (Q *ᵥ y) i = 0 := fun y => by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => by rw [← Finset.sum_mul, hQ_col p, zero_mul]
  have hQz_sq : ∀ y : Fin (m - 1) → ℝ, ∑ i : Fin m, ((Q *ᵥ y) i) ^ 2 = ∑ p : Fin (m - 1), (y p) ^ 2 := fun y => by
    have h1 : ∑ i : Fin m, ((Q *ᵥ y) i) ^ 2 = dotProduct y ((Qᵀ * Q) *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hQTQ, Matrix.one_mulVec]; simp only [dotProduct]
    refine Finset.sum_congr rfl fun p _ => by ring
  -- Step 1: `Pperp ≻ 0` on `ℝ^{m - 1}` (3-line convex-combination proof from `hsub_psd` + `1ᵀ Mq 1 < 0`).
  have hP_pos : ∀ k : Fin (m - 1), 0 < hP.eigenvalues k := by
    intro k
    let y : Fin (m - 1) → ℝ := fun p => (hP.eigenvectorBasis k).ofLp p
    have hy_norm : ∑ p : Fin (m - 1), (y p) ^ 2 = 1 := by
      have h1 := basis_inner_eq_dot Pperp hP k k
      simp only [↓reduceIte] at h1
      simpa [y, sq] using h1
    let z : Fin m → ℝ := Q *ᵥ y
    have hz_norm : ∑ i : Fin m, (z i) ^ 2 = 1 := (hQz_sq y).trans hy_norm
    have hz_sum : ∑ i : Fin m, z i = 0 := hQz_sum y
    have hquad_k : ∑ i, ∑ j, z i * Mq i j * z j = hP.eigenvalues k := by
      rw [← hquad_P y, basis_quad_eq Pperp hP y]
      rw [Finset.sum_eq_single k]
      · have h1 := basis_inner_eq_dot Pperp hP k k
        simp only [↓reduceIte] at h1
        change hP.eigenvalues k * (∑ p, y p * (hP.eigenvectorBasis k).ofLp p) ^ 2 = hP.eigenvalues k
        rw [show ∑ p, y p * (hP.eigenvectorBasis k).ofLp p = 1 from h1]; ring
      · intro j _ hjk
        have h1 := basis_inner_eq_dot Pperp hP k j
        simp only [hjk.symm, ↓reduceIte] at h1
        change hP.eigenvalues j * (∑ p, y p * (hP.eigenvectorBasis j).ofLp p) ^ 2 = 0
        rw [show ∑ p, y p * (hP.eigenvectorBasis j).ofLp p = 0 from h1]; ring
      · intro h; exact absurd (Finset.mem_univ k) h
    have hex_pos : ∃ u : Fin m, 0 < z u := by
      by_contra hall; push Not at hall
      have h0 : ∀ i : Fin m, z i = 0 := fun i =>
        le_antisymm (hall i) (by
          by_contra hlt; push Not at hlt
          have hsum_neg : ∑ j : Fin m, z j < 0 := by
            simpa using Finset.sum_lt_sum (fun j _ => hall j) ⟨i, Finset.mem_univ i, hlt⟩
          linarith)
      have : ∑ i : Fin m, (z i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by rw [h0 i]; ring
      linarith
    have hex_neg : ∃ v : Fin m, z v < 0 := by
      by_contra hall; push Not at hall
      have h0 : ∀ i : Fin m, z i = 0 := fun i =>
        le_antisymm (by
          by_contra hgt; push Not at hgt
          have hsum_pos : 0 < ∑ j : Fin m, z j := by
            simpa using Finset.sum_lt_sum (fun j _ => hall j) ⟨i, Finset.mem_univ i, hgt⟩
          linarith) (hall i)
      have : ∑ i : Fin m, (z i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by rw [h0 i]; ring
      linarith
    obtain ⟨u, hzu⟩ := hex_pos
    obtain ⟨v, hzv⟩ := hex_neg
    by_contra hle; push Not at hle
    set S : ℝ := ∑ i : Fin m, ∑ j : Fin m, Mq i j
    set b0 : ℝ := ∑ i : Fin m, ∑ j : Fin m, Mq i j * z j
    have hexp : ∀ t : ℝ, ∑ i : Fin m, ∑ j : Fin m, (1 + t * z i) * Mq i j * (1 + t * z j) =
        S + 2 * b0 * t + hP.eigenvalues k * t ^ 2 := fun t => by
      have hpt : ∀ i j : Fin m, (1 + t * z i) * Mq i j * (1 + t * z j) =
          Mq i j + t * (Mq i j * z j) + t * (z i * Mq i j) + t ^ 2 * (z i * Mq i j * z j) :=
        fun i j => by ring
      have hsp : ∑ i : Fin m, ∑ j : Fin m, (1 + t * z i) * Mq i j * (1 + t * z j) =
          (∑ i, ∑ j, Mq i j) + t * (∑ i, ∑ j, Mq i j * z j) +
          t * (∑ i, ∑ j, z i * Mq i j) + t ^ 2 * (∑ i, ∑ j, z i * Mq i j * z j) := by
        simp_rw [hpt, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · congr 1
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hsym : ∑ i : Fin m, ∑ j : Fin m, z i * Mq i j = b0 := by
        dsimp only [b0]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hMq_symm i j]; ring
      rw [hsp, hsym, hquad_k]; dsimp only [S, b0]; ring
    set t1 : ℝ := -1 / z u
    set t2 : ℝ := -1 / z v
    have ht1_neg : t1 < 0 := div_neg_of_neg_of_pos (by norm_num) hzu
    have ht2_pos : 0 < t2 := div_pos_of_neg_of_neg (by norm_num) hzv
    have hz1 : 1 + t1 * z u = 0 := by dsimp [t1]; rw [div_mul_cancel₀ _ hzu.ne']; ring
    have hz2 : 1 + t2 * z v = 0 := by dsimp [t2]; rw [div_mul_cancel₀ _ hzv.ne]; ring
    have hf1 : 0 ≤ S + 2 * b0 * t1 + hP.eigenvalues k * t1 ^ 2 := by
      rw [← hexp t1]; exact hsub_psd u (fun i => 1 + t1 * z i) hz1
    have hf2 : 0 ≤ S + 2 * b0 * t2 + hP.eigenvalues k * t2 ^ 2 := by
      rw [← hexp t2]; exact hsub_psd v (fun i => 1 + t2 * z i) hz2
    have hcomb : 0 ≤ t2 * (S + 2 * b0 * t1 + hP.eigenvalues k * t1 ^ 2) +
        (-t1) * (S + 2 * b0 * t2 + hP.eigenvalues k * t2 ^ 2) := by
      nlinarith only [hf1, hf2, ht1_neg, ht2_pos]
    have hid : t2 * (S + 2 * b0 * t1 + hP.eigenvalues k * t1 ^ 2) +
        (-t1) * (S + 2 * b0 * t2 + hP.eigenvalues k * t2 ^ 2) =
        (t2 - t1) * (S + hP.eigenvalues k * (-t1 * t2)) := by ring
    have hneg_prod : 0 < -t1 * t2 := mul_pos (by linarith) ht2_pos
    have ha_le : hP.eigenvalues k * (-t1 * t2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hneg_prod.le
    nlinarith only [hcomb, hid, ht1_neg, ht2_pos, hones_neg, ha_le]
  -- Step 2: 5-line Barycenter-Ellipsoid Trace Cancellation!
  refine ⟨hP, hP_pos, ?_⟩
  let u : Fin (m - 1) → Fin (m - 1) → ℝ := fun k p => (hP.eigenvectorBasis k).ofLp p
  let lam : Fin (m - 1) → ℝ := fun k => hP.eigenvalues k
  set S : ℝ := ∑ i : Fin m, ∑ j : Fin m, Mq i j
  set ρ₀ : ℝ := -S / (m : ℝ) ^ 2
  have hρ₀_pos : 0 < ρ₀ := div_pos (by linarith) (sq_pos_of_pos hm_pos)
  let c₀ : Fin m → ℝ := fun _ => 1 / (m : ℝ)
  let bvec : Fin (m - 1) → ℝ := fun p => ∑ i : Fin m, Q i p * ∑ j : Fin m, Mq i j * c₀ j
  let bk : Fin (m - 1) → ℝ := fun k => ∑ p : Fin (m - 1), bvec p * u k p
  let ystar : Fin (m - 1) → ℝ := fun p => -∑ k : Fin (m - 1), (bk k / lam k) * u k p
  have hystar_coord : ∀ k : Fin (m - 1), ∑ p : Fin (m - 1), ystar p * u k p = -(bk k / lam k) := fun k => by
    dsimp only [ystar]
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single k]
    · rw [← Finset.mul_sum]
      have h1 := basis_inner_eq_dot Pperp hP k k; simp only [↓reduceIte] at h1
      change -((bk k / lam k) * ∑ p, u k p * u k p) = -(bk k / lam k)
      rw [h1, mul_one]
    · intro j _ hjk
      rw [← Finset.mul_sum]
      have h1 := basis_inner_eq_dot Pperp hP j k; simp only [hjk, ↓reduceIte] at h1
      change (bk j / lam j) * ∑ p, u j p * u k p = 0
      rw [h1, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  set Qstar : ℝ := ∑ k : Fin (m - 1), (bk k) ^ 2 / lam k
  set Nstar : ℝ := ∑ k : Fin (m - 1), (bk k) ^ 2 / (lam k) ^ 2
  set R2 : ℝ := ρ₀ + Qstar
  have hystar_norm : ∑ p : Fin (m - 1), (ystar p) ^ 2 = Nstar := by
    have hp := basis_parseval Pperp hP ystar ystar
    have hl : ∑ p : Fin (m - 1), ystar p * ystar p = ∑ p : Fin (m - 1), (ystar p) ^ 2 :=
      Finset.sum_congr rfl fun p _ => by ring
    rw [← hl, ← hp]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (∑ p, ystar p * u k p) * (∑ p, ystar p * u k p) = (bk k) ^ 2 / (lam k) ^ 2
    rw [hystar_coord k]; ring
  have hcomplete : ∀ z : Fin (m - 1) → ℝ,
      ∑ i : Fin m, ∑ j : Fin m,
        (c₀ i + (Q *ᵥ (ystar + z)) i) * Mq i j * (c₀ j + (Q *ᵥ (ystar + z)) j) =
      (∑ k : Fin (m - 1), lam k * (∑ p : Fin (m - 1), z p * u k p) ^ 2) - R2 := by
    intro z
    set y : Fin (m - 1) → ℝ := ystar + z
    have hpt : ∀ i j : Fin m, (c₀ i + (Q *ᵥ y) i) * Mq i j * (c₀ j + (Q *ᵥ y) j) =
        c₀ i * Mq i j * c₀ j + (Q *ᵥ y) i * Mq i j * c₀ j + c₀ i * Mq i j * (Q *ᵥ y) j +
        (Q *ᵥ y) i * Mq i j * (Q *ᵥ y) j := fun i j => by ring
    have hsp : ∑ i : Fin m, ∑ j : Fin m, (c₀ i + (Q *ᵥ y) i) * Mq i j * (c₀ j + (Q *ᵥ y) j) =
        (∑ i, ∑ j, c₀ i * Mq i j * c₀ j) + (∑ i, ∑ j, (Q *ᵥ y) i * Mq i j * c₀ j) +
        (∑ i, ∑ j, c₀ i * Mq i j * (Q *ᵥ y) j) + (∑ i, ∑ j, (Q *ᵥ y) i * Mq i j * (Q *ᵥ y) j) := by
      simp_rw [hpt, Finset.sum_add_distrib]
    rw [hsp]
    have h00 : ∑ i : Fin m, ∑ j : Fin m, c₀ i * Mq i j * c₀ j = -ρ₀ := by
      dsimp only [c₀, ρ₀, S]
      have hmul_out : ∑ i : Fin m, ∑ j : Fin m, 1 / (m : ℝ) * Mq i j * (1 / (m : ℝ)) =
          (1 / (m : ℝ) ^ 2) * ∑ i : Fin m, ∑ j : Fin m, Mq i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmul_out]; ring
    have h10 : ∑ i : Fin m, ∑ j : Fin m, (Q *ᵥ y) i * Mq i j * c₀ j = ∑ p : Fin (m - 1), bvec p * y p := by
      have h1 : ∀ i : Fin m, ∑ j : Fin m, (Q *ᵥ y) i * Mq i j * c₀ j =
          ∑ p : Fin (m - 1), (Q i p * y p) * (∑ j : Fin m, Mq i j * c₀ j) := fun i => by
        calc ∑ j : Fin m, (Q *ᵥ y) i * Mq i j * c₀ j
            = (Q *ᵥ y) i * ∑ j : Fin m, Mq i j * c₀ j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ p : Fin (m - 1), Q i p * y p) * ∑ j : Fin m, Mq i j * c₀ j := rfl
          _ = ∑ p : Fin (m - 1), (Q i p * y p) * ∑ j : Fin m, Mq i j * c₀ j := Finset.sum_mul _ _ _
      have h2 : ∑ i : Fin m, ∑ j : Fin m, (Q *ᵥ y) i * Mq i j * c₀ j =
          ∑ i : Fin m, ∑ p : Fin (m - 1), (Q i p * y p) * (∑ j : Fin m, Mq i j * c₀ j) :=
        Finset.sum_congr rfl fun i _ => h1 i
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [bvec]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h01 : ∑ i : Fin m, ∑ j : Fin m, c₀ i * Mq i j * (Q *ᵥ y) j = ∑ p : Fin (m - 1), bvec p * y p := by
      rw [← h10, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hMq_symm i j]; ring
    have h11 : ∑ i : Fin m, ∑ j : Fin m, (Q *ᵥ y) i * Mq i j * (Q *ᵥ y) j =
        ∑ k : Fin (m - 1), lam k * (∑ p : Fin (m - 1), y p * u k p) ^ 2 := by
      rw [← hquad_P y, basis_quad_eq Pperp hP y]
    have hby : ∑ p : Fin (m - 1), bvec p * y p = ∑ k : Fin (m - 1), bk k * (∑ p : Fin (m - 1), y p * u k p) :=
      (basis_parseval Pperp hP bvec y).symm
    rw [h00, h10, h01, h11, hby]
    have hcoord : ∀ k : Fin (m - 1), ∑ p : Fin (m - 1), y p * u k p =
        -(bk k / lam k) + ∑ p : Fin (m - 1), z p * u k p := fun k => by
      dsimp only [y, Pi.add_apply]
      simp_rw [add_mul, Finset.sum_add_distrib, hystar_coord k]
    have hsum_eq : (∑ k : Fin (m - 1), bk k * (∑ p : Fin (m - 1), y p * u k p)) +
        (∑ k : Fin (m - 1), bk k * (∑ p : Fin (m - 1), y p * u k p)) +
        (∑ k : Fin (m - 1), lam k * (∑ p : Fin (m - 1), y p * u k p) ^ 2) =
        (∑ k : Fin (m - 1), lam k * (∑ p : Fin (m - 1), z p * u k p) ^ 2) - Qstar := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      dsimp only [Qstar]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcoord k]; have hlk : lam k ≠ 0 := (hP_pos k).ne'; field_simp [hlk]; ring
    dsimp only [R2]; linarith
  -- Per-vertex bound `R² * q_v ≤ c_v²`:
  let av : Fin m → Fin (m - 1) → ℝ := fun v p => Q v p
  let qv : Fin m → ℝ := fun v => ∑ k : Fin (m - 1), (∑ p : Fin (m - 1), av v p * u k p) ^ 2 / lam k
  let cv : Fin m → ℝ := fun v => c₀ v + (Q *ᵥ ystar) v
  have hper_v : ∀ v : Fin m, R2 * qv v ≤ (cv v) ^ 2 := by
    intro v
    have hsum_av2 : ∑ k : Fin (m - 1), (∑ p : Fin (m - 1), av v p * u k p) ^ 2 = 1 - 1 / (m : ℝ) := by
      have hp := basis_parseval Pperp hP (av v) (av v)
      have h1 : ∑ k : Fin (m - 1), (∑ p : Fin (m - 1), av v p * u k p) ^ 2 =
          ∑ p : Fin (m - 1), av v p * av v p := by
        simpa [sq] using hp
      rw [h1]
      have h2 := congrFun (congrFun hQQT v) v
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, ↓reduceIte,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, mul_one] at h2
      exact h2
    have hqv_pos : 0 < qv v := by
      have hex : ∃ k : Fin (m - 1), 0 < (∑ p : Fin (m - 1), av v p * u k p) ^ 2 := by
        by_contra hall; push Not at hall
        have h0 : ∑ k : Fin (m - 1), (∑ p : Fin (m - 1), av v p * u k p) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k _ => le_antisymm (hall k) (sq_nonneg _)
        have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hpos : (0 : ℝ) < 1 - 1 / (m : ℝ) := by
          rw [sub_pos, div_lt_one hm_pos]; linarith
        linarith
      obtain ⟨k₁, hk₁⟩ := hex
      exact lt_of_lt_of_le (div_pos hk₁ (hP_pos k₁))
        (Finset.single_le_sum (f := fun k => (∑ p : Fin (m - 1), av v p * u k p) ^ 2 / lam k)
          (fun k _ => div_nonneg (sq_nonneg _) (hP_pos k).le) (Finset.mem_univ k₁))
    let zv : Fin (m - 1) → ℝ := fun p =>
      -(cv v / qv v) * ∑ k : Fin (m - 1), ((∑ j : Fin (m - 1), av v j * u k j) / lam k) * u k p
    have hzv_coord : ∀ k : Fin (m - 1), ∑ p : Fin (m - 1), zv p * u k p =
        -(cv v / qv v) * ((∑ j : Fin (m - 1), av v j * u k j) / lam k) := fun k => by
      dsimp only [zv]
      have ht : ∀ p : Fin (m - 1),
          (-(cv v / qv v) * ∑ j : Fin (m - 1), ((∑ l, av v l * u j l) / lam j) * u j p) * u k p =
          -(cv v / qv v) * ∑ j : Fin (m - 1), ((∑ l, av v l * u j l) / lam j) * (u j p * u k p) := fun p => by
        rw [mul_assoc, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [ht, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      rw [Finset.sum_eq_single k]
      · rw [← Finset.mul_sum]
        have h1 := basis_inner_eq_dot Pperp hP k k; simp only [↓reduceIte] at h1
        change ((∑ l, av v l * u k l) / lam k) * ∑ p, u k p * u k p = _
        rw [h1, mul_one]
      · intro j _ hjk
        rw [← Finset.mul_sum]
        have h1 := basis_inner_eq_dot Pperp hP j k; simp only [hjk, ↓reduceIte] at h1
        change ((∑ l, av v l * u j l) / lam j) * ∑ p, u j p * u k p = 0
        rw [h1, mul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hxv_zero : c₀ v + (Q *ᵥ (ystar + zv)) v = 0 := by
      rw [Matrix.mulVec_add, Pi.add_apply, ← add_assoc]
      change cv v + ∑ p : Fin (m - 1), av v p * zv p = 0
      have hdot : ∑ p : Fin (m - 1), av v p * zv p =
          ∑ k : Fin (m - 1), (∑ p, av v p * u k p) * (∑ p, zv p * u k p) :=
        (basis_parseval Pperp hP (av v) zv).symm
      rw [hdot]; simp_rw [hzv_coord]
      have hrew : ∑ k : Fin (m - 1), (∑ p, av v p * u k p) *
            (-(cv v / qv v) * ((∑ j, av v j * u k j) / lam k)) =
          -(cv v / qv v) * qv v := by
        dsimp only [qv]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hrew]; field_simp [hqv_pos.ne']; ring
    have hpsd_v := hsub_psd v (fun i => c₀ i + (Q *ᵥ (ystar + zv)) i) hxv_zero
    rw [hcomplete zv] at hpsd_v
    have hquad_zv : ∑ k : Fin (m - 1), lam k * (∑ p : Fin (m - 1), zv p * u k p) ^ 2 = (cv v) ^ 2 / qv v := by
      simp_rw [hzv_coord]
      have hrew : ∑ k : Fin (m - 1), lam k * (-(cv v / qv v) * ((∑ j, av v j * u k j) / lam k)) ^ 2 =
          ((cv v) ^ 2 / (qv v) ^ 2) * qv v := by
        dsimp only [qv]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by have hlk := (hP_pos k).ne'; field_simp [hlk]
      rw [hrew]; field_simp [hqv_pos.ne']
    rw [hquad_zv] at hpsd_v
    have hle_div : R2 ≤ (cv v) ^ 2 / qv v := by linarith
    exact (le_div_iff₀ hqv_pos).mp hle_div
  -- Sum over `v : Fin m` and cancel `T * Qstar`!
  set T : ℝ := ∑ k : Fin (m - 1), 1 / lam k
  have hsum_qv : ∑ v : Fin m, qv v = T := by
    dsimp only [qv, T]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_div]
    congr 1
    have h1 : ∀ v : Fin m, (∑ p : Fin (m - 1), av v p * u k p) ^ 2 = ((Q *ᵥ u k) v) ^ 2 := fun v => rfl
    simp_rw [h1, hQz_sq (u k)]
    have h2 := basis_inner_eq_dot Pperp hP k k; simp only [↓reduceIte] at h2
    simpa [u, sq] using h2
  have hsum_cv2 : ∑ v : Fin m, (cv v) ^ 2 = 1 / (m : ℝ) + Nstar := by
    have ht : ∀ v : Fin m, (cv v) ^ 2 = 1 / (m : ℝ) ^ 2 + (2 / (m : ℝ)) * (Q *ᵥ ystar) v + ((Q *ᵥ ystar) v) ^ 2 :=
      fun v => by dsimp only [cv, c₀]; ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hQz_sum ystar, mul_zero, add_zero, hQz_sq ystar, hystar_norm]
    field_simp [hm_pos.ne']
  have hNstar_le : Nstar ≤ T * Qstar := by
    dsimp only [Nstar, Qstar]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hleT : 1 / lam k ≤ T :=
      Finset.single_le_sum (fun j _ => one_div_nonneg.mpr (hP_pos j).le) (Finset.mem_univ k)
    have hterm : (bk k) ^ 2 / (lam k) ^ 2 = (1 / lam k) * ((bk k) ^ 2 / lam k) := by ring
    rw [hterm]
    exact mul_le_mul_of_nonneg_right hleT (div_nonneg (sq_nonneg _) (hP_pos k).le)
  have hsum_bd := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hper_v v
  rw [← Finset.mul_sum, hsum_qv, hsum_cv2] at hsum_bd
  have hTρ : T * ρ₀ ≤ 1 / (m : ℝ) := by dsimp only [R2] at hsum_bd; linarith
  have hfinal : T ≤ (m : ℝ) / (-S) := by
    rw [le_div_iff₀ (by linarith : 0 < -S)]
    have hmul := mul_le_mul_of_nonneg_right hTρ (sq_pos_of_pos hm_pos).le
    have hl : T * ρ₀ * (m : ℝ) ^ 2 = T * (-S) := by dsimp only [ρ₀]; field_simp [hm_pos.ne']
    have hr : 1 / (m : ℝ) * (m : ℝ) ^ 2 = (m : ℝ) := by field_simp [hm_pos.ne']
    linarith
  exact hfinal

/-- **Inverse-Frobenius Domination from `Pperp + I ≼ q² B_redᵀ B_red` (Zero `w`, Zero `q₀`!):** -/
theorem Bred_inv_frob_le_of_Pperp_dom {d : ℕ}
    (Pperp : Matrix (Fin d) (Fin d) ℝ) (hP : Pperp.IsHermitian)
    (hlam_pos : ∀ k : Fin d, 0 < hP.eigenvalues k)
    (q : ℝ) (hq_pos : 0 < q)
    (B_red : Matrix (Fin d) (Fin d) ℝ)
    (hdom : ∀ y : Fin d → ℝ,
      (∑ i, ∑ j, y i * Pperp i j * y j) + (∑ i, (y i) ^ 2) ≤ q ^ 2 * ∑ p, ((B_red *ᵥ y) p) ^ 2) :
    ∃ N_red : Matrix (Fin d) (Fin d) ℝ,
      B_red * N_red = 1 ∧
      (1 / q ^ 2) * ∑ p₁, ∑ p₂, (N_red p₁ p₂) ^ 2 ≤ ∑ k : Fin d, 1 / (hP.eigenvalues k + 1) := by
  let u : Fin d → Fin d → ℝ := fun k i => (hP.eigenvectorBasis k).ofLp i
  have hdet_ne : B_red.det ≠ 0 := by
    intro hdet0
    obtain ⟨y, hy_ne, hy_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hdom_y := hdom y
    rw [hy_ker] at hdom_y
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero] at hdom_y
    have hP_nn : 0 ≤ ∑ i, ∑ j, y i * Pperp i j * y j := by
      rw [basis_quad_eq Pperp hP y]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hlam_pos k).le (sq_nonneg _)
    have hy2_pos : 0 < ∑ i : Fin d, (y i) ^ 2 := by
      have hex : ∃ i, y i ≠ 0 := by by_contra h; push Not at h; exact hy_ne (funext h)
      obtain ⟨i₀, hi₀⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
        (Finset.single_le_sum (fun i _ => sq_nonneg (y i)) (Finset.mem_univ i₀))
    linarith
  have hdet_unit : IsUnit B_red.det := isUnit_iff_ne_zero.mpr hdet_ne
  let N_red : Matrix (Fin d) (Fin d) ℝ := B_red⁻¹
  have hBN : B_red * N_red = 1 := Matrix.mul_nonsing_inv B_red hdet_unit
  have hrow_bd : ∀ k : Fin d, ∑ j : Fin d, (∑ i : Fin d, u k i * N_red i j) ^ 2 ≤ q ^ 2 / (hP.eigenvalues k + 1) := by
    intro k
    let vk : Fin d → ℝ := fun j => ∑ i : Fin d, u k i * N_red i j
    set Svk : ℝ := ∑ j : Fin d, (vk j) ^ 2
    have hSvk_nn : 0 ≤ Svk := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hS0 : Svk = 0
    · rw [hS0]
      exact div_nonneg (sq_nonneg q) (by linarith [hlam_pos k])
    · have hSvk_pos : 0 < Svk := lt_of_le_of_ne hSvk_nn (Ne.symm hS0)
      let y : Fin d → ℝ := N_red *ᵥ vk
      have hBy : B_red *ᵥ y = vk := by
        dsimp only [y]; rw [Matrix.mulVec_mulVec, hBN, Matrix.one_mulVec]
      have hcoord_k : ∑ i : Fin d, y i * u k i = Svk := by
        dsimp only [y, Matrix.mulVec, dotProduct]
        have h1 : ∀ i : Fin d, (∑ j : Fin d, N_red i j * vk j) * u k i =
            ∑ j : Fin d, (u k i * N_red i j) * vk j := fun i => by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul]; dsimp [vk]; ring
      have hdom_y := hdom y
      rw [hBy, basis_quad_eq Pperp hP y] at hdom_y
      have hp := basis_parseval Pperp hP y y
      have hy2 : ∑ i : Fin d, (y i) ^ 2 = ∑ l : Fin d, (∑ i : Fin d, y i * u l i) ^ 2 := by
        simpa [u, sq] using hp.symm
      rw [hy2, ← Finset.sum_add_distrib] at hdom_y
      have hsingle : (hP.eigenvalues k + 1) * Svk ^ 2 ≤ q ^ 2 * Svk := by
        have hle : (hP.eigenvalues k + 1) * (∑ i : Fin d, y i * u k i) ^ 2 ≤
            ∑ l : Fin d, (hP.eigenvalues l * (∑ i : Fin d, y i * u l i) ^ 2 + (∑ i : Fin d, y i * u l i) ^ 2) := by
          have heq : (hP.eigenvalues k + 1) * (∑ i : Fin d, y i * u k i) ^ 2 =
              hP.eigenvalues k * (∑ i : Fin d, y i * u k i) ^ 2 + (∑ i : Fin d, y i * u k i) ^ 2 := by ring
          rw [heq]
          exact Finset.single_le_sum
            (f := fun l => hP.eigenvalues l * (∑ i : Fin d, y i * u l i) ^ 2 + (∑ i : Fin d, y i * u l i) ^ 2)
            (fun l _ => add_nonneg (mul_nonneg (hlam_pos l).le (sq_nonneg _)) (sq_nonneg _))
            (Finset.mem_univ k)
        rw [hcoord_k] at hle
        exact hle.trans hdom_y
      rw [le_div_iff₀ (by linarith [hlam_pos k])]
      have hle' : Svk * (hP.eigenvalues k + 1) * Svk ≤ q ^ 2 * Svk := by linarith
      exact le_of_mul_le_mul_right hle' hSvk_pos
  refine ⟨N_red, hBN, ?_⟩
  have hfrob : ∑ p₁ : Fin d, ∑ p₂ : Fin d, (N_red p₁ p₂) ^ 2 =
      ∑ k : Fin d, ∑ j : Fin d, (∑ i : Fin d, u k i * N_red i j) ^ 2 := by
    trans (∑ j : Fin d, ∑ i : Fin d, (N_red i j) ^ 2)
    · exact Finset.sum_comm
    · trans (∑ j : Fin d, ∑ k : Fin d, (∑ i : Fin d, u k i * N_red i j) ^ 2)
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hp := basis_parseval Pperp hP (fun i => N_red i j) (fun i => N_red i j)
        have h1 : ∑ i : Fin d, N_red i j * N_red i j = ∑ i : Fin d, (N_red i j) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by ring
        have h2 : ∑ k : Fin d, (∑ i : Fin d, N_red i j * u k i) * (∑ i : Fin d, N_red i j * u k i) =
            ∑ k : Fin d, (∑ i : Fin d, u k i * N_red i j) ^ 2 :=
          Finset.sum_congr rfl fun k _ => by
            have : ∑ i : Fin d, N_red i j * u k i = ∑ i : Fin d, u k i * N_red i j :=
              Finset.sum_congr rfl fun i _ => mul_comm _ _
            rw [this, sq]
        rw [← h1, ← hp, h2]
      · exact Finset.sum_comm
  rw [hfrob]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hrow_bd k
  have hrhs : ∑ k : Fin d, q ^ 2 / (hP.eigenvalues k + 1) = q ^ 2 * ∑ k : Fin d, 1 / (hP.eigenvalues k + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hrhs] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr (sq_nonneg q))
  have hcancel : (1 / q ^ 2) * (q ^ 2 * ∑ k : Fin d, 1 / (hP.eigenvalues k + 1)) =
      ∑ k : Fin d, 1 / (hP.eigenvalues k + 1) := by
    field_simp [hq_pos.ne']
  linarith

/-- **Zero-In-Regularity Eigenvalue Bound `‖μ‖ ≤ r` for `B_red = Qᵀ A Q`:**
    When `A` is `0-1` and `r`-out-regular (`A * 1 = r • 1`), `Aᵀ * Q = Q * B_redᵀ`, so every
    complex eigenvalue `μ` of `B_red` is an eigenvalue of `Aᵀ` on `1⊥` and satisfies `‖μ‖ ≤ r`
    by the `ℓ₁`-norm bound on `Aᵀ` (ZERO in-regularity!). -/
lemma outRegular_Bred_eig_le_r {m r : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hrow : ∀ i, ∑ j, A i j = (r : ℝ))
    (Q : Matrix (Fin m) (Fin (m - 1)) ℝ)
    (hQTQ : Qᵀ * Q = 1)
    (hQQT : Q * Qᵀ = 1 - ((1 / (m : ℝ)) • Matrix.of fun _ _ : Fin m => (1 : ℝ)))
    (hQ_col : ∀ p : Fin (m - 1), ∑ i : Fin m, Q i p = 0)
    (μ : ℂ)
    (hdet0 : (μ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ) -
      (Qᵀ * A * Q).map Complex.ofRealHom).det = 0) :
    ‖μ‖ ≤ (r : ℝ) := by
  let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  let B_red : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := Qᵀ * A * Q
  have hQTJ : Qᵀ * J = 0 := by
    ext p j; rw [Matrix.mul_apply]; simp [J, Matrix.transpose_apply, hQ_col p]
  have hAJ : A * J = (r : ℝ) • J := by
    ext i j; simp [Matrix.mul_apply, J, hrow i]
  have hQTA_QQT : Qᵀ * A * (Q * Qᵀ) = Qᵀ * A := by
    rw [hQQT, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc, hAJ, Matrix.mul_smul,
      hQTJ, smul_zero, smul_zero, sub_zero]
  have hATQ : Aᵀ * Q = Q * B_redᵀ := by
    have h := congrArg Matrix.transpose hQTA_QQT
    have h1 : (Qᵀ * A * (Q * Qᵀ))ᵀ = Q * B_redᵀ := by
      dsimp only [B_red]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have h2 : (Qᵀ * A)ᵀ = Aᵀ * Q := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [h1, h2] at h; exact h.symm
  let B_redC : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ := B_red.map Complex.ofRealHom
  let QC : Matrix (Fin m) (Fin (m - 1)) ℂ := Q.map Complex.ofRealHom
  let AC : Matrix (Fin m) (Fin m) ℂ := A.map Complex.ofRealHom
  have hdetT : (μ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ) - B_redCᵀ).det = 0 := by
    have htr : (μ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ) - B_redC)ᵀ =
        μ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ) - B_redCᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
    rw [← htr, Matrix.det_transpose]; exact hdet0
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hBTv : B_redCᵀ *ᵥ v = μ • v := by
    have h1 : μ • v - B_redCᵀ *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hv_ker
    exact (sub_eq_zero.mp h1).symm
  let x : Fin m → ℂ := QC *ᵥ v
  have hx_ne : x ≠ 0 := by
    intro hx0; apply hv_ne
    have hQTQC : QCᵀ * QC = 1 := by
      have := congrArg (Matrix.map · Complex.ofRealHom) hQTQ
      simpa [QC, Matrix.map_mul, Matrix.map_one, Matrix.transpose_map] using this
    calc v = (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (QCᵀ * QC) *ᵥ v := by rw [hQTQC]
      _ = QCᵀ *ᵥ x := by dsimp only [x]; rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hx0, Matrix.mulVec_zero]
  have hATx : ACᵀ *ᵥ x = μ • x := by
    have hATQC : ACᵀ * QC = QC * B_redCᵀ := by
      have := congrArg (Matrix.map · Complex.ofRealHom) hATQ
      simpa [AC, QC, B_redC, Matrix.map_mul, Matrix.transpose_map] using this
    calc ACᵀ *ᵥ x = (ACᵀ * QC) *ᵥ v := by dsimp only [x]; rw [Matrix.mulVec_mulVec]
      _ = (QC * B_redCᵀ) *ᵥ v := by rw [hATQC]
      _ = QC *ᵥ (B_redCᵀ *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
      _ = μ • x := by rw [hBTv, Matrix.mulVec_smul]
  have hx1_pos : 0 < ∑ i : Fin m, ‖x i‖ := by
    have hex : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hx_ne (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    exact lt_of_lt_of_le (norm_pos_iff.mpr hi₀)
      (Finset.single_le_sum (fun i _ => norm_nonneg (x i)) (Finset.mem_univ i₀))
  have hl1 : ‖μ‖ * ∑ j : Fin m, ‖x j‖ ≤ (r : ℝ) * ∑ i : Fin m, ‖x i‖ := by
    calc ‖μ‖ * ∑ j : Fin m, ‖x j‖
        = ∑ j : Fin m, ‖μ * x j‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => (norm_mul μ (x j)).symm
      _ = ∑ j : Fin m, ‖(ACᵀ *ᵥ x) j‖ := by
            refine Finset.sum_congr rfl fun j _ => by
              have h := congrFun hATx j; simp only [Pi.smul_apply, smul_eq_mul] at h; rw [h]
      _ ≤ ∑ j : Fin m, ∑ i : Fin m, ‖AC i j * x i‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
            exact norm_sum_le _ _
      _ = ∑ i : Fin m, ∑ j : Fin m, A i j * ‖x i‖ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hAnn : 0 ≤ A i j := by rcases hA01 i j with h | h <;> linarith
            rw [norm_mul]
            have hAC : ‖AC i j‖ = A i j := by simp [AC, Complex.norm_real, Real.norm_of_nonneg hAnn]
            rw [hAC]
      _ = (r : ℝ) * ∑ i : Fin m, ‖x i‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hrow i]
  exact le_of_mul_le_mul_right hl1 hx1_pos

/-- **Universal Barycenter-Ellipsoid Complex Schur Spectral Data (NO `hM_psd`, NO `w`, NO `q₀`, NO In-Regularity!):**
    For ANY `q ≥ 3`, `r ≥ 2`, `m = q * r`, ANY `r`-out-regular `0-1` matrix `A`, assuming ONLY that
    all `(m - 1) × (m - 1)` principal submatrices of `M̃_{Φ_q}(A)` are PSD (`hsub_psd`),
    produces the `m - 1` complex Schur eigenvalues `d` of `B_red = Qᵀ A Q` satisfying ALL SIX bounds:
    `0 < ‖d j‖`, `‖d j‖ ≤ r`, `∑ ‖d j‖² ≤ (q - 1) r²`, `(1/q²) ∑ (‖d j‖²)⁻¹ < (qr - 1)/(2qr - 1)`,
    `∑ (d j)^k = tr(A^k) - r^k`, and conjugate symmetry! -/
theorem reduced_B_spectral_data_subpsd {q m r : ℕ} (hq : 3 ≤ q) (hr : 2 ≤ r) (hm : m = q * r)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hrow : ∀ i, ∑ j, A i j = (r : ℝ))
    (hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ (q : ℝ) ^ 2 * ((∑ i, (∑ j, A i j * y j) ^ 2) -
            (∑ i, ∑ j, A i j * y j) ^ 2 / ((m : ℝ) - 1)) +
          ((∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2)) :
    ∃ d : Fin (m - 1) → ℂ,
      (∀ j, 0 < ‖d j‖) ∧
      (∀ j, ‖d j‖ ≤ (r : ℝ)) ∧
      (∑ j, ‖d j‖ ^ 2 ≤ ((q : ℝ) - 1) * (r : ℝ) ^ 2) ∧
      ((1 / (q : ℝ) ^ 2) * ∑ j, (‖d j‖ ^ 2)⁻¹ < ((q : ℝ) * (r : ℝ) - 1) / (2 * (q : ℝ) * (r : ℝ) - 1)) ∧
      (∀ k : ℕ, 1 ≤ k → ∑ j, (d j) ^ k = ((A ^ k).trace : ℂ) - ((r : ℂ) ^ k)) ∧
      ((Finset.univ.val.map d).map (starRingEnd ℂ) = Finset.univ.val.map d) := by
  have hm6 : 6 ≤ m := by nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm6
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm_eq : (m : ℝ) = (q : ℝ) * (r : ℝ) := by exact_mod_cast hm
  let dIn : Fin m → ℝ := fun j => ∑ k : Fin m, A k j
  let Mq : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    (q : ℝ) ^ 2 * ((∑ k : Fin m, A k i * A k j) - dIn i * dIn j / ((m : ℝ) - 1)) +
      (1 - if i = j then (1 : ℝ) else 0)
  have hMq : Mq.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Mq, Matrix.of_apply]
    have h1 : ∑ k : Fin m, A k j * A k i = ∑ k : Fin m, A k i * A k j :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h1, mul_comm (dIn j)]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hMq_quad : ∀ y : Fin m → ℝ,
      ∑ i : Fin m, ∑ j : Fin m, y i * Mq i j * y j =
        (q : ℝ) ^ 2 * ((∑ k : Fin m, (∑ j : Fin m, A k j * y j) ^ 2) -
          (∑ k : Fin m, ∑ j : Fin m, A k j * y j) ^ 2 / ((m : ℝ) - 1)) +
        ((∑ i : Fin m, y i) ^ 2 - ∑ i : Fin m, (y i) ^ 2) := fun y => by
    have hterm : ∀ i j : Fin m, y i * Mq i j * y j =
        (q : ℝ) ^ 2 * (∑ k : Fin m, (A k i * y i) * (A k j * y j)) -
        ((q : ℝ) ^ 2 / ((m : ℝ) - 1)) * ((dIn i * y i) * (dIn j * y j)) +
        y i * y j - (if i = j then (y i) ^ 2 else 0) := fun i j => by
      simp only [Mq, Matrix.of_apply]
      have hsum : y i * (∑ k, A k i * A k j) * y j = ∑ k, (A k i * y i) * (A k j * y j) := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have : y i * ((q : ℝ) ^ 2 * ((∑ k, A k i * A k i) - dIn i * dIn i / ((m : ℝ) - 1)) + (1 - 1)) * y i =
            (q : ℝ) ^ 2 * (y i * (∑ k, A k i * A k i) * y i) -
            ((q : ℝ) ^ 2 / ((m : ℝ) - 1)) * ((dIn i * y i) * (dIn i * y i)) := by ring
        rw [this, hsum]; ring
      · simp only [hij, ↓reduceIte]
        have : y i * ((q : ℝ) ^ 2 * ((∑ k, A k i * A k j) - dIn i * dIn j / ((m : ℝ) - 1)) + (1 - 0)) * y j =
            (q : ℝ) ^ 2 * (y i * (∑ k, A k i * A k j) * y j) -
            ((q : ℝ) ^ 2 / ((m : ℝ) - 1)) * ((dIn i * y i) * (dIn j * y j)) + y i * y j := by ring
        rw [this, hsum]; ring
    simp_rw [hterm]
    have hsplit : ∑ i : Fin m, ∑ j : Fin m,
        ((q : ℝ) ^ 2 * (∑ k : Fin m, (A k i * y i) * (A k j * y j)) -
          ((q : ℝ) ^ 2 / ((m : ℝ) - 1)) * ((dIn i * y i) * (dIn j * y j)) +
          y i * y j - (if i = j then (y i) ^ 2 else 0)) =
        (q : ℝ) ^ 2 * (∑ i, ∑ j, ∑ k, (A k i * y i) * (A k j * y j)) -
        ((q : ℝ) ^ 2 / ((m : ℝ) - 1)) * (∑ i, ∑ j, (dIn i * y i) * (dIn j * y j)) +
        (∑ i, ∑ j, y i * y j) - (∑ i, ∑ j, if i = j then (y i) ^ 2 else 0) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hS1 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (A k i * y i) * (A k j * y j) =
        ∑ k : Fin m, (∑ j : Fin m, A k j * y j) ^ 2 := by
      calc ∑ i, ∑ j, ∑ k, (A k i * y i) * (A k j * y j)
          = ∑ i, ∑ k, ∑ j, (A k i * y i) * (A k j * y j) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, (A k i * y i) * (A k j * y j) := Finset.sum_comm
        _ = ∑ k, (∑ j, A k j * y j) ^ 2 := Finset.sum_congr rfl fun k _ => by
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hS2 : ∑ i : Fin m, ∑ j : Fin m, (dIn i * y i) * (dIn j * y j) =
        (∑ k : Fin m, ∑ j : Fin m, A k j * y j) ^ 2 := by
      have hsum : ∑ i : Fin m, dIn i * y i = ∑ k : Fin m, ∑ j : Fin m, A k j * y j := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => by dsimp [dIn]; rw [Finset.sum_mul]
      rw [← hsum, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hS3 : ∑ i : Fin m, ∑ j : Fin m, y i * y j = (∑ i : Fin m, y i) ^ 2 := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hS4 : ∑ i : Fin m, ∑ j : Fin m, (if i = j then (y i) ^ 2 else 0) = ∑ i : Fin m, (y i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hS1, hS2, hS3, hS4]; ring
  have hones_eq : ∑ i : Fin m, ∑ j : Fin m, Mq i j = -((m : ℝ) * (2 * (m : ℝ) - 1) / ((m : ℝ) - 1)) := by
    have h1 := hMq_quad (fun _ => (1 : ℝ))
    simp only [one_mul, mul_one, one_pow, hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [h1, hm_eq]
    have hden : (q : ℝ) * (r : ℝ) - 1 ≠ 0 := by rw [← hm_eq]; exact hm1_pos.ne'
    field_simp [hden]; ring
  have hones_neg : ∑ i : Fin m, ∑ j : Fin m, Mq i j < 0 := by
    rw [hones_eq]
    have hpos : 0 < (m : ℝ) * (2 * (m : ℝ) - 1) / ((m : ℝ) - 1) :=
      div_pos (mul_pos hm_pos (by linarith)) hm1_pos
    linarith
  obtain ⟨Q, hQTQ, hQQT, hQ_col⟩ := exists_orthonormal_compl_ones (by omega : 2 ≤ m)
  obtain ⟨hP, hP_pos, htr_le⟩ := barycenter_ellipsoid_trace_bound (by omega : 3 ≤ m) Mq hMq hones_neg
    (fun v y hyv => by rw [hMq_quad y]; exact hsub_psd v y hyv) Q hQTQ hQQT hQ_col
  have htr_bound : ∑ k : Fin (m - 1), 1 / hP.eigenvalues k ≤ ((q : ℝ) * (r : ℝ) - 1) / (2 * (q : ℝ) * (r : ℝ) - 1) := by
    have heq : (m : ℝ) / (-(∑ i : Fin m, ∑ j : Fin m, Mq i j)) =
        ((q : ℝ) * (r : ℝ) - 1) / (2 * (q : ℝ) * (r : ℝ) - 1) := by
      rw [hones_eq, neg_neg, hm_eq]
      have hqr_ne : (q : ℝ) * (r : ℝ) ≠ 0 := by rw [← hm_eq]; exact hm_pos.ne'
      have hqr1_ne : (q : ℝ) * (r : ℝ) - 1 ≠ 0 := by rw [← hm_eq]; exact hm1_pos.ne'
      have h2qr1_ne : 2 * ((q : ℝ) * (r : ℝ)) - 1 ≠ 0 := by rw [← hm_eq]; linarith
      have h2qr1_ne' : 2 * (q : ℝ) * (r : ℝ) - 1 ≠ 0 := by rw [mul_assoc]; exact h2qr1_ne
      field_simp [hqr_ne, hqr1_ne, h2qr1_ne, h2qr1_ne']
    linarith
  let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  let B_red : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := Qᵀ * A * Q
  have hdom : ∀ y : Fin (m - 1) → ℝ,
      (∑ i, ∑ j, y i * (Qᵀ * Mq * Q) i j * y j) + (∑ i, (y i) ^ 2) ≤
        (q : ℝ) ^ 2 * ∑ p, ((B_red *ᵥ y) p) ^ 2 := by
    intro y
    let z : Fin m → ℝ := Q *ᵥ y
    have hz_sum : ∑ i : Fin m, z i = 0 := by
      dsimp only [z, Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p _ => by rw [← Finset.sum_mul, hQ_col p, zero_mul]
    have hz_sq : ∑ i : Fin m, (z i) ^ 2 = ∑ p : Fin (m - 1), (y p) ^ 2 := by
      have h1 : ∑ i : Fin m, (z i) ^ 2 = dotProduct y ((Qᵀ * Q) *ᵥ y) := by
        dsimp only [z]; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [dotProduct]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hQTQ, Matrix.one_mulVec]; simp only [dotProduct]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hPquad : ∑ i, ∑ j, y i * (Qᵀ * Mq * Q) i j * y j = ∑ i, ∑ j, z i * Mq i j * z j := by
      have hl : ∑ p₁, ∑ p₂, y p₁ * (Qᵀ * Mq * Q) p₁ p₂ * y p₂ = dotProduct y ((Qᵀ * Mq * Q) *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
      have hr : ∑ i, ∑ j, z i * Mq i j * z j = dotProduct z (Mq *ᵥ z) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hl, hr]
      calc dotProduct y ((Qᵀ * Mq * Q) *ᵥ y)
          = dotProduct y (Qᵀ *ᵥ (Mq *ᵥ z)) := by dsimp only [z]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct z (Mq *ᵥ z) := by dsimp only [z]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hPquad, hMq_quad z, hz_sum, ← hz_sq]
    have hrhs_eq : ∑ p : Fin (m - 1), ((B_red *ᵥ y) p) ^ 2 =
        (∑ k : Fin m, (∑ j : Fin m, A k j * z j) ^ 2) -
          (∑ k : Fin m, ∑ j : Fin m, A k j * z j) ^ 2 / (m : ℝ) := by
      have hBy : B_red *ᵥ y = Qᵀ *ᵥ (A *ᵥ z) := by
        dsimp only [B_red, z]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hBy]
      set v : Fin m → ℝ := A *ᵥ z
      have h1 : ∑ p : Fin (m - 1), ((Qᵀ *ᵥ v) p) ^ 2 = dotProduct v ((Q * Qᵀ) *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        simp only [dotProduct, Matrix.vecMul, Matrix.mulVec]
        refine Finset.sum_congr rfl fun p _ => ?_
        have h1' : ∑ i, v i * Q i p = ∑ i, Qᵀ p i * v i := Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [h1', sq]
      rw [h1, hQQT, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have hvv : dotProduct v v = ∑ k, (v k) ^ 2 := by
        simp only [dotProduct]; refine Finset.sum_congr rfl fun k _ => by ring
      have hvJv : dotProduct v ((Matrix.of fun _ _ : Fin m => (1 : ℝ)) *ᵥ v) = (∑ k, v k) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
      rw [hvv, hvJv]; dsimp only [v, Matrix.mulVec, dotProduct]; ring
    rw [hrhs_eq]
    have hdiv_le : (∑ k : Fin m, ∑ j : Fin m, A k j * z j) ^ 2 / (m : ℝ) ≤
        (∑ k : Fin m, ∑ j : Fin m, A k j * z j) ^ 2 / ((m : ℝ) - 1) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hm1_pos (by linarith)
    nlinarith [sq_nonneg (q : ℝ), hdiv_le]
  obtain ⟨N_red, hBN, hN_frob⟩ :=
    Bred_inv_frob_le_of_Pperp_dom (Qᵀ * Mq * Q) hP hP_pos (q : ℝ) hq_pos B_red hdom
  have hN_strict : (1 / (q : ℝ) ^ 2) * ∑ p₁, ∑ p₂, (N_red p₁ p₂) ^ 2 <
      ((q : ℝ) * (r : ℝ) - 1) / (2 * (q : ℝ) * (r : ℝ) - 1) := by
    have huniv_ne : (Finset.univ : Finset (Fin (m - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hlt : ∑ k : Fin (m - 1), 1 / (hP.eigenvalues k + 1) < ∑ k : Fin (m - 1), 1 / hP.eigenvalues k :=
      Finset.sum_lt_sum_of_nonempty huniv_ne fun k _ => one_div_lt_one_div_of_lt (hP_pos k) (by linarith)
    linarith
  -- Frobenius norm `‖B_red‖_F² ≤ (q - 1) * r²` and power traces `(B_red ^ k).trace = (A ^ k).trace - r^k` (ZERO in-regularity!):
  have hQTJ : Qᵀ * J = 0 := by
    ext p j; rw [Matrix.mul_apply]; simp [J, Matrix.transpose_apply, hQ_col p]
  have hAJ : A * J = (r : ℝ) • J := by
    ext i j; simp [Matrix.mul_apply, J, hrow i]
  have hAkJ : ∀ k : ℕ, A ^ k * J = ((r : ℝ) ^ k) • J := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, hAJ, smul_smul, pow_succ',
        mul_comm ((r : ℝ) ^ k) (r : ℝ)]
  have hBred_pow : ∀ k : ℕ, 1 ≤ k → B_red ^ k = Qᵀ * A ^ k * Q := by
    intro k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction k' with
    | zero => simp [B_red]
    | succ n ih =>
      rw [pow_succ, ih (by omega)]
      dsimp only [B_red]
      calc Qᵀ * A ^ (n + 1) * Q * (Qᵀ * A * Q)
          = Qᵀ * A ^ (n + 1) * (Q * Qᵀ) * A * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * A ^ (n + 1) * A * Q := by
            have h1 : Qᵀ * A ^ (n + 1) * (Q * Qᵀ) = Qᵀ * A ^ (n + 1) := by
              rw [hQQT, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc,
                hAkJ (n + 1), Matrix.mul_smul, hQTJ, smul_zero, smul_zero, sub_zero]
            rw [h1]
        _ = Qᵀ * A ^ (n + 1 + 1) * Q := by rw [Matrix.mul_assoc (Qᵀ), ← pow_succ]
  have hBred_tr : ∀ k : ℕ, 1 ≤ k → (B_red ^ k).trace = (A ^ k).trace - (r : ℝ) ^ k := fun k hk => by
    rw [hBred_pow k hk, Matrix.trace_mul_cycle, hQQT, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.trace_mul_comm (Matrix.of fun _ _ : Fin m => (1 : ℝ)) (A ^ k)]
    change (A ^ k).trace - 1 / (m : ℝ) * (A ^ k * J).trace = (A ^ k).trace - (r : ℝ) ^ k
    rw [hAkJ k, Matrix.trace_smul, smul_eq_mul]
    have htrJ : J.trace = (m : ℝ) := by simp [Matrix.trace, J]
    rw [htrJ]; field_simp [hm_pos.ne']
  have hBred_frob : ∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (B_red p₁ p₂) ^ 2 ≤ ((q : ℝ) - 1) * (r : ℝ) ^ 2 := by
    have hf1 : ∑ p₁, ∑ p₂, (B_red p₁ p₂) ^ 2 = (B_redᵀ * B_red).trace := by
      rw [Matrix.trace]
      have : ∀ p₂, Matrix.diag (B_redᵀ * B_red) p₂ = ∑ p₁, (B_red p₁ p₂) ^ 2 := fun p₂ => by
        rw [Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun p₁ _ => by rw [Matrix.transpose_apply]; ring
      simp_rw [this]; exact Finset.sum_comm
    have hf2 : (B_redᵀ * B_red).trace ≤ (Qᵀ * (Aᵀ * A) * Q).trace := by
      have hsub_tr : (Qᵀ * (Aᵀ * A) * Q).trace - (B_redᵀ * B_red).trace =
          (1 / (m : ℝ)) * (Qᵀ * Aᵀ * J * A * Q).trace := by
        have h1 : B_redᵀ * B_red = Qᵀ * Aᵀ * (Q * Qᵀ) * A * Q := by
          dsimp only [B_red]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
        rw [h1, hQQT]
        have h2 : Qᵀ * Aᵀ * (1 - (1 / (m : ℝ)) • J) * A * Q =
            Qᵀ * (Aᵀ * A) * Q - (1 / (m : ℝ)) • (Qᵀ * Aᵀ * J * A * Q) := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
        rw [h2, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]; ring
      have hnn : 0 ≤ (Qᵀ * Aᵀ * J * A * Q).trace := by
        rw [Matrix.trace]
        refine Finset.sum_nonneg fun p _ => ?_
        have heq : Matrix.diag (Qᵀ * Aᵀ * J * A * Q) p = (∑ i : Fin m, (A * Q) i p) ^ 2 := by
          rw [Matrix.diag_apply]
          have hassoc : Qᵀ * Aᵀ * J * A * Q = (A * Q)ᵀ * (J * (A * Q)) := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          rw [hassoc, Matrix.mul_apply]
          have ht : ∀ i, (A * Q)ᵀ p i * (J * (A * Q)) i p = (A * Q) i p * ∑ k, (A * Q) k p := fun i => by
            rw [Matrix.transpose_apply]; congr 1; rw [Matrix.mul_apply]; simp [J]
          simp_rw [ht, ← Finset.sum_mul, sq]
        rw [heq]; exact sq_nonneg _
      linarith [mul_nonneg (one_div_nonneg.mpr hm_pos.le) hnn]
    have hf3 : (Qᵀ * (Aᵀ * A) * Q).trace = ((q : ℝ) - 1) * (r : ℝ) ^ 2 := by
      rw [Matrix.trace_mul_cycle, hQQT, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
        Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      rw [Matrix.trace_mul_comm (Matrix.of fun _ _ : Fin m => (1 : ℝ)) (Aᵀ * A)]
      change (Aᵀ * A).trace - 1 / (m : ℝ) * (Aᵀ * A * J).trace = ((q : ℝ) - 1) * (r : ℝ) ^ 2
      have htrAA : (Aᵀ * A).trace = (m : ℝ) * (r : ℝ) := by
        rw [Matrix.trace]
        have h1 : ∀ j, Matrix.diag (Aᵀ * A) j = ∑ i, A i j := fun j => by
          rw [Matrix.diag_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ => by
            rw [Matrix.transpose_apply]; rcases hA01 i j with h | h <;> simp [h]
        simp_rw [h1]; rw [Finset.sum_comm]; simp [hrow]
      have htrAAJ : (Aᵀ * A * J).trace = (m : ℝ) * (r : ℝ) ^ 2 := by
        rw [Matrix.mul_assoc, hAJ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        have htrATJ : (Aᵀ * J).trace = (m : ℝ) * (r : ℝ) := by
          rw [Matrix.trace]
          have h1 : ∀ j, Matrix.diag (Aᵀ * J) j = ∑ i, A i j := fun j => by
            rw [Matrix.diag_apply, Matrix.mul_apply]; simp [J, Matrix.transpose_apply]
          simp_rw [h1]; rw [Finset.sum_comm]; simp [hrow]
        rw [htrATJ]; ring
      rw [htrAA, htrAAJ, hm_eq]; field_simp [hq_pos.ne', hr_pos.ne']
    linarith
  -- Complex Schur triangularization of `B_red`:
  let B_redC : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ := B_red.map Complex.ofRealHom
  let N_redC : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ := N_red.map Complex.ofRealHom
  obtain ⟨U, T, hU, hT, hUMU⟩ := ComplexSchur.exists_unitary_upperTriangular B_redC
  have hBNC : B_redC * N_redC = 1 := by
    have := congrArg (Matrix.map · Complex.ofRealHom) hBN
    simpa [B_redC, N_redC, Matrix.map_mul, Matrix.map_one] using this
  obtain ⟨hdiag_ne, hschur_inv⟩ := ComplexSchur.schur_inv_frobenius_le hU hT hUMU hBNC
  have hschur_fwd := ComplexSchur.schur_frobenius_le hU hUMU
  refine ⟨fun j => T j j, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; exact norm_pos_iff.mpr (hdiag_ne j)
  · intro j
    let μ : ℂ := T j j
    have hdetT0 : (μ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ) - T).det = 0 := by
      have htri : (μ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ) - T).BlockTriangular id := by
        intro a b hba
        have hne : a ≠ b := ne_of_gt hba
        simp [hne, hT a b hba]
      rw [Matrix.det_of_isUpperTriangular htri]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [μ])
    have hdetB0 : (μ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ) - B_redC).det = 0 := by
      have hsim : Uᴴ * (μ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ) - B_redC) * U = μ • 1 - T := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU, hUMU]
      have hdet_mul := congrArg Matrix.det hsim
      rw [Matrix.det_mul, Matrix.det_mul, hdetT0] at hdet_mul
      have hdetU : Uᴴ.det * U.det = 1 := by rw [← Matrix.det_mul, hU, Matrix.det_one]
      have hprod : (Uᴴ.det * U.det) * (μ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ) - B_redC).det = 0 := by
        linear_combination hdet_mul
      rw [hdetU, one_mul] at hprod; exact hprod
    exact outRegular_Bred_eig_le_r A hA01 hrow Q hQTQ hQQT hQ_col μ hdetB0
  · have hf : ∑ i, ∑ j, ‖B_redC i j‖ ^ 2 = ∑ i, ∑ j, (B_red i j) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [B_redC, Complex.norm_real]
    linarith
  · have hf : ∑ i, ∑ j, ‖N_redC i j‖ ^ 2 = ∑ i, ∑ j, (N_red i j) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [N_redC, Complex.norm_real]
    have h1 := mul_le_mul_of_nonneg_left hschur_inv (one_div_nonneg.mpr (sq_nonneg (q : ℝ)))
    rw [hf] at h1; linarith
  · intro k hk
    rw [← ComplexSchur.trace_pow_eq_sum_diag hU hT hUMU k]
    have hpowC : ∀ n : ℕ, B_redC ^ n = (B_red ^ n).map Complex.ofRealHom := fun n => by
      induction n with
      | zero => simp [Matrix.map_one]
      | succ n ih => rw [pow_succ, pow_succ, ih, Matrix.map_mul]
    rw [hpowC k]
    have htrC : ((B_red ^ k).map Complex.ofRealHom).trace = ((B_red ^ k).trace : ℂ) := by
      simp [Matrix.trace, Matrix.diag_apply]
    rw [htrC, hBred_tr k hk]; push_cast; rfl
  · exact ComplexSchur.real_matrix_diag_conj_invariant hU hT hUMU

/-- **Theorem E8 (Barycenter-Ellipsoid Refutation of `q = 3, m = 3r (r ≥ 6)` — NO `hM_psd`, NO `w`, NO `q₀`, NO In-Regularity!):** -/
theorem no_outRegular_3r_subpsd_of_r_ge_6 {m r : ℕ} (hm : m = 3 * r) (hr : 6 ≤ r)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hrow : ∀ i, ∑ j, A i j = (r : ℝ))
    (htr3 : (A ^ 3).trace = 0)
    (hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ 9 * ((∑ i, (∑ j, A i j * y j) ^ 2) - (∑ i, ∑ j, A i j * y j) ^ 2 / ((m : ℝ) - 1)) +
        ((∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2)) :
    False := by
  subst hm
  obtain ⟨d, hd_pos, hd_le, hd_sq, hd_inv, hd_pow, _⟩ :=
    reduced_B_spectral_data_subpsd (q := 3) (r := r) (le_refl 3) (by omega) rfl A hA01 hrow
      (by intro v y hyv; have h := hsub_psd v y hyv; norm_num at h ⊢; linarith)
  have hcube : ∑ j, (d j) ^ 3 = -((r : ℂ) ^ 3) := by
    have h := hd_pow 3 (by decide); rw [htr3] at h; simpa using h
  have hsq' : ∑ j, ‖d j‖ ^ 2 ≤ 2 * (r : ℝ) ^ 2 := by norm_num at hd_sq; linarith
  have hinv' : (1 / 9 : ℝ) * ∑ j, (‖d j‖ ^ 2)⁻¹ < (3 * (r : ℝ) - 1) / (6 * (r : ℝ) - 1) := by
    norm_num at hd_inv
    have : 2 * (3 * (r : ℝ)) - 1 = 6 * (r : ℝ) - 1 := by ring
    linarith [hd_inv, this]
  exact q3_complex_schur_contradiction hr d hd_pos hd_le hsq' hinv' hcube

/-- **Theorem E9 (Barycenter-Ellipsoid Refutation of `BCW(4)` Regime `q = 4, m = 4r (r ≥ 8)` — NO `hM_psd`, NO `w`, NO `q₀`, NO In-Regularity!):** -/
theorem no_outRegular_4r_subpsd_of_r_ge_8 {m r : ℕ} (hm : m = 4 * r) (hr : 8 ≤ r)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hrow : ∀ i, ∑ j, A i j = (r : ℝ))
    (htr4 : (A ^ 4).trace = 0)
    (hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ 16 * ((∑ i, (∑ j, A i j * y j) ^ 2) - (∑ i, ∑ j, A i j * y j) ^ 2 / ((m : ℝ) - 1)) +
        ((∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2)) :
    False := by
  subst hm
  obtain ⟨d, hd_pos, hd_le, hd_sq, hd_inv, hd_pow, hd_conj⟩ :=
    reduced_B_spectral_data_subpsd (q := 4) (r := r) (by decide) (by omega) rfl A hA01 hrow
      (by intro v y hyv; have h := hsub_psd v y hyv; norm_num at h ⊢; linarith)
  have hfourth : ∑ j, (d j) ^ 4 = -((r : ℂ) ^ 4) := by
    have h := hd_pow 4 (by decide); rw [htr4] at h; simpa using h
  have hsq' : ∑ j, ‖d j‖ ^ 2 ≤ 3 * (r : ℝ) ^ 2 := by norm_num at hd_sq; linarith
  have hinv' : (1 / 16 : ℝ) * ∑ j, (‖d j‖ ^ 2)⁻¹ < (4 * (r : ℝ) - 1) / (8 * (r : ℝ) - 1) := by
    norm_num at hd_inv
    have : 2 * (4 * (r : ℝ)) - 1 = 8 * (r : ℝ) - 1 := by ring
    linarith [hd_inv, this]
  exact q4_complex_schur_contradiction hr d hd_pos hd_le hsq' hinv' hfourth hd_conj

end EllipsoidSpectral


end

end LeanCH.DirectCapstone
