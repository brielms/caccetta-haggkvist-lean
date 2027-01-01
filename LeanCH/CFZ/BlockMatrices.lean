import LeanCH.CFZ.MinimalCounterexample
import LeanCH.CFZ.Rado
import LeanCH.CFZ.Symplectic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Generic Block Matrices, Dependence Space, and Normalised Solutions (CFZ Section 4, General `k`)

This file formalizes Section 4 of Chang–Feng–Zhao (arXiv:2612.38920) uniformly for any `k ≥ 1`
compatible family `(A, B_0, ..., B_{k-1})` forming a `MinimalCounterexample A B`:

* Generic multivariate polynomial nonvanishing over infinite fields (`mvPolynomial_exists_eval_ne_zero`);
* Full-rank minor extraction and rank lower bound from a nonvanishing minor;
* Matrix support spaces `SuppAP`, `SuppAE`, `SuppB`, `SuppX`, `SuppY`, `SuppZ` on
  `Idx V k r = V × Fin k × Fin r` and the free-entry parametrization `FreeIdx A B r`;
* Lemma 4.1(`k`): generic invertibility of `E` and `E_{t, ii}`, surjectivity of `ℓ ↦ ℓ G` on `S°_i`,
  surjectivity of `Φ_{E, F} : X × Y → Z`, and `dim L_i = r * (k + ε_i)`;
* Lemma 4.3(`k`): `dim (⨆ i ∈ J, L_i) + dim D_J(E, F) = ∑ i ∈ J, dim L_i`;
* Lemma 4.4(`k`): `ZMod 2` counting + determinant lift `ZMod 2 → ℤ → ℂ` showing `∃ r ≥ 1` such that
  generically `dim D_J(E, F) ≤ r * ∑ i ∈ J, ε_i` for every nonempty `J ⊆ V`;
* Corollary 4.5(`k`): generically `dim (⨆ i ∈ J, L_i) ≥ r * k * |J|`;
* Lemma 4.8(`k`): existence of a normalised solution `(P, Q)` generically via Rado's theorem;
* Generic maximal rank of `Ω_{E, F}` on `R = Z⊥` (property `(E4)`).
-/

open scoped BigOperators
open Finset Matrix

namespace LeanCH.CFZ

/-! ### Section 4.0: Polynomial Nonvanishing and Matrix Minor Helpers -/

section PolyAndRankHelpers

/-- A nonzero univariate polynomial over an infinite field has a nonvanishing point. -/
lemma polynomial_exists_eval_ne_zero {K : Type*} [Field K] [Infinite K]
    (p : Polynomial K) (hp : p ≠ 0) : ∃ c : K, p.eval c ≠ 0 := by
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset p.roots.toFinset
  refine ⟨c, fun h => hc ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
  exact h

lemma map_det' {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]
    (f : R →+* S) (M : Matrix ι ι R) : f M.det = (M.map f).det :=
  RingHom.map_det f M

lemma map_trace' {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]
    (f : R →+* S) (M : Matrix ι ι R) : f M.trace = (M.map f).trace := by
  simp [Matrix.trace, Matrix.diag, map_sum]

lemma prod_ne_zero_of_ne_zero {R ι : Type*} [CommRing R] [IsDomain R] {s : Finset ι}
    {f : ι → R} (hf : ∀ i ∈ s, f i ≠ 0) : ∏ i ∈ s, f i ≠ 0 := by
  classical
  exact Finset.prod_ne_zero_iff.mpr hf

/-- A nonzero multivariate polynomial over `Fin n` and an infinite field has a nonvanishing point. -/
private lemma mvPolynomial_fin_exists_eval_ne_zero {K : Type*} [Field K] [Infinite K] :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) K), p ≠ 0 → ∃ x : Fin n → K, MvPolynomial.eval x p ≠ 0
  | 0, p, hp => by
    refine ⟨Fin.elim0, ?_⟩
    intro h0
    apply hp
    have hconst := (MvPolynomial.isEmptyRingEquiv K (Fin 0)).symm_apply_apply p
    have hval : (MvPolynomial.isEmptyRingEquiv K (Fin 0)) p = MvPolynomial.eval Fin.elim0 p := by
      change p.coeff 0 = MvPolynomial.eval Fin.elim0 p
      rw [MvPolynomial.eval_eq']
      by_cases h0s : (0 : Fin 0 →₀ ℕ) ∈ p.support
      · rw [Finset.sum_eq_single (0 : Fin 0 →₀ ℕ)]
        · simp
        · intro b _ hb; exact (hb (Subsingleton.elim b 0)).elim
        · intro h; exact (h h0s).elim
      · rw [MvPolynomial.notMem_support_iff.mp h0s]
        symm
        exact Finset.sum_eq_zero fun b hb => (h0s (Subsingleton.elim b 0 ▸ hb)).elim
    rw [h0] at hval
    rw [← hconst, hval, map_zero]
  | n + 1, p, hp => by
    let q : Polynomial (MvPolynomial (Fin n) K) := MvPolynomial.finSuccEquiv K n p
    have hq : q ≠ 0 := fun h => hp ((MvPolynomial.finSuccEquiv K n).injective (by simpa [q] using h))
    have hex_coeff : ∃ d : ℕ, q.coeff d ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hq (Polynomial.ext fun d => by simpa using hall d)
    rcases hex_coeff with ⟨d, hd⟩
    obtain ⟨x', hx'⟩ := mvPolynomial_fin_exists_eval_ne_zero n (q.coeff d) hd
    let qx : Polynomial K := q.map (MvPolynomial.eval x')
    have hqx : qx ≠ 0 := by
      intro h0
      have := congrArg (fun f : Polynomial K => f.coeff d) h0
      simp [qx, Polynomial.coeff_map] at this
      exact hx' this
    obtain ⟨c, hc⟩ := polynomial_exists_eval_ne_zero qx hqx
    refine ⟨Fin.cons c x', ?_⟩
    have hev : MvPolynomial.eval (Fin.cons c x') p = qx.eval c := by
      have h1 := MvPolynomial.eval_eq_eval_mv_eval' x' c p
      simpa [qx, q, Polynomial.eval_map] using h1
    rwa [hev]

/-- A nonzero multivariate polynomial over a finite variable set and an infinite field has a
nonvanishing point. -/
lemma mvPolynomial_exists_eval_ne_zero {σ K : Type*} [Fintype σ] [Field K] [Infinite K]
    (p : MvPolynomial σ K) (hp : p ≠ 0) : ∃ x : σ → K, MvPolynomial.eval x p ≠ 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let p' : MvPolynomial (Fin (Fintype.card σ)) K := MvPolynomial.rename e p
  have hp' : p' ≠ 0 := fun h => hp ((MvPolynomial.rename_injective e e.injective) (by simpa [p'] using h))
  obtain ⟨y, hy⟩ := mvPolynomial_fin_exists_eval_ne_zero (Fintype.card σ) p' hp'
  refine ⟨y ∘ e, ?_⟩
  rwa [← MvPolynomial.eval_rename]

/-- Greedy extraction of `q` linearly independent vectors from a finite family spanning a subspace
of dimension `≥ q`. -/
lemma exists_linearIndependent_of_le_finrank_span {K E β : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] (v : β → E) :
    ∀ q : ℕ, q ≤ Module.finrank K (Submodule.span K (Set.range v)) →
      ∃ γ : Fin q → β, LinearIndependent K (fun t : Fin q => v (γ t))
  | 0, _ => ⟨Fin.elim0, linearIndependent_empty_type⟩
  | q + 1, hq => by
    obtain ⟨γ₀, hγ₀⟩ := exists_linearIndependent_of_le_finrank_span v q (Nat.le_of_succ_le hq)
    let U : Submodule K E := Submodule.span K (Set.range (fun t : Fin q => v (γ₀ t)))
    have hUdim : Module.finrank K U = q := by
      have := finrank_span_eq_card hγ₀
      simpa [U] using this
    have hnot_le : ¬ Submodule.span K (Set.range v) ≤ U := by
      intro hle
      have h1 := Submodule.finrank_mono hle
      omega
    have hex_j : ∃ j : β, v j ∉ U := by
      by_contra hall
      push Not at hall
      apply hnot_le
      rw [Submodule.span_le]
      rintro x ⟨j, rfl⟩
      exact hall j
    rcases hex_j with ⟨j, hj⟩
    refine ⟨Fin.cons (α := fun _ => β) j γ₀, ?_⟩
    have hcons : (fun t : Fin (q + 1) => v (Fin.cons (α := fun _ => β) j γ₀ t)) =
        Fin.cons (v j) (fun t => v (γ₀ t)) := by
      ext t; refine Fin.cases rfl (fun _ => rfl) t
    rw [hcons]
    exact linearIndependent_finCons.mpr ⟨hγ₀, hj⟩

/-- Extract an invertible `q × q` submatrix from a matrix of rank `≥ q`. -/
lemma exists_submatrix_det_ne_zero_of_finrank_range_ge {K α β : Type*} [Field K]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix α β K) {q : ℕ} (hq : q ≤ Module.finrank K (LinearMap.range M.mulVecLin)) :
    ∃ (ρ : Fin q → α) (γ : Fin q → β), (M.submatrix ρ γ).det ≠ 0 := by
  classical
  have hcol_span : Submodule.span K (Set.range (fun j : β => fun i : α => M i j)) =
      LinearMap.range M.mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro v ⟨j, rfl⟩
      refine ⟨Pi.single j (1 : K), ?_⟩
      ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · rintro v ⟨x, rfl⟩
      have hvec : M.mulVecLin x = ∑ j : β, x j • (fun i : α => M i j) := by
        ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hvec]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [← hcol_span] at hq
  obtain ⟨γ, hγ⟩ := exists_linearIndependent_of_le_finrank_span (fun j : β => fun i : α => M i j) q hq
  -- `M₁ = M.submatrix id γ : Matrix α (Fin q) K` has injective `mulVecLin`.
  let M₁ : Matrix α (Fin q) K := M.submatrix id γ
  have hM₁_inj : Function.Injective M₁.mulVecLin := by
    rw [LinearMap.ker_eq_bot.symm, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hcomb : ∑ t : Fin q, x t • (fun i : α => M i (γ t)) = 0 := by
      ext i
      have hi := congrFun hx i
      simpa [M₁, Matrix.mulVec, dotProduct, mul_comm] using hi
    have hlin := Fintype.linearIndependent_iff.mp hγ x hcomb
    exact funext hlin
  -- Hence `M₁ᵀ.mulVecLin : (α → K) →ₗ[K] (Fin q → K)` is surjective!
  have hM₁T_surj : Function.Surjective M₁ᵀ.mulVecLin := by
    intro y
    -- Functional `f : range M₁.mulVecLin →ₗ[K] K` given by `M₁.mulVecLin x ↦ dotProduct y x`.
    let e : (Fin q → K) ≃ₗ[K] LinearMap.range M₁.mulVecLin :=
      LinearEquiv.ofInjective M₁.mulVecLin hM₁_inj
    let f₀ : LinearMap.range M₁.mulVecLin →ₗ[K] K :=
      { toFun := fun v => dotProduct y (e.symm v)
        map_add' := fun v₁ v₂ => by rw [map_add, dotProduct_add]
        map_smul' := fun c v => by rw [map_smul, dotProduct_smul]; rfl }
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range M₁.mulVecLin)
    let f : (α → K) →ₗ[K] K := f₀.comp (Submodule.projectionOnto (LinearMap.range M₁.mulVecLin) C hC)
    refine ⟨fun i : α => f (Pi.single i (1 : K)), ?_⟩
    ext t
    have hcol_mem : (fun i : α => M₁ i t) ∈ LinearMap.range M₁.mulVecLin :=
      ⟨Pi.single t (1 : K), by ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    have hcol_eq : (fun i : α => M₁ i t) = ∑ i : α, M₁ i t • Pi.single i (1 : K) := by
      ext i; simp [Pi.single_apply]
    have hft : f (fun i : α => M₁ i t) = y t := by
      change f₀ (Submodule.projectionOnto _ C hC ((⟨fun i => M₁ i t, hcol_mem⟩ : LinearMap.range M₁.mulVecLin) : α → K)) = y t
      rw [Submodule.projectionOnto_apply_left hC ⟨fun i => M₁ i t, hcol_mem⟩]
      have hsymm : e.symm ⟨fun i : α => M₁ i t, hcol_mem⟩ = Pi.single t (1 : K) := by
        apply e.injective
        rw [e.apply_symm_apply]
        ext i; simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
      simp [f₀, hsymm, dotProduct, Pi.single_apply]
    have hsum : (M₁ᵀ.mulVecLin (fun i : α => f (Pi.single i (1 : K)))) t = f (fun i : α => M₁ i t) := by
      conv_rhs => rw [hcol_eq]
      rw [map_sum]
      simp [vecMul, dotProduct, mul_comm]
    rw [hsum, hft]
  have hrow_span : Submodule.span K (Set.range (fun i : α => fun t : Fin q => M₁ᵀ t i)) =
      LinearMap.range M₁ᵀ.mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro v ⟨i, rfl⟩
      refine ⟨Pi.single i (1 : K), ?_⟩
      ext t; simp [vecMul, dotProduct, Pi.single_apply]
    · rintro v ⟨x, rfl⟩
      have hvec : M₁ᵀ.mulVecLin x = ∑ i : α, x i • (fun t : Fin q => M₁ᵀ t i) := by
        ext t; simp [vecMul, dotProduct]
      rw [hvec]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hq' : q ≤ Module.finrank K (Submodule.span K (Set.range (fun i : α => fun t : Fin q => M₁ᵀ t i))) := by
    rw [hrow_span, LinearMap.range_eq_top.mpr hM₁T_surj, finrank_top, Module.finrank_pi, Fintype.card_fin]
  obtain ⟨ρ, hρ⟩ := exists_linearIndependent_of_le_finrank_span (fun i : α => fun t : Fin q => M₁ᵀ t i) q hq'
  refine ⟨ρ, γ, ?_⟩
  -- `(M.submatrix ρ γ)ᵀ` has linearly independent columns `hρ`, hence `det ≠ 0`.
  have hdetT : (M.submatrix ρ γ)ᵀ.det ≠ 0 := by
    intro h0
    have hnd := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    rcases hnd with ⟨x, hx0, hmul⟩
    apply hx0
    have hcomb : ∑ s : Fin q, x s • (fun t : Fin q => M₁ᵀ t (ρ s)) = 0 := by
      ext t
      have ht := congrFun hmul t
      simpa [M₁, Matrix.mulVec, dotProduct, mul_comm] using ht
    exact funext (Fintype.linearIndependent_iff.mp hρ x hcomb)
  rwa [Matrix.det_transpose] at hdetT

/-- Conversely, a nonvanishing `q × q` minor implies rank `≥ q`. -/
lemma finrank_range_ge_of_submatrix_det_ne_zero {K α β : Type*} [Field K]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix α β K) {q : ℕ} (ρ : Fin q → α) (γ : Fin q → β)
    (hdet : (M.submatrix ρ γ).det ≠ 0) :
    q ≤ Module.finrank K (LinearMap.range M.mulVecLin) := by
  let lift : (Fin q → K) →ₗ[K] (β → K) :=
    { toFun := fun x => ∑ t : Fin q, x t • Pi.single (γ t) (1 : K)
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [smul_smul, Finset.smul_sum] }
  let proj : (α → K) →ₗ[K] (Fin q → K) :=
    { toFun := fun y t => y (ρ t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcomp : proj.comp (M.mulVecLin.comp lift) = (M.submatrix ρ γ).mulVecLin := by
    ext x s
    simp [proj, lift, Matrix.mulVec, dotProduct, Matrix.submatrix, Pi.single_apply]
  have hinj_sub : Function.Injective (M.submatrix ρ γ).mulVecLin := by
    rw [LinearMap.ker_eq_bot.symm, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx0, hx⟩)
  have hinj : Function.Injective (M.mulVecLin.comp lift) := by
    intro x₁ x₂ h
    apply hinj_sub
    have := congrArg proj h
    simpa [← hcomp] using this
  have hdim : Module.finrank K (LinearMap.range (M.mulVecLin.comp lift)) = q := by
    have heq := (LinearEquiv.ofInjective (M.mulVecLin.comp lift) hinj).finrank_eq
    rw [Module.finrank_pi, Fintype.card_fin] at heq
    exact heq.symm
  rw [← hdim]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range lift M.mulVecLin)

end PolyAndRankHelpers

/-! ### Section 4.1: Block Matrix Spaces and Free-Entry Parametrization -/

section BlockSetup

variable {V : Type*} [Fintype V] [DecidableEq V] {k r : ℕ}

/-- Block matrix index `(i, a, u) : V × Fin k × Fin r`. -/
abbrev Idx (V : Type*) (k r : ℕ) := V × Fin k × Fin r

/-- Support of `P`: `A i j` (unrestricted in `Fin k × Fin r`). -/
def SuppAP (A : V → V → Prop) (α β : Idx V k r) : Prop := A α.1 β.1

/-- Support of `E`: `t' = t ∧ A i j` (block-diagonal in `Fin k`). -/
def SuppAE (A : V → V → Prop) (α β : Idx V k r) : Prop := α.2.1 = β.2.1 ∧ A α.1 β.1

/-- Support of `F` and `Q`: `B t i j` where `t = β.2.1`. -/
def SuppB (B : Fin k → V → V → Prop) (α β : Idx V k r) : Prop := B β.2.1 α.1 β.1

/-- Support of `X`: off-diagonal `A° i j`. -/
def SuppX (A : V → V → Prop) (α β : Idx V k r) : Prop := OffDiag A α.1 β.1

/-- Support of `Y`: off-diagonal `B_t° i j`. -/
def SuppY (B : Fin k → V → V → Prop) (α β : Idx V k r) : Prop := OffDiag (B β.2.1) α.1 β.1

/-- Support of `Z`: off-diagonal `C_t° i j`. -/
def SuppZ (A : V → V → Prop) (B : Fin k → V → V → Prop) (α β : Idx V k r) : Prop :=
  OffDiag (CRel A (B β.2.1)) α.1 β.1

/-- Matrix subspace of matrices supported on a predicate `S : ι → ι → Prop`. -/
def matSub (K : Type*) [Semiring K] {ι : Type*} (S : ι → ι → Prop) :
    Submodule K (Matrix ι ι K) where
  carrier := {M | ∀ α β, ¬ S α β → M α β = 0}
  add_mem' ha hb α β h := by simp [ha α β h, hb α β h]
  zero_mem' _ _ _ := rfl
  smul_mem' c M hM α β h := by simp [hM α β h]

/-- The pair subspace `X × Y = matSub (SuppX A) × matSub (SuppY B)`. -/
def pairSub (K : Type*) [Semiring K] (A : V → V → Prop) (B : Fin k → V → V → Prop) (r : ℕ) :
    Submodule K (Matrix (Idx V k r) (Idx V k r) K × Matrix (Idx V k r) (Idx V k r) K) :=
  (matSub K (SuppX (r := r) A)).prod (matSub K (SuppY (r := r) B))

/-- Support of a matrix product: if `M ∈ matSub S₁` and `N ∈ matSub S₂`, then `M * N ∈ matSub S₃`
whenever `S₁ α γ ∧ S₂ γ β → S₃ α β`. -/
lemma mul_mem_matSub {K ι : Type*} [Semiring K] [Fintype ι]
    {S₁ S₂ S₃ : ι → ι → Prop} {M N : Matrix ι ι K}
    (hM : M ∈ matSub K S₁) (hN : N ∈ matSub K S₂)
    (hcomp : ∀ α γ β, S₁ α γ → S₂ γ β → S₃ α β) :
    M * N ∈ matSub K S₃ := by
  intro α β hnot
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun γ _ => ?_
  by_cases h1 : S₁ α γ
  · have h2 : ¬ S₂ γ β := fun h2 => hnot (hcomp α γ β h1 h2)
    rw [hN γ β h2, mul_zero]
  · rw [hM α γ h1, zero_mul]

/-- The combined matrix `G(E, F)` of size `(Slot V k × Fin r) × (Target V k × Fin r)`. -/
def Gmat {K : Type*} [Ring K] (E F : Matrix (Idx V k r) (Idx V k r) K) :
    Matrix (Slot V k × Fin r) (Target V k × Fin r) K
  | (Sum.inl (a, j), u), ((t, y), v) => F (j, a, u) (y, t, v)
  | (Sum.inr (t', j), u), ((t, y), v) => -E (j, t', u) (y, t, v)

/-- Row `α` of a pair `(P, Q)` packed as a row vector on `Slot V k × Fin r`. -/
def pairRow {K : Type*} (P Q : Matrix (Idx V k r) (Idx V k r) K) (α : Idx V k r) :
    Slot V k × Fin r → K
  | (Sum.inl (a, j), u) => P α (j, a, u)
  | (Sum.inr (t, j), u) => Q α (j, t, u)

/-- Row `α` of a matrix `M` reindexed as a row vector on `Target V k × Fin r`. -/
def targetRow {K : Type*} (M : Matrix (Idx V k r) (Idx V k r) K) (α : Idx V k r) :
    Target V k × Fin r → K :=
  fun p => M α (p.1.2, p.1.1, p.2)

omit [DecidableEq V] in
/-- Fundamental row identity: `(pairRow P Q α) ᵥ* Gmat E F = targetRow (P * F - Q * E) α`. -/
lemma pairRow_vecMul_Gmat {K : Type*} [Ring K] (P Q E F : Matrix (Idx V k r) (Idx V k r) K)
    (α : Idx V k r) :
    pairRow P Q α ᵥ* Gmat E F = targetRow (P * F - Q * E) α := by
  ext ⟨⟨t, y⟩, v⟩
  simp only [vecMul, dotProduct, targetRow, Matrix.sub_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [pairRow, Gmat, mul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1
  · simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  · simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]

/-- Diagonal `r × r` block `E_{t, ii}` of `E` at vertex `i` and layer `t`. -/
def diagBlockE {K : Type*} (E : Matrix (Idx V k r) (Idx V k r) K) (i : V) (t : Fin k) :
    Matrix (Fin r) (Fin r) K :=
  fun u v => E (i, t, u) (i, t, v)

/-- Diagonal `(k r) × (k r)` block `P_{ii}` of `P` at vertex `i`. -/
def diagBlockP {K : Type*} (P : Matrix (Idx V k r) (Idx V k r) K) (i : V) :
    Matrix (Fin k × Fin r) (Fin k × Fin r) K :=
  fun p q => P (i, p.1, p.2) (i, q.1, q.2)

/-- Free entries of `(E, F)` indexed bijectively by edges `(s, p)` with `slotAdj A B s p` times `Fin r × Fin r`. -/
abbrev FreeIdx (A : V → V → Prop) (B : Fin k → V → V → Prop) (r : ℕ) :=
  {x : (Slot V k × Fin r) × (Target V k × Fin r) // slotAdj A B x.1.1 x.2.1}

/-- Reconstruct `F ∈ matSub K (SuppB B)` from an assignment `val : FreeIdx A B r → K`. -/
noncomputable def F_of_val {K : Type*} [Ring K] {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (val : FreeIdx A B r → K) : Matrix (Idx V k r) (Idx V k r) K := by
  classical
  exact fun α β =>
    if h : B β.2.1 α.1 β.1 then
      val ⟨((Sum.inl (α.2.1, α.1), α.2.2), ((β.2.1, β.1), β.2.2)), h⟩
    else 0

/-- Reconstruct `E ∈ matSub K (SuppAE A)` from an assignment `val : FreeIdx A B r → K`. -/
noncomputable def E_of_val {K : Type*} [Ring K] {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (val : FreeIdx A B r → K) : Matrix (Idx V k r) (Idx V k r) K := by
  classical
  exact fun α β =>
    if h : α.2.1 = β.2.1 ∧ A α.1 β.1 then
      -(val ⟨((Sum.inr (α.2.1, α.1), α.2.2), ((β.2.1, β.1), β.2.2)), h⟩)
    else 0

omit [Fintype V] [DecidableEq V] in
lemma E_of_val_mem {K : Type*} [Ring K] {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (val : FreeIdx A B r → K) : E_of_val (A := A) (B := B) val ∈ matSub K (SuppAE A) := by
  classical
  intro α β hnot
  simp [E_of_val, SuppAE] at hnot ⊢
  intro heq hA
  exact (hnot heq hA).elim

omit [Fintype V] [DecidableEq V] in
lemma F_of_val_mem {K : Type*} [Ring K] {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (val : FreeIdx A B r → K) : F_of_val (A := A) (B := B) val ∈ matSub K (SuppB B) := by
  classical
  intro α β hnot
  dsimp only [F_of_val]
  split_ifs with h
  · exact (hnot h).elim
  · rfl

omit [Fintype V] [DecidableEq V] in
lemma Gmat_of_val_pos {K : Type*} [Ring K] {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (val : FreeIdx A B r → K) {a : Slot V k × Fin r} {b : Target V k × Fin r}
    (h : slotAdj A B a.1 b.1) :
    Gmat (E_of_val (A := A) (B := B) val) (F_of_val (A := A) (B := B) val) a b = val ⟨(a, b), h⟩ := by
  classical
  rcases a with ⟨⟨c, j⟩ | ⟨t', j⟩, u⟩ <;> rcases b with ⟨⟨t, y⟩, v⟩
  · dsimp only [slotAdj] at h
    simp [Gmat, F_of_val, h]
  · dsimp only [slotAdj] at h
    simp [Gmat, E_of_val, h]

omit [Fintype V] [DecidableEq V] in
lemma Gmat_of_val_neg {K : Type*} [Ring K] {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (val : FreeIdx A B r → K) {a : Slot V k × Fin r} {b : Target V k × Fin r}
    (h : ¬ slotAdj A B a.1 b.1) :
    Gmat (E_of_val (A := A) (B := B) val) (F_of_val (A := A) (B := B) val) a b = 0 := by
  classical
  rcases a with ⟨⟨c, j⟩ | ⟨t', j⟩, u⟩ <;> rcases b with ⟨⟨t, y⟩, v⟩
  · dsimp only [slotAdj] at h
    simp [Gmat, F_of_val, h]
  · dsimp only [slotAdj] at h
    simp [Gmat, E_of_val, h]

/-- Convert a supported pair `(E, F)` back to its `FreeIdx` vector `val_of_EF E F`. -/
def val_of_EF {K : Type*} [Ring K] {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (E F : Matrix (Idx V k r) (Idx V k r) K) : FreeIdx A B r → K :=
  fun x => Gmat E F x.1.1 x.1.2

omit [Fintype V] [DecidableEq V] in
lemma E_of_val_of_EF {K : Type*} [Ring K] {A : V → V → Prop} {B : Fin k → V → V → Prop}
    {E F : Matrix (Idx V k r) (Idx V k r) K} (hE : E ∈ matSub K (SuppAE A)) :
    E_of_val (A := A) (B := B) (val_of_EF E F) = E := by
  classical
  ext ⟨j, t', u⟩ ⟨y, t, v⟩
  simp only [E_of_val, val_of_EF, Gmat]
  split_ifs with h
  · simp
  · exact (hE (j, t', u) (y, t, v) h).symm

omit [Fintype V] [DecidableEq V] in
lemma F_of_val_of_EF {K : Type*} [Ring K] {A : V → V → Prop} {B : Fin k → V → V → Prop}
    {E F : Matrix (Idx V k r) (Idx V k r) K} (hF : F ∈ matSub K (SuppB B)) :
    F_of_val (A := A) (B := B) (val_of_EF E F) = F := by
  classical
  ext ⟨j, a, u⟩ ⟨y, t, v⟩
  simp only [F_of_val, val_of_EF, Gmat]
  split_ifs with h
  · rfl
  · exact (hF (j, a, u) (y, t, v) h).symm

/-- A property `P` of pairs `(E, F)` over `ℂ` holds generically if it holds whenever some nonzero
complex polynomial in `FreeIdx A B r` does not vanish. -/
def IsGenericProp (A : V → V → Prop) (B : Fin k → V → V → Prop) (r : ℕ)
    (P : Matrix (Idx V k r) (Idx V k r) ℂ → Matrix (Idx V k r) (Idx V k r) ℂ → Prop) : Prop :=
  ∃ p : MvPolynomial (FreeIdx A B r) ℂ, p ≠ 0 ∧
    ∀ val : FreeIdx A B r → ℂ, MvPolynomial.eval val p ≠ 0 →
      P (E_of_val (A := A) (B := B) val) (F_of_val (A := A) (B := B) val)

omit [Fintype V] [DecidableEq V] in
lemma IsGenericProp.and {A : V → V → Prop} {B : Fin k → V → V → Prop}
    {P Q : Matrix (Idx V k r) (Idx V k r) ℂ → Matrix (Idx V k r) (Idx V k r) ℂ → Prop}
    (hP : IsGenericProp A B r P) (hQ : IsGenericProp A B r Q) :
    IsGenericProp A B r (fun E F => P E F ∧ Q E F) := by
  rcases hP with ⟨p, hp, hPp⟩
  rcases hQ with ⟨q, hq, hQq⟩
  refine ⟨p * q, mul_ne_zero hp hq, fun val hval => ?_⟩
  rw [map_mul] at hval
  exact ⟨hPp val (left_ne_zero_of_mul hval), hQq val (right_ne_zero_of_mul hval)⟩

omit [Fintype V] [DecidableEq V] in
lemma IsGenericProp.mono {A : V → V → Prop} {B : Fin k → V → V → Prop}
    {P Q : Matrix (Idx V k r) (Idx V k r) ℂ → Matrix (Idx V k r) (Idx V k r) ℂ → Prop}
    (hP : IsGenericProp A B r P) (himp : ∀ E F, P E F → Q E F) :
    IsGenericProp A B r Q := by
  rcases hP with ⟨p, hp, hPp⟩
  exact ⟨p, hp, fun val hval => himp _ _ (hPp val hval)⟩

omit [DecidableEq V] in
lemma IsGenericProp.exists {A : V → V → Prop} {B : Fin k → V → V → Prop}
    {P : Matrix (Idx V k r) (Idx V k r) ℂ → Matrix (Idx V k r) (Idx V k r) ℂ → Prop}
    (hP : IsGenericProp A B r P) :
    ∃ (E F : Matrix (Idx V k r) (Idx V k r) ℂ),
      E ∈ matSub ℂ (SuppAE A) ∧ F ∈ matSub ℂ (SuppB B) ∧ P E F := by
  classical
  rcases hP with ⟨p, hp, hPp⟩
  obtain ⟨val, hval⟩ := mvPolynomial_exists_eval_ne_zero p hp
  exact ⟨E_of_val val, F_of_val val, E_of_val_mem val, F_of_val_mem val, hPp val hval⟩

/-- The linear map `Φ_{E, F} : pairSub K A B r →ₗ[K] matSub K (SuppZ A B)` sending `(X, Y) ↦ X*F - Y*E`. -/
def phiMap {K : Type*} [Field K] {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hAB : CompatFamily A B)
    (E F : Matrix (Idx V k r) (Idx V k r) K)
    (hE : E ∈ matSub K (SuppAE A)) (hF : F ∈ matSub K (SuppB B)) :
    pairSub K A B r →ₗ[K] matSub K (SuppZ (r := r) A B) where
  toFun p :=
    ⟨p.1.1 * F - p.1.2 * E, by
      have h1 : p.1.1 * F ∈ matSub K (SuppZ A B) :=
        mul_mem_matSub p.2.1 hF fun α γ β hX hB =>
          (hAB.compatible β.2.1).offDiag_cRel_iff.mpr (Or.inl ⟨γ.1, hX, hB⟩)
      have h2 : p.1.2 * E ∈ matSub K (SuppZ A B) :=
        mul_mem_matSub p.2.2 hE fun α γ β hY hAE => by
          rcases hAE with ⟨ht, hA⟩
          change OffDiag (B γ.2.1) α.1 γ.1 at hY
          rw [ht] at hY
          exact (hAB.compatible β.2.1).offDiag_cRel_iff.mpr (Or.inr ⟨γ.1, hY, hA⟩)
      exact Submodule.sub_mem _ h1 h2⟩
  map_add' p₁ p₂ := by ext α β; simp [add_mul]; ring
  map_smul' c p := by
    apply Subtype.ext
    change (c • p.1.1) * F - (c • p.1.2) * E = c • (p.1.1 * F - p.1.2 * E)
    rw [Matrix.smul_mul, Matrix.smul_mul, smul_sub]

/-- Slot-supported row vectors on a Finset `S ⊆ Slot V k`. -/
def slotVecSub (K : Type*) [Field K] (S : Finset (Slot V k)) (r : ℕ) :
    Submodule K (Slot V k × Fin r → K) where
  carrier := {ℓ | ∀ s u, s ∉ S → ℓ (s, u) = 0}
  add_mem' ha hb s u h := by simp [ha s u h, hb s u h]
  zero_mem' _ _ _ := rfl
  smul_mem' c ℓ hℓ s u h := by simp [hℓ s u h]

/-- Target-supported row vectors on a Finset `T ⊆ Target V k`. -/
def targetVecSub (K : Type*) [Field K] (T : Finset (Target V k)) (r : ℕ) :
    Submodule K (Target V k × Fin r → K) where
  carrier := {x | ∀ p v, p ∉ T → x (p, v) = 0}
  add_mem' ha hb p v h := by simp [ha p v h, hb p v h]
  zero_mem' _ _ _ := rfl
  smul_mem' c x hx p v h := by simp [hx p v h]

omit [Fintype V] [DecidableEq V] in
lemma finrank_slotVecSub (K : Type*) [Field K] (S : Finset (Slot V k)) (r : ℕ) :
    Module.finrank K (slotVecSub K S r) = r * S.card := by
  classical
  let e : slotVecSub K S r ≃ₗ[K] (S × Fin r → K) :=
    { toFun := fun ℓ x => ℓ.1 (x.1.1, x.2)
      invFun := fun f => ⟨fun y => if h : y.1 ∈ S then f (⟨y.1, h⟩, y.2) else 0,
        fun s u h => by simp [h]⟩
      left_inv := fun ℓ => by
        ext ⟨s, u⟩
        by_cases h : s ∈ S
        · simp [h]
        · simp [h, ℓ.2 s u h]
      right_inv := fun f => by ext ⟨⟨s, h⟩, u⟩; simp [h]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    mul_comm]

omit [Fintype V] [DecidableEq V] in
lemma finrank_targetVecSub (K : Type*) [Field K] (T : Finset (Target V k)) (r : ℕ) :
    Module.finrank K (targetVecSub K T r) = r * T.card := by
  classical
  let e : targetVecSub K T r ≃ₗ[K] (T × Fin r → K) :=
    { toFun := fun x q => x.1 (q.1.1, q.2)
      invFun := fun f => ⟨fun y => if h : y.1 ∈ T then f (⟨y.1, h⟩, y.2) else 0,
        fun p v h => by simp [h]⟩
      left_inv := fun x => by
        ext ⟨p, v⟩
        by_cases h : p ∈ T
        · simp [h]
        · simp [h, x.2 p v h]
      right_inv := fun f => by ext ⟨⟨p, h⟩, v⟩; simp [h]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    mul_comm]

/-- Kernel space `L_i(E, F) = {ℓ supported on S_i | ℓ ᵥ* G(E, F) = 0}`. -/
def Lspace {K : Type*} [Field K] {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (E F : Matrix (Idx V k r) (Idx V k r) K) (i : V) :
    Submodule K (Slot V k × Fin r → K) where
  carrier := {ℓ | ℓ ∈ slotVecSub K (slotsAt A B i) r ∧ ℓ ᵥ* Gmat E F = 0}
  add_mem' ha hb := ⟨Submodule.add_mem _ ha.1 hb.1, by rw [add_vecMul, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem _, zero_vecMul _⟩
  smul_mem' c ℓ hℓ := ⟨Submodule.smul_mem _ c hℓ.1, by rw [smul_vecMul, hℓ.2, smul_zero]⟩

/-- Dependence space `D_J(E, F)` (CFZ Definition 4.2 for general `k`). -/
def depSpace {K : Type*} [Field K] {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (E F : Matrix (Idx V k r) (Idx V k r) K) (J : Finset V) :
    Submodule K (Slot V k × Fin r → (J → K)) where
  carrier := {h | (∀ s u, h (s, u) ∈ zeroSumSub K J (Jslot A B J s)) ∧
    ∀ p v, ∑ s : Slot V k, ∑ u : Fin r, Gmat E F (s, u) (p, v) • h (s, u) = 0}
  add_mem' ha hb := ⟨fun s u => Submodule.add_mem _ (ha.1 s u) (hb.1 s u), fun p v => by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, ha.2 p v, hb.2 p v, add_zero]⟩
  zero_mem' := ⟨fun _ _ => Submodule.zero_mem _, fun _ _ => by simp⟩
  smul_mem' c h hh := ⟨fun s u => Submodule.smul_mem _ c (hh.1 s u), fun p v => by
    simp only [Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum, hh.2 p v, smul_zero]⟩

/-- A normalised solution `(P, Q)` for `(E, F)` (CFZ Definition 4.6 for general `k`). -/
structure NormalisedSol {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (E F : Matrix (Idx V k r) (Idx V k r) ℂ)
    (P Q : Matrix (Idx V k r) (Idx V k r) ℂ) : Prop where
  P_supp : P ∈ matSub ℂ (SuppAP A)
  Q_supp : Q ∈ matSub ℂ (SuppB B)
  comm : P * F = Q * E
  P_inv : IsUnit P.det
  P_diag : ∀ i : V, diagBlockP P i = 1

end BlockSetup

/-! ### Section 4.2: Lemma 4.1(`k`) — Generic Invertibility, Surjectivity, and `dim L_i` -/

section Lemma41

variable {V : Type*} [Fintype V] [DecidableEq V] {k r : ℕ}

/-- Lemma 4.1(i): generically `E` and every diagonal block `E_{t, ii}` are invertible. -/
lemma generic_E_inv {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hAB : CompatFamily A B) :
    IsGenericProp A B r fun E _ => IsUnit E.det ∧ ∀ i t, IsUnit (diagBlockE E i t).det := by
  classical
  let E_poly : Matrix (Idx V k r) (Idx V k r) (MvPolynomial (FreeIdx A B r) ℂ) :=
    E_of_val (A := A) (B := B) MvPolynomial.X
  let pE : MvPolynomial (FreeIdx A B r) ℂ := E_poly.det
  let pDiag : MvPolynomial (FreeIdx A B r) ℂ :=
    ∏ i : V, ∏ t : Fin k, (diagBlockE E_poly i t).det
  let p : MvPolynomial (FreeIdx A B r) ℂ := pE * pDiag
  -- Evaluate at `E = 1`, `F = 0`: `E_poly` evaluates to `1`!
  have h1_supp : (1 : Matrix (Idx V k r) (Idx V k r) ℂ) ∈ matSub ℂ (SuppAE A) := by
    intro ⟨i, t', u⟩ ⟨j, t, v⟩ hnot
    by_cases hEq : (i, t', u) = (j, t, v)
    · rcases Prod.mk.inj hEq with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact (hnot ⟨rfl, hAB.reflA i⟩).elim
    · simp [hEq]
  let val1 : FreeIdx A B r → ℂ := val_of_EF (1 : Matrix (Idx V k r) (Idx V k r) ℂ) 0
  have hmapE : ∀ val : FreeIdx A B r → ℂ,
      E_poly.map (MvPolynomial.eval val) = E_of_val (A := A) (B := B) val := by
    intro val
    ext α β
    dsimp only [E_poly, Matrix.map_apply, E_of_val]
    split_ifs <;> simp
  have hp_ne : p ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval val1) h0
    rw [map_zero] at hev
    have hE1 : E_of_val (A := A) (B := B) val1 = 1 := E_of_val_of_EF h1_supp
    have hpE1 : MvPolynomial.eval val1 pE = 1 := by
      dsimp only [pE]
      rw [map_det', hmapE, hE1, Matrix.det_one]
    have hpD1 : MvPolynomial.eval val1 pDiag = 1 := by
      dsimp only [pDiag]
      rw [map_prod]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [map_prod]
      refine Finset.prod_eq_one fun t _ => ?_
      rw [map_det']
      have hbd : (diagBlockE E_poly i t).map (MvPolynomial.eval val1) = 1 := by
        ext u v
        change (E_poly.map (MvPolynomial.eval val1)) (i, t, u) (i, t, v) = (1 : Matrix (Fin r) (Fin r) ℂ) u v
        rw [hmapE, hE1]
        simp [Matrix.one_apply]
      rw [hbd, Matrix.det_one]
    simp only [p, map_mul, hpE1, hpD1, mul_one] at hev
    exact one_ne_zero hev
  refine ⟨p, hp_ne, fun val hval => ?_⟩
  rw [map_mul] at hval
  have h1 : MvPolynomial.eval val pE ≠ 0 := left_ne_zero_of_mul hval
  have h2 : MvPolynomial.eval val pDiag ≠ 0 := right_ne_zero_of_mul hval
  rw [map_det', hmapE] at h1
  refine ⟨isUnit_iff_ne_zero.mpr h1, fun i t => isUnit_iff_ne_zero.mpr ?_⟩
  dsimp only [pDiag] at h2
  rw [map_prod] at h2
  have h2i := (Finset.prod_ne_zero_iff.mp h2) i (Finset.mem_univ i)
  rw [map_prod] at h2i
  have h2it := (Finset.prod_ne_zero_iff.mp h2i) t (Finset.mem_univ t)
  rw [map_det'] at h2it
  have hbd : (diagBlockE E_poly i t).map (MvPolynomial.eval val) = diagBlockE (E_of_val val) i t := by
    ext u v
    change (E_poly.map (MvPolynomial.eval val)) (i, t, u) (i, t, v) = _
    rw [hmapE]; rfl
  rwa [hbd] at h2it

/-- Lemma 4.1(ii): generically for every `i`, `ℓ ↦ ℓ ᵥ* G(E, F)` maps `offSlotsAt A B i` onto
`offTargetsAt A B i`. -/
lemma generic_offDiag_surj {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hM : MinimalCounterexample A B) (hk : 0 < k) :
    IsGenericProp A B r fun E F =>
      ∀ i : V, ∀ x ∈ targetVecSub ℂ (offTargetsAt A B i) r,
        ∃ ℓ ∈ slotVecSub ℂ (offSlotsAt A B i) r, ℓ ᵥ* Gmat E F = x := by
  classical
  -- For each `i`, pick a Hall matching `μ_i : offTargetsAt A B i → offSlotsAt A B i`.
  choose μ hμ_inj hμ_prop using fun i : V => hM.exists_slot_matching hk i
  let G_poly : Matrix (Slot V k × Fin r) (Target V k × Fin r) (MvPolynomial (FreeIdx A B r) ℂ) :=
    Gmat (E_of_val (A := A) (B := B) MvPolynomial.X) (F_of_val (A := A) (B := B) MvPolynomial.X)
  let Gsub (i : V) :
      Matrix ({p : Target V k // p ∈ offTargetsAt A B i} × Fin r)
             ({p : Target V k // p ∈ offTargetsAt A B i} × Fin r)
             (MvPolynomial (FreeIdx A B r) ℂ) :=
    fun a b => G_poly (μ i a.1, a.2) (b.1.1, b.2)
  let p : MvPolynomial (FreeIdx A B r) ℂ := ∏ i : V, (Gsub i).det
  have hmapG : ∀ val : FreeIdx A B r → ℂ,
      G_poly.map (MvPolynomial.eval val) = Gmat (E_of_val (A := A) (B := B) val) (F_of_val (A := A) (B := B) val) := by
    intro val
    ext a b
    by_cases hadj : slotAdj A B a.1 b.1
    · change (MvPolynomial.eval val) (Gmat (E_of_val MvPolynomial.X) (F_of_val MvPolynomial.X) a b) = _
      rw [Gmat_of_val_pos _ hadj, Gmat_of_val_pos _ hadj, MvPolynomial.eval_X]
    · change (MvPolynomial.eval val) (Gmat (E_of_val MvPolynomial.X) (F_of_val MvPolynomial.X) a b) = _
      rw [Gmat_of_val_neg _ hadj, Gmat_of_val_neg _ hadj, map_zero]
  have hp_ne : p ≠ 0 := by
    refine prod_ne_zero_of_ne_zero fun i _ => ?_
    intro hdet0
    -- Set `val(x) = 1` iff `x` lies on the matching diagonal `((μ i p, u), (p, u))`, else `0`!
    let val_i : FreeIdx A B r → ℂ := fun x =>
      if ∃ (p : {p : Target V k // p ∈ offTargetsAt A B i}) (u : Fin r),
          x.1 = ((μ i p, u), (p.1, u)) then 1 else 0
    have hId : (Gsub i).map (MvPolynomial.eval val_i) = 1 := by
      ext ⟨p₁, u₁⟩ ⟨p₂, u₂⟩
      change (G_poly.map (MvPolynomial.eval val_i)) (μ i p₁, u₁) (p₂.1, u₂) = _
      rw [hmapG]
      by_cases heq : (p₁, u₁) = (p₂, u₂)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hadj : slotAdj A B (μ i p₁) p₁.1 := (hμ_prop i p₁).2
        rw [Gmat_of_val_pos _ hadj, Matrix.one_apply_eq]
        dsimp only [val_i]
        simp only [ite_eq_left_iff, not_exists]
        intro hnot; exact (hnot p₁ u₁ rfl).elim
      · rw [Matrix.one_apply_ne heq]
        by_cases hadj : slotAdj A B (μ i p₁) p₂.1
        · rw [Gmat_of_val_pos _ hadj]
          dsimp only [val_i]
          split_ifs with hex
          · exfalso
            rcases hex with ⟨p', u', hpair⟩
            rcases Prod.mk.inj hpair with ⟨h1, h2⟩
            rcases Prod.mk.inj h1 with ⟨hμeq, hu1⟩
            rcases Prod.mk.inj h2 with ⟨hp2, hu2⟩
            have hp1 : p₁ = p' := hμ_inj i hμeq
            have hp2' : p₂ = p' := Subtype.ext hp2
            exact heq (Prod.ext (hp1.trans hp2'.symm) (hu1.trans hu2.symm))
          · rfl
        · rw [Gmat_of_val_neg _ hadj]
    have hev := congrArg (MvPolynomial.eval val_i) hdet0
    rw [map_zero, map_det', hId, Matrix.det_one] at hev
    exact one_ne_zero hev
  refine ⟨p, hp_ne, fun val hval i x hx => ?_⟩
  let E := E_of_val (A := A) (B := B) val
  let F := F_of_val (A := A) (B := B) val
  have hdet_ne : ((Gsub i).map (MvPolynomial.eval val)).det ≠ 0 := by
    rw [← map_det']
    dsimp only [p] at hval
    rw [map_prod] at hval
    exact (Finset.prod_ne_zero_iff.mp hval) i (Finset.mem_univ i)
  let M : Matrix ({p : Target V k // p ∈ offTargetsAt A B i} × Fin r)
                 ({p : Target V k // p ∈ offTargetsAt A B i} × Fin r) ℂ :=
    (Gsub i).map (MvPolynomial.eval val)
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
  let x' : {p : Target V k // p ∈ offTargetsAt A B i} × Fin r → ℂ := fun q => x (q.1.1, q.2)
  let c : {p : Target V k // p ∈ offTargetsAt A B i} × Fin r → ℂ := x' ᵥ* M⁻¹
  have hcM : c ᵥ* M = x' := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hM_unit, Matrix.vecMul_one]
  -- Embed `c` into `Slot V k × Fin r → ℂ` via `μ i`.
  let ℓ : Slot V k × Fin r → ℂ := fun a =>
    if h : ∃ p : {p : Target V k // p ∈ offTargetsAt A B i}, μ i p = a.1 then c (h.choose, a.2) else 0
  have hℓ_supp : ℓ ∈ slotVecSub ℂ (offSlotsAt A B i) r := by
    intro s u hs
    simp only [ℓ]
    split_ifs with h
    · exact (hs (h.choose_spec ▸ (hμ_prop i h.choose).1)).elim
    · rfl
  refine ⟨ℓ, hℓ_supp, ?_⟩
  ext ⟨q, v⟩
  by_cases hq : q ∈ offTargetsAt A B i
  · have hval_q : (ℓ ᵥ* Gmat E F) (q, v) = (c ᵥ* M) (⟨q, hq⟩, v) := by
      simp only [vecMul, dotProduct]
      rw [Fintype.sum_prod_type]
      symm
      rw [Fintype.sum_prod_type]
      -- Match the nonzero terms of `ℓ` indexed by `μ i p`.
      have hreind : ∀ u : Fin r,
          ∑ p : {p : Target V k // p ∈ offTargetsAt A B i}, c (p, u) * M (p, u) (⟨q, hq⟩, v) =
          ∑ s : Slot V k, ℓ (s, u) * Gmat E F (s, u) (q, v) := by
        intro u
        have hterm : ∀ p : {p : Target V k // p ∈ offTargetsAt A B i},
            c (p, u) * M (p, u) (⟨q, hq⟩, v) = ℓ (μ i p, u) * Gmat E F (μ i p, u) (q, v) := by
          intro p
          have hℓp : ℓ (μ i p, u) = c (p, u) := by
            simp only [ℓ]
            have hex : ∃ p' : {p : Target V k // p ∈ offTargetsAt A B i}, μ i p' = μ i p := ⟨p, rfl⟩
            simp only [hex, dite_true]
            have hch : hex.choose = p := hμ_inj i hex.choose_spec
            rw [hch]
          have hMp : M (p, u) (⟨q, hq⟩, v) = Gmat E F (μ i p, u) (q, v) := by
            change (G_poly.map (MvPolynomial.eval val)) (μ i p, u) (q, v) = _
            rw [hmapG]
          rw [hℓp, hMp]
        calc ∑ p : {p : Target V k // p ∈ offTargetsAt A B i}, c (p, u) * M (p, u) (⟨q, hq⟩, v)
            = ∑ p : {p : Target V k // p ∈ offTargetsAt A B i}, ℓ (μ i p, u) * Gmat E F (μ i p, u) (q, v) :=
              Finset.sum_congr rfl fun p _ => hterm p
          _ = ∑ s ∈ Finset.univ.image (μ i), ℓ (s, u) * Gmat E F (s, u) (q, v) := by
              rw [Finset.sum_image (fun a _ b _ h => hμ_inj i h)]
          _ = ∑ s : Slot V k, ℓ (s, u) * Gmat E F (s, u) (q, v) := by
              refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs_not => ?_
              have hℓ0 : ℓ (s, u) = 0 := by
                simp only [ℓ]
                have hnotex : ¬ ∃ p : {p : Target V k // p ∈ offTargetsAt A B i}, μ i p = s := by
                  rintro ⟨p, rfl⟩; exact hs_not (Finset.mem_image_of_mem _ (Finset.mem_univ p))
                simp only [hnotex, dite_false]
              rw [hℓ0, zero_mul]
      rw [Finset.sum_comm]
      calc ∑ u : Fin r, ∑ p : {p : Target V k // p ∈ offTargetsAt A B i},
              c (p, u) * M (p, u) (⟨q, hq⟩, v)
          = ∑ u : Fin r, ∑ s : Slot V k, ℓ (s, u) * Gmat E F (s, u) (q, v) :=
            Finset.sum_congr rfl fun u _ => hreind u
        _ = ∑ s : Slot V k, ∑ u : Fin r, ℓ (s, u) * Gmat E F (s, u) (q, v) := Finset.sum_comm
    rw [hval_q, hcM]
  · rw [hx q v hq]
    simp only [vecMul, dotProduct]
    refine Finset.sum_eq_zero fun ⟨s, u⟩ _ => ?_
    by_cases hs : s ∈ offSlotsAt A B i
    · have hnot_adj : ¬ slotAdj A B s q := fun hadj =>
        hq ((slotNbrs_offDiag hM.compat hk i q).mp ⟨s, hs, hadj⟩)
      rw [Gmat_of_val_neg val hnot_adj, mul_zero]
    · rw [hℓ_supp s u hs, zero_mul]

/-- Lemma 4.1(iii) and (iv) deduced deterministically from (i) and (ii). -/
lemma phiMap_surj_and_dim_Lspace {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hM : MinimalCounterexample A B) (hk : 0 < k)
    {E F : Matrix (Idx V k r) (Idx V k r) ℂ}
    (hE : E ∈ matSub ℂ (SuppAE A)) (hF : F ∈ matSub ℂ (SuppB B))
    (hdiag_inv : ∀ i t, IsUnit (diagBlockE E i t).det)
    (hoff : ∀ i : V, ∀ x ∈ targetVecSub ℂ (offTargetsAt A B i) r,
      ∃ ℓ ∈ slotVecSub ℂ (offSlotsAt A B i) r, ℓ ᵥ* Gmat E F = x) :
    Function.Surjective (phiMap hM.compat E F hE hF) ∧
    ∀ i : V, Module.finrank ℂ (Lspace (A := A) (B := B) E F i) = r * (k + epsNat A B i) := by
  classical
  have hG_supp : ∀ s u p v, ¬ slotAdj A B s p → Gmat E F (s, u) (p, v) = 0 := by
    intro s u p v hnot
    rcases s with ⟨a, j⟩ | ⟨t', j⟩
    · rcases p with ⟨t, y⟩; exact hF (j, a, u) (y, t, v) hnot
    · rcases p with ⟨t, y⟩; simp [Gmat, hE (j, t', u) (y, t, v) hnot]
  constructor
  · -- Surjectivity of `Φ_{E, F}`: solve row by row using `hoff`.
    intro ⟨Z, hZ⟩
    have hrow_mem : ∀ α : Idx V k r, targetRow Z α ∈ targetVecSub ℂ (offTargetsAt A B α.1) r := by
      intro α ⟨t, y⟩ v hnot
      exact hZ α (y, t, v) (fun h => hnot (mem_offTargetsAt.mpr h))
    choose ℓ hℓ_supp hℓ_eq using fun α : Idx V k r => hoff α.1 (targetRow Z α) (hrow_mem α)
    let X : Matrix (Idx V k r) (Idx V k r) ℂ := fun α β => ℓ α (Sum.inl (β.2.1, β.1), β.2.2)
    let Y : Matrix (Idx V k r) (Idx V k r) ℂ := fun α β => ℓ α (Sum.inr (β.2.1, β.1), β.2.2)
    have hX_mem : X ∈ matSub ℂ (SuppX A) := fun α β hnot =>
      hℓ_supp α (Sum.inl (β.2.1, β.1)) β.2.2 (fun h => hnot (mem_offSlotsAt.mp h))
    have hY_mem : Y ∈ matSub ℂ (SuppY B) := fun α β hnot =>
      hℓ_supp α (Sum.inr (β.2.1, β.1)) β.2.2 (fun h => hnot (mem_offSlotsAt.mp h))
    refine ⟨⟨(X, Y), hX_mem, hY_mem⟩, Subtype.ext ?_⟩
    ext α ⟨y, t, v⟩
    have hpr : pairRow X Y α = ℓ α := by
      ext ⟨⟨a, j⟩ | ⟨t', j⟩, u⟩ <;> rfl
    have h1 := congrFun (pairRow_vecMul_Gmat X Y E F α) ((t, y), v)
    rw [hpr, hℓ_eq α] at h1
    exact h1.symm
  · -- `dim L_i = r * (k + ε_i)` by rank-nullity on `slotVecSub (slotsAt i) → targetVecSub (targetsAt i)`.
    intro i
    let mapG : slotVecSub ℂ (slotsAt A B i) r →ₗ[ℂ] targetVecSub ℂ (targetsAt A B i) r :=
      { toFun := fun ℓ => ⟨ℓ.1 ᵥ* Gmat E F, fun p v hp => by
          simp only [vecMul, dotProduct]
          refine Finset.sum_eq_zero fun ⟨s, u⟩ _ => ?_
          by_cases hs : s ∈ slotsAt A B i
          · have hnot : ¬ slotAdj A B s p := fun hadj => hp ((slotNbrs_all hk i p).mp ⟨s, hs, hadj⟩)
            rw [hG_supp s u p v hnot, mul_zero]
          · rw [ℓ.2 s u hs, zero_mul]⟩
        map_add' := fun ℓ₁ ℓ₂ => Subtype.ext (add_vecMul _ _ _)
        map_smul' := fun c ℓ => Subtype.ext (smul_vecMul _ _ _) }
    have hmapG_surj : Function.Surjective mapG := by
      intro ⟨x, hx⟩
      -- First match diagonal targets `(t, i)` using diagonal `B`-slots `Sum.inr (t, i)` and `E_{t, ii}⁻¹`.
      let ℓ₁ : Slot V k × Fin r → ℂ := fun a =>
        match a.1 with
        | Sum.inl _ => 0
        | Sum.inr (t, j) =>
          if j = i then (-(fun v => x ((t, i), v)) ᵥ* (diagBlockE E i t)⁻¹) a.2 else 0
      have hℓ₁_supp : ℓ₁ ∈ slotVecSub ℂ (slotsAt A B i) r := by
        intro s u hs
        rcases s with ⟨a, j⟩ | ⟨t, j⟩
        · rfl
        · dsimp only [ℓ₁]
          split_ifs with hj
          · subst hj; exact (hs (mem_slotsAt.mpr (hM.compat.reflB t j))).elim
          · rfl
      have hℓ₁G_diag : ∀ t v, (ℓ₁ ᵥ* Gmat E F) ((t, i), v) = x ((t, i), v) := by
        intro t v
        simp only [vecMul, dotProduct]
        rw [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [ℓ₁, zero_mul, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single t]
        · rw [Finset.sum_eq_single i]
          · simp only [ite_true, Gmat, mul_neg, Finset.sum_neg_distrib]
            have hinv := congrFun (Matrix.vecMul_vecMul (-(fun w => x ((t, i), w)))
              (diagBlockE E i t)⁻¹ (diagBlockE E i t)) v
            rw [Matrix.nonsing_inv_mul _ (hdiag_inv i t), Matrix.vecMul_one] at hinv
            have hsum : ∑ u : Fin r,
                (-(fun w => x ((t, i), w)) ᵥ* (diagBlockE E i t)⁻¹) u * E (i, t, u) (i, t, v) =
                -x ((t, i), v) := by
              simpa [vecMul, dotProduct, diagBlockE] using hinv
            rw [hsum, neg_neg]
          · intro j _ hji; simp [hji]
          · intro h; exact (h (Finset.mem_univ i)).elim
        · intro t' _ ht'
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun u _ => ?_
          split_ifs with hj
          · subst hj
            have hE0 : E (j, t', u) (j, t, v) = 0 := hE _ _ (fun h => ht' h.1)
            simp [Gmat, hE0]
          · simp
        · intro h; exact (h (Finset.mem_univ t)).elim
      have hrem_off : x - ℓ₁ ᵥ* Gmat E F ∈ targetVecSub ℂ (offTargetsAt A B i) r := by
        intro ⟨t, y⟩ v hnot
        by_cases hiy : i = y
        · subst hiy; simp [hℓ₁G_diag t v]
        · have hnotT : (t, y) ∉ targetsAt A B i := fun ht =>
            hnot (mem_offTargetsAt.mpr ⟨mem_targetsAt.mp ht, hiy⟩)
          have h1 : x ((t, y), v) = 0 := hx (t, y) v hnotT
          have h2 : (ℓ₁ ᵥ* Gmat E F) ((t, y), v) = 0 := (mapG ⟨ℓ₁, hℓ₁_supp⟩).2 (t, y) v hnotT
          simp [h1, h2]
      obtain ⟨ℓ₂, hℓ₂_supp, hℓ₂_eq⟩ := hoff i (x - ℓ₁ ᵥ* Gmat E F) hrem_off
      have hℓ₂_slots : ℓ₂ ∈ slotVecSub ℂ (slotsAt A B i) r := fun s u hs =>
        hℓ₂_supp s u (fun h => hs (by
          rcases s with ⟨a, j⟩ | ⟨t, j⟩
          · exact mem_slotsAt.mpr (mem_offSlotsAt.mp h).1
          · exact mem_slotsAt.mpr (mem_offSlotsAt.mp h).1))
      refine ⟨⟨ℓ₁ + ℓ₂, Submodule.add_mem _ hℓ₁_supp hℓ₂_slots⟩, Subtype.ext ?_⟩
      change (ℓ₁ + ℓ₂) ᵥ* Gmat E F = x
      rw [add_vecMul, hℓ₂_eq, add_sub_cancel]
    have hker : Module.finrank ℂ (LinearMap.ker mapG) =
        Module.finrank ℂ (Lspace (A := A) (B := B) E F i) := by
      let e : LinearMap.ker mapG ≃ₗ[ℂ] Lspace (A := A) (B := B) E F i :=
        { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, Subtype.ext y.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker mapG
    rw [LinearMap.range_eq_top.mpr hmapG_surj, finrank_top, finrank_targetVecSub,
      finrank_slotVecSub, hker, card_slotsAt, card_targetsAt] at hrn
    have heps := epsNat_add_eq hM i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at heps
    have hmul : r * (k * (relSet A i).card + ∑ t : Fin k, (relSet (B t) i).card) =
        r * (∑ t : Fin k, (relSet (CRel A (B t)) i).card) + r * (k + epsNat A B i) := by
      rw [← mul_add]; congr 1; omega
    omega

end Lemma41

/-! ### Section 4.3: Lemma 4.3(`k`), Lemma 4.4(`k`) via `ZMod 2`, and Corollary 4.5(`k`) -/

section Lemma43And44

variable {V : Type*} [Fintype V] [DecidableEq V] {k r : ℕ}

/-- CFZ Lemma 4.3(`k`): `dim (⨆ i ∈ J, L_i) + dim D_J(E, F) = ∑ i ∈ J, dim L_i`. -/
lemma finrank_iSup_Lspace_add_depSpace {K : Type*} [Field K]
    {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (E F : Matrix (Idx V k r) (Idx V k r) K) (J : Finset V) :
    Module.finrank K (↥(⨆ i ∈ J, Lspace (A := A) (B := B) E F i)) +
      Module.finrank K (depSpace (A := A) (B := B) E F J) =
    ∑ i ∈ J, Module.finrank K (Lspace (A := A) (B := B) E F i) := by
  classical
  let sumMap : (∀ i : J, Lspace (A := A) (B := B) E F i.1) →ₗ[K] (Slot V k × Fin r → K) :=
    { toFun := fun f => ∑ i : J, (f i).1
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum] }
  have hrange : LinearMap.range sumMap = ⨆ i ∈ J, Lspace (A := A) (B := B) E F i := by
    apply le_antisymm
    · rintro v ⟨f, rfl⟩
      refine Submodule.sum_mem _ fun i _ => ?_
      exact Submodule.mem_iSup_of_mem i.1 (Submodule.mem_iSup_of_mem i.2 (f i).2)
    · refine iSup₂_le fun i hi => ?_
      intro v hv
      refine ⟨fun j : J => if h : j.1 = i then ⟨v, h ▸ hv⟩ else 0, ?_⟩
      change ∑ j : J, (if h : j.1 = i then (⟨v, h ▸ hv⟩ : Lspace E F j.1) else 0).1 = v
      rw [Finset.sum_eq_single (⟨i, hi⟩ : J)]
      · simp
      · intro j _ hj; simp [Subtype.ext_iff.not.mp hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hker : Module.finrank K (LinearMap.ker sumMap) =
      Module.finrank K (depSpace (A := A) (B := B) E F J) := by
    let e : LinearMap.ker sumMap ≃ₗ[K] depSpace (A := A) (B := B) E F J :=
      { toFun := fun x =>
          ⟨fun a i => (x.1 i).1 a, by
            refine ⟨fun s u => ⟨fun i hi => ?_, ?_⟩, fun p v => ?_⟩
            · have hs : s ∉ slotsAt A B i.1 := fun hs =>
                hi (Finset.mem_filter.mpr ⟨i.2, hs⟩)
              exact (x.1 i).2.1 s u hs
            · have hx0 := congrFun x.2 (s, u)
              simpa [sumMap] using hx0
            · ext i
              have hGi := congrFun (x.1 i).2.2 (p, v)
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              simpa [vecMul, dotProduct, Fintype.sum_prod_type, mul_comm] using hGi⟩
        invFun := fun h =>
          ⟨fun i => ⟨fun a => h.1 a i, ⟨fun s u hs => (h.2.1 s u).1 i (fun hi =>
              hs (Finset.mem_filter.mp hi).2), by
            ext ⟨p, v⟩
            have hp := congrFun (h.2.2 p v) i
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp
            simpa [vecMul, dotProduct, Fintype.sum_prod_type, mul_comm] using hp⟩⟩, by
            ext ⟨s, u⟩
            have hs := (h.2.1 s u).2
            simpa [sumMap] using hs⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [hrange, hker, Module.finrank_pi_fintype] at hrn
  rw [hrn]
  exact Finset.sum_coe_sort J (fun i => Module.finrank K (Lspace (A := A) (B := B) E F i))

open scoped Classical in
/-- Over `ZMod 2`, counting `(E, F)` for which a fixed `J`-array `h` lies in `depSpace`. -/
private lemma card_vals_in_depSpace_zmod2 {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (J : Finset V) (h : Slot V k × Fin r → (J → ZMod 2))
    (hh : ∀ s u, h (s, u) ∈ zeroSumSub (ZMod 2) J (Jslot A B J s)) :
    let U : Slot V k → Submodule (ZMod 2) (J → ZMod 2) := fun s =>
      Submodule.span (ZMod 2) (Set.range fun u : Fin r => h (s, u))
    (Finset.univ.filter fun val : FreeIdx A B r → ZMod 2 =>
        h ∈ depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
          (F_of_val (A := A) (B := B) val) J).card *
      2 ^ (r * ∑ p : Target V k, Module.finrank (ZMod 2) (targetSup A B U p)) =
    2 ^ Fintype.card (FreeIdx A B r) := by
  intro U
  -- Decompose `FreeIdx A B r` by column `q = (p, v) : Target V k × Fin r`.
  let ColFree (q : Target V k × Fin r) := {s : Slot V k // slotAdj A B s q.1} × Fin r
  let eqFree : FreeIdx A B r ≃ Σ q : Target V k × Fin r, ColFree q :=
    { toFun := fun x => ⟨x.1.2, ⟨x.1.1.1, x.2⟩, x.1.1.2⟩
      invFun := fun y => ⟨((y.2.1.1, y.2.2), y.1), y.2.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let φ (q : Target V k × Fin r) : (ColFree q → ZMod 2) →ₗ[ZMod 2] (J → ZMod 2) :=
    { toFun := fun c => ∑ x : ColFree q, c x • h (x.1.1, x.2)
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [smul_smul, Finset.smul_sum] }
  have hrange_φ : ∀ q : Target V k × Fin r, LinearMap.range (φ q) = targetSup A B U q.1 := by
    intro q
    apply le_antisymm
    · rintro v ⟨c, rfl⟩
      refine Submodule.sum_mem _ fun ⟨⟨s, hadj⟩, u⟩ _ => Submodule.smul_mem _ _ ?_
      exact Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hadj
        (Submodule.subset_span ⟨u, rfl⟩))
    · refine iSup₂_le fun s hadj => ?_
      rw [Submodule.span_le]
      rintro v ⟨u, rfl⟩
      refine ⟨Pi.single (M := fun _ : ColFree q => ZMod 2) (⟨s, hadj⟩, u) (1 : ZMod 2), ?_⟩
      change ∑ x : ColFree q,
        Pi.single (M := fun _ : ColFree q => ZMod 2) (⟨s, hadj⟩, u) (1 : ZMod 2) x • h (x.1.1, x.2) =
        h (s, u)
      rw [Finset.sum_eq_single (⟨s, hadj⟩, u)]
      · simp
      · intro x _ hx; simp [Pi.single_eq_of_ne hx]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hker_card : ∀ q : Target V k × Fin r,
      Fintype.card (LinearMap.ker (φ q)) * 2 ^ Module.finrank (ZMod 2) (targetSup A B U q.1) =
      2 ^ Fintype.card (ColFree q) := by
    intro q
    have hrn := LinearMap.finrank_range_add_finrank_ker (φ q)
    rw [hrange_φ q, Module.finrank_pi, Fintype.card_eq_nat_card] at hrn
    have hcard_ker : Fintype.card (LinearMap.ker (φ q)) =
        2 ^ Module.finrank (ZMod 2) (LinearMap.ker (φ q)) := by
      have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (φ q))
      simpa [ZMod.card] using h1
    rw [hcard_ker, ← pow_add, add_comm, hrn, Fintype.card_eq_nat_card]
  -- Bijection between `{val | h ∈ depSpace val}` and `∀ q, ker (φ q)`.
  let goodVal := {val : FreeIdx A B r → ZMod 2 //
    h ∈ depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
      (F_of_val (A := A) (B := B) val) J}
  let eqGood : goodVal ≃ ∀ q : Target V k × Fin r, LinearMap.ker (φ q) :=
    { toFun := fun v q =>
        ⟨fun x => v.1 (eqFree.symm ⟨q, x⟩), by
          rw [LinearMap.mem_ker]
          change ∑ x : ColFree q, v.1 (eqFree.symm ⟨q, x⟩) • h (x.1.1, x.2) = 0
          have hv := v.2.2 q.1 q.2
          have hsum : ∑ x : ColFree q, v.1 (eqFree.symm ⟨q, x⟩) • h (x.1.1, x.2) =
              ∑ s : Slot V k, ∑ u : Fin r,
                Gmat (E_of_val (A := A) (B := B) v.1) (F_of_val (A := A) (B := B) v.1) (s, u) q •
                  h (s, u) := by
            rw [Fintype.sum_prod_type]
            symm
            calc ∑ s : Slot V k, ∑ u : Fin r,
                    Gmat (E_of_val v.1) (F_of_val v.1) (s, u) q • h (s, u)
                = ∑ s ∈ Finset.univ.filter (fun s => slotAdj A B s q.1),
                    ∑ u : Fin r, Gmat (E_of_val v.1) (F_of_val v.1) (s, u) q • h (s, u) := by
                  symm
                  refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_
                  have hnot : ¬ slotAdj A B s q.1 := fun h' => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
                  exact Finset.sum_eq_zero fun u _ => by rw [Gmat_of_val_neg v.1 hnot, zero_smul]
              _ = ∑ s : {s : Slot V k // slotAdj A B s q.1},
                    ∑ u : Fin r, v.1 ⟨((s.1, u), q), s.2⟩ • h (s.1, u) := by
                  symm
                  refine Finset.sum_bij (fun s _ => s.1)
                    (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
                    (fun _ _ _ _ hab => Subtype.ext hab)
                    (fun s hs => ⟨⟨s, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
                    (fun s _ => Finset.sum_congr rfl fun u _ => by rw [Gmat_of_val_pos v.1 s.2])
          rw [hsum]
          exact hv⟩
      invFun := fun f =>
        ⟨fun x => (f (eqFree x).1).1 (eqFree x).2, ⟨hh, fun p v => by
          have hf := (f (p, v)).2
          rw [LinearMap.mem_ker] at hf
          change ∑ x : ColFree (p, v), (f (p, v)).1 x • h (x.1.1, x.2) = 0 at hf
          have hsum : ∑ s : Slot V k, ∑ u : Fin r,
              Gmat (E_of_val (A := A) (B := B) (fun x => (f (eqFree x).1).1 (eqFree x).2))
                (F_of_val (A := A) (B := B) (fun x => (f (eqFree x).1).1 (eqFree x).2))
                (s, u) (p, v) • h (s, u) =
              ∑ x : ColFree (p, v), (f (p, v)).1 x • h (x.1.1, x.2) := by
            rw [Fintype.sum_prod_type]
            calc ∑ s : Slot V k, ∑ u : Fin r,
                    Gmat _ _ (s, u) (p, v) • h (s, u)
                = ∑ s ∈ Finset.univ.filter (fun s => slotAdj A B s p),
                    ∑ u : Fin r, Gmat _ _ (s, u) (p, v) • h (s, u) := by
                  symm
                  refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_
                  have hnot : ¬ slotAdj A B s p := fun h' => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
                  exact Finset.sum_eq_zero fun u _ => by rw [Gmat_of_val_neg _ hnot, zero_smul]
              _ = ∑ s : {s : Slot V k // slotAdj A B s p},
                    ∑ u : Fin r, (f (p, v)).1 (s, u) • h (s.1, u) := by
                  symm
                  refine Finset.sum_bij (fun s _ => s.1)
                    (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
                    (fun _ _ _ _ hab => Subtype.ext hab)
                    (fun s hs => ⟨⟨s, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
                    (fun s _ => Finset.sum_congr rfl fun u _ => by rw [Gmat_of_val_pos _ s.2]; rfl)
          rw [hsum]
          exact hf⟩⟩
      left_inv := fun v => Subtype.ext (funext fun x => congrArg v.1 (eqFree.symm_apply_apply x))
      right_inv := fun f => funext fun q => Subtype.ext (funext fun x => rfl) }
  have hcard_lhs : (Finset.univ.filter fun val : FreeIdx A B r → ZMod 2 =>
      h ∈ depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
        (F_of_val (A := A) (B := B) val) J).card =
      ∏ q : Target V k × Fin r, Fintype.card (LinearMap.ker (φ q)) := by
    rw [← Fintype.card_subtype, Fintype.card_congr eqGood, Fintype.card_pi]
  have hprod : (∏ q : Target V k × Fin r, Fintype.card (LinearMap.ker (φ q))) *
      (∏ q : Target V k × Fin r, 2 ^ Module.finrank (ZMod 2) (targetSup A B U q.1)) =
      ∏ q : Target V k × Fin r, 2 ^ Fintype.card (ColFree q) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => hker_card q
  rw [hcard_lhs]
  have hpowW : ∏ q : Target V k × Fin r, 2 ^ Module.finrank (ZMod 2) (targetSup A B U q.1) =
      2 ^ (r * ∑ p : Target V k, Module.finrank (ZMod 2) (targetSup A B U p)) := by
    rw [Finset.prod_pow_eq_pow_sum, Fintype.sum_prod_type]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    calc ∑ y : Fin r, Module.finrank (ZMod 2) (targetSup A B U (p, y).1)
        = ∑ _y : Fin r, Module.finrank (ZMod 2) (targetSup A B U p) :=
          Finset.sum_congr rfl fun _ _ => rfl
      _ = r * Module.finrank (ZMod 2) (targetSup A B U p) := by simp
  have hpowN : ∏ q : Target V k × Fin r, 2 ^ Fintype.card (ColFree q) =
      2 ^ Fintype.card (FreeIdx A B r) := by
    rw [Finset.prod_pow_eq_pow_sum, Fintype.card_congr eqFree, Fintype.card_sigma]
  rw [← hpowW, ← hpowN]
  exact hprod

/-- Counting over `ZMod 2`: for large `r`, for each nonempty `J`, there exists `(E_J, F_J)` over
`ZMod 2` with `dim D_J(E_J, F_J) ≤ r * ∑ i ∈ J, ε_i`. -/
private lemma exists_zmod2_depSpace_le {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hM : MinimalCounterexample A B) (hk : 0 < k) :
    ∃ r : ℕ, 0 < r ∧ ∀ J : Finset V, J.Nonempty →
      ∃ val : FreeIdx A B r → ZMod 2,
        Module.finrank (ZMod 2)
          (depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
            (F_of_val (A := A) (B := B) val) J) ≤
        r * ∑ i ∈ J, epsNat A B i := by
  classical
  -- For each `J : Finset V`, let `SubFam J` be the finite type of families `U_s ≤ H(J_s)` over `ZMod 2`.
  let SubFam (J : Finset V) :=
    ∀ s : Slot V k, {S : Submodule (ZMod 2) (J → ZMod 2) // S ≤ zeroSumSub (ZMod 2) J (Jslot A B J s)}
  -- Note `SubFam J` is finite because `Submodule (ZMod 2) (J → ZMod 2)` injects into `Set (J → ZMod 2)`!
  have : ∀ J : Finset V, Finite (SubFam J) := fun J => by
    have : ∀ s : Slot V k, Finite (Submodule (ZMod 2) (J → ZMod 2)) := fun _ =>
      Finite.of_injective (fun S : Submodule (ZMod 2) (J → ZMod 2) => (S : Set (J → ZMod 2)))
        SetLike.coe_injective
    infer_instance
  let κ : ℕ := (Finset.univ : Finset (Finset V)).sup fun J => Nat.card (SubFam J)
  let r : ℕ := κ + 1
  have hr_pos : 0 < r := Nat.succ_pos _
  have h2r_gt : ∀ J : Finset V, Nat.card (SubFam J) < 2 ^ r := fun J => by
    have hle : Nat.card (SubFam J) ≤ κ :=
      Finset.le_sup (f := fun J : Finset V => Nat.card (SubFam J)) (Finset.mem_univ J)
    have hlt : κ < 2 ^ (κ + 1) := lt_trans (Nat.lt_succ_self κ) (Nat.lt_two_pow_self)
    exact lt_of_le_of_lt hle hlt
  refine ⟨r, hr_pos, fun J hJ => ?_⟩
  let : Fintype (SubFam J) := Fintype.ofFinite (SubFam J)
  let N := Fintype.card (FreeIdx A B r)
  let epsJ := ∑ i ∈ J, epsNat A B i
  let JArr := {h : Slot V k × Fin r → (J → ZMod 2) //
    ∀ s u, h (s, u) ∈ zeroSumSub (ZMod 2) J (Jslot A B J s)}
  -- Double-count `S := ∑ val, card (depSpace val J)` in `ℚ`.
  let Uof (h : JArr) : SubFam J := fun s =>
    ⟨Submodule.span (ZMod 2) (Set.range fun u : Fin r => h.1 (s, u)), by
      rw [Submodule.span_le]; rintro _ ⟨u, rfl⟩; exact h.2 s u⟩
  have hsum_eq : ∑ val : FreeIdx A B r → ZMod 2,
      (Fintype.card (depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
        (F_of_val (A := A) (B := B) val) J) : ℚ) =
      ∑ h : JArr, ((Finset.univ.filter fun val : FreeIdx A B r → ZMod 2 =>
        h.1 ∈ depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
          (F_of_val (A := A) (B := B) val) J).card : ℚ) := by
    have hnat : ∑ val : FreeIdx A B r → ZMod 2,
        Fintype.card (depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
          (F_of_val (A := A) (B := B) val) J) =
        ∑ h : JArr, (Finset.univ.filter fun val : FreeIdx A B r → ZMod 2 =>
          h.1 ∈ depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
            (F_of_val (A := A) (B := B) val) J).card := by
      have hlhs : ∀ val : FreeIdx A B r → ZMod 2,
          Fintype.card (depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
            (F_of_val (A := A) (B := B) val) J) =
          ∑ h : JArr, if h.1 ∈ depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
            (F_of_val (A := A) (B := B) val) J then 1 else 0 := by
        intro val
        rw [← Finset.card_filter, ← Fintype.card_subtype]
        let e : depSpace (A := A) (B := B) (E_of_val val) (F_of_val val) J ≃
            {h : JArr // h.1 ∈ depSpace (A := A) (B := B) (E_of_val val) (F_of_val val) J} :=
          { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
            invFun := fun y => ⟨y.1.1, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Fintype.card_congr e
      simp_rw [hlhs]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.card_filter]
    exact_mod_cast hnat
  -- Bound contribution of each `U : SubFam J`.
  have hcontrib : ∀ U : SubFam J,
      ∑ h ∈ Finset.univ.filter (fun h : JArr => Uof h = U),
        ((Finset.univ.filter fun val : FreeIdx A B r → ZMod 2 =>
          h.1 ∈ depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
            (F_of_val (A := A) (B := B) val) J).card : ℚ) ≤
      (2 : ℚ) ^ N *
        (2 : ℚ) ^ ((r : ℤ) * ((∑ s : Slot V k, (Module.finrank (ZMod 2) (U s).1 : ℤ)) -
          (∑ p : Target V k, (Module.finrank (ZMod 2) (targetSup A B (fun s => (U s).1) p) : ℤ)))) := by
    intro U
    let dU := ∑ s : Slot V k, Module.finrank (ZMod 2) (U s).1
    let dW := ∑ p : Target V k, Module.finrank (ZMod 2) (targetSup A B (fun s => (U s).1) p)
    have heach : ∀ h ∈ Finset.univ.filter (fun h : JArr => Uof h = U),
        ((Finset.univ.filter fun val : FreeIdx A B r → ZMod 2 =>
          h.1 ∈ depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
            (F_of_val (A := A) (B := B) val) J).card : ℚ) =
        (2 : ℚ) ^ N / (2 : ℚ) ^ (r * dW) := by
      intro h hh
      have hUeq : Uof h = U := (Finset.mem_filter.mp hh).2
      have hcnt := card_vals_in_depSpace_zmod2 (A := A) (B := B) J h.1 h.2
      dsimp only at hcnt
      have hW_eq : (∑ p : Target V k, Module.finrank (ZMod 2)
          (targetSup A B (fun s => Submodule.span (ZMod 2) (Set.range fun u => h.1 (s, u))) p)) = dW := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have hfun : (fun s => Submodule.span (ZMod 2) (Set.range fun u => h.1 (s, u))) =
            (fun s => (U s).1) := funext fun s => congrArg Subtype.val (congrFun hUeq s)
        rw [hfun]
      rw [hW_eq] at hcnt
      have hcntQ : ((Finset.univ.filter fun val : FreeIdx A B r → ZMod 2 =>
          h.1 ∈ depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
            (F_of_val (A := A) (B := B) val) J).card : ℚ) * (2 : ℚ) ^ (r * dW) = (2 : ℚ) ^ N := by
        exact_mod_cast hcnt
      have hpos : (2 : ℚ) ^ (r * dW) ≠ 0 := by positivity
      exact eq_div_of_mul_eq hpos hcntQ
    -- Number of `h : JArr` with `Uof h = U` is at most `2 ^ (r * dU)`.
    have hcard_fiber : (Finset.univ.filter (fun h : JArr => Uof h = U)).card ≤ 2 ^ (r * dU) := by
      let Box := ∀ a : Slot V k × Fin r, (U a.1).1
      have hbox_card : Fintype.card Box = 2 ^ (r * dU) := by
        rw [Fintype.card_pi, Fintype.prod_prod_type]
        dsimp only
        have hper : ∀ s : Slot V k, ∏ _u : Fin r, Fintype.card (U s).1 =
            2 ^ (r * Module.finrank (ZMod 2) (U s).1) := fun s => by
          have hc : Fintype.card (U s).1 = 2 ^ Module.finrank (ZMod 2) (U s).1 := by
            have := Module.card_eq_pow_finrank (K := ZMod 2) (V := (U s).1)
            simpa [ZMod.card] using this
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hc, ← pow_mul, mul_comm]
        simp_rw [hper, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
        rfl
      rw [← hbox_card, ← Fintype.card_subtype]
      refine Fintype.card_le_of_injective
        (fun h => fun a => ⟨h.1.1 a, by
          have hmem : h.1.1 a ∈ (Uof h.1 a.1).1 := Submodule.subset_span ⟨a.2, rfl⟩
          have hUeq : Uof h.1 = U := h.2
          rwa [hUeq] at hmem⟩) ?_
      intro h₁ h₂ heq
      exact Subtype.ext (Subtype.ext (funext fun a => congrArg Subtype.val (congrFun heq a)))
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
    have hcardQ : ((Finset.univ.filter (fun h : JArr => Uof h = U)).card : ℚ) ≤ (2 : ℚ) ^ (r * dU) := by
      exact_mod_cast hcard_fiber
    have hstep := mul_le_mul_of_nonneg_right hcardQ (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ N / (2 : ℚ) ^ (r * dW))
    refine hstep.trans_eq ?_
    have hz : ((r : ℤ) * ((∑ s : Slot V k, (Module.finrank (ZMod 2) (U s).1 : ℤ)) -
        (∑ p : Target V k, (Module.finrank (ZMod 2) (targetSup A B (fun s => (U s).1) p) : ℤ)))) =
        ((r * dU : ℕ) : ℤ) - ((r * dW : ℕ) : ℤ) := by
      dsimp only [dU, dW]; push_cast; ring
    rw [hz, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
    ring
  -- Split `∑ U : SubFam J` into `U_top` and `U ≠ U_top`, apply `MinimalCounterexample.dim_ineq`!
  let Utop : SubFam J := fun s => ⟨zeroSumSub (ZMod 2) J (Jslot A B J s), le_rfl⟩
  have htotal : ∑ val : FreeIdx A B r → ZMod 2,
      (Fintype.card (depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
        (F_of_val (A := A) (B := B) val) J) : ℚ) <
      (2 : ℚ) ^ N * (2 : ℚ) ^ (r * epsJ + 1) := by
    rw [hsum_eq]
    have hpart : ∑ h : JArr, ((Finset.univ.filter fun val : FreeIdx A B r → ZMod 2 =>
        h.1 ∈ depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
          (F_of_val (A := A) (B := B) val) J).card : ℚ) =
        ∑ U : SubFam J, ∑ h ∈ Finset.univ.filter (fun h : JArr => Uof h = U),
          ((Finset.univ.filter fun val : FreeIdx A B r → ZMod 2 =>
            h.1 ∈ depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
              (F_of_val (A := A) (B := B) val) J).card : ℚ) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hpart]
    have hle1 := Finset.sum_le_sum fun U (_ : U ∈ (Finset.univ : Finset (SubFam J))) => hcontrib U
    -- Bound each term using `MinimalCounterexample.dim_ineq` over `ZMod 2`.
    have hterm : ∀ U : SubFam J,
        (2 : ℚ) ^ ((r : ℤ) * ((∑ s : Slot V k, (Module.finrank (ZMod 2) (U s).1 : ℤ)) -
          (∑ p : Target V k, (Module.finrank (ZMod 2) (targetSup A B (fun s => (U s).1) p) : ℤ)))) ≤
        if U = Utop then (2 : ℚ) ^ (r * epsJ) else (2 : ℚ) ^ ((r : ℤ) * (epsJ : ℤ) - (r : ℤ)) := by
      intro U
      have hdim := hM.dim_ineq (K := ZMod 2) hk J hJ (fun s => (U s).1) (fun s => (U s).2)
      by_cases hU : U = Utop
      · simp only [hU, ite_true]
        have hexp : (r : ℤ) * ((∑ s : Slot V k, (Module.finrank (ZMod 2) (U s).1 : ℤ)) -
            (∑ p : Target V k, (Module.finrank (ZMod 2) (targetSup A B (fun s => (U s).1) p) : ℤ))) ≤
            ((r * epsJ : ℕ) : ℤ) := by
          push_cast; nlinarith [hdim.1]
        have h1 : (2 : ℚ) ^ ((r : ℤ) * ((∑ s : Slot V k, (Module.finrank (ZMod 2) (U s).1 : ℤ)) -
            (∑ p : Target V k, (Module.finrank (ZMod 2) (targetSup A B (fun s => (U s).1) p) : ℤ)))) ≤
            (2 : ℚ) ^ ((r * epsJ : ℕ) : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) hexp
        exact h1.trans_eq (zpow_natCast (2 : ℚ) (r * epsJ))
      · simp only [hU, ite_false]
        have hne_s : ∃ s : Slot V k, (U s).1 ≠ zeroSumSub (ZMod 2) J (Jslot A B J s) := by
          by_contra hall
          push Not at hall
          exact hU (funext fun s => Subtype.ext (hall s))
        have hstrict := hdim.2 hne_s
        have hexp : (r : ℤ) * ((∑ s : Slot V k, (Module.finrank (ZMod 2) (U s).1 : ℤ)) -
            (∑ p : Target V k, (Module.finrank (ZMod 2) (targetSup A B (fun s => (U s).1) p) : ℤ))) ≤
            (r : ℤ) * (epsJ : ℤ) - (r : ℤ) := by
          have h1 : (∑ s : Slot V k, (Module.finrank (ZMod 2) (U s).1 : ℤ)) -
              (∑ p : Target V k, (Module.finrank (ZMod 2) (targetSup A B (fun s => (U s).1) p) : ℤ)) ≤
              (epsJ : ℤ) - 1 := by omega
          nlinarith
        exact zpow_le_zpow_right₀ (by norm_num) hexp
    have hsum_le : ∑ U : SubFam J,
        (2 : ℚ) ^ ((r : ℤ) * ((∑ s : Slot V k, (Module.finrank (ZMod 2) (U s).1 : ℤ)) -
          (∑ p : Target V k, (Module.finrank (ZMod 2) (targetSup A B (fun s => (U s).1) p) : ℤ)))) <
        (2 : ℚ) ^ (r * epsJ + 1) := by
      have h1 : ∑ U : SubFam J,
          (2 : ℚ) ^ ((r : ℤ) * ((∑ s : Slot V k, (Module.finrank (ZMod 2) (U s).1 : ℤ)) -
            (∑ p : Target V k, (Module.finrank (ZMod 2) (targetSup A B (fun s => (U s).1) p) : ℤ)))) ≤
          ∑ U : SubFam J,
            (if U = Utop then (2 : ℚ) ^ (r * epsJ) else (2 : ℚ) ^ ((r : ℤ) * (epsJ : ℤ) - (r : ℤ))) :=
        Finset.sum_le_sum fun U _ => hterm U
      have h2 : ∑ U : SubFam J,
          (if U = Utop then (2 : ℚ) ^ (r * epsJ) else (2 : ℚ) ^ ((r : ℤ) * (epsJ : ℤ) - (r : ℤ))) =
          (2 : ℚ) ^ (r * epsJ) +
            (((Finset.univ.erase Utop).card : ℕ) : ℚ) * (2 : ℚ) ^ ((r : ℤ) * (epsJ : ℤ) - (r : ℤ)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Utop)]
        simp only [ite_true]
        congr 1
        have hconst : ∑ U ∈ Finset.univ.erase Utop,
            (if U = Utop then (2 : ℚ) ^ (r * epsJ) else (2 : ℚ) ^ ((r : ℤ) * (epsJ : ℤ) - (r : ℤ))) =
            ∑ _U ∈ Finset.univ.erase Utop, (2 : ℚ) ^ ((r : ℤ) * (epsJ : ℤ) - (r : ℤ)) :=
          Finset.sum_congr rfl fun U hU => by simp only [Finset.ne_of_mem_erase hU, ite_false]
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard_lt : (((Finset.univ.erase Utop).card : ℕ) : ℚ) < (2 : ℚ) ^ r := by
        have hlt_nat : (Finset.univ.erase Utop).card < 2 ^ r := by
          have h1' : (Finset.univ.erase Utop).card < Fintype.card (SubFam J) := by
            rw [← Finset.card_univ]; exact Finset.card_erase_lt_of_mem (Finset.mem_univ Utop)
          have h2' : Fintype.card (SubFam J) = Nat.card (SubFam J) := (Nat.card_eq_fintype_card).symm
          exact lt_trans h1' (h2'.symm ▸ h2r_gt J)
        exact_mod_cast hlt_nat
      have hprod_lt : (((Finset.univ.erase Utop).card : ℕ) : ℚ) *
          (2 : ℚ) ^ ((r : ℤ) * (epsJ : ℤ) - (r : ℤ)) < (2 : ℚ) ^ (r * epsJ) := by
        have hpos : (0 : ℚ) < (2 : ℚ) ^ ((r : ℤ) * (epsJ : ℤ) - (r : ℤ)) := by positivity
        have hlt := mul_lt_mul_of_pos_right hcard_lt hpos
        refine hlt.trans_eq ?_
        rw [← zpow_natCast (2 : ℚ) r, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        have hexp : (r : ℤ) + ((r : ℤ) * (epsJ : ℤ) - (r : ℤ)) = ((r * epsJ : ℕ) : ℤ) := by
          push_cast; ring
        rw [hexp, zpow_natCast]
      rw [pow_succ, mul_two]
      linarith
    have hmul_sum : ∑ U : SubFam J, (2 : ℚ) ^ N *
        (2 : ℚ) ^ ((r : ℤ) * ((∑ s : Slot V k, (Module.finrank (ZMod 2) (U s).1 : ℤ)) -
          (∑ p : Target V k, (Module.finrank (ZMod 2) (targetSup A B (fun s => (U s).1) p) : ℤ)))) =
        (2 : ℚ) ^ N * ∑ U : SubFam J,
          (2 : ℚ) ^ ((r : ℤ) * ((∑ s : Slot V k, (Module.finrank (ZMod 2) (U s).1 : ℤ)) -
            (∑ p : Target V k, (Module.finrank (ZMod 2) (targetSup A B (fun s => (U s).1) p) : ℤ)))) := by
      rw [Finset.mul_sum]
    have h2Npos : (0 : ℚ) < (2 : ℚ) ^ N := by positivity
    linarith [mul_lt_mul_of_pos_left hsum_le h2Npos]
  -- Pigeonhole: some `val : FreeIdx A B r → ZMod 2` has `card (depSpace val J) < 2 ^ (r * epsJ + 1)`.
  have hcard_vals : ((Finset.univ : Finset (FreeIdx A B r → ZMod 2)).card : ℚ) = (2 : ℚ) ^ N := by
    have h1 : (Finset.univ : Finset (FreeIdx A B r → ZMod 2)).card = 2 ^ N := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card]
    exact_mod_cast h1
  have hex : ∃ val : FreeIdx A B r → ZMod 2,
      (Fintype.card (depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
        (F_of_val (A := A) (B := B) val) J) : ℚ) < (2 : ℚ) ^ (r * epsJ + 1) := by
    by_contra hall
    push Not at hall
    have hge : (2 : ℚ) ^ N * (2 : ℚ) ^ (r * epsJ + 1) ≤
        ∑ val : FreeIdx A B r → ZMod 2,
          (Fintype.card (depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
            (F_of_val (A := A) (B := B) val) J) : ℚ) := by
      calc (2 : ℚ) ^ N * (2 : ℚ) ^ (r * epsJ + 1)
          = ∑ _val : FreeIdx A B r → ZMod 2, (2 : ℚ) ^ (r * epsJ + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_vals]
        _ ≤ _ := Finset.sum_le_sum fun val _ => hall val
    linarith
  obtain ⟨val, hval⟩ := hex
  refine ⟨val, ?_⟩
  have hlt_nat : Fintype.card (depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
      (F_of_val (A := A) (B := B) val) J) < 2 ^ (r * epsJ + 1) := by
    exact_mod_cast hval
  have hpow : Fintype.card (depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
      (F_of_val (A := A) (B := B) val) J) =
      2 ^ Module.finrank (ZMod 2) (depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
        (F_of_val (A := A) (B := B) val) J) := by
    have := Module.card_eq_pow_finrank (K := ZMod 2)
      (V := depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
        (F_of_val (A := A) (B := B) val) J)
    simpa [ZMod.card] using this
  rw [hpow] at hlt_nat
  have hlt_dim := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt_nat
  dsimp only [epsJ] at hlt_dim
  omega

/-- Field-independent coordinate representation of `depSpace` for lifting `ZMod 2 → ℤ → ℂ`. -/
private noncomputable def restSlot (A : V → V → Prop) (B : Fin k → V → V → Prop)
    (J : Finset V) (s : Slot V k) : Finset V := by
  classical
  exact if h : (Jslot A B J s).Nonempty then (Jslot A B J s).erase h.choose else ∅

private noncomputable def thetaMat (R : Type*) [CommRing R]
    (A : V → V → Prop) (B : Fin k → V → V → Prop) (r : ℕ) (J : Finset V)
    (val : FreeIdx A B r → R) :
    Matrix (Target V k × Fin r × J) (Σ s : Slot V k, Fin r × restSlot A B J s) R := by
  classical
  exact fun ⟨p, v, x⟩ ⟨s, u, i⟩ =>
    if hadj : slotAdj A B s p then
      if hne : (Jslot A B J s).Nonempty then
        val ⟨((s, u), (p, v)), hadj⟩ *
          ((if x.1 = i.1 then (1 : R) else 0) - (if x.1 = hne.choose then (1 : R) else 0))
      else 0
    else 0

private lemma thetaMat_map {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (f : R₁ →+* R₂) (A : V → V → Prop) (B : Fin k → V → V → Prop) (r : ℕ) (J : Finset V)
    (val : FreeIdx A B r → R₁) :
    (thetaMat R₁ A B r J val).map f = thetaMat R₂ A B r J (f ∘ val) := by
  classical
  ext ⟨p, v, x⟩ ⟨s, u, i⟩
  simp only [Matrix.map_apply, thetaMat, Function.comp_apply]
  split_ifs <;> simp

private lemma finrank_ker_thetaMat_eq_depSpace {K : Type*} [Field K]
    (A : V → V → Prop) (B : Fin k → V → V → Prop) (r : ℕ) (J : Finset V)
    (val : FreeIdx A B r → K) :
    Module.finrank K (LinearMap.ker (thetaMat K A B r J val).mulVecLin) =
    Module.finrank K (depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
      (F_of_val (A := A) (B := B) val) J) := by
  classical
  -- Basis equivalence `(restSlot s → K) ≃ₗ[K] zeroSumSub K J (Jslot A B J s)`.
  have hmem_base : ∀ (s : Slot V k) (hne : (Jslot A B J s).Nonempty) (i : restSlot A B J s),
      stdVec K J i.1 - stdVec K J hne.choose ∈ zeroSumSub K J (Jslot A B J s) := by
    intro s hne i
    have hi_er : i.1 ∈ (Jslot A B J s).erase hne.choose := by
      have hi := i.2; simp only [restSlot, hne, dite_true] at hi; exact hi
    have hi_Js : i.1 ∈ Jslot A B J s := Finset.mem_of_mem_erase hi_er
    have hch_Js : hne.choose ∈ Jslot A B J s := hne.choose_spec
    refine ⟨fun x hx => ?_, ?_⟩
    · have h1 := stdVec_mem_coordSub (K := K) hi_Js x hx
      have h2 := stdVec_mem_coordSub (K := K) hch_Js x hx
      simp [h1, h2]
    · have hsum_std : ∀ y ∈ J, ∑ x : J, stdVec K J y x = (1 : K) := fun y hy => by
        rw [Finset.sum_eq_single (⟨y, hy⟩ : J)]
        · simp [stdVec]
        · intro x _ hx; simp [stdVec, Subtype.ext_iff.not.mp hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      change ∑ x : J, (stdVec K J i.1 x - stdVec K J hne.choose x) = 0
      rw [Finset.sum_sub_distrib, hsum_std i.1 (Jslot_subset A B J s hi_Js),
        hsum_std hne.choose (Jslot_subset A B J s hch_Js), sub_self]
  let toZeroSum (s : Slot V k) (c : restSlot A B J s → K) : zeroSumSub K J (Jslot A B J s) :=
    if hne : (Jslot A B J s).Nonempty then
      ⟨∑ i : restSlot A B J s, c i • (stdVec K J i.1 - stdVec K J hne.choose),
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem_base s hne i)⟩
    else 0
  have htoZeroSum_apply : ∀ (s : Slot V k) (c : restSlot A B J s → K) (x : J),
      (toZeroSum s c).1 x =
        if hne : (Jslot A B J s).Nonempty then
          ∑ i : restSlot A B J s,
            c i * ((if x.1 = i.1 then (1 : K) else 0) - (if x.1 = hne.choose then (1 : K) else 0))
        else 0 := by
    intro s c x
    dsimp only [toZeroSum]
    by_cases hne : (Jslot A B J s).Nonempty
    · simp only [hne, dite_true, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdVec]
    · simp only [hne, dite_false]; rfl
  let fromZeroSum (s : Slot V k) (u : zeroSumSub K J (Jslot A B J s)) : restSlot A B J s → K :=
    fun i =>
      if hne : (Jslot A B J s).Nonempty then
        u.1 ⟨i.1, Jslot_subset A B J s (by
          have hi := i.2; simp only [restSlot, hne, dite_true, Finset.mem_erase] at hi; exact hi.2)⟩
      else 0
  have hleft_inv : ∀ s c, fromZeroSum s (toZeroSum s c) = c := by
    intro s c
    ext ⟨i, hi⟩
    by_cases hne : (Jslot A B J s).Nonempty
    · have hi_er : i ∈ (Jslot A B J s).erase hne.choose := by
        simp only [restSlot, hne, dite_true] at hi; exact hi
      have hne_ch : i ≠ hne.choose := Finset.ne_of_mem_erase hi_er
      simp only [fromZeroSum, hne, dite_true]
      rw [htoZeroSum_apply]
      simp only [hne, dite_true, hne_ch, ite_false, sub_zero]
      rw [Finset.sum_eq_single (⟨i, hi⟩ : restSlot A B J s)]
      · simp
      · intro j _ hji
        have : i ≠ j.1 := fun h => hji (Subtype.ext h.symm)
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · exfalso
      simp only [restSlot, hne, dite_false] at hi
      exact Finset.notMem_empty _ hi
  have hright_inv : ∀ s u, toZeroSum s (fromZeroSum s u) = u := by
    intro s u
    apply Subtype.ext
    by_cases hne : (Jslot A B J s).Nonempty
    · -- Check difference `d = toZeroSum s (fromZeroSum s u) - u` vanishes outside `hne.choose`,
      -- and hence vanishes everywhere since its coordinate sum is 0!
      let d : zeroSumSub K J (Jslot A B J s) := toZeroSum s (fromZeroSum s u) - u
      have hd_ne : ∀ x : J, x.1 ≠ hne.choose → d.1 x = 0 := by
        intro ⟨x, hxJ⟩ hxne
        change (toZeroSum s (fromZeroSum s u)).1 ⟨x, hxJ⟩ - u.1 ⟨x, hxJ⟩ = 0
        rw [htoZeroSum_apply]
        simp only [hne, dite_true, hxne, ite_false, sub_zero]
        by_cases hxJs : x ∈ Jslot A B J s
        · have hx_rest : x ∈ restSlot A B J s := by
            simp only [restSlot, hne, dite_true, Finset.mem_erase]
            exact ⟨hxne, hxJs⟩
          rw [Finset.sum_eq_single (⟨x, hx_rest⟩ : restSlot A B J s)]
          · simp [fromZeroSum, hne]
          · intro j _ hjx
            have : x ≠ j.1 := fun h => hjx (Subtype.ext h.symm)
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have h0 : ∀ j : restSlot A B J s, x ≠ j.1 := fun j heq => by
            have hj := j.2; simp only [restSlot, hne, dite_true, Finset.mem_erase] at hj
            exact hxJs (heq ▸ hj.2)
          have hsum0 : ∑ j : restSlot A B J s,
              fromZeroSum s u j * (if x = j.1 then (1 : K) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [h0 j]
          rw [hsum0, u.2.1 ⟨x, hxJ⟩ hxJs, sub_self]
      have hd_ch : d.1 ⟨hne.choose, Jslot_subset A B J s hne.choose_spec⟩ = 0 := by
        have hsum := d.2.2
        rw [Finset.sum_eq_single (⟨hne.choose, Jslot_subset A B J s hne.choose_spec⟩ : J)] at hsum
        · exact hsum
        · intro x _ hxne; exact hd_ne x (fun h => hxne (Subtype.ext h))
        · intro h; exact (h (Finset.mem_univ _)).elim
      ext x
      have hdx : d.1 x = 0 := by
        by_cases hx : x.1 = hne.choose
        · have hEq : x = ⟨hne.choose, Jslot_subset A B J s hne.choose_spec⟩ := Subtype.ext hx
          rw [hEq]; exact hd_ch
        · exact hd_ne x hx
      exact sub_eq_zero.mp hdx
    · ext x
      simp only [toZeroSum, hne, dite_false]
      have hxnot : x.1 ∉ Jslot A B J s := fun hx => hne ⟨x.1, hx⟩
      exact (u.2.1 x hxnot).symm
  -- Build the linear equivalence `ker (thetaMat ...).mulVecLin ≃ₗ[K] depSpace ...`.
  let toArr (c : (Σ s : Slot V k, Fin r × restSlot A B J s) → K) :
      Slot V k × Fin r → (J → K) :=
    fun ⟨s, u⟩ => (toZeroSum s (fun i => c ⟨s, u, i⟩)).1
  have hmul_eq : ∀ c (p : Target V k) (v : Fin r) (x : J),
      (thetaMat K A B r J val).mulVecLin c (p, v, x) =
      (∑ s : Slot V k, ∑ u : Fin r,
        Gmat (E_of_val (A := A) (B := B) val) (F_of_val (A := A) (B := B) val) (s, u) (p, v) •
          toArr c (s, u)) x := by
    intro c p v x
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, toArr, htoZeroSum_apply]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hadj : slotAdj A B s p
    · rw [Gmat_of_val_pos val hadj]
      by_cases hne : (Jslot A B J s).Nonempty
      · simp only [thetaMat, hadj, hne, dite_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      · simp [thetaMat, hadj, hne]
    · rw [Gmat_of_val_neg val hadj]
      simp [thetaMat, hadj]
  let e : LinearMap.ker (thetaMat K A B r J val).mulVecLin ≃ₗ[K]
      depSpace (A := A) (B := B) (E_of_val (A := A) (B := B) val)
        (F_of_val (A := A) (B := B) val) J :=
    { toFun := fun c =>
        ⟨toArr c.1, ⟨fun s u => (toZeroSum s (fun i => c.1 ⟨s, u, i⟩)).2, fun p v => by
          ext x
          rw [← hmul_eq]
          exact congrFun c.2 (p, v, x)⟩⟩
      invFun := fun h =>
        ⟨fun ⟨s, u, i⟩ => fromZeroSum s ⟨h.1 (s, u), h.2.1 s u⟩ i, by
          rw [LinearMap.mem_ker]
          ext ⟨p, v, x⟩
          rw [hmul_eq]
          have harr : toArr (fun ⟨s, u, i⟩ => fromZeroSum s ⟨h.1 (s, u), h.2.1 s u⟩ i) = h.1 := by
            ext ⟨s, u⟩ y
            change (toZeroSum s (fromZeroSum s ⟨h.1 (s, u), h.2.1 s u⟩)).1 y = h.1 (s, u) y
            rw [hright_inv]
          rw [harr]
          exact congrFun (h.2.2 p v) x⟩
      left_inv := fun c => Subtype.ext (funext fun ⟨s, u, i⟩ => by
        change fromZeroSum s (toZeroSum s (fun i' => c.1 ⟨s, u, i'⟩)) i = c.1 ⟨s, u, i⟩
        rw [hleft_inv])
      right_inv := fun h => Subtype.ext (funext fun ⟨s, u⟩ => by
        change (toZeroSum s (fromZeroSum s ⟨h.1 (s, u), h.2.1 s u⟩)).1 = h.1 (s, u)
        rw [hright_inv])
      map_add' := fun c₁ c₂ => Subtype.ext (funext fun ⟨s, u⟩ => funext fun x => by
        change (toZeroSum s (fun i => (c₁.1 + c₂.1) ⟨s, u, i⟩)).1 x =
          (toZeroSum s (fun i => c₁.1 ⟨s, u, i⟩)).1 x + (toZeroSum s (fun i => c₂.1 ⟨s, u, i⟩)).1 x
        rw [htoZeroSum_apply, htoZeroSum_apply, htoZeroSum_apply]
        by_cases hne : (Jslot A B J s).Nonempty
        · simp only [hne, dite_true, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        · simp only [hne, dite_false, add_zero])
      map_smul' := fun a c => Subtype.ext (funext fun ⟨s, u⟩ => funext fun x => by
        change (toZeroSum s (fun i => (a • c.1) ⟨s, u, i⟩)).1 x =
          a * (toZeroSum s (fun i => c.1 ⟨s, u, i⟩)).1 x
        rw [htoZeroSum_apply, htoZeroSum_apply]
        by_cases hne : (Jslot A B J s).Nonempty
        · simp only [hne, dite_true, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        · simp only [hne, dite_false, mul_zero]) }
  exact e.finrank_eq

/-- CFZ Lemma 4.4(`k`): there exists `r ≥ 1` such that generically over `ℂ`,
`dim D_J(E, F) ≤ r * ∑ i ∈ J, ε_i` for every nonempty `J ⊆ V`. -/
lemma generic_depSpace_bound {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hM : MinimalCounterexample A B) (hk : 0 < k) :
    ∃ r : ℕ, 0 < r ∧
      IsGenericProp A B r fun E F =>
        ∀ J : Finset V, J.Nonempty →
          Module.finrank ℂ (depSpace (A := A) (B := B) E F J) ≤ r * ∑ i ∈ J, epsNat A B i := by
  classical
  obtain ⟨r, hr, hzmod⟩ := exists_zmod2_depSpace_le hM hk
  refine ⟨r, hr, ?_⟩
  -- For each nonempty `J`, lift a nonvanishing `q × q` minor from `ZMod 2` to `ℤ` to `ℂ`.
  have hperJ : ∀ J : Finset V, J.Nonempty →
      IsGenericProp A B r fun E F =>
        Module.finrank ℂ (depSpace (A := A) (B := B) E F J) ≤ r * ∑ i ∈ J, epsNat A B i := by
    intro J hJ
    obtain ⟨val₀, hval₀⟩ := hzmod J hJ
    let η := Fintype.card (Σ s : Slot V k, Fin r × restSlot A B J s)
    let epsJ := ∑ i ∈ J, epsNat A B i
    by_cases hq0 : η ≤ r * epsJ
    · refine ⟨1, one_ne_zero, fun val _ => ?_⟩
      dsimp only
      rw [← finrank_ker_thetaMat_eq_depSpace]
      have hrn := LinearMap.finrank_range_add_finrank_ker (thetaMat ℂ A B r J val).mulVecLin
      rw [Module.finrank_pi] at hrn
      dsimp only [η, epsJ] at hq0
      omega
    · let q := η - r * epsJ
      have hrk_zmod : q ≤ Module.finrank (ZMod 2) (LinearMap.range (thetaMat (ZMod 2) A B r J val₀).mulVecLin) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (thetaMat (ZMod 2) A B r J val₀).mulVecLin
        rw [Module.finrank_pi, finrank_ker_thetaMat_eq_depSpace] at hrn
        dsimp only [η, q, epsJ] at *
        omega
      obtain ⟨ρ, γ, hdet_zmod⟩ := exists_submatrix_det_ne_zero_of_finrank_range_ge _ hrk_zmod
      let pZ : MvPolynomial (FreeIdx A B r) ℤ :=
        ((thetaMat (MvPolynomial (FreeIdx A B r) ℤ) A B r J MvPolynomial.X).submatrix ρ γ).det
      let pC : MvPolynomial (FreeIdx A B r) ℂ := MvPolynomial.map (Int.castRingHom ℂ) pZ
      have hpZ_ne : pZ ≠ 0 := by
        intro h0
        let ev2 := MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) val₀
        have hev := congrArg ev2 h0
        rw [map_zero] at hev
        have hdet_ev : ev2 pZ = ((thetaMat (ZMod 2) A B r J val₀).submatrix ρ γ).det := by
          dsimp only [pZ]
          rw [map_det']
          congr 1
          ext a b
          have hmap := congrFun (congrFun (thetaMat_map ev2 A B r J MvPolynomial.X) (ρ a)) (γ b)
          simpa [ev2, Matrix.submatrix, Function.comp_def] using hmap
        rw [hdet_ev] at hev
        exact hdet_zmod hev
      have hpC_ne : pC ≠ 0 := by
        intro h0
        exact hpZ_ne (MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa [pC] using h0))
      refine ⟨pC, hpC_ne, fun val hval => ?_⟩
      dsimp only
      have hdetC : ((thetaMat ℂ A B r J val).submatrix ρ γ).det ≠ 0 := by
        let evC := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) val
        have hdet_ev : MvPolynomial.eval val pC =
            ((thetaMat ℂ A B r J val).submatrix ρ γ).det := by
          have hev_eq : MvPolynomial.eval val pC = evC pZ := by
            simp [pC, evC, MvPolynomial.eval_map]
          rw [hev_eq]
          dsimp only [pZ]
          rw [map_det']
          congr 1
          ext a b
          have hmap := congrFun (congrFun (thetaMat_map evC A B r J MvPolynomial.X) (ρ a)) (γ b)
          simpa [evC, Matrix.submatrix, Function.comp_def] using hmap
        rwa [← hdet_ev]
      have hrkC := finrank_range_ge_of_submatrix_det_ne_zero _ ρ γ hdetC
      have hrn := LinearMap.finrank_range_add_finrank_ker (thetaMat ℂ A B r J val).mulVecLin
      rw [Module.finrank_pi, finrank_ker_thetaMat_eq_depSpace] at hrn
      dsimp only [η, q, epsJ] at hq0 hrkC
      omega
  -- Multiply the finitely many polynomials `p_J` across all nonempty `J : Finset V`.
  choose pJ hpJ_ne hpJ_ok using fun J : {J : Finset V // J.Nonempty} => hperJ J.1 J.2
  refine ⟨∏ J : {J : Finset V // J.Nonempty}, pJ J,
    prod_ne_zero_of_ne_zero fun J _ => hpJ_ne J, fun val hval J hJ => ?_⟩
  rw [map_prod] at hval
  exact hpJ_ok ⟨J, hJ⟩ val ((Finset.prod_ne_zero_iff.mp hval) ⟨J, hJ⟩ (Finset.mem_univ _))

end Lemma43And44

/-! ### Section 4.4: Corollary 4.5(`k`), Lemma 4.8(`k`), and Generic Maximal Rank `(E4)` -/

section Lemma48AndE4

variable {V : Type*} [Fintype V] [DecidableEq V] {k r : ℕ}

/-- CFZ Lemma 4.8(`k`): given `(E, F)` satisfying Lemma 4.1 and Corollary 4.5, construct a
normalised solution `(P, Q)` in three stages via Rado's theorem (`Rado.lean`). -/
theorem exists_normalisedSol {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hM : MinimalCounterexample A B)
    {E F : Matrix (Idx V k r) (Idx V k r) ℂ}
    (hE : E ∈ matSub ℂ (SuppAE A)) (hF : F ∈ matSub ℂ (SuppB B))
    (hE_inv : IsUnit E.det) (hdiag_inv : ∀ i t, IsUnit (diagBlockE E i t).det)
    (hPhi_surj : Function.Surjective (phiMap hM.compat E F hE hF))
    (hCor45 : ∀ J : Finset V, J.Nonempty →
      r * k * J.card ≤ Module.finrank ℂ (↥(⨆ i ∈ J, Lspace (A := A) (B := B) E F i))) :
    ∃ P Q : Matrix (Idx V k r) (Idx V k r) ℂ, NormalisedSol (A := A) (B := B) E F P Q := by
  classical
  -- Stage 1: build `(P', Q')` with `P'` invertible via Rado's theorem.
  let bas (i : V) := Module.finBasis ℂ (Lspace (A := A) (B := B) E F i)
  let Λ : Idx V k r → Finset (Slot V k × Fin r → ℂ) := fun α =>
    Finset.univ.image (fun t => (bas α.1 t).1)
  have hRado : RadoCond (K := ℂ) Λ := by
    intro T
    by_cases hT : T.Nonempty
    · let J : Finset V := T.image Prod.fst
      have hJ : J.Nonempty := hT.image Prod.fst
      have hT_le : T.card ≤ r * k * J.card := by
        have hsub : T ⊆ J ×ˢ ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin r))) := by
          intro α hα
          exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hα,
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
        calc T.card ≤ (J ×ˢ ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin r)))).card :=
              Finset.card_le_card hsub
          _ = J.card * (k * r) := by simp [Finset.card_product]
          _ = r * k * J.card := by ring
      have hsup_le : (⨆ i ∈ J, Lspace (A := A) (B := B) E F i) ≤
          Submodule.span ℂ ((T.biUnion Λ : Finset (Slot V k × Fin r → ℂ)) : Set _) := by
        refine iSup₂_le fun i hi => ?_
        rcases Finset.mem_image.mp hi with ⟨α, hαT, rfl⟩
        intro v hv
        have hv_eq : (⟨v, hv⟩ : Lspace (A := A) (B := B) E F α.1) =
            ∑ t, (bas α.1).repr ⟨v, hv⟩ t • bas α.1 t := ((bas α.1).sum_repr ⟨v, hv⟩).symm
        have hv_val : v = ∑ t, (bas α.1).repr ⟨v, hv⟩ t • (bas α.1 t).1 := by
          have h1 : (⟨v, hv⟩ : Lspace (A := A) (B := B) E F α.1).1 =
              (∑ t, (bas α.1).repr ⟨v, hv⟩ t • bas α.1 t).1 := congrArg Subtype.val hv_eq
          rw [AddSubmonoidClass.coe_finsetSum] at h1
          simpa only [SetLike.val_smul] using h1
        rw [hv_val]
        refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨α, hαT, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩)
      exact hT_le.trans ((hCor45 J hJ).trans (Submodule.finrank_mono hsup_le))
    · rw [Finset.not_nonempty_iff_eq_empty] at hT; simp [hT]
  obtain ⟨ℓ, hℓ_mem, hℓ_ind⟩ := rado_exists_linearIndependent (K := ℂ) Λ hRado
  have hℓ_L : ∀ α : Idx V k r, ℓ α ∈ Lspace (A := A) (B := B) E F α.1 := fun α => by
    rcases Finset.mem_image.mp (hℓ_mem α) with ⟨t, _, ht⟩
    rw [← ht]; exact (bas α.1 t).2
  let P' : Matrix (Idx V k r) (Idx V k r) ℂ := fun α β => ℓ α (Sum.inl (β.2.1, β.1), β.2.2)
  let Q' : Matrix (Idx V k r) (Idx V k r) ℂ := fun α β => ℓ α (Sum.inr (β.2.1, β.1), β.2.2)
  have hP'_supp : P' ∈ matSub ℂ (SuppAP A) := fun α β hnot =>
    (hℓ_L α).1 (Sum.inl (β.2.1, β.1)) β.2.2 (fun h => hnot (mem_slotsAt.mp h))
  have hQ'_supp : Q' ∈ matSub ℂ (SuppB B) := fun α β hnot =>
    (hℓ_L α).1 (Sum.inr (β.2.1, β.1)) β.2.2 (fun h => hnot (mem_slotsAt.mp h))
  have hP'Q'_comm : P' * F = Q' * E := by
    rw [← sub_eq_zero]
    ext α ⟨y, t, v⟩
    have hpr : pairRow P' Q' α = ℓ α := by ext ⟨⟨a, j⟩ | ⟨t', j⟩, u⟩ <;> rfl
    have h1 := congrFun (pairRow_vecMul_Gmat P' Q' E F α) ((t, y), v)
    rw [hpr, (hℓ_L α).2] at h1
    exact h1.symm
  have hP'_inv : IsUnit P'.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    have hdetT : P'ᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨c, hc0, hcmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    have hcP : c ᵥ* P' = 0 := by
      ext β; simpa [Matrix.mulVec, vecMul, dotProduct, mul_comm] using congrFun hcmul β
    have hcQE : (c ᵥ* Q') ᵥ* E = 0 := by
      rw [Matrix.vecMul_vecMul, ← hP'Q'_comm, ← Matrix.vecMul_vecMul, hcP, zero_vecMul]
    have hcQ : c ᵥ* Q' = 0 := by
      have h1 := congrArg (· ᵥ* E⁻¹) hcQE
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hE_inv, Matrix.vecMul_one, zero_vecMul] at h1
      exact h1
    have hlin0 : ∑ α : Idx V k r, c α • ℓ α = 0 := by
      ext ⟨⟨a, j⟩ | ⟨t, j⟩, u⟩
      · have h := congrFun hcP (j, a, u)
        simpa [vecMul, dotProduct, P'] using h
      · have h := congrFun hcQ (j, t, u)
        simpa [vecMul, dotProduct, Q'] using h
    exact hc0 (funext (Fintype.linearIndependent_iff.mp hℓ_ind c hlin0))
  -- Stage 2: build `(P'', Q'')` with `diagBlockP P'' i = 1`.
  let Q₀ : Matrix (Idx V k r) (Idx V k r) ℂ := fun α β =>
    if α.1 = β.1 then
      ∑ w : Fin r, F α (α.1, β.2.1, w) * (diagBlockE E α.1 β.2.1)⁻¹ w β.2.2
    else 0
  have hQ₀_supp : Q₀ ∈ matSub ℂ (SuppB B) := by
    intro α β hnot
    dsimp only [Q₀]
    split_ifs with hij
    · change ¬ B β.2.1 α.1 β.1 at hnot
      exact (hnot (hij ▸ hM.compat.reflB β.2.1 α.1)).elim
    · rfl
  let Z₀ : Matrix (Idx V k r) (Idx V k r) ℂ := F - Q₀ * E
  have hZ₀_supp : Z₀ ∈ matSub ℂ (SuppZ A B) := by
    intro α β hnot
    dsimp only [Z₀, Matrix.sub_apply]
    by_cases hij : α.1 = β.1
    · -- Diagonal block `(i, i)`: `(Q₀ * E) α β = F α β`!
      have hQE_diag : (Q₀ * E) α β = F α β := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single α.1]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single β.2.1]
          · simp only [Q₀, ite_true]
            calc ∑ u : Fin r,
                    (∑ w : Fin r, F α (α.1, β.2.1, w) * (diagBlockE E α.1 β.2.1)⁻¹ w u) *
                      E (α.1, β.2.1, u) β
                = ∑ w : Fin r, F α (α.1, β.2.1, w) *
                    ∑ u : Fin r, (diagBlockE E α.1 β.2.1)⁻¹ w u * diagBlockE E α.1 β.2.1 u β.2.2 := by
                  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
                  rcases β with ⟨j, t, v⟩; dsimp only at hij ⊢; subst hij; rfl
              _ = ∑ w : Fin r, F α (α.1, β.2.1, w) * (1 : Matrix (Fin r) (Fin r) ℂ) w β.2.2 := by
                  refine Finset.sum_congr rfl fun w _ => ?_
                  have hmul := congrFun (congrFun (Matrix.nonsing_inv_mul _ (hdiag_inv α.1 β.2.1)) w) β.2.2
                  simpa [Matrix.mul_apply] using congrArg (F α (α.1, β.2.1, w) * ·) hmul
              _ = F α β := by
                  rcases β with ⟨j, t, v⟩; dsimp only at hij ⊢; subst hij
                  simp [Matrix.one_apply]
          · intro t' _ ht'
            refine Finset.sum_eq_zero fun u _ => ?_
            have hE0 : E (α.1, t', u) β = 0 := hE _ _ (fun h => ht' h.1)
            rw [hE0, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro j _ hja
          refine Finset.sum_eq_zero fun p _ => ?_
          simp [Q₀, Ne.symm hja]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hQE_diag, sub_self]
    · -- Off-diagonal `(i, j)` with `¬ OffDiag (CRel A (B t)) i j`, hence `¬ B t i j` and `¬ A i j`.
      have hnotC : ¬ CRel A (B β.2.1) α.1 β.1 := fun hC => hnot ⟨hC, hij⟩
      have hF0 : F α β = 0 := hF α β (fun hB => hnotC ((hM.compat.compatible β.2.1).right_sub_cRel hB))
      have hQE0 : (Q₀ * E) α β = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun γ _ => ?_
        by_cases h1 : α.1 = γ.1
        · have hE0 : E γ β = 0 := hE γ β fun hAE =>
            hnotC ((hM.compat.compatible β.2.1).left_sub_cRel (h1 ▸ hAE.2))
          rw [hE0, mul_zero]
        · simp [Q₀, h1]
      rw [hF0, hQE0, sub_zero]
  obtain ⟨⟨⟨X, Y⟩, hX_supp, hY_supp⟩, hXY_eq⟩ := hPhi_surj ⟨-Z₀, Submodule.neg_mem _ hZ₀_supp⟩
  have hXY_mat : X * F - Y * E = -Z₀ := congrArg Subtype.val hXY_eq
  let P'' : Matrix (Idx V k r) (Idx V k r) ℂ := 1 + X
  let Q'' : Matrix (Idx V k r) (Idx V k r) ℂ := Q₀ + Y
  have hP''_supp : P'' ∈ matSub ℂ (SuppAP A) := by
    refine Submodule.add_mem _ (fun α β hnot => ?_) (fun α β hnot => hX_supp α β (fun h => hnot h.1))
    by_cases hEq : α = β
    · subst hEq; exact (hnot (hM.compat.reflA α.1)).elim
    · simp [hEq]
  have hQ''_supp : Q'' ∈ matSub ℂ (SuppB B) :=
    Submodule.add_mem _ hQ₀_supp (fun α β hnot => hY_supp α β (fun h => hnot h.1))
  have hP''Q''_comm : P'' * F = Q'' * E := by
    have h1 : P'' * F - Q'' * E = Z₀ + (X * F - Y * E) := by
      dsimp only [P'', Q'', Z₀]; noncomm_ring
    rw [hXY_mat, add_neg_cancel] at h1
    exact sub_eq_zero.mp h1
  have hP''_diag : ∀ i : V, diagBlockP P'' i = 1 := fun i => by
    ext ⟨a₁, u₁⟩ ⟨a₂, u₂⟩
    simp only [diagBlockP, P'', Matrix.add_apply, Matrix.one_apply]
    have hX0 : X (i, a₁, u₁) (i, a₂, u₂) = 0 := hX_supp _ _ (fun h => h.2 rfl)
    rw [hX0, add_zero]
    by_cases hEq : (a₁, u₁) = (a₂, u₂)
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; simp
    · have hne : (i, a₁, u₁) ≠ (i, a₂, u₂) := fun h => hEq (Prod.mk.inj h).2
      simp only [hne, hEq, ite_false]
  -- Stage 3: combine `(P', Q')` and `(P'', Q'')` along `t ∈ ℂ`, then normalise diagonal blocks by `Ψ`.
  let Pt_poly : Matrix (Idx V k r) (Idx V k r) (Polynomial ℂ) :=
    ((1 : Polynomial ℂ) - Polynomial.X) • P'.map Polynomial.C +
      (Polynomial.X : Polynomial ℂ) • P''.map Polynomial.C
  have hPt_eval : ∀ t : ℂ, Pt_poly.map (Polynomial.evalRingHom t) = (1 - t) • P' + t • P'' := by
    intro t
    ext α β
    simp [Pt_poly]; ring
  let q_poly : Polynomial ℂ := Pt_poly.det * ∏ i : V, (diagBlockP Pt_poly i).det
  have hq_ne : q_poly ≠ 0 := by
    refine mul_ne_zero ?_ (prod_ne_zero_of_ne_zero fun i _ => ?_)
    · intro h0
      have hev := congrArg (Polynomial.evalRingHom (0 : ℂ)) h0
      rw [map_zero, map_det', hPt_eval 0] at hev
      simp only [sub_zero, one_smul, zero_smul, add_zero] at hev
      exact hP'_inv.ne_zero hev
    · intro h0
      have hev := congrArg (Polynomial.evalRingHom (1 : ℂ)) h0
      rw [map_zero, map_det'] at hev
      have hdiag1 : (diagBlockP Pt_poly i).map (Polynomial.evalRingHom 1) = 1 := by
        ext ⟨a₁, u₁⟩ ⟨a₂, u₂⟩
        change (Pt_poly.map (Polynomial.evalRingHom 1)) (i, a₁, u₁) (i, a₂, u₂) = _
        rw [hPt_eval 1]
        simp only [sub_self, zero_smul, one_smul, zero_add]
        exact congrFun (congrFun (hP''_diag i) (a₁, u₁)) (a₂, u₂)
      rw [hdiag1, Matrix.det_one] at hev
      exact one_ne_zero hev
  obtain ⟨t, ht⟩ := polynomial_exists_eval_ne_zero q_poly hq_ne
  let Pt : Matrix (Idx V k r) (Idx V k r) ℂ := (1 - t) • P' + t • P''
  let Qt : Matrix (Idx V k r) (Idx V k r) ℂ := (1 - t) • Q' + t • Q''
  have hPt_inv : IsUnit Pt.det := by
    rw [isUnit_iff_ne_zero]
    have h1 : (Polynomial.evalRingHom t) Pt_poly.det ≠ 0 := by
      have hprod := ht
      change (Polynomial.evalRingHom t) q_poly ≠ 0 at hprod
      rw [map_mul] at hprod
      exact left_ne_zero_of_mul hprod
    rwa [map_det', hPt_eval t] at h1
  have hPt_diag_inv : ∀ i : V, IsUnit (diagBlockP Pt i).det := fun i => by
    rw [isUnit_iff_ne_zero]
    have hprod : (Polynomial.evalRingHom t) q_poly ≠ 0 := ht
    rw [map_mul] at hprod
    have h2 := right_ne_zero_of_mul hprod
    rw [map_prod] at h2
    have h2i := (Finset.prod_ne_zero_iff.mp h2) i (Finset.mem_univ i)
    rw [map_det'] at h2i
    have hbd : (diagBlockP Pt_poly i).map (Polynomial.evalRingHom t) = diagBlockP Pt i := by
      ext ⟨a₁, u₁⟩ ⟨a₂, u₂⟩
      change (Pt_poly.map (Polynomial.evalRingHom t)) (i, a₁, u₁) (i, a₂, u₂) = _
      rw [hPt_eval t]; rfl
    rwa [hbd] at h2i
  -- Block-diagonal normalizer `Ψ` with `Ψ_{ii} = (diagBlockP Pt i)⁻¹`.
  let Ψ : Matrix (Idx V k r) (Idx V k r) ℂ := fun α β =>
    if α.1 = β.1 then (diagBlockP Pt α.1)⁻¹ α.2 β.2 else 0
  let Ψ_inv : Matrix (Idx V k r) (Idx V k r) ℂ := fun α β =>
    if α.1 = β.1 then (diagBlockP Pt α.1) α.2 β.2 else 0
  have hΨ_mul : Ψ * Ψ_inv = 1 := by
    ext ⟨i, a, u⟩ ⟨j, b, v⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp only [Ψ, Ψ_inv, ite_true]
        have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul _ (hPt_diag_inv i)) (a, u)) (b, v)
        simpa [Matrix.mul_apply, Matrix.one_apply] using h1
      · intro l _ hli
        exact Finset.sum_eq_zero fun _ _ => by simp [Ψ, Ne.symm hli]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · rw [Matrix.one_apply_ne (fun h => hij (Prod.mk.inj h).1)]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases hil : i = l
      · subst hil; simp [Ψ_inv, hij]
      · simp [Ψ, hil]
  have hΨ_inv : IsUnit Ψ.det := by
    have hdet := congrArg Matrix.det hΨ_mul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  let P := Ψ * Pt
  let Q := Ψ * Qt
  have hPt_supp : Pt ∈ matSub ℂ (SuppAP A) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hP'_supp) (Submodule.smul_mem _ _ hP''_supp)
  have hQt_supp : Qt ∈ matSub ℂ (SuppB B) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hQ'_supp) (Submodule.smul_mem _ _ hQ''_supp)
  have hΨ_left_pres : ∀ {S : Idx V k r → Idx V k r → Prop} {M : Matrix (Idx V k r) (Idx V k r) ℂ},
      (∀ i a₁ u₁ a₂ u₂ β, S (i, a₁, u₁) β → S (i, a₂, u₂) β) →
      M ∈ matSub ℂ S → Ψ * M ∈ matSub ℂ S := by
    intro S M hS hM_mem α β hnot
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun γ _ => ?_
    by_cases h1 : α.1 = γ.1
    · have hM0 : M γ β = 0 := hM_mem γ β fun hγ =>
        hnot (hS γ.1 γ.2.1 γ.2.2 α.2.1 α.2.2 β (by rcases γ with ⟨_, _, _⟩; exact hγ) |> fun h => by
          rcases α with ⟨i, a, u⟩; dsimp only at h1 ⊢; subst h1; exact h)
      rw [hM0, mul_zero]
    · simp [Ψ, h1]
  refine ⟨P, Q,
    hΨ_left_pres (fun _ _ _ _ _ _ h => h) hPt_supp,
    hΨ_left_pres (fun _ _ _ _ _ _ h => h) hQt_supp, ?_, ?_, ?_⟩
  · -- `P * F = Q * E`
    have hcomm_t : Pt * F = Qt * E := by
      dsimp only [Pt, Qt]
      rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        hP'Q'_comm, hP''Q''_comm]
    dsimp only [P, Q]
    rw [Matrix.mul_assoc, hcomm_t, ← Matrix.mul_assoc]
  · -- `IsUnit P.det`
    dsimp only [P]; rw [Matrix.det_mul]; exact hΨ_inv.mul hPt_inv
  · -- `diagBlockP P i = 1`
    intro i
    ext ⟨a₁, u₁⟩ ⟨a₂, u₂⟩
    simp only [diagBlockP, P, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp only [Ψ, ite_true]
      have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul _ (hPt_diag_inv i)) (a₁, u₁)) (a₂, u₂)
      simpa [Matrix.mul_apply, diagBlockP, Fintype.sum_prod_type] using h1
    · intro l _ hli
      exact Finset.sum_eq_zero fun _ _ => by simp [Ψ, Ne.symm hli]
    · intro h; exact (h (Finset.mem_univ i)).elim

/-- Property `(E4)` generically: for any subspace `Rsub`, generically `(E, F)` attains the
maximum possible rank `ρ` of `omegaForm E F Rsub` over all supported `(E', F') ∈ SuppAE A × SuppB B`. -/
lemma generic_max_omegaRank {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (Rsub : Submodule ℂ (Matrix (Idx V k r) (Idx V k r) ℂ)) :
    ∃ ρ : ℕ,
      (∀ E F : Matrix (Idx V k r) (Idx V k r) ℂ,
        E ∈ matSub ℂ (SuppAE A) → F ∈ matSub ℂ (SuppB B) →
        Module.finrank ℂ (LinearMap.range (omegaForm E F Rsub)) ≤ ρ) ∧
      IsGenericProp A B r fun E F =>
        Module.finrank ℂ (LinearMap.range (omegaForm E F Rsub)) = ρ := by
  classical
  let d := Module.finrank ℂ Rsub
  have hle_d : ∀ E F : Matrix (Idx V k r) (Idx V k r) ℂ,
      Module.finrank ℂ (LinearMap.range (omegaForm E F Rsub)) ≤ d := fun E F => by
    have hrn := LinearMap.finrank_range_add_finrank_ker (omegaForm E F Rsub)
    omega
  -- Find maximum attainable rank `ρ ≤ d` by `Nat.find` on `d - ρ`.
  let Attain (m : ℕ) : Prop :=
    ∃ E F : Matrix (Idx V k r) (Idx V k r) ℂ,
      E ∈ matSub ℂ (SuppAE A) ∧ F ∈ matSub ℂ (SuppB B) ∧
      Module.finrank ℂ (LinearMap.range (omegaForm E F Rsub)) = m
  have hex_gap : ∃ g : ℕ, Attain (d - g) := ⟨d, 0, 0, Submodule.zero_mem _, Submodule.zero_mem _, by
    have h0 : omegaForm (0 : Matrix (Idx V k r) (Idx V k r) ℂ) 0 Rsub = 0 := by
      refine LinearMap.ext fun R₁ => LinearMap.ext fun R₂ => ?_
      simp [omegaForm]
    rw [h0, LinearMap.range_zero, finrank_bot, Nat.sub_self]⟩
  let g₀ := Nat.find hex_gap
  let ρ := d - g₀
  obtain ⟨E₀, F₀, hE₀, hF₀, hρ₀⟩ := Nat.find_spec hex_gap
  have hmax : ∀ E F, E ∈ matSub ℂ (SuppAE A) → F ∈ matSub ℂ (SuppB B) →
      Module.finrank ℂ (LinearMap.range (omegaForm E F Rsub)) ≤ ρ := by
    intro E F hE hF
    by_contra hgt
    push Not at hgt
    let m := Module.finrank ℂ (LinearMap.range (omegaForm E F Rsub))
    have hm_le : m ≤ d := hle_d E F
    have hlt_g : d - m < g₀ := by omega
    have hAtt : Attain (d - (d - m)) := by
      rw [Nat.sub_sub_self hm_le]; exact ⟨E, F, hE, hF, rfl⟩
    exact Nat.find_min hex_gap hlt_g hAtt
  refine ⟨ρ, hmax, ?_⟩
  -- Fix a basis `b : Fin d → Rsub` and form the `d × d` Gram matrix `Gram(E, F)`.
  let b := Module.finBasis ℂ Rsub
  let Gram (E F : Matrix (Idx V k r) (Idx V k r) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
    fun a c => (omegaForm E F Rsub (b c)) (b a)
  have hGram_rk : ∀ E F : Matrix (Idx V k r) (Idx V k r) ℂ,
      Module.finrank ℂ (LinearMap.range (Gram E F).mulVecLin) =
      Module.finrank ℂ (LinearMap.range (omegaForm E F Rsub)) := by
    intro E F
    -- `Gram E F` is the matrix of `omegaForm E F Rsub` from basis `b` to dual basis `b.dualBasis`.
    let eDom : (Fin d → ℂ) ≃ₗ[ℂ] Rsub := b.equivFun.symm
    let eCod : Module.Dual ℂ Rsub ≃ₗ[ℂ] (Fin d → ℂ) :=
      { toFun := fun φ a => φ (b a)
        invFun := fun y => b.constr ℂ y
        left_inv := fun φ => b.ext fun a => by simp
        right_inv := fun y => by ext a; simp
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hfac : (Gram E F).mulVecLin = eCod.toLinearMap.comp ((omegaForm E F Rsub).comp eDom.toLinearMap) := by
      refine LinearMap.ext fun x => funext fun a => ?_
      change ∑ c : Fin d, (omegaForm E F Rsub (b c)) (b a) * x c =
        (omegaForm E F Rsub (b.equivFun.symm x)) (b a)
      have hrepr : b.equivFun.symm x = ∑ c : Fin d, x c • b c := by
        rw [← b.sum_repr (b.equivFun.symm x)]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← b.equivFun_apply, b.equivFun.apply_symm_apply]
      rw [hrepr, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [mul_comm]
    rw [hfac, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    exact (eCod.submoduleMap (LinearMap.range (omegaForm E F Rsub))).finrank_eq.symm
  have hρ_gram : ρ ≤ Module.finrank ℂ (LinearMap.range (Gram E₀ F₀).mulVecLin) := by
    rw [hGram_rk, hρ₀]
  obtain ⟨row, col, hdet₀⟩ := exists_submatrix_det_ne_zero_of_finrank_range_ge (Gram E₀ F₀) hρ_gram
  -- Polynomial Gram matrix `Gram_poly` over `MvPolynomial (FreeIdx A B r) ℂ`.
  let E_poly : Matrix (Idx V k r) (Idx V k r) (MvPolynomial (FreeIdx A B r) ℂ) :=
    E_of_val (A := A) (B := B) MvPolynomial.X
  let F_poly : Matrix (Idx V k r) (Idx V k r) (MvPolynomial (FreeIdx A B r) ℂ) :=
    F_of_val (A := A) (B := B) MvPolynomial.X
  let Gram_poly : Matrix (Fin d) (Fin d) (MvPolynomial (FreeIdx A B r) ℂ) := fun a c =>
    (((b c).1.map MvPolynomial.C) * E_poly * ((b a).1.map MvPolynomial.C) * F_poly -
     ((b c).1.map MvPolynomial.C) * F_poly * ((b a).1.map MvPolynomial.C) * E_poly).trace
  have hGram_map : ∀ val : FreeIdx A B r → ℂ,
      Gram_poly.map (MvPolynomial.eval val) =
      Gram (E_of_val (A := A) (B := B) val) (F_of_val (A := A) (B := B) val) := by
    intro val
    have hE_ev : E_poly.map (MvPolynomial.eval val) = E_of_val (A := A) (B := B) val := by
      ext α β; dsimp only [E_poly, Matrix.map_apply, E_of_val]; split_ifs <;> simp
    have hF_ev : F_poly.map (MvPolynomial.eval val) = F_of_val (A := A) (B := B) val := by
      ext α β; dsimp only [F_poly, Matrix.map_apply, F_of_val]; split_ifs <;> simp
    have hC_ev : ∀ M : Matrix (Idx V k r) (Idx V k r) ℂ,
        (M.map MvPolynomial.C).map (MvPolynomial.eval val) = M := fun M => by
      ext α β; simp
    have hmap_mul : ∀ M N : Matrix (Idx V k r) (Idx V k r) (MvPolynomial (FreeIdx A B r) ℂ),
        (M * N).map (MvPolynomial.eval val) =
          M.map (MvPolynomial.eval val) * N.map (MvPolynomial.eval val) := fun M N => by
      have h := map_mul (MvPolynomial.eval val).mapMatrix M N
      simp only [RingHom.mapMatrix_apply] at h
      exact h
    have hmap_sub : ∀ M N : Matrix (Idx V k r) (Idx V k r) (MvPolynomial (FreeIdx A B r) ℂ),
        (M - N).map (MvPolynomial.eval val) =
          M.map (MvPolynomial.eval val) - N.map (MvPolynomial.eval val) := fun M N => by
      have h := map_sub (MvPolynomial.eval val).mapMatrix M N
      simp only [RingHom.mapMatrix_apply] at h
      exact h
    ext a c
    change (MvPolynomial.eval val) (Gram_poly a c) = _
    dsimp only [Gram_poly, Gram, omegaForm]
    rw [map_trace']
    simp only [hmap_sub, hmap_mul, hC_ev, hE_ev, hF_ev]
    rfl
  let p : MvPolynomial (FreeIdx A B r) ℂ := (Gram_poly.submatrix row col).det
  have hp_ne : p ≠ 0 := by
    intro h0
    let val₀ := val_of_EF (A := A) (B := B) E₀ F₀
    have hev := congrArg (MvPolynomial.eval val₀) h0
    rw [map_zero] at hev
    dsimp only [p] at hev
    rw [map_det'] at hev
    have hsub : (Gram_poly.submatrix row col).map (MvPolynomial.eval val₀) =
        (Gram E₀ F₀).submatrix row col := by
      ext i j
      have h1 := congrFun (congrFun (hGram_map val₀) (row i)) (col j)
      rw [E_of_val_of_EF hE₀, F_of_val_of_EF hF₀] at h1
      exact h1
    rw [hsub] at hev
    exact hdet₀ hev
  refine ⟨p, hp_ne, fun val hval => ?_⟩
  have hdet_val : ((Gram (E_of_val val) (F_of_val val)).submatrix row col).det ≠ 0 := by
    have hsub : (Gram_poly.submatrix row col).map (MvPolynomial.eval val) =
        (Gram (E_of_val val) (F_of_val val)).submatrix row col := by
      ext i j; exact congrFun (congrFun (hGram_map val) (row i)) (col j)
    rw [← hsub, ← map_det']
    exact hval
  have hge := finrank_range_ge_of_submatrix_det_ne_zero _ row col hdet_val
  rw [hGram_rk] at hge
  exact le_antisymm (hmax _ _ (E_of_val_mem val) (F_of_val_mem val)) hge

/-- Combined CFZ Section 4 existence theorem (general `k ≥ 1`): for any `MinimalCounterexample A B`
with `k ≥ 1`, there exist a block size `r ≥ 1` and a supported pair `(E, F)` over `ℂ` satisfying
all four CFZ properties `(E1)–(E4)`! -/
theorem exists_generic_EF {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hM : MinimalCounterexample A B) (hk : 0 < k) :
    ∃ (r : ℕ) (_ : 0 < r) (E F : Matrix (Idx V k r) (Idx V k r) ℂ)
      (hE : E ∈ matSub ℂ (SuppAE A)) (hF : F ∈ matSub ℂ (SuppB B)),
      IsUnit E.det ∧
      (∀ i t, IsUnit (diagBlockE E i t).det) ∧
      Function.Surjective (phiMap hM.compat E F hE hF) ∧
      (∃ P Q, NormalisedSol (A := A) (B := B) E F P Q) ∧
      (let Rsub : Submodule ℂ (Matrix (Idx V k r) (Idx V k r) ℂ) :=
        { carrier := {R | ∀ Z ∈ matSub ℂ (SuppZ (r := r) A B), (R * Z).trace = 0}
          add_mem' := fun ha hb Z hZ => by rw [add_mul, Matrix.trace_add, ha Z hZ, hb Z hZ, add_zero]
          zero_mem' := fun _ _ => by simp
          smul_mem' := fun c R hR Z hZ => by rw [smul_mul_assoc, Matrix.trace_smul, hR Z hZ, smul_zero] }
       ∀ E' F' : Matrix (Idx V k r) (Idx V k r) ℂ,
         E' ∈ matSub ℂ (SuppAE A) → F' ∈ matSub ℂ (SuppB B) →
         Module.finrank ℂ (LinearMap.range (omegaForm E' F' Rsub)) ≤
         Module.finrank ℂ (LinearMap.range (omegaForm E F Rsub))) := by
  classical
  obtain ⟨r, hr, hDep⟩ := generic_depSpace_bound hM hk
  let Rsub : Submodule ℂ (Matrix (Idx V k r) (Idx V k r) ℂ) :=
    { carrier := {R | ∀ Z ∈ matSub ℂ (SuppZ (r := r) A B), (R * Z).trace = 0}
      add_mem' := fun ha hb Z hZ => by rw [add_mul, Matrix.trace_add, ha Z hZ, hb Z hZ, add_zero]
      zero_mem' := fun _ _ => by simp
      smul_mem' := fun c R hR Z hZ => by rw [smul_mul_assoc, Matrix.trace_smul, hR Z hZ, smul_zero] }
  obtain ⟨ρ, hρ_max, hρ_gen⟩ := generic_max_omegaRank (A := A) (B := B) (r := r) Rsub
  have hall := ((generic_E_inv (r := r) hM.compat).and (generic_offDiag_surj (r := r) hM hk)).and
    (hDep.and hρ_gen)
  obtain ⟨E, F, hE, hF, ⟨⟨hE_inv, hdiag_inv⟩, hoff⟩, ⟨hdep_le, hρ_eq⟩⟩ := hall.exists
  obtain ⟨hPhi_surj, hLdim⟩ := phiMap_surj_and_dim_Lspace hM hk hE hF hdiag_inv hoff
  have hCor45 : ∀ J : Finset V, J.Nonempty →
      r * k * J.card ≤ Module.finrank ℂ (↥(⨆ i ∈ J, Lspace (A := A) (B := B) E F i)) := by
    intro J hJ
    have h43 := finrank_iSup_Lspace_add_depSpace (A := A) (B := B) E F J
    have hsumL : ∑ i ∈ J, Module.finrank ℂ (Lspace (A := A) (B := B) E F i) =
        r * k * J.card + r * ∑ i ∈ J, epsNat A B i := by
      calc ∑ i ∈ J, Module.finrank ℂ (Lspace (A := A) (B := B) E F i)
          = ∑ i ∈ J, (r * k + r * epsNat A B i) :=
            Finset.sum_congr rfl fun i _ => by rw [hLdim i, mul_add]
        _ = (∑ _i ∈ J, r * k) + ∑ i ∈ J, r * epsNat A B i := Finset.sum_add_distrib
        _ = r * k * J.card + r * ∑ i ∈ J, epsNat A B i := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm J.card _, Finset.mul_sum]
    have hdepJ := hdep_le J hJ
    omega
  obtain ⟨P, Q, hPQ⟩ := exists_normalisedSol hM hE hF hE_inv hdiag_inv hPhi_surj hCor45
  refine ⟨r, hr, E, F, hE, hF, hE_inv, hdiag_inv, hPhi_surj, ⟨P, Q, hPQ⟩, fun E' F' hE' hF' => ?_⟩
  rw [hρ_eq]
  exact hρ_max E' F' hE' hF'

end Lemma48AndE4

end LeanCH.CFZ
