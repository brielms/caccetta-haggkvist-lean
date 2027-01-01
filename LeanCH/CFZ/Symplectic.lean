import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Abstract Alternating Forms and Matrix Trace Symplectic Geometry (CFZ Sections 5.1–5.2)

We formalize CFZ Lemma 5.1 over an arbitrary field `K` and finite-dimensional `K`-vector space `M`
equipped with a nondegenerate alternating bilinear form `ω : M →ₗ[K] M →ₗ[K] K`.
We then specialize to matrix pairs `Matrix ι ι K × Matrix ι ι K` with
`ω ((X₁, Y₁), (X₂, Y₂)) = trace (X₁ * Y₂ - Y₁ * X₂)` and prove CFZ Lemma 5.2.
-/

namespace LeanCH.CFZ

section AbstractSymplectic

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- A nondegenerate alternating bilinear form on a finite-dimensional `K`-vector space `M`. -/
structure SymplecticForm (K M : Type*) [Field K] [AddCommGroup M] [Module K M] where
  toBil : M →ₗ[K] M →ₗ[K] K
  alt : ∀ x : M, toBil x x = 0
  nondeg : Function.Injective toBil

variable (ω : SymplecticForm K M)

omit [FiniteDimensional K M] in
lemma SymplecticForm.skew (x y : M) : ω.toBil x y = -ω.toBil y x := by
  have h := ω.alt (x + y)
  simp only [map_add, LinearMap.add_apply, ω.alt x, ω.alt y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Symplectic orthogonal complement `W⊥ = {z ∈ M | ∀ w ∈ W, ω(z, w) = 0}`. -/
def SymplecticForm.orth (W : Submodule K M) : Submodule K M where
  carrier := {z | ∀ w ∈ W, ω.toBil z w = 0}
  add_mem' ha hb w hw := by simp [ha w hw, hb w hw]
  zero_mem' w _ := by simp
  smul_mem' c x hx w hw := by simp [hx w hw]

omit [FiniteDimensional K M] in
lemma SymplecticForm.mem_orth_iff (W : Submodule K M) {z : M} :
    z ∈ ω.orth W ↔ ∀ w ∈ W, ω.toBil z w = 0 := Iff.rfl

/-- Restriction map `W →ₗ[K] Dual K W`, `w ↦ (w' ↦ ω(w, w'))`. -/
def SymplecticForm.restrictDual (W : Submodule K M) : W →ₗ[K] Module.Dual K W where
  toFun x := (ω.toBil x.1).comp W.subtype
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp

/-- The symplectic rank `rk(W)` of `ω` restricted to a subspace `W ≤ M`. -/
noncomputable def SymplecticForm.sympRank (W : Submodule K M) : ℕ :=
  Module.finrank K (LinearMap.range (ω.restrictDual W))

/-- Pullback bilinear map `U →ₗ[K] Dual K U` along a linear map `f : U →ₗ[K] M`. -/
def SymplecticForm.pullbackDual {U : Type*} [AddCommGroup U] [Module K U]
    (f : U →ₗ[K] M) : U →ₗ[K] Module.Dual K U where
  toFun u := (ω.toBil (f u)).comp f
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp

/-- CFZ Lemma 5.1(i): `rk(W) + dim(W ∩ W⊥) = dim W`. -/
lemma SymplecticForm.sympRank_add_finrank_inf_orth (W : Submodule K M) :
    ω.sympRank W + Module.finrank K (↥(W ⊓ ω.orth W)) = Module.finrank K W := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (ω.restrictDual W)
  have hker : Module.finrank K (LinearMap.ker (ω.restrictDual W)) =
      Module.finrank K (↥(W ⊓ ω.orth W)) := by
    let e : LinearMap.ker (ω.restrictDual W) ≃ₗ[K] ↥(W ⊓ ω.orth W) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, fun w hw => by
          have hx := x.2
          rw [LinearMap.mem_ker] at hx
          have := LinearMap.congr_fun hx ⟨w, hw⟩
          simpa [SymplecticForm.restrictDual] using this⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, by
          rw [LinearMap.mem_ker]
          ext ⟨w, hw⟩
          exact y.2.2 w hw⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  rw [SymplecticForm.sympRank, ← hker]
  exact hrn

/-- CFZ Lemma 5.1(ii)(a): `dim W⊥ + dim W = dim M`. -/
lemma SymplecticForm.finrank_orth_add_finrank (W : Submodule K M) :
    Module.finrank K (ω.orth W) + Module.finrank K W = Module.finrank K M := by
  let ψ : M →ₗ[K] Module.Dual K W :=
    { toFun := fun z => (ω.toBil z).comp W.subtype
      map_add' := fun x y => by ext w; simp
      map_smul' := fun c x => by ext w; simp }
  have hker : LinearMap.ker ψ = ω.orth W := by
    ext z
    simp [ψ, SymplecticForm.orth, LinearMap.ext_iff]
  have hsurj : Function.Surjective ψ := by
    have hsurj_bil : Function.Surjective ω.toBil :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq (K := K) (V := M)).symm).mp ω.nondeg
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
    let proj : M →ₗ[K] W := Submodule.projectionOnto W C hC
    intro f
    obtain ⟨z, hz⟩ := hsurj_bil (f.comp proj)
    refine ⟨z, ?_⟩
    ext ⟨w, hw⟩
    change (ω.toBil z) w = f ⟨w, hw⟩
    rw [hz]
    exact congrArg f (Submodule.projectionOnto_apply_left hC ⟨w, hw⟩)
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker] at hrn
  omega

/-- CFZ Lemma 5.1(ii)(b): `(W⊥)⊥ = W`. -/
lemma SymplecticForm.orth_orth (W : Submodule K M) : ω.orth (ω.orth W) = W := by
  have hle : W ≤ ω.orth (ω.orth W) := by
    intro w hw z hz
    rw [ω.skew w z, hz w hw, neg_zero]
  have h1 := ω.finrank_orth_add_finrank W
  have h2 := ω.finrank_orth_add_finrank (ω.orth W)
  have heq : Module.finrank K (ω.orth (ω.orth W)) = Module.finrank K W := by omega
  exact (Submodule.eq_of_le_of_finrank_eq hle heq.symm).symm

/-- Key CFZ rank-dimension inequality: `rk(W) ≤ rk(W⊥) ↔ 2 * dim W ≤ dim M`. -/
lemma SymplecticForm.two_mul_finrank_le_of_sympRank_le_orth (W : Submodule K M)
    (h : ω.sympRank W ≤ ω.sympRank (ω.orth W)) :
    2 * Module.finrank K W ≤ Module.finrank K M := by
  have h1 := ω.sympRank_add_finrank_inf_orth W
  have h2 := ω.sympRank_add_finrank_inf_orth (ω.orth W)
  rw [ω.orth_orth W, inf_comm] at h2
  have h3 := ω.finrank_orth_add_finrank W
  omega

private lemma finrank_map_le' {U V : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] (f : U →ₗ[K] V) (S : Submodule K U) :
    Module.finrank K (S.map f) ≤ Module.finrank K S := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  have hrange : LinearMap.range (f.domRestrict S) = S.map f := by
    ext y; simp [Submodule.mem_map]
  rw [hrange] at hrn
  omega

private lemma finrank_map_of_injective' {U V : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (f : U →ₗ[K] V) (hf : Function.Injective f) (S : Submodule K U) :
    Module.finrank K (S.map f) = Module.finrank K S := by
  have hinj : Function.Injective (f.domRestrict S) := fun x y h => Subtype.ext (hf h)
  have heq := (LinearEquiv.ofInjective (f.domRestrict S) hinj).finrank_eq
  have hrange : LinearMap.range (f.domRestrict S) = S.map f := by
    ext y; simp [Submodule.mem_map]
  rw [hrange] at heq
  exact heq.symm

/-- CFZ Lemma 5.1(iii): monotonicity `W' ≤ W → rk(W') ≤ rk(W)`. -/
lemma SymplecticForm.sympRank_mono {W' W : Submodule K M} (hle : W' ≤ W) :
    ω.sympRank W' ≤ ω.sympRank W := by
  -- Factor `restrictDual W'` as `(res : Dual K W → Dual K W') ∘ (restrictDual W) ∘ incl`.
  let incl : W' →ₗ[K] W := Submodule.inclusion hle
  let res : Module.Dual K W →ₗ[K] Module.Dual K W' :=
    { toFun := fun φ => φ.comp incl
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hfac : ω.restrictDual W' = res.comp ((ω.restrictDual W).comp incl) := by
    ext x y; rfl
  rw [SymplecticForm.sympRank, hfac, LinearMap.range_comp]
  calc Module.finrank K (LinearMap.range ((ω.restrictDual W).comp incl) |>.map res)
      ≤ Module.finrank K (LinearMap.range ((ω.restrictDual W).comp incl)) :=
        finrank_map_le' res _
    _ ≤ Module.finrank K (LinearMap.range (ω.restrictDual W)) :=
        Submodule.finrank_mono (LinearMap.range_comp_le_range incl (ω.restrictDual W))

omit [FiniteDimensional K M] in
/-- CFZ Lemma 5.1(iv): pullback rank `finrank (range (pullbackDual f)) = rk(range f)`. -/
lemma SymplecticForm.finrank_range_pullbackDual {U : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (f : U →ₗ[K] M) :
    Module.finrank K (LinearMap.range (ω.pullbackDual f)) = ω.sympRank (LinearMap.range f) := by
  -- Factor `pullbackDual f` through `f_surj : U →ₗ[K] range f` (surjective) and its injective dual.
  let fR : U →ₗ[K] LinearMap.range f := LinearMap.rangeRestrict f
  have hfR_surj : Function.Surjective fR := fun ⟨_, u, hu⟩ => ⟨u, Subtype.ext hu⟩
  let dualMap : Module.Dual K (LinearMap.range f) →ₗ[K] Module.Dual K U :=
    { toFun := fun φ => φ.comp fR
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hdual_inj : Function.Injective dualMap := by
    intro φ₁ φ₂ h
    ext y
    obtain ⟨u, rfl⟩ := hfR_surj y
    exact LinearMap.congr_fun h u
  have hfac : ω.pullbackDual f = dualMap.comp ((ω.restrictDual (LinearMap.range f)).comp fR) := by
    ext u v; rfl
  rw [hfac, LinearMap.range_comp, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr hfR_surj, Submodule.map_top]
  exact finrank_map_of_injective' dualMap hdual_inj _

/-- CFZ Lemma 5.1(v): adding a subspace `W₂ ≤ W⊥` does not change `rk`. -/
lemma SymplecticForm.sympRank_sup_of_le_orth {W₁ W₂ : Submodule K M}
    (h₂ : W₂ ≤ ω.orth (W₁ ⊔ W₂)) :
    ω.sympRank (W₁ ⊔ W₂) = ω.sympRank W₁ := by
  apply le_antisymm
  · -- Pull back along `f : W₁ × W₂ → M`, `(x, y) ↦ x + y`, whose range is `W₁ ⊔ W₂`.
    let f : (W₁ × W₂) →ₗ[K] M :=
      W₁.subtype.comp (LinearMap.fst K W₁ W₂) + W₂.subtype.comp (LinearMap.snd K W₁ W₂)
    have hrange : LinearMap.range f = W₁ ⊔ W₂ := by
      ext z
      simp only [LinearMap.mem_range, Submodule.mem_sup, Prod.exists, f, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, Submodule.coe_subtype]
      constructor
      · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩
      · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl⟩
    rw [← hrange, ← ω.finrank_range_pullbackDual f]
    -- Show `pullbackDual f` factors through `fst` and `restrictDual W₁`!
    let liftDual : Module.Dual K W₁ →ₗ[K] Module.Dual K (W₁ × W₂) :=
      { toFun := fun φ => φ.comp (LinearMap.fst K W₁ W₂)
        map_add' := fun _ _ => LinearMap.ext fun _ => rfl
        map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
    have hfac : ω.pullbackDual f =
        liftDual.comp ((ω.restrictDual W₁).comp (LinearMap.fst K W₁ W₂)) := by
      refine LinearMap.ext fun p₁ => LinearMap.ext fun p₂ => ?_
      rcases p₁ with ⟨x₁, y₁⟩
      rcases p₂ with ⟨x₂, y₂⟩
      simp only [SymplecticForm.pullbackDual, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.comp_apply, liftDual, SymplecticForm.restrictDual, LinearMap.fst_apply, f,
        LinearMap.add_apply, LinearMap.snd_apply, Submodule.coe_subtype, map_add]
      have hy1x : ω.toBil y₁.1 x₂.1 = 0 := h₂ y₁.2 x₂.1 (Submodule.mem_sup_left x₂.2)
      have hy1y : ω.toBil y₁.1 y₂.1 = 0 := h₂ y₁.2 y₂.1 (Submodule.mem_sup_right y₂.2)
      have hy2 : ω.toBil x₁.1 y₂.1 = 0 := by
        rw [ω.skew x₁.1 y₂.1, h₂ y₂.2 x₁.1 (Submodule.mem_sup_left x₁.2), neg_zero]
      rw [hy1x, hy1y, hy2]
      ring
    rw [hfac, LinearMap.range_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr Prod.fst_surjective, Submodule.map_top]
    exact finrank_map_le' liftDual _
  · exact ω.sympRank_mono le_sup_left

end AbstractSymplectic

/-! ### Standard Matrix Symplectic Form (CFZ Sections 5.1–5.2) -/

section MatrixSymplectic

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Nondegenerate trace pairing `(R, Z) ↦ tr(R * Z)` on `Matrix ι ι K`. -/
def matrixTraceBil (K ι : Type*) [Field K] [Fintype ι] :
    Matrix ι ι K →ₗ[K] Matrix ι ι K →ₗ[K] K where
  toFun R :=
    { toFun := fun Z => (R * Z).trace
      map_add' := fun Z₁ Z₂ => by rw [mul_add, Matrix.trace_add]
      map_smul' := fun c Z => by rw [mul_smul_comm, Matrix.trace_smul]; rfl }
  map_add' R₁ R₂ := by ext Z; simp [add_mul, Matrix.trace_add]
  map_smul' c R := by ext Z; simp [smul_mul_assoc, Matrix.trace_smul]

lemma matrixTraceBil_nondeg : Function.Injective (matrixTraceBil K ι) := by
  intro R₁ R₂ h
  ext a b
  have hsingle := LinearMap.congr_fun h (Matrix.single b a (1 : K))
  simp only [matrixTraceBil, LinearMap.coe_mk, AddHom.coe_mk] at hsingle
  have htr : ∀ M : Matrix ι ι K, (M * Matrix.single b a (1 : K)).trace = M a b := fun M => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [Ne.symm hjb]
      · intro h; exact (h (Finset.mem_univ b)).elim
    · intro i _ hia
      exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hia]
    · intro h; exact (h (Finset.mem_univ a)).elim
  rwa [htr R₁, htr R₂] at hsingle

/-- Standard symplectic form `ω((X₁, Y₁), (X₂, Y₂)) = tr(X₁ Y₂ - Y₁ X₂)` on matrix pairs. -/
def matrixSympForm (K ι : Type*) [Field K] [Fintype ι] [DecidableEq ι] :
    SymplecticForm K (Matrix ι ι K × Matrix ι ι K) where
  toBil :=
    { toFun := fun p =>
        { toFun := fun q => (p.1 * q.2 - p.2 * q.1).trace
          map_add' := fun q₁ q₂ => by
            simp [mul_add, Matrix.trace_add, Matrix.trace_sub]; ring
          map_smul' := fun c q => by
            simp [Matrix.trace_sub, Matrix.trace_smul]; ring }
      map_add' := fun p₁ p₂ => LinearMap.ext fun q => by
        simp [add_mul, Matrix.trace_add, Matrix.trace_sub]; ring
      map_smul' := fun c p => LinearMap.ext fun q => by
        simp [Matrix.trace_sub, Matrix.trace_smul]; ring }
  alt := fun p => by
    change (p.1 * p.2 - p.2 * p.1).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm p.1 p.2, sub_self]
  nondeg := by
    intro p₁ p₂ h
    have h1 : matrixTraceBil K ι p₁.1 = matrixTraceBil K ι p₂.1 := by
      ext Z
      have := LinearMap.congr_fun h (0, Z)
      simpa [matrixTraceBil] using this
    have h2 : matrixTraceBil K ι p₁.2 = matrixTraceBil K ι p₂.2 := by
      ext Z
      have := LinearMap.congr_fun h (Z, 0)
      simpa [matrixTraceBil, Matrix.trace_neg] using this
    exact Prod.ext (matrixTraceBil_nondeg h1) (matrixTraceBil_nondeg h2)

/-- The CFZ bilinear form `Ω_{P, Q}(R₁, R₂) = tr(R₁ P R₂ Q - R₁ Q R₂ P)` on a subspace `Rsub`. -/
def omegaForm (P Q : Matrix ι ι K) (Rsub : Submodule K (Matrix ι ι K)) :
    Rsub →ₗ[K] Module.Dual K Rsub where
  toFun R₁ :=
    { toFun := fun R₂ => (R₁.1 * P * R₂.1 * Q - R₁.1 * Q * R₂.1 * P).trace
      map_add' := fun R₂ R₃ => by
        simp [mul_add, add_mul, Matrix.trace_add, Matrix.trace_sub]; ring
      map_smul' := fun c R₂ => by
        simp [Matrix.trace_sub, Matrix.trace_smul]; ring }
  map_add' R₁ R₂ := LinearMap.ext fun R₃ => by
    simp [add_mul, Matrix.trace_add, Matrix.trace_sub]; ring
  map_smul' c R₁ := LinearMap.ext fun R₂ => by
    simp [Matrix.trace_sub, Matrix.trace_smul]; ring

/-- Left-multiplication map `R ↦ (R P, R Q)` from `Rsub` into matrix pairs. -/
def leftMulPair (P Q : Matrix ι ι K) (Rsub : Submodule K (Matrix ι ι K)) :
    Rsub →ₗ[K] Matrix ι ι K × Matrix ι ι K where
  toFun R := (R.1 * P, R.1 * Q)
  map_add' R₁ R₂ := by ext <;> simp [add_mul]
  map_smul' c R := by ext <;> simp

/-- Right-multiplication map `R ↦ (P R, Q R)` from `Rsub` into matrix pairs. -/
def rightMulPair (P Q : Matrix ι ι K) (Rsub : Submodule K (Matrix ι ι K)) :
    Rsub →ₗ[K] Matrix ι ι K × Matrix ι ι K where
  toFun R := (P * R.1, Q * R.1)
  map_add' R₁ R₂ := by ext <;> simp [mul_add]
  map_smul' c R := by ext <;> simp

/-- CFZ Lemma 5.2 (left form): `rk {(RP, RQ) : R ∈ Rsub} = rk Ω_{P, Q}`. -/
lemma sympRank_leftMulPair (P Q : Matrix ι ι K) (Rsub : Submodule K (Matrix ι ι K)) :
    (matrixSympForm K ι).sympRank (LinearMap.range (leftMulPair P Q Rsub)) =
    Module.finrank K (LinearMap.range (omegaForm P Q Rsub)) := by
  rw [← (matrixSympForm K ι).finrank_range_pullbackDual (leftMulPair P Q Rsub)]
  have hpull : (matrixSympForm K ι).pullbackDual (leftMulPair P Q Rsub) =
      omegaForm P Q Rsub := by
    refine LinearMap.ext fun R₁ => LinearMap.ext fun R₂ => ?_
    simp [SymplecticForm.pullbackDual, matrixSympForm, leftMulPair, omegaForm, Matrix.mul_assoc]
  rw [hpull]

/-- CFZ Lemma 5.2 (right form): `rk {(PR, QR) : R ∈ Rsub} = rk Ω_{P, Q}`. -/
lemma sympRank_rightMulPair (P Q : Matrix ι ι K) (Rsub : Submodule K (Matrix ι ι K)) :
    (matrixSympForm K ι).sympRank (LinearMap.range (rightMulPair P Q Rsub)) =
    Module.finrank K (LinearMap.range (omegaForm P Q Rsub)) := by
  rw [← (matrixSympForm K ι).finrank_range_pullbackDual (rightMulPair P Q Rsub)]
  have hneg : (matrixSympForm K ι).pullbackDual (rightMulPair P Q Rsub) =
      -(omegaForm P Q Rsub) := by
    refine LinearMap.ext fun R₁ => LinearMap.ext fun R₂ => ?_
    simp only [SymplecticForm.pullbackDual, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, matrixSympForm, rightMulPair, LinearMap.neg_apply, omegaForm,
      Matrix.trace_sub, neg_sub]
    have h1 : (P * R₁.1 * (Q * R₂.1)).trace = (R₁.1 * Q * R₂.1 * P).trace := by
      calc (P * R₁.1 * (Q * R₂.1)).trace
          = (P * (R₁.1 * Q * R₂.1)).trace := by simp [Matrix.mul_assoc]
        _ = (R₁.1 * Q * R₂.1 * P).trace := Matrix.trace_mul_comm P _
    have h2 : (Q * R₁.1 * (P * R₂.1)).trace = (R₁.1 * P * R₂.1 * Q).trace := by
      calc (Q * R₁.1 * (P * R₂.1)).trace
          = (Q * (R₁.1 * P * R₂.1)).trace := by simp [Matrix.mul_assoc]
        _ = (R₁.1 * P * R₂.1 * Q).trace := Matrix.trace_mul_comm Q _
    rw [h1, h2]
  rw [hneg, LinearMap.range_neg]

end MatrixSymplectic

end LeanCH.CFZ
