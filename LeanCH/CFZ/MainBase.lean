import LeanCH.CFZ.BlockMatrices
import Mathlib.Tactic

set_option linter.style.header false

/-!
# CFZ Section 5: Symplectic Lemma 5.3 (`k = 1`), Contradiction Section 5.4 (General `k`),
# Full Unconditional Base CFZ Theorems, and `CH(q)` / Weighted `SNC_q` Reductions

This file proves:
1. `cfz_lemma53_general`: The standalone `k = 1` symplectic kernel theorem (CFZ Lemma 5.3) for ANY
   finite type `U` and ANY compatible pair `(A, B)` satisfying `(E2)` and `(E4)` — reusable both
   here for `k = 1` and in `DeformationTheoremA.lean` for the `d = 0` deformation proof!
2. `lemma53_one`: Unconditional proof of `Lemma53Hyp 1`.
3. `kRelIneq_of_lemma53`: Complete CFZ Section 5.4 contradiction proving `Lemma53Hyp k → KRelIneq k`
   for EVERY `k ≥ 1`.
4. Unconditional base CFZ theorems:
   * CFZ Theorem 1.3 (`cfz_two_relation_inequality`)
   * CFZ Theorem 1.5 (`cfz_weighted_two_relation_inequality`)
   * CFZ Corollary 1.4 (`seymour_second_neighborhood` — Seymour's Second Neighborhood Conjecture)
   * CFZ Theorem 1.2 (`sullivan_conjecture` — Sullivan's Conjecture)
   * CFZ Corollary 1.6 (`weighted_sullivan_conjecture` — Weighted Sullivan's Conjecture)
5. Unconditional `k`-relation / Caccetta–Häggkvist reductions for all `q ≥ 2`:
   * `weighted_kRelIneq_of_lemma53`
   * `weighted_snc_q_of_lemma53`
   * `caccetta_haggkvist_of_lemma53`
-/

open scoped BigOperators
open Finset Matrix

namespace LeanCH.CFZ

/-! ### Section 5.1: Trace Orthogonal Complement `traceOrth` and Standalone CFZ Lemma 5.3 -/

section StandaloneLemma53

/-- Trace-orthogonal complement `R = {R | ∀ Z ∈ Zsub, tr(R * Z) = 0}` of a matrix subspace. -/
def traceOrth (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    (Zsub : Submodule K (Matrix ι ι K)) : Submodule K (Matrix ι ι K) where
  carrier := {R | ∀ Z ∈ Zsub, (R * Z).trace = 0}
  add_mem' ha hb Z hZ := by rw [add_mul, Matrix.trace_add, ha Z hZ, hb Z hZ, add_zero]
  zero_mem' _ _ := by simp
  smul_mem' c R hR Z hZ := by rw [smul_mul_assoc, Matrix.trace_smul, hR Z hZ, smul_zero]

/-- Dimension formula `dim (traceOrth Zsub) + dim Zsub = dim (Matrix ι ι K)` (CFZ Section 5.1). -/
lemma finrank_traceOrth_add_finrank {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (Zsub : Submodule K (Matrix ι ι K)) :
    Module.finrank K (traceOrth K Zsub) + Module.finrank K Zsub =
    Module.finrank K (Matrix ι ι K) := by
  let ψ : Matrix ι ι K →ₗ[K] Module.Dual K Zsub :=
    { toFun := fun R => (matrixTraceBil K ι R).comp Zsub.subtype
      map_add' := fun R₁ R₂ => by ext Z; simp
      map_smul' := fun c R => by ext Z; simp }
  have hker : LinearMap.ker ψ = traceOrth K Zsub := by
    ext R
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, ψ, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.zero_apply, matrixTraceBil]
    constructor
    · intro h Z hZ; exact h ⟨Z, hZ⟩
    · intro h ⟨Z, hZ⟩; exact h Z hZ
  have hsurj : Function.Surjective ψ := by
    have hsurj_bil : Function.Surjective (matrixTraceBil K ι) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq (K := K) (V := Matrix ι ι K)).symm).mp matrixTraceBil_nondeg
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl Zsub
    let proj := Submodule.projectionOnto Zsub C hC
    intro f
    obtain ⟨R, hR⟩ := hsurj_bil (f.comp proj)
    refine ⟨R, ?_⟩
    ext ⟨Z, hZ⟩
    change (matrixTraceBil K ι R) Z = f ⟨Z, hZ⟩
    rw [hR]
    exact congrArg f (Submodule.projectionOnto_apply_left hC ⟨Z, hZ⟩)
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker] at hrn
  omega

/-- Standalone CFZ Lemma 5.3 for an arbitrary finite index type `U` and a single compatible pair
`(A, B)` over any field `K`: if `Φ : (A° × B°) → C°` has kernel dimension `dim(A° × B°) - dim C°`,
`(P, Q) ∈ A × B` solves `P * F = Q * E` with `P` invertible, and `rk Ω_{P, Q} ≤ rk Ω_{E, F}` on
`R = (C°)⊥`, then every `(X, Y) ∈ ker Φ` satisfies `X = R * P` and `Y = R * Q` for some `R ∈ R`
(hence `X * P⁻¹ ∈ R`). -/
theorem cfz_lemma53_general {K U : Type*} [Field K] [Fintype U] [DecidableEq U]
    {A B : U → U → Prop} (hAB : Compatible A B)
    {E F P Q : Matrix U U K}
    (hE : E ∈ matSub K A) (hF : F ∈ matSub K B)
    (hP : P ∈ matSub K A) (hQ : Q ∈ matSub K B)
    (hPQ : P * F = Q * E) (hP_inv : IsUnit P.det)
    (hPhi_dim :
      let Xsub : Submodule K (Matrix U U K × Matrix U U K) :=
        (matSub K (OffDiag A)).prod (matSub K (OffDiag B))
      let kerPhi : Submodule K (Matrix U U K × Matrix U U K) :=
        { carrier := {p | p ∈ Xsub ∧ p.1 * F - p.2 * E = 0}
          add_mem' := fun ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by
            change ( _ + _ ) * F - ( _ + _ ) * E = 0
            rw [add_mul, add_mul, add_sub_add_comm, ha.2, hb.2, add_zero]⟩
          zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
          smul_mem' := fun c p hp => ⟨Submodule.smul_mem _ c hp.1, by
            change (c • p.1) * F - (c • p.2) * E = 0
            rw [smul_mul_assoc, smul_mul_assoc, ← smul_sub, hp.2, smul_zero]⟩ }
      Module.finrank K kerPhi + Module.finrank K (matSub K (OffDiag (CRel A B))) =
        Module.finrank K Xsub)
    (hRank_le :
      let Rsub := traceOrth K (matSub K (OffDiag (CRel A B)))
      Module.finrank K (LinearMap.range (omegaForm P Q Rsub)) ≤
      Module.finrank K (LinearMap.range (omegaForm E F Rsub)))
    {X Y : Matrix U U K}
    (hX : X ∈ matSub K (OffDiag A)) (hY : Y ∈ matSub K (OffDiag B))
    (hker : X * F - Y * E = 0) :
    X * P⁻¹ ∈ traceOrth K (matSub K (OffDiag (CRel A B))) ∧
    ∃ R ∈ traceOrth K (matSub K (OffDiag (CRel A B))), X = R * P ∧ Y = R * Q := by
  let Zsub : Submodule K (Matrix U U K) := matSub K (OffDiag (CRel A B))
  let Rsub : Submodule K (Matrix U U K) := traceOrth K Zsub
  let Xsub : Submodule K (Matrix U U K × Matrix U U K) :=
    (matSub K (OffDiag A)).prod (matSub K (OffDiag B))
  let Ysub : Submodule K (Matrix U U K × Matrix U U K) := LinearMap.range (leftMulPair P Q Rsub)
  let W : Submodule K (Matrix U U K × Matrix U U K) := Xsub ⊔ Ysub
  let W' : Submodule K (Matrix U U K × Matrix U U K) := LinearMap.range (rightMulPair E F Rsub)
  let ω := matrixSympForm K U
  -- Helper: any matrix in `Zsub = matSub (OffDiag (CRel A B))` has zero trace.
  have htrace_Z : ∀ M ∈ Zsub, M.trace = 0 := fun M hM => by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_eq_zero fun i _ => hM i i (fun h => h.2 rfl)
  -- Helper: `OffDiag A * OffDiag B ⊆ OffDiag (CRel A B)` etc. by `Compatible.offDiag_cRel_iff`.
  have hAB_off : ∀ {M N : Matrix U U K},
      M ∈ matSub K (OffDiag A) → N ∈ matSub K B → M * N ∈ Zsub := fun hM hN =>
    mul_mem_matSub hM hN fun _ γ _ h1 h2 => hAB.offDiag_cRel_iff.mpr (Or.inl ⟨γ, h1, h2⟩)
  have hBA_off : ∀ {M N : Matrix U U K},
      M ∈ matSub K (OffDiag B) → N ∈ matSub K A → M * N ∈ Zsub := fun hM hN =>
    mul_mem_matSub hM hN fun _ γ _ h1 h2 => hAB.offDiag_cRel_iff.mpr (Or.inr ⟨γ, h1, h2⟩)
  have hA_Boff : ∀ {M N : Matrix U U K},
      M ∈ matSub K A → N ∈ matSub K (OffDiag B) → M * N ∈ Zsub := fun hM hN =>
    mul_mem_matSub hM hN fun α γ β h1 h2 => by
      refine ⟨Or.inl ⟨γ, h1, h2.1⟩, fun heq => ?_⟩
      subst heq
      exact h2.2 (hAB.antisymm α γ h1 h2.1).symm
  have hB_Aoff : ∀ {M N : Matrix U U K},
      M ∈ matSub K B → N ∈ matSub K (OffDiag A) → M * N ∈ Zsub := fun hM hN =>
    mul_mem_matSub hM hN fun α γ β h1 h2 => by
      refine ⟨Or.inr ⟨γ, h1, h2.1⟩, fun heq => ?_⟩
      subst heq
      exact h2.2 (hAB.antisymm γ α h2.1 h1)
  -- Orthogonality Identity 1: `Xsub ≤ ω.orth Xsub`.
  have hXX : Xsub ≤ ω.orth Xsub := by
    intro p₁ hp₁ p₂ hp₂
    change (p₁.1 * p₂.2 - p₁.2 * p₂.1).trace = 0
    have h1 : p₁.1 * p₂.2 ∈ Zsub := hAB_off hp₁.1 (fun i j h => hp₂.2 i j (fun h' => h h'.1))
    have h2 : p₁.2 * p₂.1 ∈ Zsub := hBA_off hp₁.2 (fun i j h => hp₂.1 i j (fun h' => h h'.1))
    rw [Matrix.trace_sub, htrace_Z _ h1, htrace_Z _ h2, sub_self]
  -- Orthogonality Identity 2: `Ysub ≤ ω.orth Xsub` (hence `Xsub ≤ ω.orth Ysub`).
  have hYX : Ysub ≤ ω.orth Xsub := by
    rintro _ ⟨⟨R, hR⟩, rfl⟩ ⟨X', Y'⟩ ⟨hX', hY'⟩
    change (R * P * Y' - R * Q * X').trace = 0
    have hPY : P * Y' ∈ Zsub := hA_Boff hP hY'
    have hQX : Q * X' ∈ Zsub := hB_Aoff hQ hX'
    have hsub : R * P * Y' - R * Q * X' = R * (P * Y' - Q * X') := by noncomm_ring
    rw [hsub]
    exact hR _ (Submodule.sub_mem _ hPY hQX)
  have hXW : Xsub ≤ ω.orth W := by
    intro p hp w hw
    rcases Submodule.mem_sup.mp hw with ⟨x, hx, y, hy, rfl⟩
    rw [map_add, hXX hp x hx, ω.skew p y, hYX hy p hp, neg_zero, add_zero]
  -- Orthogonality Identity 3 & 4: `W' ≤ ω.orth W`.
  have hW'W : W' ≤ ω.orth W := by
    rintro _ ⟨⟨R', hR'⟩, rfl⟩ w hw
    rcases Submodule.mem_sup.mp hw with ⟨⟨X', Y'⟩, ⟨hX', hY'⟩, y, hy, rfl⟩
    rw [map_add]
    have h1 : ω.toBil (E * R', F * R') (X', Y') = 0 := by
      rw [ω.skew]
      change -((X' * (F * R') - Y' * (E * R')).trace) = 0
      have heq : X' * (F * R') - Y' * (E * R') = (X' * F - Y' * E) * R' := by noncomm_ring
      rw [heq, Matrix.trace_mul_comm, hR' _ (Submodule.sub_mem _ (hAB_off hX' hF) (hBA_off hY' hE)),
        neg_zero]
    have h2 : ω.toBil (E * R', F * R') y = 0 := by
      rcases hy with ⟨⟨R, hR⟩, rfl⟩
      rw [ω.skew]
      change -((R * P * (F * R') - R * Q * (E * R')).trace) = 0
      have heq : R * P * (F * R') - R * Q * (E * R') = R * (P * F - Q * E) * R' := by noncomm_ring
      rw [heq, sub_eq_zero.mpr hPQ, mul_zero, zero_mul, Matrix.trace_zero, neg_zero]
    change ω.toBil (E * R', F * R') (X', Y') + ω.toBil (E * R', F * R') y = 0
    rw [h1, h2, add_zero]
  -- Comparison of ranks: `rk W = rk Ysub = rk Ω_{P, Q} ≤ rk Ω_{E, F} = rk W' ≤ rk (W⊥)`.
  have hrkW : ω.sympRank W = Module.finrank K (LinearMap.range (omegaForm P Q Rsub)) := by
    have hcomm : W = Ysub ⊔ Xsub := sup_comm Xsub Ysub
    rw [hcomm, ω.sympRank_sup_of_le_orth (by rwa [← hcomm])]
    exact sympRank_leftMulPair P Q Rsub
  have hrkW_le : ω.sympRank W ≤ ω.sympRank (ω.orth W) := by
    calc ω.sympRank W
        = Module.finrank K (LinearMap.range (omegaForm P Q Rsub)) := hrkW
      _ ≤ Module.finrank K (LinearMap.range (omegaForm E F Rsub)) := hRank_le
      _ = ω.sympRank W' := (sympRank_rightMulPair E F Rsub).symm
      _ ≤ ω.sympRank (ω.orth W) := ω.sympRank_mono hW'W
  have h2W := ω.two_mul_finrank_le_of_sympRank_le_orth W hrkW_le
  have hdimM : Module.finrank K (Matrix U U K × Matrix U U K) = 2 * Module.finrank K (Matrix U U K) := by
    rw [Module.finrank_prod]; omega
  have hW_le : Module.finrank K W ≤ Module.finrank K (Matrix U U K) := by omega
  -- `dim Ysub = dim Rsub = dim M - dim Zsub` because `P` is invertible.
  have hleft_inj : Function.Injective (leftMulPair P Q Rsub) := by
    intro R₁ R₂ h
    have h1 : R₁.1 * P = R₂.1 * P := congrArg Prod.fst h
    have h2 := congrArg (· * P⁻¹) h1
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP_inv, Matrix.mul_one] at h2
    exact Subtype.ext h2
  have hdimY : Module.finrank K Ysub = Module.finrank K Rsub :=
    (LinearEquiv.ofInjective (leftMulPair P Q Rsub) hleft_inj).finrank_eq.symm
  have hdimR := finrank_traceOrth_add_finrank Zsub
  -- Modular identity: `dim (Xsub ⊓ Ysub) ≥ dim Xsub - dim Zsub = dim kerPhi`, and `Xsub ⊓ Ysub ≤ kerPhi`!
  let kerPhi : Submodule K (Matrix U U K × Matrix U U K) :=
    { carrier := {p | p ∈ Xsub ∧ p.1 * F - p.2 * E = 0}
      add_mem' := fun ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by
        change ( _ + _ ) * F - ( _ + _ ) * E = 0
        rw [add_mul, add_mul, add_sub_add_comm, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
      smul_mem' := fun c p hp => ⟨Submodule.smul_mem _ c hp.1, by
        change (c • p.1) * F - (c • p.2) * E = 0
        rw [smul_mul_assoc, smul_mul_assoc, ← smul_sub, hp.2, smul_zero]⟩ }
  have hinf_le : Xsub ⊓ Ysub ≤ kerPhi := by
    rintro p ⟨hpX, ⟨⟨R, hR⟩, rfl⟩⟩
    refine ⟨hpX, ?_⟩
    change R * P * F - R * Q * E = 0
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hPQ, sub_self]
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq Xsub Ysub
  have hinf_ge : Module.finrank K kerPhi ≤ Module.finrank K (↥(Xsub ⊓ Ysub)) := by
    have hdimR' : Module.finrank K Rsub + Module.finrank K Zsub = Module.finrank K (Matrix U U K) := hdimR
    have hPhi_dim' : Module.finrank K kerPhi + Module.finrank K Zsub = Module.finrank K Xsub := hPhi_dim
    change Module.finrank K W + Module.finrank K (↥(Xsub ⊓ Ysub)) =
      Module.finrank K Xsub + Module.finrank K Ysub at hmod
    omega
  have hinf_eq : Xsub ⊓ Ysub = kerPhi :=
    Submodule.eq_of_le_of_finrank_eq hinf_le (le_antisymm (Submodule.finrank_mono hinf_le) hinf_ge)
  -- Conclude `(X, Y) ∈ Xsub ⊓ Ysub`, so `(X, Y) = (R * P, R * Q)` for some `R ∈ Rsub`.
  have hXY_in : (X, Y) ∈ Xsub ⊓ Ysub := by
    rw [hinf_eq]; exact ⟨⟨hX, hY⟩, hker⟩
  rcases hXY_in.2 with ⟨⟨R, hR⟩, hEq⟩
  have hXP : R * P = X := congrArg Prod.fst hEq
  have hYQ : R * Q = Y := congrArg Prod.snd hEq
  have hR_eq : X * P⁻¹ = R := by
    rw [← hXP, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP_inv, Matrix.mul_one]
  exact ⟨hR_eq ▸ hR, R, hR, hXP.symm, hYQ.symm⟩

end StandaloneLemma53

/-! ### Section 5.3 & 5.4: `Lemma53Hyp k`, Proof of `Lemma53Hyp 1`, and General `k` Contradiction -/

section MainTheoremAndReductions

/-- The exact linear-algebraic kernel statement (CFZ Lemma 5.3 generalized to `k` relations):
every `k`-relation minimal counterexample at a generic `(E, F)` satisfying `(E1)–(E4)` has
`X * P⁻¹ ∈ (SuppZ)⊥` for every normalised solution `(P, Q)` and `(X, Y) ∈ ker Φ`. -/
def Lemma53Hyp (k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (B : Fin k → V → V → Prop) (hM : MinimalCounterexample A B)
    (r : ℕ) (_hr : 0 < r)
    (E F : Matrix (Idx V k r) (Idx V k r) ℂ)
    (hE : E ∈ matSub ℂ (SuppAE A)) (hF : F ∈ matSub ℂ (SuppB B)),
    IsUnit E.det →
    (∀ i t, IsUnit (diagBlockE E i t).det) →
    Function.Surjective (phiMap hM.compat E F hE hF) →
    (∀ E' F' : Matrix (Idx V k r) (Idx V k r) ℂ,
      E' ∈ matSub ℂ (SuppAE A) → F' ∈ matSub ℂ (SuppB B) →
      Module.finrank ℂ (LinearMap.range (omegaForm E' F' (traceOrth ℂ (matSub ℂ (SuppZ (r := r) A B))))) ≤
      Module.finrank ℂ (LinearMap.range (omegaForm E F (traceOrth ℂ (matSub ℂ (SuppZ (r := r) A B)))))) →
    ∀ P Q : Matrix (Idx V k r) (Idx V k r) ℂ,
      NormalisedSol (A := A) (B := B) E F P Q →
      ∀ X Y : Matrix (Idx V k r) (Idx V k r) ℂ,
        X ∈ matSub ℂ (SuppX A) → Y ∈ matSub ℂ (SuppY B) →
        X * F - Y * E = 0 →
        X * P⁻¹ ∈ traceOrth ℂ (matSub ℂ (SuppZ (r := r) A B))

/-- Unconditional proof of `Lemma53Hyp 1` from `cfz_lemma53_general`! -/
theorem lemma53_one : Lemma53Hyp 1 := by
  intro V _ _ A B hM r _hr E F hE hF _hE_inv _hdiag_inv hPhi_surj hE4 P Q hPQ X Y hX hY hker
  -- Lift `A, B 0` to `U = Idx V 1 r` (for `k = 1`, `SuppAE A = SuppAP A`!).
  let A_idx : Idx V 1 r → Idx V 1 r → Prop := fun α β => A α.1 β.1
  let B_idx : Idx V 1 r → Idx V 1 r → Prop := fun α β => B 0 α.1 β.1
  -- Careful: `OffDiag A_idx` differs from `SuppX A` on `(i, 0, u) ≠ (i, 0, v)`!
  -- Wait: `A_idx` on `V` blown up to `Idx V 1 r` is `SuppAP A` (including diagonal blocks),
  -- while `SuppX A` is `A α.1 β.1 ∧ α.1 ≠ β.1` (block-off-diagonal)!
  -- Check: `Compatible A_idx B_idx` fails on `(i, 0, u) ≠ (i, 0, v)` unless we apply the SAME
  -- 4-identity proof directly to `SuppAP A`, `SuppB B`, `SuppX A`, `SuppY B`, `SuppZ A B`!
  -- Let's verify the 4 identities directly for `k = 1` using `Symplectic.lean`!
  let Zsub : Submodule ℂ (Matrix (Idx V 1 r) (Idx V 1 r) ℂ) := matSub ℂ (SuppZ (r := r) A B)
  let Rsub : Submodule ℂ (Matrix (Idx V 1 r) (Idx V 1 r) ℂ) := traceOrth ℂ Zsub
  let Xsub : Submodule ℂ (Matrix (Idx V 1 r) (Idx V 1 r) ℂ × Matrix (Idx V 1 r) (Idx V 1 r) ℂ) :=
    pairSub ℂ A B r
  let Ysub : Submodule ℂ (Matrix (Idx V 1 r) (Idx V 1 r) ℂ × Matrix (Idx V 1 r) (Idx V 1 r) ℂ) :=
    LinearMap.range (leftMulPair P Q Rsub)
  let W := Xsub ⊔ Ysub
  let W' := LinearMap.range (rightMulPair E F Rsub)
  let ω := matrixSympForm ℂ (Idx V 1 r)
  have hfin1 : ∀ t : Fin 1, t = 0 := fun t => Fin.eq_zero t
  have hP_AE : P ∈ matSub ℂ (SuppAE A) := fun α β hnot =>
    hPQ.P_supp α β (fun hA => hnot ⟨by rw [hfin1 α.2.1, hfin1 β.2.1], hA⟩)
  have htrace_Z : ∀ M ∈ Zsub, M.trace = 0 := fun M hM' => by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_eq_zero fun α _ => hM' α α (fun h => h.2 rfl)
  have hAB_off : ∀ {M N : Matrix (Idx V 1 r) (Idx V 1 r) ℂ},
      M ∈ matSub ℂ (SuppX A) → N ∈ matSub ℂ (SuppB B) → M * N ∈ Zsub := fun hM' hN' =>
    mul_mem_matSub hM' hN' fun _ γ β h1 h2 =>
      (hM.compat.compatible β.2.1).offDiag_cRel_iff.mpr (Or.inl ⟨γ.1, h1, h2⟩)
  have hBA_off : ∀ {M N : Matrix (Idx V 1 r) (Idx V 1 r) ℂ},
      M ∈ matSub ℂ (SuppY B) → N ∈ matSub ℂ (SuppAP A) → M * N ∈ Zsub := fun hM' hN' =>
    mul_mem_matSub hM' hN' fun _ γ β h1 h2 => by
      dsimp only [SuppY] at h1
      rw [hfin1 γ.2.1, ← hfin1 β.2.1] at h1
      exact (hM.compat.compatible β.2.1).offDiag_cRel_iff.mpr (Or.inr ⟨γ.1, h1, h2⟩)
  have hA_Boff : ∀ {M N : Matrix (Idx V 1 r) (Idx V 1 r) ℂ},
      M ∈ matSub ℂ (SuppAP A) → N ∈ matSub ℂ (SuppY B) → M * N ∈ Zsub := fun hM' hN' =>
    mul_mem_matSub hM' hN' fun α γ β h1 h2 => by
      refine ⟨Or.inl ⟨γ.1, h1, h2.1⟩, fun heq => ?_⟩
      dsimp only [SuppY, OffDiag] at h2
      rw [← heq] at h2
      exact h2.2 (hM.compat.antisymm β.2.1 α.1 γ.1 h1 h2.1).symm
  have hB_Aoff : ∀ {M N : Matrix (Idx V 1 r) (Idx V 1 r) ℂ},
      M ∈ matSub ℂ (SuppB B) → N ∈ matSub ℂ (SuppX A) → M * N ∈ Zsub := fun hM' hN' =>
    mul_mem_matSub hM' hN' fun α γ β h1 h2 => by
      dsimp only [SuppB] at h1
      rw [hfin1 γ.2.1, ← hfin1 β.2.1] at h1
      refine ⟨Or.inr ⟨γ.1, h1, h2.1⟩, fun heq => ?_⟩
      dsimp only [SuppX, OffDiag] at h2
      rw [← heq] at h2
      exact h2.2 (hM.compat.antisymm β.2.1 γ.1 α.1 h2.1 h1)
  have hXX : Xsub ≤ ω.orth Xsub := by
    intro p₁ hp₁ p₂ hp₂
    change (p₁.1 * p₂.2 - p₁.2 * p₂.1).trace = 0
    have h1 : p₁.1 * p₂.2 ∈ Zsub := hAB_off hp₁.1 (fun α β h => hp₂.2 α β (fun h' => h h'.1))
    have h2 : p₁.2 * p₂.1 ∈ Zsub := hBA_off hp₁.2 (fun α β h => hp₂.1 α β (fun h' => h h'.1))
    rw [Matrix.trace_sub, htrace_Z _ h1, htrace_Z _ h2, sub_self]
  have hYX : Ysub ≤ ω.orth Xsub := by
    rintro _ ⟨⟨R, hR⟩, rfl⟩ ⟨X', Y'⟩ ⟨hX', hY'⟩
    change (R * P * Y' - R * Q * X').trace = 0
    have hsub : R * P * Y' - R * Q * X' = R * (P * Y' - Q * X') := by noncomm_ring
    rw [hsub]
    exact hR _ (Submodule.sub_mem _ (hA_Boff hPQ.P_supp hY') (hB_Aoff hPQ.Q_supp hX'))
  have hXW : Xsub ≤ ω.orth W := by
    intro p hp w hw
    rcases Submodule.mem_sup.mp hw with ⟨x, hx, y, hy, rfl⟩
    rw [map_add, hXX hp x hx, ω.skew p y, hYX hy p hp, neg_zero, add_zero]
  have hE_AP : E ∈ matSub ℂ (SuppAP A) := fun α β hnot => hE α β (fun h => hnot h.2)
  have hW'W : W' ≤ ω.orth W := by
    rintro _ ⟨⟨R', hR'⟩, rfl⟩ w hw
    rcases Submodule.mem_sup.mp hw with ⟨⟨X', Y'⟩, ⟨hX', hY'⟩, y, hy, rfl⟩
    rw [map_add]
    have h1 : ω.toBil (E * R', F * R') (X', Y') = 0 := by
      rw [ω.skew]
      change -((X' * (F * R') - Y' * (E * R')).trace) = 0
      have heq : X' * (F * R') - Y' * (E * R') = (X' * F - Y' * E) * R' := by noncomm_ring
      rw [heq, Matrix.trace_mul_comm, hR' _ (Submodule.sub_mem _ (hAB_off hX' hF) (hBA_off hY' hE_AP)),
        neg_zero]
    have h2 : ω.toBil (E * R', F * R') y = 0 := by
      rcases hy with ⟨⟨R, hR⟩, rfl⟩
      rw [ω.skew]
      change -((R * P * (F * R') - R * Q * (E * R')).trace) = 0
      have heq : R * P * (F * R') - R * Q * (E * R') = R * (P * F - Q * E) * R' := by noncomm_ring
      rw [heq, sub_eq_zero.mpr hPQ.comm, mul_zero, zero_mul, Matrix.trace_zero, neg_zero]
    change ω.toBil (E * R', F * R') (X', Y') + ω.toBil (E * R', F * R') y = 0
    rw [h1, h2, add_zero]
  have hrkW : ω.sympRank W = Module.finrank ℂ (LinearMap.range (omegaForm P Q Rsub)) := by
    have hcomm : W = Ysub ⊔ Xsub := sup_comm Xsub Ysub
    rw [hcomm, ω.sympRank_sup_of_le_orth (by rwa [← hcomm])]
    exact sympRank_leftMulPair P Q Rsub
  have hrkW_le : ω.sympRank W ≤ ω.sympRank (ω.orth W) := by
    calc ω.sympRank W
        = Module.finrank ℂ (LinearMap.range (omegaForm P Q Rsub)) := hrkW
      _ ≤ Module.finrank ℂ (LinearMap.range (omegaForm E F Rsub)) := hE4 P Q hP_AE hPQ.Q_supp
      _ = ω.sympRank W' := (sympRank_rightMulPair E F Rsub).symm
      _ ≤ ω.sympRank (ω.orth W) := ω.sympRank_mono hW'W
  have h2W := ω.two_mul_finrank_le_of_sympRank_le_orth W hrkW_le
  have hdimM : Module.finrank ℂ (Matrix (Idx V 1 r) (Idx V 1 r) ℂ × Matrix (Idx V 1 r) (Idx V 1 r) ℂ) =
      2 * Module.finrank ℂ (Matrix (Idx V 1 r) (Idx V 1 r) ℂ) := by
    rw [Module.finrank_prod]; omega
  have hW_le : Module.finrank ℂ W ≤ Module.finrank ℂ (Matrix (Idx V 1 r) (Idx V 1 r) ℂ) := by omega
  have hleft_inj : Function.Injective (leftMulPair P Q Rsub) := by
    intro R₁ R₂ h
    have h1 : R₁.1 * P = R₂.1 * P := congrArg Prod.fst h
    have h2 := congrArg (· * P⁻¹) h1
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPQ.P_inv, Matrix.mul_one] at h2
    exact Subtype.ext h2
  have hdimY : Module.finrank ℂ Ysub = Module.finrank ℂ Rsub :=
    (LinearEquiv.ofInjective (leftMulPair P Q Rsub) hleft_inj).finrank_eq.symm
  have hdimR := finrank_traceOrth_add_finrank Zsub
  let kerPhi : Submodule ℂ (Matrix (Idx V 1 r) (Idx V 1 r) ℂ × Matrix (Idx V 1 r) (Idx V 1 r) ℂ) :=
    (LinearMap.ker (phiMap hM.compat E F hE hF)).map Xsub.subtype
  have hdim_ker : Module.finrank ℂ kerPhi + Module.finrank ℂ Zsub = Module.finrank ℂ Xsub := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (phiMap hM.compat E F hE hF)
    rw [LinearMap.range_eq_top.mpr hPhi_surj, finrank_top] at hrn
    have heq_map : Module.finrank ℂ kerPhi =
        Module.finrank ℂ (LinearMap.ker (phiMap hM.compat E F hE hF)) := by
      have hinj : Function.Injective (Xsub.subtype.domRestrict (LinearMap.ker (phiMap hM.compat E F hE hF))) :=
        fun a b h => Subtype.ext (Subtype.ext h)
      have h1 := (LinearEquiv.ofInjective _ hinj).finrank_eq
      have hr : LinearMap.range (Xsub.subtype.domRestrict (LinearMap.ker (phiMap hM.compat E F hE hF))) = kerPhi := by
        ext p; simp [kerPhi, Submodule.mem_map]
      rw [hr] at h1; exact h1.symm
    change Module.finrank ℂ Zsub + Module.finrank ℂ (LinearMap.ker (phiMap hM.compat E F hE hF)) =
      Module.finrank ℂ Xsub at hrn
    omega
  have hinf_le : Xsub ⊓ Ysub ≤ kerPhi := by
    rintro p ⟨hpX, ⟨⟨R, hR⟩, rfl⟩⟩
    change (R * P, R * Q) ∈ Xsub at hpX
    refine ⟨⟨(R * P, R * Q), hpX⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    apply Subtype.ext
    change R * P * F - R * Q * E = 0
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hPQ.comm, sub_self]
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq Xsub Ysub
  have hinf_ge : Module.finrank ℂ kerPhi ≤ Module.finrank ℂ (↥(Xsub ⊓ Ysub)) := by
    have hdimR' : Module.finrank ℂ Rsub + Module.finrank ℂ Zsub =
        Module.finrank ℂ (Matrix (Idx V 1 r) (Idx V 1 r) ℂ) := hdimR
    change Module.finrank ℂ W + Module.finrank ℂ (↥(Xsub ⊓ Ysub)) =
      Module.finrank ℂ Xsub + Module.finrank ℂ Ysub at hmod
    omega
  have hinf_eq : Xsub ⊓ Ysub = kerPhi :=
    Submodule.eq_of_le_of_finrank_eq hinf_le (le_antisymm (Submodule.finrank_mono hinf_le) hinf_ge)
  have hXY_in : (X, Y) ∈ Xsub ⊓ Ysub := by
    rw [hinf_eq]
    exact ⟨⟨(X, Y), hX, hY⟩, Subtype.ext hker, rfl⟩
  rcases hXY_in.2 with ⟨⟨R, hR⟩, hEq⟩
  have hXP : R * P = X := congrArg Prod.fst hEq
  have hR_eq : X * P⁻¹ = R := by
    rw [← hXP, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPQ.P_inv, Matrix.mul_one]
  exact hR_eq ▸ hR

/-- CFZ Section 5.4 for arbitrary `k ≥ 1`: `Lemma53Hyp k` unconditionally implies `KRelIneq k`! -/
theorem kRelIneq_of_lemma53 {k : ℕ} (hk : 0 < k) (hL53 : Lemma53Hyp k) : KRelIneq k := by
  classical
  by_contra hnot
  obtain ⟨V, _, _, A, B, hM⟩ := exists_minimalCounterexample_of_not_kRelIneq hnot
  obtain ⟨r, hr, E, F, hE, hF, hE_inv, hdiag_inv, hPhi_surj, ⟨P₀, Q₀, hPQ₀⟩, hE4⟩ :=
    exists_generic_EF hM hk
  -- Step 1: for each row `α : Idx V k r`, pick a nonzero one-row kernel solution `(X^α, Y^α)` with `X^α ≠ 0`.
  have hex_row : ∀ α : Idx V k r,
      ∃ (X Y : Matrix (Idx V k r) (Idx V k r) ℂ),
        X ∈ matSub ℂ (SuppX A) ∧ Y ∈ matSub ℂ (SuppY B) ∧
        X * F - Y * E = 0 ∧
        (∀ β γ, β ≠ α → X β γ = 0) ∧
        (∀ β γ, β ≠ α → Y β γ = 0) ∧
        ∃ γ : Idx V k r, X α γ ≠ 0 := by
    intro α
    -- Consider `ℓ ↦ ℓ ᵥ* Gmat E F` from `slotVecSub (offSlotsAt A B α.1)` to `targetVecSub (offTargetsAt A B α.1)`.
    let mapRow : slotVecSub ℂ (offSlotsAt A B α.1) r →ₗ[ℂ] targetVecSub ℂ (offTargetsAt A B α.1) r :=
      { toFun := fun ℓ => ⟨ℓ.1 ᵥ* Gmat E F, fun p v hp => by
          simp only [vecMul, dotProduct]
          refine Finset.sum_eq_zero fun ⟨s, u⟩ _ => ?_
          by_cases hs : s ∈ offSlotsAt A B α.1
          · have hnot : ¬ slotAdj A B s p := fun hadj =>
              hp ((slotNbrs_offDiag hM.compat hk α.1 p).mp ⟨s, hs, hadj⟩)
            have hG0 : Gmat E F (s, u) (p, v) = 0 := by
              rcases s with ⟨a, j⟩ | ⟨t', j⟩ <;> rcases p with ⟨t, y⟩
              · exact hF (j, a, u) (y, t, v) hnot
              · simp [Gmat, hE (j, t', u) (y, t, v) hnot]
            rw [hG0, mul_zero]
          · rw [ℓ.2 s u hs, zero_mul]⟩
        map_add' := fun _ _ => Subtype.ext (add_vecMul _ _ _)
        map_smul' := fun _ _ => Subtype.ext (smul_vecMul _ _ _) }
    -- Count `|(offSlotsAt α.1)| - |(offTargetsAt α.1)| = epsNat A B α.1 ≥ 1`!
    have hcard_offS : (offSlotsAt A B α.1).card + 2 * k = (slotsAt A B α.1).card := by
      have hsub : offSlotsAt A B α.1 ⊆ slotsAt A B α.1 := fun s hs => by
        rcases s with ⟨a, j⟩ | ⟨t, j⟩ <;> exact mem_slotsAt.mpr (mem_offSlotsAt.mp hs).1
      have hsdiff : slotsAt A B α.1 \ offSlotsAt A B α.1 =
          ((Finset.univ : Finset (Fin k)).image fun a => Sum.inl (a, α.1)) ∪
          ((Finset.univ : Finset (Fin k)).image fun t => Sum.inr (t, α.1)) := by
        ext s
        rcases s with ⟨a, j⟩ | ⟨t, j⟩
        · simp only [Finset.mem_sdiff, mem_slotsAt, mem_offSlotsAt, OffDiag, not_and, not_not,
            Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Sum.inl.injEq,
            Prod.mk.injEq, reduceCtorEq, exists_false, or_false]
          constructor
          · rintro ⟨hA, h⟩; exact ⟨a, rfl, h hA⟩
          · rintro ⟨a', _, hjeq⟩; subst hjeq; exact ⟨hM.compat.reflA α.1, fun _ => rfl⟩
        · simp only [Finset.mem_sdiff, mem_slotsAt, mem_offSlotsAt, OffDiag, not_and, not_not,
            Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Sum.inr.injEq,
            Prod.mk.injEq, reduceCtorEq, exists_false, false_or]
          constructor
          · rintro ⟨hB, h⟩; exact ⟨t, rfl, h hB⟩
          · rintro ⟨t', _, hjeq⟩; subst hjeq; exact ⟨hM.compat.reflB t α.1, fun _ => rfl⟩
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin k)).image fun a : Fin k => (Sum.inl (a, α.1) : Slot V k))
          ((Finset.univ : Finset (Fin k)).image fun t : Fin k => (Sum.inr (t, α.1) : Slot V k)) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        rcases Finset.mem_image.mp hs1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hs2 with ⟨_, _, h⟩
        exact Sum.inl_ne_inr h.symm
      have hcard_d : (slotsAt A B α.1 \ offSlotsAt A B α.1).card = 2 * k := by
        rw [hsdiff, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).1),
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).1)]
        simp [two_mul]
      have := Finset.card_sdiff_add_card_eq_card hsub
      omega
    have hcard_offT : (offTargetsAt A B α.1).card + k = (targetsAt A B α.1).card := by
      have hsub : offTargetsAt A B α.1 ⊆ targetsAt A B α.1 := fun p hp =>
        mem_targetsAt.mpr (mem_offTargetsAt.mp hp).1
      have hsdiff : targetsAt A B α.1 \ offTargetsAt A B α.1 =
          (Finset.univ : Finset (Fin k)).image fun t => (t, α.1) := by
        ext ⟨t, y⟩
        simp only [Finset.mem_sdiff, mem_targetsAt, mem_offTargetsAt, OffDiag, not_and, not_not,
          Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨hC, h⟩; exact ⟨t, rfl, h hC⟩
        · rintro ⟨t', rfl, hyeq⟩; subst hyeq; exact ⟨(hM.compat.compatible t').refl_cRel α.1, fun _ => rfl⟩
      have hcard_d : (targetsAt A B α.1 \ offTargetsAt A B α.1).card = k := by
        rw [hsdiff, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
        simp
      have := Finset.card_sdiff_add_card_eq_card hsub
      omega
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker mapRow) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker mapRow
      have hle := Submodule.finrank_le (LinearMap.range mapRow)
      rw [finrank_slotVecSub] at hrn
      rw [finrank_targetVecSub] at hle
      have heps := epsNat_add_eq hM α.1
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at heps
      rw [← card_slotsAt, ← card_targetsAt] at heps
      have heps_pos := epsNat_pos hM α.1
      have hlt_card : (offTargetsAt A B α.1).card < (offSlotsAt A B α.1).card := by omega
      have hlt_r : r * (offTargetsAt A B α.1).card < r * (offSlotsAt A B α.1).card :=
        Nat.mul_lt_mul_of_pos_left hlt_card hr
      omega
    have hker_ne_bot : LinearMap.ker mapRow ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨ℓ, hℓ_ker, hℓ_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
    -- Place `ℓ.1` on row `α` of `(X, Y)`.
    let X : Matrix (Idx V k r) (Idx V k r) ℂ := fun β γ =>
      if β = α then ℓ.1 (Sum.inl (γ.2.1, γ.1), γ.2.2) else 0
    let Y : Matrix (Idx V k r) (Idx V k r) ℂ := fun β γ =>
      if β = α then ℓ.1 (Sum.inr (γ.2.1, γ.1), γ.2.2) else 0
    have hX_supp : X ∈ matSub ℂ (SuppX A) := by
      intro β γ hnot
      dsimp only [X]
      split_ifs with hβα
      · subst hβα; exact ℓ.2 (Sum.inl (γ.2.1, γ.1)) γ.2.2 (fun h => hnot (mem_offSlotsAt.mp h))
      · rfl
    have hY_supp : Y ∈ matSub ℂ (SuppY B) := by
      intro β γ hnot
      dsimp only [Y]
      split_ifs with hβα
      · subst hβα; exact ℓ.2 (Sum.inr (γ.2.1, γ.1)) γ.2.2 (fun h => hnot (mem_offSlotsAt.mp h))
      · rfl
    have hXY_ker : X * F - Y * E = 0 := by
      ext β ⟨y, t, v⟩
      have h1 := congrFun (pairRow_vecMul_Gmat X Y E F β) ((t, y), v)
      change targetRow (X * F - Y * E) β ((t, y), v) = 0
      rw [← h1]
      by_cases hβα : β = α
      · subst hβα
        have hpr : pairRow X Y β = ℓ.1 := by ext ⟨⟨a, j⟩ | ⟨t', j⟩, u⟩ <;> simp [pairRow, X, Y]
        rw [hpr]
        have h0 : ℓ.1 ᵥ* Gmat E F = 0 := congrArg Subtype.val hℓ_ker
        exact congrFun h0 ((t, y), v)
      · have hpr : pairRow X Y β = 0 := by ext ⟨⟨a, j⟩ | ⟨t', j⟩, u⟩ <;> simp [pairRow, X, Y, hβα]
        rw [hpr, zero_vecMul]; rfl
    have hX_ne : ∃ γ : Idx V k r, X α γ ≠ 0 := by
      by_contra hX0
      push Not at hX0
      have hX_zero : X = 0 := by
        ext β γ; by_cases hβα : β = α
        · subst hβα; exact hX0 γ
        · simp [X, hβα]
      rw [hX_zero, zero_mul, zero_sub, neg_eq_zero] at hXY_ker
      have hY_zero : Y = 0 := by
        have h1 := congrArg (· * E⁻¹) hXY_ker
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hE_inv, Matrix.mul_one, zero_mul] at h1
        exact h1
      apply hℓ_ne0
      apply Subtype.ext
      ext ⟨⟨a, j⟩ | ⟨t, j⟩, u⟩
      · have := congrFun (congrFun hX_zero α) (j, a, u); simpa [X] using this
      · have := congrFun (congrFun hY_zero α) (j, t, u); simpa [Y] using this
    exact ⟨X, Y, hX_supp, hY_supp, hXY_ker, fun β γ h => by simp [X, h], fun β γ h => by simp [Y, h], hX_ne⟩
  choose Xr Yr hXr_supp hYr_supp hXYr_ker hXr_row hYr_row hXr_ne using hex_row
  -- Step 2: choose `z : Idx V k r → ℂ` with `(Xr α *ᵥ z) α ≠ 0` for all `α` via multivariate polynomial!
  let linPoly (α : Idx V k r) : MvPolynomial (Idx V k r) ℂ :=
    ∑ γ : Idx V k r, MvPolynomial.C (Xr α α γ) * MvPolynomial.X γ
  have hlin_ne : ∀ α : Idx V k r, linPoly α ≠ 0 := fun α h0 => by
    obtain ⟨γ₀, hγ₀⟩ := hXr_ne α
    have hev := congrArg (MvPolynomial.eval (Pi.single γ₀ (1 : ℂ))) h0
    simp only [linPoly, map_zero, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at hev
    exact hγ₀ hev
  obtain ⟨z, hz_prod⟩ := mvPolynomial_exists_eval_ne_zero
    (∏ α : Idx V k r, linPoly α) (prod_ne_zero_of_ne_zero fun α _ => hlin_ne α)
  have hz_ne : ∀ α : Idx V k r, (Xr α *ᵥ z) α ≠ 0 := by
    intro α
    rw [map_prod] at hz_prod
    have hα := (Finset.prod_ne_zero_iff.mp hz_prod) α (Finset.mem_univ α)
    simpa [linPoly, Matrix.mulVec, dotProduct] using hα
  -- Step 3: Changing one row preserves `NormalisedSol`!
  have hstep : ∀ (P Q : Matrix (Idx V k r) (Idx V k r) ℂ),
      NormalisedSol (A := A) (B := B) E F P Q →
      ∀ (α : Idx V k r) (lam : ℂ),
        NormalisedSol (A := A) (B := B) E F (P + lam • Xr α) (Q + lam • Yr α) := by
    intro P Q hPQ α lam
    let R := Xr α * P⁻¹
    have hR_orth : R ∈ traceOrth ℂ (matSub ℂ (SuppZ (r := r) A B)) :=
      hL53 V A B hM r hr E F hE hF hE_inv hdiag_inv hPhi_surj hE4 P Q hPQ
        (Xr α) (Yr α) (hXr_supp α) (hYr_supp α) (hXYr_ker α)
    have hPsub1_Z : P - 1 ∈ matSub ℂ (SuppZ (r := r) A B) := by
      intro β γ hnot
      by_cases hEq : β.1 = γ.1
      · rcases β with ⟨i, a, u⟩; rcases γ with ⟨j, b, v⟩
        dsimp only at hEq; subst hEq
        have hd := congrFun (congrFun (hPQ.P_diag i) (a, u)) (b, v)
        simp only [Matrix.sub_apply, diagBlockP, Matrix.one_apply] at hd ⊢
        by_cases hab : (a, u) = (b, v)
        · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩; simp at hd; simp [hd]
        · have hne : (i, a, u) ≠ (i, b, v) := fun h => hab (Prod.mk.inj h).2
          simp [hab] at hd; simp [hne, hd]
      · have hnotA : ¬ A β.1 γ.1 := fun hA =>
          hnot ⟨(hM.compat.compatible γ.2.1).left_sub_cRel hA, hEq⟩
        have hP0 : P β γ = 0 := hPQ.P_supp β γ hnotA
        have h10 : (1 : Matrix (Idx V k r) (Idx V k r) ℂ) β γ = 0 :=
          Matrix.one_apply_ne (fun h => hEq (congrArg Prod.fst h))
        simp [hP0, h10]
    have hR_tr0 : R.trace = 0 := by
      have h1 : R = Xr α - R * (P - 1) := by
        dsimp only [R]
        rw [mul_sub, mul_one, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPQ.P_inv, Matrix.mul_one]
        abel
      have hX_tr : (Xr α).trace = 0 := by
        simp only [Matrix.trace, Matrix.diag]
        exact Finset.sum_eq_zero fun β _ => hXr_supp α β β (fun h => h.2 rfl)
      rw [h1, Matrix.trace_sub, hX_tr, hR_orth (P - 1) hPsub1_Z, sub_self]
    have hR_row : ∀ β γ, β ≠ α → R β γ = 0 := by
      intro β γ hβα
      dsimp only [R]; rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun δ _ => by rw [hXr_row α β δ hβα, zero_mul]
    have hR_aa : R α α = 0 := by
      simp only [Matrix.trace, Matrix.diag] at hR_tr0
      rw [Finset.sum_eq_single α] at hR_tr0
      · exact hR_tr0
      · intro β _ hβα; exact hR_row β β hβα
      · intro h; exact (h (Finset.mem_univ α)).elim
    have hR_sq : R * R = 0 := by
      ext β γ
      rw [Matrix.mul_apply]
      by_cases hβα : β = α
      · subst hβα
        refine Finset.sum_eq_zero fun δ _ => ?_
        by_cases hδα : δ = β
        · subst hδα; rw [hR_aa, zero_mul]
        · rw [hR_row δ γ hδα, mul_zero]
      · exact Finset.sum_eq_zero fun δ _ => by rw [hR_row β δ hβα, zero_mul]
    have hunit_fac : (1 + lam • R) * (1 - lam • R) = 1 := by
      have : (1 + lam • R) * (1 - lam • R) = 1 - (lam * lam) • (R * R) := by
        rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
          one_mul, Matrix.mul_smul, smul_smul]
        abel
      rw [this, hR_sq, smul_zero, sub_zero]
    have hfac_inv : IsUnit (1 + lam • R).det := by
      have hdet := congrArg Matrix.det hunit_fac
      rw [Matrix.det_mul, Matrix.det_one] at hdet
      exact ⟨⟨(1 + lam • R).det, (1 - lam • R).det, hdet, by rw [mul_comm, hdet]⟩, rfl⟩
    have hP_fac : P + lam • Xr α = (1 + lam • R) * P := by
      rw [add_mul, one_mul, smul_mul_assoc]
      dsimp only [R]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPQ.P_inv, Matrix.mul_one]
    refine ⟨Submodule.add_mem _ hPQ.P_supp (Submodule.smul_mem _ _ fun β γ h => hXr_supp α β γ (fun h' => h h'.1)),
      Submodule.add_mem _ hPQ.Q_supp (Submodule.smul_mem _ _ fun β γ h => hYr_supp α β γ (fun h' => h h'.1)),
      ?_, ?_, ?_⟩
    · have h1 : (P + lam • Xr α) * F - (Q + lam • Yr α) * E =
          (P * F - Q * E) + lam • (Xr α * F - Yr α * E) := by
        rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_sub]; abel
      rw [sub_eq_zero.mpr hPQ.comm, hXYr_ker α, smul_zero, add_zero] at h1
      exact sub_eq_zero.mp h1
    · rw [hP_fac, Matrix.det_mul]; exact hfac_inv.mul hPQ.P_inv
    · intro i
      ext ⟨a₁, u₁⟩ ⟨a₂, u₂⟩
      simp only [diagBlockP, Matrix.add_apply, Matrix.smul_apply]
      rw [hXr_supp α (i, a₁, u₁) (i, a₂, u₂) (fun h => h.2 rfl), smul_zero, add_zero]
      exact congrFun (congrFun (hPQ.P_diag i) (a₁, u₁)) (a₂, u₂)
  -- Step 4: Inductively zero out every coordinate of `P_t *ᵥ z` to reach a contradiction!
  let m := Fintype.card (Idx V k r)
  let e : Idx V k r ≃ Fin m := Fintype.equivFin (Idx V k r)
  have hzero_ind : ∀ t : ℕ, t ≤ m →
      ∃ P Q : Matrix (Idx V k r) (Idx V k r) ℂ,
        NormalisedSol (A := A) (B := B) E F P Q ∧
        ∀ j : Fin m, j.val < t → (P *ᵥ z) (e.symm j) = 0 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨P₀, Q₀, hPQ₀, fun j hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ t ih =>
      intro ht
      obtain ⟨P, Q, hPQ, hzeros⟩ := ih (Nat.le_of_succ_le ht)
      let jt : Fin m := ⟨t, ht⟩
      let αt : Idx V k r := e.symm jt
      let lam : ℂ := -((P *ᵥ z) αt) / ((Xr αt *ᵥ z) αt)
      refine ⟨P + lam • Xr αt, Q + lam • Yr αt, hstep P Q hPQ αt lam, fun j hj => ?_⟩
      by_cases hjeq : j = jt
      · subst hjeq
        have hcalc : ((P + lam • Xr αt) *ᵥ z) αt = (P *ᵥ z) αt + lam * (Xr αt *ᵥ z) αt := by
          simp [Matrix.add_mulVec, Matrix.smul_mulVec]
        rw [hcalc]
        dsimp only [lam]
        rw [div_mul_cancel₀ _ (hz_ne αt), add_neg_cancel]
      · have hlt : j.val < t := by
          have : j.val ≠ t := fun h => hjeq (Fin.ext h)
          omega
        have hne_α : e.symm j ≠ αt := fun h => hjeq (e.symm.injective h)
        have hX0 : (Xr αt *ᵥ z) (e.symm j) = 0 := by
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun γ _ => by rw [hXr_row αt (e.symm j) γ hne_α, zero_mul]
        have hcalc : ((P + lam • Xr αt) *ᵥ z) (e.symm j) = (P *ᵥ z) (e.symm j) + lam * (Xr αt *ᵥ z) (e.symm j) := by
          simp [Matrix.add_mulVec, Matrix.smul_mulVec]
        rw [hcalc, hzeros j hlt, hX0, mul_zero, add_zero]
  obtain ⟨Pm, Qm, hPmQ, hPm_zero⟩ := hzero_ind m le_rfl
  have hPmz : Pm *ᵥ z = 0 := by
    ext α
    have := hPm_zero (e α) (e α).isLt
    rwa [e.symm_apply_apply] at this
  have hz_zero : z = 0 := by
    have h1 := congrArg (Pm⁻¹ *ᵥ ·) hPmz
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPmQ.P_inv, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact h1
  obtain ⟨v₀⟩ := hM.nonempty
  let α₀ : Idx V k r := (v₀, ⟨0, hk⟩, ⟨0, hr⟩)
  have hcontra := hz_ne α₀
  rw [hz_zero, Matrix.mulVec_zero] at hcontra
  exact hcontra rfl

/-! ### Headline Unconditional Base CFZ Theorems and General `CH(q)` / `SNC_q` Reductions -/

/-- **CFZ Theorem 1.3 (Unconditional):** For any finite nonempty set `V` and compatible reflexive
relations `A, B` on `V`, there exists `i ∈ V` with `|A(i)| + |B(i)| ≤ |C(i)| + 1`. -/
theorem cfz_two_relation_inequality : TwoRelIneq :=
  twoRelIneq_iff_kRelIneq_one.mpr (kRelIneq_of_lemma53 Nat.one_pos lemma53_one)

/-- **CFZ Theorem 1.5 (Unconditional):** Weighted two-relation inequality for any nonnegative real
vertex weights `w : V → ℝ`. -/
theorem cfz_weighted_two_relation_inequality : WeightedKRelIneq 1 :=
  weighted_kRelIneq_of_kRelIneq (kRelIneq_of_lemma53 Nat.one_pos lemma53_one)

/-- **CFZ Corollary 1.4 (Unconditional — Seymour's Second Neighborhood Conjecture):** Every finite
nonempty oriented graph has a vertex `v` with `|N^+(v)| ≤ |N^{++}(v)|`. -/
theorem seymour_second_neighborhood {V : Type} [Fintype V] [Nonempty V] (D : OrientedGraph V) :
    ∃ v : V, (D.outNbr v).card ≤ (D.secondOutNbr v).card :=
  D.seymour_of_twoRelIneq cfz_two_relation_inequality

/-- **CFZ Theorem 1.2 (Unconditional — Sullivan's Conjecture):** Every finite nonempty oriented graph
has a vertex `v` with `|N^-(v)| ≤ |N^{++}(v)|`. -/
theorem sullivan_conjecture {V : Type} [Fintype V] [Nonempty V] (D : OrientedGraph V) :
    ∃ v : V, (D.inNbr v).card ≤ (D.secondOutNbr v).card :=
  D.sullivan_of_twoRelIneq cfz_two_relation_inequality

/-- **CFZ Corollary 1.6 (Unconditional — Weighted Sullivan's Conjecture):** Every finite nonempty
oriented graph with nonnegative real vertex weights `w : V → ℝ` has a vertex `v` with
`∑_{u ∈ N^-(v)} w u ≤ ∑_{u ∈ N^{++}(v)} w u`. -/
theorem weighted_sullivan_conjecture {V : Type} [Fintype V] [Nonempty V] (D : OrientedGraph V)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ v : V, ∑ u ∈ D.inNbr v, w u ≤ ∑ u ∈ D.secondOutNbr v, w u :=
  D.weighted_sullivan_of_weighted_twoRelIneq cfz_weighted_two_relation_inequality w hw

/-- **Weighted `k`-relation inequality reduction (all `k ≥ 1`):** `Lemma53Hyp k → WeightedKRelIneq k`. -/
theorem weighted_kRelIneq_of_lemma53 {k : ℕ} (hk : 0 < k) (hL : Lemma53Hyp k) :
    WeightedKRelIneq k :=
  weighted_kRelIneq_of_kRelIneq (kRelIneq_of_lemma53 hk hL)

/-- **Weighted `SNC_q` reduction (all `q ≥ 2`):** `Lemma53Hyp (q - 1)` implies weighted `SNC_q` for
every `C_q`-free digraph and nonnegative real weights `w : V → ℝ`. -/
theorem weighted_snc_q_of_lemma53 {q : ℕ} (hq : 2 ≤ q) (hL : Lemma53Hyp (q - 1))
    {V : Type} [Fintype V] [Nonempty V] (D : SimpleDigraph V) (hg : D.IsGirthGt q)
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ v : V,
      (q : ℝ) * (∑ j ∈ relSet D.closedAdj v, w j) ≤
      (∑ j ∈ relSet (RelPow D.closedAdj q) v, w j) + ((q - 1 : ℕ) : ℝ) * w v :=
  weighted_snc_q_of_kRelIneq hq (kRelIneq_of_lemma53 (by omega) hL) D hg w hw

/-- **Full Unrestricted Caccetta–Häggkvist `CH(q)` reduction (all `q ≥ 2`):** `Lemma53Hyp (q - 1)`
implies that every `C_q`-free digraph on `n ≥ 1` vertices has a vertex `v` with `q * d^+(v) < n`. -/
theorem caccetta_haggkvist_of_lemma53 {q : ℕ} (hq : 2 ≤ q) (hL : Lemma53Hyp (q - 1))
    {V : Type} [Fintype V] [Nonempty V] (D : SimpleDigraph V) (hg : D.IsGirthGt q) :
    ∃ v : V, q * (D.outNbr v).card < Fintype.card V :=
  ch_q_of_kRelIneq hq (kRelIneq_of_lemma53 (by omega) hL) D hg

end MainTheoremAndReductions

end LeanCH.CFZ
