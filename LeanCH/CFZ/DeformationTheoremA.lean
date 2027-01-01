import LeanCH.CFZ.MainBase
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Theorem A: Polynomial / Cramer Deformation Proof of `Lemma 5.3(k)` for All `d = 0` Systems

Original generalization extending the single-pair symplectic method of Chang–Feng–Zhao
(`arXiv:2612.38920`) to arbitrary `k ≥ 1` compatible families via algebraic deformation.

We formalize the 5-step algebraic deformation proof reducing `Lemma 5.3(k)` to the single-pair
`k = 1` CFZ symplectic lemma whenever the ambient big map
`Φ^{big}_{E, F} : (X × Y_big) → Z_u` is surjective (`d = 0`):

1. `Bu B`: the union relation `i B_u j ↔ ∃ t : Fin k, B t i j`, compatible with `A` (`compat_union`).
2. `cfz_lemma53_block`: standalone block-matrix CFZ Lemma 5.3 for any single compatible pair `(A', B')`
   on `V` with arbitrary finite block index `BIdx` (`Fin k × Fin r`).
3. `theoremA_deformation_lemma53` (**Theorem A**): given `(E, F) ∈ SuppAE A × SuppB B` with
   invertible diagonal blocks `E_{t, ii}` and surjective `Φ^{big}_{E, F}` (`d = 0`), we deform
   `(E_t, F_t) = (E + t(E₁ - E), F + t(F₁ - F))` over `Polynomial ℂ`, lift `(P, Q)` and `(X, Y)` via
   Cramer's rule (`Matrix.mul_adjugate`), apply `cfz_lemma53_block` at cofinitely many `t ∈ ℂ`,
   clear denominators with `P_t.adjugate`, and specialize `t = 0` to conclude
   `X * P⁻¹ ∈ traceOrth ℂ (matSub ℂ (SuppZu A B)) ≤ traceOrth ℂ (matSub ℂ (SuppZ A B))`!
4. `theoremA_concrete_instance`: concrete positive-kernel witness (`V = Fin 2`, `k = 2`, `r = 1`
   over `ℂ`, `X ≠ 0`) verifying all hypotheses and directly invoking `theoremA_deformation_lemma53`.
-/

open scoped BigOperators
open Finset Matrix

namespace LeanCH.CFZ

section DeformationTheoremA

private lemma map_adjugate' {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]
    (f : R →+* S) (M : Matrix ι ι R) : M.adjugate.map f = (M.map f).adjugate :=
  RingHom.map_adjugate f M

private lemma map_mul' {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]
    (f : R →+* S) (M N : Matrix ι ι R) : (M * N).map f = M.map f * N.map f := by
  ext α β
  simp [Matrix.mul_apply, map_sum]

private lemma map_sub' {R S ι : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M N : Matrix ι ι R) : (M - N).map f = M.map f - N.map f := by
  ext α β
  simp

private lemma map_zero' {R S ι : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : (0 : Matrix ι ι R).map f = 0 := by
  ext α β; simp

variable {V : Type*} [Fintype V] [DecidableEq V] {k r : ℕ}

/-- Union relation `B_u(i, j) ↔ ∃ t : Fin k, B t i j`. -/
def Bu (B : Fin k → V → V → Prop) (i j : V) : Prop := ∃ t : Fin k, B t i j

omit [Fintype V] [DecidableEq V] in
/-- Compatibility of `(A, B_u)` whenever `CompatFamily A B` and `k ≥ 1`. -/
lemma compat_union {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hk : 0 < k) (hAB : CompatFamily A B) : Compatible A (Bu B) where
  reflA := hAB.reflA
  reflB i := ⟨⟨0, hk⟩, hAB.reflB ⟨0, hk⟩ i⟩
  antisymm i j hA := fun ⟨t, hB⟩ => hAB.antisymm t i j hA hB

/-- Ambient union support `B_u ⊗ J_k` on `Idx V k r`. -/
def SuppBu (B : Fin k → V → V → Prop) (α β : Idx V k r) : Prop := Bu B α.1 β.1

/-- Ambient off-diagonal `Y_big` support `OffDiag B_u` on `Idx V k r`. -/
def SuppYbig (B : Fin k → V → V → Prop) (α β : Idx V k r) : Prop := OffDiag (Bu B) α.1 β.1

/-- Ambient off-diagonal target support `Z_u = OffDiag (CRel A B_u)` on `Idx V k r`. -/
def SuppZu (A : V → V → Prop) (B : Fin k → V → V → Prop) (α β : Idx V k r) : Prop :=
  OffDiag (CRel A (Bu B)) α.1 β.1

/-- Ambient pair space `X × Y_big` on `Idx V k r`. -/
def pairSubBig (K : Type*) [Semiring K] (A : V → V → Prop) (B : Fin k → V → V → Prop) (r : ℕ) :
    Submodule K (Matrix (Idx V k r) (Idx V k r) K × Matrix (Idx V k r) (Idx V k r) K) :=
  (matSub K (SuppX (r := r) A)).prod (matSub K (SuppYbig (r := r) B))

/-- Ambient big linear map `Φ^{big}_{E, F} : (X × Y_big) → Z_u`, `(X, Y) ↦ X * F - Y * E`. -/
def phiBig {K : Type*} [Field K] {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hk : 0 < k) (hAB : CompatFamily A B)
    (E F : Matrix (Idx V k r) (Idx V k r) K)
    (hE : E ∈ matSub K (SuppAP A)) (hF : F ∈ matSub K (SuppBu B)) :
    pairSubBig K A B r →ₗ[K] matSub K (SuppZu (r := r) A B) where
  toFun p :=
    ⟨p.1.1 * F - p.1.2 * E, by
      have hCu := compat_union hk hAB
      have h1 : p.1.1 * F ∈ matSub K (SuppZu A B) :=
        mul_mem_matSub p.2.1 hF fun _ γ _ hX hBu => hCu.offDiag_cRel_iff.mpr (Or.inl ⟨γ.1, hX, hBu⟩)
      have h2 : p.1.2 * E ∈ matSub K (SuppZu A B) :=
        mul_mem_matSub p.2.2 hE fun _ γ _ hY hA => hCu.offDiag_cRel_iff.mpr (Or.inr ⟨γ.1, hY, hA⟩)
      exact Submodule.sub_mem _ h1 h2⟩
  map_add' _ _ := by ext α β; simp [add_mul, add_sub_add_comm]
  map_smul' c p := by
    apply Subtype.ext
    change (c • p.1.1) * F - (c • p.1.2) * E = c • (p.1.1 * F - p.1.2 * E)
    rw [Matrix.smul_mul, Matrix.smul_mul, smul_sub]

/-- Standalone block-matrix CFZ Lemma 5.3 for any single compatible pair `(A', B')` on `V`
with block index `Fin k × Fin r`: exact symplectic rank comparison on `Idx V k r`. -/
theorem cfz_lemma53_block {K : Type*} [Field K]
    {A' B' : V → V → Prop} (hAB' : Compatible A' B')
    {E F P Q : Matrix (Idx V k r) (Idx V k r) K}
    (hE : E ∈ matSub K (fun α β : Idx V k r => A' α.1 β.1))
    (hF : F ∈ matSub K (fun α β : Idx V k r => B' α.1 β.1))
    (hP : P ∈ matSub K (fun α β : Idx V k r => A' α.1 β.1))
    (hQ : Q ∈ matSub K (fun α β : Idx V k r => B' α.1 β.1))
    (hPQ : P * F = Q * E) (hP_inv : IsUnit P.det)
    (hPhi_dim :
      let Xsub : Submodule K (Matrix (Idx V k r) (Idx V k r) K × Matrix (Idx V k r) (Idx V k r) K) :=
        (matSub K (fun α β : Idx V k r => OffDiag A' α.1 β.1)).prod
          (matSub K (fun α β : Idx V k r => OffDiag B' α.1 β.1))
      let kerPhi : Submodule K (Matrix (Idx V k r) (Idx V k r) K × Matrix (Idx V k r) (Idx V k r) K) :=
        { carrier := {p | p ∈ Xsub ∧ p.1 * F - p.2 * E = 0}
          add_mem' := fun {a b} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by
            change (a.1 + b.1) * F - (a.2 + b.2) * E = 0
            rw [add_mul, add_mul, add_sub_add_comm, ha.2, hb.2, add_zero]⟩
          zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
          smul_mem' := fun c p hp => ⟨Submodule.smul_mem _ c hp.1, by
            change (c • p.1) * F - (c • p.2) * E = 0
            rw [smul_mul_assoc, smul_mul_assoc, ← smul_sub, hp.2, smul_zero]⟩ }
      Module.finrank K kerPhi + Module.finrank K (matSub K (fun α β : Idx V k r => OffDiag (CRel A' B') α.1 β.1)) =
        Module.finrank K Xsub)
    (hRank_le :
      let Rsub := traceOrth K (matSub K (fun α β : Idx V k r => OffDiag (CRel A' B') α.1 β.1))
      Module.finrank K (LinearMap.range (omegaForm P Q Rsub)) ≤
      Module.finrank K (LinearMap.range (omegaForm E F Rsub)))
    {X Y : Matrix (Idx V k r) (Idx V k r) K}
    (hX : X ∈ matSub K (fun α β : Idx V k r => OffDiag A' α.1 β.1))
    (hY : Y ∈ matSub K (fun α β : Idx V k r => OffDiag B' α.1 β.1))
    (hker : X * F - Y * E = 0) :
    X * P⁻¹ ∈ traceOrth K (matSub K (fun α β : Idx V k r => OffDiag (CRel A' B') α.1 β.1)) := by
  let Zsub := matSub K (fun α β : Idx V k r => OffDiag (CRel A' B') α.1 β.1)
  let Rsub := traceOrth K Zsub
  let Xsub := (matSub K (fun α β : Idx V k r => OffDiag A' α.1 β.1)).prod
    (matSub K (fun α β : Idx V k r => OffDiag B' α.1 β.1))
  let Ysub := LinearMap.range (leftMulPair P Q Rsub)
  let W := Xsub ⊔ Ysub
  let W' := LinearMap.range (rightMulPair E F Rsub)
  let ω := matrixSympForm K (Idx V k r)
  have htrace_Z : ∀ M ∈ Zsub, M.trace = 0 := fun M hM => by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_eq_zero fun α _ => hM α α (fun h => h.2 rfl)
  have hAB_off : ∀ {M N : Matrix (Idx V k r) (Idx V k r) K},
      M ∈ matSub K (fun α β => OffDiag A' α.1 β.1) →
      N ∈ matSub K (fun α β => B' α.1 β.1) → M * N ∈ Zsub := fun hM hN =>
    mul_mem_matSub hM hN fun _ γ _ h1 h2 => hAB'.offDiag_cRel_iff.mpr (Or.inl ⟨γ.1, h1, h2⟩)
  have hBA_off : ∀ {M N : Matrix (Idx V k r) (Idx V k r) K},
      M ∈ matSub K (fun α β => OffDiag B' α.1 β.1) →
      N ∈ matSub K (fun α β => A' α.1 β.1) → M * N ∈ Zsub := fun hM hN =>
    mul_mem_matSub hM hN fun _ γ _ h1 h2 => hAB'.offDiag_cRel_iff.mpr (Or.inr ⟨γ.1, h1, h2⟩)
  have hA_Boff : ∀ {M N : Matrix (Idx V k r) (Idx V k r) K},
      M ∈ matSub K (fun α β => A' α.1 β.1) →
      N ∈ matSub K (fun α β => OffDiag B' α.1 β.1) → M * N ∈ Zsub := fun hM hN =>
    mul_mem_matSub hM hN fun α γ β h1 h2 => by
      refine ⟨Or.inl ⟨γ.1, h1, h2.1⟩, fun heq => ?_⟩
      dsimp only [OffDiag] at h2
      rw [← heq] at h2
      exact h2.2 (hAB'.antisymm α.1 γ.1 h1 h2.1).symm
  have hB_Aoff : ∀ {M N : Matrix (Idx V k r) (Idx V k r) K},
      M ∈ matSub K (fun α β => B' α.1 β.1) →
      N ∈ matSub K (fun α β => OffDiag A' α.1 β.1) → M * N ∈ Zsub := fun hM hN =>
    mul_mem_matSub hM hN fun α γ β h1 h2 => by
      refine ⟨Or.inr ⟨γ.1, h1, h2.1⟩, fun heq => ?_⟩
      dsimp only [OffDiag] at h2
      rw [← heq] at h2
      exact h2.2 (hAB'.antisymm γ.1 α.1 h2.1 h1)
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
    exact hR _ (Submodule.sub_mem _ (hA_Boff hP hY') (hB_Aoff hQ hX'))
  have hXW : Xsub ≤ ω.orth W := by
    intro p hp w hw
    rcases Submodule.mem_sup.mp hw with ⟨x, hx, y, hy, rfl⟩
    rw [map_add, hXX hp x hx, ω.skew p y, hYX hy p hp, neg_zero, add_zero]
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
  have hdimM : Module.finrank K (Matrix (Idx V k r) (Idx V k r) K × Matrix (Idx V k r) (Idx V k r) K) =
      2 * Module.finrank K (Matrix (Idx V k r) (Idx V k r) K) := by
    rw [Module.finrank_prod]; omega
  have hW_le : Module.finrank K W ≤ Module.finrank K (Matrix (Idx V k r) (Idx V k r) K) := by omega
  have hleft_inj : Function.Injective (leftMulPair P Q Rsub) := by
    intro R₁ R₂ h
    have h1 : R₁.1 * P = R₂.1 * P := congrArg Prod.fst h
    have h2 := congrArg (· * P⁻¹) h1
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP_inv, Matrix.mul_one] at h2
    exact Subtype.ext h2
  have hdimY : Module.finrank K Ysub = Module.finrank K Rsub :=
    (LinearEquiv.ofInjective (leftMulPair P Q Rsub) hleft_inj).finrank_eq.symm
  have hdimR := finrank_traceOrth_add_finrank Zsub
  let kerPhi : Submodule K (Matrix (Idx V k r) (Idx V k r) K × Matrix (Idx V k r) (Idx V k r) K) :=
    { carrier := {p | p ∈ Xsub ∧ p.1 * F - p.2 * E = 0}
      add_mem' := fun {a b} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by
        change (a.1 + b.1) * F - (a.2 + b.2) * E = 0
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
    have hdimR' : Module.finrank K Rsub + Module.finrank K Zsub =
        Module.finrank K (Matrix (Idx V k r) (Idx V k r) K) := hdimR
    have hPhi_dim' : Module.finrank K kerPhi + Module.finrank K Zsub = Module.finrank K Xsub := hPhi_dim
    change Module.finrank K W + Module.finrank K (↥(Xsub ⊓ Ysub)) =
      Module.finrank K Xsub + Module.finrank K Ysub at hmod
    omega
  have hinf_eq : Xsub ⊓ Ysub = kerPhi :=
    Submodule.eq_of_le_of_finrank_eq hinf_le (le_antisymm (Submodule.finrank_mono hinf_le) hinf_ge)
  have hXY_in : (X, Y) ∈ Xsub ⊓ Ysub := by rw [hinf_eq]; exact ⟨⟨hX, hY⟩, hker⟩
  rcases hXY_in.2 with ⟨⟨R, hR⟩, hEq⟩
  have hXP : R * P = X := congrArg Prod.fst hEq
  have hR_eq : X * P⁻¹ = R := by
    rw [← hXP, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP_inv, Matrix.mul_one]
  exact hR_eq ▸ hR

omit [Fintype V] [DecidableEq V] in
/-- Helper: if `E ∈ matSub ℂ (SuppAE A)` has every `r × r` diagonal block `E_{t, ii}` invertible,
then its `(k r) × (k r)` diagonal block `diagBlockP E i` is invertible. -/
private lemma diagBlockP_isUnit_of_diagBlockE {A : V → V → Prop}
    {E : Matrix (Idx V k r) (Idx V k r) ℂ} (hE : E ∈ matSub ℂ (SuppAE A))
    (hdiag : ∀ i t, IsUnit (diagBlockE E i t).det) (i : V) :
    IsUnit (diagBlockP E i).det := by
  let invB : Matrix (Fin k × Fin r) (Fin k × Fin r) ℂ := fun p q =>
    if p.1 = q.1 then (diagBlockE E i p.1)⁻¹ p.2 q.2 else 0
  have hmul : diagBlockP E i * invB = 1 := by
    ext ⟨t₁, u₁⟩ ⟨t₂, u₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases ht : t₁ = t₂
    · subst ht
      rw [Finset.sum_eq_single t₁]
      · simp only [invB, ite_true]
        have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv _ (hdiag i t₁)) u₁) u₂
        simpa [Matrix.mul_apply, diagBlockE, diagBlockP, Matrix.one_apply] using h1
      · intro t' _ ht'
        exact Finset.sum_eq_zero fun u _ => by simp [invB, ht']
      · intro h; exact (h (Finset.mem_univ t₁)).elim
    · rw [Matrix.one_apply_ne (fun h => ht (Prod.mk.inj h).1)]
      refine Finset.sum_eq_zero fun t' _ => Finset.sum_eq_zero fun u _ => ?_
      by_cases h1 : t' = t₂
      · subst h1
        have hE0 : diagBlockP E i (t₁, u₁) (t', u) = 0 := hE (i, t₁, u₁) (i, t', u) (fun h => ht h.1)
        rw [hE0, zero_mul]
      · simp [invB, h1]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact ⟨⟨(diagBlockP E i).det, invB.det, hdet, by rw [mul_comm, hdet]⟩, rfl⟩

/-- **THEOREM A (`d = 0` Polynomial / Cramer Deformation Proof of `Lemma 5.3(k)`):**
For ANY `k ≥ 1`, ANY compatible family `(A, B_0, ..., B_{k-1})` on `V`, ANY block size `r`, and
ANY `(E, F) ∈ SuppAE A × SuppB B` with invertible diagonal blocks `E_{t, ii}` whose ambient big
map `Φ^{big}_{E, F} : (X × Y_big) → Z_u` is surjective (`d = 0`):
for EVERY solution `(P, Q) ∈ SuppAP A × SuppB B` with `P * F = Q * E` and `P` invertible, and
EVERY `(X, Y) ∈ ker Φ_{E, F}` (`X ∈ SuppX A`, `Y ∈ SuppY B`, `X * F - Y * E = 0`),
we have **`X * P⁻¹ ∈ traceOrth ℂ (matSub ℂ (SuppZu A B))`** and in particular
**`X * P⁻¹ ∈ traceOrth ℂ (matSub ℂ (SuppZ A B))`**! -/
theorem theoremA_deformation_lemma53 {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hk : 0 < k) (hAB : CompatFamily A B)
    {E F : Matrix (Idx V k r) (Idx V k r) ℂ}
    (hE : E ∈ matSub ℂ (SuppAE A)) (hF : F ∈ matSub ℂ (SuppB B))
    (hdiag_inv : ∀ i t, IsUnit (diagBlockE E i t).det)
    (hBigSurj : Function.Surjective
      (phiBig hk hAB E F
        (fun α β h => hE α β (fun h' => h h'.2))
        (fun α β h => hF α β (fun h' => h ⟨β.2.1, h'⟩))))
    {P Q : Matrix (Idx V k r) (Idx V k r) ℂ}
    (hP : P ∈ matSub ℂ (SuppAP A)) (hQ : Q ∈ matSub ℂ (SuppB B))
    (hPQ : P * F = Q * E) (hP_inv : IsUnit P.det)
    {X Y : Matrix (Idx V k r) (Idx V k r) ℂ}
    (hX : X ∈ matSub ℂ (SuppX A)) (hY : Y ∈ matSub ℂ (SuppY B))
    (hker : X * F - Y * E = 0) :
    X * P⁻¹ ∈ traceOrth ℂ (matSub ℂ (SuppZu (r := r) A B)) ∧
    X * P⁻¹ ∈ traceOrth ℂ (matSub ℂ (SuppZ (r := r) A B)) := by
  classical
  have hCu : Compatible A (Bu B) := compat_union hk hAB
  have hE_AP : E ∈ matSub ℂ (SuppAP A) := fun α β h => hE α β (fun h' => h h'.2)
  have hF_Bu : F ∈ matSub ℂ (SuppBu B) := fun α β h => hF α β (fun h' => h ⟨β.2.1, h'⟩)
  have hQ_Bu : Q ∈ matSub ℂ (SuppBu B) := fun α β h => hQ α β (fun h' => h ⟨β.2.1, h'⟩)
  have hY_big : Y ∈ matSub ℂ (SuppYbig B) := fun α β h => hY α β (fun h' => h ⟨⟨β.2.1, h'.1⟩, h'.2⟩)
  let ZsubU := matSub ℂ (SuppZu (r := r) A B)
  let RsubU := traceOrth ℂ ZsubU
  -- Step 1: pick `(E₁, F₁) ∈ SuppAP A × SuppBu B` attaining the global max rank `ρ_big` of `omegaForm · · RsubU`.
  let dR := Module.finrank ℂ RsubU
  let Attain (m : ℕ) : Prop :=
    ∃ E' F' : Matrix (Idx V k r) (Idx V k r) ℂ,
      E' ∈ matSub ℂ (SuppAP A) ∧ F' ∈ matSub ℂ (SuppBu B) ∧
      Module.finrank ℂ (LinearMap.range (omegaForm E' F' RsubU)) = m
  have hle_dR : ∀ E' F' : Matrix (Idx V k r) (Idx V k r) ℂ,
      Module.finrank ℂ (LinearMap.range (omegaForm E' F' RsubU)) ≤ dR := fun E' F' => by
    have hrn := LinearMap.finrank_range_add_finrank_ker (omegaForm E' F' RsubU)
    omega
  have hex_gap : ∃ g : ℕ, Attain (dR - g) := ⟨dR, 0, 0, Submodule.zero_mem _, Submodule.zero_mem _, by
    have h0 : omegaForm (0 : Matrix (Idx V k r) (Idx V k r) ℂ) 0 RsubU = 0 :=
      LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [omegaForm]
    rw [h0, LinearMap.range_zero, finrank_bot, Nat.sub_self]⟩
  let g₀ := Nat.find hex_gap
  let ρ_big := dR - g₀
  obtain ⟨E₁, F₁, hE₁, hF₁, hρ₁⟩ := Nat.find_spec hex_gap
  have hmax_big : ∀ E' F', E' ∈ matSub ℂ (SuppAP A) → F' ∈ matSub ℂ (SuppBu B) →
      Module.finrank ℂ (LinearMap.range (omegaForm E' F' RsubU)) ≤ ρ_big := by
    intro E' F' hE' hF'
    by_contra hgt
    push Not at hgt
    let m := Module.finrank ℂ (LinearMap.range (omegaForm E' F' RsubU))
    have hm_le := hle_dR E' F'
    have hAtt : Attain (dR - (dR - m)) := by rw [Nat.sub_sub_self hm_le]; exact ⟨E', F', hE', hF', rfl⟩
    exact Nat.find_min hex_gap (by omega : dR - m < g₀) hAtt
  -- Linear deformation `(E_poly(t), F_poly(t)) = (E + t(E₁ - E), F + t(F₁ - F))` over `Polynomial ℂ`.
  let dE : Matrix (Idx V k r) (Idx V k r) ℂ := E₁ - E
  let dF : Matrix (Idx V k r) (Idx V k r) ℂ := F₁ - F
  have hdE_AP : dE ∈ matSub ℂ (SuppAP A) := Submodule.sub_mem _ hE₁ hE_AP
  have hdF_Bu : dF ∈ matSub ℂ (SuppBu B) := Submodule.sub_mem _ hF₁ hF_Bu
  let E_poly : Matrix (Idx V k r) (Idx V k r) (Polynomial ℂ) :=
    E.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • dE.map Polynomial.C
  let F_poly : Matrix (Idx V k r) (Idx V k r) (Polynomial ℂ) :=
    F.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • dF.map Polynomial.C
  let Et (t : ℂ) : Matrix (Idx V k r) (Idx V k r) ℂ := E + t • dE
  let Ft (t : ℂ) : Matrix (Idx V k r) (Idx V k r) ℂ := F + t • dF
  have hE_eval : ∀ t : ℂ, E_poly.map (Polynomial.evalRingHom t) = Et t := fun t => by
    ext α β; simp [E_poly, Et]; ring
  have hF_eval : ∀ t : ℂ, F_poly.map (Polynomial.evalRingHom t) = Ft t := fun t => by
    ext α β; simp [F_poly, Ft]; ring
  have hEt_AP : ∀ t : ℂ, Et t ∈ matSub ℂ (SuppAP A) := fun t =>
    Submodule.add_mem _ hE_AP (Submodule.smul_mem _ t hdE_AP)
  have hFt_Bu : ∀ t : ℂ, Ft t ∈ matSub ℂ (SuppBu B) := fun t =>
    Submodule.add_mem _ hF_Bu (Submodule.smul_mem _ t hdF_Bu)
  -- Polynomial `p_rk` detecting maximal rank `ρ_big` along `(E_poly, F_poly)` (nonvanishing at `t = 1`).
  let bR := Module.finBasis ℂ RsubU
  let Gram (E' F' : Matrix (Idx V k r) (Idx V k r) ℂ) : Matrix (Fin dR) (Fin dR) ℂ :=
    fun a c => (omegaForm E' F' RsubU (bR c)) (bR a)
  have hGram_rk : ∀ E' F' : Matrix (Idx V k r) (Idx V k r) ℂ,
      Module.finrank ℂ (LinearMap.range (Gram E' F').mulVecLin) =
      Module.finrank ℂ (LinearMap.range (omegaForm E' F' RsubU)) := by
    intro E' F'
    let eDom : (Fin dR → ℂ) ≃ₗ[ℂ] RsubU := bR.equivFun.symm
    let eCod : Module.Dual ℂ RsubU ≃ₗ[ℂ] (Fin dR → ℂ) :=
      { toFun := fun φ a => φ (bR a)
        invFun := fun y => bR.constr ℂ y
        left_inv := fun φ => bR.ext fun a => by simp
        right_inv := fun y => by ext a; simp
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hfac : (Gram E' F').mulVecLin =
        eCod.toLinearMap.comp ((omegaForm E' F' RsubU).comp eDom.toLinearMap) := by
      refine LinearMap.ext fun x => funext fun a => ?_
      change ∑ c : Fin dR, (omegaForm E' F' RsubU (bR c)) (bR a) * x c =
        (omegaForm E' F' RsubU (bR.equivFun.symm x)) (bR a)
      have hrepr : bR.equivFun.symm x = ∑ c : Fin dR, x c • bR c := by
        rw [← bR.sum_repr (bR.equivFun.symm x)]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← bR.equivFun_apply, bR.equivFun.apply_symm_apply]
      rw [hrepr, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun c _ => by simp [mul_comm]
    rw [hfac, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    exact (eCod.submoduleMap (LinearMap.range (omegaForm E' F' RsubU))).finrank_eq.symm
  obtain ⟨rRow, rCol, hdet_rk1⟩ := exists_submatrix_det_ne_zero_of_finrank_range_ge (Gram E₁ F₁)
    (by rw [hGram_rk, hρ₁])
  let Gram_poly : Matrix (Fin dR) (Fin dR) (Polynomial ℂ) := fun a c =>
    (((bR c).1.map Polynomial.C) * E_poly * ((bR a).1.map Polynomial.C) * F_poly -
     ((bR c).1.map Polynomial.C) * F_poly * ((bR a).1.map Polynomial.C) * E_poly).trace
  let p_rk : Polynomial ℂ := (Gram_poly.submatrix rRow rCol).det
  have hGram_eval : ∀ t : ℂ, Gram_poly.map (Polynomial.evalRingHom t) = Gram (Et t) (Ft t) := fun t => by
    have hC : ∀ M : Matrix (Idx V k r) (Idx V k r) ℂ,
        (M.map Polynomial.C).map (Polynomial.evalRingHom t) = M := fun M => by ext α β; simp
    ext a c
    change (Polynomial.evalRingHom t) (Gram_poly a c) = _
    dsimp only [Gram_poly, Gram, omegaForm]
    rw [map_trace']
    simp only [map_sub', map_mul', hC, hE_eval, hF_eval]
    rfl
  have hp_rk_ne : p_rk ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.evalRingHom (1 : ℂ)) h0
    rw [map_zero] at hev
    dsimp only [p_rk] at hev
    rw [map_det'] at hev
    have hsub : (Gram_poly.submatrix rRow rCol).map (Polynomial.evalRingHom 1) =
        (Gram E₁ F₁).submatrix rRow rCol := by
      ext i j
      have h1 := congrFun (congrFun (hGram_eval 1) (rRow i)) (rCol j)
      have hE1' : Et 1 = E₁ := by simp [Et, dE]
      have hF1' : Ft 1 = F₁ := by simp [Ft, dF]
      rw [hE1', hF1'] at h1; exact h1
    rw [hsub] at hev
    exact hdet_rk1 hev
  -- Step 2: Cramer's rule right inverse for `phiBig (E_poly, F_poly)` over `Polynomial ℂ`!
  let dZ := Module.finrank ℂ ZsubU
  let dXY := Module.finrank ℂ (pairSubBig ℂ A B r)
  let bZ := Module.finBasis ℂ ZsubU
  let bXY := Module.finBasis ℂ (pairSubBig ℂ A B r)
  let M_of (E' F' : Matrix (Idx V k r) (Idx V k r) ℂ)
      (hE' : E' ∈ matSub ℂ (SuppAP A)) (hF' : F' ∈ matSub ℂ (SuppBu B)) :
      Matrix (Fin dZ) (Fin dXY) ℂ :=
    fun a c => bZ.repr (phiBig hk hAB E' F' hE' hF' (bXY c)) a
  have hM_mulVec : ∀ (E' F' : Matrix (Idx V k r) (Idx V k r) ℂ)
      (hE' : E' ∈ matSub ℂ (SuppAP A)) (hF' : F' ∈ matSub ℂ (SuppBu B)) (v : Fin dXY → ℂ),
      (M_of E' F' hE' hF').mulVecLin v =
      bZ.repr (phiBig hk hAB E' F' hE' hF' (bXY.equivFun.symm v)) := by
    intro E' F' hE' hF' v
    ext a
    change ∑ c : Fin dXY, bZ.repr (phiBig hk hAB E' F' hE' hF' (bXY c)) a * v c =
      bZ.repr (phiBig hk hAB E' F' hE' hF' (bXY.equivFun.symm v)) a
    have hrepr : bXY.equivFun.symm v = ∑ c : Fin dXY, v c • bXY c := by
      rw [← bXY.sum_repr (bXY.equivFun.symm v)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← bXY.equivFun_apply, bXY.equivFun.apply_symm_apply]
    rw [hrepr, map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => by simp [mul_comm]
  have hM0_rk : dZ ≤ Module.finrank ℂ (LinearMap.range (M_of E F hE_AP hF_Bu).mulVecLin) := by
    have hsurj : Function.Surjective (M_of E F hE_AP hF_Bu).mulVecLin := by
      intro y
      obtain ⟨p, hp⟩ := hBigSurj (bZ.equivFun.symm y)
      refine ⟨bXY.equivFun p, ?_⟩
      rw [hM_mulVec, bXY.equivFun.symm_apply_apply, hp]
      ext a
      change bZ.equivFun (bZ.equivFun.symm y) a = y a
      rw [bZ.equivFun.apply_symm_apply]
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin]
  obtain ⟨mRow, mCol, hdetM0⟩ := exists_submatrix_det_ne_zero_of_finrank_range_ge _ hM0_rk
  -- Form the polynomial matrix `M_poly = M_of(E, F) + X • (M_of(E₁, F₁) - M_of(E, F))`!
  let M₀ := M_of E F hE_AP hF_Bu
  let M_d := M_of E₁ F₁ hE₁ hF₁ - M₀
  let M_poly : Matrix (Fin dZ) (Fin dXY) (Polynomial ℂ) :=
    M₀.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • M_d.map Polynomial.C
  have hM_eval : ∀ t : ℂ, M_poly.map (Polynomial.evalRingHom t) = M_of (Et t) (Ft t) (hEt_AP t) (hFt_Bu t) := by
    intro t
    ext a c
    have hphi_lin : phiBig hk hAB (Et t) (Ft t) (hEt_AP t) (hFt_Bu t) (bXY c) =
        phiBig hk hAB E F hE_AP hF_Bu (bXY c) +
          t • (phiBig hk hAB E₁ F₁ hE₁ hF₁ (bXY c) - phiBig hk hAB E F hE_AP hF_Bu (bXY c)) := by
      apply Subtype.ext
      change (bXY c).1.1 * (F + t • (F₁ - F)) - (bXY c).1.2 * (E + t • (E₁ - E)) =
        ((bXY c).1.1 * F - (bXY c).1.2 * E) +
          t • (((bXY c).1.1 * F₁ - (bXY c).1.2 * E₁) - ((bXY c).1.1 * F - (bXY c).1.2 * E))
      simp only [mul_add, Matrix.mul_smul, mul_sub, smul_sub]
      abel
    simp only [Matrix.map_apply, M_poly, Matrix.add_apply, Matrix.smul_apply, M_d, Matrix.sub_apply,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul]
    simp only [M₀, M_of, hphi_lin, map_add, map_smul, map_sub, Finsupp.coe_add, Finsupp.coe_smul,
      Finsupp.coe_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  let S_poly : Matrix (Fin dZ) (Fin dZ) (Polynomial ℂ) := M_poly.submatrix mRow mCol
  let δ : Polynomial ℂ := S_poly.det
  have hδ0 : δ.eval 0 ≠ 0 := by
    have h1 : (Polynomial.evalRingHom (0 : ℂ)) δ = (M₀.submatrix mRow mCol).det := by
      dsimp only [δ, S_poly]
      rw [map_det']
      congr 1; ext i j
      have h := congrFun (congrFun (hM_eval 0) (mRow i)) (mCol j)
      have hE0 : Et 0 = E := by simp [Et]
      have hF0 : Ft 0 = F := by simp [Ft]
      have heq : M_of (Et 0) (Ft 0) (hEt_AP 0) (hFt_Bu 0) = M₀ := by
        ext a c; simp only [M₀, M_of]; congr 2; apply Subtype.ext; simp [phiBig, hE0, hF0]
      rw [heq] at h; exact h
    change δ.eval 0 = _ at h1
    rw [h1]
    exact hdetM0
  have hδ_ne : δ ≠ 0 := fun h0 => hδ0 (by simp [h0])
  -- Since `(M₀.submatrix mRow mCol).det ≠ 0`, `mRow : Fin dZ → Fin dZ` is injective, hence bijective!
  have hmRow_inj : Function.Injective mRow := by
    intro i₁ i₂ heq
    by_contra hne
    exact hdetM0 (Matrix.det_zero_of_row_eq hne (funext fun j => by simp [Matrix.submatrix, heq]))
  let eRow : Fin dZ ≃ Fin dZ := Equiv.ofBijective mRow
    ((Fintype.bijective_iff_injective_and_card mRow).mpr ⟨hmRow_inj, rfl⟩)
  -- Explicit Cramer right inverse over `Polynomial ℂ`:
  -- Given ANY polynomial matrix `Z_p` whose coefficients at every degree `n` lie in `ZsubU`
  -- (equivalently `Z_p ∈ matSub (Polynomial ℂ) (SuppZu A B)`), produce `(U_p, V_p)` with
  -- `U_p * F_poly - V_p * E_poly = δ • Z_p`!
  have hCramer : ∀ Z_p : Matrix (Idx V k r) (Idx V k r) (Polynomial ℂ),
      Z_p ∈ matSub (Polynomial ℂ) (SuppZu (r := r) A B) →
      ∃ U_p V_p : Matrix (Idx V k r) (Idx V k r) (Polynomial ℂ),
        U_p ∈ matSub (Polynomial ℂ) (SuppX A) ∧
        V_p ∈ matSub (Polynomial ℂ) (SuppYbig B) ∧
        U_p * F_poly - V_p * E_poly = δ • Z_p := by
    intro Z_p hZp
    -- Express `Z_p` in the `ℂ`-basis `bZ` as `Z_p = ∑ a : Fin dZ, zc a • (bZ a).1.map C`!
    -- Coordinate `zc a : Polynomial ℂ` has degree-`n` coeff equal to `bZ.repr ⟨coeff_n Z_p, _⟩ a`.
    let Z_coeff (n : ℕ) : ZsubU :=
      ⟨fun α β => (Z_p α β).coeff n, fun α β hnot => by
        dsimp only; rw [hZp α β hnot, Polynomial.coeff_zero]⟩
    -- Use `M_poly`'s Cramer inverse directly via `S_poly.adjugate`:
    let Ndeg := (Finset.univ : Finset (Idx V k r × Idx V k r)).sup fun p => (Z_p p.1 p.2).natDegree + 1
    let zc (a : Fin dZ) : Polynomial ℂ :=
      ∑ n ∈ Finset.range Ndeg, Polynomial.C (bZ.repr (Z_coeff n) a) * Polynomial.X ^ n
    have hZp_eq : Z_p = ∑ a : Fin dZ, zc a • (bZ a).1.map Polynomial.C := by
      apply Matrix.ext
      intro α β
      apply Polynomial.ext
      intro n
      by_cases hn : n < Ndeg
      · have h1 : (∑ a : Fin dZ, zc a • (bZ a).1.map Polynomial.C) α β =
            ∑ a : Fin dZ, zc a * Polynomial.C ((bZ a).1 α β) := by
          simp [Matrix.sum_apply]
        rw [h1, Polynomial.finsetSum_coeff]
        have hterm : ∀ a : Fin dZ, (zc a * Polynomial.C ((bZ a).1 α β)).coeff n =
            bZ.repr (Z_coeff n) a * (bZ a).1 α β := fun a => by
          rw [Polynomial.coeff_mul_C]
          simp only [zc, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          rw [Finset.sum_eq_single n]
          · simp
          · intro m _ hmn; simp [Ne.symm hmn]
          · intro hmem; exact (hmem (Finset.mem_range.mpr hn)).elim
        simp_rw [hterm]
        have hrepr := congrArg Subtype.val (bZ.sum_repr (Z_coeff n))
        rw [AddSubmonoidClass.coe_finsetSum] at hrepr
        have hpt := congrFun (congrFun hrepr.symm α) β
        simpa only [Z_coeff, Matrix.sum_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] using hpt
      · have hlt : (Z_p α β).natDegree < n := by
          have hle : (Z_p α β).natDegree + 1 ≤ Ndeg :=
            Finset.le_sup (f := fun p : Idx V k r × Idx V k r => (Z_p p.1 p.2).natDegree + 1)
              (Finset.mem_univ (α, β))
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        have h1 : (∑ a : Fin dZ, zc a • (bZ a).1.map Polynomial.C) α β =
            ∑ a : Fin dZ, zc a * Polynomial.C ((bZ a).1 α β) := by
          simp [Matrix.sum_apply]
        rw [h1, Polynomial.finsetSum_coeff]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [Polynomial.coeff_mul_C]
        simp only [zc, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        have hsum0 : ∑ m ∈ Finset.range Ndeg, (if n = m then bZ.repr (Z_coeff m) a else 0) = 0 :=
          Finset.sum_eq_zero fun m hm => by
            have hne : n ≠ m := by have := Finset.mem_range.mp hm; omega
            simp [hne]
        rw [hsum0, zero_mul]
    -- Solve `S_poly *ᵥ w = (zc ∘ mRow)` using `w := S_poly.adjugate *ᵥ (zc ∘ mRow)`!
    let w : Fin dZ → Polynomial ℂ := S_poly.adjugate *ᵥ (fun j => zc (mRow j))
    let U_p : Matrix (Idx V k r) (Idx V k r) (Polynomial ℂ) :=
      ∑ j : Fin dZ, w j • (bXY (mCol j)).1.1.map Polynomial.C
    let V_p : Matrix (Idx V k r) (Idx V k r) (Polynomial ℂ) :=
      ∑ j : Fin dZ, w j • (bXY (mCol j)).1.2.map Polynomial.C
    refine ⟨U_p, V_p, ?_, ?_, ?_⟩
    · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ fun α β hnot => ?_
      simp [(bXY (mCol j)).2.1 α β hnot]
    · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ fun α β hnot => ?_
      simp [(bXY (mCol j)).2.2 α β hnot]
    · -- Verify `U_p * F_poly - V_p * E_poly = δ • Z_p` by evaluating at EVERY `t ∈ ℂ` (infinite field)!
      apply Matrix.ext
      intro α β
      apply sub_eq_zero.mp
      by_contra hne_p
      obtain ⟨t, ht⟩ := polynomial_exists_eval_ne_zero _ hne_p
      apply ht
      have hEv_mat : ∀ M : Matrix (Idx V k r) (Idx V k r) (Polynomial ℂ),
          (Polynomial.evalRingHom t) (M α β) = (M.map (Polynomial.evalRingHom t)) α β := fun _ => rfl
      change (Polynomial.evalRingHom t) ((U_p * F_poly - V_p * E_poly - δ • Z_p) α β) = 0
      rw [hEv_mat]
      -- Compute `(U_p * F_poly - V_p * E_poly).map (eval t)` via `M_poly.map (eval t) = M_of (Et t) (Ft t)`!
      have hC_ev : ∀ M : Matrix (Idx V k r) (Idx V k r) ℂ,
          (M.map Polynomial.C).map (Polynomial.evalRingHom t) = M := fun M => by ext i j; simp
      have hU_ev : U_p.map (Polynomial.evalRingHom t) =
          ∑ j : Fin dZ, (w j).eval t • (bXY (mCol j)).1.1 := by
        ext i j
        change (Polynomial.evalRingHom t) (U_p i j) = _
        simp [U_p, Matrix.sum_apply]
      have hV_ev : V_p.map (Polynomial.evalRingHom t) =
          ∑ j : Fin dZ, (w j).eval t • (bXY (mCol j)).1.2 := by
        ext i j
        change (Polynomial.evalRingHom t) (V_p i j) = _
        simp [V_p, Matrix.sum_apply]
      have hZ_ev : Z_p.map (Polynomial.evalRingHom t) =
          ∑ a : Fin dZ, (zc a).eval t • (bZ a).1 := by
        rw [hZp_eq]
        ext i j
        change (Polynomial.evalRingHom t) ((∑ a : Fin dZ, zc a • (bZ a).1.map Polynomial.C) i j) = _
        simp [Matrix.sum_apply]
      have hS_adj : S_poly * S_poly.adjugate = δ • 1 := Matrix.mul_adjugate S_poly
      have hSw : ∀ i : Fin dZ, (S_poly *ᵥ w) i = δ * zc (mRow i) := fun i => by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, hS_adj, Matrix.smul_mulVec, Matrix.one_mulVec]
        rfl
      -- Compute LHS matrix at `t`:
      have hLHS : (U_p * F_poly - V_p * E_poly).map (Polynomial.evalRingHom t) =
          ∑ j : Fin dZ, (w j).eval t • (phiBig hk hAB (Et t) (Ft t) (hEt_AP t) (hFt_Bu t) (bXY (mCol j))).1 := by
        rw [map_sub', map_mul', map_mul', hU_ev, hV_ev, hE_eval, hF_eval]
        simp only [Finset.sum_mul, smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub]
        rfl
      -- Expand each `phiBig ... (bXY (mCol j))` in basis `bZ` and use `hSw`!
      have hLHS2 : (U_p * F_poly - V_p * E_poly).map (Polynomial.evalRingHom t) =
          (δ.eval t) • (Z_p.map (Polynomial.evalRingHom t)) := by
        rw [hLHS, hZ_ev, Finset.smul_sum]
        have hexpand : ∀ j : Fin dZ,
            (phiBig hk hAB (Et t) (Ft t) (hEt_AP t) (hFt_Bu t) (bXY (mCol j))).1 =
            ∑ a : Fin dZ, M_of (Et t) (Ft t) (hEt_AP t) (hFt_Bu t) a (mCol j) • (bZ a).1 := fun j => by
          have h1 := congrArg Subtype.val (bZ.sum_repr (phiBig hk hAB (Et t) (Ft t) (hEt_AP t) (hFt_Bu t) (bXY (mCol j))))
          rw [AddSubmonoidClass.coe_finsetSum] at h1
          simpa only [M_of, SetLike.val_smul] using h1.symm
        simp_rw [hexpand, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        let i := eRow.symm a
        have hi : mRow i = a := eRow.apply_symm_apply a
        have hSw_ev := congrArg (Polynomial.evalRingHom t) (hSw i)
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Polynomial.coe_evalRingHom] at hSw_ev
        rw [hi] at hSw_ev
        have hMeq : ∀ j : Fin dZ, (S_poly i j).eval t =
            M_of (Et t) (Ft t) (hEt_AP t) (hFt_Bu t) a (mCol j) := fun j => by
          have h := congrFun (congrFun (hM_eval t) (mRow i)) (mCol j)
          exact h.trans (by rw [hi])
        simp_rw [hMeq] at hSw_ev
        exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans hSw_ev
      rw [map_sub', hLHS2]
      have hsmul_ev : (δ • Z_p).map (Polynomial.evalRingHom t) = (δ.eval t) • Z_p.map (Polynomial.evalRingHom t) := by
        ext i j; simp
      rw [hsmul_ev, sub_self]; rfl
  -- Step 3: Lift `(P, Q)` to polynomial solution `(P_poly, Q_poly)` with `P_poly(0) = (δ(0)*η(0)) • P`!
  let ηi (i : V) : Polynomial ℂ := (diagBlockP E_poly i).det
  let η : Polynomial ℂ := ∏ i : V, ηi i
  have hηi0 : ∀ i : V, (ηi i).eval 0 ≠ 0 := fun i => by
    have h1 : (Polynomial.evalRingHom (0 : ℂ)) (ηi i) = (diagBlockP E i).det := by
      dsimp only [ηi]
      rw [map_det']
      congr 1; ext ⟨a₁, u₁⟩ ⟨a₂, u₂⟩
      change (E_poly.map (Polynomial.evalRingHom 0)) (i, a₁, u₁) (i, a₂, u₂) = E (i, a₁, u₁) (i, a₂, u₂)
      rw [hE_eval 0]; simp [Et]
    have hunit := diagBlockP_isUnit_of_diagBlockE hE hdiag_inv i
    change (ηi i).eval 0 = _ at h1
    rw [h1]
    exact hunit.ne_zero
  have hη0 : η.eval 0 ≠ 0 := by
    change (Polynomial.evalRingHom (0 : ℂ)) η ≠ 0
    rw [map_prod]
    exact prod_ne_zero_of_ne_zero fun i _ => hηi0 i
  -- Block-diagonal `ΔQ_diag` canceling the diagonal blocks of `η • (P * dF - Q * dE)`.
  let D_mat : Matrix (Idx V k r) (Idx V k r) ℂ := P * dF - Q * dE
  let ΔQ_diag : Matrix (Idx V k r) (Idx V k r) (Polynomial ℂ) := fun α β =>
    if α.1 = β.1 then
      (∏ j ∈ Finset.univ.erase α.1, ηi j) *
        ((diagBlockP D_mat α.1).map Polynomial.C * (diagBlockP E_poly α.1).adjugate) α.2 β.2
    else 0
  have hΔQ_Bu : ΔQ_diag ∈ matSub (Polynomial ℂ) (SuppBu B) := fun α β hnot => by
    dsimp only [ΔQ_diag]
    split_ifs with h1
    · exact (hnot (show Bu B α.1 β.1 from h1 ▸ hCu.reflB α.1)).elim
    · rfl
  let Z_PQ : Matrix (Idx V k r) (Idx V k r) (Polynomial ℂ) :=
    η • D_mat.map Polynomial.C - ΔQ_diag * E_poly
  have hZ_PQ_supp : Z_PQ ∈ matSub (Polynomial ℂ) (SuppZu (r := r) A B) := by
    intro α β hnot
    by_cases hEq : α.1 = β.1
    · -- Diagonal block `(i, i)`: `(ΔQ_diag * E_poly) α β = η * D_mat α β`!
      rcases α with ⟨i, a₁, u₁⟩; rcases β with ⟨j, a₂, u₂⟩
      dsimp only at hEq; subst hEq
      simp only [Z_PQ, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · simp only [ΔQ_diag, ite_true, mul_assoc, ← Finset.mul_sum]
        have hsum : ∑ i_1 : Fin k, ∑ i_2 : Fin r,
            ((diagBlockP D_mat i).map Polynomial.C * (diagBlockP E_poly i).adjugate) (a₁, u₁) (i_1, i_2) *
              E_poly (i, i_1, i_2) (i, a₂, u₂) =
            ((diagBlockP D_mat i).map Polynomial.C *
              ((diagBlockP E_poly i).adjugate * diagBlockP E_poly i)) (a₁, u₁) (a₂, u₂) := by
          rw [← Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]; rfl
        rw [hsum, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
          Matrix.map_apply]
        simp only [smul_eq_mul]
        change η * Polynomial.C (D_mat (i, a₁, u₁) (i, a₂, u₂)) -
          (∏ l ∈ Finset.univ.erase i, ηi l) * (ηi i * Polynomial.C (D_mat (i, a₁, u₁) (i, a₂, u₂))) = 0
        rw [← mul_assoc, mul_comm (∏ l ∈ Finset.univ.erase i, ηi l) (ηi i),
          Finset.mul_prod_erase _ _ (Finset.mem_univ i), sub_self]
      · intro l _ hli
        exact Finset.sum_eq_zero fun _ _ => by simp [ΔQ_diag, Ne.symm hli]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · -- Off-diagonal `(i, j)` with `¬ CRel A (Bu B) i j`: all terms vanish!
      have hnotC : ¬ CRel A (Bu B) α.1 β.1 := fun hC => hnot ⟨hC, hEq⟩
      have hD0 : D_mat α β = 0 := by
        have h1 : P * dF ∈ matSub ℂ (fun a b => CRel A (Bu B) a.1 b.1) :=
          mul_mem_matSub hP hdF_Bu fun _ γ _ h1 h2 => Or.inl ⟨γ.1, h1, h2⟩
        have h2 : Q * dE ∈ matSub ℂ (fun a b => CRel A (Bu B) a.1 b.1) :=
          mul_mem_matSub hQ_Bu hdE_AP fun _ γ _ h1 h2 => Or.inr ⟨γ.1, h1, h2⟩
        exact Submodule.sub_mem _ h1 h2 α β hnotC
      have hQE0 : (ΔQ_diag * E_poly) α β = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun γ _ => ?_
        by_cases h1 : α.1 = γ.1
        · have hnotA : ¬ A γ.1 β.1 := fun hA => hnotC (hCu.left_sub_cRel (h1 ▸ hA))
          have hEγ : E_poly γ β = 0 := by
            simp [E_poly, hE_AP γ β hnotA, hdE_AP γ β hnotA]
          rw [hEγ, mul_zero]
        · simp [ΔQ_diag, h1]
      simp [Z_PQ, hD0, hQE0]
  obtain ⟨U_PQ, V_PQ, hU_PQ, hV_PQ, hUV_PQ⟩ := hCramer (-Z_PQ) (Submodule.neg_mem _ hZ_PQ_supp)
  let P_poly : Matrix (Idx V k r) (Idx V k r) (Polynomial ℂ) :=
    (δ * η) • P.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • U_PQ
  let Q_poly : Matrix (Idx V k r) (Idx V k r) (Polynomial ℂ) :=
    (δ * η) • Q.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • (δ • ΔQ_diag + V_PQ)
  have hPQ_comm_poly : P_poly * F_poly = Q_poly * E_poly := by
    apply sub_eq_zero.mp
    have hPF0 : P.map Polynomial.C * F.map Polynomial.C = Q.map Polynomial.C * E.map Polynomial.C := by
      rw [← map_mul', ← map_mul', hPQ]
    have hstep1 : P.map Polynomial.C * F_poly - Q.map Polynomial.C * E_poly =
        (Polynomial.X : Polynomial ℂ) • D_mat.map Polynomial.C := by
      dsimp only [E_poly, F_poly, D_mat]
      rw [mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul, add_sub_add_comm, hPF0, sub_self,
        zero_add, ← smul_sub, ← map_mul', ← map_mul', ← map_sub']
    calc P_poly * F_poly - Q_poly * E_poly
        = (δ * η) • (P.map Polynomial.C * F_poly - Q.map Polynomial.C * E_poly) +
            (Polynomial.X : Polynomial ℂ) • ((U_PQ * F_poly - V_PQ * E_poly) - δ • (ΔQ_diag * E_poly)) := by
          dsimp only [P_poly, Q_poly]
          rw [add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.smul_mul, add_mul, Matrix.smul_mul, smul_add, smul_sub, smul_sub, smul_sub]
          abel
      _ = (δ * η) • ((Polynomial.X : Polynomial ℂ) • D_mat.map Polynomial.C) +
            (Polynomial.X : Polynomial ℂ) • (δ • (-Z_PQ) - δ • (ΔQ_diag * E_poly)) := by
          rw [hstep1, hUV_PQ]
      _ = (Polynomial.X : Polynomial ℂ) • (δ • (η • D_mat.map Polynomial.C - Z_PQ - ΔQ_diag * E_poly)) := by
          simp only [smul_sub, smul_neg, smul_smul]
          rw [mul_comm (δ * η) (Polynomial.X : Polynomial ℂ), ← mul_assoc]
          abel
      _ = 0 := by
          have h0 : η • D_mat.map Polynomial.C - Z_PQ - ΔQ_diag * E_poly = 0 := by
            dsimp only [Z_PQ]; abel
          rw [h0, smul_zero, smul_zero]
  -- Step 4: Lift `(X, Y)` to `(X_poly, Y_poly)` with `X_poly(0) = δ(0) • X` and `X_poly * F_poly = Y_poly * E_poly`!
  let Z_XY : Matrix (Idx V k r) (Idx V k r) (Polynomial ℂ) :=
    (X * dF - Y * dE).map Polynomial.C
  have hZ_XY_supp : Z_XY ∈ matSub (Polynomial ℂ) (SuppZu (r := r) A B) := by
    have h1 : X * dF ∈ ZsubU := mul_mem_matSub hX hdF_Bu fun _ γ _ h1 h2 =>
      hCu.offDiag_cRel_iff.mpr (Or.inl ⟨γ.1, h1, h2⟩)
    have h2 : Y * dE ∈ ZsubU := mul_mem_matSub hY_big hdE_AP fun _ γ _ h1 h2 =>
      hCu.offDiag_cRel_iff.mpr (Or.inr ⟨γ.1, h1, h2⟩)
    intro α β hnot
    simp [Z_XY, Submodule.sub_mem _ h1 h2 α β hnot]
  obtain ⟨U_XY, V_XY, hU_XY, hV_XY, hUV_XY⟩ := hCramer (-Z_XY) (Submodule.neg_mem _ hZ_XY_supp)
  let X_poly : Matrix (Idx V k r) (Idx V k r) (Polynomial ℂ) :=
    δ • X.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • U_XY
  let Y_poly : Matrix (Idx V k r) (Idx V k r) (Polynomial ℂ) :=
    δ • Y.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • V_XY
  have hXY_ker_poly : X_poly * F_poly - Y_poly * E_poly = 0 := by
    have hXF0 : X.map Polynomial.C * F.map Polynomial.C - Y.map Polynomial.C * E.map Polynomial.C = 0 := by
      rw [← map_mul', ← map_mul', ← map_sub', hker, map_zero']
    have hstep1 : X.map Polynomial.C * F_poly - Y.map Polynomial.C * E_poly =
        (Polynomial.X : Polynomial ℂ) • Z_XY := by
      dsimp only [E_poly, F_poly, Z_XY]
      rw [mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul, add_sub_add_comm, hXF0, zero_add,
        ← smul_sub, ← map_mul', ← map_mul', ← map_sub']
    calc X_poly * F_poly - Y_poly * E_poly
        = δ • (X.map Polynomial.C * F_poly - Y.map Polynomial.C * E_poly) +
            (Polynomial.X : Polynomial ℂ) • (U_XY * F_poly - V_XY * E_poly) := by
          dsimp only [X_poly, Y_poly]
          rw [add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
            smul_sub, smul_sub]
          abel
      _ = δ • ((Polynomial.X : Polynomial ℂ) • Z_XY) +
            (Polynomial.X : Polynomial ℂ) • (δ • (-Z_XY)) := by rw [hstep1, hUV_XY]
      _ = 0 := by
          rw [smul_smul, smul_smul, mul_comm δ (Polynomial.X : Polynomial ℂ), smul_neg, add_neg_cancel]
  -- Step 5: Invoke `cfz_lemma53_block` at cofinitely many `t ∈ ℂ`, clear denominators with `adjugate`, evaluate at `t = 0`!
  let c₀ : ℂ := δ.eval 0 * η.eval 0
  have hc₀_ne : c₀ ≠ 0 := mul_ne_zero hδ0 hη0
  have hP0_eval : P_poly.map (Polynomial.evalRingHom (0 : ℂ)) = c₀ • P := by
    ext α β; simp [P_poly, c₀]
  have hX0_eval : X_poly.map (Polynomial.evalRingHom (0 : ℂ)) = (δ.eval 0) • X := by
    ext α β; simp [X_poly]
  have hP_det_ne : P_poly.det ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.evalRingHom (0 : ℂ)) h0
    rw [map_zero, map_det', hP0_eval, Matrix.det_smul] at hev
    exact mul_ne_zero (pow_ne_zero _ hc₀_ne) hP_inv.ne_zero hev
  let q_good : Polynomial ℂ := p_rk * δ * P_poly.det
  have hq_good_ne : q_good ≠ 0 := mul_ne_zero (mul_ne_zero hp_rk_ne hδ_ne) hP_det_ne
  have htrace_Zu : ∀ Z ∈ ZsubU, (X * P⁻¹ * Z).trace = 0 := by
    intro Z hZ
    let fZ : Polynomial ℂ := (X_poly * P_poly.adjugate * Z.map Polynomial.C).trace
    have hprod_zero : ∀ t : ℂ, (fZ * q_good).eval t = 0 := by
      intro t
      rw [Polynomial.eval_mul]
      by_cases hqt : q_good.eval t = 0
      · rw [hqt, mul_zero]
      · have hprk_t : p_rk.eval t ≠ 0 := fun h => hqt (by simp [q_good, h])
        have hδ_t : δ.eval t ≠ 0 := fun h => hqt (by simp [q_good, h])
        have hPdet_t : P_poly.det.eval t ≠ 0 := fun h => hqt (by simp [q_good, h])
        let Pt := P_poly.map (Polynomial.evalRingHom t)
        let Qt := Q_poly.map (Polynomial.evalRingHom t)
        let Xt := X_poly.map (Polynomial.evalRingHom t)
        let Yt := Y_poly.map (Polynomial.evalRingHom t)
        have hPt_AP : Pt ∈ matSub ℂ (SuppAP A) := fun α β hnot => by
          have h1 : P_poly α β = 0 := by
            simp [P_poly, hP α β hnot, hU_PQ α β (fun h => hnot h.1)]
          change (Polynomial.evalRingHom t) (P_poly α β) = 0; rw [h1, map_zero]
        have hQt_Bu : Qt ∈ matSub ℂ (SuppBu B) := fun α β hnot => by
          have h1 : Q_poly α β = 0 := by
            simp [Q_poly, hQ_Bu α β hnot, hΔQ_Bu α β hnot, hV_PQ α β (fun h => hnot h.1)]
          change (Polynomial.evalRingHom t) (Q_poly α β) = 0; rw [h1, map_zero]
        have hXt_X : Xt ∈ matSub ℂ (SuppX A) := fun α β hnot => by
          have h1 : X_poly α β = 0 := by
            simp [X_poly, hX α β hnot, hU_XY α β hnot]
          change (Polynomial.evalRingHom t) (X_poly α β) = 0; rw [h1, map_zero]
        have hYt_Y : Yt ∈ matSub ℂ (SuppYbig B) := fun α β hnot => by
          have h1 : Y_poly α β = 0 := by
            simp [Y_poly, hY_big α β hnot, hV_XY α β hnot]
          change (Polynomial.evalRingHom t) (Y_poly α β) = 0; rw [h1, map_zero]
        have hPtQt : Pt * Ft t = Qt * Et t := by
          rw [← hE_eval t, ← hF_eval t, ← map_mul', ← map_mul', hPQ_comm_poly]
        have hXtYt : Xt * Ft t - Yt * Et t = 0 := by
          rw [← hE_eval t, ← hF_eval t, ← map_mul', ← map_mul', ← map_sub',
            hXY_ker_poly, map_zero']
        have hPt_inv : IsUnit Pt.det := by
          rw [isUnit_iff_ne_zero]
          change (P_poly.map (Polynomial.evalRingHom t)).det ≠ 0
          rw [← map_det']; exact hPdet_t
        have hPhi_surj_t : Function.Surjective (phiBig hk hAB (Et t) (Ft t) (hEt_AP t) (hFt_Bu t)) := by
          have hSdet : ((M_of (Et t) (Ft t) (hEt_AP t) (hFt_Bu t)).submatrix mRow mCol).det ≠ 0 := by
            have hsub : S_poly.map (Polynomial.evalRingHom t) =
                (M_of (Et t) (Ft t) (hEt_AP t) (hFt_Bu t)).submatrix mRow mCol := by
              ext i j; exact congrFun (congrFun (hM_eval t) (mRow i)) (mCol j)
            rw [← hsub, ← map_det']; exact hδ_t
          have hrk_ge := finrank_range_ge_of_submatrix_det_ne_zero _ mRow mCol hSdet
          have hM_surj : Function.Surjective (M_of (Et t) (Ft t) (hEt_AP t) (hFt_Bu t)).mulVecLin := by
            rw [← LinearMap.range_eq_top]
            apply Submodule.eq_top_of_finrank_eq
            have hle := Submodule.finrank_le (LinearMap.range (M_of (Et t) (Ft t) (hEt_AP t) (hFt_Bu t)).mulVecLin)
            rw [Module.finrank_pi, Fintype.card_fin] at hle ⊢
            omega
          intro z_el
          obtain ⟨v, hv⟩ := hM_surj (bZ.repr z_el)
          refine ⟨bXY.equivFun.symm v, bZ.repr.injective ?_⟩
          apply Finsupp.ext
          intro a
          exact congrFun ((hM_mulVec (Et t) (Ft t) (hEt_AP t) (hFt_Bu t) v).symm.trans hv) a
        have hPhi_dim_t :
            let Xsub := pairSubBig ℂ A B r
            let kerPhi : Submodule ℂ (Matrix (Idx V k r) (Idx V k r) ℂ × Matrix (Idx V k r) (Idx V k r) ℂ) :=
              { carrier := {p | p ∈ Xsub ∧ p.1 * Ft t - p.2 * Et t = 0}
                add_mem' := fun {a b} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by
                  change (a.1 + b.1) * Ft t - (a.2 + b.2) * Et t = 0
                  rw [add_mul, add_mul, add_sub_add_comm, ha.2, hb.2, add_zero]⟩
                zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
                smul_mem' := fun c p hp => ⟨Submodule.smul_mem _ c hp.1, by
                  change (c • p.1) * Ft t - (c • p.2) * Et t = 0
                  rw [smul_mul_assoc, smul_mul_assoc, ← smul_sub, hp.2, smul_zero]⟩ }
            Module.finrank ℂ kerPhi + Module.finrank ℂ ZsubU = Module.finrank ℂ Xsub := by
          dsimp only
          have hrn := LinearMap.finrank_range_add_finrank_ker (phiBig hk hAB (Et t) (Ft t) (hEt_AP t) (hFt_Bu t))
          rw [LinearMap.range_eq_top.mpr hPhi_surj_t, finrank_top] at hrn
          let eK : LinearMap.ker (phiBig hk hAB (Et t) (Ft t) (hEt_AP t) (hFt_Bu t)) ≃ₗ[ℂ]
              ({ carrier := {p | p ∈ pairSubBig ℂ A B r ∧ p.1 * Ft t - p.2 * Et t = 0}
                 add_mem' := fun {a b} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by
                   change (a.1 + b.1) * Ft t - (a.2 + b.2) * Et t = 0
                   rw [add_mul, add_mul, add_sub_add_comm, ha.2, hb.2, add_zero]⟩
                 zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
                 smul_mem' := fun c p hp => ⟨Submodule.smul_mem _ c hp.1, by
                   change (c • p.1) * Ft t - (c • p.2) * Et t = 0
                   rw [smul_mul_assoc, smul_mul_assoc, ← smul_sub, hp.2, smul_zero]⟩ } :
                Submodule ℂ _) :=
            { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
              invFun := fun y => ⟨⟨y.1, y.2.1⟩, Subtype.ext y.2.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          rw [← eK.finrank_eq]
          change Module.finrank ℂ ZsubU +
            Module.finrank ℂ (LinearMap.ker (phiBig hk hAB (Et t) (Ft t) (hEt_AP t) (hFt_Bu t))) =
            Module.finrank ℂ (pairSubBig ℂ A B r) at hrn
          omega
        have hRank_t : Module.finrank ℂ (LinearMap.range (omegaForm Pt Qt RsubU)) ≤
            Module.finrank ℂ (LinearMap.range (omegaForm (Et t) (Ft t) RsubU)) := by
          have hdet_t : ((Gram (Et t) (Ft t)).submatrix rRow rCol).det ≠ 0 := by
            have hsub : (Gram_poly.submatrix rRow rCol).map (Polynomial.evalRingHom t) =
                (Gram (Et t) (Ft t)).submatrix rRow rCol := by
              ext i j; exact congrFun (congrFun (hGram_eval t) (rRow i)) (rCol j)
            rw [← hsub, ← map_det']; exact hprk_t
          have hge := finrank_range_ge_of_submatrix_det_ne_zero _ rRow rCol hdet_t
          rw [hGram_rk] at hge
          exact (hmax_big Pt Qt hPt_AP hQt_Bu).trans hge
        have h53 := cfz_lemma53_block hCu (hEt_AP t) (hFt_Bu t) hPt_AP hQt_Bu hPtQt hPt_inv
          hPhi_dim_t hRank_t hXt_X hYt_Y hXtYt
        have htr0 : (Xt * Pt⁻¹ * Z).trace = 0 := h53 Z hZ
        have hadj : Pt.adjugate = Pt.det • Pt⁻¹ := by
          have h1 := Matrix.mul_adjugate Pt
          have h2 := congrArg (Pt⁻¹ * ·) h1
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPt_inv, Matrix.one_mul,
            Matrix.mul_smul, Matrix.mul_one] at h2
          exact h2
        have hfZ_ev : fZ.eval t = Pt.det * (Xt * Pt⁻¹ * Z).trace := by
          change (Polynomial.evalRingHom t) fZ = _
          dsimp only [fZ]
          rw [map_trace', map_mul', map_mul', map_adjugate']
          have hZmap : (Z.map Polynomial.C).map (Polynomial.evalRingHom t) = Z := by ext i j; simp
          rw [hZmap]
          change (Xt * Pt.adjugate * Z).trace = _
          rw [hadj, mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
        rw [hfZ_ev, htr0, mul_zero, zero_mul]
    have hfZ_mul0 : fZ * q_good = 0 := by
      by_contra hne
      obtain ⟨t, ht⟩ := polynomial_exists_eval_ne_zero _ hne
      exact ht (hprod_zero t)
    have hfZ0 : fZ = 0 := (mul_eq_zero.mp hfZ_mul0).resolve_right hq_good_ne
    -- Evaluate `fZ = 0` at `t = 0` and cancel the nonzero scalar!
    have hev0 := congrArg (Polynomial.evalRingHom (0 : ℂ)) hfZ0
    rw [map_zero] at hev0
    dsimp only [fZ] at hev0
    rw [map_trace', map_mul', map_mul', map_adjugate', hX0_eval, hP0_eval] at hev0
    have hZmap0 : (Z.map Polynomial.C).map (Polynomial.evalRingHom (0 : ℂ)) = Z := by ext i j; simp
    rw [hZmap0] at hev0
    have hcP_unit : IsUnit (c₀ • P).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero]
      exact mul_ne_zero (pow_ne_zero _ hc₀_ne) hP_inv.ne_zero
    have hadj0 : (c₀ • P).adjugate = ((c₀ • P).det * c₀⁻¹) • P⁻¹ := by
      have h1 := Matrix.mul_adjugate (c₀ • P)
      have h2 := congrArg ((c₀⁻¹ • P⁻¹) * ·) h1
      have hinv : (c₀⁻¹ • P⁻¹) * (c₀ • P) = 1 := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc₀_ne, one_smul,
          Matrix.nonsing_inv_mul _ hP_inv]
      rw [← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul] at h2
      exact h2
    rw [hadj0, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at hev0
    have hscalar_ne : δ.eval 0 * ((c₀ • P).det * c₀⁻¹) ≠ 0 :=
      mul_ne_zero hδ0 (mul_ne_zero hcP_unit.ne_zero (inv_ne_zero hc₀_ne))
    have hmul0 : (δ.eval 0 * ((c₀ • P).det * c₀⁻¹)) * (X * P⁻¹ * Z).trace = 0 := by
      rw [mul_assoc]; exact hev0
    exact (mul_eq_zero.mp hmul0).resolve_left hscalar_ne
  refine ⟨htrace_Zu, fun Z hZ => htrace_Zu Z fun α β hnot => hZ α β fun ⟨hC, hne⟩ => hnot ⟨?_, hne⟩⟩
  rcases hC with ⟨γ, h1, h2⟩ | ⟨γ, h1, h2⟩
  · exact Or.inl ⟨γ, h1, ⟨β.2.1, h2⟩⟩
  · exact Or.inr ⟨γ, ⟨β.2.1, h1⟩, h2⟩

/-- Non-trivial positive-kernel witness for Theorem A (`V = Fin 2`, `k = 2`, `r = 1` over `ℂ`):
with `A(i, j) ↔ i ≤ j`, `B_0(i, j) ↔ i = j`, `B_1(i, j) ↔ i ≤ j` (strictly distinct `B_0 ⊊ B_1`),
`N = Matrix.single (0, 1, 0) (1, 1, 0) 1`, `E = 1`, `F = 1 + N`, `P = 1 + N`, `Q = 1 + N + N`,
and nonzero kernel element `(X, Y) = (N, N) ∈ ker Φ_{E, F}` (`X ≠ 0`), every hypothesis of
`theoremA_deformation_lemma53` holds and directly invoking `theoremA_deformation_lemma53` yields
`X * P⁻¹ ∈ traceOrth ℂ (matSub ℂ (SuppZu A B))` and
`X * P⁻¹ ∈ traceOrth ℂ (matSub ℂ (SuppZ A B))`. -/
theorem theoremA_concrete_instance :
    let A : Fin 2 → Fin 2 → Prop := fun i j => i ≤ j
    let B : Fin 2 → Fin 2 → Fin 2 → Prop := fun t i j => if t = 0 then i = j else i ≤ j
    let hAB : CompatFamily A B :=
      ⟨fun _ => le_rfl,
       fun t i => by dsimp only [B]; split_ifs <;> simp,
       fun t i j hA hB => by
         dsimp only [B] at hB
         split_ifs at hB
         · exact hB.symm
         · exact le_antisymm hA hB⟩
    ∃ (E F P Q X Y : Matrix (Idx (Fin 2) 2 1) (Idx (Fin 2) 2 1) ℂ)
      (hE : E ∈ matSub ℂ (SuppAE A)) (hF : F ∈ matSub ℂ (SuppB B)),
      (∀ i t, IsUnit (diagBlockE E i t).det) ∧
      Function.Surjective (phiBig (r := 1) (by omega : 0 < 2) hAB E F
        (fun α β h => hE α β (fun h' => h h'.2))
        (fun α β h => hF α β (fun h' => h ⟨β.2.1, h'⟩))) ∧
      P ∈ matSub ℂ (SuppAP A) ∧ Q ∈ matSub ℂ (SuppB B) ∧
      P * F = Q * E ∧ IsUnit P.det ∧
      X ∈ matSub ℂ (SuppX A) ∧ Y ∈ matSub ℂ (SuppY B) ∧
      X * F - Y * E = 0 ∧ X ≠ 0 ∧
      X * P⁻¹ ∈ traceOrth ℂ (matSub ℂ (SuppZu (r := 1) A B)) ∧
      X * P⁻¹ ∈ traceOrth ℂ (matSub ℂ (SuppZ (r := 1) A B)) := by
  intro A B hAB
  let N : Matrix (Idx (Fin 2) 2 1) (Idx (Fin 2) 2 1) ℂ := Matrix.single (0, 1, 0) (1, 1, 0) 1
  let E : Matrix (Idx (Fin 2) 2 1) (Idx (Fin 2) 2 1) ℂ := 1
  let F : Matrix (Idx (Fin 2) 2 1) (Idx (Fin 2) 2 1) ℂ := 1 + N
  let P : Matrix (Idx (Fin 2) 2 1) (Idx (Fin 2) 2 1) ℂ := 1 + N
  let Q : Matrix (Idx (Fin 2) 2 1) (Idx (Fin 2) 2 1) ℂ := 1 + N + N
  let X : Matrix (Idx (Fin 2) 2 1) (Idx (Fin 2) 2 1) ℂ := N
  let Y : Matrix (Idx (Fin 2) 2 1) (Idx (Fin 2) 2 1) ℂ := N
  have hN_sq : N * N = 0 := by
    apply Matrix.ext
    intro α β
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun γ _ => ?_
    by_cases hγ : (1, 1, 0) = γ
    · subst hγ; simp [N, Matrix.single]
    · simp [N, Matrix.single, hγ]
  have hE : E ∈ matSub ℂ (SuppAE A) := by
    intro ⟨i, t₁, u₁⟩ ⟨j, t₂, u₂⟩ hnot
    by_cases hEq : (i, t₁, u₁) = (j, t₂, u₂)
    · rcases Prod.mk.inj hEq with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact (hnot ⟨rfl, le_rfl⟩).elim
    · exact Matrix.one_apply_ne hEq
  have h1_AP : (1 : Matrix (Idx (Fin 2) 2 1) (Idx (Fin 2) 2 1) ℂ) ∈ matSub ℂ (SuppAP A) :=
    fun α β h => hE α β (fun h' => h h'.2)
  have h1_B : (1 : Matrix (Idx (Fin 2) 2 1) (Idx (Fin 2) 2 1) ℂ) ∈ matSub ℂ (SuppB B) := by
    intro α β hnot
    by_cases hEq : α = β
    · subst hEq; exact (hnot (hAB.reflB α.2.1 α.1)).elim
    · exact Matrix.one_apply_ne hEq
  have hN_X : N ∈ matSub ℂ (SuppX A) := by
    intro α β hnot
    by_cases h : (0, 1, 0) = α ∧ (1, 1, 0) = β
    · rcases h with ⟨rfl, rfl⟩
      exact (hnot ⟨by decide, by decide⟩).elim
    · simp [N, Matrix.single, h]
  have hN_Y : N ∈ matSub ℂ (SuppY B) := by
    intro α β hnot
    by_cases h : (0, 1, 0) = α ∧ (1, 1, 0) = β
    · rcases h with ⟨rfl, rfl⟩
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      exact (hnot ⟨by simp [B, h10], by decide⟩).elim
    · simp [N, Matrix.single, h]
  have hN_AP : N ∈ matSub ℂ (SuppAP A) := fun α β h => hN_X α β (fun h' => h h'.1)
  have hN_B : N ∈ matSub ℂ (SuppB B) := fun α β h => hN_Y α β (fun h' => h h'.1)
  have hF : F ∈ matSub ℂ (SuppB B) := Submodule.add_mem _ h1_B hN_B
  have hP : P ∈ matSub ℂ (SuppAP A) := Submodule.add_mem _ h1_AP hN_AP
  have hQ : Q ∈ matSub ℂ (SuppB B) := Submodule.add_mem _ (Submodule.add_mem _ h1_B hN_B) hN_B
  have hdiag : ∀ i t, IsUnit (diagBlockE E i t).det := fun i t => by
    have h1 : diagBlockE E i t = 1 := by ext u v; simp [diagBlockE, E, Matrix.one_apply]
    rw [h1, Matrix.det_one]; exact isUnit_one
  have hPQ : P * F = Q * E := by
    simp only [P, F, Q, E, add_mul, mul_add, one_mul, mul_one, hN_sq, add_zero, add_assoc]
  have hP_inv : IsUnit P.det := by
    have hmul : P * (1 - N) = 1 := by
      simp only [P, add_mul, mul_sub, one_mul, mul_one, hN_sq]
      abel
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact ⟨⟨P.det, (1 - N).det, hdet, by rw [mul_comm, hdet]⟩, rfl⟩
  have hker : X * F - Y * E = 0 := by
    simp only [X, Y, F, E, mul_add, mul_one, hN_sq, add_zero, sub_self]
  have hX_ne : X ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 (0, 1, 0)) (1, 1, 0)
    simp [X, N, Matrix.single] at h1
  have hBu_le : ∀ i j : Fin 2, Bu B i j → i ≤ j := by
    rintro i j ⟨t, ht⟩
    dsimp only [B] at ht
    split_ifs at ht
    · exact le_of_eq ht
    · exact ht
  have hC_le : ∀ i j : Fin 2, CRel A (Bu B) i j → i ≤ j := by
    rintro i j (⟨γ, h1, h2⟩ | ⟨γ, h1, h2⟩)
    · exact le_trans h1 (hBu_le γ j h2)
    · exact le_trans (hBu_le i γ h1) h2
  have hBigSurj : Function.Surjective (phiBig (r := 1) (by omega : 0 < 2) hAB E F
      (fun α β h => hE α β (fun h' => h h'.2))
      (fun α β h => hF α β (fun h' => h ⟨β.2.1, h'⟩))) := by
    intro ⟨Z, hZ⟩
    have hZ_X : Z ∈ matSub ℂ (SuppX A) := fun α β hnot =>
      hZ α β (fun h => hnot ⟨hC_le α.1 β.1 h.1, h.2⟩)
    have hZN : Z * N = 0 := by
      apply Matrix.ext
      intro α β
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun γ _ => ?_
      by_cases hγ : (0, 1, 0) = γ
      · subst hγ
        have hnot : ¬ OffDiag A α.1 (0 : Fin 2) := fun ⟨hle, hne⟩ =>
          hne (Fin.le_zero_iff.mp hle)
        rw [hZ_X α (0, 1, 0) hnot, zero_mul]
      · simp [N, Matrix.single, hγ]
    refine ⟨⟨(Z, 0), hZ_X, Submodule.zero_mem _⟩, Subtype.ext ?_⟩
    change Z * F - 0 * E = Z
    dsimp only [F, E]
    rw [mul_add, mul_one, hZN, add_zero, zero_mul, sub_zero]
  have hThmA := theoremA_deformation_lemma53 (r := 1) (by omega : 0 < 2) hAB
    hE hF hdiag hBigSurj hP hQ hPQ hP_inv hN_X hN_Y hker
  exact ⟨E, F, P, Q, X, Y, hE, hF, hdiag, hBigSurj, hP, hQ, hPQ, hP_inv,
    hN_X, hN_Y, hker, hX_ne, hThmA.1, hThmA.2⟩

end DeformationTheoremA

end LeanCH.CFZ
