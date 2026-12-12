import checkpoints.direct_capstone.DirectCH.SliceNonedgeSPN

/-! # Non-Edge Thinning (`HasNonedgeThinning`, `NonedgeThinningVec`) & All-`q` Literal `CH` Reduction

Introduces and develops the **unit-capped non-edge thinning** strengthening of `NonedgeEnergy`
and `SliceNonedgeSPN` for all `q ≥ 3`:

1. **Primal (`HasNonedgeThinning q D`):** There exists a symmetric weight matrix `W` supported
   on non-edges with `0 ≤ W u z ≤ 1` such that for all signed `x : V → ℝ` and all `t : ℝ`,
   `0 ≤ q(q - 2) (∑_u (t - (Ax)_u)² - t²) + ∑_{u,z} W u z * x u * x z`.
2. **Primal Affine Equivalence (`hasNonedgeThinning_iff_affine`):** For `q ≥ 3`, equivalent to
   existence of symmetric `0 ≤ U ≤ (1 / (q(q - 2))) E` such that
   `∀ x, 1 ≤ ∑_u (1 - (Ax)_u)² + xᵀ U x` (the girth-energy invariant `γ*(D) ≤ 1 / (q(q - 2))`).
3. **Unconstrained Vector Dual (`NonedgeThinningVec q D`):** ZERO sign or non-edge alignment
   hypothesis on `v`:
   `∀ v t, 0 ≤ q(q - 2) (∑_{u,k} (t_k - (Av)_{uk})² - ∑_k t_k²) + ∑_{NE} max(⟨v_u, v_z⟩, 0)`.
   We prove `HasNonedgeThinning q D → NonedgeThinningVec q D`.
4. **Structural Closures & Base Cases:**
   - Out-closed subset & terminal-SCC reduction (`nonedgeThinningVec_of_outClosed`,
     `hasNonedgeThinning_of_outClosed`, `hasNonedgeThinning_of_strong`,
     `nonedgeThinningVec_of_strong`), hence reduction to strongly connected `q`-free digraphs.
   - 1-line sink, source, and transitive-tournament `T_n` closures.
   - Exact SOS closure of every tight directed cycle `C_{q+1}` (`q ≥ 3`) with `W = E`.
   - Exact zero-loss closure under arbitrary modular substitution `D₀[x₀ ← H]` for BOTH
     primal (`hasNonedgeThinning_subst`) and dual (`nonedgeThinningVec_subst`).
5. **Exact Identity & Full Literal `CH` Bridge:**
   `(q - 1) Φ_q(D, x, X) = ∑_u (X - x_u - q (Ax)_u)² + q K(D, x, X / q)`, giving
   `NonedgeThinningVec q D → SliceNonedgeSPN q D` and unconditional reductions
   `literal_CH_of_strong_nonedgeThinningVec` and `literal_CH_of_strong_hasNonedgeThinning`.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

/-- Symmetric non-edge indicator predicate: distinct and non-adjacent in both directions. -/
def isNonEdge {V : Type*} (D : V → V → Prop) (u z : V) : Prop :=
  u ≠ z ∧ ¬ D u z ∧ ¬ D z u

/-- Primal scalar non-edge thinning functional with symmetric thinning weights `W`:
    `q(q - 2) (∑_u (t - (Ax)_u)² - t²) + ∑_{u,z} W u z * (x u * x z)`. -/
def nonedgeThinningScalar {V : Type*} [Fintype V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (W : V → V → ℝ) (x : V → ℝ) (t : ℝ) : ℝ :=
  (q : ℝ) * ((q : ℝ) - 2) *
    ((∑ u : V, (t - ∑ z ∈ outN D u, x z) ^ 2) - t ^ 2) +
  ∑ u : V, ∑ z : V, W u z * (x u * x z)

/-- **Primal Unit-Capped Non-Edge Thinning (`HasNonedgeThinning q D`):**
    There exists a symmetric `0 ≤ W ≤ E` (supported on non-edges with entries in `[0, 1]`)
    such that `nonedgeThinningScalar q D W x t ≥ 0` for all signed `x` and all `t`. -/
def HasNonedgeThinning {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ W : V → V → ℝ,
    (∀ u z : V, W u z = W z u) ∧
    (∀ u z : V, 0 ≤ W u z) ∧
    (∀ u z : V, W u z ≤ if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then 1 else 0) ∧
    (∀ (x : V → ℝ) (t : ℝ), 0 ≤ nonedgeThinningScalar q D W x t)

/-- Unconstrained vector non-edge thinning energy (NO sign or non-edge alignment hypothesis on `v`):
    `q(q - 2) (∑_{u,k} (t_k - (Av)_{uk})² - ∑_k t_k²) + ∑_{NE} max(⟨v_u, v_z⟩, 0)`. -/
def nonedgeThinningEnergy {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) (t : ι → ℝ) : ℝ :=
  (q : ℝ) * ((q : ℝ) - 2) *
    ((∑ u : V, ∑ k : ι, (t k - ∑ z ∈ outN D u, v z k) ^ 2) - ∑ k : ι, (t k) ^ 2) +
  ∑ u : V, ∑ z : V,
    if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then max (∑ k : ι, v u k * v z k) 0 else 0

/-- **Unconstrained Vector Non-Edge Thinning (`NonedgeThinningVec q D`):**
    `nonedgeThinningEnergy q D v t ≥ 0` for ALL vector families `v` and ALL vector shifts `t`. -/
def NonedgeThinningVec {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : V → ι → ℝ) (t : ι → ℝ),
    0 ≤ nonedgeThinningEnergy q D v t

/-- **Primal → Unconstrained Vector Dual (`HasNonedgeThinning → NonedgeThinningVec`):**
    Any symmetric `0 ≤ W ≤ E` certifying `nonedgeThinningScalar ≥ 0` automatically certifies
    `nonedgeThinningEnergy ≥ 0` for every finite-dimensional vector family `v` and shift `t`,
    with zero sign or alignment assumptions on `v`. -/
theorem nonedgeThinningVec_of_primal {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {D : V → V → Prop} [DecidableRel D] (h : HasNonedgeThinning q D) :
    NonedgeThinningVec q D := by
  obtain ⟨W, _, hW_nn, hW_le, hW_psd⟩ := h
  intro ι _ v t
  have hsum_k : (0 : ℝ) ≤ ∑ k : ι, nonedgeThinningScalar q D W (fun u => v u k) (t k) :=
    Finset.sum_nonneg fun k _ => hW_psd (fun u => v u k) (t k)
  have hrew : (∑ k : ι, nonedgeThinningScalar q D W (fun u => v u k) (t k)) =
      (q : ℝ) * ((q : ℝ) - 2) *
        ((∑ u : V, ∑ k : ι, (t k - ∑ z ∈ outN D u, v z k) ^ 2) - ∑ k : ι, (t k) ^ 2) +
      ∑ u : V, ∑ z : V, W u z * (∑ k : ι, v u k * v z k) := by
    unfold nonedgeThinningScalar
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.mul_sum]
  have hcharge : (∑ u : V, ∑ z : V, W u z * (∑ k : ι, v u k * v z k)) ≤
      ∑ u : V, ∑ z : V,
        if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then max (∑ k : ι, v u k * v z k) 0 else 0 := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun z _ => ?_
    have h0 := hW_nn u z
    have h1 := hW_le u z
    by_cases hne : u ≠ z ∧ ¬ D u z ∧ ¬ D z u
    · rw [ite_eq_left hne] at h1 ⊢
      have hmax_ge : ∑ k : ι, v u k * v z k ≤ max (∑ k : ι, v u k * v z k) 0 := le_max_left _ _
      have hmax_nn : 0 ≤ max (∑ k : ι, v u k * v z k) 0 := le_max_right _ _
      calc W u z * (∑ k : ι, v u k * v z k)
          ≤ W u z * max (∑ k : ι, v u k * v z k) 0 := mul_le_mul_of_nonneg_left hmax_ge h0
        _ ≤ 1 * max (∑ k : ι, v u k * v z k) 0 := mul_le_mul_of_nonneg_right h1 hmax_nn
        _ = max (∑ k : ι, v u k * v z k) 0 := one_mul _
    · rw [ite_eq_right hne] at h1 ⊢
      have hW0 : W u z = 0 := le_antisymm h1 h0
      rw [hW0, zero_mul]
  unfold nonedgeThinningEnergy
  linarith

/-- **Primal Affine Equivalence (`HasNonedgeThinning q D ↔ γ*(D) ≤ 1 / (q(q - 2))`):**
    For every `q ≥ 3`, unit-capped non-edge thinning is equivalent to existence of a symmetric
    matrix `0 ≤ U ≤ (1 / (q(q - 2))) E` such that `∀ x, 1 ≤ ∑_u (1 - (Ax)_u)² + xᵀ U x`. -/
theorem hasNonedgeThinning_iff_affine {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hq : 3 ≤ q) (D : V → V → Prop) [DecidableRel D] :
    HasNonedgeThinning q D ↔
      ∃ U : V → V → ℝ,
        (∀ u z : V, U u z = U z u) ∧
        (∀ u z : V, 0 ≤ U u z) ∧
        (∀ u z : V, U u z ≤
          if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then 1 / ((q : ℝ) * ((q : ℝ) - 2)) else 0) ∧
        (∀ x : V → ℝ, 1 ≤ (∑ u : V, (1 - ∑ z ∈ outN D u, x z) ^ 2) +
          ∑ u : V, ∑ z : V, U u z * (x u * x z)) := by
  have hrho_pos : (0 : ℝ) < (q : ℝ) * ((q : ℝ) - 2) := by
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  set rho : ℝ := (q : ℝ) * ((q : ℝ) - 2)
  constructor
  · rintro ⟨W, hsym, hnn, hle, hpsd⟩
    refine ⟨fun u z => W u z / rho,
      fun u z => by dsimp only; rw [hsym u z],
      fun u z => div_nonneg (hnn u z) hrho_pos.le,
      fun u z => ?_, fun x => ?_⟩
    · dsimp only
      have h1 := hle u z
      by_cases hne : u ≠ z ∧ ¬ D u z ∧ ¬ D z u
      · rw [ite_eq_left hne] at h1 ⊢
        exact div_le_div_of_nonneg_right h1 hrho_pos.le
      · rw [ite_eq_right hne] at h1 ⊢
        have h0 : W u z = 0 := le_antisymm h1 (hnn u z)
        simp [h0]
    · have h1 := hpsd x 1
      unfold nonedgeThinningScalar at h1
      have hdiv : (∑ u : V, ∑ z : V, (W u z / rho) * (x u * x z)) =
          (∑ u : V, ∑ z : V, W u z * (x u * x z)) / rho := by
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [hdiv]
      have h1' : rho * (1 : ℝ) ≤ rho * ((∑ u : V, (1 - ∑ z ∈ outN D u, x z) ^ 2) +
          (∑ u : V, ∑ z : V, W u z * (x u * x z)) / rho) := by
        have hcancel : rho * ((∑ u : V, ∑ z : V, W u z * (x u * x z)) / rho) =
            ∑ u : V, ∑ z : V, W u z * (x u * x z) := mul_div_cancel₀ _ hrho_pos.ne'
        rw [mul_add, hcancel]
        change rho * 1 ≤ _
        linarith
      exact le_of_mul_le_mul_left h1' hrho_pos
  · rintro ⟨U, hsym, hnn, hle, haff⟩
    refine ⟨fun u z => rho * U u z,
      fun u z => by dsimp only; rw [hsym u z],
      fun u z => mul_nonneg hrho_pos.le (hnn u z),
      fun u z => ?_, fun x t => ?_⟩
    · dsimp only
      have h1 := hle u z
      by_cases hne : u ≠ z ∧ ¬ D u z ∧ ¬ D z u
      · rw [ite_eq_left hne] at h1 ⊢
        have hmul := mul_le_mul_of_nonneg_left h1 hrho_pos.le
        rwa [mul_one_div_cancel hrho_pos.ne'] at hmul
      · rw [ite_eq_right hne] at h1 ⊢
        have h0 : U u z = 0 := le_antisymm h1 (hnn u z)
        simp [h0]
    · unfold nonedgeThinningScalar
      have hWsum : ∀ y : V → ℝ,
          (∑ u : V, ∑ z : V, rho * U u z * (y u * y z)) =
            rho * (∑ u : V, ∑ z : V, U u z * (y u * y z)) := fun y => by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      by_cases ht : t = 0
      · subst ht
        simp only [zero_sub, neg_sq, zero_pow (by decide : 2 ≠ 0), sub_zero]
        rw [hWsum x, ← mul_add]
        refine mul_nonneg hrho_pos.le ?_
        -- If `Q := ∑ (Ax)_u² + xᵀ U x < 0`, testing `s • x` for large `s` contradicts `haff`
        set Q : ℝ := (∑ u : V, (∑ z ∈ outN D u, x z) ^ 2) +
            ∑ u : V, ∑ z : V, U u z * (x u * x z)
        set L : ℝ := ∑ u : V, ∑ z ∈ outN D u, x z
        by_contra hQ_neg
        push Not at hQ_neg
        have hQ_pos : 0 < -Q := by linarith
        set s : ℝ := max 1 ((|2 * L| + (Fintype.card V : ℝ) + 1) / (-Q))
        have hs_ge1 : 1 ≤ s := le_max_left _ _
        have hs_pos : 0 < s := by linarith
        have hs_ge : (|2 * L| + (Fintype.card V : ℝ) + 1) / (-Q) ≤ s := le_max_right _ _
        have htest := haff (fun u => s * x u)
        have hexp : (∑ u : V, (1 - ∑ z ∈ outN D u, s * x z) ^ 2) +
            (∑ u : V, ∑ z : V, U u z * ((s * x u) * (s * x z))) =
            (Fintype.card V : ℝ) - 2 * s * L + s ^ 2 * Q := by
          have hsq : ∀ u : V, (1 - ∑ z ∈ outN D u, s * x z) ^ 2 =
              1 - (2 * s) * (∑ z ∈ outN D u, x z) + s ^ 2 * (∑ z ∈ outN D u, x z) ^ 2 := fun u => by
            rw [← Finset.mul_sum]; ring
          have hU : (∑ u : V, ∑ z : V, U u z * ((s * x u) * (s * x z))) =
              s ^ 2 * (∑ u : V, ∑ z : V, U u z * (x u * x z)) := by
            have hpt : ∀ u z : V, U u z * ((s * x u) * (s * x z)) = s ^ 2 * (U u z * (x u * x z)) :=
              fun u z => by ring
            simp_rw [hpt, ← Finset.mul_sum]
          simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hU]
          dsimp only [Q, L]; ring
        rw [hexp] at htest
        have hsQ : |2 * L| + (Fintype.card V : ℝ) + 1 ≤ s * (-Q) :=
          (div_le_iff₀ hQ_pos).mp hs_ge
        have h2L : -(2 * L) ≤ |2 * L| := neg_le_abs _
        have hV_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
        have hstep : s ^ 2 * Q ≤ -s * (|2 * L| + (Fintype.card V : ℝ) + 1) := by nlinarith [hs_pos, hsQ]
        have hterm1 : -(2 * s * L) ≤ s * |2 * L| := by nlinarith [hs_pos, h2L]
        have hterm2 : (Fintype.card V : ℝ) + 1 ≤ s * ((Fintype.card V : ℝ) + 1) := by nlinarith [hs_ge1, hV_nn]
        linarith
      · have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht
        have htest := haff (fun u => x u / t)
        have hsq_scale : (∑ u : V, (t - ∑ z ∈ outN D u, x z) ^ 2) =
            t ^ 2 * (∑ u : V, (1 - ∑ z ∈ outN D u, x z / t) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_div]
          have h1 : t - ∑ z ∈ outN D u, x z = t * (1 - (∑ z ∈ outN D u, x z) / t) := by
            field_simp [ht]
          rw [h1, mul_pow]
        have hU_scale : (∑ u : V, ∑ z : V, U u z * (x u * x z)) =
            t ^ 2 * (∑ u : V, ∑ z : V, U u z * ((x u / t) * (x z / t))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          field_simp [ht]
        rw [hWsum x, hsq_scale, hU_scale]
        have hinner : 0 ≤ t ^ 2 * ((∑ u : V, (1 - ∑ z ∈ outN D u, x z / t) ^ 2) +
            (∑ u : V, ∑ z : V, U u z * ((x u / t) * (x z / t))) - 1) :=
          mul_nonneg ht2_pos.le (by linarith)
        have hrew : rho * (t ^ 2 * (∑ u : V, (1 - ∑ z ∈ outN D u, x z / t) ^ 2) - t ^ 2) +
            rho * (t ^ 2 * ∑ u : V, ∑ z : V, U u z * (x u / t * (x z / t))) =
            rho * (t ^ 2 * ((∑ u : V, (1 - ∑ z ∈ outN D u, x z / t) ^ 2) +
              (∑ u : V, ∑ z : V, U u z * (x u / t * (x z / t))) - 1)) := by ring
        rw [hrew]
        exact mul_nonneg hrho_pos.le hinner

/-- **Out-Closed Subset Monotonicity (Unconstrained Vector Dual):**
    If `S ⊆ V` is out-closed (`u ∈ S, D u z → z ∈ S`) and `2 ≤ q`, restricting `(v, t)` to `S`
    only decreases `nonedgeThinningEnergy`. -/
theorem nonedgeThinningEnergy_outClosed_le {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {q : ℕ} (hq : 2 ≤ q) (D : V → V → Prop) [DecidableRel D]
    (S : Finset V) (hclosed : ∀ u ∈ S, ∀ z, D u z → z ∈ S)
    (v : V → ι → ℝ) (t : ι → ℝ) :
    nonedgeThinningEnergy q (fun a b : {x // x ∈ S} => D a.1 b.1) (fun a => v a.1) t ≤
      nonedgeThinningEnergy q D v t := by
  let Ds : {x // x ∈ S} → {x // x ∈ S} → Prop := fun a b => D a.1 b.1
  have hrho_nn : (0 : ℝ) ≤ (q : ℝ) * ((q : ℝ) - 2) := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hout_eq : ∀ (a : {x // x ∈ S}) (k : ι),
      (∑ z ∈ outN Ds a, v z.1 k) = ∑ z ∈ outN D a.1, v z k := fun a k => by
    rw [sum_outN_eq Ds, sum_outN_eq D, Finset.univ_eq_attach,
      Finset.sum_attach (s := S) (f := fun z => if D a.1 z then v z k else 0)]
    refine Finset.sum_subset (Finset.subset_univ S) fun z _ hzS => ?_
    have hnot : ¬ D a.1 z := fun h => hzS (hclosed a.1 a.2 z h)
    simp [hnot]
  have hsq_le : (∑ a : {x // x ∈ S}, ∑ k : ι, (t k - ∑ z ∈ outN Ds a, v z.1 k) ^ 2) ≤
      ∑ u : V, ∑ k : ι, (t k - ∑ z ∈ outN D u, v z k) ^ 2 := by
    simp_rw [hout_eq]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (s := S) (f := fun u => ∑ k : ι, (t k - ∑ z ∈ outN D u, v z k) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hne_le : (∑ a : {x // x ∈ S}, ∑ b : {x // x ∈ S},
        if a ≠ b ∧ ¬ Ds a b ∧ ¬ Ds b a then max (∑ k : ι, v a.1 k * v b.1 k) 0 else 0) ≤
      ∑ u : V, ∑ z : V,
        if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then max (∑ k : ι, v u k * v z k) 0 else 0 := by
    have hrew_S : (∑ a : {x // x ∈ S}, ∑ b : {x // x ∈ S},
          if a ≠ b ∧ ¬ Ds a b ∧ ¬ Ds b a then max (∑ k : ι, v a.1 k * v b.1 k) 0 else 0) =
        ∑ u ∈ S, ∑ z ∈ S,
          if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then max (∑ k : ι, v u k * v z k) 0 else 0 := by
      have hinner : ∀ a : {x // x ∈ S},
          (∑ b : {x // x ∈ S},
            if a ≠ b ∧ ¬ Ds a b ∧ ¬ Ds b a then max (∑ k : ι, v a.1 k * v b.1 k) 0 else 0) =
          ∑ z ∈ S,
            if a.1 ≠ z ∧ ¬ D a.1 z ∧ ¬ D z a.1 then max (∑ k : ι, v a.1 k * v z k) 0 else 0 := by
        intro a
        have hcongr : (∑ b : {x // x ∈ S},
              if a ≠ b ∧ ¬ Ds a b ∧ ¬ Ds b a then max (∑ k : ι, v a.1 k * v b.1 k) 0 else 0) =
            ∑ b : {x // x ∈ S},
              if a.1 ≠ b.1 ∧ ¬ D a.1 b.1 ∧ ¬ D b.1 a.1 then max (∑ k : ι, v a.1 k * v b.1 k) 0 else 0 :=
          Finset.sum_congr rfl fun b _ => by
            have hne_iff : (a ≠ b ∧ ¬ Ds a b ∧ ¬ Ds b a) ↔ (a.1 ≠ b.1 ∧ ¬ D a.1 b.1 ∧ ¬ D b.1 a.1) :=
              and_congr (not_congr Subtype.ext_iff) Iff.rfl
            exact if_congr hne_iff rfl rfl
        rw [hcongr, Finset.univ_eq_attach,
          Finset.sum_attach (s := S) (f := fun z =>
            if a.1 ≠ z ∧ ¬ D a.1 z ∧ ¬ D z a.1 then max (∑ k : ι, v a.1 k * v z k) 0 else 0)]
      simp_rw [hinner]
      rw [Finset.univ_eq_attach, Finset.sum_attach (s := S) (f := fun u =>
        ∑ z ∈ S, if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then max (∑ k : ι, v u k * v z k) 0 else 0)]
    rw [hrew_S]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun u _ _ =>
      Finset.sum_nonneg fun z _ => by split_ifs <;> [exact le_max_right _ _; exact le_rfl])
    refine Finset.sum_le_sum fun u _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun z _ _ => by
        split_ifs <;> [exact le_max_right _ _; exact le_rfl]
  unfold nonedgeThinningEnergy
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hsq_le (∑ k : ι, (t k) ^ 2)) hrho_nn
  linarith

/-- **Out-Closed Subset Reduction (`NonedgeThinningVec`):**
    If any out-closed subset `S ⊆ V` satisfies `NonedgeThinningVec q`, then `D` does too. -/
theorem nonedgeThinningVec_of_outClosed {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) (D : V → V → Prop) [DecidableRel D]
    (S : Finset V) (hclosed : ∀ u ∈ S, ∀ z, D u z → z ∈ S)
    (hS : NonedgeThinningVec q (fun a b : {x // x ∈ S} => D a.1 b.1)) :
    NonedgeThinningVec q D :=
  fun ι _ v t => le_trans (hS ι (fun a => v a.1) t) (nonedgeThinningEnergy_outClosed_le hq D S hclosed v t)

/-- **Out-Closed Subset Reduction (`HasNonedgeThinning`):**
    Extending `W_S` by zero outside `S × S` lifts primal non-edge thinning from any out-closed
    subset `S` to the entire digraph `D`. -/
theorem hasNonedgeThinning_of_outClosed {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) (D : V → V → Prop) [DecidableRel D]
    (S : Finset V) (hclosed : ∀ u ∈ S, ∀ z, D u z → z ∈ S)
    (hS : HasNonedgeThinning q (fun a b : {x // x ∈ S} => D a.1 b.1)) :
    HasNonedgeThinning q D := by
  let Ds : {x // x ∈ S} → {x // x ∈ S} → Prop := fun a b => D a.1 b.1
  obtain ⟨Ws, hsym, hnn, hle, hpsd⟩ := hS
  have hrho_nn : (0 : ℝ) ≤ (q : ℝ) * ((q : ℝ) - 2) := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  let W : V → V → ℝ := fun u z =>
    if hu : u ∈ S then if hz : z ∈ S then Ws ⟨u, hu⟩ ⟨z, hz⟩ else 0 else 0
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro u z
    dsimp only [W]
    by_cases hu : u ∈ S <;> by_cases hz : z ∈ S <;> simp [hu, hz, hsym]
  · intro u z
    dsimp only [W]
    by_cases hu : u ∈ S <;> by_cases hz : z ∈ S <;> simp [hu, hz, hnn]
  · intro u z
    dsimp only [W]
    by_cases hu : u ∈ S
    · by_cases hz : z ∈ S
      · simp only [hu, hz, ↓reduceDIte]
        have h := hle ⟨u, hu⟩ ⟨z, hz⟩
        have hne_iff : ((⟨u, hu⟩ : {x // x ∈ S}) ≠ ⟨z, hz⟩ ∧ ¬ Ds ⟨u, hu⟩ ⟨z, hz⟩ ∧ ¬ Ds ⟨z, hz⟩ ⟨u, hu⟩) ↔
            (u ≠ z ∧ ¬ D u z ∧ ¬ D z u) := by simp [Ds, Subtype.ext_iff]
        simpa [hne_iff] using h
      · simp only [hu, hz, ↓reduceDIte]; split_ifs <;> norm_num
    · simp only [hu, ↓reduceDIte]; split_ifs <;> norm_num
  · intro x t
    have hout_eq : ∀ a : {x // x ∈ S}, (∑ z ∈ outN Ds a, x z.1) = ∑ z ∈ outN D a.1, x z := fun a => by
      rw [sum_outN_eq Ds, sum_outN_eq D, Finset.univ_eq_attach,
        Finset.sum_attach (s := S) (f := fun z => if D a.1 z then x z else 0)]
      refine Finset.sum_subset (Finset.subset_univ S) fun z _ hzS => ?_
      have hnot : ¬ D a.1 z := fun h => hzS (hclosed a.1 a.2 z h)
      simp [hnot]
    have hsq_le : (∑ a : {x // x ∈ S}, (t - ∑ z ∈ outN Ds a, x z.1) ^ 2) ≤
        ∑ u : V, (t - ∑ z ∈ outN D u, x z) ^ 2 := by
      simp_rw [hout_eq]
      rw [Finset.univ_eq_attach,
        Finset.sum_attach (s := S) (f := fun u => (t - ∑ z ∈ outN D u, x z) ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
    have hW_eq : (∑ u : V, ∑ z : V, W u z * (x u * x z)) =
        ∑ a : {x // x ∈ S}, ∑ b : {x // x ∈ S}, Ws a b * (x a.1 * x b.1) := by
      have hsub1 : (∑ u : V, ∑ z : V, W u z * (x u * x z)) =
          ∑ u ∈ S, ∑ z ∈ S, W u z * (x u * x z) := by
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun u _ huS =>
          Finset.sum_eq_zero fun z _ => by simp [W, huS])]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun z _ hzS => by simp [W, hu, hzS])]
      rw [hsub1]
      have hrev : (∑ a : {x // x ∈ S}, ∑ b : {x // x ∈ S}, Ws a b * (x a.1 * x b.1)) =
          ∑ u ∈ S, ∑ z ∈ S, W u z * (x u * x z) := by
        have hinner : ∀ a : {x // x ∈ S},
            (∑ b : {x // x ∈ S}, Ws a b * (x a.1 * x b.1)) =
            ∑ z ∈ S, W a.1 z * (x a.1 * x z) := fun a => by
          have hcongr : (∑ b : {x // x ∈ S}, Ws a b * (x a.1 * x b.1)) =
              ∑ b : {x // x ∈ S}, W a.1 b.1 * (x a.1 * x b.1) :=
            Finset.sum_congr rfl fun b _ => by simp [W, a.2, b.2]
          rw [hcongr, Finset.univ_eq_attach,
            Finset.sum_attach (s := S) (f := fun z => W a.1 z * (x a.1 * x z))]
        simp_rw [hinner]
        rw [Finset.univ_eq_attach,
          Finset.sum_attach (s := S) (f := fun u => ∑ z ∈ S, W u z * (x u * x z))]
      exact hrev.symm
    have hS0 := hpsd (fun a => x a.1) t
    unfold nonedgeThinningScalar at hS0 ⊢
    rw [hW_eq]
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hsq_le (t ^ 2)) hrho_nn
    linarith

/-- **Unconditional Sink Closure (`HasNonedgeThinning` with `W = 0`):**
    Every digraph with a sink `v₀` (`outN D v₀ = ∅`) satisfies `HasNonedgeThinning q D` for all `q ≥ 2`. -/
theorem hasNonedgeThinning_of_sink {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) (D : V → V → Prop) [DecidableRel D]
    (v₀ : V) (hsink : outN D v₀ = ∅) :
    HasNonedgeThinning q D := by
  have hrho_nn : (0 : ℝ) ≤ (q : ℝ) * ((q : ℝ) - 2) := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  refine ⟨fun _ _ => 0, fun _ _ => rfl, fun _ _ => le_rfl,
    fun _ _ => by split_ifs <;> norm_num, fun x t => ?_⟩
  unfold nonedgeThinningScalar
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  refine mul_nonneg hrho_nn ?_
  have hle : (t - ∑ z ∈ outN D v₀, x z) ^ 2 ≤ ∑ u : V, (t - ∑ z ∈ outN D u, x z) ^ 2 :=
    Finset.single_le_sum (f := fun u => (t - ∑ z ∈ outN D u, x z) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ v₀)
  rw [hsink, Finset.sum_empty, sub_zero] at hle
  linarith

/-- **Unconditional Transitive-Tournament Closure (`T_n`, `n ≥ 1`, All `q ≥ 2`):** -/
theorem hasNonedgeThinning_transitiveTournament {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    HasNonedgeThinning q (fun a b : Fin n => a < b) := by
  refine hasNonedgeThinning_of_sink hq (fun a b : Fin n => a < b) ⟨n - 1, by omega⟩ ?_
  ext j
  simp only [mem_outN, Fin.lt_def, Finset.notMem_empty, iff_false]
  omega

/-- **Unconditional Source-Deletion Reduction (`HasNonedgeThinning`):**
    If `s` is a source (`inN D s = ∅`), then `HasNonedgeThinning q` on `D - s` lifts to `D`. -/
theorem hasNonedgeThinning_of_source {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) (D : V → V → Prop) [DecidableRel D]
    (s : V) (hsrc : inN D s = ∅)
    (hsub : HasNonedgeThinning q (fun a b : {x // x ∈ Finset.univ.erase s} => D a.1 b.1)) :
    HasNonedgeThinning q D := by
  refine hasNonedgeThinning_of_outClosed hq D (Finset.univ.erase s) ?_ hsub
  intro u _ z huz
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ z⟩
  intro hzs
  subst hzs
  have hmem : u ∈ inN D z := mem_inN.mpr huz
  rw [hsrc] at hmem
  exact Finset.notMem_empty u hmem

/-- **Exact Tight-Cycle Closure (`C_{q+1}`, All `q ≥ 3`, with `W = E`):**
    Every directed `(q + 1)`-cycle satisfies `HasNonedgeThinning q` via the exact SOS identity
    `q(q - 2) (∑ (t - x_{i+1})² - t²) + xᵀ E x = q²(q - 2)(t - X/q)² + (q - 3)((q + 1)∑ x² - X²) + ∑ (x_i - x_{i+1})²`. -/
theorem hasNonedgeThinning_tightCycle {q : ℕ} (hq : 3 ≤ q) :
    HasNonedgeThinning q
      (fun i j : Fin (q + 1) => j.val = (i.val + 1) % (q + 1)) := by
  let C : Fin (q + 1) → Fin (q + 1) → Prop := fun i j => j.val = (i.val + 1) % (q + 1)
  let succF : Fin (q + 1) → Fin (q + 1) := fun i => ⟨(i.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩
  have hbij : Function.Bijective succF := by
    refine ⟨fun i j hij => ?_, fun j => ?_⟩
    · apply Fin.ext
      have hval : (i.val + 1) % (q + 1) = (j.val + 1) % (q + 1) := congrArg Fin.val hij
      have hi := i.isLt
      have hj := j.isLt
      by_cases hiq : i.val = q <;> by_cases hjq : j.val = q
      · omega
      · rw [hiq, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [hjq, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    · refine ⟨⟨(j.val + q) % (q + 1), Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
      change ((j.val + q) % (q + 1) + 1) % (q + 1) = j.val
      rw [Nat.mod_add_mod, show j.val + q + 1 = j.val + (q + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt j.isLt]
  have hout : ∀ i : Fin (q + 1), outN C i = {succF i} := fun i => by
    ext j
    simp only [mem_outN, C, Finset.mem_singleton, Fin.ext_iff, succF]
  have hirr : ∀ i : Fin (q + 1), ¬ C i i := fun i h => by
    have hi := i.isLt
    dsimp only [C] at h
    by_cases hiq : i.val = q
    · rw [hiq, Nat.mod_self] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  have hasym : ∀ i j : Fin (q + 1), C i j → ¬ C j i := fun i j h1 h2 => by
    have hi := i.isLt; have hj := j.isLt
    dsimp only [C] at h1 h2
    by_cases hiq : i.val = q <;> by_cases hjq : j.val = q
    · rw [hiq, Nat.mod_self] at h1; omega
    · rw [hiq, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
    · rw [hjq, Nat.mod_self] at h2; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h1 h2; omega
  refine ⟨fun i j => if i ≠ j ∧ ¬ C i j ∧ ¬ C j i then 1 else 0,
    fun i j => by
      dsimp only
      have hiff : (i ≠ j ∧ ¬ C i j ∧ ¬ C j i) ↔ (j ≠ i ∧ ¬ C j i ∧ ¬ C i j) := by tauto
      simp [hiff],
    fun _ _ => by dsimp only; split_ifs <;> norm_num,
    fun _ _ => le_rfl, fun x t => ?_⟩
  unfold nonedgeThinningScalar
  set X : ℝ := ∑ i : Fin (q + 1), x i
  set S2 : ℝ := ∑ i : Fin (q + 1), (x i) ^ 2
  have hsum_succ : (∑ i : Fin (q + 1), x (succF i)) = X :=
    Fintype.sum_bijective succF hbij _ _ fun _ => rfl
  have hsum_succ2 : (∑ i : Fin (q + 1), (x (succF i)) ^ 2) = S2 :=
    Fintype.sum_bijective succF hbij _ _ fun _ => rfl
  have hsq_sum : (∑ i : Fin (q + 1), (t - ∑ z ∈ outN C i, x z) ^ 2) =
      ((q : ℝ) + 1) * t ^ 2 - 2 * t * X + S2 := by
    have hterm : ∀ i : Fin (q + 1), (t - ∑ z ∈ outN C i, x z) ^ 2 =
        t ^ 2 - (2 * t) * x (succF i) + (x (succF i)) ^ 2 := fun i => by
      rw [hout i, Finset.sum_singleton]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_succ, hsum_succ2]
    push_cast; ring
  have hNE_sum : (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
        (if i ≠ j ∧ ¬ C i j ∧ ¬ C j i then (1 : ℝ) else 0) * (x i * x j)) =
      X ^ 2 - S2 - 2 * ∑ i : Fin (q + 1), x i * x (succF i) := by
    have hX2 : X ^ 2 = ∑ i : Fin (q + 1), ∑ j : Fin (q + 1), x i * x j := by
      dsimp only [X]; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    have hdiag : S2 = ∑ i : Fin (q + 1), ∑ j : Fin (q + 1), if i = j then x i * x j else 0 := by
      dsimp only [S2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hji; simp [hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have harc : (∑ i : Fin (q + 1), x i * x (succF i)) =
        ∑ i : Fin (q + 1), ∑ j : Fin (q + 1), if C i j then x i * x j else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      change x i * x (succF i) = ∑ j ∈ outN C i, x i * x j
      rw [hout i, Finset.sum_singleton]
    have harc_rev : (∑ i : Fin (q + 1), ∑ j : Fin (q + 1), if C j i then x i * x j else 0) =
        ∑ i : Fin (q + 1), ∑ j : Fin (q + 1), if C i j then x i * x j else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have hpart : ∀ i j : Fin (q + 1),
        x i * x j =
          (if i = j then x i * x j else 0) +
          (if C i j then x i * x j else 0) +
          (if C j i then x i * x j else 0) +
          (if i ≠ j ∧ ¬ C i j ∧ ¬ C j i then (1 : ℝ) else 0) * (x i * x j) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [hirr i]
      · by_cases hcij : C i j
        · simp [hij, hcij, hasym i j hcij]
        · by_cases hcji : C j i <;> simp [hij, hcij, hcji]
    have htot := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (q + 1)))) rfl fun i _ =>
      Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (q + 1)))) rfl fun j _ => hpart i j
    simp_rw [Finset.sum_add_distrib] at htot
    rw [hX2, hdiag, harc]
    linarith [harc_rev, htot]
  have hdiff_sq : (∑ i : Fin (q + 1), (x i - x (succF i)) ^ 2) =
      2 * S2 - 2 * ∑ i : Fin (q + 1), x i * x (succF i) := by
    have ht : ∀ i : Fin (q + 1), (x i - x (succF i)) ^ 2 =
        (x i) ^ 2 - 2 * (x i * x (succF i)) + (x (succF i)) ^ 2 := fun _ => by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_succ2]
    dsimp only [S2]; ring
  have hcs : X ^ 2 ≤ ((q : ℝ) + 1) * S2 := by
    have h := sq_sum_mul_le_sum_sq_mul_sum_sq (fun _ : Fin (q + 1) => (1 : ℝ)) x
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at h
    exact h
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hSOS : (q : ℝ) * ((q : ℝ) - 2) * (((q : ℝ) + 1) * t ^ 2 - 2 * t * X + S2 - t ^ 2) +
      (X ^ 2 - S2 - 2 * ∑ i : Fin (q + 1), x i * x (succF i)) =
      (q : ℝ) ^ 2 * ((q : ℝ) - 2) * (t - X / (q : ℝ)) ^ 2 +
      ((q : ℝ) - 3) * (((q : ℝ) + 1) * S2 - X ^ 2) +
      ∑ i : Fin (q + 1), (x i - x (succF i)) ^ 2 := by
    rw [hdiff_sq]
    field_simp [hq_pos.ne']
    ring
  rw [hsq_sum, hNE_sum, hSOS]
  have h1 : 0 ≤ (q : ℝ) ^ 2 * ((q : ℝ) - 2) * (t - X / (q : ℝ)) ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
  have h2 : 0 ≤ ((q : ℝ) - 3) * (((q : ℝ) + 1) * S2 - X ^ 2) := by nlinarith
  have h3 : 0 ≤ ∑ i : Fin (q + 1), (x i - x (succF i)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- **Exact Quadratic-Part Telescoping under Modular Substitution (`D₀[x₀ ← H]`):** -/
private lemma subst_quad_telescope {V₀ U : Type*} [Fintype V₀] [DecidableEq V₀]
    [Fintype U] [DecidableEq U]
    (D₀ : V₀ → V₀ → Prop) [DecidableRel D₀] (x₀ : V₀) (hirr_x₀ : ¬ D₀ x₀ x₀)
    (H : U → U → Prop) [DecidableRel H]
    (w : ({u : V₀ // u ≠ x₀} ⊕ U) → ℝ) (t : ℝ) :
    ((∑ z : {u : V₀ // u ≠ x₀} ⊕ U, (t - ∑ y ∈ outN (substAdj D₀ x₀ H) z, w y) ^ 2) - t ^ 2) =
      ((∑ u : V₀, (t - ∑ y ∈ outN D₀ u, substWeight x₀ w y) ^ 2) - t ^ 2) +
      ((∑ a : U, ((t - ∑ y ∈ outN D₀ x₀, substWeight x₀ w y) -
          ∑ b ∈ outN H a, w (Sum.inr b)) ^ 2) -
        (t - ∑ y ∈ outN D₀ x₀, substWeight x₀ w y) ^ 2) := by
  let D := substAdj D₀ x₀ H
  let w₀ := substWeight x₀ w
  let WH : ℝ := ∑ a : U, w (Sum.inr a)
  have hw₀_x : w₀ x₀ = WH := by simp [w₀, substWeight, WH]
  have hw₀_ne : ∀ u : {u : V₀ // u ≠ x₀}, w₀ u.1 = w (Sum.inl u) := fun u => by
    simp [w₀, substWeight, u.2]
  have hout_inl : ∀ u : {u : V₀ // u ≠ x₀},
      (∑ y ∈ outN D (Sum.inl u), w y) = ∑ y ∈ outN D₀ u.1, w₀ y := fun u => by
    rw [sum_outN_eq D, sum_outN_eq D₀, Fintype.sum_sum_type,
      ← sum_ne_add_at x₀ (fun v => if D₀ u.1 v then w₀ v else 0)]
    dsimp only [D, substAdj]
    congr 1
    · exact Finset.sum_congr rfl fun v _ => by rw [hw₀_ne v]
    · by_cases h : D₀ u.1 x₀
      · simp [h, hw₀_x, WH]
      · simp [h]
  have hout_inr : ∀ a : U,
      (∑ y ∈ outN D (Sum.inr a), w y) =
        (∑ y ∈ outN D₀ x₀, w₀ y) + ∑ b ∈ outN H a, w (Sum.inr b) := fun a => by
    rw [sum_outN_eq D, sum_outN_eq D₀, sum_outN_eq H, Fintype.sum_sum_type,
      ← sum_ne_add_at x₀ (fun v => if D₀ x₀ v then w₀ v else 0)]
    dsimp only [D, substAdj]
    simp only [hirr_x₀, ↓reduceIte, add_zero]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by rw [hw₀_ne v]
  rw [Fintype.sum_sum_type,
    ← sum_ne_add_at x₀ (fun u => (t - ∑ y ∈ outN D₀ u, w₀ y) ^ 2)]
  have h1 : (∑ u : {u : V₀ // u ≠ x₀}, (t - ∑ y ∈ outN D (Sum.inl u), w y) ^ 2) =
      ∑ u : {u : V₀ // u ≠ x₀}, (t - ∑ y ∈ outN D₀ u.1, w₀ y) ^ 2 :=
    Finset.sum_congr rfl fun u _ => by rw [hout_inl u]
  have h2 : (∑ a : U, (t - ∑ y ∈ outN D (Sum.inr a), w y) ^ 2) =
      ∑ a : U, ((t - ∑ y ∈ outN D₀ x₀, w₀ y) - ∑ b ∈ outN H a, w (Sum.inr b)) ^ 2 :=
    Finset.sum_congr rfl fun a _ => by rw [hout_inr a]; ring
  rw [h1, h2]
  ring

/-- Helper: subadditivity of `max (·) 0` over any finite sum. -/
private lemma max_sum_zero_le {α : Type*} (s : Finset α) (f : α → ℝ) :
    max (∑ a ∈ s, f a) 0 ≤ ∑ a ∈ s, max (f a) 0 := by
  refine max_le ?_ ?_
  · exact Finset.sum_le_sum fun a _ => le_max_left (f a) 0
  · exact Finset.sum_nonneg fun a _ => le_max_right (f a) 0

/-- **Exact Modular Substitution Closure (`NonedgeThinningVec`):**
    If `D₀` (loopless at `x₀`) and `H` satisfy `NonedgeThinningVec q`, then `D₀[x₀ ← H]` does too. -/
theorem nonedgeThinningVec_subst {V₀ U : Type*} [Fintype V₀] [DecidableEq V₀]
    [Fintype U] [DecidableEq U] {q : ℕ}
    (D₀ : V₀ → V₀ → Prop) [DecidableRel D₀] (x₀ : V₀) (hirr_x₀ : ¬ D₀ x₀ x₀)
    (H : U → U → Prop) [DecidableRel H]
    (hD₀ : NonedgeThinningVec q D₀) (hH : NonedgeThinningVec q H) :
    NonedgeThinningVec q (substAdj D₀ x₀ H) := by
  intro ι _ v t
  let D := substAdj D₀ x₀ H
  let v₀ : V₀ → ι → ℝ := fun u k => substWeight x₀ (fun z => v z k) u
  let vH : U → ι → ℝ := fun a k => v (Sum.inr a) k
  let tH : ι → ℝ := fun k => t k - ∑ y ∈ outN D₀ x₀, v₀ y k
  have h0 := hD₀ ι v₀ t
  have h1 := hH ι vH tH
  -- Quadratic part telescopes identically on every coordinate `k`
  have hquad :
      ((∑ z : {u : V₀ // u ≠ x₀} ⊕ U, ∑ k : ι, (t k - ∑ y ∈ outN D z, v y k) ^ 2) - ∑ k : ι, (t k) ^ 2) =
      ((∑ u : V₀, ∑ k : ι, (t k - ∑ y ∈ outN D₀ u, v₀ y k) ^ 2) - ∑ k : ι, (t k) ^ 2) +
      ((∑ a : U, ∑ k : ι, (tH k - ∑ b ∈ outN H a, vH b k) ^ 2) - ∑ k : ι, (tH k) ^ 2) := by
    rw [Finset.sum_comm (f := fun z k => (t k - ∑ y ∈ outN D z, v y k) ^ 2),
      Finset.sum_comm (f := fun u k => (t k - ∑ y ∈ outN D₀ u, v₀ y k) ^ 2),
      Finset.sum_comm (f := fun a k => (tH k - ∑ b ∈ outN H a, vH b k) ^ 2)]
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ =>
      subst_quad_telescope D₀ x₀ hirr_x₀ H (fun z => v z k) (t k)
  -- Non-edge max(⟨·,·⟩, 0) part is superadditive by convexity of `max(·, 0)`
  have hv₀_ne : ∀ (u : {u : V₀ // u ≠ x₀}) (k : ι), v₀ u.1 k = v (Sum.inl u) k := fun u k => by
    simp [v₀, substWeight, u.2]
  have hv₀_x : ∀ k : ι, v₀ x₀ k = ∑ a : U, v (Sum.inr a) k := fun k => by
    simp [v₀, substWeight]
  have hcross_l : ∀ u : {u : V₀ // u ≠ x₀},
      (if u.1 ≠ x₀ ∧ ¬ D₀ u.1 x₀ ∧ ¬ D₀ x₀ u.1 then max (∑ k : ι, v₀ u.1 k * v₀ x₀ k) 0 else 0) ≤
      ∑ a : U, if (Sum.inl u : {u : V₀ // u ≠ x₀} ⊕ U) ≠ Sum.inr a ∧
          ¬ D (Sum.inl u) (Sum.inr a) ∧ ¬ D (Sum.inr a) (Sum.inl u)
        then max (∑ k : ι, v (Sum.inl u) k * v (Sum.inr a) k) 0 else 0 := by
    intro u
    by_cases hne : u.1 ≠ x₀ ∧ ¬ D₀ u.1 x₀ ∧ ¬ D₀ x₀ u.1
    · rw [ite_eq_left hne]
      have hcond : ∀ a : U, ((Sum.inl u : {u : V₀ // u ≠ x₀} ⊕ U) ≠ Sum.inr a ∧
          ¬ D (Sum.inl u) (Sum.inr a) ∧ ¬ D (Sum.inr a) (Sum.inl u)) := fun a =>
        ⟨by simp, hne.2.1, hne.2.2⟩
      have hrew : (∑ a : U, if (Sum.inl u : {u : V₀ // u ≠ x₀} ⊕ U) ≠ Sum.inr a ∧
            ¬ D (Sum.inl u) (Sum.inr a) ∧ ¬ D (Sum.inr a) (Sum.inl u)
          then max (∑ k : ι, v (Sum.inl u) k * v (Sum.inr a) k) 0 else 0) =
          ∑ a : U, max (∑ k : ι, v (Sum.inl u) k * v (Sum.inr a) k) 0 :=
        Finset.sum_congr rfl fun a _ => ite_eq_left (hcond a)
      rw [hrew]
      have hdot : (∑ k : ι, v₀ u.1 k * v₀ x₀ k) =
          ∑ a : U, ∑ k : ι, v (Sum.inl u) k * v (Sum.inr a) k := by
        simp_rw [hv₀_ne u, hv₀_x, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hdot]
      exact max_sum_zero_le Finset.univ _
    · rw [ite_eq_right hne]
      exact Finset.sum_nonneg fun a _ => by split_ifs <;> [exact le_max_right _ _; exact le_rfl]
  have hcross_r : ∀ z : {u : V₀ // u ≠ x₀},
      (if x₀ ≠ z.1 ∧ ¬ D₀ x₀ z.1 ∧ ¬ D₀ z.1 x₀ then max (∑ k : ι, v₀ x₀ k * v₀ z.1 k) 0 else 0) ≤
      ∑ a : U, if (Sum.inr a : {u : V₀ // u ≠ x₀} ⊕ U) ≠ Sum.inl z ∧
          ¬ D (Sum.inr a) (Sum.inl z) ∧ ¬ D (Sum.inl z) (Sum.inr a)
        then max (∑ k : ι, v (Sum.inr a) k * v (Sum.inl z) k) 0 else 0 := by
    intro z
    by_cases hne : x₀ ≠ z.1 ∧ ¬ D₀ x₀ z.1 ∧ ¬ D₀ z.1 x₀
    · rw [ite_eq_left hne]
      have hcond : ∀ a : U, ((Sum.inr a : {u : V₀ // u ≠ x₀} ⊕ U) ≠ Sum.inl z ∧
          ¬ D (Sum.inr a) (Sum.inl z) ∧ ¬ D (Sum.inl z) (Sum.inr a)) := fun a =>
        ⟨by simp, hne.2.1, hne.2.2⟩
      have hrew : (∑ a : U, if (Sum.inr a : {u : V₀ // u ≠ x₀} ⊕ U) ≠ Sum.inl z ∧
            ¬ D (Sum.inr a) (Sum.inl z) ∧ ¬ D (Sum.inl z) (Sum.inr a)
          then max (∑ k : ι, v (Sum.inr a) k * v (Sum.inl z) k) 0 else 0) =
          ∑ a : U, max (∑ k : ι, v (Sum.inr a) k * v (Sum.inl z) k) 0 :=
        Finset.sum_congr rfl fun a _ => ite_eq_left (hcond a)
      rw [hrew]
      have hdot : (∑ k : ι, v₀ x₀ k * v₀ z.1 k) =
          ∑ a : U, ∑ k : ι, v (Sum.inr a) k * v (Sum.inl z) k := by
        simp_rw [hv₀_ne z, hv₀_x, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hdot]
      exact max_sum_zero_le Finset.univ _
    · rw [ite_eq_right hne]
      exact Finset.sum_nonneg fun a _ => by split_ifs <;> [exact le_max_right _ _; exact le_rfl]
  have hne_ge :
      (∑ u : V₀, ∑ z : V₀, if u ≠ z ∧ ¬ D₀ u z ∧ ¬ D₀ z u then max (∑ k : ι, v₀ u k * v₀ z k) 0 else 0) +
      (∑ a : U, ∑ b : U, if a ≠ b ∧ ¬ H a b ∧ ¬ H b a then max (∑ k : ι, vH a k * vH b k) 0 else 0) ≤
      ∑ p : {u : V₀ // u ≠ x₀} ⊕ U, ∑ r : {u : V₀ // u ≠ x₀} ⊕ U,
        if p ≠ r ∧ ¬ D p r ∧ ¬ D r p then max (∑ k : ι, v p k * v r k) 0 else 0 := by
    have hsplitD :
        (∑ p : {u : V₀ // u ≠ x₀} ⊕ U, ∑ r : {u : V₀ // u ≠ x₀} ⊕ U,
          if p ≠ r ∧ ¬ D p r ∧ ¬ D r p then max (∑ k : ι, v p k * v r k) 0 else 0) =
        (∑ u : {u : V₀ // u ≠ x₀}, ∑ z : {u : V₀ // u ≠ x₀},
          if u.1 ≠ z.1 ∧ ¬ D₀ u.1 z.1 ∧ ¬ D₀ z.1 u.1 then max (∑ k : ι, v₀ u.1 k * v₀ z.1 k) 0 else 0) +
        (∑ u : {u : V₀ // u ≠ x₀}, ∑ a : U,
          if (Sum.inl u : {u : V₀ // u ≠ x₀} ⊕ U) ≠ Sum.inr a ∧
              ¬ D (Sum.inl u) (Sum.inr a) ∧ ¬ D (Sum.inr a) (Sum.inl u)
            then max (∑ k : ι, v (Sum.inl u) k * v (Sum.inr a) k) 0 else 0) +
        (∑ z : {u : V₀ // u ≠ x₀}, ∑ a : U,
          if (Sum.inr a : {u : V₀ // u ≠ x₀} ⊕ U) ≠ Sum.inl z ∧
              ¬ D (Sum.inr a) (Sum.inl z) ∧ ¬ D (Sum.inl z) (Sum.inr a)
            then max (∑ k : ι, v (Sum.inr a) k * v (Sum.inl z) k) 0 else 0) +
        (∑ a : U, ∑ b : U,
          if a ≠ b ∧ ¬ H a b ∧ ¬ H b a then max (∑ k : ι, vH a k * vH b k) 0 else 0) := by
      rw [Fintype.sum_sum_type]
      simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
      have hll : (∑ u : {u : V₀ // u ≠ x₀}, ∑ z : {u : V₀ // u ≠ x₀},
            if (Sum.inl u : {u : V₀ // u ≠ x₀} ⊕ U) ≠ Sum.inl z ∧
                ¬ D (Sum.inl u) (Sum.inl z) ∧ ¬ D (Sum.inl z) (Sum.inl u)
              then max (∑ k : ι, v (Sum.inl u) k * v (Sum.inl z) k) 0 else 0) =
          ∑ u : {u : V₀ // u ≠ x₀}, ∑ z : {u : V₀ // u ≠ x₀},
            if u.1 ≠ z.1 ∧ ¬ D₀ u.1 z.1 ∧ ¬ D₀ z.1 u.1
              then max (∑ k : ι, v₀ u.1 k * v₀ z.1 k) 0 else 0 := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
        have hiff : ((Sum.inl u : {u : V₀ // u ≠ x₀} ⊕ U) ≠ Sum.inl z ∧
            ¬ D (Sum.inl u) (Sum.inl z) ∧ ¬ D (Sum.inl z) (Sum.inl u)) ↔
            (u.1 ≠ z.1 ∧ ¬ D₀ u.1 z.1 ∧ ¬ D₀ z.1 u.1) := by
          simp [D, substAdj, Subtype.ext_iff]
        simp_rw [hv₀_ne u, hv₀_ne z, hiff]
      have hrr : (∑ a : U, ∑ b : U,
            if (Sum.inr a : {u : V₀ // u ≠ x₀} ⊕ U) ≠ Sum.inr b ∧
                ¬ D (Sum.inr a) (Sum.inr b) ∧ ¬ D (Sum.inr b) (Sum.inr a)
              then max (∑ k : ι, v (Sum.inr a) k * v (Sum.inr b) k) 0 else 0) =
          ∑ a : U, ∑ b : U,
            if a ≠ b ∧ ¬ H a b ∧ ¬ H b a then max (∑ k : ι, vH a k * vH b k) 0 else 0 := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hiff : ((Sum.inr a : {u : V₀ // u ≠ x₀} ⊕ U) ≠ Sum.inr b ∧
            ¬ D (Sum.inr a) (Sum.inr b) ∧ ¬ D (Sum.inr b) (Sum.inr a)) ↔
            (a ≠ b ∧ ¬ H a b ∧ ¬ H b a) := by
          simp [D, substAdj]
        simp only [hiff, vH]
      rw [hll, hrr, Finset.sum_comm (f := fun a z =>
        if (Sum.inr a : {u : V₀ // u ≠ x₀} ⊕ U) ≠ Sum.inl z ∧
            ¬ D (Sum.inr a) (Sum.inl z) ∧ ¬ D (Sum.inl z) (Sum.inr a)
          then max (∑ k : ι, v (Sum.inr a) k * v (Sum.inl z) k) 0 else 0)]
      ring
    have hsplitD₀ :
        (∑ u : V₀, ∑ z : V₀, if u ≠ z ∧ ¬ D₀ u z ∧ ¬ D₀ z u then max (∑ k : ι, v₀ u k * v₀ z k) 0 else 0) =
        (∑ u : {u : V₀ // u ≠ x₀}, ∑ z : {u : V₀ // u ≠ x₀},
          if u.1 ≠ z.1 ∧ ¬ D₀ u.1 z.1 ∧ ¬ D₀ z.1 u.1 then max (∑ k : ι, v₀ u.1 k * v₀ z.1 k) 0 else 0) +
        (∑ u : {u : V₀ // u ≠ x₀},
          if u.1 ≠ x₀ ∧ ¬ D₀ u.1 x₀ ∧ ¬ D₀ x₀ u.1 then max (∑ k : ι, v₀ u.1 k * v₀ x₀ k) 0 else 0) +
        (∑ z : {u : V₀ // u ≠ x₀},
          if x₀ ≠ z.1 ∧ ¬ D₀ x₀ z.1 ∧ ¬ D₀ z.1 x₀ then max (∑ k : ι, v₀ x₀ k * v₀ z.1 k) 0 else 0) := by
      rw [← sum_ne_add_at x₀]
      simp_rw [← sum_ne_add_at x₀ (fun z =>
        if _ ≠ z ∧ ¬ D₀ _ z ∧ ¬ D₀ z _ then max (∑ k : ι, v₀ _ k * v₀ z k) 0 else 0)]
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero, Finset.sum_add_distrib]
    rw [hsplitD, hsplitD₀]
    have hcl := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hcross_l u
    have hcr := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hcross_r z
    linarith
  unfold nonedgeThinningEnergy at h0 h1 ⊢
  rw [hquad, mul_add]
  linarith

/-- **Exact Modular Substitution Closure (`HasNonedgeThinning` — Explicit Primal `W`-Copying):**
    If `D₀` (loopless at `x₀`) and `H` satisfy `HasNonedgeThinning q`, then `D₀[x₀ ← H]` does too,
    with exact zero-loss weight copying `W_D` inherited from `W₀` and `W_H`. -/
theorem hasNonedgeThinning_subst {V₀ U : Type*} [Fintype V₀] [DecidableEq V₀]
    [Fintype U] [DecidableEq U] {q : ℕ}
    (D₀ : V₀ → V₀ → Prop) [DecidableRel D₀] (x₀ : V₀) (hirr_x₀ : ¬ D₀ x₀ x₀)
    (H : U → U → Prop) [DecidableRel H]
    (hD₀ : HasNonedgeThinning q D₀) (hH : HasNonedgeThinning q H) :
    HasNonedgeThinning q (substAdj D₀ x₀ H) := by
  obtain ⟨W₀, hsym₀, hnn₀, hle₀, hpsd₀⟩ := hD₀
  obtain ⟨WH, hsymH, hnnH, hleH, hpsdH⟩ := hH
  let D := substAdj D₀ x₀ H
  let W : ({u : V₀ // u ≠ x₀} ⊕ U) → ({u : V₀ // u ≠ x₀} ⊕ U) → ℝ
    | Sum.inl u, Sum.inl v => W₀ u.1 v.1
    | Sum.inl u, Sum.inr _ => W₀ u.1 x₀
    | Sum.inr _, Sum.inl v => W₀ x₀ v.1
    | Sum.inr a, Sum.inr b => WH a b
  have hW₀_diag : W₀ x₀ x₀ = 0 := by
    have h1 := hle₀ x₀ x₀
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte] at h1
    exact le_antisymm h1 (hnn₀ x₀ x₀)
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro p r
    cases p <;> cases r <;> dsimp only [W]
    · exact hsym₀ _ _
    · exact hsym₀ _ _
    · exact hsym₀ _ _
    · exact hsymH _ _
  · intro p r
    cases p <;> cases r <;> dsimp only [W]
    · exact hnn₀ _ _
    · exact hnn₀ _ _
    · exact hnn₀ _ _
    · exact hnnH _ _
  · intro p r
    cases p with
    | inl u =>
      cases r with
      | inl v =>
        dsimp only [W]
        have h1 := hle₀ u.1 v.1
        split_ifs at h1 ⊢ with hA hB hB
        · exact h1
        · exact absurd ⟨fun h => hA.1 (congrArg Sum.inl (Subtype.ext h)), hA.2.1, hA.2.2⟩ hB
        · exact absurd ⟨fun h => hB.1 (congrArg Subtype.val (Sum.inl.inj h)), hB.2.1, hB.2.2⟩ hA
        · exact h1
      | inr b =>
        dsimp only [W]
        have h1 := hle₀ u.1 x₀
        split_ifs at h1 ⊢ with hA hB hB
        · exact h1
        · exact absurd ⟨u.2, hA.2.1, hA.2.2⟩ hB
        · exact absurd ⟨by simp, hB.2.1, hB.2.2⟩ hA
        · exact h1
    | inr a =>
      cases r with
      | inl v =>
        dsimp only [W]
        have h1 := hle₀ x₀ v.1
        split_ifs at h1 ⊢ with hA hB hB
        · exact h1
        · exact absurd ⟨v.2.symm, hA.2.1, hA.2.2⟩ hB
        · exact absurd ⟨by simp, hB.2.1, hB.2.2⟩ hA
        · exact h1
      | inr b =>
        dsimp only [W]
        have h1 := hleH a b
        split_ifs at h1 ⊢ with hA hB hB
        · exact h1
        · exact absurd ⟨fun h => hA.1 (congrArg Sum.inr h), hA.2.1, hA.2.2⟩ hB
        · exact absurd ⟨fun h => hB.1 (Sum.inr.inj h), hB.2.1, hB.2.2⟩ hA
        · exact h1
  · intro x t
    let x₀_w : V₀ → ℝ := substWeight x₀ x
    let xH : U → ℝ := fun a => x (Sum.inr a)
    let tH : ℝ := t - ∑ y ∈ outN D₀ x₀, x₀_w y
    have hx₀_ne : ∀ u : {u : V₀ // u ≠ x₀}, x₀_w u.1 = x (Sum.inl u) := fun u => by
      simp [x₀_w, substWeight, u.2]
    have hx₀_at : x₀_w x₀ = ∑ a : U, xH a := by simp [x₀_w, substWeight, xH]
    have hW_split :
        (∑ p : {u : V₀ // u ≠ x₀} ⊕ U, ∑ r : {u : V₀ // u ≠ x₀} ⊕ U, W p r * (x p * x r)) =
        (∑ u : V₀, ∑ v : V₀, W₀ u v * (x₀_w u * x₀_w v)) +
        (∑ a : U, ∑ b : U, WH a b * (xH a * xH b)) := by
      rw [Fintype.sum_sum_type]
      simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
      dsimp only [W]
      have h0_split : (∑ u : V₀, ∑ v : V₀, W₀ u v * (x₀_w u * x₀_w v)) =
          (∑ u : {u : V₀ // u ≠ x₀}, ∑ v : {u : V₀ // u ≠ x₀}, W₀ u.1 v.1 * (x (Sum.inl u) * x (Sum.inl v))) +
          (∑ u : {u : V₀ // u ≠ x₀}, W₀ u.1 x₀ * (x (Sum.inl u) * ∑ b : U, xH b)) +
          (∑ v : {u : V₀ // u ≠ x₀}, W₀ x₀ v.1 * ((∑ a : U, xH a) * x (Sum.inl v))) := by
        rw [← sum_ne_add_at x₀]
        simp_rw [← sum_ne_add_at x₀ (fun v => W₀ _ v * (x₀_w _ * x₀_w v))]
        rw [hW₀_diag, zero_mul, add_zero, Finset.sum_add_distrib]
        simp_rw [hx₀_ne, hx₀_at]
      have hlr : (∑ u : {u : V₀ // u ≠ x₀}, ∑ b : U, W₀ u.1 x₀ * (x (Sum.inl u) * x (Sum.inr b))) =
          ∑ u : {u : V₀ // u ≠ x₀}, W₀ u.1 x₀ * (x (Sum.inl u) * ∑ b : U, xH b) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        simp_rw [← mul_assoc, ← Finset.mul_sum]; ring
      have hrl : (∑ a : U, ∑ v : {u : V₀ // u ≠ x₀}, W₀ x₀ v.1 * (x (Sum.inr a) * x (Sum.inl v))) =
          ∑ v : {u : V₀ // u ≠ x₀}, W₀ x₀ v.1 * ((∑ a : U, xH a) * x (Sum.inl v)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp_rw [show ∀ a : U, W₀ x₀ v.1 * (x (Sum.inr a) * x (Sum.inl v)) =
          (W₀ x₀ v.1 * x (Sum.inl v)) * xH a by intro a; dsimp only [xH]; ring, ← Finset.mul_sum]
        ring
      rw [h0_split, hlr, hrl]
      dsimp only [xH]
      ring
    have h0 := hpsd₀ x₀_w t
    have h1 := hpsdH xH tH
    unfold nonedgeThinningScalar at h0 h1 ⊢
    rw [subst_quad_telescope D₀ x₀ hirr_x₀ H x t, mul_add, hW_split]
    linarith

/-- **Exact 1-Line Algebraic Bridge (`NonedgeThinningVec q D → SliceNonedgeSPN q D`):**
    For EVERY oriented graph `D` (`IsQFree D 2`) and EVERY `q ≥ 3`,
    `(q - 1) Φ_q(D, v, V) = ∑_{u,k} (V_k - v_{uk} - q (Av)_{uk})² + q · nonedgeThinningEnergy q D v (V / q)`
    whenever `⟨v_u, v_z⟩ ≥ 0` on every non-edge. -/
theorem sliceNonedgeSPN_of_nonedgeThinningVec {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (hthin : NonedgeThinningVec q D) :
    SliceNonedgeSPN q D := by
  intro ι _ v hne
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  let t : ι → ℝ := fun k => (∑ x : V, v x k) / (q : ℝ)
  have ht_eval := hthin ι v t
  have hpid := vectorNormUsq_parametric_identity q D hf 1 v
  -- When `⟨v_u, v_z⟩ ≥ 0` on non-edges, `max(⟨v_u, v_z⟩, 0) = ⟨v_u, v_z⟩`
  have hmax_eq : (∑ u : V, ∑ z : V,
        if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then max (∑ k : ι, v u k * v z k) 0 else 0) =
      ∑ u : V, ∑ z : V,
        if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then ∑ k : ι, v u k * v z k else 0 := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
    split_ifs with h
    · exact max_eq_left (hne u z h.1 h.2.1 h.2.2)
    · rfl
  -- Scale `(t k - (Av)_{uk})²` by `q²`
  have hscale_sq : (q : ℝ) ^ 2 * (∑ u : V, ∑ k : ι, (t k - ∑ z ∈ outN D u, v z k) ^ 2) =
      ∑ u : V, ∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [t]
    field_simp [hq_pos.ne']
  have hscale_t : (q : ℝ) ^ 2 * (∑ k : ι, (t k) ^ 2) = ∑ k : ι, (∑ x : V, v x k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [t]
    field_simp [hq_pos.ne']
  have hqE : (q : ℝ) * nonedgeThinningEnergy q D v t =
      ((q : ℝ) - 2) * ((∑ u : V, ∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2) -
        ∑ k : ι, (∑ x : V, v x k) ^ 2) +
      (q : ℝ) * (∑ u : V, ∑ z : V,
        if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then ∑ k : ι, v u k * v z k else 0) := by
    unfold nonedgeThinningEnergy
    rw [hmax_eq, mul_add]
    have hlhs : (q : ℝ) * ((q : ℝ) * ((q : ℝ) - 2) *
        ((∑ u : V, ∑ k : ι, (t k - ∑ z ∈ outN D u, v z k) ^ 2) - ∑ k : ι, (t k) ^ 2)) =
        ((q : ℝ) - 2) * ((q : ℝ) ^ 2 * (∑ u : V, ∑ k : ι, (t k - ∑ z ∈ outN D u, v z k) ^ 2) -
          (q : ℝ) ^ 2 * ∑ k : ι, (t k) ^ 2) := by ring
    rw [hlhs, hscale_sq, hscale_t]
  -- Exact identity: `(q - 1) vectorNormUsq q D v = ∑ (V - v - q Av)² + q * nonedgeThinningEnergy`
  have hid : ((q : ℝ) - 1) * vectorNormUsq q D v =
      (∑ u : V, ∑ k : ι, ((∑ x : V, v x k) - 1 * v u k - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2) +
      (q : ℝ) * nonedgeThinningEnergy q D v t := by
    rw [hqE]
    have hdef : vectorNormUsq q D v =
        (∑ u : V, ∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2) -
        ∑ u : V, ∑ k : ι, (v u k) ^ 2 := rfl
    linear_combination hpid + ((q : ℝ) - 2) * hdef
  have hsq_nn : 0 ≤ ∑ u : V, ∑ k : ι,
      ((∑ x : V, v x k) - 1 * v u k - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hqE_nn : 0 ≤ (q : ℝ) * nonedgeThinningEnergy q D v t := mul_nonneg hq_pos.le ht_eval
  have hprod_nn : 0 ≤ ((q : ℝ) - 1) * vectorNormUsq q D v := by linarith
  exact nonneg_of_mul_nonneg_right hprod_nn hqm1_pos

/-- Every finite nonempty digraph contains a nonempty out-closed strongly connected subset
    (a terminal SCC). -/
theorem exists_terminal_outClosed_scc {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : V → V → Prop) :
    ∃ S : Finset V, S.Nonempty ∧ (∀ u ∈ S, ∀ z, D u z → z ∈ S) ∧
      StronglyConnected (fun a b : {x // x ∈ S} => D a.1 b.1) := by
  classical
  let Closed : Finset (Finset V) :=
    Finset.univ.filter fun S => S.Nonempty ∧ ∀ u ∈ S, ∀ z, D u z → z ∈ S
  have hClosed_ne : Closed.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty, ?_⟩⟩
    intro _ _ z _; exact Finset.mem_univ z
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image Closed Finset.card hClosed_ne
  obtain ⟨hS_ne, hS_closed⟩ := (Finset.mem_filter.mp hS_mem).2
  refine ⟨S, hS_ne, hS_closed, ?_⟩
  intro a b
  -- Reachable set from `a.1` in `D` is nonempty, out-closed, and contained in `S`
  let R : Finset V := Finset.univ.filter fun y => ∃ k : ℕ, hasWalk D k a.1 y
  have ha_in_R : a.1 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
  have hR_closed : ∀ u ∈ R, ∀ z, D u z → z ∈ R := by
    intro u hu z huz
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + 1, hasWalk_append hk ⟨z, huz, rfl⟩⟩
  have hR_sub_S : R ⊆ S := by
    intro y hy
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hy).2
    have hstay : ∀ (m : ℕ) (u v : V), u ∈ S → hasWalk D m u v → v ∈ S := by
      intro m; induction m with
      | zero => intro u v hu h; exact h ▸ hu
      | succ m ih =>
        intro u v hu ⟨c, huc, hcv⟩
        exact ih c v (hS_closed u hu c huc) hcv
    exact hstay k a.1 y a.2 hk
  have hR_in_Closed : R ∈ Closed :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a.1, ha_in_R⟩, hR_closed⟩
  have hRS_eq : R = S := Finset.eq_of_subset_of_card_le hR_sub_S (hS_min R hR_in_Closed)
  have hb_in_R : b.1 ∈ R := by rw [hRS_eq]; exact b.2
  obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hb_in_R).2
  -- Lift walk in `D` staying inside `S` to a walk in the induced digraph on `{x // x ∈ S}`
  have hlift : ∀ (m : ℕ) (u v : {x // x ∈ S}), hasWalk D m u.1 v.1 →
      hasWalk (fun p r : {x // x ∈ S} => D p.1 r.1) m u v := by
    intro m; induction m with
    | zero => intro u v h; exact Subtype.ext h
    | succ m ih =>
      intro u v ⟨c, huc, hcv⟩
      have hcS : c ∈ S := hS_closed u.1 u.2 c huc
      exact ⟨⟨c, hcS⟩, huc, ih ⟨c, hcS⟩ v hcv⟩
  exact ⟨k, hlift k a b hk⟩

/-- Transport `NonedgeThinningVec` along any equivalence of vertex types. -/
private theorem nonedgeThinningVec_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {q : ℕ}
    {D : V → V → Prop} [DecidableRel D] {D' : W → W → Prop} [DecidableRel D']
    (e : V ≃ W) (he : ∀ u z, D u z ↔ D' (e u) (e z))
    (h : NonedgeThinningVec q D') :
    NonedgeThinningVec q D := by
  intro ι _ v t
  let v' : W → ι → ℝ := fun w k => v (e.symm w) k
  have h0 := h ι v' t
  have hout : ∀ u : V, ∀ k : ι,
      (∑ z ∈ outN D u, v z k) = ∑ w ∈ outN D' (e u), v' w k := fun u k => by
    rw [sum_outN_eq D, sum_outN_eq D']
    refine Fintype.sum_equiv e _ _ fun z => ?_
    simp [v', he u z]
  have hsq : (∑ u : V, ∑ k : ι, (t k - ∑ z ∈ outN D u, v z k) ^ 2) =
      ∑ w : W, ∑ k : ι, (t k - ∑ y ∈ outN D' w, v' y k) ^ 2 := by
    refine Fintype.sum_equiv e _ _ fun u => Finset.sum_congr rfl fun k _ => by rw [hout u k]
  have hne : (∑ u : V, ∑ z : V,
        if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then max (∑ k : ι, v u k * v z k) 0 else 0) =
      ∑ w : W, ∑ y : W,
        if w ≠ y ∧ ¬ D' w y ∧ ¬ D' y w then max (∑ k : ι, v' w k * v' y k) 0 else 0 := by
    refine Fintype.sum_equiv e _ _ fun u => Fintype.sum_equiv e _ _ fun z => ?_
    have hiff : (u ≠ z ∧ ¬ D u z ∧ ¬ D z u) ↔ (e u ≠ e z ∧ ¬ D' (e u) (e z) ∧ ¬ D' (e z) (e u)) := by
      simp [he, e.injective.ne_iff]
    simp [v', hiff]
  unfold nonedgeThinningEnergy at h0 ⊢
  rw [hsq, hne]
  exact h0

/-- **Full All-`q` Literal `CH` Bridge from Strongly Connected `NonedgeThinningVec`:**
    Proving `NonedgeThinningVec q D` on all strongly connected `q`-free digraphs (`q ≥ 3`)
    closes full literal `CH.CaccettaHaggkvistConjecture`. -/
theorem literal_CH_of_strong_nonedgeThinningVec
    (hstrong : ∀ q m : ℕ, 3 ≤ q → 1 ≤ m →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
        IsQFree D q → StronglyConnected D → NonedgeThinningVec q D) :
    CH.CaccettaHaggkvistConjecture := by
  classical
  refine literal_CH_of_sliceNonedgeSPN fun q m hq hm D _ hf => ?_
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨S, hS_ne, hS_closed, hS_scc⟩ := exists_terminal_outClosed_scc D
  let Ds : {x // x ∈ S} → {x // x ∈ S} → Prop := fun a b => D a.1 b.1
  have hcard_pos : 1 ≤ Fintype.card {x // x ∈ S} := by
    rw [Fintype.card_coe]; exact Finset.one_le_card.mpr hS_ne
  let e : {x // x ∈ S} ≃ Fin (Fintype.card {x // x ∈ S}) := Fintype.equivFin _
  let Dfin : Fin (Fintype.card {x // x ∈ S}) → Fin (Fintype.card {x // x ∈ S}) → Prop :=
    fun i j => Ds (e.symm i) (e.symm j)
  have he : ∀ a b, Ds a b ↔ Dfin (e a) (e b) := fun a b => by simp [Dfin]
  have hf_sub : IsQFree Ds q := isQFree_subtype hf (fun x => x ∈ S)
  have hf_fin : IsQFree Dfin q := by
    intro k hk1 hkq i hwalk
    have hlift : ∀ (l : ℕ) (a b : Fin (Fintype.card {x // x ∈ S})),
        hasWalk Dfin l a b → hasWalk Ds l (e.symm a) (e.symm b) := by
      intro l; induction l with
      | zero => intro a b h; exact congrArg e.symm h
      | succ l ih => intro a b ⟨c, hac, hcb⟩; exact ⟨e.symm c, hac, ih c b hcb⟩
    exact hf_sub k hk1 hkq (e.symm i) (hlift k i i hwalk)
  have hscc_fin : StronglyConnected Dfin := by
    intro i j
    obtain ⟨k, hk⟩ := hS_scc (e.symm i) (e.symm j)
    have hlift : ∀ (l : ℕ) (a b : {x // x ∈ S}),
        hasWalk Ds l a b → hasWalk Dfin l (e a) (e b) := by
      intro l; induction l with
      | zero => intro a b h; exact congrArg e h
      | succ l ih => intro a b ⟨c, hac, hcb⟩; exact ⟨e c, (he a c).mp hac, ih c b hcb⟩
    have := hlift k (e.symm i) (e.symm j) hk
    exact ⟨k, by simpa using this⟩
  have hthin_fin : NonedgeThinningVec q Dfin := hstrong q _ hq hcard_pos Dfin hf_fin hscc_fin
  have hthin_sub : NonedgeThinningVec q Ds := nonedgeThinningVec_equiv e he hthin_fin
  have hthin_D : NonedgeThinningVec q D := nonedgeThinningVec_of_outClosed (by omega) D S hS_closed hthin_sub
  have hf2 : IsQFree D 2 := fun k hk1 hk2 => hf k hk1 (by omega)
  exact sliceNonedgeSPN_of_nonedgeThinningVec hq D hf2 hthin_D

/-- **Full All-`q` Literal `CH` Bridge from Strongly Connected Primal `HasNonedgeThinning`:** -/
theorem literal_CH_of_strong_hasNonedgeThinning
    (hstrong : ∀ q m : ℕ, 3 ≤ q → 1 ≤ m →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
        IsQFree D q → StronglyConnected D → HasNonedgeThinning q D) :
    CH.CaccettaHaggkvistConjecture :=
  literal_CH_of_strong_nonedgeThinningVec fun q m hq hm D _ hf hscc =>
    nonedgeThinningVec_of_primal (hstrong q m hq hm D hf hscc)

end

end LeanCH.DirectCapstone
