/-
  LeanCH/DATG/MinimalDetSignAndWordBound.lean
  Stage `§5.25` Modular Leaf Module #2 (Module 32) — Minimal-Support
  Determinant Sign Lemma, Odd Cycle-Cover Surplus, and Positive Word-Counting
  Criterion (`V47`, `astra_full_ch_sovereign/report.md`, §§1.1, 1.2, 4).

  - **Part 1 — Minimal-Support Determinant Sign Lemma (§1.1, Eq. 1):**
    `minimalStrictKernel_properties`,
    `minimalStrictKernel_det_sign` (`(-1)^{h+1} det K > 0` & same sign for `K + c J`, `c ≥ 0`),
    `minimalStrictKernel_I_add_qA_det_sign` (correcting Carbon §2.1!).
  - **Part 2 — Zero-Diagonal Minimal Strict Support & Odd Cycle-Cover Surplus (§1.2, Eq. 2):**
    `cycleCoverCount_even`, `cycleCoverCount_odd`,
    `minimalStrictSupport_zeroDiag_properties`
    (`(-1)^{h+1} det A > 0`, `x = A⁻¹ 1 > 0`, `p = A⁻ᵀ 1 > 0`, `∑ x = ∑ p = L/(1+bL) < 1/b`,
     strong connectivity, row & column coordinatewise incomparability,
     odd-cycle-count cycle-cover surplus with every cycle length `≥ q + 1`).
  - **Part 3 — Positive Word-Counting Criterion (§4, Eqs. 5–11):**
    `validWordTuples`, `wordCountZm` (`Eq. 5`), `wordIntegralZm` (`Eq. 8`),
    `wordCountZm_eq_wordIntegralZm` (`Eq. 5 = Eq. 8`),
    `wordCountZm_upper_bound` (`Eq. 9`),
    `wordCountZm_lower_bound` (`Eq. 10`),
    `wordBound_criterion_full_iff_literalAllQCH`,
    `wordBound_criterion_restricted_iff_literalAllQCH` (incl. explicit `Eq. 7` separation `> 2`!),
    `wordCountZm_cone_prob_identity` (`Eq. 11`),
    `wordCountZm_small_t_growth_rate`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.RecursiveHostAndTransfer

open scoped BigOperators Classical
open Finset MeasureTheory

namespace DATG.Capstone

/-! ==========================================================================
    §5.25B. Minimal-Support Determinant Sign, Odd Cycle-Cover Surplus,
            and Positive Word-Counting Criterion (`V47` §§1.1, 1.2, 4)
    ========================================================================== -/

/-! ### Part 0 — Elementary Gamma Integrals & Determinant Column-Multilinearity Helpers -/

/-- Exact 1D Gamma integral: `∫_{t > 0} t^m e^{-r t} dt = m! / r^{m+1}` for `r > 0`. -/
lemma integral_pow_mul_exp_neg_mul_Ioi_nat (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ m * Real.exp (-r * t) = (m.factorial : ℝ) / r ^ (m + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (r := r)
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) hr
  have hgamma : Real.Gamma ((m : ℝ) + 1) = (m.factorial : ℝ) := Real.Gamma_nat_eq_factorial m
  have hsimp : (∫ t in Set.Ioi (0 : ℝ), t ^ m * Real.exp (-r * t)) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (((m : ℝ) + 1) - 1) * Real.exp (-(r * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
  rw [hsimp, h, hgamma, show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_natCast, one_div, inv_pow, inv_mul_eq_div]

/-- Integrability of `t^m e^{-r t}` on `(0, ∞)` for `r > 0`. -/
lemma integrableOn_pow_mul_exp_neg_mul_Ioi_nat (m : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-r * t)) (Set.Ioi (0 : ℝ)) volume := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (m : ℝ)) (b := r)
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) one_pos hr
  exact h.congr_fun (fun t _ => by simp [Real.rpow_natCast, Real.rpow_one]) measurableSet_Ioi

/-- Product Gamma integral over the positive orthant `(0, ∞)^h`. -/
lemma integral_prod_pow_exp_posOrthant {h : ℕ} (k : Fin h → ℕ) (r : Fin h → ℝ)
    (hr : ∀ i, 0 < r i) :
    ∫ y in Set.univ.pi (fun _ : Fin h => Set.Ioi (0 : ℝ)),
      (∏ i : Fin h, y i ^ k i * Real.exp (-r i * y i)) =
    ∏ i : Fin h, ((k i).factorial : ℝ) / (r i) ^ (k i + 1) := by
  have hprod_meas : (volume : Measure (Fin h → ℝ)).restrict
      (Set.univ.pi fun _ : Fin h => Set.Ioi (0 : ℝ)) =
      Measure.pi fun i : Fin h => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [hprod_meas, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (i : Fin h) (t : ℝ) => t ^ k i * Real.exp (-r i * t))]
  exact Finset.prod_congr rfl fun i _ => integral_pow_mul_exp_neg_mul_Ioi_nat (k i) (hr i)

/-- Column replacement matrix `M_S`: column `j ∈ S` is `B_{:, j}`, column `j ∉ S` is `e_j`. -/
private def coneMat {h : ℕ} (B : Matrix (Fin h) (Fin h) ℝ) (S : Finset (Fin h)) :
    Matrix (Fin h) (Fin h) ℝ :=
  Matrix.of fun i j => if j ∈ S then B i j else if i = j then 1 else 0

/-- Column-multilinearity expansion of `det (diag(a) + B * diag(b))` over subsets `S : Finset (Fin h)`. -/
private lemma det_diag_add_mul_diag {h : ℕ} (B : Matrix (Fin h) (Fin h) ℝ) (a b : Fin h → ℝ) :
    (Matrix.of fun i j => (if i = j then a j else 0) + B i j * b j).det =
    ∑ S : Finset (Fin h),
      (∏ j ∈ S, b j) * (∏ j ∈ Sᶜ, a j) * (coneMat B S).det := by
  have hgen : ∀ (T R : Finset (Fin h)), Disjoint T R →
      (Matrix.of fun i j =>
        if j ∈ R then B i j * b j
        else if j ∈ T then (if i = j then a j else 0) + B i j * b j
        else if i = j then a j else 0).det =
      ∑ S ∈ T.powerset,
        (∏ j ∈ R ∪ S, b j) * (∏ j ∈ (R ∪ S)ᶜ, a j) * (coneMat B (R ∪ S)).det := by
    intro T; induction T using Finset.induction_on with
    | empty =>
        intro R _
        simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.union_empty,
          Finset.notMem_empty, ↓reduceIte]
        have hcol : (Matrix.of fun i j : Fin h =>
              if j ∈ R then B i j * b j else if i = j then a j else 0) =
            coneMat B R * Matrix.diagonal (fun j => if j ∈ R then b j else a j) := by
          ext i j; simp [coneMat, Matrix.mul_diagonal]
          by_cases hj : j ∈ R <;> simp [hj]
        rw [hcol, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
        congr 1
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ R)]
        congr 1
        · rw [show Finset.univ.filter (fun j => j ∈ R) = R by ext j; simp]
          exact Finset.prod_congr rfl fun j hj => by simp [hj]
        · rw [show Finset.univ.filter (fun j => j ∉ R) = Rᶜ by ext j; simp]
          exact Finset.prod_congr rfl fun j hj => by simp [Finset.mem_compl.mp hj]
    | @insert k T hk ih =>
        intro R hdisj
        have hkR : k ∉ R := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self k T)
        have hdisjT : Disjoint T R := hdisj.mono_left (Finset.subset_insert k T)
        have hdisjTR : Disjoint T (insert k R) := by
          rw [Finset.disjoint_left]; intro x hxT hxR
          rcases Finset.mem_insert.mp hxR with rfl | hR
          · exact hk hxT
          · exact Finset.disjoint_left.mp hdisjT hxT hR
        let M_0 := Matrix.of fun i j : Fin h =>
          if j ∈ R then B i j * b j
          else if j ∈ T then (if i = j then a j else 0) + B i j * b j
          else if i = j then a j else 0
        let M_1 := Matrix.of fun i j : Fin h =>
          if j ∈ insert k R then B i j * b j
          else if j ∈ T then (if i = j then a j else 0) + B i j * b j
          else if i = j then a j else 0
        let M_k := Matrix.of fun i j : Fin h =>
          if j ∈ R then B i j * b j
          else if j ∈ insert k T then (if i = j then a j else 0) + B i j * b j
          else if i = j then a j else 0
        have hupd : M_k = M_0.updateCol k ((fun i => M_0 i k) + (fun i => M_1 i k)) := by
          ext i j; by_cases hjk : j = k
          · subst hjk; simp [M_k, M_0, M_1, hkR, hk]
          · simp [M_k, M_0, M_1, hjk]
        have h0_eq : M_0.updateCol k (fun i => M_0 i k) = M_0 := by
          ext i j; by_cases hjk : j = k
          · subst hjk; simp
          · simp [Matrix.updateCol_ne hjk]
        have h1_eq : M_0.updateCol k (fun i => M_1 i k) = M_1 := by
          ext i j; by_cases hjk : j = k
          · subst hjk; simp [M_1]
          · simp [M_0, M_1, hjk]
        rw [show (Matrix.of fun i j =>
            if j ∈ R then B i j * b j
            else if j ∈ insert k T then (if i = j then a j else 0) + B i j * b j
            else if i = j then a j else 0) = M_k from rfl,
          hupd, Matrix.det_updateCol_add, h0_eq, h1_eq, ih R hdisjT, ih (insert k R) hdisjTR,
          Finset.powerset_insert, Finset.sum_union]
        · congr 1
          refine Finset.sum_bij (fun S _ => insert k S)
            (fun S hS => Finset.mem_image_of_mem _ hS)
            (fun S1 hS1 S2 hS2 heq => by
              have h1 : k ∉ S1 := fun h => hk (Finset.mem_powerset.mp hS1 h)
              have h2 : k ∉ S2 := fun h => hk (Finset.mem_powerset.mp hS2 h)
              have := congrArg (fun X => X.erase k) heq
              simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)
            (fun S hS => by
              obtain ⟨S0, hS0, rfl⟩ := Finset.mem_image.mp hS
              exact ⟨S0, hS0, rfl⟩)
            (fun S _ => by
              rw [show insert k R ∪ S = R ∪ insert k S by ext x; simp])
        · rw [Finset.disjoint_left]; intro S h1 h2
          obtain ⟨S0, _, rfl⟩ := Finset.mem_image.mp h2
          exact hk (Finset.mem_powerset.mp h1 (Finset.mem_insert_self k S0))
  have hfull := hgen Finset.univ ∅ (Finset.disjoint_empty_right _)
  simpa [show (Finset.univ : Finset (Fin h)).powerset = Finset.univ by ext S; simp] using hfull

/-! ### Part 1 — Minimal-Support Determinant Sign Lemma (`V47` §1.1, Eq. 1) -/

/-- Structural properties of a minimal strict kernel `K` (`V47` §1.1):
    `u > 0`, `IsUnit K.det`, `H = K⁻¹ ≥ 0`, `L = 1ᵀ H 1 > 0`, `p = Hᵀ 1 / L > 0`,
    `IsProbLaw p`, `pᵀ K = (1/L) 1ᵀ`, and `det(K + c J) = (1 + c L) det K`. -/
theorem minimalStrictKernel_properties {h : ℕ} (hh : 0 < h)
    (K : Matrix (Fin h) (Fin h) ℝ) (hmin : IsMinimalStrictKernel K) :
    let H := K⁻¹
    let L := ∑ i : Fin h, ∑ j : Fin h, H i j
    let p : Fin h → ℝ := fun j => (∑ i : Fin h, H i j) / L
    (∀ u : Fin h → ℝ, (∀ i, 0 ≤ u i) → (∀ i, 0 < (K.mulVec u) i) → ∀ i, 0 < u i) ∧
    IsUnit K.det ∧
    (∀ i j, 0 ≤ H i j) ∧
    0 < L ∧
    (∀ j, 0 < p j) ∧
    IsProbLaw p ∧
    (∀ j, ∑ i : Fin h, p i * K i j = 1 / L) ∧
    (∀ c : ℝ, (K + c • allOnesMat h).det = (1 + c * L) * K.det) := by
  intro H L p
  have hstrict_pos : ∀ u : Fin h → ℝ, (∀ i, 0 ≤ u i) → (∀ i, 0 < (K.mulVec u) i) →
      ∀ i, 0 < u i := by
    intro u hu_nn hu_pos i
    by_contra hle; push Not at hle
    have hui : u i = 0 := le_antisymm hle (hu_nn i)
    let S := Finset.univ.erase i
    have hS_ne : S.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have hcard1 : h = 1 := by
        have := Finset.card_erase_of_mem (Finset.mem_univ i)
        change S.card = _ at this
        rw [he, Finset.card_empty, Finset.card_univ, Fintype.card_fin] at this; omega
      have h0 : (K.mulVec u) i = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun c _ => ?_
        have : c = i := Fin.ext (by have := c.isLt; have := i.isLt; omega)
        rw [this, hui, mul_zero]
      linarith [hu_pos i]
    refine hmin.no_proper_witness S hS_ne (fun heq => Finset.notMem_erase i _ (heq ▸ Finset.mem_univ i))
      u (fun x _ => hu_nn x) (fun x _ => ?_)
    have heq : ∑ j ∈ S, K x j * u j = (K.mulVec u) x := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ (fun j => K x j * u j) (Finset.mem_univ i)]
      simp [hui, S]
    rw [heq]; exact hu_pos x
  obtain ⟨u, hu_nn, hu_pos⟩ := hmin.1
  have hu_gt := hstrict_pos u hu_nn hu_pos
  have hkv_nn : ∀ v : Fin h → ℝ, (∀ i, 0 ≤ (K.mulVec v) i) → ∀ i, 0 ≤ v i := by
    intro v hv_nn
    by_contra hneg; push Not at hneg
    let negS := Finset.univ.filter fun i : Fin h => v i < 0
    have hneg_ne : negS.Nonempty := by
      obtain ⟨i, hi⟩ := hneg; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨i0, hi0, hmin_t⟩ := Finset.exists_min_image negS (fun i => u i / (-v i)) hneg_ne
    set t := u i0 / (-v i0)
    have ht_pos : 0 < t := div_pos (hu_gt i0) (by linarith [(Finset.mem_filter.mp hi0).2])
    let w : Fin h → ℝ := fun i => u i + t * v i
    have hw_nn : ∀ i, 0 ≤ w i := fun i => by
      dsimp [w]
      by_cases hvi : v i < 0
      · have hle := hmin_t i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩)
        have hmul := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ -v i)
        rw [div_mul_cancel₀ _ (by linarith : -v i ≠ 0)] at hmul
        linarith
      · nlinarith [hu_gt i, ht_pos]
    have hw_pos : ∀ i, 0 < (K.mulVec w) i := fun i => by
      have : K.mulVec w = K.mulVec u + t • K.mulVec v := by
        have hw_eq : w = u + t • v := rfl
        rw [hw_eq, Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [this, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hu_pos i, hv_nn i, ht_pos]
    have hw_i0_pos := hstrict_pos w hw_nn hw_pos i0
    have hw_i0_zero : w i0 = 0 := by
      dsimp [w, t]
      have hne : v i0 ≠ 0 := ne_of_lt (Finset.mem_filter.mp hi0).2
      field_simp [hne]; ring
    linarith
  have hunit : IsUnit K.det := by
    by_contra hnu
    have hdet0 : K.det = 0 := by
      by_contra hne; exact hnu (isUnit_iff_ne_zero.mpr hne)
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hv_nn := hkv_nn v (fun i => by rw [hv_ker]; simp)
    have hnv_nn := hkv_nn (-v) (fun i => by rw [Matrix.mulVec_neg, hv_ker]; simp)
    exact hv_ne (funext fun i => le_antisymm
      (by have h1 := hnv_nn i; simp only [Pi.neg_apply] at h1; change v i ≤ 0; linarith)
      (hv_nn i))
  have hKH : K * H = 1 := Matrix.mul_nonsing_inv K hunit
  have hHK : H * K = 1 := Matrix.nonsing_inv_mul K hunit
  have hH_nn : ∀ i j, 0 ≤ H i j := fun i j => by
    have hej : ∀ l : Fin h, 0 ≤ (K.mulVec (fun k => H k j)) l := fun l => by
      have := congrFun (congrFun hKH l) j
      simp only [Matrix.mul_apply, Matrix.one_apply] at this
      change 0 ≤ ∑ k, K l k * H k j
      rw [this]; split_ifs <;> norm_num
    exact hkv_nn (fun k => H k j) hej i
  have hH_col_pos : ∀ j : Fin h, 0 < ∑ i : Fin h, H i j := fun j => by
    by_contra hle; push Not at hle
    have hz : ∀ i, H i j = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hH_nn k j).mp
        (le_antisymm hle (Finset.sum_nonneg fun k _ => hH_nn k j)) i (Finset.mem_univ i)
    have h1 := congrFun (congrFun hKH j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    simp [hz] at h1
  have hL_pos : 0 < L := by
    have hswap : L = ∑ j : Fin h, ∑ i : Fin h, H i j := Finset.sum_comm
    rw [hswap]
    exact Finset.sum_pos (fun j _ => hH_col_pos j) ⟨⟨0, hh⟩, Finset.mem_univ _⟩
  have hp_pos : ∀ j, 0 < p j := fun j => div_pos (hH_col_pos j) hL_pos
  have hp_law : IsProbLaw p := ⟨fun j => le_of_lt (hp_pos j), by
    dsimp [p]; rw [← Finset.sum_div, Finset.sum_comm]; exact div_self (ne_of_gt hL_pos)⟩
  have hpK : ∀ j, ∑ i : Fin h, p i * K i j = 1 / L := fun j => by
    dsimp [p]
    calc ∑ i : Fin h, (∑ k : Fin h, H k i) / L * K i j
        = (∑ k : Fin h, ∑ i : Fin h, H k i * K i j) / L := by
            rw [Finset.sum_div]; simp_rw [Finset.sum_div, Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ k : Fin h, (H * K) k j) / L := rfl
      _ = 1 / L := by simp [hHK, Matrix.one_apply]
  have hdet_upd : ∀ c : ℝ, (K + c • allOnesMat h).det = (1 + c * L) * K.det := fun c => by
    have hfac : K + c • allOnesMat h = K * (1 + c • (H * allOnesMat h)) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hKH, Matrix.one_mul]
    rw [hfac, Matrix.det_mul, mul_comm K.det]
    congr 1
    let v (i : Fin h) : ℝ := c * ∑ l : Fin h, H i l
    have hmat : (1 : Matrix (Fin h) (Fin h) ℝ) + c • (H * allOnesMat h) =
        1 + Matrix.of fun i _ => v i := by
      ext i j; simp [v, Matrix.mul_apply, allOnesMat]
    rw [hmat]
    -- Use the exact block-matrix Sylvester identity `det (1 + v 1ᵀ) = 1 + ∑ v`!
    let B1 : Matrix (Fin h ⊕ Unit) (Fin h ⊕ Unit) ℝ :=
      Matrix.fromBlocks 1 (Matrix.of fun i _ => -v i) (Matrix.of fun _ _ => (1 : ℝ)) 1
    let B2 : Matrix (Fin h ⊕ Unit) (Fin h ⊕ Unit) ℝ :=
      Matrix.fromBlocks 1 0 (Matrix.of fun _ _ => (-1 : ℝ)) 1
    have h1 : (B1 * B2).det = ((1 : Matrix (Fin h) (Fin h) ℝ) + Matrix.of fun i _ => v i).det := by
      have hp : B1 * B2 = Matrix.fromBlocks
          ((1 : Matrix (Fin h) (Fin h) ℝ) + Matrix.of fun i _ => v i)
          (Matrix.of fun i _ => -v i) 0 1 := by
        ext (i | _) (j | _) <;> simp [B1, B2, Matrix.mul_apply, Matrix.one_apply]
      rw [hp, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    have h2 : (B2 * B1).det = 1 + ∑ i : Fin h, v i := by
      have hp : B2 * B1 = Matrix.fromBlocks 1 (Matrix.of fun i _ => -v i) 0
          (1 + Matrix.of fun _ _ => ∑ j : Fin h, v j) := by
        ext (i | _) (j | _) <;> simp [B1, B2, Matrix.mul_apply, Matrix.one_apply, add_comm]
      rw [hp, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_unique]
      simp
    have hdet_eq : ((1 : Matrix (Fin h) (Fin h) ℝ) + Matrix.of fun i _ => v i).det =
        1 + ∑ i : Fin h, v i := by
      rw [← h1, Matrix.det_mul, mul_comm, ← Matrix.det_mul, h2]
    rw [hdet_eq]; dsimp [v, L]; rw [← Finset.mul_sum]
  exact ⟨hstrict_pos, hunit, hH_nn, hL_pos, hp_pos, hp_law, hpK, hdet_upd⟩

private lemma laplace_diff_step {h : ℕ}
    (f : (Fin h → ℝ) → ℝ) (hf_meas : Measurable f)
    (hf_bdd : ∀ y : Fin h → ℝ, |f y| ≤ (2 : ℝ) ^ h)
    (k : Fin h → ℕ)
    (hk : ∀ r : Fin h → ℝ, (∀ i, 0 < r i) →
      ∫ y in Set.univ.pi (fun _ : Fin h => Set.Ioi (0 : ℝ)),
        (∏ i : Fin h, y i ^ k i) * Real.exp (-dotProduct r y) * f y = 0)
    (i0 : Fin h) :
    ∀ r : Fin h → ℝ, (∀ i, 0 < r i) →
      ∫ y in Set.univ.pi (fun _ : Fin h => Set.Ioi (0 : ℝ)),
        (∏ i : Fin h, y i ^ (k i + if i = i0 then 1 else 0)) *
          Real.exp (-dotProduct r y) * f y = 0 := by
  let posOrth : Set (Fin h → ℝ) := Set.univ.pi fun _ => Set.Ioi (0 : ℝ)
  intro r hr_pos
  let g (t : ℝ) (y : Fin h → ℝ) : ℝ :=
    (∏ i : Fin h, y i ^ k i) * Real.exp (-dotProduct (Function.update r i0 t) y) * f y
  let g' (t : ℝ) (y : Fin h → ℝ) : ℝ := -y i0 * g t y
  let bound (y : Fin h → ℝ) : ℝ :=
    (2 : ℝ) ^ h * ∏ i : Fin h, y i ^ (k i + if i = i0 then 1 else 0) *
      Real.exp (-(if i = i0 then r i / 2 else r i) * y i)
  have hbound_int : IntegrableOn bound posOrth volume := by
    refine Integrable.const_mul ?_ _
    have hpi : (volume : Measure (Fin h → ℝ)).restrict posOrth =
        Measure.pi fun _ : Fin h => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
      rw [volume_pi, Measure.restrict_pi_pi]
    change Integrable _ _; rw [hpi]
    exact Integrable.fintype_prod fun i =>
      integrableOn_pow_mul_exp_neg_mul_Ioi_nat _ (by split_ifs <;> linarith [hr_pos i])
  have hg_meas : ∀ t : ℝ, Measurable (g t) := fun t => by
    have hdot_c : Continuous (fun y : Fin h → ℝ => Real.exp (-dotProduct (Function.update r i0 t) y)) :=
      Real.continuous_exp.comp ((continuous_finsetSum Finset.univ fun i _ =>
        continuous_const.mul (continuous_apply i)).neg)
    exact ((Finset.measurable_prod Finset.univ fun i _ => (measurable_pi_apply i).pow_const (k i)).mul
      hdot_c.measurable).mul hf_meas
  have hderiv_at : HasDerivAt (fun t => ∫ y in posOrth, g t y)
      (∫ y in posOrth, g' (r i0) y) (r i0) := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := g) (F' := g')
      (s := Set.Ioo (r i0 / 2) (r i0 + 1)) (bound := bound)
      (Ioo_mem_nhds (by linarith [hr_pos i0]) (by linarith)) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · exact Filter.Eventually.of_forall fun t => (hg_meas t).aestronglyMeasurable
    · have hdom0 : IntegrableOn (fun y : Fin h → ℝ =>
          (2 : ℝ) ^ h * ∏ i : Fin h, y i ^ k i * Real.exp (-r i * y i)) posOrth volume := by
        refine Integrable.const_mul ?_ _
        have hpi : (volume : Measure (Fin h → ℝ)).restrict posOrth =
            Measure.pi fun _ : Fin h => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
          rw [volume_pi, Measure.restrict_pi_pi]
        change Integrable _ _; rw [hpi]
        exact Integrable.fintype_prod fun i => integrableOn_pow_mul_exp_neg_mul_Ioi_nat _ (hr_pos i)
      refine hdom0.mono' (hg_meas (r i0)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).measurableSet]
          with y hy
      dsimp [g]; rw [Function.update_eq_self]
      rw [abs_mul, abs_mul,
        abs_of_pos (Finset.prod_pos fun i _ => pow_pos (hy i (Set.mem_univ i)) _),
        abs_of_pos (Real.exp_pos _)]
      have hprod : (∏ i : Fin h, y i ^ k i) * Real.exp (-dotProduct r y) =
          ∏ i : Fin h, y i ^ k i * Real.exp (-r i * y i) := by
        rw [Finset.prod_mul_distrib]; congr 1
        simp [← Real.exp_sum, dotProduct, ← Finset.sum_neg_distrib, neg_mul]
      rw [hprod]
      have hp_nn : 0 ≤ ∏ i : Fin h, y i ^ k i * Real.exp (-r i * y i) :=
        Finset.prod_nonneg fun i _ =>
          mul_nonneg (pow_nonneg (le_of_lt (hy i (Set.mem_univ i))) (k i)) (le_of_lt (Real.exp_pos (-r i * y i)))
      calc (∏ i : Fin h, y i ^ k i * Real.exp (-r i * y i)) * |f y|
          ≤ (∏ i : Fin h, y i ^ k i * Real.exp (-r i * y i)) * (2 : ℝ) ^ h :=
              mul_le_mul_of_nonneg_left (hf_bdd y) hp_nn
        _ = (2 : ℝ) ^ h * ∏ i : Fin h, y i ^ k i * Real.exp (-r i * y i) := mul_comm _ _
    · exact ((measurable_pi_apply i0).neg.mul (hg_meas (r i0))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).measurableSet]
        with y hy t ht
      dsimp [g', g, bound]
      rw [abs_mul, abs_neg, abs_of_pos (hy i0 (Set.mem_univ i0)),
        abs_mul, abs_mul,
        abs_of_pos (Finset.prod_pos fun i _ => pow_pos (hy i (Set.mem_univ i)) _),
        abs_of_pos (Real.exp_pos _)]
      have hp_eq : y i0 * ∏ i : Fin h, y i ^ k i =
          ∏ i : Fin h, y i ^ (k i + if i = i0 then 1 else 0) := by
        have h1 : ∀ i : Fin h, y i ^ (k i + if i = i0 then 1 else 0) =
            (if i = i0 then y i else 1) * y i ^ k i := fun i => by
          split_ifs <;> simp [pow_add, mul_comm]
        simp_rw [h1, Finset.prod_mul_distrib]; simp [Finset.prod_ite_eq']
      have hexp_le : Real.exp (-dotProduct (Function.update r i0 t) y) ≤
          ∏ i : Fin h, Real.exp (-(if i = i0 then r i / 2 else r i) * y i) := by
        rw [← Real.exp_sum]; apply Real.exp_le_exp.mpr
        simp only [dotProduct, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : i = i0
        · subst hi; simp only [Function.update_self, ↓reduceIte]
          have hmul := mul_le_mul_of_nonneg_right (le_of_lt ht.1) (le_of_lt (hy i (Set.mem_univ i)))
          linarith
        · simp only [Function.update_of_ne hi, hi, ↓reduceIte]; linarith
      have hpr_eq : (∏ i : Fin h, y i ^ (k i + if i = i0 then 1 else 0)) *
            (∏ i : Fin h, Real.exp (-(if i = i0 then r i / 2 else r i) * y i)) =
          ∏ i : Fin h, y i ^ (k i + if i = i0 then 1 else 0) *
            Real.exp (-(if i = i0 then r i / 2 else r i) * y i) := (Finset.prod_mul_distrib).symm
      have hp_nn : 0 ≤ ∏ i : Fin h, y i ^ (k i + if i = i0 then 1 else 0) :=
        Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hy i (Set.mem_univ i))) _
      calc y i0 * ((∏ i, y i ^ k i) * Real.exp (-dotProduct (Function.update r i0 t) y) * |f y|)
          = |f y| * ((y i0 * ∏ i, y i ^ k i) * Real.exp (-dotProduct (Function.update r i0 t) y)) := by ring
        _ = |f y| * ((∏ i, y i ^ (k i + if i = i0 then 1 else 0)) *
              Real.exp (-dotProduct (Function.update r i0 t) y)) := by rw [hp_eq]
        _ ≤ (2 : ℝ) ^ h * ((∏ i, y i ^ (k i + if i = i0 then 1 else 0)) *
              ∏ i, Real.exp (-(if i = i0 then r i / 2 else r i) * y i)) :=
              mul_le_mul (hf_bdd y) (mul_le_mul_of_nonneg_left hexp_le hp_nn)
                (mul_nonneg hp_nn (le_of_lt (Real.exp_pos _))) (by positivity)
        _ = _ := by rw [hpr_eq]
    · refine Filter.Eventually.of_forall fun y t _ => ?_
      have hdot : HasDerivAt (fun s : ℝ => -dotProduct (Function.update r i0 s) y) (-y i0) t := by
        have : (fun s : ℝ => -dotProduct (Function.update r i0 s) y) =
            fun s : ℝ => -(s * y i0 + ∑ i ∈ Finset.univ.erase i0, r i * y i) := by
          funext s; congr 1; simp only [dotProduct]
          rw [← Finset.add_sum_erase Finset.univ (fun i => Function.update r i0 s i * y i) (Finset.mem_univ i0)]
          simp only [Function.update_self]; congr 1
          exact Finset.sum_congr rfl fun i hi => by
            rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [this]
        have h1 : HasDerivAt (fun s : ℝ => s * y i0 + ∑ i ∈ Finset.univ.erase i0, r i * y i) (y i0) t := by
          simpa using ((hasDerivAt_id t).mul_const (y i0)).add_const (∑ i ∈ Finset.univ.erase i0, r i * y i)
        exact h1.neg
      have hexp := hdot.exp
      simpa [g, g', mul_comm, mul_left_comm, mul_assoc] using
        ((hexp.const_mul (∏ i : Fin h, y i ^ k i)).mul_const (f y))
  have hconst0 : ∀ᶠ t in nhds (r i0), (∫ y in posOrth, g t y) = 0 := by
    filter_upwards [Ioi_mem_nhds (hr_pos i0)] with t ht
    exact hk (Function.update r i0 t) fun i => by
      by_cases h1 : i = i0
      · subst h1; simpa [Function.update_self] using ht
      · simpa [Function.update_of_ne h1] using hr_pos i
  have hd0 : (∫ y in posOrth, g' (r i0) y) = 0 :=
    hderiv_at.unique ((hasDerivAt_const (r i0) (0 : ℝ)).congr_of_eventuallyEq hconst0)
  have hneg_eq : (∫ y in posOrth, g' (r i0) y) =
      -(∫ y in posOrth, (∏ i : Fin h, y i ^ (k i + if i = i0 then 1 else 0)) *
        Real.exp (-dotProduct r y) * f y) := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun
      (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).measurableSet fun y _ => ?_
    dsimp [g', g]; rw [Function.update_eq_self]
    have hp : y i0 * ∏ i : Fin h, y i ^ k i =
        ∏ i : Fin h, y i ^ (k i + if i = i0 then 1 else 0) := by
      have h1 : ∀ i : Fin h, y i ^ (k i + if i = i0 then 1 else 0) =
          (if i = i0 then y i else 1) * y i ^ k i := fun i => by
        split_ifs <;> simp [pow_add, mul_comm]
      simp_rw [h1, Finset.prod_mul_distrib]; simp [Finset.prod_ite_eq']
    linear_combination -(Real.exp (-dotProduct r y) * f y) * hp
  linarith

private lemma laplace_zero_imp_local_const_zero {h : ℕ}
    (f : (Fin h → ℝ) → ℝ) (hf_meas : Measurable f)
    (hf_bdd : ∀ y : Fin h → ℝ, |f y| ≤ (2 : ℝ) ^ h)
    (hlaplace : ∀ r : Fin h → ℝ, (∀ i, 0 < r i) →
      ∫ y in Set.univ.pi (fun _ : Fin h => Set.Ioi (0 : ℝ)),
        Real.exp (-dotProduct r y) * f y = 0)
    (val ε : ℝ) (hε_pos : 0 < ε)
    (hlocal_eq : ∀ y ∈ Set.univ.pi (fun _ : Fin h => Set.Ioo (1 - ε) (1 + ε)), f y = val) :
    val = 0 := by
  let posOrth : Set (Fin h → ℝ) := Set.univ.pi fun _ => Set.Ioi (0 : ℝ)
  have hmoments : ∀ (k : Fin h → ℕ) (r : Fin h → ℝ), (∀ i, 0 < r i) →
      ∫ y in posOrth, (∏ i : Fin h, y i ^ k i) * Real.exp (-dotProduct r y) * f y = 0 := by
    have hdiff_step := fun k hk i0 => laplace_diff_step f hf_meas hf_bdd k hk i0
    have hstep_n : ∀ (S : Finset (Fin h)) (k : Fin h → ℕ),
        (∀ i, i ∉ S → k i = 0) →
        ∀ r : Fin h → ℝ, (∀ i, 0 < r i) →
        ∫ y in posOrth, (∏ i : Fin h, y i ^ k i) * Real.exp (-dotProduct r y) * f y = 0 := by
      intro S; induction S using Finset.induction_on with
      | empty =>
          intro k hk r hr
          have : (fun y : Fin h → ℝ => (∏ i : Fin h, y i ^ k i) * Real.exp (-dotProduct r y) * f y) =
              fun y => Real.exp (-dotProduct r y) * f y := by
            funext y; simp [hk]
          rw [this]; exact hlaplace r hr
      | @insert i0 S hi0 ih =>
          intro k hk
          have hadd : ∀ m : ℕ, ∀ r : Fin h → ℝ, (∀ i, 0 < r i) →
              ∫ y in posOrth, (∏ i : Fin h, y i ^ (Function.update k i0 m i)) *
                Real.exp (-dotProduct r y) * f y = 0 := by
            intro m; induction m with
            | zero =>
                exact ih (Function.update k i0 0) fun i hi => by
                  by_cases h1 : i = i0
                  · subst h1; simp
                  · rw [Function.update_of_ne h1]; exact hk i (by simp [h1, hi])
            | succ m ihm =>
                have := hdiff_step (Function.update k i0 m) ihm i0
                have hupd : (fun i => Function.update k i0 m i + if i = i0 then 1 else 0) =
                    Function.update k i0 (m + 1) := by
                  funext i; by_cases h1 : i = i0
                  · subst h1; simp
                  · simp [h1]
                intro r hr
                convert this r hr using 2; funext y
                congr 1; congr 1; congr 1; funext i
                exact congrArg (y i ^ ·) (congrFun hupd i).symm
          simpa [Function.update_eq_self] using hadd (k i0)
    exact fun k => hstep_n Finset.univ k (fun i h => absurd (Finset.mem_univ i) h)

  have hval_bound : ∀ m : ℕ, 1 ≤ m →
      |val| ≤ (2 * (2 : ℝ) ^ h * (h : ℝ) / ε ^ 2) * ((m + 2 : ℝ) / (m : ℝ) ^ 2) := by
    intro m hm
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    let γ (t : ℝ) : ℝ := ((m : ℝ) ^ (m + 1) / (m.factorial : ℝ)) * (t ^ m * Real.exp (-(m : ℝ) * t))
    have hγ_nn : ∀ t : ℝ, 0 < t → 0 ≤ γ t := fun t ht => by dsimp [γ]; positivity
    have hγ_int : ∫ t in Set.Ioi (0 : ℝ), γ t = 1 := by
      dsimp [γ]; rw [MeasureTheory.integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi_nat m hmR]
      field_simp [ne_of_gt hmR, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m.factorial : ℝ) ≠ 0)]
    have hγ_mean : ∫ t in Set.Ioi (0 : ℝ), t * γ t = ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
      have hfn : ∀ t : ℝ, t * γ t = ((m : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          (t ^ (m + 1) * Real.exp (-(m : ℝ) * t)) := fun t => by dsimp [γ]; rw [pow_succ t m]; ring
      simp_rw [hfn, MeasureTheory.integral_const_mul,
        integral_pow_mul_exp_neg_mul_Ioi_nat (m + 1) hmR, Nat.factorial_succ]
      push_cast; field_simp [ne_of_gt hmR,
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m.factorial : ℝ) ≠ 0)]; ring
    have hγ_m2 : ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * γ t =
        (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) / (m : ℝ) ^ 2 := by
      have hfn : ∀ t : ℝ, t ^ 2 * γ t = ((m : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          (t ^ (m + 2) * Real.exp (-(m : ℝ) * t)) := fun t => by dsimp [γ]; rw [pow_add t m 2]; ring
      simp_rw [hfn, MeasureTheory.integral_const_mul,
        integral_pow_mul_exp_neg_mul_Ioi_nat (m + 2) hmR,
        Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      push_cast; field_simp [ne_of_gt hmR,
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m.factorial : ℝ) ≠ 0)]; ring
    have hγ_var1 : ∫ t in Set.Ioi (0 : ℝ), (t - 1) ^ 2 * γ t = ((m + 2 : ℕ) : ℝ) / (m : ℝ) ^ 2 := by
      have hi0 := (integrableOn_pow_mul_exp_neg_mul_Ioi_nat m hmR).const_mul ((m : ℝ) ^ (m + 1) / (m.factorial : ℝ))
      have hi1 := (integrableOn_pow_mul_exp_neg_mul_Ioi_nat (m + 1) hmR).const_mul ((m : ℝ) ^ (m + 1) / (m.factorial : ℝ))
      have hi2 := (integrableOn_pow_mul_exp_neg_mul_Ioi_nat (m + 2) hmR).const_mul ((m : ℝ) ^ (m + 1) / (m.factorial : ℝ))
      have hexp : ∀ t : ℝ, (t - 1) ^ 2 * γ t = t ^ 2 * γ t - 2 * (t * γ t) + γ t := fun t => by ring
      have heq1 : (fun t => t * γ t) = fun t => ((m : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          (t ^ (m + 1) * Real.exp (-(m : ℝ) * t)) := funext fun t => by dsimp [γ]; rw [pow_succ t m]; ring
      have heq2 : (fun t => t ^ 2 * γ t) = fun t => ((m : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          (t ^ (m + 2) * Real.exp (-(m : ℝ) * t)) := funext fun t => by dsimp [γ]; rw [pow_add t m 2]; ring
      have hi1' : IntegrableOn (fun t => t * γ t) (Set.Ioi (0 : ℝ)) volume := by rw [heq1]; exact hi1
      have hi2' : IntegrableOn (fun t => t ^ 2 * γ t) (Set.Ioi (0 : ℝ)) volume := by rw [heq2]; exact hi2
      have hsub_int : IntegrableOn (fun t => t ^ 2 * γ t - 2 * (t * γ t)) (Set.Ioi (0 : ℝ)) volume :=
        hi2'.sub (hi1'.const_mul (2 : ℝ))
      have hγ_int' : IntegrableOn γ (Set.Ioi (0 : ℝ)) volume := hi0
      simp_rw [hexp]
      rw [MeasureTheory.integral_add hsub_int hγ_int',
          MeasureTheory.integral_sub hi2' (hi1'.const_mul (2 : ℝ)),
          MeasureTheory.integral_const_mul, hγ_m2, hγ_mean, hγ_int]
      push_cast; field_simp [ne_of_gt hmR]; ring
    let Pγ (y : Fin h → ℝ) : ℝ := ∏ i : Fin h, γ (y i)
    have hPγ_int : ∫ y in posOrth, Pγ y = 1 := by
      have hpi : (volume : Measure (Fin h → ℝ)).restrict posOrth =
          Measure.pi fun _ : Fin h => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
        rw [volume_pi, Measure.restrict_pi_pi]
      rw [hpi, MeasureTheory.integral_fintype_prod_eq_prod]
      simp [hγ_int]
    have hPγ_f : ∫ y in posOrth, Pγ y * f y = 0 := by
      have hm0 := hmoments (fun _ => m) (fun _ => (m : ℝ)) (fun _ => hmR)
      have hfn : ∀ y : Fin h → ℝ, Pγ y * f y =
          ((m : ℝ) ^ (m + 1) / (m.factorial : ℝ)) ^ h *
            ((∏ i : Fin h, y i ^ m) * Real.exp (-dotProduct (fun _ => (m : ℝ)) y) * f y) := fun y => by
        dsimp [Pγ, γ]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_mul_distrib]
        simp only [mul_assoc, dotProduct, ← Real.exp_sum, ← Finset.sum_neg_distrib, neg_mul]
      simp_rw [hfn, MeasureTheory.integral_const_mul, hm0, mul_zero]
    have hI1 : IntegrableOn Pγ posOrth volume := by
      have hpi : (volume : Measure (Fin h → ℝ)).restrict posOrth =
          Measure.pi fun _ : Fin h => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
        rw [volume_pi, Measure.restrict_pi_pi]
      change Integrable _ _; rw [hpi]
      exact Integrable.fintype_prod fun _ =>
        (integrableOn_pow_mul_exp_neg_mul_Ioi_nat m hmR).const_mul _
    have hIf : IntegrableOn (fun y => Pγ y * f y) posOrth volume := by
      refine (hI1.const_mul ((2 : ℝ) ^ h)).mono'
        (((Finset.measurable_prod _ fun i _ => measurable_const.mul
          (((measurable_pi_apply i).pow_const m).mul
            ((Real.continuous_exp.comp (continuous_const.mul (continuous_apply i))).measurable))).mul
          hf_meas).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).measurableSet]
        with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => hγ_nn _ (hy i (Set.mem_univ i)))]
      nlinarith [hf_bdd y, Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) => hγ_nn _ (hy i (Set.mem_univ i))]
    have hval_eq : val = ∫ y in posOrth, Pγ y * (val - f y) := by
      simp_rw [mul_sub]
      rw [MeasureTheory.integral_sub (hI1.mul_const val) hIf, MeasureTheory.integral_mul_const,
        hPγ_int, one_mul, hPγ_f, sub_zero]
    have hint_sq : ∀ i : Fin h, IntegrableOn (fun y => Pγ y * (y i - 1) ^ 2) posOrth volume := fun i => by
      have hpi : (volume : Measure (Fin h → ℝ)).restrict posOrth =
          Measure.pi fun _ : Fin h => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
        rw [volume_pi, Measure.restrict_pi_pi]
      have hfn : (fun y : Fin h → ℝ => Pγ y * (y i - 1) ^ 2) =
          fun y => ∏ j : Fin h, if j = i then (y j - 1) ^ 2 * γ (y j) else γ (y j) :=
        funext fun y => by
          dsimp [Pγ]
          rw [← Finset.mul_prod_erase Finset.univ (fun j => if j = i then (y j - 1) ^ 2 * γ (y j) else γ (y j)) (Finset.mem_univ i),
              ← Finset.mul_prod_erase Finset.univ (fun j => γ (y j)) (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have hr : ∏ j ∈ Finset.univ.erase i,
                (if j = i then (y j - 1) ^ 2 * γ (y j) else γ (y j)) =
              ∏ j ∈ Finset.univ.erase i, γ (y j) :=
            Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
          rw [hr]; ring
      rw [hfn]; change Integrable _ _; rw [hpi]
      refine Integrable.fintype_prod
        (f := fun (j : Fin h) (t : ℝ) => if j = i then (t - 1) ^ 2 * γ t else γ t) fun j => ?_
      split_ifs with hji
      · have hexp : (fun t : ℝ => (t - 1) ^ 2 * γ t) =
            fun t => ((m : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
              (t ^ (m + 2) * Real.exp (-(m : ℝ) * t)) -
              2 * (((m : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
                (t ^ (m + 1) * Real.exp (-(m : ℝ) * t))) +
              ((m : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
                (t ^ m * Real.exp (-(m : ℝ) * t)) := funext fun t => by
          dsimp [γ]; rw [pow_add, pow_succ]; ring
        rw [hexp]
        exact (((integrableOn_pow_mul_exp_neg_mul_Ioi_nat (m + 2) hmR).const_mul _).sub
          (((integrableOn_pow_mul_exp_neg_mul_Ioi_nat (m + 1) hmR).const_mul _).const_mul 2)).add
          ((integrableOn_pow_mul_exp_neg_mul_Ioi_nat m hmR).const_mul _)
      · exact (integrableOn_pow_mul_exp_neg_mul_Ioi_nat m hmR).const_mul _
    have hpt_le : ∀ y ∈ posOrth,
        |Pγ y * (val - f y)| ≤
        (2 * (2 : ℝ) ^ h / ε ^ 2) * ∑ i : Fin h, Pγ y * (y i - 1) ^ 2 := fun y hy => by
      have hPnn : 0 ≤ Pγ y := Finset.prod_nonneg fun i _ => hγ_nn _ (hy i (Set.mem_univ i))
      rw [abs_mul, abs_of_nonneg hPnn]
      by_cases hU : y ∈ Set.univ.pi (fun _ : Fin h => Set.Ioo (1 - ε) (1 + ε))
      · rw [hlocal_eq y hU, sub_self, abs_zero, mul_zero]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_nonneg hPnn (sq_nonneg _))
      · obtain ⟨i0, hi0⟩ : ∃ i0 : Fin h, y i0 ≤ 1 - ε ∨ 1 + ε ≤ y i0 := by
          by_contra hall; push Not at hall
          exact hU fun i _ => ⟨(hall i).1, (hall i).2⟩
        have hsq_ge : ε ^ 2 ≤ (y i0 - 1) ^ 2 := by
          rcases hi0 with h1 | h2 <;> nlinarith [hε_pos]
        have hval_abs : |val| ≤ (2 : ℝ) ^ h := by
          have := hlocal_eq (fun _ => 1) fun _ _ => ⟨by linarith, by linarith⟩
          rw [← this]; exact hf_bdd _
        have hdiff : |val - f y| ≤ 2 * (2 : ℝ) ^ h := by
          have := abs_sub val (f y); linarith [hf_bdd y]
        have hsum_ge : Pγ y * ε ^ 2 ≤ ∑ i : Fin h, Pγ y * (y i - 1) ^ 2 :=
          le_trans (mul_le_mul_of_nonneg_left hsq_ge hPnn)
            (Finset.single_le_sum (f := fun i => Pγ y * (y i - 1) ^ 2)
              (fun i _ => mul_nonneg hPnn (sq_nonneg _)) (Finset.mem_univ i0))
        have hmul : (2 * (2 : ℝ) ^ h / ε ^ 2) * (Pγ y * ε ^ 2) = Pγ y * (2 * (2 : ℝ) ^ h) := by
          field_simp [ne_of_gt hε_pos]
        calc Pγ y * |val - f y|
            ≤ Pγ y * (2 * (2 : ℝ) ^ h) := mul_le_mul_of_nonneg_left hdiff hPnn
          _ = (2 * (2 : ℝ) ^ h / ε ^ 2) * (Pγ y * ε ^ 2) := hmul.symm
          _ ≤ (2 * (2 : ℝ) ^ h / ε ^ 2) * ∑ i : Fin h, Pγ y * (y i - 1) ^ 2 :=
              mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    have hsq_int : ∀ i0 : Fin h,
        ∫ y in posOrth, Pγ y * (y i0 - 1) ^ 2 = ((m + 2 : ℕ) : ℝ) / (m : ℝ) ^ 2 := fun i0 => by
      have hpi : (volume : Measure (Fin h → ℝ)).restrict posOrth =
          Measure.pi fun _ : Fin h => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
        rw [volume_pi, Measure.restrict_pi_pi]
      have hfn : ∀ y : Fin h → ℝ, Pγ y * (y i0 - 1) ^ 2 =
          ∏ i : Fin h, if i = i0 then (y i - 1) ^ 2 * γ (y i) else γ (y i) := fun y => by
        dsimp [Pγ]
        rw [← Finset.mul_prod_erase Finset.univ (fun i => if i = i0 then (y i - 1) ^ 2 * γ (y i) else γ (y i)) (Finset.mem_univ i0),
            ← Finset.mul_prod_erase Finset.univ (fun i => γ (y i)) (Finset.mem_univ i0)]
        simp only [↓reduceIte]
        have hrest : ∏ i ∈ Finset.univ.erase i0,
              (if i = i0 then (y i - 1) ^ 2 * γ (y i) else γ (y i)) =
            ∏ i ∈ Finset.univ.erase i0, γ (y i) :=
          Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
        rw [hrest]; ring
      simp_rw [hfn]
      rw [hpi, MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (i : Fin h) (t : ℝ) => if i = i0 then (t - 1) ^ 2 * γ t else γ t)]
      rw [Finset.prod_eq_single i0]
      · simp [hγ_var1]
      · intro i _ hi; simp [hi, hγ_int]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    calc |val| = |∫ y in posOrth, Pγ y * (val - f y)| := by rw [← hval_eq]
      _ ≤ ∫ y in posOrth, |Pγ y * (val - f y)| := MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ y in posOrth, (2 * (2 : ℝ) ^ h / ε ^ 2) * ∑ i : Fin h, Pγ y * (y i - 1) ^ 2 := by
            refine MeasureTheory.setIntegral_mono_on ?_ ?_
              (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).measurableSet hpt_le
            · have hsub : IntegrableOn (fun y => Pγ y * (val - f y)) posOrth volume :=
                ((hI1.mul_const val).sub hIf).congr
                  (Filter.Eventually.of_forall fun y => (mul_sub (Pγ y) val (f y)).symm)
              exact hsub.abs
            · exact (integrable_finsetSum Finset.univ fun i _ => hint_sq i).const_mul _
      _ = (2 * (2 : ℝ) ^ h * (h : ℝ) / ε ^ 2) * (((m + 2 : ℕ) : ℝ) / (m : ℝ) ^ 2) := by
            rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum]
            · simp_rw [hsq_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
            · intro i _; exact hint_sq i
      _ = (2 * (2 : ℝ) ^ h * (h : ℝ) / ε ^ 2) * ((m + 2 : ℝ) / (m : ℝ) ^ 2) := by push_cast; rfl
  have hlim0 : Filter.Tendsto (fun m : ℕ =>
      (2 * (2 : ℝ) ^ h * (h : ℝ) / ε ^ 2) * ((m + 2 : ℝ) / (m : ℝ) ^ 2))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) := by
      simpa [one_div, Function.comp_def] using
        Filter.Tendsto.comp tendsto_inv_atTop_zero tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun m : ℕ => (2 : ℝ) / (m : ℝ) ^ 2) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv, Function.comp_def] using Filter.Tendsto.const_mul (2 : ℝ)
        (Filter.Tendsto.comp tendsto_inv_atTop_zero
          (Filter.Tendsto.comp (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)) tendsto_natCast_atTop_atTop))
    have heq : (fun m : ℕ => 1 / (m : ℝ) + 2 / (m : ℝ) ^ 2) =ᶠ[Filter.atTop]
        fun m : ℕ => (m + 2 : ℝ) / (m : ℝ) ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      field_simp [hne]
    have hsum : Filter.Tendsto (fun m : ℕ => (m + 2 : ℝ) / (m : ℝ) ^ 2) Filter.atTop (nhds 0) :=
      Filter.Tendsto.congr' heq (by simpa using h1.add h2)
    simpa using hsum.const_mul (2 * (2 : ℝ) ^ h * (h : ℝ) / ε ^ 2)
  have hle0 : |val| ≤ 0 := ge_of_tendsto hlim0 (by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact hval_bound m hm)
  exact abs_nonpos_iff.mp hle0


/-- **Sign Lemma for Real Matrices (`V47` §1.1, Eq. 1):**
    For any minimal strict kernel `K` of order `h > 0`, `(-1)^{h+1} det K > 0`, and
    `(-1)^{h+1} det (K + c J) > 0` for every `c ≥ 0`! -/
theorem minimalStrictKernel_det_sign {h : ℕ} (hh : 0 < h)
    (K : Matrix (Fin h) (Fin h) ℝ) (hmin : IsMinimalStrictKernel K) :
    0 < (-1 : ℝ) ^ (h + 1) * K.det ∧
    ∀ c : ℝ, 0 ≤ c → 0 < (-1 : ℝ) ^ (h + 1) * (K + c • allOnesMat h).det := by
  obtain ⟨_, hunit, hH_nn, hL_pos, hp_pos, hp_law, hpK, hdet_upd⟩ :=
    minimalStrictKernel_properties hh K hmin
  let H := K⁻¹
  let L := ∑ i : Fin h, ∑ j : Fin h, H i j
  let p : Fin h → ℝ := fun j => (∑ i : Fin h, H i j) / L
  -- Choose `c₀ ≥ 0` so `B := K + c₀ J > 0` entrywise!
  let c₀ : ℝ := max 0 (∑ i : Fin h, ∑ j : Fin h, |K i j|) + 1
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let B : Matrix (Fin h) (Fin h) ℝ := K + c₀ • allOnesMat h
  have hB_pos : ∀ i j : Fin h, 0 < B i j := fun i j => by
    dsimp [B, allOnesMat]
    have hle : |K i j| ≤ ∑ a : Fin h, ∑ b : Fin h, |K a b| :=
      le_trans (Finset.single_le_sum (f := fun b => |K i b|) (fun b _ => abs_nonneg _) (Finset.mem_univ j))
        (Finset.single_le_sum (f := fun a => ∑ b : Fin h, |K a b|)
          (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ i))
    have h1 := neg_abs_le (K i j)
    have h2 : ∑ a : Fin h, ∑ b : Fin h, |K a b| < c₀ := by
      dsimp [c₀]; linarith [le_max_right 0 (∑ a : Fin h, ∑ b : Fin h, |K a b|)]
    simp only [mul_one]
    linarith
  have hB_det : B.det = (1 + c₀ * L) * K.det := hdet_upd c₀
  have h1cL_pos : 0 < 1 + c₀ * L := by positivity
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr (by
    rw [hB_det]; exact mul_ne_zero (ne_of_gt h1cL_pos) (isUnit_iff_ne_zero.mp hunit))
  have hB_inv_one : ∀ i : Fin h, 0 < (B⁻¹.mulVec (fun _ => 1)) i := by
    have hKH : K * H = 1 := Matrix.mul_nonsing_inv K hunit
    have hBinv : B.mulVec ((1 / (1 + c₀ * L)) • H.mulVec (fun _ => 1)) = fun _ => 1 := by
      funext i
      have h1 : B.mulVec (H.mulVec (fun _ => 1)) = fun _ => 1 + c₀ * L := by
        funext a
        have hBH : B * H = 1 + c₀ • (allOnesMat h * H) := by
          dsimp [B]; rw [Matrix.add_mul, hKH, Matrix.smul_mul]
        rw [Matrix.mulVec_mulVec, hBH, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, allOnesMat, Matrix.of_apply, one_mul, mul_one]
        congr 1; congr 1
        rw [Finset.sum_comm]
      have := congrFun h1 i
      change (B.mulVec ((1 / (1 + c₀ * L)) • H.mulVec (fun _ => 1))) i = 1
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, this]
      field_simp [ne_of_gt h1cL_pos]
    intro i
    have heq : B⁻¹.mulVec (fun _ => 1) = (1 / (1 + c₀ * L)) • H.mulVec (fun _ => 1) := by
      have := congrArg B⁻¹.mulVec hBinv
      change B⁻¹.mulVec (B.mulVec ((1 / (1 + c₀ * L)) • H.mulVec (fun _ => 1))) =
        B⁻¹.mulVec (fun _ => 1) at this
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB_unit, Matrix.one_mulVec] at this
      exact this.symm
    rw [heq, Pi.smul_apply, smul_eq_mul]
    have hH_row_pos : 0 < (H.mulVec (fun _ => 1)) i := by
      by_contra hle; push Not at hle
      have hz : ∀ j, H i j = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hH_nn i k).mp
          (le_antisymm (by simpa [Matrix.mulVec, dotProduct] using hle)
            (Finset.sum_nonneg fun k _ => hH_nn i k)) j (Finset.mem_univ j)
      have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul K hunit) i) i
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      simp [H, hz] at h1
    exact mul_pos (div_pos one_pos h1cL_pos) hH_row_pos
  -- Signed cone indicator `f(y)`.
  let posOrth : Set (Fin h → ℝ) := Set.univ.pi fun _ => Set.Ioi (0 : ℝ)
  let nnOrth : Set (Fin h → ℝ) := Set.univ.pi fun _ => Set.Ici (0 : ℝ)
  let cone (S : Finset (Fin h)) : Set (Fin h → ℝ) := (coneMat B S).mulVec '' nnOrth
  let wt (S : Finset (Fin h)) : ℝ :=
    if (coneMat B S).det ≠ 0 then (-1 : ℝ) ^ S.card * Real.sign (coneMat B S).det else 0
  let f (y : Fin h → ℝ) : ℝ :=
    ∑ S : Finset (Fin h), wt S * (cone S).indicator (fun _ => (1 : ℝ)) y
  -- Step 1: Every `cone S` is closed.
  have hcone_closed : ∀ S : Finset (Fin h), IsClosed (cone S) := fun S => by
    have hM_nn : ∀ i j, 0 ≤ coneMat B S i j := fun i j => by
      dsimp [coneMat]; split_ifs
      · exact le_of_lt (hB_pos i j)
      · norm_num
      · norm_num
    have hcol_pos : ∀ j : Fin h, 0 < ∑ i : Fin h, coneMat B S i j := fun j => by
      dsimp [coneMat]; by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte]
        exact Finset.sum_pos (fun i _ => hB_pos i j) ⟨⟨0, hh⟩, Finset.mem_univ _⟩
      · simp [hj]
    obtain ⟨j0, _, hj0_min⟩ := Finset.exists_min_image Finset.univ
      (fun j : Fin h => ∑ i : Fin h, coneMat B S i j) ⟨⟨0, hh⟩, Finset.mem_univ _⟩
    set δ := ∑ i : Fin h, coneMat B S i j0
    have hδ_pos : 0 < δ := hcol_pos j0
    rw [← isSeqClosed_iff_isClosed]
    intro ys y hys hlim
    choose zs hzs_nn hzs_eq using hys
    have hbound : ∃ C : ℝ, ∀ n j, zs n j ∈ Set.Icc (0 : ℝ) C := by
      have hsum_lim : Filter.Tendsto (fun n => ∑ i : Fin h, ys n i) Filter.atTop
          (nhds (∑ i : Fin h, y i)) :=
        tendsto_finsetSum Finset.univ fun i _ => (tendsto_pi_nhds.mp hlim) i
      obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hsum_lim.eventually (Iio_mem_nhds
        (by linarith : ∑ i : Fin h, y i < (∑ i : Fin h, y i) + 1)))
      let M : ℝ := max ((∑ i : Fin h, y i) + 1)
        ((Finset.range (N0 + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N0))
          (fun n => ∑ i : Fin h, ys n i))
      have hM_ge : ∀ n : ℕ, ∑ i : Fin h, ys n i ≤ M := fun n => by
        by_cases hn : N0 ≤ n
        · exact le_trans (le_of_lt (hN0 n hn)) (le_max_left _ _)
        · exact le_trans (Finset.le_sup' (fun k => ∑ i : Fin h, ys k i)
            (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
      refine ⟨max 0 M / δ, fun n j => ⟨hzs_nn n j (Set.mem_univ j), ?_⟩⟩
      have hsum_ge : δ * ∑ k : Fin h, zs n k ≤ ∑ i : Fin h, ys n i := by
        calc δ * ∑ k : Fin h, zs n k
            = ∑ k : Fin h, δ * zs n k := Finset.mul_sum _ _ _
          _ ≤ ∑ k : Fin h, (∑ i : Fin h, coneMat B S i k) * zs n k :=
                Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
                  (hj0_min k (Finset.mem_univ k)) (hzs_nn n k (Set.mem_univ k))
          _ = ∑ i : Fin h, ∑ k : Fin h, coneMat B S i k * zs n k := by
                simp_rw [Finset.sum_mul]; exact Finset.sum_comm
          _ = ∑ i : Fin h, ys n i := Finset.sum_congr rfl fun i _ => (congrFun (hzs_eq n) i)
      have hzj_le : zs n j ≤ ∑ k : Fin h, zs n k :=
        Finset.single_le_sum (fun k _ => hzs_nn n k (Set.mem_univ k)) (Finset.mem_univ j)
      have hM_le : ∑ i : Fin h, ys n i ≤ max 0 M := le_trans (hM_ge n) (le_max_right _ _)
      rw [le_div_iff₀ hδ_pos]; nlinarith
    obtain ⟨C, hC⟩ := hbound
    obtain ⟨z, hz_mem, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_univ_pi fun _ : Fin h => isCompact_Icc (a := (0 : ℝ)) (b := C)).tendsto_subseq
        (fun n j _ => hC n j)
    refine ⟨z, fun j _ => (hz_mem j (Set.mem_univ j)).1, funext fun i => ?_⟩
    have hL : Filter.Tendsto (fun n => ((coneMat B S).mulVec (zs (φ n))) i) Filter.atTop
        (nhds (((coneMat B S).mulVec z) i)) :=
      tendsto_finsetSum Finset.univ fun j _ =>
        ((tendsto_pi_nhds.mp hφ_lim) j).const_mul (coneMat B S i j)
    have hR : Filter.Tendsto (fun n => ys (φ n) i) Filter.atTop (nhds (y i)) :=
      (tendsto_pi_nhds.mp hlim i).comp hφ_mono.tendsto_atTop
    have heq_f : (fun n => ((coneMat B S).mulVec (zs (φ n))) i) = (fun n => ys (φ n) i) :=
      funext fun n => congrFun (hzs_eq (φ n)) i
    exact tendsto_nhds_unique (heq_f ▸ hL) hR
  -- Step 2: At `y = 1`, ONLY `S = ∅` and `S = univ` contain `1`, both in their interiors!
  have hnot_proper : ∀ S : Finset (Fin h), S.Nonempty → S ≠ Finset.univ →
      (fun _ : Fin h => (1 : ℝ)) ∉ cone S := by
    intro S hS_ne hS_prop ⟨z, hz_nn, hz_eq⟩
    have hzS_row : ∀ i : Fin h,
        ∑ j ∈ S, B i j * z j + (if i ∈ S then 0 else z i) = 1 := fun i => by
      have hi := congrFun hz_eq i
      simp only [Matrix.mulVec, dotProduct, coneMat, Matrix.of_apply] at hi
      rw [← hi, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ S)]
      congr 1
      · rw [show Finset.univ.filter (fun j => j ∈ S) = S by ext j; simp]
        exact Finset.sum_congr rfl fun j hj => by simp [hj]
      · by_cases hiS : i ∈ S
        · rw [ite_eq_left hiS]; symm; refine Finset.sum_eq_zero fun j hj => ?_
          have hjn : j ∉ S := (Finset.mem_filter.mp hj).2
          have hne : i ≠ j := fun h => hjn (h ▸ hiS)
          simp [hjn, hne]
        · rw [ite_eq_right hiS, Finset.sum_eq_single i]
          · simp [hiS]
          · intro j hj hji; have hjn := (Finset.mem_filter.mp hj).2; simp [hjn, Ne.symm hji]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiS⟩) h
    have hsum_z_pos : 0 < ∑ j ∈ S, z j := by
      obtain ⟨i0, hi0⟩ := hS_ne
      have h1 := hzS_row i0; rw [ite_eq_left hi0, add_zero] at h1
      by_contra hle; push Not at hle
      have hz0 : ∀ j ∈ S, z j = 0 := fun j hj =>
        (Finset.sum_eq_zero_iff_of_nonneg (f := z) fun k _ => hz_nn k (Set.mem_univ k)).mp
          (le_antisymm hle (Finset.sum_nonneg fun k _ => hz_nn k (Set.mem_univ k))) j hj
      have h0 : ∑ j ∈ S, B i0 j * z j = 0 := Finset.sum_eq_zero fun j hj => by rw [hz0 j hj, mul_zero]
      linarith
    have hpair : (c₀ + 1 / L) * ∑ j ∈ S, z j ≤ 1 := by
      calc (c₀ + 1 / L) * ∑ j ∈ S, z j
          = ∑ j ∈ S, (∑ i : Fin h, p i * B i j) * z j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              congr 1
              have hpB : ∑ i : Fin h, p i * B i j = c₀ + 1 / L := by
                calc ∑ i : Fin h, p i * B i j
                    = ∑ i : Fin h, (p i * K i j + p i * c₀) :=
                        Finset.sum_congr rfl fun i _ => by simp [B, allOnesMat]; ring
                  _ = (∑ i : Fin h, p i * K i j) + (∑ i : Fin h, p i) * c₀ := by
                        rw [Finset.sum_add_distrib, Finset.sum_mul]
                  _ = 1 / L + 1 * c₀ := by rw [hpK j, hp_law.2]
                  _ = c₀ + 1 / L := by ring
              exact hpB.symm
        _ = ∑ i : Fin h, p i * ∑ j ∈ S, B i j * z j := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ i : Fin h, p i * 1 := by
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (le_of_lt (hp_pos i))
              have h1 := hzS_row i
              have hnn : 0 ≤ (if i ∈ S then (0 : ℝ) else z i) := by
                split_ifs; rfl; exact hz_nn i (Set.mem_univ i)
              linarith
        _ = 1 := by simp only [mul_one]; exact hp_law.2
    have hcz_lt : c₀ * ∑ j ∈ S, z j < 1 := by nlinarith [div_pos one_pos hL_pos, hsum_z_pos]
    refine hmin.no_proper_witness S hS_ne hS_prop z (fun x _ => hz_nn x (Set.mem_univ x)) (fun x hxS => ?_)
    have hx := hzS_row x; rw [ite_eq_left hxS, add_zero] at hx
    have hval : ∑ j ∈ S, K x j * z j = 1 - c₀ * ∑ j ∈ S, z j := by
      have : ∑ j ∈ S, B x j * z j = (∑ j ∈ S, K x j * z j) + c₀ * ∑ j ∈ S, z j := by
        dsimp [B, allOnesMat]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp; ring
      linarith
    rw [hval]; linarith
  -- Open neighborhood `U` of `1` on which `f ≡ 1 + (-1)^h * Real.sign B.det`!
  have hlocal : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ y ∈ Set.univ.pi (fun _ : Fin h => Set.Ioo (1 - ε) (1 + ε)),
        f y = 1 + (-1 : ℝ) ^ h * Real.sign B.det := by
    let bad : Set (Fin h → ℝ) :=
      ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin h) => S.Nonempty ∧ S ≠ Finset.univ), cone S
    have hbad_closed : IsClosed bad :=
      isClosed_biUnion_finset fun S _ => hcone_closed S
    have h1_not_bad : (fun _ : Fin h => (1 : ℝ)) ∉ bad := fun hm => by
      obtain ⟨S, hS, hmem⟩ := Set.mem_iUnion₂.mp hm
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hS).2
      exact hnot_proper S h1 h2 hmem
    let fullOpen : Set (Fin h → ℝ) := B.mulVec '' posOrth
    have hfull_open : IsOpen fullOpen := by
      let eB : (Fin h → ℝ) ≃ₜ (Fin h → ℝ) :=
        (LinearEquiv.ofBijective (Matrix.mulVecLin B)
          ⟨fun u v h => by
            have := congrArg B⁻¹.mulVec h
            simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB_unit] using this,
           fun y => ⟨B⁻¹.mulVec y, by
            simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_unit]⟩⟩).toContinuousLinearEquiv.toHomeomorph
      exact eB.isOpenMap _ (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi)
    have h1_in_full : (fun _ : Fin h => (1 : ℝ)) ∈ fullOpen :=
      ⟨B⁻¹.mulVec (fun _ => 1), fun i _ => hB_inv_one i, by
        simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_unit]⟩
    have hO_open : IsOpen (posOrth ∩ fullOpen ∩ badᶜ) :=
      ((isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).inter hfull_open).inter hbad_closed.isOpen_compl
    have h1_in_O : (fun _ : Fin h => (1 : ℝ)) ∈ posOrth ∩ fullOpen ∩ badᶜ :=
      ⟨⟨fun _ _ => show (0 : ℝ) < 1 from one_pos, h1_in_full⟩, h1_not_bad⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hO_open _ h1_in_O
    let ε := min (δ / 2) (1 / 2)
    refine ⟨ε, by dsimp [ε]; positivity, by dsimp [ε]; linarith [min_le_right (δ / 2) (1 / 2)], fun y hy => ?_⟩
    have hy_ball : y ∈ Metric.ball (fun _ : Fin h => (1 : ℝ)) δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
      intro i
      have hi := hy i (Set.mem_univ i)
      rw [Real.dist_eq, abs_lt]
      have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      constructor <;> linarith [hi.1, hi.2]
    have hyO := hball hy_ball
    dsimp [f]
    rw [Finset.sum_eq_add_of_mem ∅ Finset.univ (Finset.mem_univ _) (Finset.mem_univ _)
      (by intro h; exact absurd (Finset.eq_empty_iff_forall_notMem.mp h.symm ⟨0, hh⟩) (by simp))]
    · have h0_in : y ∈ cone ∅ := ⟨y, fun i _ => show 0 ≤ y i from le_of_lt (hyO.1.1 i (Set.mem_univ i)), by
        ext i; simp [coneMat, Matrix.mulVec, dotProduct]⟩
      have hU_in : y ∈ cone Finset.univ := by
        obtain ⟨z, hz, hzeq⟩ := hyO.1.2
        refine ⟨z, fun i _ => show 0 ≤ z i from le_of_lt (hz i (Set.mem_univ i)), ?_⟩
        rw [show coneMat B Finset.univ = B by ext i j; simp [coneMat]]; exact hzeq
      have h0_wt : wt ∅ = 1 := by
        have hM0 : coneMat B ∅ = 1 := by ext i j; simp [coneMat, Matrix.one_apply]
        simp [wt, hM0, Real.sign_one]
      have hU_wt : wt Finset.univ = (-1 : ℝ) ^ h * Real.sign B.det := by
        have hMU : coneMat B Finset.univ = B := by ext i j; simp [coneMat]
        simp [wt, hMU, isUnit_iff_ne_zero.mp hB_unit]
      simp [Set.indicator_of_mem h0_in, Set.indicator_of_mem hU_in, h0_wt, hU_wt]
    · intro S _ ⟨hS0, hSU⟩
      have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
      have hnot : y ∉ cone S := fun hmem =>
        hyO.2 (Set.mem_iUnion₂.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_ne, hSU⟩, hmem⟩)
      simp [Set.indicator_of_notMem hnot]
  -- Step 3: Laplace transform vanishes identically for all `r > 0`!
  have hlaplace : ∀ r : Fin h → ℝ, (∀ i, 0 < r i) →
      ∫ y in posOrth, Real.exp (-dotProduct r y) * f y = 0 := by
    intro r hr_pos
    have hsum_zero : ∑ S : Finset (Fin h),
        wt S * (∫ y in posOrth, Real.exp (-dotProduct r y) * (cone S).indicator (fun _ => (1 : ℝ)) y) = 0 := by
      have hterm : ∀ S : Finset (Fin h),
          wt S * (∫ y in posOrth, Real.exp (-dotProduct r y) * (cone S).indicator (fun _ => (1 : ℝ)) y) =
          (-1 : ℝ) ^ S.card * (coneMat B S).det /
            ∏ j : Fin h, ((coneMat B S).transpose.mulVec r) j := fun S => by
        by_cases hdet : (coneMat B S).det = 0
        · simp [wt, hdet]
        · have hM_pos : ∀ j, 0 < ((coneMat B S).transpose.mulVec r) j := fun j => by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, coneMat, Matrix.of_apply]
            by_cases hj : j ∈ S
            · simp only [hj, ↓reduceIte]
              exact Finset.sum_pos (fun i _ => mul_pos (hB_pos i j) (hr_pos i)) ⟨⟨0, hh⟩, Finset.mem_univ _⟩
            · simp [hj, hr_pos j]
          have hwt : wt S = (-1 : ℝ) ^ S.card * Real.sign (coneMat B S).det := by simp [wt, hdet]
          have hsgn : Real.sign (coneMat B S).det * |(coneMat B S).det| = (coneMat B S).det := by
            rcases lt_or_gt_of_ne hdet with hlt | hgt
            · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
            · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
          -- Change variables `y = (coneMat B S) *ᵥ z` using `integral_image_eq_integral_abs_det_fderiv_smul`!
          have hcone_sub : cone S ⊆ nnOrth := by
            rintro _ ⟨z, hz, rfl⟩ i _
            have hc_nn : ∀ j, 0 ≤ coneMat B S i j := fun j => by
              dsimp only [coneMat, Matrix.of_apply]
              split_ifs
              · exact le_of_lt (hB_pos i j)
              · norm_num
              · norm_num
            show 0 ≤ ∑ j : Fin h, coneMat B S i j * z j
            exact Finset.sum_nonneg fun j _ => mul_nonneg (hc_nn j) (hz j (Set.mem_univ j))
          have hpos_ae : posOrth =ᵐ[volume] nnOrth :=
            Measure.ae_eq_set_pi fun _ _ => MeasureTheory.Ioi_ae_eq_Ici
          have hchg : ∫ y in posOrth, Real.exp (-dotProduct r y) *
                (cone S).indicator (fun _ => (1 : ℝ)) y =
              |(coneMat B S).det| *
                ∫ z in posOrth, Real.exp (-dotProduct ((coneMat B S).transpose.mulVec r) z) := by
            have h1 : ∫ y in posOrth, Real.exp (-dotProduct r y) *
                  (cone S).indicator (fun _ => (1 : ℝ)) y =
                ∫ y in cone S, Real.exp (-dotProduct r y) := by
              rw [MeasureTheory.setIntegral_congr_set hpos_ae,
                ← MeasureTheory.integral_indicator (isClosed_set_pi fun _ _ => isClosed_Ici).measurableSet,
                ← MeasureTheory.integral_indicator (hcone_closed S).measurableSet]
              congr 1; ext y
              by_cases hy : y ∈ cone S
              · rw [Set.indicator_of_mem (show y ∈ Set.univ.pi (fun _ : Fin h => Set.Ici (0 : ℝ)) from hcone_sub hy),
                  Set.indicator_of_mem hy, mul_one, Set.indicator_of_mem hy]
              · simp [Set.indicator_of_notMem hy]
            rw [h1]
            let Lmap : (Fin h → ℝ) →ₗ[ℝ] (Fin h → ℝ) := (coneMat B S).mulVecLin
            let Lclm : (Fin h → ℝ) →L[ℝ] (Fin h → ℝ) := Lmap.toContinuousLinearMap
            have hinj : Set.InjOn Lclm nnOrth := fun u _ v _ huv => by
              have hunitS : IsUnit (coneMat B S).det := isUnit_iff_ne_zero.mpr hdet
              have := congrArg (coneMat B S)⁻¹.mulVec huv
              simpa [Lclm, Lmap, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunitS] using this
            have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
              (isClosed_set_pi fun _ _ => isClosed_Ici).measurableSet
              (fun z _ => Lclm.hasFDerivAt.hasFDerivWithinAt) hinj
              (fun y => Real.exp (-dotProduct r y))
            have hdet_eq : |Lclm.det| = |(coneMat B S).det| := by
              congr 1
              change LinearMap.det (Matrix.toLin' (coneMat B S)) = (coneMat B S).det
              exact LinearMap.det_toLin' (coneMat B S)
            rw [show cone S = Lclm '' nnOrth from rfl, hcov]
            simp_rw [hdet_eq, smul_eq_mul]
            rw [MeasureTheory.integral_const_mul]
            congr 1
            rw [MeasureTheory.setIntegral_congr_set hpos_ae.symm]
            refine MeasureTheory.setIntegral_congr_fun
              (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).measurableSet fun z _ => ?_
            congr 1; congr 1
            change dotProduct r ((coneMat B S).mulVec z) =
              dotProduct ((coneMat B S).transpose.mulVec r) z
            rw [Matrix.dotProduct_mulVec]
            congr 1; exact (Matrix.mulVec_transpose _ _).symm
          have hgam : ∫ z in posOrth, Real.exp (-dotProduct ((coneMat B S).transpose.mulVec r) z) =
              ∏ j : Fin h, 1 / ((coneMat B S).transpose.mulVec r) j := by
            have hfn : ∀ z : Fin h → ℝ,
                Real.exp (-dotProduct ((coneMat B S).transpose.mulVec r) z) =
                ∏ j : Fin h, z j ^ 0 * Real.exp (-((coneMat B S).transpose.mulVec r) j * z j) := fun z => by
              simp only [pow_zero, one_mul, ← Real.exp_sum, dotProduct, ← Finset.sum_neg_distrib, neg_mul]
            simp_rw [hfn]
            simpa using integral_prod_pow_exp_posOrthant (fun _ => 0) _ hM_pos
          rw [hwt, hchg, hgam, Finset.prod_div_distrib, Finset.prod_const_one]
          calc (-1 : ℝ) ^ S.card * Real.sign (coneMat B S).det *
                  (|(coneMat B S).det| * (1 / ∏ j, ((coneMat B S).transpose.mulVec r) j))
              = (-1 : ℝ) ^ S.card * (Real.sign (coneMat B S).det * |(coneMat B S).det|) /
                  ∏ j, ((coneMat B S).transpose.mulVec r) j := by ring
            _ = (-1 : ℝ) ^ S.card * (coneMat B S).det /
                  ∏ j, ((coneMat B S).transpose.mulVec r) j := by rw [hsgn]
      simp_rw [hterm]
      -- Match the sum with `det (diag(1/r) - B diag(1/(Bᵀ r))) = 0`!
      have hBtr_pos : ∀ j, 0 < (B.transpose.mulVec r) j := fun j =>
        Finset.sum_pos (fun i _ => mul_pos (hB_pos i j) (hr_pos i)) ⟨⟨0, hh⟩, Finset.mem_univ _⟩
      have hdet_eq := det_diag_add_mul_diag B (fun j => 1 / r j) (fun j => -1 / (B.transpose.mulVec r) j)
      have hzero : (Matrix.of fun i j =>
          (if i = j then 1 / r j else 0) + B i j * (-1 / (B.transpose.mulVec r) j)).det = 0 := by
        rw [← Matrix.det_transpose]
        refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨r,
          fun h0 => by have := congrFun h0 ⟨0, hh⟩; simp only [Pi.zero_apply] at this; linarith [hr_pos ⟨0, hh⟩], ?_⟩
        funext j
        rw [Matrix.mulVec_transpose]
        simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, mul_add, Finset.sum_add_distrib,
          Pi.zero_apply]
        have h1 : ∑ i : Fin h, r i * (if i = j then 1 / r j else 0) = 1 := by
          simp [mul_inv_cancel₀ (ne_of_gt (hr_pos j))]
        have h2 : ∑ i : Fin h, r i * (B i j * (-1 / (B.transpose.mulVec r) j)) = -1 := by
          have : ∑ i : Fin h, r i * (B i j * (-1 / (B.transpose.mulVec r) j)) =
              (B.transpose.mulVec r) j * (-1 / (B.transpose.mulVec r) j) := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this]; field_simp [ne_of_gt (hBtr_pos j)]
        linarith
      rw [hzero] at hdet_eq
      rw [hdet_eq]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hprod_b : ∏ j ∈ S, (-1 / (B.transpose.mulVec r) j) =
          (-1 : ℝ) ^ S.card / ∏ j ∈ S, (B.transpose.mulVec r) j := by
        simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_inv_distrib]
      have hprod_a : ∏ j ∈ Sᶜ, (1 / r j) = 1 / ∏ j ∈ Sᶜ, r j := by
        simp_rw [one_div, Finset.prod_inv_distrib]
      have hprod_M : ∏ j : Fin h, ((coneMat B S).transpose.mulVec r) j =
          (∏ j ∈ S, (B.transpose.mulVec r) j) * ∏ j ∈ Sᶜ, r j := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ S)]
        congr 1
        · rw [show Finset.univ.filter (fun j => j ∈ S) = S by ext j; simp]
          refine Finset.prod_congr rfl fun j hj => ?_
          simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, coneMat, hj]
        · rw [show Finset.univ.filter (fun j => j ∉ S) = Sᶜ by ext j; simp]
          refine Finset.prod_congr rfl fun j hj => ?_
          simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, coneMat, Finset.mem_compl.mp hj]
      rw [hprod_b, hprod_a, hprod_M]; ring
    have hint_S : ∀ S : Finset (Fin h),
        IntegrableOn (fun y => wt S * (Real.exp (-dotProduct r y) *
          (cone S).indicator (fun _ => (1 : ℝ)) y)) posOrth volume := fun S => by
      have hdom : IntegrableOn (fun y : Fin h → ℝ =>
          |wt S| * ∏ i : Fin h, y i ^ 0 * Real.exp (-r i * y i)) posOrth volume := by
        refine Integrable.const_mul ?_ _
        have hpi : (volume : Measure (Fin h → ℝ)).restrict posOrth =
            Measure.pi fun _ : Fin h => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
          rw [volume_pi, Measure.restrict_pi_pi]
        change Integrable _ _; rw [hpi]
        exact Integrable.fintype_prod fun i => integrableOn_pow_mul_exp_neg_mul_Ioi_nat 0 (hr_pos i)
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
      · refine Measurable.aestronglyMeasurable ?_
        have hdot_c : Continuous (fun y : Fin h → ℝ => Real.exp (-dotProduct r y)) :=
          Real.continuous_exp.comp ((continuous_finsetSum Finset.univ fun i _ =>
            continuous_const.mul (continuous_apply i)).neg)
        exact measurable_const.mul (hdot_c.measurable.mul
          (measurable_const.indicator (hcone_closed S).measurableSet))
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hind : |(cone S).indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
          by_cases hy : y ∈ cone S <;> simp [hy]
        have hexp : Real.exp (-dotProduct r y) = ∏ i : Fin h, y i ^ 0 * Real.exp (-r i * y i) := by
          simp [← Real.exp_sum, dotProduct, ← Finset.sum_neg_distrib, neg_mul]
        rw [← hexp]
        calc |wt S| * (Real.exp (-dotProduct r y) * |(cone S).indicator (fun _ => (1 : ℝ)) y|)
            ≤ |wt S| * (Real.exp (-dotProduct r y) * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hind (le_of_lt (Real.exp_pos _))) (abs_nonneg _)
          _ = |wt S| * Real.exp (-dotProduct r y) := by rw [mul_one]
    rw [show (fun y => Real.exp (-dotProduct r y) * f y) =
        (fun y => ∑ S : Finset (Fin h), wt S *
          (Real.exp (-dotProduct r y) * (cone S).indicator (fun _ => (1 : ℝ)) y)) by
      funext y; dsimp [f]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun S _ => hint_S S]
    simp_rw [MeasureTheory.integral_const_mul]
    exact hsum_zero
  -- Step 4: Differentiate under the integral sign in each coordinate `r_i`, `m` times!
  have hf_meas : Measurable f := Finset.measurable_sum Finset.univ fun S _ =>
    measurable_const.mul (measurable_const.indicator (hcone_closed S).measurableSet)
  have hf_bdd : ∀ y : Fin h → ℝ, |f y| ≤ (2 : ℝ) ^ h := fun y => by
    calc |f y| ≤ ∑ S : Finset (Fin h), |wt S * (cone S).indicator (fun _ => (1 : ℝ)) y| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S : Finset (Fin h), (1 : ℝ) := Finset.sum_le_sum fun S _ => by
            rw [abs_mul]
            have h1 : |wt S| ≤ 1 := by
              by_cases hd : (coneMat B S).det = 0
              · simp [wt, hd]
              · simp only [wt, hd, ne_eq, not_false_eq_true, ↓reduceIte,
                  abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                rcases lt_or_gt_of_ne hd with hlt | hgt
                · rw [Real.sign_of_neg hlt]; norm_num
                · rw [Real.sign_of_pos hgt]; norm_num
            have h2 : |(cone S).indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
              by_cases hy : y ∈ cone S <;> simp [hy]
            nlinarith [abs_nonneg (wt S)]
      _ = (2 : ℝ) ^ h := by simp [Fintype.card_finset]
  obtain ⟨ε, hε_pos, _, hlocal_eq⟩ := hlocal
  have hf1_zero : 1 + (-1 : ℝ) ^ h * Real.sign B.det = 0 :=
    laplace_zero_imp_local_const_zero f hf_meas hf_bdd hlaplace
      (1 + (-1 : ℝ) ^ h * Real.sign B.det) ε hε_pos hlocal_eq
  have hB_sign : 0 < (-1 : ℝ) ^ (h + 1) * B.det := by
    have hsign_eq : (-1 : ℝ) ^ (h + 1) * Real.sign B.det = 1 := by
      rw [pow_succ]; linarith
    have hB_ne : B.det ≠ 0 := isUnit_iff_ne_zero.mp hB_unit
    rcases lt_or_gt_of_ne hB_ne with hlt | hgt
    · rw [Real.sign_of_neg hlt] at hsign_eq; nlinarith
    · rw [Real.sign_of_pos hgt] at hsign_eq; nlinarith
  have hK_sign : 0 < (-1 : ℝ) ^ (h + 1) * K.det := by
    rw [hB_det] at hB_sign; nlinarith
  refine ⟨hK_sign, fun c hc => ?_⟩
  rw [hdet_upd c]; nlinarith [mul_nonneg hc (le_of_lt hL_pos)]

/-- **Consequence for the coupling route (`V47` §1.1, correcting Carbon §2.1):**
    If `K = I + q A - J` is a minimal strict kernel, then `(-1)^{h+1} det (I + q A) > 0`! -/
theorem minimalStrictKernel_I_add_qA_det_sign {h : ℕ} (hh : 0 < h)
    (q : ℝ) (A : Matrix (Fin h) (Fin h) ℝ)
    (hmin : IsMinimalStrictKernel ((1 : Matrix (Fin h) (Fin h) ℝ) + q • A - allOnesMat h)) :
    0 < (-1 : ℝ) ^ (h + 1) * ((1 : Matrix (Fin h) (Fin h) ℝ) + q • A).det := by
  have hpos := (minimalStrictKernel_det_sign hh _ hmin).2 1 zero_le_one
  have heq : (1 : Matrix (Fin h) (Fin h) ℝ) + q • A - allOnesMat h + (1 : ℝ) • allOnesMat h =
      (1 : Matrix (Fin h) (Fin h) ℝ) + q • A := by ext i j; simp
  rwa [heq] at hpos

/-! ### Part 2 — Zero-Diagonal Minimal Strict Support & Odd Cycle-Cover Surplus (`V47` §1.2, Eq. 2) -/

/-- Count of spanning cycle covers of `D` with even / odd number of directed cycles. -/
noncomputable def cycleCoverCountEven {h : ℕ} (D : OrientedDigraph h) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin h) =>
    (∀ i, D.adj i (σ i) = true) ∧ Even σ.cycleFactorsFinset.card).card

noncomputable def cycleCoverCountOdd {h : ℕ} (D : OrientedDigraph h) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin h) =>
    (∀ i, D.adj i (σ i) = true) ∧ Odd σ.cycleFactorsFinset.card).card

/-- Exact determinant expansion of `A.det` as `(-1)^h * (evenCovers - oddCovers)`. -/
private lemma adjMat_det_eq_cycleCovers {h : ℕ} (D : OrientedDigraph h) :
    (-1 : ℝ) ^ (h + 1) * D.adjMat.det =
      (cycleCoverCountOdd D : ℝ) - (cycleCoverCountEven D : ℝ) := by
  have hlen_ct : ∀ τ : Equiv.Perm (Fin h), τ.cycleType.card = τ.cycleFactorsFinset.card :=
    fun τ => by rw [Equiv.Perm.cycleType_def]; simp
  rw [Matrix.det_apply']
  have hterm : ∀ σ : Equiv.Perm (Fin h),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin h, D.adjMat (σ i) i =
      if ∀ i : Fin h, D.adj (σ i) i = true then
        (-1 : ℝ) ^ (h - σ.cycleFactorsFinset.card)
      else 0 := fun σ => by
    by_cases hcov : ∀ i : Fin h, D.adj (σ i) i = true
    · rw [ite_eq_left hcov]
      have hprod : ∏ i : Fin h, D.adjMat (σ i) i = 1 :=
        Finset.prod_eq_one fun i _ => by dsimp [OrientedDigraph.adjMat]; rw [ite_eq_left (hcov i)]
      rw [hprod, mul_one]
      have hfix : σ.support = Finset.univ := by
        ext i; simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
        intro heq; have := hcov i; rw [heq, D.irrefl] at this; exact Bool.false_ne_true this
      have hcard_le_sum : ∀ s : Multiset ℕ, (∀ n ∈ s, 1 ≤ n) → s.card ≤ s.sum := fun s => by
        induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a t ih =>
            intro h
            have ha := h a (Multiset.mem_cons_self a t)
            have ht := ih fun n hn => h n (Multiset.mem_cons_of_mem hn)
            simp only [Multiset.card_cons, Multiset.sum_cons]; omega
      have hsign : (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ (h - σ.cycleFactorsFinset.card) := by
        rw [Equiv.Perm.sign_of_cycleType]
        have hsum_ct : σ.cycleType.sum = h := by
          rw [Equiv.Perm.sum_cycleType, hfix, Finset.card_univ, Fintype.card_fin]
        have hadd : σ.cycleType.sum + σ.cycleType.card =
            (h - σ.cycleFactorsFinset.card) + 2 * σ.cycleFactorsFinset.card := by
          have hle : σ.cycleFactorsFinset.card ≤ h :=
            calc σ.cycleFactorsFinset.card = σ.cycleType.card := (hlen_ct σ).symm
              _ ≤ σ.cycleType.sum := hcard_le_sum σ.cycleType fun n hn => by
                    have := Equiv.Perm.two_le_of_mem_cycleType hn; omega
              _ = h := hsum_ct
          rw [hsum_ct, hlen_ct σ]; omega
        rw [hadd, pow_add, pow_mul]; norm_num
      exact_mod_cast hsign
    · rw [ite_eq_right hcov]
      push Not at hcov; obtain ⟨i0, hi0⟩ := hcov
      have h0 : D.adjMat (σ i0) i0 = 0 := by dsimp [OrientedDigraph.adjMat]; rw [ite_eq_right hi0]
      rw [Finset.prod_eq_zero (f := fun i => D.adjMat (σ i) i) (Finset.mem_univ i0) h0, mul_zero]
  simp_rw [hterm, Finset.mul_sum]
  have hcard_le_sum : ∀ s : Multiset ℕ, (∀ n ∈ s, 1 ≤ n) → s.card ≤ s.sum := fun s => by
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a t ih =>
        intro h
        have ha := h a (Multiset.mem_cons_self a t)
        have ht := ih fun n hn => h n (Multiset.mem_cons_of_mem hn)
        simp only [Multiset.card_cons, Multiset.sum_cons]; omega
  -- Swap `σ` with `σ⁻¹` so `∀ i, D.adj i (σ i) = true`!
  have hbij : ∑ σ : Equiv.Perm (Fin h),
        (-1 : ℝ) ^ (h + 1) * (if ∀ i, D.adj (σ i) i = true then
          (-1 : ℝ) ^ (h - σ.cycleFactorsFinset.card) else 0) =
      ∑ σ : Equiv.Perm (Fin h),
        if ∀ i, D.adj i (σ i) = true then
          if Odd σ.cycleFactorsFinset.card then (1 : ℝ) else (-1 : ℝ)
        else 0 := by
    refine Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin h))) _ |>.symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hiff : (∀ i, D.adj (σ⁻¹ i) i = true) ↔ (∀ i, D.adj i (σ i) = true) :=
      ⟨fun h i => by simpa using h (σ i), fun h i => by simpa using h (σ⁻¹ i)⟩
    have hcard_inv : (σ⁻¹).cycleFactorsFinset.card = σ.cycleFactorsFinset.card := by
      rw [← hlen_ct, ← hlen_ct, Equiv.Perm.cycleType_inv]
    simp only [Equiv.inv_apply, hiff, hcard_inv]
    split_ifs with hcov hodd
    · have hle : σ.cycleFactorsFinset.card ≤ h := by
        have hfix : σ.support = Finset.univ := by
          ext i; simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
          intro heq; have := hcov i; rw [heq, D.irrefl] at this; exact Bool.false_ne_true this
        calc σ.cycleFactorsFinset.card = σ.cycleType.card := (hlen_ct σ).symm
          _ ≤ σ.cycleType.sum := hcard_le_sum σ.cycleType fun n hn => by
                have := Equiv.Perm.two_le_of_mem_cycleType hn; omega
          _ = h := by rw [Equiv.Perm.sum_cycleType, hfix, Finset.card_univ, Fintype.card_fin]
      rw [← pow_add]
      rcases hodd with ⟨k, hk⟩
      have hev : Even (h + 1 + (h - σ.cycleFactorsFinset.card)) := ⟨h - k, by omega⟩
      exact hev.neg_one_pow
    · have hle : σ.cycleFactorsFinset.card ≤ h := by
        have hfix : σ.support = Finset.univ := by
          ext i; simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
          intro heq; have := hcov i; rw [heq, D.irrefl] at this; exact Bool.false_ne_true this
        calc σ.cycleFactorsFinset.card = σ.cycleType.card := (hlen_ct σ).symm
          _ ≤ σ.cycleType.sum := hcard_le_sum σ.cycleType fun n hn => by
                have := Equiv.Perm.two_le_of_mem_cycleType hn; omega
          _ = h := by rw [Equiv.Perm.sum_cycleType, hfix, Finset.card_univ, Fintype.card_fin]
      rw [← pow_add]
      rcases Nat.even_or_odd σ.cycleFactorsFinset.card with ⟨k, hk⟩ | ho
      · have hodd_s : Odd (h + 1 + (h - σ.cycleFactorsFinset.card)) := ⟨h - k, by omega⟩
        exact hodd_s.neg_one_pow
      · exact absurd ho hodd
    · ring
  rw [hbij]
  let covers := Finset.univ.filter fun σ : Equiv.Perm (Fin h) => ∀ i, D.adj i (σ i) = true
  calc ∑ σ : Equiv.Perm (Fin h),
          (if ∀ i, D.adj i (σ i) = true then
            if Odd σ.cycleFactorsFinset.card then (1 : ℝ) else (-1 : ℝ) else 0)
      = ∑ σ ∈ covers, if Odd σ.cycleFactorsFinset.card then (1 : ℝ) else (-1 : ℝ) := by
          rw [← Finset.sum_filter]
    _ = ∑ σ ∈ covers.filter (fun σ => Odd σ.cycleFactorsFinset.card), (1 : ℝ) +
        ∑ σ ∈ covers.filter (fun σ => ¬Odd σ.cycleFactorsFinset.card), (-1 : ℝ) := by
          rw [← Finset.sum_filter_add_sum_filter_not covers (fun σ => Odd σ.cycleFactorsFinset.card)]
          congr 1
          · exact Finset.sum_congr rfl fun σ hσ => by rw [ite_eq_left (Finset.mem_filter.mp hσ).2]
          · exact Finset.sum_congr rfl fun σ hσ => by rw [ite_eq_right (Finset.mem_filter.mp hσ).2]
    _ = (cycleCoverCountOdd D : ℝ) - (cycleCoverCountEven D : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg, cycleCoverCountOdd,
            cycleCoverCountEven, covers, Finset.filter_filter, Nat.not_odd_iff_even]
          ring

/-- **Zero-Diagonal Minimal Strict Support Theorem (`V47` §1.2, Eq. 2):**
    For `K = D.adjMat - b • J` minimal strict (`b > 0`, `h > 0`):
    1. `(-1)^{h+1} det A > 0`, `IsUnit A.det`
    2. `x = A⁻¹ 1 > 0`, `p = A⁻ᵀ 1 > 0`
    3. `∑ x = ∑ p = L / (1 + b L) < 1 / b`
    4. Strongly connected
    5. Distinct rows incomparable coordinatewise
    6. Distinct columns incomparable coordinatewise
    7. **Odd-cycle-count cycle-cover surplus:** `cycleCoverCountEven D < cycleCoverCountOdd D`
    8. Under `¬ D.hasDirectedCycleLe q`, every cycle in every cycle cover has length `≥ q + 1`. -/
theorem minimalStrictSupport_zeroDiag_properties {h q : ℕ} (hh : 0 < h)
    (D : OrientedDigraph h) {b : ℝ} (hb : 0 < b)
    (hmin : IsMinimalStrictKernel (D.adjMat - b • allOnesMat h)) :
    let K := D.adjMat - b • allOnesMat h
    let H := K⁻¹
    let L := ∑ i : Fin h, ∑ j : Fin h, H i j
    let x := D.adjMat⁻¹.mulVec (fun _ => 1)
    let p := D.adjMat.transpose⁻¹.mulVec (fun _ => 1)
    0 < (-1 : ℝ) ^ (h + 1) * D.adjMat.det ∧
    IsUnit D.adjMat.det ∧
    (∀ i, 0 < x i) ∧
    (∀ i, 0 < p i) ∧
    (∑ i, x i = L / (1 + b * L) ∧ ∑ i, p i = L / (1 + b * L) ∧ L / (1 + b * L) < 1 / b) ∧
    (∀ i j : Fin h, ∃ k : ℕ, 1 ≤ k ∧ D.hasWalk k i j) ∧
    (∀ i j : Fin h, i ≠ j → ¬∀ k, D.adjMat i k ≤ D.adjMat j k) ∧
    (∀ i j : Fin h, i ≠ j → ¬∀ k, D.adjMat k i ≤ D.adjMat k j) ∧
    cycleCoverCountEven D < cycleCoverCountOdd D ∧
    (¬D.hasDirectedCycleLe q →
      ∀ σ : Equiv.Perm (Fin h), (∀ i, D.adj i (σ i) = true) →
        ∀ c ∈ σ.cycleFactorsFinset, q + 1 ≤ c.support.card) := by
  intro K H L x p
  obtain ⟨_, hK_unit, hH_nn, hL_pos, _, _, _, hdet_upd⟩ :=
    minimalStrictKernel_properties hh K hmin
  have hdet_eq : D.adjMat.det = (1 + b * L) * K.det := by
    have := hdet_upd b
    have heq : K + b • allOnesMat h = D.adjMat := by ext i j; simp [K]
    rwa [heq] at this
  have hdet_sign : 0 < (-1 : ℝ) ^ (h + 1) * D.adjMat.det := by
    have := (minimalStrictKernel_det_sign hh K hmin).2 b (le_of_lt hb)
    have heq : K + b • allOnesMat h = D.adjMat := by ext i j; simp [K]
    rwa [heq] at this
  have hA_unit : IsUnit D.adjMat.det := isUnit_iff_ne_zero.mpr fun h0 => by
    rw [h0, mul_zero] at hdet_sign; linarith
  have h1bL_pos : 0 < 1 + b * L := by positivity
  have hKH : K * H = 1 := Matrix.mul_nonsing_inv K hK_unit
  have hHK : H * K = 1 := Matrix.nonsing_inv_mul K hK_unit
  have hH_row_pos : ∀ i, 0 < ∑ j, H i j := fun i => by
    by_contra hle; push Not at hle
    have hz : ∀ j, H i j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hH_nn i k).mp
        (le_antisymm hle (Finset.sum_nonneg fun k _ => hH_nn i k)) j (Finset.mem_univ j)
    have h1 := congrFun (congrFun hHK i) i; rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    simp [hz] at h1
  have hH_col_pos : ∀ j, 0 < ∑ i, H i j := fun j => by
    by_contra hle; push Not at hle
    have hz : ∀ i, H i j = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hH_nn k j).mp
        (le_antisymm hle (Finset.sum_nonneg fun k _ => hH_nn k j)) i (Finset.mem_univ i)
    have h1 := congrFun (congrFun hKH j) j; rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    simp [hz] at h1
  -- `x = H 1 / (1 + b L) > 0` and `p = Hᵀ 1 / (1 + b L) > 0`!
  have hx_eq : x = fun i => (∑ j, H i j) / (1 + b * L) := by
    have hAx : D.adjMat.mulVec (fun i => (∑ j, H i j) / (1 + b * L)) = fun _ => 1 := by
      funext i
      have h1 : (D.adjMat * H).mulVec (fun _ => 1) = fun _ => 1 + b * L := by
        have hAH : D.adjMat * H = 1 + b • (allOnesMat h * H) := by
          have : D.adjMat = K + b • allOnesMat h := by ext a c; simp [K]
          rw [this, Matrix.add_mul, hKH, Matrix.smul_mul]
        funext a; rw [hAH, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, allOnesMat, Matrix.of_apply, one_mul, mul_one]
        congr 1; congr 1; rw [Finset.sum_comm]
      have h2 := congrFun h1 i
      rw [← Matrix.mulVec_mulVec] at h2
      have : (fun k => (∑ j, H k j) / (1 + b * L)) = (1 / (1 + b * L)) • (H.mulVec (fun _ => 1)) := by
        funext k; simp [Matrix.mulVec, dotProduct, div_eq_inv_mul]
      rw [this, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, h2]
      field_simp [ne_of_gt h1bL_pos]
    have := congrArg D.adjMat⁻¹.mulVec hAx
    simpa [x, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_unit] using this.symm
  have hp_eq : p = fun j => (∑ i, H i j) / (1 + b * L) := by
    have hAT_unit : IsUnit D.adjMat.transpose.det := by rwa [Matrix.det_transpose]
    have hAp : D.adjMat.transpose.mulVec (fun j => (∑ i, H i j) / (1 + b * L)) = fun _ => 1 := by
      funext j
      have h1 : (D.adjMat.transpose * H.transpose).mulVec (fun _ => 1) = fun _ => 1 + b * L := by
        have hAH : H * D.adjMat = 1 + b • (H * allOnesMat h) := by
          have : D.adjMat = K + b • allOnesMat h := by ext a c; simp [K]
          rw [this, Matrix.mul_add, hHK, Matrix.mul_smul]
        rw [← Matrix.transpose_mul, hAH, Matrix.transpose_add, Matrix.transpose_one,
          Matrix.transpose_smul, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
        funext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Matrix.mul_apply, allOnesMat, Matrix.of_apply, mul_one]; rfl
      have h2 := congrFun h1 j
      rw [← Matrix.mulVec_mulVec] at h2
      have : (fun k => (∑ i, H i k) / (1 + b * L)) = (1 / (1 + b * L)) • (H.transpose.mulVec (fun _ => 1)) := by
        funext k; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, div_eq_inv_mul]
      rw [this, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, h2]
      field_simp [ne_of_gt h1bL_pos]
    have := congrArg D.adjMat.transpose⁻¹.mulVec hAp
    simpa [p, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAT_unit] using this.symm
  have hx_pos : ∀ i, 0 < x i := fun i => by rw [hx_eq]; exact div_pos (hH_row_pos i) h1bL_pos
  have hp_pos : ∀ j, 0 < p j := fun j => by rw [hp_eq]; exact div_pos (hH_col_pos j) h1bL_pos
  have hx_sum : ∑ i, x i = L / (1 + b * L) := by rw [hx_eq, ← Finset.sum_div]
  have hp_sum : ∑ j, p j = L / (1 + b * L) := by rw [hp_eq, ← Finset.sum_div, Finset.sum_comm]
  have hs_lt : L / (1 + b * L) < 1 / b := by
    rw [div_lt_div_iff₀ h1bL_pos hb]; linarith
  have hAx : ∀ i, (D.adjMat.mulVec x) i = 1 := fun i => by
    have : D.adjMat.mulVec x = fun _ => 1 := by
      show D.adjMat.mulVec (D.adjMat⁻¹.mulVec (fun _ => 1)) = fun _ => 1
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_unit, Matrix.one_mulVec]
    exact congrFun this i
  have hpA : ∀ j, (D.adjMat.transpose.mulVec p) j = 1 := fun j => by
    have hAT_unit : IsUnit D.adjMat.transpose.det := by rwa [Matrix.det_transpose]
    have : D.adjMat.transpose.mulVec p = fun _ => 1 := by
      show D.adjMat.transpose.mulVec (D.adjMat.transpose⁻¹.mulVec (fun _ => 1)) = fun _ => 1
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAT_unit, Matrix.one_mulVec]
    exact congrFun this j
  -- Strong connectivity: proper terminal component would contradict minimality!
  have hsc : ∀ i j : Fin h, ∃ k : ℕ, 1 ≤ k ∧ D.hasWalk k i j := by
    intro i j
    let R : Finset (Fin h) := Finset.univ.filter fun v => ∃ k : ℕ, 1 ≤ k ∧ D.hasWalk k i v
    have hR_ne : R.Nonempty := by
      have hi := hAx i
      change ∑ j : Fin h, D.adjMat i j * x j = 1 at hi
      rw [D.adjMat_mulVec_eq_sum_outNbrs x i] at hi
      have ho : (D.outNbrs i).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; rw [he] at hi; norm_num at hi
      obtain ⟨v, hv⟩ := ho
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, le_rfl, v, (Finset.mem_filter.mp hv).2, rfl⟩⟩
    have hR_closed : ∀ a ∈ R, ∀ c : Fin h, D.adj a c = true → c ∈ R := fun a ha c hac => by
      obtain ⟨k, hk, hwa⟩ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + 1, by omega, D.hasWalk_trans hwa ⟨c, hac, rfl⟩⟩
    by_contra hnot
    have hR_prop : R ≠ Finset.univ := fun heq => by
      have hjR : j ∈ R := heq ▸ Finset.mem_univ j
      exact hnot (Finset.mem_filter.mp hjR).2
    refine hmin.no_proper_witness R hR_ne hR_prop x (fun a _ => le_of_lt (hx_pos a)) (fun a haR => ?_)
    have hval : ∑ c ∈ R, K a c * x c = 1 - b * ∑ c ∈ R, x c := by
      simp only [K, Matrix.sub_apply, Matrix.smul_apply, allOnesMat, Matrix.of_apply,
        smul_eq_mul, mul_one, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hfull : ∑ c ∈ R, D.adjMat a c * x c = (D.adjMat.mulVec x) a :=
        Finset.sum_subset (Finset.subset_univ R) fun c _ hcn => by
          have hna : D.adj a c = false := by
            cases hd : D.adj a c; rfl; exact absurd (hR_closed a haR c hd) hcn
          simp [OrientedDigraph.adjMat, hna]
      rw [hfull, hAx a]
    have hsumR_lt : b * ∑ c ∈ R, x c < 1 := by
      have hle : ∑ c ∈ R, x c ≤ ∑ c, x c := Finset.sum_le_univ_sum_of_nonneg fun c => le_of_lt (hx_pos c)
      have : b * ∑ c, x c < 1 := by
        rw [hx_sum]; have := (div_lt_div_iff₀ h1bL_pos hb).mp hs_lt
        rw [mul_div_assoc']; rw [div_lt_one h1bL_pos]; linarith
      nlinarith
    rw [hval]; linarith
  -- Row & column coordinatewise incomparability!
  have hrow_incomp : ∀ i j : Fin h, i ≠ j → ¬∀ k, D.adjMat i k ≤ D.adjMat j k := by
    intro i j hij hle
    by_cases heq : ∀ k, D.adjMat i k = D.adjMat j k
    · exact (isUnit_iff_ne_zero.mp hA_unit) (Matrix.det_zero_of_row_eq hij (funext heq))
    · push Not at heq; obtain ⟨k0, hk0⟩ := heq
      have hlt : D.adjMat i k0 < D.adjMat j k0 := lt_of_le_of_ne (hle k0) hk0
      have hsum_lt : (D.adjMat.mulVec x) i < (D.adjMat.mulVec x) j :=
        Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_right (hle k) (le_of_lt (hx_pos k)))
          ⟨k0, Finset.mem_univ k0, mul_lt_mul_of_pos_right hlt (hx_pos k0)⟩
      linarith [hAx i, hAx j]
  have hcol_incomp : ∀ i j : Fin h, i ≠ j → ¬∀ k, D.adjMat k i ≤ D.adjMat k j := by
    intro i j hij hle
    by_cases heq : ∀ k, D.adjMat k i = D.adjMat k j
    · have hAT_unit : IsUnit D.adjMat.transpose.det := by rwa [Matrix.det_transpose]
      exact (isUnit_iff_ne_zero.mp hAT_unit)
        (Matrix.det_zero_of_row_eq (M := D.adjMat.transpose) hij (funext heq))
    · push Not at heq; obtain ⟨k0, hk0⟩ := heq
      have hlt : D.adjMat k0 i < D.adjMat k0 j := lt_of_le_of_ne (hle k0) hk0
      have hsum_lt : (D.adjMat.transpose.mulVec p) i < (D.adjMat.transpose.mulVec p) j :=
        Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_right (hle k) (le_of_lt (hp_pos k)))
          ⟨k0, Finset.mem_univ k0, mul_lt_mul_of_pos_right hlt (hp_pos k0)⟩
      linarith [hpA i, hpA j]
  -- Odd-cycle-count surplus!
  have hsurplus : cycleCoverCountEven D < cycleCoverCountOdd D := by
    have h1 := adjMat_det_eq_cycleCovers D
    have : (cycleCoverCountEven D : ℝ) < (cycleCoverCountOdd D : ℝ) := by linarith
    exact_mod_cast this
  -- Every cycle in every cycle cover has length `≥ q + 1` under `QFree(q)`!
  have hcyc_len : ¬D.hasDirectedCycleLe q →
      ∀ σ : Equiv.Perm (Fin h), (∀ i, D.adj i (σ i) = true) →
        ∀ c ∈ σ.cycleFactorsFinset, q + 1 ≤ c.support.card := by
    intro hfree σ hcov c hc
    have hcycle : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    have hagree : ∀ v ∈ c.support, c v = σ v := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
    have hcycle' : c.IsCycle := hcycle
    obtain ⟨v0, hv0_ne, _⟩ := hcycle
    have hv0 : v0 ∈ c.support := Equiv.Perm.mem_support.mpr hv0_ne
    let Lc := c.support.card
    have hLc_pos : 1 ≤ Lc := Finset.card_pos.mpr ⟨v0, hv0⟩
    have hmem : ∀ t : ℕ, c^[t] v0 ∈ c.support := fun t => by
      induction t with
      | zero => exact hv0
      | succ t iht =>
          rw [Function.iterate_succ_apply']
          exact Equiv.Perm.apply_mem_support.mpr iht
    have hwalk : ∀ t : ℕ, D.hasWalk t v0 (c^[t] v0) := fun t => by
      induction t with
      | zero => exact rfl
      | succ t ih =>
          have hadj : D.adj (c^[t] v0) (c (c^[t] v0)) = true := by
            rw [hagree _ (hmem t)]; exact hcov _
          have hstep : D.hasWalk 1 (c^[t] v0) (c (c^[t] v0)) := ⟨_, hadj, rfl⟩
          simpa [Function.iterate_succ_apply'] using D.hasWalk_trans ih hstep
    have hret : c^[Lc] v0 = v0 := by
      have hord : orderOf c = Lc := Equiv.Perm.IsCycle.orderOf hcycle'
      calc c^[Lc] v0 = (c ^ Lc) v0 := (congrFun (Equiv.Perm.coe_pow c Lc) v0).symm
        _ = (c ^ orderOf c) v0 := by rw [hord]
        _ = (1 : Equiv.Perm (Fin h)) v0 := by rw [pow_orderOf_eq_one]
        _ = v0 := rfl
    by_contra hlt; push Not at hlt
    exact hfree ⟨Lc, hLc_pos, by omega, v0, by have hw := hwalk Lc; rwa [hret] at hw⟩
  exact ⟨hdet_sign, hA_unit, hx_pos, hp_pos, ⟨hx_sum, hp_sum, hs_lt⟩,
    hsc, hrow_incomp, hcol_incomp, hsurplus, hcyc_len⟩

/-! ### Part 3 — Positive Word-Counting Criterion (`V47` §4, Eqs. 5–11) -/

/-- Exact finite set of valid row-word tuples with `m` occurrences of every letter (`V47` §4, Eq. 5).
    Encoded canonically as multiplicity matrices `c : Fin h → Fin h → ℕ` (`c i j` = number of
    occurrences of letter `j` in row `i`'s word) weighted by the multinomial factor
    `(∑_j c i j)! / ∏_j (c i j)!` — identical to the finite sum over ordered word tuples! -/
def isValidCountMat {h : ℕ} (D : OrientedDigraph h) (m : ℕ) (c : Fin h → Fin h → ℕ) : Bool :=
  decide ((∀ i j : Fin h, 0 < c i j → D.adj i j = true) ∧
    (∀ j : Fin h, ∑ i : Fin h, c i j = m))

/-- Finite type of valid multiplicity matrices `c : Fin h → Fin h → ℕ` with column sums `m`. -/
def validCountMats {h : ℕ} (D : OrientedDigraph h) (m : ℕ) :
    Finset (Fin h → Fin h → Fin (m + 1)) :=
  Finset.univ.filter fun c =>
    (∀ i j : Fin h, 0 < (c i j).val → D.adj i j = true) ∧
    (∀ j : Fin h, ∑ i : Fin h, (c i j).val = m)

/-- **Positive word-counting coefficient `Z_m(A, t)` (`V47` §4, Eq. 5):**
    `Z_m(A, t) = [z_1^m ⋯ z_h^m] ∏_i 1 / (d_i + t - ∑_j A_{ij} z_j)`.
    All terms are strictly positive, and the sum is finite over all valid word tuples! -/
noncomputable def wordCountZm {h : ℕ} (D : OrientedDigraph h) (t : ℝ) (m : ℕ) : ℝ :=
  ∑ c ∈ validCountMats D m,
    ∏ i : Fin h,
      (((∑ j : Fin h, (c i j).val).factorial : ℝ) /
        ∏ j : Fin h, ((c i j).val.factorial : ℝ)) *
      ((D.outDeg i : ℝ) + t) ^ (-(1 + (∑ j : Fin h, (c i j).val) : ℤ))

/-- **Integral representation of `Z_m(A, t)` (`V47` §4, Eq. 8):**
    `∫_{u > 0} e^{-t ∑ u_i} ∏_j e^{-(Aᵀ u)_j} (Aᵀ u)_j^m / m! du`. -/
noncomputable def wordIntegralZm {h : ℕ} (D : OrientedDigraph h) (t : ℝ) (m : ℕ) : ℝ :=
  ∫ u in Set.univ.pi (fun _ : Fin h => Set.Ioi (0 : ℝ)),
    Real.exp (-t * ∑ i : Fin h, u i) *
      ∏ j : Fin h,
        Real.exp (-(D.adjMat.transpose.mulVec u) j) *
        ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ)

/-- Every term of `wordCountZm` is nonnegative for `t > 0`. -/
lemma wordCountZm_nonneg {h : ℕ} (D : OrientedDigraph h) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    0 ≤ wordCountZm D t m :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ =>
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
      (zpow_nonneg (by positivity) _)

/-- Exact multinomial expansion: `(∑_i a_i)^m / m! = ∑_{k, ∑ k_i = m} ∏_i a_i^{k_i} / k_i!`. -/
private lemma pow_div_factorial_eq_sum {h : ℕ} (a : Fin h → ℝ) (m : ℕ) :
    (∑ i : Fin h, a i) ^ m / (m.factorial : ℝ) =
    ∑ k ∈ (Finset.univ : Finset (Fin h → Fin (m + 1))).filter (fun k => ∑ i, (k i).val = m),
      ∏ i : Fin h, a i ^ (k i).val / ((k i).val.factorial : ℝ) := by
  induction m with
  | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      have huniq : (Finset.univ : Finset (Fin h → Fin 1)).filter (fun k => ∑ i, (k i).val = 0) =
          {fun _ => 0} := by ext k; simp [funext_iff, Fin.eq_zero]
      rw [huniq, Finset.sum_singleton]; simp
  | succ m ih =>
      rw [pow_succ, show (∑ i : Fin h, a i) ^ m * (∑ i : Fin h, a i) / ((m + 1).factorial : ℝ) =
          ((∑ i : Fin h, a i) ^ m / (m.factorial : ℝ)) * (∑ j : Fin h, a j) / ((m + 1 : ℕ) : ℝ) by
        rw [Nat.factorial_succ]; push_cast; field_simp, ih, Finset.sum_mul, Finset.sum_div]
      -- Swap sums and compare coefficients of each `k'` with `∑ k' = m + 1`!
      let S (n : ℕ) := (Finset.univ : Finset (Fin h → Fin (n + 1))).filter (fun k => ∑ i, (k i).val = n)
      calc ∑ k ∈ S m, ((∏ i, a i ^ (k i).val / ((k i).val.factorial : ℝ)) * (∑ j : Fin h, a j)) / ((m + 1 : ℕ) : ℝ)
          = ∑ k ∈ S m, (∑ j : Fin h, (∏ i, a i ^ (k i).val / ((k i).val.factorial : ℝ)) * a j) / ((m + 1 : ℕ) : ℝ) :=
              Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
        _ = ∑ k ∈ S m, ∑ j : Fin h,
              (∏ i : Fin h, a i ^ ((k i).val + if i = j then 1 else 0) /
                (((k i).val + if i = j then 1 else 0).factorial : ℝ)) *
              (((k j).val + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
              congr 1
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
                  ← Finset.mul_prod_erase Finset.univ
                    (fun i => a i ^ ((k i).val + if i = j then 1 else 0) /
                      (((k i).val + if i = j then 1 else 0).factorial : ℝ)) (Finset.mem_univ j)]
              have hr : ∏ i ∈ Finset.univ.erase j,
                    a i ^ ((k i).val + if i = j then 1 else 0) /
                      (((k i).val + if i = j then 1 else 0).factorial : ℝ) =
                  ∏ i ∈ Finset.univ.erase j, a i ^ (k i).val / ((k i).val.factorial : ℝ) :=
                Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
              rw [hr]; simp only [↓reduceIte, pow_succ, Nat.factorial_succ]
              have hne : ((k j).val + 1 : ℝ) ≠ 0 := by positivity
              push_cast; field_simp [hne]
        _ = ∑ k' ∈ S (m + 1),
              (∑ j : Fin h, if 0 < (k' j).val then
                (((k' j).val : ℝ) / ((m + 1 : ℕ) : ℝ)) *
                  ∏ i : Fin h, a i ^ (k' i).val / ((k' i).val.factorial : ℝ) else 0) := by
              rw [Finset.sum_comm]
              conv_rhs => rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_filter (s := S (m + 1)) (p := fun k' => 0 < (k' j).val)]
              refine Finset.sum_bij
                (fun k hk => fun i =>
                  ⟨(k i).val + if i = j then 1 else 0, by
                    have hsum := (Finset.mem_filter.mp hk).2
                    have hle : (k i).val ≤ ∑ x : Fin h, (k x).val :=
                      Finset.single_le_sum (f := fun x => (k x).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                    split_ifs <;> omega⟩)
                (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simp_rw [Finset.sum_add_distrib]; simp [(Finset.mem_filter.mp hk).2]⟩, by simp⟩)
                (fun k1 _ k2 _ heq => funext fun i => Fin.ext (by
                  have := congrArg Fin.val (congrFun heq i); dsimp at this; omega))
                (fun k' hk' => by
                  obtain ⟨hk'm, hk'pos⟩ := Finset.mem_filter.mp hk'
                  have hk'sum := (Finset.mem_filter.mp hk'm).2
                  let k : Fin h → Fin (m + 1) := fun i =>
                    ⟨(k' i).val - if i = j then 1 else 0, by
                      by_cases hij : i = j
                      · subst hij; simp; have hle := Finset.single_le_sum (s := Finset.univ)
                          (f := fun x => (k' x).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                        omega
                      · simp only [hij, ↓reduceIte, Nat.sub_zero]
                        have hle : (k' i).val + (k' j).val ≤ ∑ x : Fin h, (k' x).val :=
                          calc (k' i).val + (k' j).val = ∑ x ∈ ({i, j} : Finset (Fin h)), (k' x).val := by
                                rw [Finset.sum_pair hij]
                            _ ≤ ∑ x : Fin h, (k' x).val :=
                                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
                        omega⟩
                  refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, funext fun i => Fin.ext ?_⟩
                  · have hsum_add : (∑ i : Fin h, (k i).val) + 1 = ∑ i : Fin h, (k' i).val := by
                      rw [← Finset.add_sum_erase Finset.univ (fun i => (k i).val) (Finset.mem_univ j),
                          ← Finset.add_sum_erase Finset.univ (fun i => (k' i).val) (Finset.mem_univ j)]
                      have hr : ∑ i ∈ Finset.univ.erase j, (k i).val =
                          ∑ i ∈ Finset.univ.erase j, (k' i).val :=
                        Finset.sum_congr rfl fun i hi => by simp [k, (Finset.mem_erase.mp hi).1]
                      rw [hr]; simp [k]; omega
                    omega
                  · dsimp [k]; by_cases hij : i = j
                    · subst hij; simp; omega
                    · simp [hij])
                (fun k _ => by simp [mul_div_assoc]; ring)
        _ = ∑ k' ∈ S (m + 1), ∏ i : Fin h, a i ^ (k' i).val / ((k' i).val.factorial : ℝ) := by
              refine Finset.sum_congr rfl fun k' hk' => ?_
              have : (∑ j : Fin h, if 0 < (k' j).val then
                  (((k' j).val : ℝ) / ((m + 1 : ℕ) : ℝ)) *
                    ∏ i : Fin h, a i ^ (k' i).val / ((k' i).val.factorial : ℝ) else 0) =
                  ((∑ j : Fin h, (k' j).val : ℝ) / ((m + 1 : ℕ) : ℝ)) *
                    ∏ i : Fin h, a i ^ (k' i).val / ((k' i).val.factorial : ℝ) := by
                rw [Finset.sum_div, Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => ?_
                split_ifs with hp
                · rfl
                · have : (k' j).val = 0 := by omega
                  simp [this]
              rw [this, show (∑ j : Fin h, (k' j).val : ℝ) = ((m + 1 : ℕ) : ℝ) by
                exact_mod_cast (Finset.mem_filter.mp hk').2, div_self (by positivity), one_mul]

/-- Helper: exact expansion of the `Eq. (8)` integrand as a finite sum over `validCountMats D m`. -/
private lemma wordIntegrand_eq_sum_validCountMats {h : ℕ} (D : OrientedDigraph h) (t : ℝ)
    (m : ℕ) (u : Fin h → ℝ) :
    Real.exp (-t * ∑ i : Fin h, u i) *
      (∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j) *
        ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ)) =
    ∑ c ∈ validCountMats D m,
      ∏ i : Fin h,
        (u i ^ (∑ j : Fin h, (c i j).val) * Real.exp (-((D.outDeg i : ℝ) + t) * u i)) /
          ∏ j : Fin h, ((c i j).val.factorial : ℝ) := by
  have hexp_sum :
      Real.exp (-t * ∑ i : Fin h, u i) *
        ∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j) =
      ∏ i : Fin h, Real.exp (-((D.outDeg i : ℝ) + t) * u i) := by
    rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_sum]
    congr 1
    have hsum1 : ∑ j : Fin h, -(D.adjMat.transpose.mulVec u) j =
        -∑ i : Fin h, (D.outDeg i : ℝ) * u i := by
      simp_rw [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_neg_distrib]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, D.adjMat_row_sum i]
    rw [hsum1, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  let S_m := (Finset.univ : Finset (Fin h → Fin (m + 1))).filter (fun k => ∑ i, (k i).val = m)
  have h1 : ∀ j : Fin h, ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ) =
      ∑ k ∈ S_m, ∏ i : Fin h, (D.adjMat i j * u i) ^ (k i).val / ((k i).val.factorial : ℝ) := fun j => by
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
      pow_div_factorial_eq_sum (fun i => D.adjMat i j * u i) m
  have hprod_exp :
      (∏ j : Fin h, ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ)) =
      ∑ c ∈ validCountMats D m,
        ∏ i : Fin h, u i ^ (∑ j : Fin h, (c i j).val) / ∏ j : Fin h, ((c i j).val.factorial : ℝ) := by
    calc (∏ j : Fin h, ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ))
        = ∏ j : Fin h, ∑ k ∈ S_m, ∏ i : Fin h, (D.adjMat i j * u i) ^ (k i).val / ((k i).val.factorial : ℝ) :=
            Finset.prod_congr rfl fun j _ => h1 j
      _ = ∑ p ∈ Finset.univ.pi fun _ : Fin h => S_m,
            ∏ j ∈ Finset.univ.attach,
              ∏ i : Fin h, (D.adjMat i j.1 * u i) ^ (p j.1 j.2 i).val / ((p j.1 j.2 i).val.factorial : ℝ) :=
            Finset.prod_sum _ _ _
      _ = ∑ c ∈ Finset.univ.filter (fun c : Fin h → Fin h → Fin (m + 1) => ∀ j, ∑ i, (c i j).val = m),
            ∏ i : Fin h, ∏ j : Fin h, (D.adjMat i j * u i) ^ (c i j).val / ((c i j).val.factorial : ℝ) :=
            Finset.sum_bij (fun p _ i j => p j (Finset.mem_univ j) i)
              (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j =>
                (Finset.mem_filter.mp (Finset.mem_pi.mp hp j (Finset.mem_univ j))).2⟩)
              (fun _ _ _ _ heq => funext fun j => funext fun _ => funext fun i =>
                congrFun (congrFun heq i) j)
              (fun c hc => ⟨fun j _ i => c i j,
                Finset.mem_pi.mpr fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2 j⟩,
                rfl⟩)
              (fun p _ => by
                rw [Finset.prod_attach Finset.univ
                  (fun j => ∏ i : Fin h, (D.adjMat i j * u i) ^ (p j (Finset.mem_univ j) i).val /
                    ((p j (Finset.mem_univ j) i).val.factorial : ℝ))]
                exact Finset.prod_comm)
      _ = ∑ c ∈ validCountMats D m,
            ∏ i : Fin h, ∏ j : Fin h, (D.adjMat i j * u i) ^ (c i j).val / ((c i j).val.factorial : ℝ) := by
            symm
            refine Finset.sum_subset (fun c hc => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hc).2).2⟩) (fun c hc hnot => ?_)
            have hbad : ∃ i j : Fin h, 0 < (c i j).val ∧ D.adj i j = false := by
              by_contra hall; push Not at hall
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun i j hp => Bool.eq_true_of_not_eq_false (hall i j hp), (Finset.mem_filter.mp hc).2⟩)
            obtain ⟨i0, j0, hpos, hf⟩ := hbad
            exact Finset.prod_eq_zero (Finset.mem_univ i0)
              (Finset.prod_eq_zero (Finset.mem_univ j0)
                (by simp [OrientedDigraph.adjMat, hf, zero_pow (Nat.ne_of_gt hpos)]))
      _ = ∑ c ∈ validCountMats D m,
            ∏ i : Fin h, u i ^ (∑ j : Fin h, (c i j).val) / ∏ j : Fin h, ((c i j).val.factorial : ℝ) := by
            refine Finset.sum_congr rfl fun c hc => Finset.prod_congr rfl fun i _ => ?_
            have hadj_c := (Finset.mem_filter.mp hc).2.1
            rw [Finset.prod_div_distrib, ← Finset.prod_pow_eq_pow_sum]
            congr 1; refine Finset.prod_congr rfl fun j _ => ?_
            by_cases hpos : 0 < (c i j).val
            · simp [OrientedDigraph.adjMat, hadj_c i j hpos]
            · have hz : (c i j).val = 0 := by omega
              simp [hz]
  have hsplit : (∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j) *
        ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ)) =
      (∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j)) *
      (∏ j : Fin h, ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ)) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => by ring
  rw [hsplit, ← mul_assoc, hexp_sum, hprod_exp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by ring

/-- Helper: integrability of the `Eq. (8)` integrand on the positive orthant for `t > 0`. -/
private lemma integrableOn_wordIntegrand {h : ℕ} (D : OrientedDigraph h) {t : ℝ} (ht : 0 < t)
    (m : ℕ) :
    IntegrableOn (fun u : Fin h → ℝ =>
      Real.exp (-t * ∑ i : Fin h, u i) *
        ∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j) *
          ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ))
      (Set.univ.pi fun _ : Fin h => Set.Ioi (0 : ℝ)) volume := by
  have hrew : (fun u : Fin h → ℝ =>
      Real.exp (-t * ∑ i : Fin h, u i) *
        ∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j) *
          ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ)) =
      fun u => ∑ c ∈ validCountMats D m,
        ∏ i : Fin h,
          (u i ^ (∑ j : Fin h, (c i j).val) * Real.exp (-((D.outDeg i : ℝ) + t) * u i)) /
            ∏ j : Fin h, ((c i j).val.factorial : ℝ) :=
    funext fun u => wordIntegrand_eq_sum_validCountMats D t m u
  rw [hrew]
  refine integrable_finsetSum (validCountMats D m) fun c _ => ?_
  have hpi : (volume : Measure (Fin h → ℝ)).restrict (Set.univ.pi fun _ : Fin h => Set.Ioi (0 : ℝ)) =
      Measure.pi fun _ : Fin h => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  change Integrable _ _; rw [hpi]
  exact Integrable.fintype_prod fun i =>
    (integrableOn_pow_mul_exp_neg_mul_Ioi_nat _ (by positivity)).div_const _

/-- **Exact identity `Eq. (5) = Eq. (8)` (`V47` §4.1):**
    `wordCountZm D t m = wordIntegralZm D t m` for all `t > 0` and `m : ℕ`! -/
theorem wordCountZm_eq_wordIntegralZm {h : ℕ} (D : OrientedDigraph h) {t : ℝ} (ht : 0 < t)
    (m : ℕ) : wordCountZm D t m = wordIntegralZm D t m := by
  let posOrth : Set (Fin h → ℝ) := Set.univ.pi fun _ => Set.Ioi (0 : ℝ)
  symm
  unfold wordIntegralZm
  simp_rw [wordIntegrand_eq_sum_validCountMats D t m]
  have hint_c : ∀ c ∈ validCountMats D m,
      IntegrableOn (fun u : Fin h → ℝ =>
        ∏ i : Fin h, (u i ^ (∑ j : Fin h, (c i j).val) * Real.exp (-((D.outDeg i : ℝ) + t) * u i)) /
          ∏ j : Fin h, ((c i j).val.factorial : ℝ)) posOrth volume := fun c _ => by
    have hpi : (volume : Measure (Fin h → ℝ)).restrict posOrth =
        Measure.pi fun _ : Fin h => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
      rw [volume_pi, Measure.restrict_pi_pi]
    change Integrable _ _; rw [hpi]
    exact Integrable.fintype_prod fun i =>
      (integrableOn_pow_mul_exp_neg_mul_Ioi_nat _ (by positivity)).div_const _
  rw [MeasureTheory.integral_finsetSum _ hint_c]
  unfold wordCountZm
  refine Finset.sum_congr rfl fun c _ => ?_
  have hpi : (volume : Measure (Fin h → ℝ)).restrict posOrth =
      Measure.pi fun _ : Fin h => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [hpi, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (i : Fin h) (u : ℝ) => (u ^ (∑ j : Fin h, (c i j).val) * Real.exp (-((D.outDeg i : ℝ) + t) * u)) /
      ∏ j : Fin h, ((c i j).val.factorial : ℝ))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_div, integral_pow_mul_exp_neg_mul_Ioi_nat _ (by positivity)]
  rw [show (-(1 + (∑ j : Fin h, (c i j).val) : ℤ)) = -((∑ j : Fin h, (c i j).val + 1 : ℕ) : ℤ) by
    push_cast; ring, zpow_neg, zpow_natCast]
  ring

/-- Helper: separating hyperplane gives `y ≥ 0`, `A y ≤ 1`, `∑ y = q` whenever `D.rev`
    has no strict `1/q`-test (`V47` §4.1). -/
lemma exists_sub_one_vec_of_rev_no_strict_test {h q : ℕ} (hh : 0 < h) (hq : 1 ≤ q)
    (D : OrientedDigraph h)
    (hno_rev : ∀ r : Fin h → ℝ, ¬PassesStrictTest D.rev.adjMat (1 / (q : ℝ)) r) :
    ∃ y : Fin h → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ i, (D.adjMat.mulVec y) i ≤ 1) ∧ ∑ i, y i = (q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  let M : Matrix (Fin h) (Fin h) ℝ := D.adjMat.transpose - (1 / (q : ℝ)) • allOnesMat h
  rcases exists_dual_or_strict_primal hh M with ⟨y, hy_nn, hy_sum, hy_le⟩ | ⟨r, hr_nn, hr_sum, hr_pos⟩
  · refine ⟨fun i => (q : ℝ) * y i, fun i => mul_nonneg (le_of_lt hqR) (hy_nn i), fun i => ?_, ?_⟩
    · have hi := hy_le i
      have hmt : (M.transpose.mulVec y) i = (D.adjMat.mulVec y) i - 1 / (q : ℝ) := by
        simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
          Matrix.smul_apply, allOnesMat, Matrix.of_apply, smul_eq_mul, mul_one,
          sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hy_sum]
      rw [hmt] at hi
      have hmul : (D.adjMat.mulVec (fun k => (q : ℝ) * y k)) i = (q : ℝ) * (D.adjMat.mulVec y) i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hmul]; have := mul_le_mul_of_nonneg_left hi (le_of_lt hqR)
      field_simp [ne_of_gt hqR] at this; linarith
    · rw [← Finset.mul_sum, hy_sum, mul_one]
  · exfalso
    refine hno_rev r ⟨⟨hr_nn, hr_sum⟩, fun i _ => ?_⟩
    have hi := hr_pos i
    have hrev_eq : D.rev.adjMat = D.adjMat.transpose := by
      ext a b; rfl
    rw [hrev_eq]
    have hm : (M.mulVec r) i = (D.adjMat.transpose.mulVec r) i - 1 / (q : ℝ) := by
      simp only [M, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
        allOnesMat, Matrix.of_apply, smul_eq_mul, mul_one,
        sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hr_sum]
    rw [hm] at hi
    linarith

/-- **Upper Estimate `Eq. (9)` (`V47` §4.1):**
    Whenever `D.rev` has no strict `1/q`-test (in particular under `LiteralAllQCH q` when
    `D` is `QFree(q)`), `|det A| * Z_m(A, t) * (1 + t)^{q(m+1)} ≤ 1` for all `h > 0, t > 0, m : ℕ`! -/
theorem wordCountZm_upper_bound {h q : ℕ} (hh_pos : 0 < h) (hq : 1 ≤ q) (D : OrientedDigraph h)
    (hno_rev : ∀ r : Fin h → ℝ, ¬PassesStrictTest D.rev.adjMat (1 / (q : ℝ)) r)
    {t : ℝ} (ht : 0 < t) (m : ℕ) :
    |D.adjMat.det| * wordCountZm D t m * (1 + t) ^ (q * (m + 1)) ≤ 1 := by
  by_cases hdet0 : D.adjMat.det = 0
  · simp [hdet0]
  have hA_unit : IsUnit D.adjMat.det := isUnit_iff_ne_zero.mpr hdet0
  have hAT_unit : IsUnit D.adjMat.transpose.det := by rwa [Matrix.det_transpose]
  obtain ⟨y, hy_nn, hy_row, hy_sum⟩ := exists_sub_one_vec_of_rev_no_strict_test hh_pos hq D hno_rev
  -- Each `y_j ≤ 1` because column `j` of `A` is nonzero (since `det A ≠ 0`)!
  have hy_le1 : ∀ j : Fin h, y j ≤ 1 := fun j => by
    have hcol_ne : ∃ i : Fin h, D.adjMat i j = 1 := by
      by_contra hall; push Not at hall
      have h0 : ∀ i, D.adjMat i j = 0 := fun i => by
        dsimp [OrientedDigraph.adjMat] at hall ⊢
        cases ha : D.adj i j
        · rfl
        · exact absurd (by simp [ha]) (hall i)
      exact hdet0 (Matrix.det_eq_zero_of_column_eq_zero j h0)
    obtain ⟨i, hi⟩ := hcol_ne
    have hrow := hy_row i
    have hsingle : D.adjMat i j * y j ≤ (D.adjMat.mulVec y) i :=
      Finset.single_le_sum (fun k _ => mul_nonneg (D.adjMat_nonneg i k) (hy_nn k)) (Finset.mem_univ j)
    rw [hi, one_mul] at hsingle; linarith
  -- Change of variables `v = Aᵀ u` in `wordIntegralZm`!
  let posOrth : Set (Fin h → ℝ) := Set.univ.pi fun _ => Set.Ioi (0 : ℝ)
  have hstep1 : |D.adjMat.det| * wordIntegralZm D t m ≤
      ∏ j : Fin h, ((1 + t * y j) ^ (m + 1))⁻¹ := by
    let g (v : Fin h → ℝ) : ℝ :=
      ∏ j : Fin h, v j ^ m * Real.exp (-(1 + t * y j) * v j) / (m.factorial : ℝ)
    have hle_pt : ∀ u ∈ posOrth,
        Real.exp (-t * ∑ i : Fin h, u i) *
          (∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j) *
            ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ)) ≤
        g (D.adjMat.transpose.mulVec u) := fun u hu => by
      have hv_nn : ∀ j, 0 ≤ (D.adjMat.transpose.mulVec u) j := fun j => by
        show 0 ≤ ∑ i : Fin h, D.adjMat i j * u i
        exact Finset.sum_nonneg fun i _ => mul_nonneg (D.adjMat_nonneg i j) (le_of_lt (hu i (Set.mem_univ i)))
      have hy_le_sum : dotProduct y (D.adjMat.transpose.mulVec u) ≤ ∑ i : Fin h, u i := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        calc ∑ i : Fin h, (D.adjMat.mulVec y) i * u i
            ≤ ∑ i : Fin h, 1 * u i :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hy_row i) (le_of_lt (hu i (Set.mem_univ i)))
          _ = ∑ i : Fin h, u i := by simp
      have hexp_le : Real.exp (-t * ∑ i : Fin h, u i) ≤
          Real.exp (-t * dotProduct y (D.adjMat.transpose.mulVec u)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hfactor_eq : Real.exp (-t * dotProduct y (D.adjMat.transpose.mulVec u)) *
            (∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j) *
              ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ)) =
          g (D.adjMat.transpose.mulVec u) := by
        dsimp [g]
        have he : Real.exp (-t * dotProduct y (D.adjMat.transpose.mulVec u)) =
            ∏ j : Fin h, Real.exp (-t * y j * (D.adjMat.transpose.mulVec u) j) := by
          rw [← Real.exp_sum, dotProduct, Finset.mul_sum]
          exact congrArg Real.exp (Finset.sum_congr rfl fun j _ => by ring)
        rw [he, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hre : Real.exp (-t * y j * (D.adjMat.transpose.mulVec u) j) *
              Real.exp (-(D.adjMat.transpose.mulVec u) j) =
            Real.exp (-(1 + t * y j) * (D.adjMat.transpose.mulVec u) j) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination (((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ)) * hre
      have hprod_nn : 0 ≤ ∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j) *
          ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ) :=
        Finset.prod_nonneg fun j _ => div_nonneg
          (mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (hv_nn j) m)) (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_right hexp_le hprod_nn).trans_eq hfactor_eq
    let Lclm : (Fin h → ℝ) →L[ℝ] (Fin h → ℝ) := (D.adjMat.transpose.mulVecLin).toContinuousLinearMap
    have hinj : Set.InjOn Lclm posOrth := fun u _ v _ huv => by
      have huv' : D.adjMat.transpose.mulVec u = D.adjMat.transpose.mulVec v := huv
      have h1 := congrArg D.adjMat.transpose⁻¹.mulVec huv'
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAT_unit,
        Matrix.one_mulVec, Matrix.one_mulVec] at h1
      exact h1
    have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).measurableSet
      (fun u _ => Lclm.hasFDerivAt.hasFDerivWithinAt) hinj g
    have hdet_eq : ∀ u, |(fderiv ℝ Lclm u).det| = |D.adjMat.det| := fun u => by
      rw [Lclm.fderiv]; congr 1
      rw [show Lclm.det = LinearMap.det (Matrix.toLin' D.adjMat.transpose) from rfl,
        LinearMap.det_toLin', Matrix.det_transpose]
    have himg_sub : Lclm '' posOrth ⊆ Set.univ.pi (fun _ => Set.Ici (0 : ℝ)) := by
      rintro _ ⟨u, hu, rfl⟩ j _
      show 0 ≤ ∑ i : Fin h, D.adjMat i j * u i
      exact Finset.sum_nonneg fun i _ => mul_nonneg (D.adjMat_nonneg i j) (le_of_lt (hu i (Set.mem_univ i)))
    have hg_int_pos : IntegrableOn g posOrth volume := by
      have hpi : (volume : Measure (Fin h → ℝ)).restrict posOrth =
          Measure.pi fun _ : Fin h => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
        rw [volume_pi, Measure.restrict_pi_pi]
      change Integrable _ _; rw [hpi]
      exact Integrable.fintype_prod fun j =>
        (integrableOn_pow_mul_exp_neg_mul_Ioi_nat m (by nlinarith [hy_nn j])).div_const _
    have hg_val : ∫ v in posOrth, g v = ∏ j : Fin h, ((1 + t * y j) ^ (m + 1))⁻¹ := by
      have hpi : (volume : Measure (Fin h → ℝ)).restrict posOrth =
          Measure.pi fun _ : Fin h => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
        rw [volume_pi, Measure.restrict_pi_pi]
      rw [hpi, MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (j : Fin h) (v : ℝ) => v ^ m * Real.exp (-(1 + t * y j) * v) / (m.factorial : ℝ))]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [MeasureTheory.integral_div, integral_pow_mul_exp_neg_mul_Ioi_nat m (by nlinarith [hy_nn j])]
      have hfne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hfne]
    have hint_int : IntegrableOn (fun u : Fin h → ℝ =>
        Real.exp (-t * ∑ i : Fin h, u i) *
          ∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j) *
            ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ)) posOrth volume :=
      integrableOn_wordIntegrand D ht m
    have hint_gL : IntegrableOn (fun u => g (Lclm u)) posOrth volume := by
      have hge : IntegrableOn g (Lclm '' posOrth) volume :=
        (hg_int_pos.congr_set_ae (Measure.ae_eq_set_pi fun _ _ => MeasureTheory.Ioi_ae_eq_Ici.symm)).mono_set himg_sub
      have hpull := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
        (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).measurableSet
        (fun u _ => Lclm.hasFDerivAt.hasFDerivWithinAt) hinj g).mp hge
      have hpos_det : 0 < |D.adjMat.det| := abs_pos.mpr hdet0
      have hdet_clm : |Lclm.det| = |D.adjMat.det| := by
        congr 1; rw [show Lclm.det = LinearMap.det (Matrix.toLin' D.adjMat.transpose) from rfl,
          LinearMap.det_toLin', Matrix.det_transpose]
      have heq_f : (fun u => |Lclm.det| • g (Lclm u)) = fun u => |D.adjMat.det| * g (Lclm u) :=
        funext fun u => by rw [hdet_clm, smul_eq_mul]
      rw [heq_f] at hpull
      exact (hpull.const_mul |D.adjMat.det|⁻¹).congr
        (Filter.Eventually.of_forall fun u => inv_mul_cancel_left₀ (ne_of_gt hpos_det) (g (Lclm u)))
    have hdet_clm : |Lclm.det| = |D.adjMat.det| := by
      congr 1; rw [show Lclm.det = LinearMap.det (Matrix.toLin' D.adjMat.transpose) from rfl,
        LinearMap.det_toLin', Matrix.det_transpose]
    calc |D.adjMat.det| * wordIntegralZm D t m
        ≤ |D.adjMat.det| * ∫ u in posOrth, g (Lclm u) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact MeasureTheory.setIntegral_mono_on hint_int hint_gL
              (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).measurableSet hle_pt
      _ = ∫ v in Lclm '' posOrth, g v := by
            rw [hcov, hdet_clm]; simp_rw [smul_eq_mul]; rw [MeasureTheory.integral_const_mul]
      _ ≤ ∫ v in Set.univ.pi (fun _ => Set.Ici (0 : ℝ)), g v :=
            MeasureTheory.setIntegral_mono_set
              (hg_int_pos.congr_set_ae (Measure.ae_eq_set_pi fun _ _ => MeasureTheory.Ioi_ae_eq_Ici.symm))
              (by filter_upwards [ae_restrict_mem (isClosed_set_pi fun _ _ => isClosed_Ici).measurableSet]
                    with v hv
                  exact Finset.prod_nonneg fun j _ => div_nonneg
                    (mul_nonneg (pow_nonneg (hv j (Set.mem_univ j)) m) (le_of_lt (Real.exp_pos _)))
                    (Nat.cast_nonneg _))
              himg_sub.eventuallyLE
      _ = ∫ v in posOrth, g v :=
            MeasureTheory.setIntegral_congr_set (Measure.ae_eq_set_pi fun _ _ => MeasureTheory.Ioi_ae_eq_Ici.symm)
      _ = ∏ j : Fin h, ((1 + t * y j) ^ (m + 1))⁻¹ := hg_val
  -- Concavity of `log (1 + t y)` on `[0, 1]`: `(1 + t)^y ≤ 1 + t * y`!
  have hconcav : ∀ j : Fin h, (1 + t) ^ y j ≤ 1 + t * y j := fun j => by
    have hlog : y j * Real.log (1 + t) ≤ Real.log (1 + t * y j) := by
      have hconv := strictConcaveOn_log_Ioi.concaveOn
      have h := hconv.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
        (show 1 + t ∈ Set.Ioi 0 by change 0 < 1 + t; linarith)
        (by linarith [hy_le1 j] : 0 ≤ 1 - y j) (hy_nn j) (by ring : (1 - y j) + y j = 1)
      simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at h
      have heq : (1 - y j) * 1 + y j * (1 + t) = 1 + t * y j := by ring
      rwa [heq] at h
    calc (1 + t) ^ y j = Real.exp (y j * Real.log (1 + t)) := by
            rw [Real.rpow_def_of_pos (by linarith), mul_comm]
      _ ≤ Real.exp (Real.log (1 + t * y j)) := Real.exp_le_exp.mpr hlog
      _ = 1 + t * y j := Real.exp_log (by nlinarith [hy_nn j])
  have hprod_ge : (1 + t) ^ (q * (m + 1)) ≤ ∏ j : Fin h, (1 + t * y j) ^ (m + 1) := by
    calc (1 + t) ^ (q * (m + 1))
        = ((1 + t) ^ (q : ℝ)) ^ (m + 1) := by
            rw [← Real.rpow_natCast (1 + t), ← Real.rpow_natCast ((1 + t) ^ (q : ℝ)),
              ← Real.rpow_mul (by linarith)]; push_cast; rfl
      _ = (∏ j : Fin h, (1 + t) ^ y j) ^ (m + 1) := by
            congr 1; rw [← hy_sum, Real.rpow_sum_of_pos (by linarith)]
      _ ≤ (∏ j : Fin h, (1 + t * y j)) ^ (m + 1) :=
            pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by linarith) _)
              (by
                have hpm : ∀ s : Finset (Fin h), ∏ j ∈ s, (1 + t) ^ y j ≤ ∏ j ∈ s, (1 + t * y j) := fun s => by
                  induction s using Finset.induction_on with
                  | empty => simp
                  | insert a s ha ih =>
                      rw [Finset.prod_insert ha, Finset.prod_insert ha]
                      exact mul_le_mul (hconcav a) ih
                        (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by linarith) _) (by nlinarith [hy_nn a])
                exact hpm Finset.univ) _
      _ = ∏ j : Fin h, (1 + t * y j) ^ (m + 1) := (Finset.prod_pow _ _ _).symm
  rw [wordCountZm_eq_wordIntegralZm D ht m]
  calc |D.adjMat.det| * wordIntegralZm D t m * (1 + t) ^ (q * (m + 1))
      ≤ (∏ j : Fin h, ((1 + t * y j) ^ (m + 1))⁻¹) * (∏ j : Fin h, (1 + t * y j) ^ (m + 1)) :=
          mul_le_mul hstep1 hprod_ge (by positivity)
            (Finset.prod_nonneg fun j _ => by nlinarith [hy_nn j] |> fun h => inv_nonneg.mpr (pow_nonneg h _))
    _ = 1 := by
          rw [Finset.prod_inv_distrib]
          exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j _ =>
            pow_ne_zero _ (by nlinarith [hy_nn j]))

/-- **Lower Estimate `Eq. (10)` (`V47` §4.2):**
    Given `Aᵀ p = 1`, `p > 0`, `s = ∑ p_i`, `h ≥ 1, m ≥ 1, t > 0`, integrating `Eq. (8)` on
    the box `∏_i [m p_i, m p_i + 1/h]` yields
    `Z_m(A, t) ≥ (9 h m)^{-h} e^{-t (m s + 1)}` and (when `s < q (1 - t)`),
    `log (Z_m(A, t) (1 + t)^{q(m+1)}) ≥ m q t² / 2 - h log (9 h m) - t`. -/
theorem wordCountZm_lower_bound {h q : ℕ} (hh : 0 < h) (D : OrientedDigraph h)
    (p : Fin h → ℝ) (hp_pos : ∀ i, 0 < p i)
    (hAp : ∀ j, (D.adjMat.transpose.mulVec p) j = 1)
    {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : 1 ≤ m) :
    let s := ∑ i : Fin h, p i
    ((9 * (h : ℝ) * (m : ℝ)) ^ h)⁻¹ * Real.exp (-t * (m * s + 1)) ≤ wordCountZm D t m ∧
    (s < (q : ℝ) * (1 - t) →
      (m : ℝ) * (q : ℝ) * t ^ 2 / 2 - (h : ℝ) * Real.log (9 * (h : ℝ) * (m : ℝ)) - t ≤
        Real.log (wordCountZm D t m * (1 + t) ^ (q * (m + 1)))) := by
  intro s
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  -- Elementary bound: for `m ≥ 1` and `v ∈ [m, m + 1]`, `e^{-v} v^m / m! ≥ 1 / (9 m)`!
  have hfact_le : (m.factorial : ℝ) ≤ (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m * Real.exp 1 := by
    have hlog_le : ∀ n : ℕ, 1 ≤ n →
        Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 + Real.log (n : ℝ) := by
      intro n; induction n with
      | zero => intro h; omega
      | succ n ih =>
          cases n with
          | zero => intro _; norm_num
          | succ k =>
              intro _
              have hkR : (0 : ℝ) < (k + 1 : ℕ) := by positivity
              have hk1R : (0 : ℝ) < (k + 2 : ℕ) := by positivity
              have hih := ih (by omega)
              rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
              -- Use `log ((k+2)/(k+1)) ≥ 1/(k+2)`? Actually `log (1 + x) ≤ x` gives:
              -- `(k+1) * log ((k+2)/(k+1)) ≤ (k+1) * (1/(k+1)) = 1`, wait we need `≥ 1`?
              -- No! `log ((k+1)/(k+2)) ≤ -1/(k+2)` ⇒ `(k+1) log ((k+2)/(k+1)) ≥ (k+1)/(k+2)` — wait,
              -- check `((k+1)+1) log ((k+2)/(k+1)) ≥ 1`!
              -- By `log x ≤ x - 1`: `log ((k+1)/(k+2)) ≤ -1/(k+2)`, so `log ((k+2)/(k+1)) ≥ 1/(k+2)`!
              -- Multiply by `(k+2)`: `(k+2) * log ((k+2)/(k+1)) ≥ 1`!
              -- Rewrite: `(k+2) log (k+2) - (k+2) log (k+1) ≥ 1`, i.e.,
              -- `(k+1) log (k+1) + log (k+1) + 1 ≤ (k+2) log (k+2)`! EXACTLY what we need!
              have hstep : Real.log (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ≤
                  (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) - 1 :=
                Real.log_le_sub_one_of_pos (div_pos hkR hk1R)
              rw [Real.log_div (ne_of_gt hkR) (ne_of_gt hk1R)] at hstep
              have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt hk1R)
              have : ((k + 2 : ℕ) : ℝ) * ((((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) - 1) = -1 := by
                field_simp [ne_of_gt hk1R]; push_cast; ring
              rw [this] at hmul
              have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
              rw [hcast] at hmul
              have hstep2 : ((k + 1 : ℕ) : ℝ) * Real.log (k + 1 : ℕ) - ((k + 1 : ℕ) : ℝ) + 1 +
                  Real.log (k + 1 : ℕ) + Real.log (k + 2 : ℕ) ≤
                  ((k + 2 : ℕ) : ℝ) * Real.log (k + 2 : ℕ) - ((k + 2 : ℕ) : ℝ) + 1 + Real.log (k + 2 : ℕ) := by
                rw [hcast]; linarith
              rw [show k + 1 + 1 = k + 2 by omega]
              linarith [hih, hstep2]
    have hlog := hlog_le m hm
    have hexp_b := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (by exact_mod_cast Nat.factorial_pos m)] at hexp_b
    refine hexp_b.trans_eq ?_
    rw [Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_log hmR,
      Real.exp_nat_mul, Real.exp_log hmR, div_pow, ← Real.exp_nat_mul]
    simp only [mul_one, div_eq_mul_inv]; ring
  have hv_lb : ∀ v : ℝ, (m : ℝ) ≤ v → v ≤ (m : ℝ) + 1 →
      1 / (9 * (m : ℝ)) ≤ Real.exp (-v) * v ^ m / (m.factorial : ℝ) := fun v hv1 hv2 => by
    have he_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h1 : Real.exp (-(m : ℝ) - 1) * (m : ℝ) ^ m ≤ Real.exp (-v) * v ^ m :=
      mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (pow_le_pow_left₀ (le_of_lt hmR) hv1 m)
        (by positivity) (by positivity)
    have h2 : (m : ℝ) ^ m * Real.exp (-(m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m * Real.exp 1) =
        1 / ((m : ℝ) * Real.exp 2) := by
      rw [div_pow, show (-(m : ℝ) - 1) = -((m : ℝ) + 1) by ring, Real.exp_neg, Real.exp_add,
        ← Real.exp_nat_mul, mul_one, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have hne1 : (m : ℝ) ^ m ≠ 0 := pow_ne_zero _ (ne_of_gt hmR)
      have hne2 : (Real.exp 1) ^ m ≠ 0 := pow_ne_zero _ (ne_of_gt (Real.exp_pos 1))
      have hne3 : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
      field_simp [ne_of_gt hmR, hne1, hne2, hne3]
    have he2_lt9 : Real.exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    calc 1 / (9 * (m : ℝ))
        ≤ 1 / ((m : ℝ) * Real.exp 2) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      _ = Real.exp (-(m : ℝ) - 1) * (m : ℝ) ^ m / ((m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m * Real.exp 1) := by
            rw [← h2]; ring
      _ ≤ Real.exp (-(m : ℝ) - 1) * (m : ℝ) ^ m / (m.factorial : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.factorial_pos m) hfact_le
      _ ≤ Real.exp (-v) * v ^ m / (m.factorial : ℝ) :=
            div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
  -- Integrate `Eq. (8)` on the box `B = ∏_i [m p_i, m p_i + 1/h]`!
  let box : Set (Fin h → ℝ) := Set.univ.pi fun i => Set.Icc ((m : ℝ) * p i) ((m : ℝ) * p i + 1 / (h : ℝ))
  have hbox_sub : box ⊆ Set.univ.pi (fun _ => Set.Ioi (0 : ℝ)) := fun u hu i _ =>
    lt_of_lt_of_le (mul_pos hmR (hp_pos i)) (hu i (Set.mem_univ i)).1
  have hbox_pt : ∀ u ∈ box,
      Real.exp (-t * ((m : ℝ) * s + 1)) * (1 / (9 * (m : ℝ))) ^ h ≤
      Real.exp (-t * ∑ i : Fin h, u i) *
        ∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j) *
          ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ) := fun u hu => by
    have hsum_le : ∑ i : Fin h, u i ≤ (m : ℝ) * s + 1 := by
      calc ∑ i : Fin h, u i
          ≤ ∑ i : Fin h, ((m : ℝ) * p i + 1 / (h : ℝ)) :=
              Finset.sum_le_sum fun i _ => (hu i (Set.mem_univ i)).2
        _ = (m : ℝ) * s + 1 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hhR)]
    have hcol_range : ∀ j : Fin h,
        (m : ℝ) ≤ (D.adjMat.transpose.mulVec u) j ∧ (D.adjMat.transpose.mulVec u) j ≤ (m : ℝ) + 1 := fun j => by
      constructor
      · calc (m : ℝ) = (m : ℝ) * (D.adjMat.transpose.mulVec p) j := by rw [hAp j, mul_one]
          _ = ∑ i : Fin h, D.adjMat i j * ((m : ℝ) * p i) := by
                simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring
          _ ≤ (D.adjMat.transpose.mulVec u) j :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i (Set.mem_univ i)).1 (D.adjMat_nonneg i j)
      · calc (D.adjMat.transpose.mulVec u) j
            ≤ ∑ i : Fin h, D.adjMat i j * ((m : ℝ) * p i + 1 / (h : ℝ)) := by
                show ∑ i : Fin h, D.adjMat i j * u i ≤ _
                exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i (Set.mem_univ i)).2 (D.adjMat_nonneg i j)
          _ = (m : ℝ) * (D.adjMat.transpose.mulVec p) j + (∑ i : Fin h, D.adjMat i j) / (h : ℝ) := by
                simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_one_div,
                  Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
                congr 1; exact Finset.sum_congr rfl fun i _ => by ring
          _ ≤ (m : ℝ) + 1 := by
                rw [hAp j, mul_one]
                have hle : ∑ i : Fin h, D.adjMat i j ≤ (h : ℝ) := by
                  calc ∑ i : Fin h, D.adjMat i j ≤ ∑ _i : Fin h, (1 : ℝ) :=
                        Finset.sum_le_sum fun i _ => by dsimp [OrientedDigraph.adjMat]; split_ifs <;> norm_num
                    _ = (h : ℝ) := by simp
                have : (∑ i : Fin h, D.adjMat i j) / (h : ℝ) ≤ 1 := (div_le_one hhR).mpr hle
                linarith
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
      (by
        calc (1 / (9 * (m : ℝ))) ^ h = ∏ _j : Fin h, (1 / (9 * (m : ℝ))) := by simp
          _ ≤ ∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j) *
                ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ) := by
              have hpm : ∀ s : Finset (Fin h), ∏ _j ∈ s, (1 / (9 * (m : ℝ))) ≤
                  ∏ j ∈ s, Real.exp (-(D.adjMat.transpose.mulVec u) j) *
                    ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ) := fun s => by
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                    rw [Finset.prod_insert ha, Finset.prod_insert ha]
                    exact mul_le_mul (hv_lb _ (hcol_range a).1 (hcol_range a).2) ih
                      (Finset.prod_nonneg fun _ _ => by positivity)
                      (le_trans (by positivity) (hv_lb _ (hcol_range a).1 (hcol_range a).2))
              exact hpm Finset.univ)
      (by positivity) (by positivity)
  have hbox_vol : (volume box).toReal = ((h : ℝ) ^ h)⁻¹ := by
    rw [volume_pi, Measure.pi_pi]
    have hlen : ∀ i : Fin h, volume (Set.Icc ((m : ℝ) * p i) ((m : ℝ) * p i + 1 / (h : ℝ))) =
        ENNReal.ofReal (1 / (h : ℝ)) := fun i => by
      rw [Real.volume_Icc]; congr 1; ring
    simp_rw [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 1 / (h : ℝ)),
      ENNReal.toReal_ofReal (by positivity)]
    simp [one_div, inv_pow]
  have hint_word : IntegrableOn (fun u : Fin h → ℝ =>
      Real.exp (-t * ∑ i : Fin h, u i) *
        ∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j) *
          ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ))
      (Set.univ.pi fun _ : Fin h => Set.Ioi (0 : ℝ)) volume :=
    integrableOn_wordIntegrand D ht m
  have hlb : ((9 * (h : ℝ) * (m : ℝ)) ^ h)⁻¹ * Real.exp (-t * ((m : ℝ) * s + 1)) ≤
      wordCountZm D t m := by
    rw [wordCountZm_eq_wordIntegralZm D ht m]
    unfold wordIntegralZm
    have hbox_fin : volume box ≠ ⊤ := by
      rw [volume_pi, Measure.pi_pi]
      exact ENNReal.prod_ne_top fun _ _ => by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have h1 := MeasureTheory.setIntegral_mono_on
      (integrableOn_const hbox_fin)
      (hint_word.mono_set hbox_sub) (isClosed_set_pi fun _ _ => isClosed_Icc).measurableSet hbox_pt
    have h2 : ∫ _u in box, Real.exp (-t * ((m : ℝ) * s + 1)) * (1 / (9 * (m : ℝ))) ^ h =
        ((9 * (h : ℝ) * (m : ℝ)) ^ h)⁻¹ * Real.exp (-t * ((m : ℝ) * s + 1)) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hbox_vol]
      have hpow : ((h : ℝ) ^ h)⁻¹ * ((9 * (m : ℝ)) ^ h)⁻¹ = ((9 * (h : ℝ) * (m : ℝ)) ^ h)⁻¹ := by
        rw [← mul_inv, ← mul_pow]; congr 2; ring
      rw [one_div, inv_pow]
      calc ((h : ℝ) ^ h)⁻¹ * (Real.exp (-t * ((m : ℝ) * s + 1)) * ((9 * (m : ℝ)) ^ h)⁻¹)
          = (((h : ℝ) ^ h)⁻¹ * ((9 * (m : ℝ)) ^ h)⁻¹) * Real.exp (-t * ((m : ℝ) * s + 1)) := by ring
        _ = ((9 * (h : ℝ) * (m : ℝ)) ^ h)⁻¹ * Real.exp (-t * ((m : ℝ) * s + 1)) := by rw [hpow]
    have h3 : ∫ u in box, Real.exp (-t * ∑ i : Fin h, u i) *
          (∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j) *
            ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ)) ≤
        ∫ u in Set.univ.pi (fun _ : Fin h => Set.Ioi (0 : ℝ)),
          Real.exp (-t * ∑ i : Fin h, u i) *
          (∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j) *
            ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ)) :=
      MeasureTheory.setIntegral_mono_set hint_word
        (by
          filter_upwards [ae_restrict_mem (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).measurableSet]
            with u hu
          refine mul_nonneg (le_of_lt (Real.exp_pos _)) (Finset.prod_nonneg fun j _ =>
            div_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg
              (by
                show 0 ≤ ∑ i : Fin h, D.adjMat i j * u i
                exact Finset.sum_nonneg fun i _ => mul_nonneg (D.adjMat_nonneg i j) (le_of_lt (hu i (Set.mem_univ i)))) m))
              (Nat.cast_nonneg _)))
        hbox_sub.eventuallyLE
    linarith
  refine ⟨hlb, fun hs_lt => ?_⟩
  -- `log (1 + t) ≥ t - t² / 2` for `t ≥ 0`!
  have hlog1t : t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
    have hf : ∀ x : ℝ, 0 ≤ x → x - x ^ 2 / 2 ≤ Real.log (1 + x) := fun x hx => by
      have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) x,
          HasDerivAt (fun y : ℝ => Real.log (1 + y) - (y - y ^ 2 / 2)) (u ^ 2 / (1 + u)) u := fun u hu => by
        have hpos : 0 < 1 + u := by linarith [hu.1]
        have h1 := ((hasDerivAt_id u).const_add 1).log (ne_of_gt hpos)
        have h2 := (hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).div_const 2)
        have hsub := h1.sub h2
        have hfn_eq : (fun y : ℝ => Real.log (1 + id y)) - (id - fun x => x ^ 2 / 2) =
            fun y : ℝ => Real.log (1 + y) - (y - y ^ 2 / 2) := by
          ext y; simp [Pi.sub_apply]
        have hval_eq : 1 / (1 + id u) - (1 - (2 : ℕ) * u ^ (2 - 1) / 2) = u ^ 2 / (1 + u) := by
          simp only [id]; field_simp [ne_of_gt hpos]; push_cast; ring
        have hd : HasDerivAt ((fun y : ℝ => Real.log (1 + id y)) - (id - fun x => x ^ 2 / 2))
            (1 / (1 + id u) - (1 - (2 : ℕ) * u ^ (2 - 1) / 2)) u := by
          simpa using hsub
        rwa [hfn_eq, hval_eq] at hd
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) x)
        (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          exact (hderiv u (Set.Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          have hpos : 0 < 1 + u := by linarith [hu.1]
          rw [(hderiv u (Set.Ioo_subset_Icc_self hu)).deriv]; positivity)
      have := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
      simp at this; linarith
    exact hf t (le_of_lt ht)
  have hlog_lb := Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_right hlb (by positivity : 0 ≤ (1 + t) ^ (q * (m + 1))))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_inv, Real.log_pow, Real.log_exp, Real.log_pow] at hlog_lb
  have hqm : (q : ℝ) * ((m : ℝ) + 1) * (t - t ^ 2 / 2) ≤ (q : ℝ) * ((m : ℝ) + 1) * Real.log (1 + t) :=
    mul_le_mul_of_nonneg_left hlog1t (by positivity)
  have hts : t * ((m : ℝ) * s) < t * ((m : ℝ) * (q : ℝ) * (1 - t)) := by
    have h1 : (m : ℝ) * s < (m : ℝ) * ((q : ℝ) * (1 - t)) := mul_lt_mul_of_pos_left hs_lt hmR
    exact (mul_lt_mul_of_pos_left h1 ht).trans_eq (by ring)
  have hcalc : (m : ℝ) * (q : ℝ) * t ^ 2 / 2 ≤
      -t * ((m : ℝ) * s + 1) + (q : ℝ) * ((m : ℝ) + 1) * (t - t ^ 2 / 2) + t := by
    have hs_pos : 0 < s := Finset.sum_pos (fun i _ => hp_pos i) ⟨⟨0, hh⟩, Finset.mem_univ _⟩
    have hqt_pos : 0 < (q : ℝ) * (1 - t) := lt_trans hs_pos hs_lt
    have hq_pos : 0 < (q : ℝ) := by
      by_contra h0; push Not at h0
      have : (q : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg q)
      rw [this, zero_mul] at hqt_pos; linarith
    have ht_lt1 : t < 1 := by
      by_contra hge; push Not at hge; nlinarith
    have hrem_nn : 0 ≤ (q : ℝ) * t * (1 - t / 2) :=
      mul_nonneg (mul_nonneg (le_of_lt hq_pos) (le_of_lt ht)) (by linarith)
    linarith
  push_cast at hlog_lb
  linarith

/-- **Explicit Cutoff Inequality `Eq. (7)` (`V47` §4.2):**
    For `N ≥ q + 1`, `1 ≤ h ≤ N`, `K₀ = 2 N + 1`, `t = 1 / K₀`,
    `m = 64 K₀³ ⌈log₂ K₀⌉`, `s < q (1 - t)`, `log 2 < m q t² / 2 - h log (9 h m) - t`! -/
lemma explicit_cutoff_gt_log_two {h q N : ℕ} (hq : 2 ≤ q) (hN : q + 1 ≤ N)
    (hh1 : 1 ≤ h) (hhN : h ≤ N) :
    let K0 : ℕ := 2 * N + 1
    let t : ℝ := 1 / (K0 : ℝ)
    let l : ℕ := Nat.clog 2 K0
    let m : ℕ := 64 * K0 ^ 3 * l
    Real.log 2 < (m : ℝ) * (q : ℝ) * t ^ 2 / 2 - (h : ℝ) * Real.log (9 * (h : ℝ) * (m : ℝ)) - t := by
  intro K0 t l m
  have hK0_ge : 7 ≤ K0 := by dsimp [K0]; omega
  have hK0R : (7 : ℝ) ≤ K0 := by exact_mod_cast hK0_ge
  have hl_pos : 1 ≤ l := Nat.clog_pos (by norm_num) (by dsimp [K0]; omega)
  have hl_le_K0 : l ≤ K0 := by
    have : K0 ≤ 2 ^ K0 := le_of_lt Nat.lt_two_pow_self
    exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr this
  have hK0_le_2l : K0 ≤ 2 ^ l := Nat.le_pow_clog (by norm_num) K0
  have h9hm_le : 9 * h * m ≤ 2 ^ (10 + 5 * l) := by
    have h1 : 9 * h * m = 576 * h * K0 ^ 3 * l := by dsimp [m]; ring
    rw [h1]
    have h2 : 576 ≤ 2 ^ 10 := by norm_num
    have h3 : h ≤ 2 ^ l := le_trans (by omega : h ≤ K0) hK0_le_2l
    have h4 : K0 ^ 3 ≤ 2 ^ (3 * l) := by
      calc K0 ^ 3 ≤ (2 ^ l) ^ 3 := Nat.pow_le_pow_left hK0_le_2l 3
        _ = 2 ^ (3 * l) := by rw [← pow_mul, mul_comm]
    have h5 : l ≤ 2 ^ l := le_trans hl_le_K0 hK0_le_2l
    calc 576 * h * K0 ^ 3 * l
        ≤ 2 ^ 10 * 2 ^ l * 2 ^ (3 * l) * 2 ^ l := by
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h4) h5
      _ = 2 ^ (10 + 5 * l) := by simp only [← pow_add]; congr 1; omega
  have hlog_le : Real.log (9 * (h : ℝ) * (m : ℝ)) ≤ 15 * (l : ℝ) := by
    have hcast : (9 * (h : ℝ) * (m : ℝ)) ≤ (2 : ℝ) ^ (10 + 5 * l) := by exact_mod_cast h9hm_le
    calc Real.log (9 * (h : ℝ) * (m : ℝ))
        ≤ Real.log ((2 : ℝ) ^ (10 + 5 * l)) := Real.log_le_log (by positivity) hcast
      _ = ((10 + 5 * l : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ (15 * (l : ℝ)) * 1 := by
            refine mul_le_mul (by push_cast; linarith [show (1 : ℝ) ≤ l by exact_mod_cast hl_pos])
              (le_of_lt Real.log_two_lt_d9 |>.trans (by norm_num)) (le_of_lt (Real.log_pos (by norm_num)))
              (by positivity)
      _ = 15 * (l : ℝ) := mul_one _
  have hfirst : (m : ℝ) * (q : ℝ) * t ^ 2 / 2 = 32 * (q : ℝ) * (K0 : ℝ) * (l : ℝ) := by
    dsimp [m, t]; push_cast; field_simp [show (K0 : ℝ) ≠ 0 by positivity]; ring
  have ht_le1 : t ≤ 1 := by dsimp [t]; rw [div_le_one (by positivity)]; linarith
  have hlog2_lt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hh_le_K0 : (h : ℝ) ≤ (K0 : ℝ) := by exact_mod_cast (show h ≤ K0 by dsimp [K0]; omega)
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [hfirst]
  have hhl_le : (h : ℝ) * Real.log (9 * (h : ℝ) * (m : ℝ)) ≤ 15 * (K0 : ℝ) * (l : ℝ) := by
    have h1 : (h : ℝ) * Real.log (9 * (h : ℝ) * (m : ℝ)) ≤ (K0 : ℝ) * (15 * (l : ℝ)) :=
      mul_le_mul hh_le_K0 hlog_le (Real.log_nonneg (by
        have h1m : 1 ≤ m := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.one_le_pow 3 K0 (by omega))) hl_pos
        exact_mod_cast (show 1 ≤ 9 * h * m by nlinarith))) (by positivity)
    linarith
  have hq_lb : 64 * (K0 : ℝ) * (l : ℝ) ≤ 32 * (q : ℝ) * (K0 : ℝ) * (l : ℝ) := by
    have hKl : 0 ≤ (K0 : ℝ) * (l : ℝ) := by positivity
    nlinarith
  have hKl_ge : (7 : ℝ) ≤ (K0 : ℝ) * (l : ℝ) := by
    have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl_pos
    nlinarith
  linarith

/-- **Exact Equivalence of `Eq. (6)` and `LiteralAllQCH q` with Quantitative Factor `> 2`
    (`V47` §4, Eqs. 6–7):**
    All three statements are equivalent for every `q ≥ 3`:
    1. `LiteralAllQCH q`;
    2. Full `Eq. (6)`: `|det A| * Z_m(A, t) * (1 + t)^{q(m+1)} ≤ 1` on every nonempty induced
       antichain of every `hostTower q hq k` for all `t > 0, m : ℕ`;
    3. Restricted `Eq. (6)` with factor `1` at the explicit finite parameters `Eq. (7)` on
       strongly connected induced antichains with `(-1)^{h+1} det A > 0`!
    Moreover, any literal counterexample of order `n` produces an explicit violation `> 2`
    at `N = n * (q + 1)`! -/
theorem wordBound_criterion_equiv_literalAllQCH {q : ℕ} (hq : 3 ≤ q) :
    let hq2 : 2 ≤ q := by omega
    (LiteralAllQCH q ↔
      ∀ (k : ℕ) (S : Finset (Fin (hostTowerCard q hq2 k))),
        S.Nonempty → IsHostAntichain q hq2 k S →
        ∀ (t : ℝ), 0 < t → ∀ (m : ℕ),
          let A := inducedDigraph (hostTower q hq2 k) (fun i => (S.equivFin.symm i).1)
          |A.adjMat.det| * wordCountZm A t m * (1 + t) ^ (q * (m + 1)) ≤ 1) ∧
    (LiteralAllQCH q ↔
      ∀ (N : ℕ), q + 1 ≤ N →
        let k := 2 * (N + 3) * q
        let K0 := 2 * N + 1
        let t := (1 : ℝ) / (K0 : ℝ)
        let m := 64 * K0 ^ 3 * Nat.clog 2 K0
        ∀ (S : Finset (Fin (hostTowerCard q hq2 k))),
          S.Nonempty → S.card ≤ N → IsHostAntichain q hq2 k S →
          let A := inducedDigraph (hostTower q hq2 k) (fun i => (S.equivFin.symm i).1)
          (∀ i j : Fin S.card, ∃ r : ℕ, 1 ≤ r ∧ A.hasWalk r i j) →
          0 < (-1 : ℝ) ^ (S.card + 1) * A.adjMat.det →
          wordCountZm A t m * (1 + t) ^ (q * (m + 1)) ≤ 1) ∧
    (∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe q → (∀ v : Fin n, q * D.outDeg v ≥ n) →
      let N := n * (q + 1)
      let k := 2 * (N + 3) * q
      let K0 := 2 * N + 1
      let t := (1 : ℝ) / (K0 : ℝ)
      let m := 64 * K0 ^ 3 * Nat.clog 2 K0
      ∃ (S : Finset (Fin (hostTowerCard q hq2 k))),
        S.Nonempty ∧ S.card ≤ N ∧ IsHostAntichain q hq2 k S ∧
        let A := inducedDigraph (hostTower q hq2 k) (fun i => (S.equivFin.symm i).1)
        (∀ i j : Fin S.card, ∃ r : ℕ, 1 ≤ r ∧ A.hasWalk r i j) ∧
        0 < (-1 : ℝ) ^ (S.card + 1) * A.adjMat.det ∧
        2 < wordCountZm A t m * (1 + t) ^ (q * (m + 1))) := by
  intro hq2
  -- Quantitative violation theorem (the heart of both `←` directions!).
  have hviol : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe q → (∀ v : Fin n, q * D.outDeg v ≥ n) →
      let N := n * (q + 1)
      let k := 2 * (N + 3) * q
      let K0 := 2 * N + 1
      let t := (1 : ℝ) / (K0 : ℝ)
      let m := 64 * K0 ^ 3 * Nat.clog 2 K0
      ∃ (S : Finset (Fin (hostTowerCard q hq2 k))),
        S.Nonempty ∧ S.card ≤ N ∧ IsHostAntichain q hq2 k S ∧
        let A := inducedDigraph (hostTower q hq2 k) (fun i => (S.equivFin.symm i).1)
        (∀ i j : Fin S.card, ∃ r : ℕ, 1 ≤ r ∧ A.hasWalk r i j) ∧
        0 < (-1 : ℝ) ^ (S.card + 1) * A.adjMat.det ∧
        2 < wordCountZm A t m * (1 + t) ^ (q * (m + 1)) := by
    intro n hn D hfree hdeg N k K0 t m
    have hN_ge : q + 1 ≤ N := by dsimp [N]; nlinarith
    obtain ⟨hN_pos, hSfree, hlaw, hmargin⟩ := strictify_uniform_margin hq2 hn D hfree hdeg
    obtain ⟨φ⟩ := qfree_hom_hostTower_explicit hq2 (strictify hq2 D) hSfree
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN_pos
    have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hK0R : (0 : ℝ) < K0 := by exact_mod_cast (show 0 < K0 by dsimp [K0]; omega)
    let b : ℝ := (1 + 1 / (2 * (N : ℝ))) / (q : ℝ)
    have hb_pos : 0 < b := by dsimp [b]; positivity
    have hstrict_b : PassesStrictTest (strictify hq2 D).adjMat b (fun _ => (1 : ℝ) / N) := by
      refine ⟨hlaw, fun x _ => lt_of_lt_of_le ?_ (hmargin x)⟩
      dsimp [b]; field_simp [ne_of_gt hqR, ne_of_gt hNR]
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
      nlinarith
    have hpush := hstrict_b.pushforward φ
    -- Extract minimal strict support `S` inside `φ.map '' univ`, so `S.card ≤ N`!
    obtain ⟨S0, hS0_ne, hS0_min⟩ := exists_minimal_strict_support (hostTower q hq2 k) hpush
    -- Wait: `S0` must lie inside the positive support of the pushforward law, which is `⊆ φ.map '' univ`!
    -- Even cleaner: restrict `hpush` to `img := Finset.univ.image φ.map` (card `≤ N`), then take minimal strict support inside `img`!
    let img : Finset (Fin (hostTowerCard q hq2 k)) := Finset.univ.image φ.map
    have himg_card : img.card ≤ N := by
      calc img.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
        _ = N := by simp
    let embImg : Fin img.card → Fin (hostTowerCard q hq2 k) := fun i => (img.equivFin.symm i).1
    let Himg := inducedDigraph (hostTower q hq2 k) embImg
    have hHimg_strict : PassesStrictTest Himg.adjMat b
        (fun i => ∑ x ∈ Finset.univ.filter (fun x : Fin N => φ.map x = embImg i), (1 : ℝ) / N) := by
      refine ⟨⟨fun i => Finset.sum_nonneg fun _ _ => by positivity, ?_⟩, fun i hi => ?_⟩
      · calc ∑ i : Fin img.card, ∑ x ∈ Finset.univ.filter (fun x => φ.map x = embImg i), (1 : ℝ) / N
            = ∑ y ∈ img, ∑ x ∈ Finset.univ.filter (fun x => φ.map x = y), (1 : ℝ) / N := by
                rw [← Finset.sum_coe_sort img]
                exact Equiv.sum_comp img.equivFin.symm fun j : img =>
                  ∑ x ∈ Finset.univ.filter (fun x => φ.map x = j.1), (1 : ℝ) / N
          _ = ∑ x : Fin N, (1 : ℝ) / N := by
                rw [← Finset.sum_biUnion]
                · congr 1; ext x; simp [img]
                · intro y1 _ y2 _ hne; show Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
                  exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          _ = 1 := hlaw.2
      · have hst := hpush.2 (embImg i) hi
        change b < ∑ j : Fin (hostTowerCard q hq2 k),
          (hostTower q hq2 k).adjMat (embImg i) j * (∑ x ∈ Finset.univ.filter (fun x => φ.map x = j), (1 : ℝ) / N) at hst
        rw [(hostTower q hq2 k).adjMat_mulVec_eq_sum_outNbrs _ (embImg i)] at hst
        change b < ∑ j : Fin img.card, Himg.adjMat i j * (∑ x ∈ Finset.univ.filter (fun x => φ.map x = embImg j), (1 : ℝ) / N)
        rw [Himg.adjMat_mulVec_eq_sum_outNbrs _ i]
        have heq : ∑ y ∈ (hostTower q hq2 k).outNbrs (embImg i),
              ∑ x ∈ Finset.univ.filter (fun x : Fin N => φ.map x = y), (1 : ℝ) / N =
            ∑ j ∈ Himg.outNbrs i,
              ∑ x ∈ Finset.univ.filter (fun x : Fin N => φ.map x = embImg j), (1 : ℝ) / N := by
          symm
          calc ∑ j ∈ Himg.outNbrs i,
                  ∑ x ∈ Finset.univ.filter (fun x : Fin N => φ.map x = embImg j), (1 : ℝ) / N
              = ∑ y ∈ (Himg.outNbrs i).image embImg,
                  ∑ x ∈ Finset.univ.filter (fun x : Fin N => φ.map x = y), (1 : ℝ) / N :=
                  (Finset.sum_image (f := fun y => ∑ x ∈ Finset.univ.filter (fun x : Fin N => φ.map x = y), (1 : ℝ) / N)
                    fun a _ b _ h => img.equivFin.symm.injective (Subtype.ext h)).symm
            _ = ∑ y ∈ (hostTower q hq2 k).outNbrs (embImg i),
                  ∑ x ∈ Finset.univ.filter (fun x : Fin N => φ.map x = y), (1 : ℝ) / N := by
                  refine Finset.sum_subset (fun y hy => by
                    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
                    (fun y hy hyn => Finset.sum_eq_zero fun x hx => by
                      have hyimg : y ∈ img := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
                      let j := img.equivFin ⟨y, hyimg⟩
                      have hj : embImg j = y := by simp [embImg, j]
                      exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        by change (hostTower q hq2 k).adj (embImg i) (embImg j) = true
                           rw [hj]; exact (Finset.mem_filter.mp hy).2⟩, hj⟩) hyn)
        linarith
    obtain ⟨Ssub, hSsub_ne, hSsub_min⟩ := exists_minimal_strict_support Himg hHimg_strict
    let S : Finset (Fin (hostTowerCard q hq2 k)) := Ssub.image embImg
    have hS_ne : S.Nonempty := hSsub_ne.image embImg
    have hS_card : S.card = Ssub.card :=
      Finset.card_image_of_injective Ssub fun a b h => img.equivFin.symm.injective (Subtype.ext h)
    have hS_le_N : S.card ≤ N := by
      calc S.card = Ssub.card := hS_card
        _ ≤ img.card := by simpa using Finset.card_le_univ Ssub
        _ ≤ N := himg_card
    -- Match `inducedDigraph Himg embSsub` and `inducedDigraph (hostTower q hq2 k) embS`!
    let eMatch : Fin S.card ≃ Fin Ssub.card :=
      { toFun := fun i =>
          Ssub.equivFin ⟨(Finset.mem_image.mp (S.equivFin.symm i).2).choose,
            (Finset.mem_image.mp (S.equivFin.symm i).2).choose_spec.1⟩
        invFun := fun j =>
          S.equivFin ⟨embImg (Ssub.equivFin.symm j).1,
            Finset.mem_image.mpr ⟨(Ssub.equivFin.symm j).1, (Ssub.equivFin.symm j).2, rfl⟩⟩
        left_inv := fun i => by
          apply S.equivFin.symm.injective; apply Subtype.ext
          simp only [Equiv.symm_apply_apply]
          exact (Finset.mem_image.mp (S.equivFin.symm i).2).choose_spec.2
        right_inv := fun j => by
          apply Ssub.equivFin.symm.injective; apply Subtype.ext
          simp only [Equiv.symm_apply_apply]
          have hspec := (Finset.mem_image.mp (S.equivFin.symm
            (S.equivFin ⟨embImg (Ssub.equivFin.symm j).1,
              Finset.mem_image.mpr ⟨(Ssub.equivFin.symm j).1, (Ssub.equivFin.symm j).2, rfl⟩⟩)).2).choose_spec.2
          simp only [Equiv.symm_apply_apply] at hspec
          exact img.equivFin.symm.injective (Subtype.ext hspec) }
    have hmatch_adj : ∀ i1 i2 : Fin S.card,
        (inducedDigraph (hostTower q hq2 k) (fun i => (S.equivFin.symm i).1)).adj i1 i2 =
        (inducedDigraph Himg (fun j => (Ssub.equivFin.symm j).1)).adj (eMatch i1) (eMatch i2) := by
      intro i1 i2
      have h1 : embImg (Ssub.equivFin.symm (eMatch i1)).1 = (S.equivFin.symm i1).1 := by
        simp only [eMatch, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
        exact (Finset.mem_image.mp (S.equivFin.symm i1).2).choose_spec.2
      have h2 : embImg (Ssub.equivFin.symm (eMatch i2)).1 = (S.equivFin.symm i2).1 := by
        simp only [eMatch, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
        exact (Finset.mem_image.mp (S.equivFin.symm i2).2).choose_spec.2
      simp only [inducedDigraph, Himg, h1, h2]
    let A := inducedDigraph (hostTower q hq2 k) (fun i => (S.equivFin.symm i).1)
    have hA_min : IsMinimalStrictKernel (A.adjMat - b • allOnesMat S.card) := by
      constructor
      · obtain ⟨u, hu_nn, hu_pos⟩ := hSsub_min.1
        refine ⟨fun i => u (eMatch i), fun i => hu_nn (eMatch i), fun i => ?_⟩
        have heq : ((A.adjMat - b • allOnesMat S.card).mulVec (fun j => u (eMatch j))) i =
            (((inducedDigraph Himg (fun j => (Ssub.equivFin.symm j).1)).adjMat -
              b • allOnesMat Ssub.card).mulVec u) (eMatch i) := by
          simp only [Matrix.mulVec, dotProduct]
          calc ∑ j : Fin S.card, (A.adjMat - b • allOnesMat S.card) i j * u (eMatch j)
              = ∑ j : Fin S.card,
                  ((inducedDigraph Himg (fun l => (Ssub.equivFin.symm l).1)).adjMat - b • allOnesMat Ssub.card)
                    (eMatch i) (eMatch j) * u (eMatch j) := Finset.sum_congr rfl fun j _ => by
                      dsimp only [A]
                      simp [Matrix.sub_apply, allOnesMat, OrientedDigraph.adjMat, hmatch_adj]
            _ = _ := Equiv.sum_comp eMatch fun x =>
                  ((inducedDigraph Himg (fun l => (Ssub.equivFin.symm l).1)).adjMat - b • allOnesMat Ssub.card)
                    (eMatch i) x * u x
        simpa [allOnesMat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
          heq.symm ▸ hu_pos (eMatch i)
      · intro T hTne hTprop emb; rintro ⟨u, hu_nn, hu_pos⟩
        let T' : Finset (Fin Ssub.card) := T.image eMatch
        have hT'_ne : T'.Nonempty := hTne.image eMatch
        have hT'_prop : T' ≠ Finset.univ := fun heq => by
          have h1 : T'.card = T.card := Finset.card_image_of_injective T eMatch.injective
          have h2 : T.card < S.card := by
            have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ T, hTprop⟩)
            rwa [Finset.card_univ, Fintype.card_fin] at this
          have h3 : T'.card = Ssub.card := by rw [heq, Finset.card_univ, Fintype.card_fin]
          omega
        let uExt (x : Fin Ssub.card) : ℝ :=
          if hx : ∃ k : Fin T.card, eMatch (T.equivFin.symm k).1 = x then u hx.choose else 0
        refine hSsub_min.no_proper_witness T' hT'_ne hT'_prop uExt
          (fun x _ => by dsimp [uExt]; split_ifs; exact hu_nn _; rfl) (fun x hxT' => ?_)
        obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hxT'
        let ka : Fin T.card := T.equivFin ⟨a, ha⟩
        have hka : eMatch (T.equivFin.symm ka).1 = x := by simp [ka, hax]
        have hpos := hu_pos ka
        have heq : ∑ y ∈ T', ((inducedDigraph Himg (fun l => (Ssub.equivFin.symm l).1)).adjMat -
              b • allOnesMat Ssub.card) x y * uExt y =
            (((A.adjMat - b • allOnesMat S.card).submatrix
              (fun k : Fin T.card => (T.equivFin.symm k).1)
              (fun k : Fin T.card => (T.equivFin.symm k).1)).mulVec u) ka := by
          simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
          calc ∑ y ∈ T', _ * uExt y
              = ∑ c ∈ T, ((inducedDigraph Himg (fun l => (Ssub.equivFin.symm l).1)).adjMat -
                  b • allOnesMat Ssub.card) x (eMatch c) * uExt (eMatch c) :=
                  Finset.sum_image fun _ _ _ _ h => eMatch.injective h
            _ = ∑ t : T, ((inducedDigraph Himg (fun l => (Ssub.equivFin.symm l).1)).adjMat -
                  b • allOnesMat Ssub.card) x (eMatch t.1) * uExt (eMatch t.1) :=
                  (Finset.sum_coe_sort T _).symm
            _ = ∑ k : Fin T.card, ((inducedDigraph Himg (fun l => (Ssub.equivFin.symm l).1)).adjMat -
                  b • allOnesMat Ssub.card) x (eMatch (T.equivFin.symm k).1) *
                  uExt (eMatch (T.equivFin.symm k).1) :=
                  (Equiv.sum_comp T.equivFin.symm _).symm
            _ = _ := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  have hu_r : uExt (eMatch (T.equivFin.symm r).1) = u r := by
                    have hex_r : ∃ k' : Fin T.card, eMatch (T.equivFin.symm k').1 = eMatch (T.equivFin.symm r).1 :=
                      ⟨r, rfl⟩
                    dsimp [uExt]; rw [dite_eq_left hex_r]; congr 1
                    exact T.equivFin.symm.injective (Subtype.ext (eMatch.injective hex_r.choose_spec))
                  rw [hu_r, ← hka]
                  simp only [Matrix.sub_apply, Matrix.smul_apply, allOnesMat, Matrix.of_apply,
                    smul_eq_mul, mul_one, OrientedDigraph.adjMat, ka, Equiv.symm_apply_apply]
                  rw [← hmatch_adj]
        rw [heq]; exact hpos
    have hanti : IsHostAntichain q hq2 k S := by
      have hk_pos : 1 ≤ k := by dsimp [k]; nlinarith
      have haux : ∀ (m : ℕ) (hm : m = k) (T : Finset (Fin (hostTowerCard q hq2 m))),
          1 ≤ m →
          IsMinimalStrictKernel ((inducedDigraph (hostTower q hq2 m) fun i => (T.equivFin.symm i).1).adjMat -
            b • allOnesMat T.card) →
          IsHostAntichain q hq2 m T := fun m _ T hm hT => by
        cases m with
        | zero => omega
        | succ m' => exact minimal_strict_support_biclique_is_antichain (hostTower q hq2 m') hb_pos hT
      exact haux k rfl S hk_pos hA_min
    obtain ⟨hdet_sign, _, _, hp_pos, ⟨_, hp_sum, hs_lt_b⟩, hsc, _, _, _, _⟩ :=
      minimalStrictSupport_zeroDiag_properties (q := q) hS_ne.card_pos A hb_pos hA_min
    let p := A.adjMat.transpose⁻¹.mulVec (fun _ => 1)
    have hAp : ∀ j, (A.adjMat.transpose.mulVec p) j = 1 := fun j => by
      have hdet_A : IsUnit A.adjMat.det := isUnit_iff_ne_zero.mpr fun h0 => by
        rw [h0, mul_zero] at hdet_sign; linarith
      have hAT : IsUnit A.adjMat.transpose.det := by rwa [Matrix.det_transpose]
      have : A.adjMat.transpose.mulVec p = fun _ => 1 := by
        show A.adjMat.transpose.mulVec (A.adjMat.transpose⁻¹.mulVec (fun _ => 1)) = fun _ => 1
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAT, Matrix.one_mulVec]
      exact congrFun this j
    have hs_lt_q : ∑ i : Fin S.card, p i < (q : ℝ) * (1 - t) := by
      have h1 : 1 / b = (q : ℝ) * (1 - t) := by
        dsimp [b, t, K0]; push_cast
        have hpos1 : (0 : ℝ) < 2 * (N : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
        field_simp [ne_of_gt hqR, ne_of_gt hNR, ne_of_gt hpos1, ne_of_gt hpos2]
        ring
      linarith [hp_sum, hs_lt_b]
    have hm_pos : 1 ≤ m := by
      dsimp [m]
      have hl1 : 1 ≤ Nat.clog 2 K0 := Nat.clog_pos (by norm_num) (by dsimp [K0]; omega)
      exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.one_le_pow 3 K0 (by dsimp [K0]; omega))) hl1
    have hlog_lb := (wordCountZm_lower_bound hS_ne.card_pos A p hp_pos hAp
      (by dsimp [t]; positivity) hm_pos).2 hs_lt_q
    have hgt_log2 := explicit_cutoff_gt_log_two (by omega : 2 ≤ q) hN_ge hS_ne.card_pos hS_le_N
    have hlog_gt : Real.log 2 < Real.log (wordCountZm A t m * (1 + t) ^ (q * (m + 1))) :=
      lt_of_lt_of_le hgt_log2 hlog_lb
    have hpos_prod : 0 < wordCountZm A t m * (1 + t) ^ (q * (m + 1)) := by
      by_contra hle; push Not at hle
      have h0 : wordCountZm A t m * (1 + t) ^ (q * (m + 1)) = 0 :=
        le_antisymm hle (mul_nonneg (wordCountZm_nonneg A (by dsimp [t]; positivity) m) (by positivity))
      rw [h0, Real.log_zero] at hlog_gt
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hgt2 : 2 < wordCountZm A t m * (1 + t) ^ (q * (m + 1)) := by
      exact (Real.log_lt_log_iff (by norm_num) hpos_prod).mp hlog_gt
    exact ⟨S, hS_ne, hS_le_N, hanti, hsc, hdet_sign, hgt2⟩
  refine ⟨?_, ?_, hviol⟩
  · constructor
    · intro hCH k S hS_ne _ t ht m
      exact wordCountZm_upper_bound hS_ne.card_pos (by omega) _
        (fun r hr => by
          have hno := (literalAllQCH_iff_no_strict_test_qfree hq2).mp hCH
          exact hno S.card _
            (OrientedDigraph.rev_not_hasDirectedCycleLe
              (inducedDigraph_not_hasDirectedCycleLe _ _ (hostTower_not_hasDirectedCycleLe q hq2 k))) r hr)
        ht m
    · intro hbound n hn D hdeg
      by_contra hfree
      obtain ⟨S, hS_ne, _, hanti, _, hdet_sign, hgt2⟩ := hviol n hn D hfree hdeg
      let A := inducedDigraph (hostTower q hq2 (2 * (n * (q + 1) + 3) * q)) (fun i => (S.equivFin.symm i).1)
      have hdet_int : 1 ≤ |A.adjMat.det| := by
        let AZ : Matrix (Fin S.card) (Fin S.card) ℤ := Matrix.of fun i j => if A.adj i j = true then 1 else 0
        have hmap : A.adjMat = (Int.castRingHom ℝ).mapMatrix AZ := by
          ext i j; simp [AZ, OrientedDigraph.adjMat]
        have hcast : A.adjMat.det = (AZ.det : ℝ) := by
          rw [hmap, ← RingHom.map_det (Int.castRingHom ℝ) AZ]; rfl
        have hzne : AZ.det ≠ 0 := fun h0 => by rw [hcast, h0, Int.cast_zero, mul_zero] at hdet_sign; linarith
        rw [hcast]; exact_mod_cast Int.one_le_abs hzne
      let t0 : ℝ := (1 : ℝ) / (2 * (n * (q + 1)) + 1 : ℕ)
      let m0 : ℕ := 64 * (2 * (n * (q + 1)) + 1) ^ 3 * Nat.clog 2 (2 * (n * (q + 1)) + 1)
      have hle1 := hbound (2 * (n * (q + 1) + 3) * q) S hS_ne hanti t0 (by dsimp [t0]; positivity) m0
      have hpos_rhs : 0 ≤ wordCountZm A t0 m0 * (1 + t0) ^ (q * (m0 + 1)) :=
        mul_nonneg (wordCountZm_nonneg A (by dsimp [t0]; positivity) m0) (by dsimp [t0]; positivity)
      nlinarith
  · constructor
    · intro hCH N _ k K0 t m S hS_ne _ _ _ _ hdet_sign
      let A := inducedDigraph (hostTower q hq2 k) (fun i => (S.equivFin.symm i).1)
      have ht_pos : 0 < t := by show 0 < (1 : ℝ) / ((2 * N + 1 : ℕ) : ℝ); positivity
      have hup := wordCountZm_upper_bound (q := q) hS_ne.card_pos (by omega) A
        (fun r hr => by
          have hno := (literalAllQCH_iff_no_strict_test_qfree hq2).mp hCH
          exact hno S.card _
            (OrientedDigraph.rev_not_hasDirectedCycleLe
              (inducedDigraph_not_hasDirectedCycleLe _ _ (hostTower_not_hasDirectedCycleLe q hq2 k))) r hr)
        ht_pos m
      have hdet_int : 1 ≤ |A.adjMat.det| := by
        let AZ : Matrix (Fin S.card) (Fin S.card) ℤ := Matrix.of fun i j => if A.adj i j = true then 1 else 0
        have hmap : A.adjMat = (Int.castRingHom ℝ).mapMatrix AZ := by
          ext i j; simp [AZ, OrientedDigraph.adjMat]
        have hcast : A.adjMat.det = (AZ.det : ℝ) := by
          rw [hmap, ← RingHom.map_det (Int.castRingHom ℝ) AZ]; rfl
        have hzne : AZ.det ≠ 0 := fun h0 => by rw [hcast, h0, Int.cast_zero, mul_zero] at hdet_sign; linarith
        rw [hcast]; exact_mod_cast Int.one_le_abs hzne
      have hnn : 0 ≤ wordCountZm A t m * (1 + t) ^ (q * (m + 1)) :=
        mul_nonneg (wordCountZm_nonneg A ht_pos m) (by positivity)
      nlinarith
    · intro hbound n hn D hdeg
      by_contra hfree
      obtain ⟨S, hS_ne, hS_le_N, hanti, hsc, hdet_sign, hgt2⟩ := hviol n hn D hfree hdeg
      have hle1 := hbound (n * (q + 1)) (by nlinarith) S hS_ne hS_le_N hanti hsc hdet_sign
      linarith

/-- **Exact Cone-Probability Identity (`V47` §4.2, Eq. 11):**
    When `A x = 1`, `x > 0`, and `IsUnit A.det`,
    `|det A| * Z_m(A, t) = (∏_j (1 + t x_j)^{-(m+1)}) * Pr{A⁻ᵀ V ≥ 0}`
    where `V_j` are independent `Gamma(m+1, 1 + t x_j)` variables! -/
theorem wordCountZm_cone_prob_identity {h : ℕ} (D : OrientedDigraph h)
    (hA_unit : IsUnit D.adjMat.det) (x : Fin h → ℝ) (hx_pos : ∀ i, 0 < x i)
    (hAx : ∀ i, (D.adjMat.mulVec x) i = 1) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    let γ (j : Fin h) (v : ℝ) : ℝ :=
      (1 + t * x j) ^ (m + 1) * v ^ m * Real.exp (-(1 + t * x j) * v) / (m.factorial : ℝ)
    let coneSet : Set (Fin h → ℝ) :=
      {v | (∀ j, 0 < v j) ∧ ∀ i, 0 ≤ (D.adjMat.transpose⁻¹.mulVec v) i}
    |D.adjMat.det| * wordCountZm D t m =
      (∏ j : Fin h, ((1 + t * x j) ^ (m + 1))⁻¹) * ∫ v in coneSet, ∏ j : Fin h, γ j (v j) := by
  intro γ coneSet
  have hAT_unit : IsUnit D.adjMat.transpose.det := by rwa [Matrix.det_transpose]
  let posOrth : Set (Fin h → ℝ) := Set.univ.pi fun _ => Set.Ioi (0 : ℝ)
  let Lclm : (Fin h → ℝ) →L[ℝ] (Fin h → ℝ) := D.adjMat.transpose.mulVecLin.toContinuousLinearMap
  have hinj : Set.InjOn Lclm posOrth := fun u _ v _ huv => by
    have huv' : D.adjMat.transpose.mulVec u = D.adjMat.transpose.mulVec v := huv
    have h1 := congrArg D.adjMat.transpose⁻¹.mulVec huv'
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAT_unit,
      Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact h1
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).measurableSet
    (fun u _ => Lclm.hasFDerivAt.hasFDerivWithinAt) hinj (fun v => ∏ j : Fin h, γ j (v j))
  have hdet_clm : |Lclm.det| = |D.adjMat.det| := by
    congr 1; rw [show Lclm.det = LinearMap.det (Matrix.toLin' D.adjMat.transpose) from rfl,
      LinearMap.det_toLin', Matrix.det_transpose]
  have heq_set : Lclm '' posOrth =ᵐ[volume] coneSet := by
    have hsub1 : Lclm '' posOrth ⊆ coneSet := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨fun j => ?_, fun i => ?_⟩
      · have hpos := hu j (Set.mem_univ j)
        have hcol_ne : ∃ i, D.adjMat i j = 1 := by
          by_contra hall; push Not at hall
          have h0 : ∀ i, D.adjMat i j = 0 := fun i => by
            dsimp [OrientedDigraph.adjMat] at hall ⊢
            cases ha : D.adj i j; rfl; exact absurd (by simp [ha]) (hall i)
          exact (isUnit_iff_ne_zero.mp hA_unit) (Matrix.det_eq_zero_of_column_eq_zero j h0)
        obtain ⟨i0, hi0⟩ := hcol_ne
        exact Finset.sum_pos' (fun i _ => mul_nonneg (D.adjMat_nonneg i j) (le_of_lt (hu i (Set.mem_univ i))))
          ⟨i0, Finset.mem_univ i0, by rw [hi0, one_mul]; exact hu i0 (Set.mem_univ i0)⟩
      · have : D.adjMat.transpose⁻¹.mulVec (Lclm u) = u := by
          show D.adjMat.transpose⁻¹.mulVec (D.adjMat.transpose.mulVec u) = u
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAT_unit, Matrix.one_mulVec]
        rw [this]; exact le_of_lt (hu i (Set.mem_univ i))
    have hsub2 : coneSet ⊆ Lclm '' (Set.univ.pi fun _ => Set.Ici (0 : ℝ)) := by
      intro v hv
      exact ⟨D.adjMat.transpose⁻¹.mulVec v, fun i _ => hv.2 i, by
        show D.adjMat.transpose.mulVec (D.adjMat.transpose⁻¹.mulVec v) = v
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAT_unit, Matrix.one_mulVec]⟩
    have hae : (Lclm '' posOrth : Set (Fin h → ℝ)) =ᵐ[volume]
        (Lclm '' (Set.univ.pi fun _ => Set.Ici (0 : ℝ))) := by
      have hdiff : volume ((Lclm '' (Set.univ.pi fun _ => Set.Ici (0 : ℝ))) \ (Lclm '' posOrth)) = 0 := by
        have hsub : (Lclm '' (Set.univ.pi fun _ => Set.Ici (0 : ℝ))) \ (Lclm '' posOrth) ⊆
            Lclm '' ((Set.univ.pi fun _ => Set.Ici (0 : ℝ)) \ posOrth) := by
          rintro _ ⟨⟨x, hx, rfl⟩, hnot⟩
          exact ⟨x, ⟨hx, fun hx' => hnot ⟨x, hx', rfl⟩⟩, rfl⟩
        refine measure_mono_null hsub ?_
        have hzero : volume ((Set.univ.pi fun _ => Set.Ici (0 : ℝ)) \ posOrth) = 0 := by
          have := Measure.ae_eq_set_pi (I := (Set.univ : Set (Fin h))) fun (_ : Fin h) _ =>
            MeasureTheory.Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a := (0 : ℝ))
          exact (ae_eq_set.mp this).2
        rw [show Lclm '' ((Set.univ.pi fun _ => Set.Ici (0 : ℝ)) \ posOrth) =
            Lclm.toLinearMap '' ((Set.univ.pi fun _ => Set.Ici (0 : ℝ)) \ posOrth) from rfl,
          MeasureTheory.Measure.addHaar_image_linearMap volume Lclm.toLinearMap, hzero, mul_zero]
      have hsub_po : Lclm '' posOrth ⊆ Lclm '' (Set.univ.pi fun _ => Set.Ici (0 : ℝ)) := by
        rintro _ ⟨u, hu, rfl⟩; exact ⟨u, fun i hi => show 0 ≤ u i from le_of_lt (hu i hi), rfl⟩
      exact ae_eq_set.mpr ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub_po).subset measure_empty, hdiff⟩
    exact ae_eq_set.mpr ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub1).subset measure_empty,
      measure_mono_null (Set.sdiff_subset_sdiff_left hsub2) (ae_eq_set.mp hae).2⟩
  rw [wordCountZm_eq_wordIntegralZm D ht m, ← MeasureTheory.setIntegral_congr_set heq_set, hcov, hdet_clm]
  simp_rw [smul_eq_mul]
  rw [MeasureTheory.integral_const_mul, ← mul_assoc,
    mul_comm (∏ j : Fin h, ((1 + t * x j) ^ (m + 1))⁻¹) |D.adjMat.det|, mul_assoc]
  congr 1
  unfold wordIntegralZm
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).measurableSet fun u _ => ?_
  have hx_eq : dotProduct x (D.adjMat.transpose.mulVec u) = ∑ i : Fin h, u i := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact Finset.sum_congr rfl fun i _ => by rw [hAx i, one_mul]
  have hprod_γ : (∏ j : Fin h, ((1 + t * x j) ^ (m + 1))⁻¹) * (∏ j : Fin h, γ j (Lclm u j)) =
      ∏ j : Fin h, (Lclm u j) ^ m * Real.exp (-(1 + t * x j) * Lclm u j) / (m.factorial : ℝ) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ => ?_
    dsimp [γ]; have hne : (1 + t * x j) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by nlinarith [hx_pos j])
    field_simp [hne]
  rw [hprod_γ, ← hx_eq]
  have he : Real.exp (-t * dotProduct x (D.adjMat.transpose.mulVec u)) =
      ∏ j : Fin h, Real.exp (-t * x j * (D.adjMat.transpose.mulVec u) j) := by
    rw [← Real.exp_sum, dotProduct, Finset.mul_sum]
    exact congrArg Real.exp (Finset.sum_congr rfl fun j _ => by ring)
  rw [he, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hre : Real.exp (-t * x j * (D.adjMat.transpose.mulVec u) j) *
        Real.exp (-(D.adjMat.transpose.mulVec u) j) =
      Real.exp (-(1 + t * x j) * (D.adjMat.transpose.mulVec u) j) := by
    rw [← Real.exp_add]; congr 1; ring
  show Real.exp (-t * x j * (D.adjMat.transpose.mulVec u) j) *
        (Real.exp (-(D.adjMat.transpose.mulVec u) j) * (D.adjMat.transpose.mulVec u) j ^ m / (m.factorial : ℝ)) =
      (D.adjMat.transpose.mulVec u) j ^ m * Real.exp (-(1 + t * x j) * (D.adjMat.transpose.mulVec u) j) / (m.factorial : ℝ)
  linear_combination ((D.adjMat.transpose.mulVec u) j ^ m / (m.factorial : ℝ)) * hre

/-- **Exact Small-`t` Growth Rate (`V47` §4.2):**
    If `A x = 1`, `x > 0`, `p = A⁻ᵀ 1 > 0`, and `IsUnit A.det`, then for all sufficiently small
    `t > 0`, `(-log (|det A| * Z_m(A, t))) / (m + 1) → ∑_j log (1 + t x_j)` as `m → ∞`! -/
theorem wordCountZm_small_t_growth_rate {h : ℕ} (hh : 0 < h) (D : OrientedDigraph h)
    (hA_unit : IsUnit D.adjMat.det) (x : Fin h → ℝ) (hx_pos : ∀ i, 0 < x i)
    (hAx : ∀ i, (D.adjMat.mulVec x) i = 1)
    (hp_pos : ∀ i, 0 < (D.adjMat.transpose⁻¹.mulVec (fun _ => 1)) i) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      Filter.Tendsto
        (fun m : ℕ => -Real.log (|D.adjMat.det| * wordCountZm D t m) / ((m + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (∑ j : Fin h, Real.log (1 + t * x j))) := by
  let p0 : Fin h → ℝ := D.adjMat.transpose⁻¹.mulVec (fun _ => 1)
  obtain ⟨iMin, _, hiMin⟩ := Finset.exists_min_image Finset.univ p0 ⟨⟨0, hh⟩, Finset.mem_univ _⟩
  set c0 := p0 iMin
  have hc0_pos : 0 < c0 := hp_pos iMin
  let M0 : ℝ := 1 + ∑ i : Fin h, ∑ j : Fin h, |D.adjMat.transpose⁻¹ i j|
  have hM0_pos : 0 < M0 := by dsimp [M0]; positivity
  let xmax : ℝ := Finset.univ.sup' ⟨⟨0, hh⟩, Finset.mem_univ _⟩ x
  have hxmax_pos : 0 < xmax := lt_of_lt_of_le (hx_pos ⟨0, hh⟩) (Finset.le_sup' x (Finset.mem_univ _))
  let t₀ : ℝ := c0 / (2 * M0 * xmax)
  have ht₀_pos : 0 < t₀ := div_pos hc0_pos (by positivity)
  refine ⟨t₀, ht₀_pos, fun t ht ht_lt => ?_⟩
  let μ (j : Fin h) : ℝ := 1 / (1 + t * x j)
  let c (i : Fin h) : ℝ := (D.adjMat.transpose⁻¹.mulVec μ) i
  have hc_pos : ∀ i, 0 < c i := fun i => by
    have hdiff : |p0 i - c i| ≤ c0 / 2 := by
      have h1 : p0 i - c i = ∑ j : Fin h, D.adjMat.transpose⁻¹ i j * (t * x j / (1 + t * x j)) := by
        dsimp [p0, c, μ]; simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpos : 0 < 1 + t * x j := by nlinarith [hx_pos j]
        field_simp [ne_of_gt hpos]; ring
      rw [h1]
      calc |∑ j : Fin h, D.adjMat.transpose⁻¹ i j * (t * x j / (1 + t * x j))|
          ≤ ∑ j : Fin h, |D.adjMat.transpose⁻¹ i j| * (t * x j / (1 + t * x j)) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (le_of_lt ht) (le_of_lt (hx_pos j))) (by nlinarith [hx_pos j]))])
        _ ≤ ∑ j : Fin h, |D.adjMat.transpose⁻¹ i j| * (t * xmax) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
                have hden : 1 ≤ 1 + t * x j := by nlinarith [hx_pos j]
                have hxle : x j ≤ xmax := Finset.le_sup' x (Finset.mem_univ j)
                calc t * x j / (1 + t * x j) ≤ t * x j / 1 :=
                      div_le_div_of_nonneg_left (by nlinarith [hx_pos j]) one_pos hden
                  _ = t * x j := div_one _
                  _ ≤ t * xmax := by nlinarith) (abs_nonneg _)
        _ ≤ M0 * (t * xmax) := by
              rw [← Finset.sum_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hrow_le : ∑ j : Fin h, |D.adjMat.transpose⁻¹ i j| ≤
                  ∑ a : Fin h, ∑ j : Fin h, |D.adjMat.transpose⁻¹ a j| :=
                Finset.single_le_sum (f := fun a => ∑ j : Fin h, |D.adjMat.transpose⁻¹ a j|)
                  (fun a _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
              dsimp [M0]; linarith
        _ ≤ c0 / 2 := by
              have h1 : t * (2 * M0 * xmax) < c0 := (lt_div_iff₀ (by positivity : 0 < 2 * M0 * xmax)).mp ht_lt
              linarith
    have hlo : c0 ≤ p0 i := hiMin i (Finset.mem_univ i)
    linarith [(abs_le.mp hdiff).2]
  -- By Chebyshev on `V_j / (m + 1)` with mean `μ_j = 1 / (1 + t x_j)` and var `1 / ((m+1)(1+t x_j)²)`:
  -- `Pr(A⁻ᵀ V ≥ 0) → 1`, so `-log Pr(A⁻ᵀ V ≥ 0) / (m + 1) → 0`!
  have hprob_lim : Filter.Tendsto (fun m : ℕ =>
      ∫ v in {v : Fin h → ℝ | (∀ j, 0 < v j) ∧ ∀ i, 0 ≤ (D.adjMat.transpose⁻¹.mulVec v) i},
        ∏ j : Fin h, (1 + t * x j) ^ (m + 1) * v j ^ m *
          Real.exp (-(1 + t * x j) * v j) / (m.factorial : ℝ))
      Filter.atTop (nhds 1) := by
    obtain ⟨i0, _, hi0_min⟩ := Finset.exists_min_image Finset.univ c ⟨⟨0, hh⟩, Finset.mem_univ _⟩
    set cmin := c i0
    have hcmin_pos : 0 < cmin := hc_pos i0
    let Mnorm : ℝ := 1 + ∑ i : Fin h, ∑ j : Fin h, |D.adjMat.transpose⁻¹ i j|
    have hM_pos : 0 < Mnorm := by dsimp [Mnorm]; positivity
    let δ : ℝ := cmin / Mnorm
    have hδ_pos : 0 < δ := div_pos hcmin_pos hM_pos
    let coneSet : Set (Fin h → ℝ) :=
      {v | (∀ j, 0 < v j) ∧ ∀ i, 0 ≤ (D.adjMat.transpose⁻¹.mulVec v) i}
    let posOrth : Set (Fin h → ℝ) := Set.univ.pi fun _ => Set.Ioi (0 : ℝ)
    have hcone_sub : coneSet ⊆ posOrth := fun v hv j _ => hv.1 j
    have hcone_meas : MeasurableSet coneSet := by
      have h1 : MeasurableSet {v : Fin h → ℝ | ∀ j, 0 < v j} := by
        simpa [Set.ofPred_forall] using MeasurableSet.iInter fun j : Fin h =>
          measurableSet_lt measurable_const (measurable_pi_apply j)
      have h2 : MeasurableSet {v : Fin h → ℝ | ∀ i, 0 ≤ (D.adjMat.transpose⁻¹.mulVec v) i} := by
        have heq : {v : Fin h → ℝ | ∀ i, 0 ≤ (D.adjMat.transpose⁻¹.mulVec v) i} =
            ⋂ i : Fin h, {v : Fin h → ℝ | 0 ≤ ∑ j : Fin h, D.adjMat.transpose⁻¹ i j * v j} := by
          ext v; simp [Matrix.mulVec, dotProduct]
        rw [heq]
        exact MeasurableSet.iInter fun i : Fin h =>
          measurableSet_le measurable_const (Finset.measurable_sum Finset.univ fun j _ =>
            measurable_const.mul (measurable_pi_apply j))
      exact h1.inter h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun m : ℕ => 1 - (∑ j : Fin h, 1 / (δ * (1 + t * x j)) ^ 2) / ((m + 1 : ℕ) : ℝ))
      (h := fun _ => 1) ?_ tendsto_const_nhds ?_ ?_
    · have h0 : Filter.Tendsto
          (fun m : ℕ => (∑ j : Fin h, 1 / (δ * (1 + t * x j)) ^ 2) / ((m + 1 : ℕ) : ℝ))
          Filter.atTop (nhds 0) := by
        have hinv : Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
          Filter.Tendsto.comp tendsto_inv_atTop_zero
            (Filter.Tendsto.comp tendsto_natCast_atTop_atTop
              (Filter.tendsto_atTop_mono (fun m => Nat.le_succ m) Filter.tendsto_id))
        have hmul := hinv.const_mul (∑ j : Fin h, 1 / (δ * (1 + t * x j)) ^ 2)
        rw [mul_zero] at hmul
        exact hmul.congr fun m => (div_eq_mul_inv _ _).symm
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      rw [sub_zero] at hsub
      exact hsub
    · intro m
      let r (j : Fin h) : ℝ := 1 + t * x j
      have hr_pos : ∀ j, 0 < r j := fun j => by dsimp [r]; nlinarith [hx_pos j]
      let γ (j : Fin h) (v : ℝ) : ℝ :=
        r j ^ (m + 1) * v ^ m * Real.exp (-r j * v) / (m.factorial : ℝ)
      let Pγ (v : Fin h → ℝ) : ℝ := ∏ j : Fin h, γ j (v j)
      have hγ_nn : ∀ j v, 0 < v → 0 ≤ γ j v := fun j v hv => by
        dsimp [γ]; exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt (hr_pos j)) _)
          (pow_nonneg (le_of_lt hv) _)) (le_of_lt (Real.exp_pos _))) (Nat.cast_nonneg _)
      have hγ_int : ∀ j, ∫ v in Set.Ioi (0 : ℝ), γ j v = 1 := fun j => by
        have hfn : γ j = fun v => (r j ^ (m + 1) / (m.factorial : ℝ)) * (v ^ m * Real.exp (-r j * v)) :=
          funext fun v => by dsimp [γ]; ring
        rw [hfn, MeasureTheory.integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi_nat m (hr_pos j)]
        field_simp [ne_of_gt (hr_pos j), (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m.factorial : ℝ) ≠ 0)]
      have hγ_var : ∀ j, ∫ v in Set.Ioi (0 : ℝ), (v / ((m + 1 : ℕ) : ℝ) - μ j) ^ 2 * γ j v =
          1 / (((m + 1 : ℕ) : ℝ) * r j ^ 2) := fun j => by
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hfne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have h0 := (integrableOn_pow_mul_exp_neg_mul_Ioi_nat m (hr_pos j)).const_mul (r j ^ (m + 1) / (m.factorial : ℝ))
        have h1 := (integrableOn_pow_mul_exp_neg_mul_Ioi_nat (m + 1) (hr_pos j)).const_mul (r j ^ (m + 1) / (m.factorial : ℝ))
        have h2 := (integrableOn_pow_mul_exp_neg_mul_Ioi_nat (m + 2) (hr_pos j)).const_mul (r j ^ (m + 1) / (m.factorial : ℝ))
        have hm_1 : ∫ v in Set.Ioi (0 : ℝ), v * γ j v = ((m + 1 : ℕ) : ℝ) / r j := by
          have hfn : (fun v => v * γ j v) = fun v =>
              (r j ^ (m + 1) / (m.factorial : ℝ)) * (v ^ (m + 1) * Real.exp (-r j * v)) :=
            funext fun v => by dsimp [γ]; rw [pow_succ]; ring
          rw [hfn, MeasureTheory.integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi_nat (m + 1) (hr_pos j),
            Nat.factorial_succ]; push_cast; field_simp [ne_of_gt (hr_pos j), hfne]; ring
        have hm_2 : ∫ v in Set.Ioi (0 : ℝ), v ^ 2 * γ j v =
            ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) / r j ^ 2 := by
          have hfn : (fun v => v ^ 2 * γ j v) = fun v =>
              (r j ^ (m + 1) / (m.factorial : ℝ)) * (v ^ (m + 2) * Real.exp (-r j * v)) :=
            funext fun v => by dsimp [γ]; rw [pow_add]; ring
          rw [hfn, MeasureTheory.integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi_nat (m + 2) (hr_pos j),
            Nat.factorial_succ, Nat.factorial_succ]; push_cast; field_simp [ne_of_gt (hr_pos j), hfne]; ring
        have heq_s : ∀ v : ℝ, (v / ((m + 1 : ℕ) : ℝ) - μ j) ^ 2 * γ j v =
            (1 / ((m + 1 : ℕ) : ℝ) ^ 2) * (v ^ 2 * γ j v) -
            (2 * μ j / ((m + 1 : ℕ) : ℝ)) * (v * γ j v) + μ j ^ 2 * γ j v := fun v => by ring
        have hI0 : IntegrableOn (γ j) (Set.Ioi (0 : ℝ)) volume := by
          have : γ j = fun v => (r j ^ (m + 1) / (m.factorial : ℝ)) * (v ^ m * Real.exp (-r j * v)) :=
            funext fun v => by dsimp [γ]; ring
          rwa [this]
        have hI1 : IntegrableOn (fun v => v * γ j v) (Set.Ioi (0 : ℝ)) volume := by
          have : (fun v => v * γ j v) = fun v => (r j ^ (m + 1) / (m.factorial : ℝ)) * (v ^ (m + 1) * Real.exp (-r j * v)) :=
            funext fun v => by dsimp [γ]; rw [pow_succ]; ring
          rwa [this]
        have hI2 : IntegrableOn (fun v => v ^ 2 * γ j v) (Set.Ioi (0 : ℝ)) volume := by
          have : (fun v => v ^ 2 * γ j v) = fun v => (r j ^ (m + 1) / (m.factorial : ℝ)) * (v ^ (m + 2) * Real.exp (-r j * v)) :=
            funext fun v => by dsimp [γ]; rw [pow_add]; ring
          rwa [this]
        simp_rw [heq_s]
        rw [MeasureTheory.integral_add
              (f := fun v => (1 / ((m + 1 : ℕ) : ℝ) ^ 2) * (v ^ 2 * γ j v) -
                (2 * μ j / ((m + 1 : ℕ) : ℝ)) * (v * γ j v))
              (g := fun v => μ j ^ 2 * γ j v)
              ((hI2.const_mul _).sub (hI1.const_mul _)) (hI0.const_mul _),
            MeasureTheory.integral_sub
              (f := fun v => (1 / ((m + 1 : ℕ) : ℝ) ^ 2) * (v ^ 2 * γ j v))
              (g := fun v => (2 * μ j / ((m + 1 : ℕ) : ℝ)) * (v * γ j v))
              (hI2.const_mul _) (hI1.const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const_mul, hm_2, hm_1, hγ_int j]
        dsimp [μ, r]; push_cast; field_simp [hm1, ne_of_gt (hr_pos j)]; ring
      have hPγ_int_on : IntegrableOn Pγ posOrth volume := by
        have hpi : (volume : Measure (Fin h → ℝ)).restrict posOrth =
            Measure.pi fun _ : Fin h => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
          rw [volume_pi, Measure.restrict_pi_pi]
        change Integrable _ _; rw [hpi]
        exact Integrable.fintype_prod fun j => by
          have : γ j = fun v => (r j ^ (m + 1) / (m.factorial : ℝ)) * (v ^ m * Real.exp (-r j * v)) :=
            funext fun v => by dsimp [γ]; ring
          rw [this]; exact (integrableOn_pow_mul_exp_neg_mul_Ioi_nat m (hr_pos j)).const_mul _
      have hPγ_one : ∫ v in posOrth, Pγ v = 1 := by
        have hpi : (volume : Measure (Fin h → ℝ)).restrict posOrth =
            Measure.pi fun _ : Fin h => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
          rw [volume_pi, Measure.restrict_pi_pi]
        rw [hpi, MeasureTheory.integral_fintype_prod_eq_prod]; simp [hγ_int]
      have hpos_m : MeasurableSet posOrth := (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).measurableSet
      have hdiff_le : ∫ v in posOrth \ coneSet, Pγ v ≤
          (∑ j : Fin h, 1 / (δ * r j) ^ 2) / ((m + 1 : ℕ) : ℝ) := by
        have hpt : ∀ v ∈ posOrth, (posOrth \ coneSet).indicator Pγ v ≤
            (1 / δ ^ 2) * ∑ j : Fin h, Pγ v * (v j / ((m + 1 : ℕ) : ℝ) - μ j) ^ 2 := fun v hv => by
          have hPnn : 0 ≤ Pγ v := Finset.prod_nonneg fun j _ => hγ_nn j _ (hv j (Set.mem_univ j))
          by_cases hm : v ∈ posOrth \ coneSet
          · rw [Set.indicator_of_mem hm]
            have hex_bad : ∃ j : Fin h, δ ≤ |v j / ((m + 1 : ℕ) : ℝ) - μ j| := by
              by_contra hall; push Not at hall
              apply hm.2; refine ⟨fun j => hv j (Set.mem_univ j), fun i => ?_⟩
              have hsc : (D.adjMat.transpose⁻¹.mulVec v) i =
                  ((m + 1 : ℕ) : ℝ) * (c i + ∑ j : Fin h, D.adjMat.transpose⁻¹ i j *
                    (v j / ((m + 1 : ℕ) : ℝ) - μ j)) := by
                have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                dsimp [c]; simp only [Matrix.mulVec, dotProduct, mul_add, Finset.mul_sum,
                  ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun j _ => by field_simp [hm1]; ring
              rw [hsc]; refine mul_nonneg (by positivity) ?_
              have hsum_abs : |∑ j : Fin h, D.adjMat.transpose⁻¹ i j *
                  (v j / ((m + 1 : ℕ) : ℝ) - μ j)| ≤ cmin := by
                calc |∑ j, D.adjMat.transpose⁻¹ i j * (v j / ((m + 1 : ℕ) : ℝ) - μ j)|
                    ≤ ∑ j, |D.adjMat.transpose⁻¹ i j| * |v j / ((m + 1 : ℕ) : ℝ) - μ j| :=
                        (Finset.abs_sum_le_sum_abs _ _).trans
                          (Finset.sum_le_sum fun j _ => by rw [abs_mul])
                  _ ≤ ∑ j, |D.adjMat.transpose⁻¹ i j| * δ :=
                        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_of_lt (hall j)) (abs_nonneg _)
                  _ ≤ Mnorm * δ := by
                        rw [← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hδ_pos)
                        dsimp [Mnorm]
                        linarith [Finset.single_le_sum (f := fun a => ∑ j : Fin h, |D.adjMat.transpose⁻¹ a j|)
                          (fun a _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)]
                  _ = cmin := mul_div_cancel₀ _ (ne_of_gt hM_pos)
              linarith [hi0_min i (Finset.mem_univ i), (abs_le.mp hsum_abs).1]
            obtain ⟨j0, hj0⟩ := hex_bad
            have hsq : δ ^ 2 ≤ (v j0 / ((m + 1 : ℕ) : ℝ) - μ j0) ^ 2 := by
              nlinarith [sq_abs (v j0 / ((m + 1 : ℕ) : ℝ) - μ j0)]
            have hsum_ge : Pγ v * δ ^ 2 ≤ ∑ j : Fin h, Pγ v * (v j / ((m + 1 : ℕ) : ℝ) - μ j) ^ 2 :=
              le_trans (mul_le_mul_of_nonneg_left hsq hPnn)
                (Finset.single_le_sum (f := fun j => Pγ v * (v j / ((m + 1 : ℕ) : ℝ) - μ j) ^ 2)
                  (fun j _ => mul_nonneg hPnn (sq_nonneg _)) (Finset.mem_univ j0))
            have hmul : (1 / δ ^ 2) * (Pγ v * δ ^ 2) = Pγ v := by field_simp [ne_of_gt hδ_pos]
            calc Pγ v = (1 / δ ^ 2) * (Pγ v * δ ^ 2) := hmul.symm
              _ ≤ (1 / δ ^ 2) * ∑ j : Fin h, Pγ v * (v j / ((m + 1 : ℕ) : ℝ) - μ j) ^ 2 :=
                  mul_le_mul_of_nonneg_left hsum_ge (by positivity)
          · rw [Set.indicator_of_notMem hm]
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => mul_nonneg hPnn (sq_nonneg _))
        have hint_var : ∀ j : Fin h,
            IntegrableOn (fun v : Fin h → ℝ => Pγ v * (v j / ((m + 1 : ℕ) : ℝ) - μ j) ^ 2) posOrth volume := fun j => by
          have hpi : (volume : Measure (Fin h → ℝ)).restrict posOrth =
              Measure.pi fun _ : Fin h => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
            rw [volume_pi, Measure.restrict_pi_pi]
          have hfn : (fun v : Fin h → ℝ => Pγ v * (v j / ((m + 1 : ℕ) : ℝ) - μ j) ^ 2) =
              fun v => ∏ k : Fin h, if k = j then (v k / ((m + 1 : ℕ) : ℝ) - μ k) ^ 2 * γ k (v k) else γ k (v k) :=
            funext fun v => by
              dsimp [Pγ]
              rw [← Finset.mul_prod_erase Finset.univ
                    (fun k => if k = j then (v k / ((m + 1 : ℕ) : ℝ) - μ k) ^ 2 * γ k (v k) else γ k (v k))
                    (Finset.mem_univ j),
                  ← Finset.mul_prod_erase Finset.univ (fun k => γ k (v k)) (Finset.mem_univ j)]
              simp only [↓reduceIte]
              have hr : ∏ k ∈ Finset.univ.erase j,
                    (if k = j then (v k / ((m + 1 : ℕ) : ℝ) - μ k) ^ 2 * γ k (v k) else γ k (v k)) =
                  ∏ k ∈ Finset.univ.erase j, γ k (v k) :=
                Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
              rw [hr]; ring
          rw [hfn]; change Integrable _ _; rw [hpi]
          refine Integrable.fintype_prod
            (f := fun (k : Fin h) (v : ℝ) => if k = j then (v / ((m + 1 : ℕ) : ℝ) - μ k) ^ 2 * γ k v else γ k v)
            fun k => ?_
          split_ifs with hkj
          · have heq : (fun v : ℝ => (v / ((m + 1 : ℕ) : ℝ) - μ k) ^ 2 * γ k v) = fun v =>
                (r k ^ (m + 1) / ((m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2)) * (v ^ (m + 2) * Real.exp (-r k * v)) -
                (2 * μ k * r k ^ (m + 1) / ((m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ))) * (v ^ (m + 1) * Real.exp (-r k * v)) +
                (μ k ^ 2 * r k ^ (m + 1) / (m.factorial : ℝ)) * (v ^ m * Real.exp (-r k * v)) :=
              funext fun v => by dsimp [γ]; rw [pow_add, pow_succ]; ring
            rw [heq]
            exact (((integrableOn_pow_mul_exp_neg_mul_Ioi_nat (m + 2) (hr_pos k)).const_mul _).sub
              ((integrableOn_pow_mul_exp_neg_mul_Ioi_nat (m + 1) (hr_pos k)).const_mul _)).add
              ((integrableOn_pow_mul_exp_neg_mul_Ioi_nat m (hr_pos k)).const_mul _)
          · have : γ k = fun v => (r k ^ (m + 1) / (m.factorial : ℝ)) * (v ^ m * Real.exp (-r k * v)) :=
              funext fun v => by dsimp [γ]; ring
            rw [this]; exact (integrableOn_pow_mul_exp_neg_mul_Ioi_nat m (hr_pos k)).const_mul _
        have hvar_val : ∀ j : Fin h,
            ∫ v in posOrth, Pγ v * (v j / ((m + 1 : ℕ) : ℝ) - μ j) ^ 2 =
            1 / (((m + 1 : ℕ) : ℝ) * r j ^ 2) := fun j => by
          have hpi : (volume : Measure (Fin h → ℝ)).restrict posOrth =
              Measure.pi fun _ : Fin h => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
            rw [volume_pi, Measure.restrict_pi_pi]
          have hfn : (fun v : Fin h → ℝ => Pγ v * (v j / ((m + 1 : ℕ) : ℝ) - μ j) ^ 2) =
              fun v => ∏ k : Fin h, if k = j then (v k / ((m + 1 : ℕ) : ℝ) - μ k) ^ 2 * γ k (v k) else γ k (v k) :=
            funext fun v => by
              dsimp [Pγ]
              rw [← Finset.mul_prod_erase Finset.univ
                    (fun k => if k = j then (v k / ((m + 1 : ℕ) : ℝ) - μ k) ^ 2 * γ k (v k) else γ k (v k))
                    (Finset.mem_univ j),
                  ← Finset.mul_prod_erase Finset.univ (fun k => γ k (v k)) (Finset.mem_univ j)]
              simp only [↓reduceIte]
              have hr : ∏ k ∈ Finset.univ.erase j,
                    (if k = j then (v k / ((m + 1 : ℕ) : ℝ) - μ k) ^ 2 * γ k (v k) else γ k (v k)) =
                  ∏ k ∈ Finset.univ.erase j, γ k (v k) :=
                Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
              rw [hr]; ring
          rw [hfn, hpi, MeasureTheory.integral_fintype_prod_eq_prod
            (f := fun (k : Fin h) (v : ℝ) => if k = j then (v / ((m + 1 : ℕ) : ℝ) - μ k) ^ 2 * γ k v else γ k v),
            Finset.prod_eq_single j]
          · rw [show (fun x => if j = j then (x / ((m + 1 : ℕ) : ℝ) - μ j) ^ 2 * γ j x else γ j x) =
                fun x => (x / ((m + 1 : ℕ) : ℝ) - μ j) ^ 2 * γ j x by funext x; simp]
            exact hγ_var j
          · intro k _ hk
            rw [show (fun x => if k = j then (x / ((m + 1 : ℕ) : ℝ) - μ k) ^ 2 * γ k x else γ k x) =
                fun x => γ k x by funext x; simp [hk]]
            exact hγ_int k
          · intro hk; exact absurd (Finset.mem_univ j) hk
        have hind_eq : ∫ v in posOrth \ coneSet, Pγ v =
            ∫ v in posOrth, (posOrth \ coneSet).indicator Pγ v := by
          rw [MeasureTheory.setIntegral_indicator (hpos_m.diff hcone_meas),
            Set.inter_eq_right.mpr Set.sdiff_subset]
        rw [hind_eq]
        calc ∫ v in posOrth, (posOrth \ coneSet).indicator Pγ v
            ≤ ∫ v in posOrth, (1 / δ ^ 2) * ∑ j : Fin h, Pγ v * (v j / ((m + 1 : ℕ) : ℝ) - μ j) ^ 2 :=
                MeasureTheory.setIntegral_mono_on
                  (hPγ_int_on.indicator (hpos_m.diff hcone_meas))
                  ((integrable_finsetSum _ fun j _ => hint_var j).const_mul _) hpos_m hpt
          _ = (1 / δ ^ 2) * ∑ j : Fin h, 1 / (((m + 1 : ℕ) : ℝ) * r j ^ 2) := by
                rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ fun j _ => hint_var j]
                simp_rw [hvar_val]
          _ = (∑ j : Fin h, 1 / (δ * r j) ^ 2) / ((m + 1 : ℕ) : ℝ) := by
                rw [Finset.mul_sum, Finset.sum_div]
                refine Finset.sum_congr rfl fun j _ => by ring
      have hsplit : (∫ v in coneSet, Pγ v) + (∫ v in posOrth \ coneSet, Pγ v) = ∫ v in posOrth, Pγ v := by
        have h := MeasureTheory.setIntegral_union disjoint_sdiff_self_right (hpos_m.diff hcone_meas)
          (hPγ_int_on.mono_set hcone_sub) (hPγ_int_on.mono_set Set.sdiff_subset)
        rw [Set.union_sdiff_cancel hcone_sub] at h
        exact h.symm
      have hsub_eq : ∫ v in coneSet, Pγ v = 1 - ∫ v in posOrth \ coneSet, Pγ v := by linarith
      change 1 - (∑ j : Fin h, 1 / (δ * r j) ^ 2) / ((m + 1 : ℕ) : ℝ) ≤ ∫ v in coneSet, Pγ v
      rw [hsub_eq]; linarith
    · intro m
      let r (j : Fin h) : ℝ := 1 + t * x j
      have hr_pos : ∀ j, 0 < r j := fun j => by dsimp [r]; nlinarith [hx_pos j]
      let γ (j : Fin h) (v : ℝ) : ℝ :=
        r j ^ (m + 1) * v ^ m * Real.exp (-r j * v) / (m.factorial : ℝ)
      let Pγ (v : Fin h → ℝ) : ℝ := ∏ j : Fin h, γ j (v j)
      have hPγ_int_on : IntegrableOn Pγ posOrth volume := by
        have hpi : (volume : Measure (Fin h → ℝ)).restrict posOrth =
            Measure.pi fun _ : Fin h => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
          rw [volume_pi, Measure.restrict_pi_pi]
        change Integrable _ _; rw [hpi]
        exact Integrable.fintype_prod fun j => by
          have : γ j = fun v => (r j ^ (m + 1) / (m.factorial : ℝ)) * (v ^ m * Real.exp (-r j * v)) :=
            funext fun v => by dsimp [γ]; ring
          rw [this]; exact (integrableOn_pow_mul_exp_neg_mul_Ioi_nat m (hr_pos j)).const_mul _
      have hPγ_one : ∫ v in posOrth, Pγ v = 1 := by
        have hpi : (volume : Measure (Fin h → ℝ)).restrict posOrth =
            Measure.pi fun _ : Fin h => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
          rw [volume_pi, Measure.restrict_pi_pi]
        rw [hpi, MeasureTheory.integral_fintype_prod_eq_prod]
        refine Finset.prod_eq_one fun j _ => ?_
        have hfn : γ j = fun v => (r j ^ (m + 1) / (m.factorial : ℝ)) * (v ^ m * Real.exp (-r j * v)) :=
          funext fun v => by dsimp [γ]; ring
        rw [hfn, MeasureTheory.integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi_nat m (hr_pos j)]
        field_simp [ne_of_gt (hr_pos j), (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m.factorial : ℝ) ≠ 0)]
      calc ∫ v in coneSet, Pγ v ≤ ∫ v in posOrth, Pγ v :=
            MeasureTheory.setIntegral_mono_set hPγ_int_on
              (by filter_upwards [ae_restrict_mem (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).measurableSet]
                    with v hv
                  exact Finset.prod_nonneg fun j _ => div_nonneg (mul_nonneg (mul_nonneg
                    (pow_nonneg (le_of_lt (hr_pos j)) _) (pow_nonneg (le_of_lt (hv j (Set.mem_univ j))) _))
                    (le_of_lt (Real.exp_pos _))) (Nat.cast_nonneg _))
              hcone_sub.eventuallyLE
        _ = 1 := hPγ_one
  have hlog_prob_lim : Filter.Tendsto (fun m : ℕ =>
      -Real.log (∫ v in {v : Fin h → ℝ | (∀ j, 0 < v j) ∧ ∀ i, 0 ≤ (D.adjMat.transpose⁻¹.mulVec v) i},
        ∏ j : Fin h, (1 + t * x j) ^ (m + 1) * v j ^ m *
          Real.exp (-(1 + t * x j) * v j) / (m.factorial : ℝ)) / ((m + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have hlog1 : Filter.Tendsto (fun m : ℕ =>
        -Real.log (∫ v in {v : Fin h → ℝ | (∀ j, 0 < v j) ∧ ∀ i, 0 ≤ (D.adjMat.transpose⁻¹.mulVec v) i},
          ∏ j : Fin h, (1 + t * x j) ^ (m + 1) * v j ^ m *
            Real.exp (-(1 + t * x j) * v j) / (m.factorial : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa [Real.log_one] using (Real.continuousAt_log one_ne_zero |>.tendsto.comp hprob_lim).neg
    have hinv0 : Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      Filter.Tendsto.comp tendsto_inv_atTop_zero
        (Filter.Tendsto.comp tendsto_natCast_atTop_atTop
          (Filter.tendsto_atTop_mono (fun m => Nat.le_succ m) Filter.tendsto_id))
    simpa [div_eq_mul_inv] using hlog1.mul hinv0
  have hEq : ∀ᶠ m : ℕ in Filter.atTop,
      -Real.log (|D.adjMat.det| * wordCountZm D t m) / ((m + 1 : ℕ) : ℝ) =
      (∑ j : Fin h, Real.log (1 + t * x j)) +
      (-Real.log (∫ v in {v : Fin h → ℝ | (∀ j, 0 < v j) ∧ ∀ i, 0 ≤ (D.adjMat.transpose⁻¹.mulVec v) i},
        ∏ j : Fin h, (1 + t * x j) ^ (m + 1) * v j ^ m *
          Real.exp (-(1 + t * x j) * v j) / (m.factorial : ℝ)) / ((m + 1 : ℕ) : ℝ)) := by
    have hpos_ev : ∀ᶠ m : ℕ in Filter.atTop,
        0 < ∫ v in {v : Fin h → ℝ | (∀ j, 0 < v j) ∧ ∀ i, 0 ≤ (D.adjMat.transpose⁻¹.mulVec v) i},
          ∏ j : Fin h, (1 + t * x j) ^ (m + 1) * v j ^ m *
            Real.exp (-(1 + t * x j) * v j) / (m.factorial : ℝ) :=
      hprob_lim.eventually (Ioi_mem_nhds one_pos)
    filter_upwards [hpos_ev] with m hm_pos
    rw [wordCountZm_cone_prob_identity D hA_unit x hx_pos hAx ht m]
    have hprod_pos : 0 < ∏ j : Fin h, ((1 + t * x j) ^ (m + 1))⁻¹ :=
      Finset.prod_pos fun j _ => inv_pos.mpr (pow_pos (by nlinarith [hx_pos j]) _)
    rw [Real.log_mul (ne_of_gt hprod_pos) (ne_of_gt hm_pos),
      Real.log_prod fun j _ => ne_of_gt (inv_pos.mpr (pow_pos (by nlinarith [hx_pos j]) _))]
    have hlogs : ∑ j : Fin h, Real.log (((1 + t * x j) ^ (m + 1))⁻¹) =
        -((m + 1 : ℕ) : ℝ) * ∑ j : Fin h, Real.log (1 + t * x j) := by
      simp_rw [Real.log_inv, Real.log_pow, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [hlogs]
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]; ring
  exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm hEq) (by simpa using tendsto_const_nhds.add hlog_prob_lim)

end DATG.Capstone
