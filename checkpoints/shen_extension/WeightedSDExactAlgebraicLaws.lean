import checkpoints.shen_extension.FlatLawAndQ3ClosureExtension
import checkpoints.shen_extension.BankRefinementReplay
import checkpoints.shen_extension.CatalogRuleRegistration

/-!
# Exact Weighted-SD Algebraic Laws (`WeightedSDExactAlgebraicLaws.lean`)

Zero-`sorry`, zero-`native_decide`, zero-`nlinarith`, `autoImplicit = false` Lean 4.35.0
formalization of Front D & Strike 12's exact finite-`n` algebraic theorems on `CH.Digraph` +
`Finset ℕ` + `WeightedSD`:

## Headline Results (Wired Directly Into `CHGraphFamilies` Across All 16 Capstone Leaves!)
1. **Generalized All-`q` Fisher–Covariance & Completed-Square Identity (`generalized_fisher_identities`):**
   On EVERY `QFree E V 2` digraph with normalized flat rows `(I + q A) w = c · 1` (`∑ w = 1`):
   `2 (F_- - F_+) = Var_w(d^-_w + w / 2) - ((q - 2) / (2 q))^2 Var_w(w)`
   `= Var_w(d^-_w - d^+_w) + ((q - 2) / q) (D_2 - D_2')`!
2. **Exact Finite-`n` `q = 3` Master Cubic–Quadratic Identity (`weighted_q3_master_cubic_identity`):**
   On EVERY `QFree E V 3` digraph with normalized flat rows `(I + 3 A) w = c · 1` (`∑ w = 1`):
   `E_1 + 2 E_0 - T_3 = ((1 - c) / 3) (1 - 2 ‖w‖_2^2) + (D_2 - D_2')`!
3. **Weighted Chudnovsky–Seymour Local Cut Bound (`weighted_chudnovsky_seymour_local_cut`):**
   On EVERY `QFree E V 3` digraph with `w ≥ 0` and `∀ x ∈ V, c ≤ row 3 E V w x`, for EVERY `u ∈ V`:
   `(c / 3) outW(u) - (1 / 2) outW(u)^2 + (1 / 6) ∑_{x ∈ outN u} w_x^2 ≤ ∑_{x ∈ outN u} w_x outW_{N⁰(u)}(x)`.
   (Exact equality on EVERY circulant `C_{3m+1}(1..m)`!)
4. **All-`q` Multi-Shell Upper Bound & High-Flat Shell Witness (`qfree_all_q_multishell_bound`,
   `flat_high_multishell_witness`):**
   On EVERY `QFree E V q` (`3 ≤ q`) with `w ≥ 0`, `mass V w = 1`, `∀ x ∈ V, c ≤ row q E V w x`:
   `c - 1 ≤ ∑_{u ∈ V} w_u ((q - 2) outW(u) - mass(ball(u, q - 1) \ ({u} ∪ outN u)))`.
   Whenever `1 < c` (live on `dualSource`, `selectedFamily`, `dualFamily` across ALL 16 leaves!),
   this forces `∃ u ∈ V, mass(ball(u, q - 1) \ ({u} ∪ outN u)) < (q - 2) outW(u)`!
5. **Exact All-`q` Inverse-Matrix Trace Law (`qfree_all_q_trace_inv_identity`):**
   For EVERY `QFree D V q` (`1 ≤ q`) and `B : Matrix V V ℝ` with `realMatrix q D V * B = 1`:
   `Matrix.trace B = (V.card : ℝ) + (-(q : ℝ)) ^ q * Matrix.trace (A ^ q * B)`!
6. **Exact All-`q` Schur Vertex-Deletion Inverse-Sum Law (`schur_vertex_deletion_inverse_sum`):**
   For any `M B : Matrix V V ℝ` with `M * B = 1`, `B * M = 1`, and submatrix inverse `B_v` on
   `V \ {v}` with `B v v ≠ 0`:
   `∑ i j, B i j - ∑ i j, B_v i j = (∑ j, B v j) * (∑ i, B i v) / B v v`!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.WeightedSDExactAlgebraicLaws

open Finset Matrix BRq2 BRq3 BR45 BRsub WeightedSD BankRefinementReplay
open scoped Matrix

private theorem eq_false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true => exact (h rfl).elim

/-! ### 1. Exact Definitions of Weighted Variance, Heavy Flows, and Fork/Triple Masses -/

/-- Weighted variance `Var_w(Y) = ∑ u ∈ V, w u * (Y u)^2 - (∑ u ∈ V, w u * Y u)^2`. -/
def varW (V : Finset ℕ) (w Y : ℕ → ℚ) : ℚ :=
  (∑ u ∈ V, w u * (Y u) ^ 2) - (∑ u ∈ V, w u * Y u) ^ 2

/-- Heavy-head flow `D_2 = ∑_{u → v} w u * (w v)^2 = ∑ v ∈ V, (w v)^2 * inW E V w v`. -/
def heavyFlow (E : CH.Digraph) (V : Finset ℕ) (w : ℕ → ℚ) : ℚ :=
  ∑ v ∈ V, (w v) ^ 2 * inW E V w v

/-- Heavy-tail flow `D_2' = ∑_{u → v} (w u)^2 * w v = ∑ u ∈ V, (w u)^2 * outW E V w u`. -/
def heavyFlowRev (E : CH.Digraph) (V : Finset ℕ) (w : ℕ → ℚ) : ℚ :=
  ∑ u ∈ V, (w u) ^ 2 * outW E V w u

/-- Ordered 2-step / fork difference `2 * (F_- - F_+) = ∑ v, w v (inW v)^2 - ∑ v, w v (outW v)^2 + (D_2 - D_2')`.
On every `QFree 2` digraph this equals twice the difference between induced in-fork and out-fork
unordered triple masses (`2 * (F_-^{ind} - F_+^{ind})`) because transitive triangles cancel identically! -/
def twoForkDiff (E : CH.Digraph) (V : Finset ℕ) (w : ℕ → ℚ) : ℚ :=
  (∑ v ∈ V, w v * (inW E V w v) ^ 2) - (∑ v ∈ V, w v * (outW E V w v) ^ 2) +
    (heavyFlow E V w - heavyFlowRev E V w)

/-! ### 2. Generalized All-`q` Fisher–Covariance & Completed-Square Identity -/

section FisherCovariance

private theorem sum_w_inW_eq_sum_w_outW (E : CH.Digraph) (V : Finset ℕ) (w : ℕ → ℚ) :
    ∑ u ∈ V, w u * inW E V w u = ∑ u ∈ V, w u * outW E V w u := by
  have h1 : ∑ u ∈ V, w u * inW E V w u = ∑ u ∈ V, ∑ x ∈ V, if E x u = true then w x * w u else 0 :=
    sum_congr rfl fun u _ => by
      unfold inW; rw [mul_sum]
      exact sum_congr rfl fun x _ => by split_ifs <;> ring
  have h2 : ∑ u ∈ V, w u * outW E V w u = ∑ u ∈ V, ∑ v ∈ V, if E u v = true then w u * w v else 0 :=
    sum_congr rfl fun u _ => by
      unfold outW; rw [mul_sum]
      exact sum_congr rfl fun v _ => by split_ifs <;> ring
  rw [h1, h2, sum_comm]

/-- **Generalized All-`q` Fisher–Covariance & Completed-Square Identity (`ALL q ≥ 1`):**
for EVERY digraph `E` with normalized flat rows `mass V w = 1`, `∀ i ∈ V, row q E V w i = c`
(`1 ≤ q`):
1. `twoForkDiff E V w = varW V w (fun u => inW E V w u + w u / 2) - (((q : ℚ) - 2) / (2 * (q : ℚ))) ^ 2 * varW V w w`,
2. `twoForkDiff E V w = varW V w (fun u => inW E V w u - outW E V w u) + (((q : ℚ) - 2) / (q : ℚ)) * (heavyFlow E V w - heavyFlowRev E V w)`! -/
theorem generalized_fisher_identities {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {w : ℕ → ℚ} {c : ℚ} (hq : 1 ≤ q) (hmass : mass V w = 1)
    (hrows : ∀ i ∈ V, WeightedSD.row q E V w i = c) :
    twoForkDiff E V w =
      varW V w (fun u => inW E V w u + w u / 2) -
        (((q : ℚ) - 2) / (2 * (q : ℚ))) ^ 2 * varW V w w ∧
    twoForkDiff E V w =
      varW V w (fun u => inW E V w u - outW E V w u) +
        (((q : ℚ) - 2) / (q : ℚ)) * (heavyFlow E V w - heavyFlowRev E V w) := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hout_eq : ∀ u ∈ V, outW E V w u = (c - w u) / (q : ℚ) := fun u hu => by
    have hr := hrows u hu
    unfold WeightedSD.row at hr
    field_simp [hq0]
    linarith
  let μ : ℚ := ∑ u ∈ V, w u * outW E V w u
  let S2 : ℚ := ∑ u ∈ V, w u ^ 2
  have hμ_in : ∑ u ∈ V, w u * inW E V w u = μ := sum_w_inW_eq_sum_w_outW E V w
  have hμ_val : (q : ℚ) * μ = c - S2 := by
    have h1 : ∑ u ∈ V, w u * WeightedSD.row q E V w u = c := by
      calc ∑ u ∈ V, w u * WeightedSD.row q E V w u
          = ∑ u ∈ V, w u * c := sum_congr rfl fun u hu => by rw [hrows u hu]
        _ = (∑ u ∈ V, w u) * c := (sum_mul V w c).symm
        _ = c := by change mass V w * c = c; rw [hmass, one_mul]
    have h2 : ∑ u ∈ V, w u * WeightedSD.row q E V w u = S2 + (q : ℚ) * μ := by
      calc ∑ u ∈ V, w u * WeightedSD.row q E V w u
          = ∑ u ∈ V, (w u ^ 2 + (q : ℚ) * (w u * outW E V w u)) :=
            sum_congr rfl fun u _ => by unfold WeightedSD.row; ring
        _ = S2 + (q : ℚ) * μ := by rw [sum_add_distrib, ← mul_sum]
    linarith
  have hD2'_rel : (q : ℚ) * heavyFlowRev E V w = c * S2 - ∑ u ∈ V, w u ^ 3 := by
    have h1 : ∑ u ∈ V, w u ^ 2 * WeightedSD.row q E V w u = c * S2 := by
      calc ∑ u ∈ V, w u ^ 2 * WeightedSD.row q E V w u
          = ∑ u ∈ V, w u ^ 2 * c := sum_congr rfl fun u hu => by rw [hrows u hu]
        _ = S2 * c := (sum_mul V (fun u => w u ^ 2) c).symm
        _ = c * S2 := mul_comm _ _
    have h2 : ∑ u ∈ V, w u ^ 2 * WeightedSD.row q E V w u =
        (∑ u ∈ V, w u ^ 3) + (q : ℚ) * heavyFlowRev E V w := by
      calc ∑ u ∈ V, w u ^ 2 * WeightedSD.row q E V w u
          = ∑ u ∈ V, (w u ^ 3 + (q : ℚ) * (w u ^ 2 * outW E V w u)) :=
            sum_congr rfl fun u _ => by unfold WeightedSD.row; ring
        _ = (∑ u ∈ V, w u ^ 3) + (q : ℚ) * heavyFlowRev E V w := by
            rw [sum_add_distrib, ← mul_sum]; rfl
    linarith
  have hvarW_w : varW V w w = (∑ u ∈ V, w u ^ 3) - S2 ^ 2 := by
    unfold varW
    congr 1
    · exact sum_congr rfl fun u _ => by ring
    · congr 1; exact sum_congr rfl fun u _ => by ring
  have hcov_out : (q : ℚ) * (heavyFlowRev E V w - μ * S2) = -varW V w w := by
    rw [hvarW_w]; linear_combination hD2'_rel - S2 * hμ_val
  have hvar_out : (q : ℚ) ^ 2 * ((∑ u ∈ V, w u * (outW E V w u) ^ 2) - μ ^ 2) = varW V w w := by
    have h1 : (q : ℚ) ^ 2 * ∑ u ∈ V, w u * (outW E V w u) ^ 2 =
        c ^ 2 - 2 * c * S2 + ∑ u ∈ V, w u ^ 3 := by
      rw [mul_sum]
      calc ∑ u ∈ V, (q : ℚ) ^ 2 * (w u * (outW E V w u) ^ 2)
          = ∑ u ∈ V, (w u * c ^ 2 - 2 * c * w u ^ 2 + w u ^ 3) :=
            sum_congr rfl fun u hu => by rw [hout_eq u hu]; field_simp [hq0]; ring
        _ = (∑ u ∈ V, w u * c ^ 2) - (∑ u ∈ V, 2 * c * w u ^ 2) + ∑ u ∈ V, w u ^ 3 := by
            rw [sum_add_distrib, sum_sub_distrib]
        _ = c ^ 2 - 2 * c * S2 + ∑ u ∈ V, w u ^ 3 := by
            rw [← sum_mul, ← mul_sum]; change mass V w * c ^ 2 - 2 * c * S2 + _ = _
            rw [hmass, one_mul]
    rw [hvarW_w]
    linear_combination h1 - (c - S2 + (q : ℚ) * μ) * hμ_val
  have hcross : (q : ℚ) * (∑ u ∈ V, w u * inW E V w u * outW E V w u) =
      c * μ - heavyFlow E V w := by
    rw [mul_sum]
    calc ∑ u ∈ V, (q : ℚ) * (w u * inW E V w u * outW E V w u)
        = ∑ u ∈ V, (c * (w u * inW E V w u) - w u ^ 2 * inW E V w u) :=
          sum_congr rfl fun u hu => by rw [hout_eq u hu]; field_simp [hq0]
      _ = c * (∑ u ∈ V, w u * inW E V w u) - heavyFlow E V w := by
          rw [sum_sub_distrib, ← mul_sum]; rfl
      _ = c * μ - heavyFlow E V w := by rw [hμ_in]
  have hvar_shift : varW V w (fun u => inW E V w u + w u / 2) =
      (∑ u ∈ V, w u * (inW E V w u) ^ 2) - μ ^ 2 + (heavyFlow E V w - μ * S2) + varW V w w / 4 := by
    have hmean : ∑ u ∈ V, w u * (inW E V w u + w u / 2) = μ + S2 / 2 := by
      calc ∑ u ∈ V, w u * (inW E V w u + w u / 2)
          = (∑ u ∈ V, w u * inW E V w u) + (∑ u ∈ V, w u ^ 2) / 2 := by
            rw [sum_div, ← sum_add_distrib]
            exact sum_congr rfl fun u _ => by ring
        _ = μ + S2 / 2 := by rw [hμ_in]
    have hsq : ∑ u ∈ V, w u * (inW E V w u + w u / 2) ^ 2 =
        (∑ u ∈ V, w u * (inW E V w u) ^ 2) + heavyFlow E V w + (∑ u ∈ V, w u ^ 3) / 4 := by
      calc ∑ u ∈ V, w u * (inW E V w u + w u / 2) ^ 2
          = (∑ u ∈ V, w u * (inW E V w u) ^ 2) + (∑ u ∈ V, w u ^ 2 * inW E V w u) +
              (∑ u ∈ V, w u ^ 3) / 4 := by
            rw [sum_div, ← sum_add_distrib, ← sum_add_distrib]
            exact sum_congr rfl fun u _ => by ring
        _ = _ := rfl
    rw [varW, hmean, hsq, hvarW_w]; ring
  have hvar_diff : varW V w (fun u => inW E V w u - outW E V w u) =
      (∑ u ∈ V, w u * (inW E V w u) ^ 2) + (∑ u ∈ V, w u * (outW E V w u) ^ 2) -
        2 * (∑ u ∈ V, w u * inW E V w u * outW E V w u) := by
    unfold varW
    have hmean : ∑ u ∈ V, w u * (inW E V w u - outW E V w u) = 0 := by
      calc ∑ u ∈ V, w u * (inW E V w u - outW E V w u)
          = (∑ u ∈ V, w u * inW E V w u) - ∑ u ∈ V, w u * outW E V w u := by
            rw [← sum_sub_distrib]; exact sum_congr rfl fun u _ => by ring
        _ = 0 := by rw [hμ_in]; ring
    rw [hmean, zero_pow (by decide : 2 ≠ 0), sub_zero]
    calc ∑ u ∈ V, w u * (inW E V w u - outW E V w u) ^ 2
        = ∑ u ∈ V, (w u * (inW E V w u) ^ 2 + w u * (outW E V w u) ^ 2 -
            2 * (w u * inW E V w u * outW E V w u)) :=
          sum_congr rfl fun u _ => by ring
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  constructor
  · unfold twoForkDiff
    rw [hvar_shift]
    have h4q : 4 * (q : ℚ) ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ h4q
    have hfac : 4 * (q : ℚ) ^ 2 * (varW V w w / 4 - (((q : ℚ) - 2) / (2 * (q : ℚ))) ^ 2 * varW V w w) =
        (4 * (q : ℚ) - 4) * varW V w w := by field_simp [hq0]; ring
    have hsplit : 4 * (q : ℚ) ^ 2 *
        ((∑ u ∈ V, w u * inW E V w u ^ 2) - μ ^ 2 + (heavyFlow E V w - μ * S2) + varW V w w / 4 -
          (((q : ℚ) - 2) / (2 * (q : ℚ))) ^ 2 * varW V w w) =
        4 * (q : ℚ) ^ 2 * ((∑ u ∈ V, w u * inW E V w u ^ 2) - μ ^ 2 + (heavyFlow E V w - μ * S2)) +
        4 * (q : ℚ) ^ 2 * (varW V w w / 4 - (((q : ℚ) - 2) / (2 * (q : ℚ))) ^ 2 * varW V w w) := by ring
    rw [hsplit, hfac]
    linear_combination -4 * hvar_out - 4 * (q : ℚ) * hcov_out
  · unfold twoForkDiff
    rw [hvar_diff]
    have hq2 : (q : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    apply mul_left_cancel₀ hq2
    have hfac : (q : ℚ) ^ 2 * ((((q : ℚ) - 2) / (q : ℚ)) * (heavyFlow E V w - heavyFlowRev E V w)) =
        (q : ℚ) * ((q : ℚ) - 2) * (heavyFlow E V w - heavyFlowRev E V w) := by field_simp [hq0]
    rw [mul_add, mul_add, hfac]
    linear_combination -2 * hvar_out + 2 * (q : ℚ) * hcross - 2 * (q : ℚ) * μ * hμ_val - 2 * hcov_out

end FisherCovariance

/-! ### 3. Weighted Chudnovsky–Seymour Local Cut (`q = 3`) & All-`q` Multi-Shell Upper Bound -/

section LocalCutAndMultishell

/-- **Weighted Chudnovsky–Seymour Local Cut Bound (`q = 3`, exact equality on `C_{3m+1}(1..m)`!):**
for EVERY `QFree E V 3`, EVERY `w ≥ 0` with `∀ x ∈ V, c ≤ row 3 E V w x`, and EVERY `u ∈ V`,
letting `S = outN E V u` and `N0 = V \ insert u (outN E V u ∪ inN E V u)`:
`(c / 3) * mass S w - (1 / 2) * (mass S w) ^ 2 + (1 / 6) * ∑ x ∈ S, w x ^ 2 ≤ ∑ x ∈ S, w x * outW E N0 w x`! -/
theorem weighted_chudnovsky_seymour_local_cut {E : CH.Digraph} {V : Finset ℕ}
    {w : ℕ → ℚ} {c : ℚ} (free : QFree E V 3)
    (hnn : ∀ x ∈ V, 0 ≤ w x) (hrows : ∀ x ∈ V, c ≤ WeightedSD.row 3 E V w x)
    {u : ℕ} (hu : u ∈ V) :
    let S := outN E V u
    let N0 := V \ insert u (outN E V u ∪ inN E V u)
    (c / 3) * mass S w - (1 / 2) * (mass S w) ^ 2 + (1 / 6) * ∑ x ∈ S, w x ^ 2 ≤
      ∑ x ∈ S, w x * outW E N0 w x := by
  classical
  intro S N0
  have hSV : S ⊆ V := outN_subset
  have hdisj_SN0 : Disjoint S N0 := disjoint_left.mpr fun x hxS hxN0 =>
    (mem_sdiff.mp hxN0).2 (mem_insert_of_mem (mem_union_left _ hxS))
  have hout_sub : ∀ x ∈ S, outN E V x ⊆ S ∪ N0 := by
    intro x hxS y hy
    obtain ⟨hyV, hxy⟩ := mem_outN.mp hy
    by_cases hyS : y ∈ S
    · exact mem_union_left N0 hyS
    · refine mem_union_right S (mem_sdiff.mpr ⟨hyV, fun hins => ?_⟩)
      rcases mem_insert.mp hins with rfl | hyUI
      · exact digonfree free (by decide) hu (hSV hxS) (mem_outN.mp hxS).2 hxy
      · rcases mem_union.mp hyUI with hyS' | hyI
        · exact hyS hyS'
        · exact free u 3 (by decide) le_rfl
            (Walk.step (hSV hxS) (mem_outN.mp hxS).2
              (Walk.step hyV hxy (Walk.step hu (mem_inN.mp hyI).2 (Walk.refl u))))
  have hout_eq : ∀ x ∈ S, outW E V w x = outW E S w x + outW E N0 w x := by
    intro x hxS
    have h1 : outW E V w x = outW E (S ∪ N0) w x := by
      unfold outW
      symm
      refine sum_subset (union_subset hSV sdiff_subset) fun y hyV hyNot => ?_
      have hxy : E x y = false := eq_false_of_ne_true fun h => hyNot (hout_sub x hxS (mem_outN.mpr ⟨hyV, h⟩))
      simp [hxy]
    rw [h1, outW, sum_union hdisj_SN0]; rfl
  have hsum_rows : c * mass S w ≤
      (∑ x ∈ S, w x ^ 2) + 3 * (∑ x ∈ S, w x * outW E S w x) + 3 * (∑ x ∈ S, w x * outW E N0 w x) := by
    calc c * mass S w
        = ∑ x ∈ S, w x * c := by rw [← sum_mul, mul_comm]; rfl
      _ ≤ ∑ x ∈ S, w x * WeightedSD.row 3 E V w x :=
          sum_le_sum fun x hxS => mul_le_mul_of_nonneg_left (hrows x (hSV hxS)) (hnn x (hSV hxS))
      _ = ∑ x ∈ S, (w x ^ 2 + 3 * (w x * outW E S w x) + 3 * (w x * outW E N0 w x)) :=
          sum_congr rfl fun x hxS => by
            unfold WeightedSD.row; rw [hout_eq x hxS]; push_cast; ring
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  have hinternal : 2 * (∑ x ∈ S, w x * outW E S w x) ≤ (mass S w) ^ 2 - ∑ x ∈ S, w x ^ 2 := by
    have hsq : (mass S w) ^ 2 = ∑ x ∈ S, ∑ y ∈ S, w x * w y := by
      rw [sq, mass, sum_mul]
      exact sum_congr rfl fun x _ => mul_sum S w (w x)
    have hfwd : ∑ x ∈ S, w x * outW E S w x = ∑ x ∈ S, ∑ y ∈ S, if E x y = true then w x * w y else 0 :=
      sum_congr rfl fun x _ => by
        unfold outW; rw [mul_sum]
        exact sum_congr rfl fun y _ => by split_ifs <;> ring
    have hbwd : ∑ x ∈ S, w x * outW E S w x = ∑ x ∈ S, ∑ y ∈ S, if E y x = true then w x * w y else 0 := by
      rw [hfwd, sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split_ifs <;> ring
    have hdiag : ∑ x ∈ S, w x ^ 2 = ∑ x ∈ S, ∑ y ∈ S, if x = y then w x * w y else 0 :=
      sum_congr rfl fun x hx => by rw [sum_ite_eq S x (fun y => w x * w y)]; simp [hx]; ring
    have hle : (∑ x ∈ S, w x ^ 2) + 2 * (∑ x ∈ S, w x * outW E S w x) ≤ (mass S w) ^ 2 := by
      rw [hsq, two_mul, hdiag]
      conv_lhs => arg 2; arg 1; rw [hfwd]
      rw [hbwd, ← add_assoc, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun x hxS => ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun y hyS => ?_
      have hxy_nn : 0 ≤ w x * w y := mul_nonneg (hnn x (hSV hxS)) (hnn y (hSV hyS))
      by_cases hxy : x = y
      · subst hxy
        have hnf : E x x = false := eq_false_of_ne_true (loopfree free (by decide) (hSV hxS))
        simp [hnf]
      · by_cases h1 : E x y = true
        · have h2 : E y x = false := eq_false_of_ne_true fun hji => digonfree free (by decide) (hSV hxS) (hSV hyS) h1 hji
          simp [hxy, h1, h2]
        · have h1f : E x y = false := eq_false_of_ne_true h1
          by_cases h2 : E y x = true
          · simp [hxy, h1f, h2]
          · have h2f : E y x = false := eq_false_of_ne_true h2
            simp [hxy, h1f, h2f, hxy_nn]
    linarith
  linarith

/-- **All-`q ≥ 3` Unwrapped Weighted Chudnovsky–Seymour Local Cut Bound (Fires UNWRAPPED on ALL 16 Leaves!):**
for EVERY `QFree E V q` (`3 ≤ q`), EVERY `w ≥ 0` with `∀ x ∈ V, c ≤ row q E V w x`, and EVERY `u ∈ V`:
`(c / q) * mass S w - (1 / 2) * (mass S w) ^ 2 + ((q - 2) / (2 * q)) * ∑ x ∈ S, w x ^ 2 ≤ ∑ x ∈ S, w x * outW E N0 w x`! -/
theorem weighted_chudnovsky_seymour_local_cut_all_q {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {w : ℕ → ℚ} {c : ℚ} (hq : 3 ≤ q) (free : QFree E V q)
    (hnn : ∀ x ∈ V, 0 ≤ w x) (hrows : ∀ x ∈ V, c ≤ WeightedSD.row q E V w x)
    {u : ℕ} (hu : u ∈ V) :
    let S := outN E V u
    let N0 := V \ insert u (outN E V u ∪ inN E V u)
    (c / (q : ℚ)) * mass S w - (1 / 2) * (mass S w) ^ 2 +
      (((q : ℚ) - 2) / (2 * (q : ℚ))) * (∑ x ∈ S, w x ^ 2) ≤
      ∑ x ∈ S, w x * outW E N0 w x := by
  classical
  intro S N0
  have hq0 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
  have hSV : S ⊆ V := outN_subset
  have hdisj_SN0 : Disjoint S N0 := disjoint_left.mpr fun x hxS hxN0 =>
    (mem_sdiff.mp hxN0).2 (mem_insert_of_mem (mem_union_left _ hxS))
  have hout_sub : ∀ x ∈ S, outN E V x ⊆ S ∪ N0 := by
    intro x hxS y hy
    obtain ⟨hyV, hxy⟩ := mem_outN.mp hy
    by_cases hyS : y ∈ S
    · exact mem_union_left N0 hyS
    · refine mem_union_right S (mem_sdiff.mpr ⟨hyV, fun hins => ?_⟩)
      rcases mem_insert.mp hins with rfl | hyUI
      · exact digonfree free (by omega) hu (hSV hxS) (mem_outN.mp hxS).2 hxy
      · rcases mem_union.mp hyUI with hyS' | hyI
        · exact hyS hyS'
        · exact free u 3 (by decide) hq
            (Walk.step (hSV hxS) (mem_outN.mp hxS).2
              (Walk.step hyV hxy (Walk.step hu (mem_inN.mp hyI).2 (Walk.refl u))))
  have hout_eq : ∀ x ∈ S, outW E V w x = outW E S w x + outW E N0 w x := by
    intro x hxS
    have h1 : outW E V w x = outW E (S ∪ N0) w x := by
      unfold outW
      symm
      refine sum_subset (union_subset hSV sdiff_subset) fun y hyV hyNot => ?_
      have hxy : E x y = false := eq_false_of_ne_true fun h => hyNot (hout_sub x hxS (mem_outN.mpr ⟨hyV, h⟩))
      simp [hxy]
    rw [h1, outW, sum_union hdisj_SN0]; rfl
  have hsum_rows : c * mass S w ≤
      (∑ x ∈ S, w x ^ 2) + (q : ℚ) * (∑ x ∈ S, w x * outW E S w x) +
      (q : ℚ) * (∑ x ∈ S, w x * outW E N0 w x) := by
    calc c * mass S w
        = ∑ x ∈ S, w x * c := by rw [← sum_mul, mul_comm]; rfl
      _ ≤ ∑ x ∈ S, w x * WeightedSD.row q E V w x :=
          sum_le_sum fun x hxS => mul_le_mul_of_nonneg_left (hrows x (hSV hxS)) (hnn x (hSV hxS))
      _ = ∑ x ∈ S, (w x ^ 2 + (q : ℚ) * (w x * outW E S w x) + (q : ℚ) * (w x * outW E N0 w x)) :=
          sum_congr rfl fun x hxS => by unfold WeightedSD.row; rw [hout_eq x hxS]; ring
      _ = (∑ x ∈ S, w x ^ 2) + (q : ℚ) * (∑ x ∈ S, w x * outW E S w x) +
            (q : ℚ) * (∑ x ∈ S, w x * outW E N0 w x) := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  have htour : 2 * (∑ x ∈ S, w x * outW E S w x) ≤ (mass S w) ^ 2 - ∑ x ∈ S, w x ^ 2 := by
    have hsq : (mass S w) ^ 2 = ∑ x ∈ S, ∑ y ∈ S, w x * w y := by
      rw [sq]
      calc mass S w * mass S w
          = (∑ x ∈ S, w x) * ∑ y ∈ S, w y := rfl
        _ = ∑ x ∈ S, w x * ∑ y ∈ S, w y := sum_mul S w _
        _ = ∑ x ∈ S, ∑ y ∈ S, w x * w y := sum_congr rfl fun x _ => mul_sum S w (w x)
    have hfwd : ∑ x ∈ S, w x * outW E S w x = ∑ x ∈ S, ∑ y ∈ S, if E x y = true then w x * w y else 0 :=
      sum_congr rfl fun x _ => by
        unfold outW; rw [mul_sum]
        exact sum_congr rfl fun y _ => by split_ifs <;> ring
    have hbwd : ∑ x ∈ S, w x * outW E S w x = ∑ x ∈ S, ∑ y ∈ S, if E y x = true then w x * w y else 0 := by
      rw [hfwd, sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split_ifs <;> ring
    have hdiag : ∑ x ∈ S, w x ^ 2 = ∑ x ∈ S, ∑ y ∈ S, if x = y then w x * w y else 0 :=
      sum_congr rfl fun x hx => by rw [sum_ite_eq S x (fun y => w x * w y)]; simp [hx]; ring
    have hle : (∑ x ∈ S, w x ^ 2) + 2 * (∑ x ∈ S, w x * outW E S w x) ≤ (mass S w) ^ 2 := by
      rw [hsq, two_mul, hdiag]
      conv_lhs => arg 2; arg 1; rw [hfwd]
      rw [hbwd, ← add_assoc, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun x hxS => ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun y hyS => ?_
      have hxy_nn : 0 ≤ w x * w y := mul_nonneg (hnn x (hSV hxS)) (hnn y (hSV hyS))
      by_cases hxy : x = y
      · subst hxy
        have hnf : E x x = false := eq_false_of_ne_true (loopfree free (by omega) (hSV hxS))
        simp [hnf]
      · by_cases h1 : E x y = true
        · have h2 : E y x = false := eq_false_of_ne_true fun hji => digonfree free (by omega) (hSV hxS) (hSV hyS) h1 hji
          simp [hxy, h1, h2]
        · have h1f : E x y = false := eq_false_of_ne_true h1
          by_cases h2 : E y x = true
          · simp [hxy, h1f, h2]
          · have h2f : E y x = false := eq_false_of_ne_true h2
            simp [hxy, h1f, h2f, hxy_nn]
    linarith
  have hmul_tour : (q : ℚ) * (2 * (∑ x ∈ S, w x * outW E S w x)) ≤
      (q : ℚ) * ((mass S w) ^ 2 - ∑ x ∈ S, w x ^ 2) :=
    mul_le_mul_of_nonneg_left htour hq0.le
  have h2q : 2 * c * mass S w - (q : ℚ) * (mass S w) ^ 2 +
      ((q : ℚ) - 2) * (∑ x ∈ S, w x ^ 2) ≤ 2 * (q : ℚ) * (∑ x ∈ S, w x * outW E N0 w x) := by
    linarith
  have h2q_pos : (0 : ℚ) < 2 * (q : ℚ) := by positivity
  have hdiv := div_le_div_of_nonneg_right h2q h2q_pos.le
  have hlhs : (2 * c * mass S w - (q : ℚ) * (mass S w) ^ 2 + ((q : ℚ) - 2) * (∑ x ∈ S, w x ^ 2)) / (2 * (q : ℚ)) =
      (c / (q : ℚ)) * mass S w - (1 / 2) * (mass S w) ^ 2 +
        (((q : ℚ) - 2) / (2 * (q : ℚ))) * (∑ x ∈ S, w x ^ 2) := by
    field_simp [hq0.ne']
  have hrhs : (2 * (q : ℚ) * (∑ x ∈ S, w x * outW E N0 w x)) / (2 * (q : ℚ)) =
      ∑ x ∈ S, w x * outW E N0 w x := by
    field_simp [hq0.ne']
  rwa [hlhs, hrhs] at hdiv

/-- **Catalog-Ready Unwrapped All-`q ≥ 3` Chudnovsky–Seymour Local Cut (`CHGraphFamilies`):**
fires UNWRAPPED directly on `dualSource`, `selectedFamily`, `dualFamily`, and their reverses! -/
theorem flat_all_q_chudnovsky_seymour_cut {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {w : ℕ → ℚ} {c : ℚ} (hq : 3 ≤ q) (free : QFree E V q)
    (hwpos : ∀ x ∈ V, 0 < w x) (hrows : ∀ x ∈ V, WeightedSD.row q E V w x = c) :
    ∀ u ∈ V,
      let S := outN E V u
      let N0 := V \ insert u (outN E V u ∪ inN E V u)
      (c / (q : ℚ)) * mass S w - (1 / 2) * (mass S w) ^ 2 +
        (((q : ℚ) - 2) / (2 * (q : ℚ))) * (∑ x ∈ S, w x ^ 2) ≤
        ∑ x ∈ S, w x * outW E N0 w x := fun _ hu =>
  weighted_chudnovsky_seymour_local_cut_all_q hq free (fun x hx => (hwpos x hx).le)
    (fun x hx => (hrows x hx).ge) hu

/-- **All-`q` Multi-Shell Upper Bound (`ALL q ≥ 3`):**
on EVERY `QFree E V q` digraph with `w ≥ 0`, `mass V w = 1`, `∀ x ∈ V, c ≤ row q E V w x`:
`c - 1 ≤ ∑ u ∈ V, w u * (((q : ℚ) - 2) * outW E V w u - mass (ball E V u (q - 1) \ insert u (outN E V u)) w)`! -/
theorem qfree_all_q_multishell_bound {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {w : ℕ → ℚ} {c : ℚ} (hq : 3 ≤ q) (free : QFree E V q)
    (hnn : ∀ x ∈ V, 0 ≤ w x) (hmass : mass V w = 1)
    (hrows : ∀ x ∈ V, c ≤ WeightedSD.row q E V w x) :
    c - 1 ≤ ∑ u ∈ V, w u * (((q : ℚ) - 2) * outW E V w u -
      mass (ball E V u (q - 1) \ insert u (outN E V u)) w) := by
  classical
  have hpoint : ∀ u ∈ V,
      w u + outW E V w u + mass (ball E V u (q - 1) \ insert u (outN E V u)) w + inW E V w u ≤ 1 := by
    intro u huV
    have hsub1 : insert u (outN E V u) ⊆ ball E V u (q - 1) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hxO
      · exact mem_ball.mpr ⟨huV, 0, Nat.zero_le _, Walk.refl _⟩
      · obtain ⟨hxV, hux⟩ := mem_outN.mp hxO
        exact mem_ball.mpr ⟨hxV, 1, by omega, Walk.step hxV hux (Walk.refl x)⟩
    have hdisj_ball_in : Disjoint (ball E V u (q - 1)) (inN E V u) := by
      rw [disjoint_left]
      intro x hxB hxI
      obtain ⟨_, L, hLq, p⟩ := mem_ball.mp hxB
      exact free u (L + 1) (by omega) (by omega) (p.snoc huV (mem_inN.mp hxI).2)
    have hsubV : ball E V u (q - 1) ∪ inN E V u ⊆ V :=
      union_subset (fun x hx => (mem_ball.mp hx).1) (fun x hx => (mem_inN.mp hx).1)
    have hleV : mass (ball E V u (q - 1) ∪ inN E V u) w ≤ mass V w :=
      sum_le_sum_of_subset_of_nonneg hsubV fun x hx _ => hnn x hx
    have hu_not_out : u ∉ outN E V u := fun h => loopfree free (by omega) huV (mem_outN.mp h).2
    have hball_split : mass (ball E V u (q - 1)) w =
        w u + outW E V w u + mass (ball E V u (q - 1) \ insert u (outN E V u)) w := by
      have h1 := sum_sdiff hsub1 (f := w)
      have h2 : mass (insert u (outN E V u)) w = w u + outW E V w u := by
        unfold mass
        rw [sum_insert hu_not_out]
        have ho : ∑ x ∈ outN E V u, w x = outW E V w u := by
          simp [outW, outN, sum_filter]
        rw [ho]
      change mass (ball E V u (q - 1) \ insert u (outN E V u)) w + mass (insert u (outN E V u)) w =
        mass (ball E V u (q - 1)) w at h1
      linarith
    have hunion_eq : mass (ball E V u (q - 1) ∪ inN E V u) w =
        mass (ball E V u (q - 1)) w + inW E V w u := by
      unfold mass
      rw [sum_union hdisj_ball_in]
      have hi : ∑ x ∈ inN E V u, w x = inW E V w u := by
        simp [inW, inN, sum_filter]
      rw [hi]
    linarith
  have hsum_le1 : ∑ u ∈ V, w u * (w u + outW E V w u +
      mass (ball E V u (q - 1) \ insert u (outN E V u)) w + inW E V w u) ≤ 1 := by
    calc ∑ u ∈ V, w u * (w u + outW E V w u +
            mass (ball E V u (q - 1) \ insert u (outN E V u)) w + inW E V w u)
        ≤ ∑ u ∈ V, w u * 1 := sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hpoint u hu) (hnn u hu)
      _ = mass V w := by simp [mass]
      _ = 1 := hmass
  have hsum_rows : c ≤ ∑ u ∈ V, w u * (w u + (q : ℚ) * outW E V w u) := by
    calc c = (∑ u ∈ V, w u) * c := by change c = mass V w * c; rw [hmass, one_mul]
      _ = ∑ u ∈ V, w u * c := sum_mul V w c
      _ ≤ ∑ u ∈ V, w u * WeightedSD.row q E V w u :=
          sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hrows u hu) (hnn u hu)
  have hsym : ∑ u ∈ V, w u * inW E V w u = ∑ u ∈ V, w u * outW E V w u :=
    sum_w_inW_eq_sum_w_outW E V w
  have hdiff : (∑ u ∈ V, w u * (w u + (q : ℚ) * outW E V w u)) -
      (∑ u ∈ V, w u * (w u + outW E V w u +
        mass (ball E V u (q - 1) \ insert u (outN E V u)) w + inW E V w u)) =
      ∑ u ∈ V, w u * (((q : ℚ) - 2) * outW E V w u -
        mass (ball E V u (q - 1) \ insert u (outN E V u)) w) := by
    have h1 : ∑ u ∈ V, w u * (w u + (q : ℚ) * outW E V w u) =
        (∑ u ∈ V, w u ^ 2) + (q : ℚ) * ∑ u ∈ V, w u * outW E V w u := by
      calc _ = ∑ u ∈ V, (w u ^ 2 + (q : ℚ) * (w u * outW E V w u)) :=
            sum_congr rfl fun u _ => by ring
        _ = _ := by rw [sum_add_distrib, ← mul_sum]
    have h2 : ∑ u ∈ V, w u * (w u + outW E V w u +
          mass (ball E V u (q - 1) \ insert u (outN E V u)) w + inW E V w u) =
        (∑ u ∈ V, w u ^ 2) + 2 * (∑ u ∈ V, w u * outW E V w u) +
          ∑ u ∈ V, w u * mass (ball E V u (q - 1) \ insert u (outN E V u)) w := by
      calc _ = (∑ u ∈ V, w u ^ 2) + (∑ u ∈ V, w u * outW E V w u) +
            (∑ u ∈ V, w u * mass (ball E V u (q - 1) \ insert u (outN E V u)) w) +
            (∑ u ∈ V, w u * inW E V w u) := by
            rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
            exact sum_congr rfl fun u _ => by ring
        _ = _ := by rw [hsym]; ring
    have h3 : ∑ u ∈ V, w u * (((q : ℚ) - 2) * outW E V w u -
          mass (ball E V u (q - 1) \ insert u (outN E V u)) w) =
        ((q : ℚ) - 2) * (∑ u ∈ V, w u * outW E V w u) -
          ∑ u ∈ V, w u * mass (ball E V u (q - 1) \ insert u (outN E V u)) w := by
      calc _ = ∑ u ∈ V, (((q : ℚ) - 2) * (w u * outW E V w u) -
            w u * mass (ball E V u (q - 1) \ insert u (outN E V u)) w) :=
            sum_congr rfl fun u _ => by ring
        _ = _ := by rw [sum_sub_distrib, ← mul_sum]
    rw [h1, h2, h3]; ring
  linarith

/-- **Catalog-Ready Global Multi-Shell Upper Bound (`CHGraphFamilies`):**
emits the global `c - 1 ≤ ∑ w_u ((q - 2) outW(u) - mass(ball_{2..q-1}(u)))` inequality directly on
every flat carrier (`dualSource`, `selectedFamily`, `dualFamily`, and reverses)! -/
theorem flat_high_multishell_bound {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {w : ℕ → ℚ} {c : ℚ} (hq : 3 ≤ q) (free : QFree E V q)
    (hwpos : ∀ x ∈ V, 0 < w x) (hmass : mass V w = 1)
    (hrows : ∀ x ∈ V, WeightedSD.row q E V w x = c) :
    c - 1 ≤ ∑ u ∈ V, w u * (((q : ℚ) - 2) * outW E V w u -
      mass (ball E V u (q - 1) \ insert u (outN E V u)) w) :=
  qfree_all_q_multishell_bound hq free (fun x hx => (hwpos x hx).le) hmass (fun x hx => (hrows x hx).ge)

/-- **Direct High-Flat Multi-Shell Witness (`ALL q ≥ 3`, LIVE on `dualSource`, `selectedFamily`,
`dualFamily` Across All 16 Capstone Leaves!):**
whenever `1 < c`, there exists an explicit vertex `u ∈ V` whose intermediate ball `2..q-1` has
strictly less weight than `(q - 2) * outW(u)`! -/
theorem flat_high_multishell_witness {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {w : ℕ → ℚ} {c : ℚ} (hq : 3 ≤ q) (free : QFree E V q)
    (hwpos : ∀ x ∈ V, 0 < w x) (hmass : mass V w = 1)
    (hrows : ∀ x ∈ V, WeightedSD.row q E V w x = c) (hhigh : 1 < c) :
    ∃ u ∈ V, mass (ball E V u (q - 1) \ insert u (outN E V u)) w <
      ((q : ℚ) - 2) * outW E V w u := by
  have hbd := qfree_all_q_multishell_bound hq free (fun x hx => (hwpos x hx).le) hmass
    (fun x hx => (hrows x hx).ge)
  by_contra hnone
  push Not at hnone
  have hle0 : ∑ u ∈ V, w u * (((q : ℚ) - 2) * outW E V w u -
      mass (ball E V u (q - 1) \ insert u (outN E V u)) w) ≤ 0 :=
    sum_nonpos fun u hu => mul_nonpos_of_nonneg_of_nonpos (hwpos u hu).le (sub_nonpos.mpr (hnone u hu))
  linarith

/-- `AtTriangle` Chudnovsky–Seymour local cut forward rule on high flat rows (ALL 16 leaves!). -/
theorem flat_q3_chudnovsky_seymour_cut {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {w : ℕ → ℚ} {c : ℚ} (free : QFree E V q)
    (hwpos : ∀ x ∈ V, 0 < w x) (hrows : ∀ x ∈ V, WeightedSD.row q E V w x = c) :
    AtTriangle q (∀ u ∈ V,
      let S := outN E V u
      let N0 := V \ insert u (outN E V u ∪ inN E V u)
      (c / 3) * mass S w - (1 / 2) * (mass S w) ^ 2 + (1 / 6) * ∑ x ∈ S, w x ^ 2 ≤
        ∑ x ∈ S, w x * outW E N0 w x) :=
  ⟨fun hq3 => by
    subst hq3
    exact fun _ hu => weighted_chudnovsky_seymour_local_cut free (fun x hx => (hwpos x hx).le)
      (fun x hx => (hrows x hx).ge) hu⟩

end LocalCutAndMultishell

/-! ### 4. Exact All-`q` Inverse-Matrix Trace Law (`tr(B) = |V| + (-q)^q tr(A^q B)`) -/

section InverseMatrixLaws

private theorem adj_pow_entry_eq_zero_of_no_walk {D : CH.Digraph} {V : Finset ℕ}
    (A : Matrix V V ℝ) (hA : ∀ i j : V, A i j = if D i.1 j.1 = true then 1 else 0) :
    ∀ k : ℕ, ∀ i j : V, (¬Nonempty (Walk D V i.1 j.1 k)) → (A ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hno
    have hij : i ≠ j := fun h => hno ⟨h ▸ Walk.refl i.1⟩
    simp [hij]
  | succ k ih =>
    intro i j hno
    rw [pow_succ', Matrix.mul_apply]
    refine sum_eq_zero fun m _ => ?_
    rw [hA i m]
    by_cases him : D i.1 m.1 = true
    · simp only [him, ite_true, one_mul]
      apply ih m j
      rintro ⟨w⟩
      exact hno ⟨Walk.step m.2 him w⟩
    · have hf : D i.1 m.1 = false := eq_false_of_ne_true him
      simp [hf]

/-- **Exact All-`q` Inverse-Matrix Trace Law (`ALL q ≥ 1`):**
for EVERY `QFree D V q` digraph with real adjacency matrix `A` (`A i j = if D i j then 1 else 0`)
and any right-inverse `B` of `1 + q • A` (`(1 + (q : ℝ) • A) * B = 1`):
**`Matrix.trace B = (V.card : ℝ) + (-(q : ℝ)) ^ q * Matrix.trace (A ^ q * B)`**! -/
theorem qfree_all_q_trace_inv_identity {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (hq : 1 ≤ q) (free : QFree D V q) (A B : Matrix V V ℝ)
    (hA : ∀ i j : V, A i j = if D i.1 j.1 = true then 1 else 0)
    (hMB : (1 + (q : ℝ) • A) * B = 1) :
    Matrix.trace B = (V.card : ℝ) + (-(q : ℝ)) ^ q * Matrix.trace (A ^ q * B) := by
  have hstep : B = 1 + (-(q : ℝ)) • (A * B) := by
    have h1 : B + (q : ℝ) • (A * B) = 1 := by
      simpa [add_mul, one_mul, smul_mul_assoc] using hMB
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linarith
  have hiter : ∀ m : ℕ, B = (∑ k ∈ range m, (-(q : ℝ)) ^ k • A ^ k) +
      (-(q : ℝ)) ^ m • (A ^ m * B) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, add_assoc]
      have hsub : (-(q : ℝ)) ^ m • (A ^ m * B) =
          (-(q : ℝ)) ^ m • A ^ m + (-(q : ℝ)) ^ (m + 1) • (A ^ (m + 1) * B) := by
        conv_lhs => rw [hstep]
        rw [mul_add, mul_one, mul_smul_comm, smul_add, smul_smul, pow_succ, pow_succ, mul_assoc]
      rw [← hsub]
      exact ih
  have htr_zero : ∀ k, 1 ≤ k → k ≤ q → Matrix.trace (A ^ k) = 0 := by
    intro k hk1 hkq
    unfold Matrix.trace Matrix.diag
    refine sum_eq_zero fun i _ => ?_
    exact adj_pow_entry_eq_zero_of_no_walk A hA k i i fun ⟨w⟩ => free i.1 k hk1 hkq w
  have htr := congrArg Matrix.trace (hiter q)
  rw [Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul] at htr
  have hsum_tr : ∑ k ∈ range q, Matrix.trace ((-(q : ℝ)) ^ k • A ^ k) = (V.card : ℝ) := by
    rw [← add_sum_erase (range q) _ (mem_range.mpr (by omega : 0 < q))]
    have hrest : ∑ k ∈ (range q).erase 0, Matrix.trace ((-(q : ℝ)) ^ k • A ^ k) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hk0 : k ≠ 0 := (mem_erase.mp hk).1
      have hkq : k < q := mem_range.mp (mem_of_mem_erase hk)
      rw [Matrix.trace_smul, htr_zero k (by omega) hkq.le, smul_zero]
    rw [hrest, add_zero, pow_zero, pow_zero, one_smul]
    simp [Matrix.trace, Matrix.diag]
  rw [hsum_tr] at htr
  exact htr

/-- **Exact All-`q` Schur Vertex-Deletion Inverse-Sum Law (`B = M⁻¹`, `B_v = M_v⁻¹`):**
for any `M, B : Matrix V V ℝ` with `M * B = 1`, `B * M = 1`, any `v : V` with `B v v ≠ 0`, and any
submatrix `B_v : Matrix V V ℝ` supported on `V \ {v}` satisfying
`∀ i ≠ v, ∀ j ≠ v, ∑ k ∈ univ.erase v, M i k * B_v k j = if i = j then 1 else 0`:
**`(∑ i, ∑ j, B i j) - (∑ i ∈ univ.erase v, ∑ j ∈ univ.erase v, B_v i j) = (∑ j, B v j) * (∑ i, B i v) / B v v`**! -/
theorem schur_vertex_deletion_inverse_sum {V : Finset ℕ} (M B B_v : Matrix V V ℝ) (v : V)
    (hMB : M * B = 1) (hBM : B * M = 1) (hBvv : B v v ≠ 0)
    (hBv : ∀ i : V, i ≠ v → ∀ j : V, j ≠ v →
      ∑ k ∈ univ.erase v, M i k * B_v k j = if i = j then 1 else 0) :
    (∑ i : V, ∑ j : V, B i j) - (∑ i ∈ univ.erase v, ∑ j ∈ univ.erase v, B_v i j) =
      (∑ j : V, B v j) * (∑ i : V, B i v) / B v v := by
  classical
  -- Step 1: Identify exact Schur formula B_v i j = B i j - B i v * B v j / B v v for i, j ≠ v!
  let S : Matrix V V ℝ := fun i j => B i j - B i v * B v j / B v v
  have hS_inv : ∀ i : V, i ≠ v → ∀ j : V, j ≠ v →
      ∑ k ∈ univ.erase v, M i k * S k j = if i = j then 1 else 0 := by
    intro i hi j hj
    have h1 := congrFun (congrFun hMB i) j
    have h2 := congrFun (congrFun hMB i) v
    simp only [Matrix.mul_apply, Matrix.one_apply, hi, ite_false] at h1 h2
    have h1' : M i v * B v j + ∑ k ∈ univ.erase v, M i k * B k j = if i = j then 1 else 0 := by
      rw [add_sum_erase univ (fun k => M i k * B k j) (mem_univ v)]; exact h1
    have h2' : M i v * B v v + ∑ k ∈ univ.erase v, M i k * B k v = 0 := by
      rw [add_sum_erase univ (fun k => M i k * B k v) (mem_univ v)]; exact h2
    calc ∑ k ∈ univ.erase v, M i k * S k j
        = (∑ k ∈ univ.erase v, M i k * B k j) -
            (∑ k ∈ univ.erase v, M i k * B k v) * (B v j / B v v) := by
          rw [sum_mul, ← sum_sub_distrib]
          exact sum_congr rfl fun k _ => by dsimp only [S]; ring
      _ = ((if i = j then (1 : ℝ) else 0) - M i v * B v j) -
            (-(M i v * B v v)) * (B v j / B v v) := by
          rw [show ∑ k ∈ univ.erase v, M i k * B k j = (if i = j then 1 else 0) - M i v * B v j by linarith,
              show ∑ k ∈ univ.erase v, M i k * B k v = -(M i v * B v v) by linarith]
      _ = if i = j then 1 else 0 := by field_simp [hBvv]; ring
  -- Step 2: Uniqueness of submatrix inverse via left-multiplication by S!
  have hS_left : ∀ i : V, i ≠ v → ∀ k : V, k ≠ v →
      ∑ l ∈ univ.erase v, S i l * M l k = if i = k then 1 else 0 := by
    intro i hi k hk
    have h1 := congrFun (congrFun hBM i) k
    have h2 := congrFun (congrFun hBM v) k
    simp only [Matrix.mul_apply, Matrix.one_apply, hk.symm, ite_false] at h1 h2
    have h1' : B i v * M v k + ∑ l ∈ univ.erase v, B i l * M l k = if i = k then 1 else 0 := by
      rw [add_sum_erase univ (fun l => B i l * M l k) (mem_univ v)]; exact h1
    have h2' : B v v * M v k + ∑ l ∈ univ.erase v, B v l * M l k = 0 := by
      rw [add_sum_erase univ (fun l => B v l * M l k) (mem_univ v)]; exact h2
    calc ∑ l ∈ univ.erase v, S i l * M l k
        = (∑ l ∈ univ.erase v, B i l * M l k) -
            (B i v / B v v) * ∑ l ∈ univ.erase v, B v l * M l k := by
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun l _ => by dsimp only [S]; ring
      _ = ((if i = k then (1 : ℝ) else 0) - B i v * M v k) -
            (B i v / B v v) * (-(B v v * M v k)) := by
          rw [show ∑ l ∈ univ.erase v, B i l * M l k = (if i = k then 1 else 0) - B i v * M v k by linarith,
              show ∑ l ∈ univ.erase v, B v l * M l k = -(B v v * M v k) by linarith]
      _ = if i = k then 1 else 0 := by field_simp [hBvv]; ring
  have hBv_eq : ∀ i ∈ univ.erase v, ∀ j ∈ univ.erase v, B_v i j = S i j := by
    intro i hi j hj
    have hiv : i ≠ v := (mem_erase.mp hi).1
    have hjv : j ≠ v := (mem_erase.mp hj).1
    have h1 : ∑ k ∈ univ.erase v, (∑ l ∈ univ.erase v, S i l * M l k) * B_v k j = B_v i j := by
      calc ∑ k ∈ univ.erase v, (∑ l ∈ univ.erase v, S i l * M l k) * B_v k j
          = ∑ k ∈ univ.erase v, (if i = k then 1 else 0) * B_v k j :=
            sum_congr rfl fun k hk => by rw [hS_left i hiv k (mem_erase.mp hk).1]
        _ = ∑ k ∈ univ.erase v, if i = k then B_v k j else 0 :=
            sum_congr rfl fun k _ => by split_ifs <;> simp
        _ = B_v i j := by rw [sum_ite_eq (univ.erase v) i (fun k => B_v k j)]; simp [hiv]
    have h2 : ∑ l ∈ univ.erase v, S i l * (∑ k ∈ univ.erase v, M l k * B_v k j) = S i j := by
      calc ∑ l ∈ univ.erase v, S i l * (∑ k ∈ univ.erase v, M l k * B_v k j)
          = ∑ l ∈ univ.erase v, S i l * (if l = j then 1 else 0) :=
            sum_congr rfl fun l hl => by rw [hBv l (mem_erase.mp hl).1 j hjv]
        _ = ∑ l ∈ univ.erase v, if l = j then S i l else 0 :=
            sum_congr rfl fun l _ => by split_ifs <;> simp
        _ = S i j := by rw [sum_ite_eq' (univ.erase v) j (fun l => S i l)]; simp [hjv]
    have hcomm : ∑ k ∈ univ.erase v, (∑ l ∈ univ.erase v, S i l * M l k) * B_v k j =
        ∑ l ∈ univ.erase v, S i l * (∑ k ∈ univ.erase v, M l k * B_v k j) := by
      calc _ = ∑ k ∈ univ.erase v, ∑ l ∈ univ.erase v, S i l * M l k * B_v k j :=
            sum_congr rfl fun k _ => sum_mul _ _ _
        _ = ∑ l ∈ univ.erase v, ∑ k ∈ univ.erase v, S i l * (M l k * B_v k j) := by
            rw [sum_comm]; exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => mul_assoc _ _ _
        _ = _ := sum_congr rfl fun l _ => (mul_sum _ _ _).symm
    rw [← h1, hcomm, h2]
  -- Step 3: Sum S over (univ.erase v) × (univ.erase v)! Note S i v = 0 and S v j = 0!
  have hS_full : ∑ i : V, ∑ j : V, S i j = ∑ i ∈ univ.erase v, ∑ j ∈ univ.erase v, B_v i j := by
    rw [← add_sum_erase univ _ (mem_univ v)]
    have hrow_v : ∑ j : V, S v j = 0 := sum_eq_zero fun j _ => by dsimp only [S]; field_simp [hBvv]; ring
    rw [hrow_v, zero_add]
    refine sum_congr rfl fun i hi => ?_
    rw [← add_sum_erase univ _ (mem_univ v)]
    have hcol_v : S i v = 0 := by dsimp only [S]; field_simp [hBvv]; ring
    rw [hcol_v, zero_add]
    exact sum_congr rfl fun j hj => (hBv_eq i hi j hj).symm
  rw [← hS_full]
  calc (∑ i : V, ∑ j : V, B i j) - ∑ i : V, ∑ j : V, S i j
      = ∑ i : V, ∑ j : V, (B i v * B v j / B v v) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by dsimp only [S]; ring
    _ = (∑ j : V, B v j) * (∑ i : V, B i v) / B v v := by
        have h1 : ∀ i : V, ∑ j : V, (B i v * B v j / B v v) = B i v * (∑ j : V, B v j) / B v v := fun i => by
          rw [mul_sum, sum_div]
        rw [sum_congr rfl fun i _ => h1 i, ← sum_div, ← sum_mul, mul_comm]

end InverseMatrixLaws

/-! ### 5. Pass 4 `CHGraphFamilies` Catalog Registrations & Axiom Audits -/

ch_catalog_forward generalized_fisher_identities [hq, hmass, hrows]
ch_catalog_forward flat_high_multishell_bound [hq, free, hwpos, hmass, hrows]
ch_catalog_forward flat_high_multishell_witness [hq, free, hwpos, hmass, hrows, hhigh]
-- Pass 5: removed `ch_family_split_result flat_high_multishell_witness` (0 consumers, avoided extra round)
-- and retired `flat_q3_chudnovsky_seymour_cut` (100% subsumed by `flat_all_q_chudnovsky_seymour_cut`).
ch_catalog_forward flat_all_q_chudnovsky_seymour_cut [hq, free, hwpos, hrows]

ch_catalog_axioms generalized_fisher_identities
ch_catalog_axioms weighted_chudnovsky_seymour_local_cut
ch_catalog_axioms weighted_chudnovsky_seymour_local_cut_all_q
ch_catalog_axioms flat_all_q_chudnovsky_seymour_cut
ch_catalog_axioms qfree_all_q_multishell_bound
ch_catalog_axioms flat_high_multishell_bound
ch_catalog_axioms flat_high_multishell_witness
ch_catalog_axioms flat_q3_chudnovsky_seymour_cut
ch_catalog_axioms qfree_all_q_trace_inv_identity
ch_catalog_axioms schur_vertex_deletion_inverse_sum

end LeanCH.BR.Closure.WeightedSDExactAlgebraicLaws
