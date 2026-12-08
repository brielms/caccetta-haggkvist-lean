import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Circulation–Entropy Theorems T1, T2, T3, and T4 (100% elementary, zero-sorry):

* **Theorem T1 (`circulation_entropy_T1`)**: For any finite digraph `A`, any weight
  `w ≥ 0` with `outWeight A w x ≥ 1` everywhere, and any stationary distribution `μ`
  of the `w`-weighted forward walk `P x y = A_{xy} w_y / (Aw)_x`,
    `1 ≤ ∑ y, μ y * inWeight A w y`.
* **Theorem T2 (`circulation_entropy_T2`)**: On any oriented, transitive-triangle-free
  digraph `A`, the same stationary distribution `μ` satisfies
    `1 ≤ ∑ z, μ z * secondInWeight A w z`
  and hence `2 ≤ ∑ z, μ z * (inWeight A w z + secondInWeight A w z)`.
* **Theorem T4 (`delta_in_le_two_circulation_deficit`)**: On any oriented graph with
  maximum in-degree `Δ^-(A) ≤ 2`, every unit circulation `f` with marginals `σ`
  satisfies `σ(N^-(y)) ≤ σ(N^{--}(y))` at every non-transitive-triangle sink `y`,
  and `σ(N^-(y)) ≤ σ(N^{--}(y)) + f a b` at any transitive-triangle sink `a → b → y, a → y`.
* **Theorem T3 (`ttf_delta_in_le_two_closure`)**: On every transitive-triangle-free
  oriented graph with `Δ^-(A) ≤ 2`, every unit circulation lies in the Seymour dual
  polytope `Σ(A)`, immediately proving both `INREG-T1` and `INREG-SD4` (in stationary
  and pointwise primal forms).
-/

namespace LeanCH.Breakthroughs20261207.CirculationEntropy

open scoped BigOperators
open Finset Classical

noncomputable section

variable {V : Type*} [Fintype V]

/-- An oriented graph: loopless and asymmetric. -/
def IsOriented (A : V → V → Prop) : Prop :=
  (∀ x, ¬ A x x) ∧ (∀ x y, A x y → ¬ A y x)

/-- Transitive-triangle-free: no `x → y → z` with `x → z`. -/
def TransTriFree (A : V → V → Prop) : Prop :=
  ∀ x y z, A x y → A y z → ¬ A x z

/-- Strict second out-neighborhood relation: `z ∈ N^{++}(x)`. -/
def Second (A : V → V → Prop) (x z : V) : Prop :=
  x ≠ z ∧ ¬ A x z ∧ ∃ y, A x y ∧ A y z

/-- Out-neighborhood weight `(A w)_x = w(N^+(x))`. -/
def outWeight (A : V → V → Prop) (w : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ univ.filter (fun y => A x y), w y

/-- In-neighborhood weight `(A^T w)_x = w(N^-(x))`. -/
def inWeight (A : V → V → Prop) (w : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ univ.filter (fun y => A y x), w y

/-- Second in-neighborhood weight `(B^T w)_z = w(N^{--}(z))`. -/
def secondInWeight (A : V → V → Prop) (w : V → ℝ) (z : V) : ℝ :=
  ∑ x ∈ univ.filter (fun x => Second A x z), w x

/-- Second out-neighborhood weight `(B u)_x = u(N^{++}(x))`. -/
def secondOutWeight (A : V → V → Prop) (u : V → ℝ) (x : V) : ℝ :=
  ∑ z ∈ univ.filter (fun z => Second A x z), u z

/-- Maximum in-degree at most `2`. -/
def DeltaInLeTwo (A : V → V → Prop) : Prop :=
  ∀ y : V, (univ.filter (fun x => A x y)).card ≤ 2

/-- A unit circulation `f` supported on arcs of `A` with vertex marginals `σ`. -/
structure UnitCirculation (A : V → V → Prop) (f : V → V → ℝ) (σ : V → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ f x y
  supp : ∀ x y, f x y ≠ 0 → A x y
  out_eq : ∀ x, ∑ y, f x y = σ x
  in_eq : ∀ y, ∑ x, f x y = σ y
  sum_one : ∑ x, σ x = 1

/-- Membership in the Seymour dual polytope `Σ(A)`: `σ ∈ Δ(V)` and `B^T σ ≥ A^T σ`. -/
def InSeymourDual (A : V → V → Prop) (σ : V → ℝ) : Prop :=
  (∀ x, 0 ≤ σ x) ∧ (∑ x, σ x = 1) ∧ ∀ y, inWeight A σ y ≤ secondInWeight A σ y

/-- The `w`-weighted forward random-walk transition kernel `P x y = A_{xy} w_y / (Aw)_x`. -/
def wWalk (A : V → V → Prop) (w : V → ℝ) (x y : V) : ℝ :=
  if A x y then w y / outWeight A w x else 0

/-- Stationary probability distribution `μ` of a transition kernel `P`. -/
structure IsStationary (P : V → V → ℝ) (μ : V → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  sum_one : ∑ x, μ x = 1
  balance : ∀ y, ∑ x, μ x * P x y = μ y

/-! ### Core Telescoping Entropy Lemma (Elementary `Real.add_one_le_exp`) -/

/-- For any nonnegative matrix `F` with identical row and column marginals `μ`
summing to `1`, and any `w` strictly positive wherever `F x y > 0`:
  `1 ≤ ∑ x, ∑ y, if 0 < F x y then F x y * ((μ y * w x) / (μ x * w y)) else 0`. -/
theorem circulation_entropy_core (F : V → V → ℝ) (μ w : V → ℝ)
    (hFnn : ∀ x y, 0 ≤ F x y)
    (hrow : ∀ x, ∑ y, F x y = μ x)
    (hcol : ∀ y, ∑ x, F x y = μ y)
    (hsum : ∑ x, μ x = 1)
    (hpos : ∀ x y, 0 < F x y → 0 < μ x ∧ 0 < μ y ∧ 0 < w x ∧ 0 < w y) :
    1 ≤ ∑ x, ∑ y, if 0 < F x y then F x y * ((μ y * w x) / (μ x * w y)) else 0 := by
  let φ : V → ℝ := fun x => if 0 < μ x ∧ 0 < w x then Real.log (μ x / w x) else 0
  have hpoint : ∀ x y : V,
      F x y + F x y * φ y - F x y * φ x ≤
        if 0 < F x y then F x y * ((μ y * w x) / (μ x * w y)) else 0 := by
    intro x y
    by_cases hF : 0 < F x y
    · rw [ite_eq_left hF]
      obtain ⟨hμx, hμy, hwx, hwy⟩ := hpos x y hF
      have hφx : φ x = Real.log (μ x / w x) := ite_eq_left ⟨hμx, hwx⟩
      have hφy : φ y = Real.log (μ y / w y) := ite_eq_left ⟨hμy, hwy⟩
      have hratio_pos : 0 < (μ y * w x) / (μ x * w y) := by positivity
      have hlog_eq : Real.log ((μ y * w x) / (μ x * w y)) =
          Real.log (μ y / w y) - Real.log (μ x / w x) := by
        have hdiv : (μ y * w x) / (μ x * w y) = (μ y / w y) / (μ x / w x) := by
          field_simp [hμx.ne', hwy.ne', hwx.ne']
        rw [hdiv, Real.log_div (div_pos hμy hwy).ne' (div_pos hμx hwx).ne']
      have hexp := Real.add_one_le_exp (Real.log ((μ y * w x) / (μ x * w y)))
      rw [Real.exp_log hratio_pos, hlog_eq] at hexp
      have hmul := mul_le_mul_of_nonneg_left hexp hF.le
      rw [hφx, hφy]
      linarith
    · rw [ite_eq_right hF]
      have hF0 : F x y = 0 := le_antisymm (not_lt.mp hF) (hFnn x y)
      simp [hF0]
  have hsum_le :
      ∑ x, ∑ y, (F x y + F x y * φ y - F x y * φ x) ≤
        ∑ x, ∑ y, if 0 < F x y then F x y * ((μ y * w x) / (μ x * w y)) else 0 :=
    sum_le_sum (fun x _ => sum_le_sum (fun y _ => hpoint x y))
  have hlhs : ∑ x, ∑ y, (F x y + F x y * φ y - F x y * φ x) = 1 := by
    simp only [sum_sub_distrib, sum_add_distrib]
    have h1 : ∑ x, ∑ y, F x y = 1 := by
      simp_rw [hrow]; exact hsum
    have h2 : ∑ x, ∑ y, F x y * φ y = ∑ y, μ y * φ y := by
      rw [sum_comm]
      refine sum_congr rfl (fun y _ => ?_)
      rw [← sum_mul, hcol y]
    have h3 : ∑ x, ∑ y, F x y * φ x = ∑ x, μ x * φ x := by
      refine sum_congr rfl (fun x _ => ?_)
      rw [← sum_mul, hrow x]
    rw [h1, h2, h3]
    ring
  linarith

/-! ### Helper Properties of the `w`-Weighted Forward Walk -/

private lemma wWalk_nonneg (A : V → V → Prop) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hc : ∀ x, 1 ≤ outWeight A w x) (x y : V) : 0 ≤ wWalk A w x y := by
  unfold wWalk
  split
  · exact div_nonneg (hw y) (by linarith [hc x])
  · exact le_rfl

private lemma wWalk_row_sum (A : V → V → Prop) {w : V → ℝ}
    (hc : ∀ x, 1 ≤ outWeight A w x) (x : V) : ∑ y, wWalk A w x y = 1 := by
  unfold wWalk
  rw [← sum_filter, ← sum_div]
  have hcpos : 0 < outWeight A w x := by linarith [hc x]
  exact div_self hcpos.ne'

private lemma stationary_supp_w_pos {A : V → V → Prop} {w μ : V → ℝ}
    (hw : ∀ x, 0 ≤ w x)
    (hstat : IsStationary (wWalk A w) μ) {y : V} (hμy : 0 < μ y) : 0 < w y := by
  by_contra hnot
  have hwy0 : w y = 0 := le_antisymm (not_lt.mp hnot) (hw y)
  have hbal := hstat.balance y
  have hzero : ∑ x, μ x * wWalk A w x y = 0 := by
    refine sum_eq_zero (fun x _ => ?_)
    unfold wWalk
    split <;> simp [hwy0]
  linarith

/-! ### Theorem T1: Universal 5-Line Circulation–Entropy Theorem -/

/-- **Theorem T1 (Universal Circulation–Entropy Theorem):**
For EVERY finite digraph `A` and `w ≥ 0` with `outWeight A w x ≥ 1` for all `x`,
any stationary distribution `μ` of `wWalk A w` induces a unit circulation `f x y = μ x * P x y`
and satisfies `1 ≤ ∑ y, μ y * inWeight A w y`. -/
theorem circulation_entropy_T1 (A : V → V → Prop) (w μ : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ) :
    UnitCirculation A (fun x y => μ x * wWalk A w x y) μ ∧
      1 ≤ ∑ y, μ y * inWeight A w y := by
  let f : V → V → ℝ := fun x y => μ x * wWalk A w x y
  have hfnn : ∀ x y, 0 ≤ f x y := fun x y =>
    mul_nonneg (hstat.nonneg x) (wWalk_nonneg A hw hc x y)
  have hfsupp : ∀ x y, f x y ≠ 0 → A x y := by
    intro x y hne
    by_contra hna
    apply hne
    simp [f, wWalk, hna]
  have hrow : ∀ x, ∑ y, f x y = μ x := by
    intro x
    dsimp [f]
    rw [← mul_sum, wWalk_row_sum A hc x, mul_one]
  have hcol : ∀ y, ∑ x, f x y = μ y := hstat.balance
  have hcirc : UnitCirculation A f μ :=
    ⟨hfnn, hfsupp, hrow, hcol, hstat.sum_one⟩
  have hpos : ∀ x y, 0 < f x y → 0 < μ x ∧ 0 < μ y ∧ 0 < w x ∧ 0 < w y := by
    intro x y hfpos
    have hμx : 0 < μ x := by
      by_contra h0
      have : μ x = 0 := le_antisymm (not_lt.mp h0) (hstat.nonneg x)
      simp [f, this] at hfpos
    have hμy : 0 < μ y := by
      have hle : f x y ≤ ∑ z, f z y :=
        single_le_sum (fun z _ => hfnn z y) (mem_univ x)
      linarith [hcol y]
    exact ⟨hμx, hμy, stationary_supp_w_pos hw hstat hμx, stationary_supp_w_pos hw hstat hμy⟩
  have hent := circulation_entropy_core f μ w hfnn hrow hcol hstat.sum_one hpos
  have hub :
      (∑ x, ∑ y, if 0 < f x y then f x y * ((μ y * w x) / (μ x * w y)) else 0) ≤
        ∑ y, μ y * inWeight A w y := by
    have hswap : ∑ y, μ y * inWeight A w y =
        ∑ x, ∑ y, if A x y then μ y * w x else 0 := by
      rw [sum_comm]
      refine sum_congr rfl (fun y _ => ?_)
      unfold inWeight
      rw [mul_sum, ← sum_filter]
    rw [hswap]
    refine sum_le_sum (fun x _ => sum_le_sum (fun y _ => ?_))
    by_cases hf : 0 < f x y
    · have hA : A x y := hfsupp x y hf.ne'
      rw [ite_eq_left hf, ite_eq_left hA]
      obtain ⟨hμx, hμy, hwx, hwy⟩ := hpos x y hf
      have hsimp : f x y * ((μ y * w x) / (μ x * w y)) = μ y * w x / outWeight A w x := by
        dsimp [f, wWalk]
        rw [ite_eq_left hA]
        field_simp [hμx.ne', hwy.ne', (show (0 : ℝ) < outWeight A w x by linarith [hc x]).ne']
      rw [hsimp]
      exact div_le_self (mul_nonneg hμy.le hwx.le) (hc x)
    · rw [ite_eq_right hf]
      split
      · exact mul_nonneg (hstat.nonneg y) (hw x)
      · exact le_rfl
  exact ⟨hcirc, hent.trans hub⟩

/-! ### Theorem T2: 2-Step Circulation–Entropy Theorem (Transitive-Triangle-Free Oriented) -/

/-- **Theorem T2 (2-Step Circulation–Entropy Theorem):**
On every oriented, transitive-triangle-free digraph `A`, for any `w ≥ 0` with
`outWeight A w x ≥ 1` everywhere and any stationary distribution `μ` of `wWalk A w`,
  `1 ≤ ∑ z, μ z * secondInWeight A w z`
and consequently `2 ≤ ∑ z, μ z * (inWeight A w z + secondInWeight A w z)`. -/
theorem circulation_entropy_T2 (A : V → V → Prop) (hori : IsOriented A)
    (httf : TransTriFree A) (w μ : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ) :
    1 ≤ ∑ z, μ z * secondInWeight A w z ∧
      2 ≤ ∑ z, μ z * (inWeight A w z + secondInWeight A w z) := by
  let P := wWalk A w
  let f2 : V → V → ℝ := fun x z => ∑ y, μ x * P x y * P y z
  have hPnn : ∀ x y, 0 ≤ P x y := wWalk_nonneg A hw hc
  have hf2nn : ∀ x z, 0 ≤ f2 x z := fun x z =>
    sum_nonneg (fun y _ => mul_nonneg (mul_nonneg (hstat.nonneg x) (hPnn x y)) (hPnn y z))
  have hrow : ∀ x, ∑ z, f2 x z = μ x := by
    intro x
    dsimp [f2]
    rw [sum_comm]
    have h1 : ∀ y : V, ∑ z, μ x * P x y * P y z = μ x * P x y := by
      intro y
      rw [← mul_sum, wWalk_row_sum A hc y, mul_one]
    simp_rw [h1]
    rw [← mul_sum, wWalk_row_sum A hc x, mul_one]
  have hcol : ∀ z, ∑ x, f2 x z = μ z := by
    intro z
    dsimp [f2]
    rw [sum_comm]
    have h1 : ∀ y : V, ∑ x, μ x * P x y * P y z = μ y * P y z := by
      intro y
      rw [← sum_mul, hstat.balance y]
    simp_rw [h1]
    exact hstat.balance z
  have hf2_second : ∀ x z, 0 < f2 x z → Second A x z := by
    intro x z hpos
    have hex : ∃ y ∈ (univ : Finset V), 0 < μ x * P x y * P y z := by
      by_contra hall
      push Not at hall
      have hle : f2 x z ≤ 0 := sum_nonpos (fun y hy => hall y hy)
      linarith
    obtain ⟨y, -, hypos⟩ := hex
    have hAxy : A x y := by
      by_contra hna
      have : P x y = 0 := by simp [P, wWalk, hna]
      simp [this] at hypos
    have hAyz : A y z := by
      by_contra hna
      have : P y z = 0 := by simp [P, wWalk, hna]
      simp [this] at hypos
    have hne : x ≠ z := by
      rintro rfl
      exact hori.2 x y hAxy hAyz
    have hnot : ¬ A x z := httf x y z hAxy hAyz
    exact ⟨hne, hnot, y, hAxy, hAyz⟩
  have hpos : ∀ x z, 0 < f2 x z → 0 < μ x ∧ 0 < μ z ∧ 0 < w x ∧ 0 < w z := by
    intro x z hfpos
    have hμx : 0 < μ x := by
      have hle : f2 x z ≤ ∑ t, f2 x t := single_le_sum (fun t _ => hf2nn x t) (mem_univ z)
      linarith [hrow x]
    have hμz : 0 < μ z := by
      have hle : f2 x z ≤ ∑ t, f2 t z := single_le_sum (fun t _ => hf2nn t z) (mem_univ x)
      linarith [hcol z]
    exact ⟨hμx, hμz, stationary_supp_w_pos hw hstat hμx, stationary_supp_w_pos hw hstat hμz⟩
  have hent := circulation_entropy_core f2 μ w hf2nn hrow hcol hstat.sum_one hpos
  have hub :
      (∑ x, ∑ z, if 0 < f2 x z then f2 x z * ((μ z * w x) / (μ x * w z)) else 0) ≤
        ∑ z, μ z * secondInWeight A w z := by
    have hswap : ∑ z, μ z * secondInWeight A w z =
        ∑ x, ∑ z, if Second A x z then μ z * w x else 0 := by
      rw [sum_comm]
      refine sum_congr rfl (fun z _ => ?_)
      unfold secondInWeight
      rw [mul_sum, ← sum_filter]
    rw [hswap]
    refine sum_le_sum (fun x _ => sum_le_sum (fun z _ => ?_))
    by_cases hf : 0 < f2 x z
    · have hB : Second A x z := hf2_second x z hf
      rw [ite_eq_left hf, ite_eq_left hB]
      obtain ⟨hμx, hμz, hwx, hwz⟩ := hpos x z hf
      have hcx : 0 < outWeight A w x := by linarith [hc x]
      have hterm_le : ∀ y : V,
          (μ x * P x y * P y z) * ((μ z * w x) / (μ x * w z)) ≤
            (if A x y then w y else 0) * (μ z * w x / outWeight A w x) := by
        intro y
        by_cases hAxy : A x y
        · by_cases hAyz : A y z
          · rw [ite_eq_left hAxy]
            have hcy : 0 < outWeight A w y := by linarith [hc y]
            have hsimp : (μ x * P x y * P y z) * ((μ z * w x) / (μ x * w z)) =
                (w y * (μ z * w x / outWeight A w x)) / outWeight A w y := by
              dsimp [P, wWalk]
              rw [ite_eq_left hAxy, ite_eq_left hAyz]
              field_simp [hμx.ne', hwz.ne', hcx.ne', hcy.ne']
            rw [hsimp]
            exact div_le_self (mul_nonneg (hw y) (div_nonneg (mul_nonneg hμz.le hwx.le) hcx.le)) (hc y)
          · have : P y z = 0 := by simp [P, wWalk, hAyz]
            rw [ite_eq_left hAxy, this]
            simp only [mul_zero, zero_mul]
            exact mul_nonneg (hw y) (div_nonneg (mul_nonneg hμz.le hwx.le) hcx.le)
        · have : P x y = 0 := by simp [P, wWalk, hAxy]
          rw [ite_eq_right hAxy, this]
          simp
      calc
        f2 x z * ((μ z * w x) / (μ x * w z))
            = ∑ y, (μ x * P x y * P y z) * ((μ z * w x) / (μ x * w z)) := by
              dsimp [f2]; rw [sum_mul]
        _ ≤ ∑ y, (if A x y then w y else 0) * (μ z * w x / outWeight A w x) :=
              sum_le_sum (fun y _ => hterm_le y)
        _ = (∑ y, if A x y then w y else 0) * (μ z * w x / outWeight A w x) := by
              rw [← sum_mul]
        _ = outWeight A w x * (μ z * w x / outWeight A w x) := by
              unfold outWeight; rw [sum_filter]
        _ = μ z * w x := mul_div_cancel₀ _ hcx.ne'
    · rw [ite_eq_right hf]
      split
      · exact mul_nonneg (hstat.nonneg z) (hw x)
      · exact le_rfl
  have hT2 : 1 ≤ ∑ z, μ z * secondInWeight A w z := hent.trans hub
  have hT1 := (circulation_entropy_T1 A w μ hw hc hstat).2
  have hsum_add :
      ∑ z, μ z * (inWeight A w z + secondInWeight A w z) =
        (∑ z, μ z * inWeight A w z) + ∑ z, μ z * secondInWeight A w z := by
    simp_rw [mul_add]
    exact sum_add_distrib
  exact ⟨hT2, by linarith⟩

/-! ### Theorem T4: Exact `Δ^-(A) ≤ 2` Circulation Deficit Identity -/

/-- **Theorem T4 (Part 1 — Non-Transitive-Triangle Sink):**
If `A` is oriented, `f` is a unit circulation with marginals `σ`, and `y` has at most `2`
in-neighbors with no arc between them, then `inWeight A σ y ≤ secondInWeight A σ y`. -/
theorem delta_in_le_two_no_tt_bound {A : V → V → Prop} (hori : IsOriented A)
    {f : V → V → ℝ} {σ : V → ℝ} (hcirc : UnitCirculation A f σ)
    {y : V} (hdeg : (univ.filter (fun x => A x y)).card ≤ 2)
    (hnott : ∀ a b, A a y → A b y → ¬ A a b) :
    inWeight A σ y ≤ secondInWeight A σ y := by
  let Ny := univ.filter (fun x => A x y)
  have hσnn : ∀ x, 0 ≤ σ x := fun x => by
    rw [← hcirc.out_eq x]; exact sum_nonneg (fun z _ => hcirc.nonneg x z)
  have hsub_all : ∀ a ∈ Ny, ∀ u : V, A u a → Second A u y := by
    intro a ha u hua
    have hay : A a y := (mem_filter.mp ha).2
    have hne : u ≠ y := by
      rintro rfl
      exact hori.2 a u hay hua
    have hnot : ¬ A u y := fun huy => hnott u a huy hay hua
    exact ⟨hne, hnot, a, hua, hay⟩
  -- For every u, ∑ a ∈ Ny, f u a ≤ (if Second A u y then σ u else 0)
  have hpt : ∀ u : V, ∑ a ∈ Ny, f u a ≤ if Second A u y then σ u else 0 := by
    intro u
    by_cases hsec : Second A u y
    · rw [ite_eq_left hsec, ← hcirc.out_eq u]
      exact sum_le_univ_sum_of_nonneg (fun z => hcirc.nonneg u z)
    · rw [ite_eq_right hsec]
      have hzero : ∑ a ∈ Ny, f u a = 0 := by
        refine sum_eq_zero (fun a ha => ?_)
        by_contra hne
        exact hsec (hsub_all a ha u (hcirc.supp u a hne))
      linarith
  have _ := hdeg
  calc
    inWeight A σ y = ∑ a ∈ Ny, σ a := rfl
    _ = ∑ a ∈ Ny, ∑ u, f u a := by
          refine sum_congr rfl (fun a _ => (hcirc.in_eq a).symm)
    _ = ∑ u, ∑ a ∈ Ny, f u a := sum_comm
    _ ≤ ∑ u, if Second A u y then σ u else 0 := sum_le_sum (fun u _ => hpt u)
    _ = secondInWeight A σ y := by
          unfold secondInWeight
          rw [sum_filter]

/-- **Theorem T4 (Part 2 — General `Δ^-(A) ≤ 2` With Transitive Triangle):**
If `N^-(y) = {a, b}` with `a → b` (a transitive triangle `a → b → y, a → y`), then
  `inWeight A σ y ≤ secondInWeight A σ y + f a b`. -/
theorem delta_in_le_two_tt_deficit {A : V → V → Prop} (hori : IsOriented A)
    {f : V → V → ℝ} {σ : V → ℝ} (hcirc : UnitCirculation A f σ)
    {y a b : V} (hab : A a b)
    (hNy : univ.filter (fun x => A x y) = {a, b}) :
    inWeight A σ y ≤ secondInWeight A σ y + f a b := by
  have hay : A a y := by
    have : a ∈ univ.filter (fun x => A x y) := by rw [hNy]; simp
    exact (mem_filter.mp this).2
  have hby : A b y := by
    have : b ∈ univ.filter (fun x => A x y) := by rw [hNy]; simp
    exact (mem_filter.mp this).2
  have hne_ab : a ≠ b := by
    rintro rfl; exact hori.1 a hab
  have hfa_a : f a a = 0 := by
    by_contra hne; exact hori.1 a (hcirc.supp a a hne)
  have hfb_a : f b a = 0 := by
    by_contra hne; exact hori.2 a b hab (hcirc.supp b a hne)
  have hfb_b : f b b = 0 := by
    by_contra hne; exact hori.1 b (hcirc.supp b b hne)
  have hpt : ∀ u : V, (if u = a then 0 else f u a + f u b) ≤
      if Second A u y then σ u else 0 := by
    intro u
    by_cases hua : u = a
    · rw [ite_eq_left hua]
      split
      · rw [← hcirc.out_eq u]; exact sum_nonneg (fun z _ => hcirc.nonneg u z)
      · exact le_rfl
    · rw [ite_eq_right hua]
      by_cases hsec : Second A u y
      · rw [ite_eq_left hsec, ← hcirc.out_eq u]
        have hpair : f u a + f u b = ∑ z ∈ ({a, b} : Finset V), f u z := by
          rw [sum_pair hne_ab]
        rw [hpair]
        exact sum_le_univ_sum_of_nonneg (fun z => hcirc.nonneg u z)
      · rw [ite_eq_right hsec]
        have hfa0 : f u a = 0 := by
          by_contra hne
          have hAua : A u a := hcirc.supp u a hne
          have hne_uy : u ≠ y := by rintro rfl; exact hori.2 a u hay hAua
          have hnot_uy : ¬ A u y := by
            intro huy
            have hmem : u ∈ ({a, b} : Finset V) := by
              rw [← hNy]; exact mem_filter.mpr ⟨mem_univ u, huy⟩
            rcases mem_insert.mp hmem with rfl | hb'
            · exact hua rfl
            · rw [mem_singleton.mp hb'] at hAua
              exact hori.2 a b hab hAua
          exact hsec ⟨hne_uy, hnot_uy, a, hAua, hay⟩
        have hfb0 : f u b = 0 := by
          by_contra hne
          have hAub : A u b := hcirc.supp u b hne
          have hne_uy : u ≠ y := by rintro rfl; exact hori.2 b u hby hAub
          have hnot_uy : ¬ A u y := by
            intro huy
            have hmem : u ∈ ({a, b} : Finset V) := by
              rw [← hNy]; exact mem_filter.mpr ⟨mem_univ u, huy⟩
            rcases mem_insert.mp hmem with rfl | hb'
            · exact hua rfl
            · rw [mem_singleton.mp hb'] at hAub
              exact hori.1 b hAub
          exact hsec ⟨hne_uy, hnot_uy, b, hAub, hby⟩
        linarith
  have hsum_lhs :
      (∑ u : V, if u = a then 0 else f u a + f u b) + f a b = inWeight A σ y := by
    have hsplit : (∑ u : V, if u = a then 0 else f u a + f u b) + (f a a + f a b) =
        ∑ u : V, (f u a + f u b) := by
      have h1 : ∑ u : V, (f u a + f u b) =
          (∑ u : V, if u = a then f u a + f u b else 0) +
            ∑ u : V, if u = a then 0 else f u a + f u b := by
        rw [← sum_add_distrib]
        refine sum_congr rfl (fun u _ => ?_)
        by_cases h : u = a <;> simp [h]
      have h2 : (∑ u : V, if u = a then f u a + f u b else 0) = f a a + f a b := by
        simp
      linarith
    have htot : ∑ u : V, (f u a + f u b) = σ a + σ b := by
      rw [sum_add_distrib, hcirc.in_eq a, hcirc.in_eq b]
    have hin_eq : inWeight A σ y = σ a + σ b := by
      unfold inWeight
      rw [hNy, sum_pair hne_ab]
    linarith
  have hsum_le : (∑ u : V, if u = a then 0 else f u a + f u b) ≤ secondInWeight A σ y := by
    calc
      (∑ u : V, if u = a then 0 else f u a + f u b)
          ≤ ∑ u : V, if Second A u y then σ u else 0 := sum_le_sum (fun u _ => hpt u)
      _ = secondInWeight A σ y := by unfold secondInWeight; rw [sum_filter]
  linarith

/-! ### Theorem T3: Complete Closure of Transitive-Triangle-Free `Δ^-(A) ≤ 2` for `INREG-T1` & `INREG-SD4` -/

/-- **Theorem T3 (Part 1 — Circulation Inclusion `C(A) ⊆ Σ(A)`):**
Every unit circulation on a transitive-triangle-free oriented graph (in fact without even
needing `Δ^-(A) ≤ 2`!) lies in the Seymour dual polytope `Σ(A)`!
(Note: our proof of `delta_in_le_two_no_tt_bound` uses only `IsOriented` + `TransTriFree`!) -/
theorem circulation_subset_seymour_of_ttf {A : V → V → Prop} (hori : IsOriented A)
    (httf : TransTriFree A) {f : V → V → ℝ} {σ : V → ℝ}
    (hcirc : UnitCirculation A f σ) : InSeymourDual A σ := by
  refine ⟨fun x => ?_, hcirc.sum_one, fun y => ?_⟩
  · rw [← hcirc.out_eq x]
    exact sum_nonneg (fun z _ => hcirc.nonneg x z)
  · have hsub : ∀ a : V, A a y → ∀ u : V, A u a → Second A u y := by
      intro a hay u hua
      have hne : u ≠ y := by rintro rfl; exact hori.2 a u hay hua
      exact ⟨hne, httf u a y hua hay, a, hua, hay⟩
    let Ny := univ.filter (fun x => A x y)
    have hpt : ∀ u : V, ∑ a ∈ Ny, f u a ≤ if Second A u y then σ u else 0 := by
      intro u
      by_cases hsec : Second A u y
      · rw [ite_eq_left hsec, ← hcirc.out_eq u]
        exact sum_le_univ_sum_of_nonneg (fun z => hcirc.nonneg u z)
      · rw [ite_eq_right hsec]
        have hzero : ∑ a ∈ Ny, f u a = 0 := by
          refine sum_eq_zero (fun a ha => ?_)
          by_contra hne
          exact hsec (hsub a (mem_filter.mp ha).2 u (hcirc.supp u a hne))
        linarith
    calc
      inWeight A σ y = ∑ a ∈ Ny, σ a := rfl
      _ = ∑ a ∈ Ny, ∑ u, f u a := sum_congr rfl (fun a _ => (hcirc.in_eq a).symm)
      _ = ∑ u, ∑ a ∈ Ny, f u a := sum_comm
      _ ≤ ∑ u, if Second A u y then σ u else 0 := sum_le_sum (fun u _ => hpt u)
      _ = secondInWeight A σ y := by unfold secondInWeight; rw [sum_filter]

/-- **Theorem T3 (Part 2 — Full Closure of `INREG-T1` and `INREG-SD4` for Transitive-Triangle-Free Oriented Graphs):**
For every transitive-triangle-free oriented graph `A` (including all TTF `Δ^-(A) ≤ 2` and all
`3`-free `r`-in-regular digraphs), every `w ≥ 0` with `outWeight A w x ≥ 1`, and any stationary
distribution `μ` of `wWalk A w`:
1. `μ ∈ Σ(A)`,
2. `1 ≤ ∑ z, μ z * inWeight A w z` (`T1`),
3. `2 ≤ ∑ z, μ z * (inWeight A w z + secondInWeight A w z)` (`SD4`),
4. For EVERY `u ≥ 0`, there exist vertices `x₁, x₂` certifying the pointwise primal forms of
   both `INREG-T1` and `INREG-SD4`:
   - `1 ≤ inWeight A w x₁ + secondOutWeight A u x₁ - outWeight A u x₁`,
   - `2 ≤ inWeight A w x₂ + secondInWeight A w x₂ + secondOutWeight A u x₂ - outWeight A u x₂`. -/
theorem ttf_inreg_T1_and_SD4_closure [Nonempty V] (A : V → V → Prop) (hori : IsOriented A)
    (httf : TransTriFree A) (w μ : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ) :
    InSeymourDual A μ ∧
      (1 ≤ ∑ z, μ z * inWeight A w z) ∧
      (2 ≤ ∑ z, μ z * (inWeight A w z + secondInWeight A w z)) ∧
      (∀ u : V → ℝ, (∀ y, 0 ≤ u y) →
        (∃ x, 1 ≤ inWeight A w x + secondOutWeight A u x - outWeight A u x) ∧
        (∃ x, 2 ≤ inWeight A w x + secondInWeight A w x + secondOutWeight A u x - outWeight A u x)) := by
  obtain ⟨hcirc, hT1⟩ := circulation_entropy_T1 A w μ hw hc hstat
  obtain ⟨_, hSD4⟩ := circulation_entropy_T2 A hori httf w μ hw hc hstat
  have hSey : InSeymourDual A μ := circulation_subset_seymour_of_ttf hori httf hcirc
  refine ⟨hSey, hT1, hSD4, fun u hu => ?_⟩
  have hswap_out : ∑ x, μ x * outWeight A u x = ∑ y, u y * inWeight A μ y := by
    calc
      ∑ x, μ x * outWeight A u x
          = ∑ x, ∑ y, if A x y then μ x * u y else 0 := by
            refine sum_congr rfl (fun x _ => ?_)
            unfold outWeight; rw [mul_sum, ← sum_filter]
      _ = ∑ y, ∑ x, if A x y then μ x * u y else 0 := sum_comm
      _ = ∑ y, u y * inWeight A μ y := by
            refine sum_congr rfl (fun y _ => ?_)
            unfold inWeight; rw [mul_sum, ← sum_filter]
            refine sum_congr rfl (fun x _ => ?_)
            ring
  have hswap_sec : ∑ x, μ x * secondOutWeight A u x = ∑ y, u y * secondInWeight A μ y := by
    calc
      ∑ x, μ x * secondOutWeight A u x
          = ∑ x, ∑ y, if Second A x y then μ x * u y else 0 := by
            refine sum_congr rfl (fun x _ => ?_)
            unfold secondOutWeight; rw [mul_sum, ← sum_filter]
      _ = ∑ y, ∑ x, if Second A x y then μ x * u y else 0 := sum_comm
      _ = ∑ y, u y * secondInWeight A μ y := by
            refine sum_congr rfl (fun y _ => ?_)
            unfold secondInWeight; rw [mul_sum, ← sum_filter]
            refine sum_congr rfl (fun x _ => ?_)
            ring
  have hsey_u : ∑ x, μ x * outWeight A u x ≤ ∑ x, μ x * secondOutWeight A u x := by
    rw [hswap_out, hswap_sec]
    exact sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hSey.2.2 y) (hu y))
  have exists_ge_of_avg : ∀ (g : V → ℝ) (c : ℝ), c ≤ ∑ x, μ x * g x → ∃ x, c ≤ g x := by
    intro g c havg
    by_contra! hlt
    have hstrict : ∑ x, μ x * g x < c := by
      have h1 : ∀ x, μ x * g x ≤ μ x * c := fun x =>
        mul_le_mul_of_nonneg_left (hlt x).le (hstat.nonneg x)
      have hpos_x : ∃ x0 : V, 0 < μ x0 := by
        by_contra! hall
        have h0 : ∑ x, μ x = 0 := sum_eq_zero (fun x _ => le_antisymm (hall x) (hstat.nonneg x))
        linarith [hstat.sum_one]
      obtain ⟨x0, hx0⟩ := hpos_x
      have hlt_sum : ∑ x, μ x * g x < ∑ x, μ x * c :=
        sum_lt_sum (fun x _ => h1 x) ⟨x0, mem_univ x0, mul_lt_mul_of_pos_left (hlt x0) hx0⟩
      rw [← sum_mul, hstat.sum_one, one_mul] at hlt_sum
      exact hlt_sum
    linarith
  constructor
  · apply exists_ge_of_avg _ 1
    have hexp :
        ∑ x, μ x * (inWeight A w x + secondOutWeight A u x - outWeight A u x) =
          (∑ x, μ x * inWeight A w x) + (∑ x, μ x * secondOutWeight A u x) -
            (∑ x, μ x * outWeight A u x) := by
      simp_rw [mul_sub, mul_add]
      rw [sum_sub_distrib, sum_add_distrib]
    linarith
  · apply exists_ge_of_avg _ 2
    have hexp :
        ∑ x, μ x * (inWeight A w x + secondInWeight A w x +
            secondOutWeight A u x - outWeight A u x) =
          (∑ x, μ x * (inWeight A w x + secondInWeight A w x)) +
            (∑ x, μ x * secondOutWeight A u x) - (∑ x, μ x * outWeight A u x) := by
      have h1 : ∀ x : V,
          μ x * (inWeight A w x + secondInWeight A w x +
            secondOutWeight A u x - outWeight A u x) =
          μ x * (inWeight A w x + secondInWeight A w x) +
            μ x * secondOutWeight A u x - μ x * outWeight A u x := fun x => by ring
      simp_rw [h1]
      rw [sum_sub_distrib, sum_add_distrib]
    linarith

end
end LeanCH.Breakthroughs20261207.CirculationEntropy

/-- info: 'LeanCH.Breakthroughs20261207.CirculationEntropy.circulation_entropy_T1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.CirculationEntropy.circulation_entropy_T1

/-- info: 'LeanCH.Breakthroughs20261207.CirculationEntropy.circulation_entropy_T2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.CirculationEntropy.circulation_entropy_T2

/-- info: 'LeanCH.Breakthroughs20261207.CirculationEntropy.delta_in_le_two_tt_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.CirculationEntropy.delta_in_le_two_tt_deficit

/-- info: 'LeanCH.Breakthroughs20261207.CirculationEntropy.ttf_inreg_T1_and_SD4_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.CirculationEntropy.ttf_inreg_T1_and_SD4_closure
