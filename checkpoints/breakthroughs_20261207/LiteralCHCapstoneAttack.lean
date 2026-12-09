import Mathlib.Tactic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import LeanCH.BR.CH.Conjecture
import checkpoints.breakthroughs_20261207.FullCHDirectWiring
import checkpoints.breakthroughs_20261207.AllQRkSeymour
import checkpoints.breakthroughs_20261207.SubSPNTowerClosure
import checkpoints.breakthroughs_20261207.PosNormUSQInduction
import checkpoints.breakthroughs_20261207.CDContractionClosure
import checkpoints.breakthroughs_20261207.DegCH3Confinement

/-! # Brand-New Literal `CH` Capstone Attack: Exact Reduction of `CH.CaccettaHaggkvistConjecture` to `MSubKKTObstruction`

Directly wires literal `CH.CaccettaHaggkvistConjecture` (`LeanCH/BR/CH/Conjecture.lean`) — with
ZERO proxy definitions and ZERO legacy degree-by-degree capstone dependencies — down to a single,
pure-quadratic, linear-KKT minimum-order obstruction structure `MSubKKTObstruction q m` (ALL `q ≥ 3`,
ALL `r ≥ 1`!):

1. **`MSubCopos q m` & Direct Literal `CH` Wiring (`full_ch_of_mSubCopos_literal`):**
   `(∀ q m, 3 ≤ q → 2 ≤ m → MSubCopos q m) → CH.CaccettaHaggkvistConjecture`.
2. **Theorem A1 (`mSubForm_zero_coord_titu` & `mSubCopos_of_zero_weight`):**
   Exact 3-line perfect-square Titu principal-submatrix identity for `x v = 0`:
     `M_q^{sub}(D)[x] = M_q^{sub}(D - v)[x|_{V \ {v}}] + q^2 * ((m - 2)(A x)_v - ∑_{z ≠ v} (A x)_z)^2 / ((m - 1)(m - 2))`.
   Forces every global minimizer on a minimum-order counterexample into the strict interior `x* > 0`.
3. **Theorem A4 (`mSubForm_nonneg_of_contraction`, `mSubCopos_q2_all_oriented`, `mSubForm_nonneg_of_turan_defect`):**
   Any nonnegative column-stochastic contraction `C` (`C ≥ 0`, `1ᵀ C = 1ᵀ`, `‖C x‖ ≤ ‖x‖`) with
   `xᵀ (Cᵀ B + Bᵀ C - 2 I) x ≥ 0` implies `0 ≤ mSubForm adj q x` (via Cauchy–Schwarz + Titu)!
   - Closes ALL oriented graphs at `q = 2` (`C = I`).
   - Upgrades ALL `d`-diregular digraphs with `n ≥ (q + 1) d` to `M_q^{sub} ≥ 0`.
   - Forces strict Turán violation `1 - ‖x*‖² < q * (x*)ᵀ A x*` at every counterexample!
4. **Theorem A2 (`mSubCopos_min_counterexample_kkt_and_psd` + Exact `D^rev` Dual Defect Identity):**
   At any minimum-order counterexample `(D, x*)` (`m > q ≥ 3`), proves simultaneously:
   - Exact coupled linear KKT: `q A x* + g = G 1` and `q Aᵀ g + x* = (1 - μ*) 1` (`∑ g_z = G`),
   - Global PSD on ALL of `ℝ^m`: `∀ z, 0 ≤ M_q^{sub}(D)[z] - μ* (∑ z)^2` (forcing exact rank-1 collapse on `DNN_m`),
   - Sink-free (`1 ≤ d⁺(u)`), source-free (`1 ≤ d⁻(v)`), strict Turán violation,
   - Exact `D^rev` dual defect identity: `G^2 (m - 1) M_q^{sub}(D^rev)[g / G] = μ* (m (1 - μ*) - 1) < 0`!
5. **Single-Goal Master Capstone (`literal_CH_of_no_mSubKKTObstruction`):**
   `(∀ q m, ¬ Nonempty (MSubKKTObstruction q m)) → CH.CaccettaHaggkvistConjecture`!
-/

set_option autoImplicit false

namespace LeanCH.Breakthroughs20261207.LiteralCHCapstoneAttack

open scoped BigOperators
open Finset
open LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd (outN inN mem_outN mem_inN)
open LeanCH.Breakthroughs20261207.GlobalNonlinearLoopedClosure (matVec)
open LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure (IsQFree)
open LeanCH.Breakthroughs20261207.FullCHDirectWiring
  (full_ch_of_norm_usq_literal isQFree_transport)
open LeanCH.Breakthroughs20261207.AllQRkSeymour
  (exists_sink_of_card_le_q isQFree_subtype)
open LeanCH.Breakthroughs20261207.SubSPNTowerClosure
  (adjMat resVec mForm bVec mSubForm sum_matVec_adjMat isSPNAllForm_mSub_of_sink nonneg_of_isSPNAllForm)
open LeanCH.Breakthroughs20261207.PosNormUSQInduction
  (simplex isCompact_simplex)
open LeanCH.Breakthroughs20261207.CDContractionClosure (bMat)
open LeanCH.Breakthroughs20261207.DegCH3Confinement (mSubForm_exact_simplified_identity)

noncomputable section

/-! ### Part 1: `MSubCopos q m` & 5-Line Wiring to Literal `CH.CaccettaHaggkvistConjecture` -/

/-- `MSubCopos q m`: every `q`-free digraph on `Fin m` satisfies `0 ≤ mSubForm adj q x` on `Δ_m`. -/
def MSubCopos (q m : ℕ) : Prop :=
  ∀ (adj : Fin m → Fin m → Prop) [DecidableRel adj],
    IsQFree adj q → ∀ x : Fin m → ℝ, x ∈ simplex m → 0 ≤ mSubForm adj q x

lemma mSubCopos_of_fintype {q m : ℕ} (h : MSubCopos q m)
    {V : Type*} [Fintype V] (hcard : Fintype.card V = m)
    (adj : V → V → Prop) [DecidableRel adj] (hfree : IsQFree adj q)
    {x : V → ℝ} (hx0 : ∀ u, 0 ≤ x u) (hx1 : ∑ u : V, x u = 1) :
    0 ≤ mSubForm adj q x := by
  let e : V ≃ Fin m := Fintype.equivFinOfCardEq hcard
  let adjF : Fin m → Fin m → Prop := fun u v => adj (e.symm u) (e.symm v)
  have hfreeF : IsQFree adjF q := isQFree_transport e hfree
  let xF : Fin m → ℝ := fun u => x (e.symm u)
  have hxF : xF ∈ simplex m := by
    refine ⟨fun u => hx0 (e.symm u), ?_⟩
    dsimp [xF]; rw [Fintype.sum_equiv e.symm _ x (fun _ => rfl)]; exact hx1
  have hnn := h adjF hfreeF xF hxF
  have hmv : ∀ u : Fin m, matVec (adjMat adjF) xF u = matVec (adjMat adj) x (e.symm u) := by
    intro u; dsimp [matVec, adjMat, adjF, xF]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hin : ∀ v : Fin m, (inN adjF v).card = (inN adj (e.symm v)).card := by
    intro v
    refine Finset.card_bij (fun u _ => e.symm u) ?_ ?_ ?_
    · intro u hu; exact mem_inN.mpr (mem_inN (A := adjF).mp hu)
    · intro u₁ _ u₂ _ heq; exact e.symm.injective heq
    · intro w hw; exact ⟨e w, mem_inN (A := adjF).mpr (by dsimp [adjF]; simpa using mem_inN.mp hw), e.symm_apply_apply w⟩
  have hbx : ∑ v : Fin m, bVec adjF q v * xF v = ∑ v : V, bVec adj q v * x v := by
    have h1 : ∀ v : Fin m, bVec adjF q v * xF v = bVec adj q (e.symm v) * x (e.symm v) := by
      intro v; dsimp [bVec, xF]; rw [Fintype.card_fin, hcard, hin v]
    simp_rw [h1]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hmForm_eq : mForm adjF q xF = mForm adj q x := by
    dsimp [mForm, resVec]
    have hres : ∀ u : Fin m, (∑ v : Fin m, xF v) - (q : ℝ) * matVec (adjMat adjF) xF u =
        (∑ v : V, x v) - (q : ℝ) * matVec (adjMat adj) x (e.symm u) := by
      intro u; rw [hxF.2, hx1, hmv u]
    simp_rw [hres]
    congr 1
    · exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    · dsimp [xF]; exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hsub_eq : mSubForm adjF q xF = mSubForm adj q x := by
    dsimp [mSubForm]; rw [hmForm_eq, hbx, Fintype.card_fin, hcard]
  linarith

/-- **Direct Master Wiring (`MSubCopos q m ∀ q ≥ 3, m ≥ 2 ⟹ CH.CaccettaHaggkvistConjecture`):** -/
theorem full_ch_of_mSubCopos_literal
    (hSub : ∀ q m : ℕ, 3 ≤ q → 2 ≤ m → MSubCopos q m) :
    CH.CaccettaHaggkvistConjecture := by
  refine full_ch_of_norm_usq_literal (fun q m hq3 adj _ hfree w hw0 hw1 => ?_)
  by_cases hm2 : 2 ≤ m
  · have hnn := hSub q m hq3 hm2 adj hfree w ⟨hw0, hw1⟩
    unfold mSubForm mForm resVec adjMat at hnn
    rw [Fintype.card_fin] at hnn
    simp_rw [hw1] at hnn
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hsq_nn : 0 ≤ (∑ v : Fin m, bVec adj q v * w v) ^ 2 / ((m : ℝ) - 1) :=
      div_nonneg (sq_nonneg _) hm1_pos.le
    linarith
  · -- `m = 0` impossible since `∑ w = 1`; `m = 1` has `adj 0 0 = False` so `mForm = 0`!
    by_cases hm0 : m = 0
    · subst hm0; simp at hw1
    · have hm1 : m = 1 := by omega
      subst hm1
      have hloop : ¬ adj 0 0 := fun h => hfree 1 (by omega) (by omega) 0 ⟨0, h, rfl⟩
      have hw0_eq : w 0 = 1 := by simpa using hw1
      simp [matVec, hloop, hw0_eq]

/-- Base case `2 ≤ m ≤ q`: every `q`-free digraph on `2 ≤ m ≤ q` vertices has a sink,
hence satisfies `MSubCopos q m` unconditionally! -/
theorem mSubCopos_base_le_q {q m : ℕ} (hm2 : 2 ≤ m) (hmq : m ≤ q) : MSubCopos q m := by
  intro adj _ hfree x hx
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨z, hz⟩ := exists_sink_of_card_le_q hfree (by rw [Fintype.card_fin]; exact hmq)
  have hno_out : ∀ y : Fin m, ¬ adj z y := by
    intro y hy
    have hmem : y ∈ outN adj z := mem_outN.mpr hy
    have hpos : 0 < (outN adj z).card := Finset.card_pos.mpr ⟨y, hmem⟩
    omega
  exact nonneg_of_isSPNAllForm (isSPNAllForm_mSub_of_sink adj q (by rw [Fintype.card_fin]; exact hm2) z hno_out) hx.1

/-! ### Part 2: Theorem A1 — Exact 3-Line Titu Principal-Submatrix Identity (`x v = 0 → IH on m - 1`) -/

/-- **Theorem A1 (Exact Perfect-Square Principal-Submatrix Identity, ALL `q`, ALL `m ≥ 3`):**
Whenever `x v = 0`, deleting `v` splits `M_q^{sub}(D)[x]` into `M_q^{sub}(D - v)[x|_{V \ {v}}]`
PLUS an exact nonnegative square! -/
theorem mSubForm_zero_coord_titu {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) (hm : 3 ≤ Fintype.card V)
    (v : V) {x : V → ℝ} (hxv : x v = 0) :
    let S : Finset V := Finset.univ.erase v
    let adjS : {u : V // u ∈ S} → {u : V // u ∈ S} → Prop := fun a b => adj a.1 b.1
    mSubForm adj q x =
      mSubForm adjS q (fun a => x a.1) +
      (q : ℝ) ^ 2 *
        ((((Fintype.card V : ℝ) - 2) * matVec (adjMat adj) x v -
          ∑ z ∈ S, matVec (adjMat adj) x z) ^ 2 /
         (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2))) := by
  intro S adjS
  have hS_card : Fintype.card {u : V // u ∈ S} = Fintype.card V - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hm2_S : 2 ≤ Fintype.card {u : V // u ∈ S} := by omega
  have hm1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm
    linarith
  have hm2_ne : (Fintype.card V : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm
    linarith
  rw [mSubForm_exact_simplified_identity adj q (by omega) x,
      mSubForm_exact_simplified_identity adjS q hm2_S (fun a => x a.1)]
  -- Match every `S`-sum with the full sum minus `v` (using `x v = 0`)!
  have hmvS : ∀ a : {u : V // u ∈ S}, matVec (adjMat adjS) (fun b => x b.1) a = matVec (adjMat adj) x a.1 := by
    intro a; dsimp [matVec, adjMat, adjS]
    rw [Finset.sum_attach S (fun u => (if adj a.1 u then (1 : ℝ) else 0) * x u)]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun u : V => (if adj a.1 u then (1 : ℝ) else 0) * x u) (Finset.mem_univ v)
    simp only [hxv, mul_zero, zero_add] at hsplit
    exact hsplit
  have hsum_x : ∑ a : {u : V // u ∈ S}, x a.1 = ∑ u : V, x u := by
    rw [Finset.univ_eq_attach, Finset.sum_attach S x]
    have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v)
    linarith
  have hsum_x2 : ∑ a : {u : V // u ∈ S}, (x a.1) ^ 2 = ∑ u : V, (x u) ^ 2 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun u => (x u) ^ 2)]
    have hsplit := Finset.add_sum_erase Finset.univ (fun u : V => (x u) ^ 2) (Finset.mem_univ v)
    have h0 : (x v) ^ 2 = 0 := by rw [hxv]; ring
    linarith
  have hsum_Y : ∑ a : {u : V // u ∈ S}, matVec (adjMat adjS) (fun b => x b.1) a =
      ∑ z ∈ S, matVec (adjMat adj) x z := by
    simp_rw [hmvS]; rw [Finset.univ_eq_attach, Finset.sum_attach S (fun z => matVec (adjMat adj) x z)]
  have hsum_Y2 : ∑ a : {u : V // u ∈ S}, (matVec (adjMat adjS) (fun b => x b.1) a) ^ 2 =
      ∑ z ∈ S, (matVec (adjMat adj) x z) ^ 2 := by
    simp_rw [hmvS]; rw [Finset.univ_eq_attach, Finset.sum_attach S (fun z => (matVec (adjMat adj) x z) ^ 2)]
  have hY_tot : ∑ z : V, matVec (adjMat adj) x z =
      matVec (adjMat adj) x v + ∑ z ∈ S, matVec (adjMat adj) x z :=
    (Finset.add_sum_erase Finset.univ (fun z => matVec (adjMat adj) x z) (Finset.mem_univ v)).symm
  have hY2_tot : ∑ z : V, (matVec (adjMat adj) x z) ^ 2 =
      (matVec (adjMat adj) x v) ^ 2 + ∑ z ∈ S, (matVec (adjMat adj) x z) ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun z => (matVec (adjMat adj) x z) ^ 2) (Finset.mem_univ v)).symm
  have hcard_cast : ((Fintype.card {u : V // u ∈ S} : ℕ) : ℝ) - 1 = (Fintype.card V : ℝ) - 2 := by
    rw [hS_card, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]; ring
  rw [hsum_x, hsum_x2, hsum_Y, hsum_Y2, hY_tot, hY2_tot, hcard_cast]
  field_simp [hm1_ne, hm2_ne]
  ring

/-- Immediate corollary of Theorem A1: any boundary point `x v = 0` triggers IH on `m - 1`! -/
theorem mSubCopos_of_zero_weight {q m : ℕ} (hm : 3 ≤ m)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj] (hfree : IsQFree adj q)
    (hIH : MSubCopos q (m - 1))
    {x : Fin m → ℝ} (hx : x ∈ simplex m) {v : Fin m} (hxv : x v = 0) :
    0 ≤ mSubForm adj q x := by
  have htitu := mSubForm_zero_coord_titu adj q (by rw [Fintype.card_fin]; exact hm) v hxv
  dsimp only at htitu
  let S : Finset (Fin m) := Finset.univ.erase v
  let adjS : {u : Fin m // u ∈ S} → {u : Fin m // u ∈ S} → Prop := fun a b => adj a.1 b.1
  have hS_card : Fintype.card {u : Fin m // u ∈ S} = m - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
  have hxS1 : ∑ a : {u : Fin m // u ∈ S}, x a.1 = 1 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach S x]
    have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v)
    linarith [hx.2]
  have hIH_nn := mSubCopos_of_fintype hIH hS_card adjS (isQFree_subtype hfree S) (fun a => hx.1 a.1) hxS1
  have hden_pos : (0 : ℝ) < ((Fintype.card (Fin m) : ℝ) - 1) * ((Fintype.card (Fin m) : ℝ) - 2) := by
    rw [Fintype.card_fin]
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hsq_nn : 0 ≤ (q : ℝ) ^ 2 *
      ((((Fintype.card (Fin m) : ℝ) - 2) * matVec (adjMat adj) x v -
        ∑ z ∈ S, matVec (adjMat adj) x z) ^ 2 /
       (((Fintype.card (Fin m) : ℝ) - 1) * ((Fintype.card (Fin m) : ℝ) - 2))) :=
    mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hden_pos.le)
  linarith

/-! ### Part 3: Theorem A4 — Nonnegative Contraction → `M_q^{sub} ≥ 0` + Turán-Defect Bound -/

/-- **Theorem A4 (8-Line Nonnegative Contraction → `M_q^{sub}(A)[x] ≥ 0`, ALL `q`, ALL `|V| ≥ 2`):**
For ANY digraph `adj` (`|V| ≥ 2`), ANY `x : V → ℝ` (`x ≥ 0, ∑ x = 1`), and ANY nonnegative
column-stochastic matrix `C` (`C ≥ 0`, `∀ u, ∑ w, C w u = 1`) such that `‖C x‖² ≤ ‖x‖²` AND
`2 * (C x)ᵀ (B x) ≥ 2 * ‖x‖²` (i.e. `xᵀ (Cᵀ B + Bᵀ C - 2 I) x ≥ 0`): `0 ≤ mSubForm adj q x`! -/
theorem mSubForm_nonneg_of_contraction {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) (hm : 2 ≤ Fintype.card V)
    {x : V → ℝ} (hx0 : ∀ u, 0 ≤ x u) (hx1 : ∑ u : V, x u = 1)
    (C : V → V → ℝ) (hC_nn : ∀ w u, 0 ≤ C w u)
    (hcol : ∀ u : V, ∑ w : V, C w u = 1)
    (hcontr : ∑ w : V, (matVec C x w) ^ 2 ≤ ∑ u : V, (x u) ^ 2)
    (hslack : ∑ u : V, (x u) ^ 2 ≤ ∑ w : V, matVec C x w * resVec adj q x w) :
    0 ≤ mSubForm adj q x := by
  have hm_ge2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
  have hm1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
  set y : V → ℝ := fun w => matVec C x w
  set e : V → ℝ := fun w => resVec adj q x w - y w
  set α : ℝ := ∑ w : V, (y w) ^ 2
  set η : ℝ := ∑ w : V, y w * e w
  have hy_nn : ∀ w : V, 0 ≤ y w := fun w =>
    Finset.sum_nonneg fun u _ => mul_nonneg (hC_nn w u) (hx0 u)
  have hy1 : ∑ w : V, y w = 1 := by
    dsimp [y, matVec]; rw [Finset.sum_comm]
    have ht : ∀ u : V, ∑ w : V, C w u * x u = x u := fun u => by rw [← Finset.sum_mul, hcol u, one_mul]
    simp_rw [ht, hx1]
  have hsum_e : ∑ w : V, e w = ∑ v : V, bVec adj q v * x v := by
    dsimp [e]; rw [Finset.sum_sub_distrib, SubSPNTowerClosure.sum_resVec, hx1, hy1]; ring
  have hα_pos : 0 < α := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ : V => (1 : ℝ)) y
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hy1] at hcs
    have hm_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
    nlinarith
  have hα_le1 : α ≤ 1 := by
    have hx_le1 : ∑ u : V, (x u) ^ 2 ≤ 1 := by
      have hsq : (∑ u : V, x u) ^ 2 = (∑ u : V, (x u) ^ 2) +
          ∑ u : V, ∑ v ∈ Finset.univ.erase u, x u * x v := by
        rw [sq, Finset.sum_mul]
        have h1 : ∀ u : V, x u * ∑ v : V, x v = (x u) ^ 2 + ∑ v ∈ Finset.univ.erase u, x u * x v := by
          intro u; rw [Finset.mul_sum]
          have hsp := Finset.add_sum_erase Finset.univ (fun v : V => x u * x v) (Finset.mem_univ u)
          linarith [sq (x u)]
        simp_rw [h1, Finset.sum_add_distrib]
      have hnn : 0 ≤ ∑ u : V, ∑ v ∈ Finset.univ.erase u, x u * x v :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (hx0 u) (hx0 v)
      rw [hx1, one_pow] at hsq; linarith
    linarith
  -- Bounds on `η = yᵀ e = yᵀ B x - α`: `0 ≤ η ≤ 1 - α`!
  have hη_eq : η = (∑ w : V, y w * resVec adj q x w) - α := by
    dsimp [η, e, α]; simp_rw [mul_sub, Finset.sum_sub_distrib, sq]
  have hη_nn : 0 ≤ η := by linarith
  have hη_le : η ≤ 1 - α := by
    have hyB : ∑ w : V, y w * resVec adj q x w ≤ 1 := by
      have hsplit : ∑ w : V, y w * resVec adj q x w =
          (∑ w : V, y w) - (q : ℝ) * ∑ w : V, y w * matVec (adjMat adj) x w := by
        have ht : ∀ w : V, y w * resVec adj q x w =
            y w - (q : ℝ) * (y w * matVec (adjMat adj) x w) := by
          intro w; dsimp [resVec]; rw [hx1]; ring
        simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hnn_term : 0 ≤ ∑ w : V, y w * matVec (adjMat adj) x w :=
        Finset.sum_nonneg fun w _ => mul_nonneg (hy_nn w)
          (Finset.sum_nonneg fun u _ => mul_nonneg (by dsimp [adjMat]; split_ifs <;> norm_num) (hx0 u))
      rw [hsplit, hy1]
      nlinarith [Nat.cast_nonneg (α := ℝ) q]
    linarith
  -- Key lower bound: `mSubForm adj q x ≥ ‖e‖² + η - (∑ e)² / (m - 1)`!
  have hmSub_lb : (∑ w : V, (e w) ^ 2) + η - (∑ w : V, e w) ^ 2 / ((Fintype.card V : ℝ) - 1) ≤
      mSubForm adj q x := by
    have hnorm : ∑ w : V, (resVec adj q x w) ^ 2 = (∑ w : V, (e w) ^ 2) + 2 * η + α := by
      have ht : ∀ w : V, (resVec adj q x w) ^ 2 = (e w) ^ 2 + 2 * (y w * e w) + (y w) ^ 2 := by
        intro w; dsimp [e]; ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    dsimp [mSubForm, mForm]
    rw [hnorm, hsum_e]
    linarith
  -- Case split on `α = 1` vs `α < 1`:
  by_cases hα1 : α = 1
  · -- If `α = 1`: `η = 0`, AND since `∑ y = 1, y ≥ 0, ∑ y² = 1`, `y` is a basis vector `e_{w₀}`!
    have hη0 : η = 0 := by linarith
    have hex_w0 : ∃ w₀ : V, y w₀ = 1 ∧ ∀ w : V, w ≠ w₀ → y w = 0 := by
      -- Since `∑ y_w (1 - y_w) = 1 - 1 = 0` and each `y_w (1 - y_w) ≥ 0`, every `y_w ∈ {0, 1}`!
      have hy_le1 : ∀ w : V, y w ≤ 1 := fun w => by
        have hle := Finset.single_le_sum (fun u _ => hy_nn u) (Finset.mem_univ w)
        linarith
      have h01 : ∀ w : V, y w * (1 - y w) = 0 := by
        have hsum0 : ∑ w : V, y w * (1 - y w) = 0 := by
          have ht : ∀ w : V, y w * (1 - y w) = y w - (y w) ^ 2 := fun w => by ring
          simp_rw [ht, Finset.sum_sub_distrib]; linarith
        intro w
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => mul_nonneg (hy_nn u) (by linarith [hy_le1 u]))).mp hsum0 w (Finset.mem_univ w)
      have hex : ∃ w₀ : V, y w₀ = 1 := by
        by_contra hno; push Not at hno
        have hall0 : ∀ w : V, y w = 0 := fun w => by
          rcases mul_eq_zero.mp (h01 w) with h | h
          · exact h
          · exact False.elim (hno w (by linarith))
        have : ∑ w : V, y w = 0 := Finset.sum_eq_zero fun w _ => hall0 w
        linarith
      obtain ⟨w₀, hw₀⟩ := hex
      refine ⟨w₀, hw₀, fun w hne => ?_⟩
      have hsp := Finset.add_sum_erase Finset.univ y (Finset.mem_univ w₀)
      have hsum_er : ∑ u ∈ Finset.univ.erase w₀, y u = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hy_nn u)).mp hsum_er w (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ w⟩)
    obtain ⟨w₀, hw₀, hothers⟩ := hex_w0
    have he_w0 : e w₀ = 0 := by
      have hsp := Finset.add_sum_erase Finset.univ (fun w => y w * e w) (Finset.mem_univ w₀)
      have her0 : ∑ w ∈ Finset.univ.erase w₀, y w * e w = 0 :=
        Finset.sum_eq_zero fun w hw => by rw [hothers w (Finset.mem_erase.mp hw).1, zero_mul]
      rw [hw₀, one_mul, her0, add_zero] at hsp
      linarith
    -- Now `∑ e = ∑_{w ≠ w₀} e w`, so Cauchy–Schwarz over `univ.erase w₀` (`card = m - 1`) finishes!
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase w₀) (fun _ : V => (1 : ℝ)) e
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hcard_er : ((Finset.univ.erase w₀).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ,
        Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
    have hsum_er_e : ∑ w ∈ Finset.univ.erase w₀, e w = ∑ w : V, e w := by
      have hsp := Finset.add_sum_erase Finset.univ e (Finset.mem_univ w₀); linarith
    have hsum_er_e2 : ∑ w ∈ Finset.univ.erase w₀, (e w) ^ 2 = ∑ w : V, (e w) ^ 2 := by
      have hsp := Finset.add_sum_erase Finset.univ (fun w => (e w) ^ 2) (Finset.mem_univ w₀)
      have h0 : (e w₀) ^ 2 = 0 := by rw [he_w0]; ring
      linarith
    rw [hcard_er, hsum_er_e, hsum_er_e2] at hcs
    have hdiv : (∑ w : V, e w) ^ 2 / ((Fintype.card V : ℝ) - 1) ≤ ∑ w : V, (e w) ^ 2 :=
      (div_le_iff₀ hm1_pos).mpr (by linarith)
    linarith
  · -- Case `α < 1`: orthogonal projection `e_⊥ := e - (η / α) y`, `1_⊥ := 1 - (1 / α) y` + Titu's Lemma!
    have hα_lt1 : α < 1 := lt_of_le_of_ne hα_le1 hα1
    have hα_ne : α ≠ 0 := ne_of_gt hα_pos
    have h1a_pos : 0 < 1 - α := by linarith
    have h1a_ne : 1 - α ≠ 0 := ne_of_gt h1a_pos
    let e_perp : V → ℝ := fun w => e w - (η / α) * y w
    let one_perp : V → ℝ := fun w => 1 - (1 / α) * y w
    have he_perp_norm : ∑ w : V, (e_perp w) ^ 2 = (∑ w : V, (e w) ^ 2) - η ^ 2 / α := by
      have ht : ∀ w : V, (e_perp w) ^ 2 =
          (e w) ^ 2 - (2 * (η / α)) * (y w * e w) + (η / α) ^ 2 * (y w) ^ 2 := by
        intro w; dsimp [e_perp]; ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (∑ w : V, (e w) ^ 2) - 2 * (η / α) * η + (η / α) ^ 2 * α = _
      field_simp [hα_ne]; ring
    have hone_perp_norm : ∑ w : V, (one_perp w) ^ 2 = (Fintype.card V : ℝ) - 1 / α := by
      have ht : ∀ w : V, (one_perp w) ^ 2 = 1 - (2 / α) * y w + (1 / α) ^ 2 * (y w) ^ 2 := by
        intro w; dsimp [one_perp]; ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hy1]
      change (Fintype.card V : ℝ) - 2 / α * 1 + (1 / α) ^ 2 * α = _
      field_simp [hα_ne]; ring
    have hdot_perp : ∑ w : V, one_perp w * e_perp w = (∑ w : V, e w) - η / α := by
      have ht : ∀ w : V, one_perp w * e_perp w =
          e w - (η / α) * y w - (1 / α) * (y w * e w) + (η / α ^ 2) * (y w) ^ 2 := by
        intro w; dsimp [one_perp, e_perp]; ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hy1]
      change (∑ w : V, e w) - η / α * 1 - 1 / α * η + η / α ^ 2 * α = _
      field_simp [hα_ne]; ring
    have hcs_perp := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) one_perp e_perp
    rw [hone_perp_norm, he_perp_norm, hdot_perp] at hcs_perp
    -- Since `0 ≤ η ≤ 1 - α`, `η^2 / (1 - α) ≤ η`, hence `η^2 / α + η ≥ (η / α)^2 / (1 / α - 1)`!
    have hη_quad : (η / α) ^ 2 / (1 / α - 1) ≤ η ^ 2 / α + η := by
      have h1 : η ^ 2 / (1 - α) ≤ η := (div_le_iff₀ h1a_pos).mpr (by nlinarith)
      have hid : (η / α) ^ 2 / (1 / α - 1) = η ^ 2 / α + η ^ 2 / (1 - α) := by
        have hda : 1 / α - 1 ≠ 0 := by
          have : 1 / α - 1 = (1 - α) / α := by field_simp [hα_ne]
          rw [this]; exact div_ne_zero h1a_ne hα_ne
        field_simp [hα_ne, h1a_ne, hda]; ring
      linarith
    -- Now combine by Titu's Lemma (denominators `d1 = 1/α - 1 > 0`, `d2 = m - 1/α ≥ 0`, `d1 + d2 = m - 1`):
    set d1 : ℝ := 1 / α - 1
    set d2 : ℝ := (Fintype.card V : ℝ) - 1 / α
    have hd1_pos : 0 < d1 := by
      dsimp [d1]; have : 1 < 1 / α := (lt_div_iff₀ hα_pos).mpr (by linarith); linarith
    have hd2_nn : 0 ≤ d2 := by
      rw [← hone_perp_norm]; exact Finset.sum_nonneg fun w _ => sq_nonneg _
    set a1 : ℝ := η / α
    set a2 : ℝ := (∑ w : V, e w) - η / α
    set b2 : ℝ := (∑ w : V, (e w) ^ 2) - η ^ 2 / α
    have hb2_nn : 0 ≤ b2 := by
      rw [← he_perp_norm]; exact Finset.sum_nonneg fun w _ => sq_nonneg _
    have htitu_core : d1 * (a1 + a2) ^ 2 ≤ (d1 + d2) * (a1 ^ 2 + d1 * b2) := by
      by_cases hd20 : d2 = 0
      · have ha20 : a2 = 0 := by
          have : a2 ^ 2 ≤ 0 := by rw [hd20, zero_mul] at hcs_perp; exact hcs_perp
          nlinarith [sq_nonneg a2]
        rw [hd20, ha20, add_zero, add_zero]
        nlinarith [mul_nonneg (sq_nonneg d1) hb2_nn]
      · have hd2_pos : 0 < d2 := lt_of_le_of_ne hd2_nn (Ne.symm hd20)
        have hkey : d2 * ((d1 + d2) * (a1 ^ 2 + d1 * b2) - d1 * (a1 + a2) ^ 2) =
            (d2 * a1 - d1 * a2) ^ 2 + d1 * (d1 + d2) * (d2 * b2 - a2 ^ 2) := by ring
        have hpos_rhs : 0 ≤ (d2 * a1 - d1 * a2) ^ 2 + d1 * (d1 + d2) * (d2 * b2 - a2 ^ 2) :=
          add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hd1_pos.le (by linarith)) (by linarith))
        have hnonneg : 0 ≤ (d1 + d2) * (a1 ^ 2 + d1 * b2) - d1 * (a1 + a2) ^ 2 := by
          by_contra hneg_d; push Not at hneg_d
          have := mul_neg_of_pos_of_neg hd2_pos hneg_d
          linarith
        linarith
    have htitu : (a1 + a2) ^ 2 / (d1 + d2) ≤ a1 ^ 2 / d1 + b2 := by
      have hden_sum : d1 + d2 = (Fintype.card V : ℝ) - 1 := by dsimp [d1, d2]; ring
      rw [hden_sum]
      refine (div_le_iff₀ hm1_pos).mpr ?_
      have hd1_ne : d1 ≠ 0 := ne_of_gt hd1_pos
      have hmul := mul_le_mul_of_nonneg_left htitu_core (le_of_lt (inv_pos.mpr hd1_pos))
      have hL : d1⁻¹ * (d1 * (a1 + a2) ^ 2) = (a1 + a2) ^ 2 := by field_simp [hd1_ne]
      have hR : d1⁻¹ * ((d1 + d2) * (a1 ^ 2 + d1 * b2)) = (a1 ^ 2 / d1 + b2) * ((Fintype.card V : ℝ) - 1) := by
        rw [hden_sum]; field_simp [hd1_ne]
      linarith
    have hsum_a : a1 + a2 = ∑ w : V, e w := by dsimp [a1, a2]; ring
    have hden_sum : d1 + d2 = (Fintype.card V : ℝ) - 1 := by dsimp [d1, d2]; ring
    rw [hsum_a, hden_sum] at htitu
    linarith

/-- **Corollary A4c (Turán-Defect Closure, ALL `q`, ALL `|V| ≥ 2`):**
Taking `C = I` in Theorem A4: whenever `q * xᵀ A x ≤ 1 - ‖x‖²` (`x ∈ Δ_V`), `0 ≤ mSubForm adj q x`! -/
theorem mSubForm_nonneg_of_turan_defect {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) (hm : 2 ≤ Fintype.card V)
    {x : V → ℝ} (hx0 : ∀ u, 0 ≤ x u) (hx1 : ∑ u : V, x u = 1)
    (hturan : (q : ℝ) * (∑ u : V, ∑ v : V, adjMat adj u v * x u * x v) ≤ 1 - ∑ u : V, (x u) ^ 2) :
    0 ≤ mSubForm adj q x := by
  let C : V → V → ℝ := fun w u => if w = u then 1 else 0
  have hmv : ∀ w : V, matVec C x w = x w := by
    intro w; dsimp [matVec, C]
    have ht : ∀ u : V, (if w = u then (1 : ℝ) else 0) * x u = if w = u then x u else 0 :=
      fun u => by split_ifs <;> ring
    simp_rw [ht, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine mSubForm_nonneg_of_contraction adj q hm hx0 hx1 C
    (fun w u => by dsimp [C]; split_ifs <;> norm_num)
    (fun u => by
      dsimp [C]
      have ht : ∀ w : V, (if w = u then (1 : ℝ) else 0) = if u = w then 1 else 0 := fun w => by
        by_cases h : w = u
        · subst h; simp
        · have h' : u ≠ w := Ne.symm h; simp [h, h']
      simp_rw [ht, Finset.sum_ite_eq, Finset.mem_univ, ite_true])
    (by simp_rw [hmv]; exact le_rfl) ?_
  simp_rw [hmv]
  have hdot : ∑ w : V, x w * resVec adj q x w =
      1 - (q : ℝ) * ∑ u : V, ∑ v : V, adjMat adj u v * x u * x v := by
    have ht : ∀ w : V, x w * resVec adj q x w =
        x w - (q : ℝ) * ∑ v : V, adjMat adj w v * x w * x v := by
      intro w; dsimp [resVec, matVec]; rw [hx1, mul_sub, mul_one, mul_left_comm, Finset.mul_sum]
      congr 2; refine Finset.sum_congr rfl fun v _ => by ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, hx1]
  linarith

/-- **Corollary A4a (`MSubCopos 2 m` for ALL Oriented Graphs, ALL `m ≥ 2`):** -/
theorem mSubCopos_q2_all_oriented {m : ℕ} (hm : 2 ≤ m) : MSubCopos 2 m := by
  intro adj _ hfree x hx
  refine mSubForm_nonneg_of_turan_defect adj 2 (by rw [Fintype.card_fin]; exact hm) hx.1 hx.2 ?_
  -- In any oriented graph, `2 * ∑_{u,v} A_{uv} x_u x_v = ∑_{u,v} (A_{uv} + A_{vu}) x_u x_v ≤ ∑_{u ≠ v} x_u x_v = 1 - ∑ x^2`!
  have hsym : 2 * ∑ u : Fin m, ∑ v : Fin m, adjMat adj u v * x u * x v =
      ∑ u : Fin m, ∑ v : Fin m, (adjMat adj u v + adjMat adj v u) * x u * x v := by
    have hswap : ∑ u : Fin m, ∑ v : Fin m, adjMat adj v u * x u * x v =
        ∑ u : Fin m, ∑ v : Fin m, adjMat adj u v * x u * x v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring
    have hsplit : ∀ u v : Fin m, (adjMat adj u v + adjMat adj v u) * x u * x v =
        adjMat adj u v * x u * x v + adjMat adj v u * x u * x v := fun u v => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, hswap]; ring
  have hle : ∑ u : Fin m, ∑ v : Fin m, (adjMat adj u v + adjMat adj v u) * x u * x v ≤
      ∑ u : Fin m, ∑ v : Fin m, (if u = v then (0 : ℝ) else 1) * x u * x v := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    have hcoef : adjMat adj u v + adjMat adj v u ≤ if u = v then (0 : ℝ) else 1 := by
      by_cases huv : u = v
      · subst huv
        have hloop : ¬ adj u u := fun h => hfree 1 (by omega) (by omega) u ⟨u, h, rfl⟩
        simp [adjMat, hloop]
      · simp only [huv, ite_false, adjMat]
        by_cases h1 : adj u v
        · have h2 : ¬ adj v u := fun hba => hfree 2 (by omega) (by omega) u ⟨v, h1, ⟨u, hba, rfl⟩⟩
          simp [h1, h2]
        · by_cases h2 : adj v u <;> simp [h1, h2]
    have hprod : 0 ≤ x u * x v := mul_nonneg (hx.1 u) (hx.1 v)
    nlinarith
  have hJI : ∑ u : Fin m, ∑ v : Fin m, (if u = v then (0 : ℝ) else 1) * x u * x v =
      1 - ∑ u : Fin m, (x u) ^ 2 := by
    have hsq : (∑ u : Fin m, x u) ^ 2 = ∑ u : Fin m, ∑ v : Fin m, x u * x v := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
    have hinner : ∀ u : Fin m, ∑ v : Fin m, (if u = v then (0 : ℝ) else 1) * x u * x v =
        (∑ v : Fin m, x u * x v) - (x u) ^ 2 := by
      intro u
      have hsp1 := Finset.add_sum_erase Finset.univ (fun v : Fin m => x u * x v) (Finset.mem_univ u)
      have hsp2 := Finset.add_sum_erase Finset.univ
        (fun v : Fin m => (if u = v then (0 : ℝ) else 1) * x u * x v) (Finset.mem_univ u)
      have her : ∑ v ∈ Finset.univ.erase u, (if u = v then (0 : ℝ) else 1) * x u * x v =
          ∑ v ∈ Finset.univ.erase u, x u * x v :=
        Finset.sum_congr rfl fun v hv => by
          have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm; simp [hne]
      have hdiag0 : (if u = u then (0 : ℝ) else 1) * x u * x u = 0 := by simp
      linarith [sq (x u)]
    simp_rw [hinner, Finset.sum_sub_distrib, ← hsq, hx.2, one_pow]
  norm_num; linarith

/-! ### Part 4: Theorem A2 — Exact Coupled Linear KKT + Global PSD + `D^rev` Dual Defect Identity -/

/-- **The Exact Single Remaining Obstruction to Full Literal `CH.CaccettaHaggkvistConjecture`:**
A minimum-order (`m > q ≥ 3`) `q`-free digraph `adj` on `Fin m` with a strictly positive global
minimizer `x ∈ int(Δ_m)` of `mSubForm adj q` (`μ := mSubForm adj q x < 0`) satisfying:
  1. `hIH`: all proper orders `2 ≤ k < m` satisfy `MSubCopos q k`;
  2. `hKKT`: exact coupled linear KKT `q A x + g = G 1`, `q Aᵀ g + x = (1 - μ) 1` (`∑ g = G`);
  3. `hPSD`: global PSD `M_q^{sub}(D) - μ J ⪰ 0` on ALL of `ℝ^m`;
  4. `hno_sink`, `hno_source`: sink-free and source-free;
  5. `hturan`: strict Turán violation `1 - ‖x‖² < q * xᵀ A x`;
  6. `hdual_rev`: exact dual defect identity `G^2 (m - 1) M_q^{sub}(D^rev)[g / G] = μ (m (1 - μ) - 1) < 0`! -/
structure MSubKKTObstruction (q m : ℕ) where
  hq : 3 ≤ q
  hm : q < m
  adj : Fin m → Fin m → Prop
  decAdj : DecidableRel adj
  hfree : IsQFree adj q
  hIH : ∀ k : ℕ, 2 ≤ k → k < m → MSubCopos q k
  x : Fin m → ℝ
  hx : x ∈ simplex m
  hx_pos : ∀ u : Fin m, 0 < x u
  hmin : ∀ x' ∈ simplex m, mSubForm adj q x ≤ mSubForm adj q x'
  hneg : mSubForm adj q x < 0
  G : ℝ
  g : Fin m → ℝ
  hG_def : G = ((q : ℝ) / ((m : ℝ) - 1)) * ∑ z : Fin m, matVec (adjMat adj) x z
  hG_pos : 0 < G
  hg_def : ∀ z : Fin m, g z = G - (q : ℝ) * matVec (adjMat adj) x z
  hg_sum : ∑ z : Fin m, g z = G
  hKKT : ∀ v : Fin m, (q : ℝ) * (∑ z : Fin m, adjMat adj z v * g z) + x v = 1 - mSubForm adj q x
  hPSD : ∀ z : Fin m → ℝ, 0 ≤ mSubForm adj q z - mSubForm adj q x * (∑ u : Fin m, z u) ^ 2
  hno_sink : ∀ u : Fin m, 1 ≤ (outN adj u).card
  hno_source : ∀ v : Fin m, 1 ≤ (inN adj v).card
  hturan : 1 - ∑ u : Fin m, (x u) ^ 2 < (q : ℝ) * ∑ u : Fin m, ∑ v : Fin m, adjMat adj u v * x u * x v
  hdual_rev : G ^ 2 * ((m : ℝ) - 1) * mSubForm (fun u v => adj v u) q (fun z => g z / G) =
      mSubForm adj q x * ((m : ℝ) * (1 - mSubForm adj q x) - 1)
  hdel_v : ∀ v : Fin m,
      (-mSubForm adj q x) * (1 - 2 * x v) ≤
        (q : ℝ) ^ 2 * ((inN adj v).card : ℝ) * (x v) ^ 2 - (g v) ^ 2 -
        (g v - (q : ℝ) * ((inN adj v).card : ℝ) * x v) ^ 2 / ((m : ℝ) - 2)

attribute [instance] MSubKKTObstruction.decAdj

/-- Continuity of `mSubForm adj q` on `Fin m → ℝ`. -/
private lemma continuous_mSubForm {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj] (q : ℕ) :
    Continuous (fun x : Fin m → ℝ => mSubForm adj q x) := by
  unfold mSubForm mForm resVec matVec
  have h1 : Continuous (fun x : Fin m → ℝ => ∑ u : Fin m,
      ((∑ v : Fin m, x v) - (q : ℝ) * ∑ v : Fin m, adjMat adj u v * x v) ^ 2) := by
    refine continuous_finsetSum _ fun u _ => Continuous.pow ?_ 2
    refine Continuous.sub (continuous_finsetSum _ fun v _ => continuous_apply v) ?_
    exact continuous_const.mul (continuous_finsetSum _ fun v _ => continuous_const.mul (continuous_apply v))
  have h2 : Continuous (fun x : Fin m → ℝ => ∑ u : Fin m, (x u) ^ 2) :=
    continuous_finsetSum _ fun u _ => (continuous_apply u).pow 2
  have h3 : Continuous (fun x : Fin m → ℝ => (∑ v : Fin m, bVec adj q v * x v) ^ 2 /
      ((Fintype.card (Fin m) : ℝ) - 1)) :=
    ((continuous_finsetSum _ fun v _ => continuous_const.mul (continuous_apply v)).pow 2).div_const _
  exact (h1.sub h2).sub h3

/-- **Theorem A2 (Exact Construction of `MSubKKTObstruction q m` from Any Failure of `MSubCopos q m`):**
If `¬ CH.CaccettaHaggkvistConjecture`, then there EXISTS `q ≥ 3, m > q` and an explicit
`MSubKKTObstruction q m`! -/
theorem exists_mSubKKTObstruction_of_not_mSubCopos
    {q : ℕ} (hq : 3 ≤ q) (hfail : ∃ m : ℕ, 2 ≤ m ∧ ¬ MSubCopos q m) :
    ∃ m : ℕ, Nonempty (MSubKKTObstruction q m) := by
  classical
  let m := Nat.find hfail
  have hm_spec : 2 ≤ m ∧ ¬ MSubCopos q m := Nat.find_spec hfail
  have hm2 : 2 ≤ m := hm_spec.1
  have hIH : ∀ k : ℕ, 2 ≤ k → k < m → MSubCopos q k := fun k hk2 hkm => by
    by_contra hnot; exact Nat.find_min hfail hkm ⟨hk2, hnot⟩
  have hmq : q < m := by
    by_contra hle; push Not at hle
    exact hm_spec.2 (mSubCopos_base_le_q hm2 hle)
  have hm3 : 3 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  -- Extract failing digraph `adj` on `Fin m` and a global minimizer `x ∈ simplex m`!
  have hex_adj : ∃ (adj : Fin m → Fin m → Prop) (_ : DecidableRel adj),
      IsQFree adj q ∧ ∃ x₀ ∈ simplex m, mSubForm adj q x₀ < 0 := by
    by_contra hno; push Not at hno
    exact hm_spec.2 (fun adj _ hfree x hx => hno adj inferInstance hfree x hx)
  obtain ⟨adj, _, hfree, x₀, hx₀, hx₀_neg⟩ := hex_adj
  have hne : (simplex m).Nonempty := ⟨x₀, hx₀⟩
  obtain ⟨x, hx, hmin⟩ := (isCompact_simplex m).exists_isMinOn hne (continuous_mSubForm adj q).continuousOn
  have hmin_all : ∀ x' ∈ simplex m, mSubForm adj q x ≤ mSubForm adj q x' :=
    fun x' hx' => hmin hx'
  have hneg : mSubForm adj q x < 0 := lt_of_le_of_lt (hmin_all x₀ hx₀) hx₀_neg
  -- Strict interior `x u > 0` for all `u` via Theorem A1!
  have hx_pos : ∀ u : Fin m, 0 < x u := by
    intro u
    rcases lt_or_eq_of_le (hx.1 u) with hlt | heq
    · exact hlt
    · exfalso
      have hnn := mSubCopos_of_zero_weight hm3 adj hfree (hIH (m - 1) (by omega) (by omega)) hx heq.symm
      linarith
  -- Pure quadratic `±t` perturbation along EVERY `z` with `∑ z = 0` yields BOTH KKT (`L = 0`) AND PSD (`Q ≥ 0`)!
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    linarith
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
  set μ : ℝ := mSubForm adj q x
  set G : ℝ := ((q : ℝ) / ((m : ℝ) - 1)) * ∑ z : Fin m, matVec (adjMat adj) x z
  let g : Fin m → ℝ := fun z => G - (q : ℝ) * matVec (adjMat adj) x z
  -- Exact quadratic expansion `mSubForm (x + t z) = mSubForm x + 2 t L(z) + t^2 mSubForm z`!
  have hquad_exp : ∀ (z : Fin m → ℝ) (t : ℝ),
      mSubForm adj q (fun u => x u + t * z u) =
        μ + 2 * t * ((q : ℝ) ^ 2 *
          ((∑ u : Fin m, matVec (adjMat adj) x u * matVec (adjMat adj) z u) -
            (∑ u : Fin m, matVec (adjMat adj) x u) * (∑ u : Fin m, matVec (adjMat adj) z u) / ((m : ℝ) - 1)) +
          ((∑ u : Fin m, x u) * (∑ u : Fin m, z u) - ∑ u : Fin m, x u * z u)) +
        t ^ 2 * mSubForm adj q z := by
    intro z t
    rw [mSubForm_exact_simplified_identity adj q (by rw [Fintype.card_fin]; exact hm2),
        mSubForm_exact_simplified_identity adj q (by rw [Fintype.card_fin]; exact hm2) z]
    have hμ_eq : μ = (q : ℝ) ^ 2 *
        ((∑ u : Fin m, (matVec (adjMat adj) x u) ^ 2) -
          (∑ u : Fin m, matVec (adjMat adj) x u) ^ 2 / ((m : ℝ) - 1)) +
        ((∑ u : Fin m, x u) ^ 2 - ∑ u : Fin m, (x u) ^ 2) := by
      dsimp [μ]; rw [mSubForm_exact_simplified_identity adj q (by rw [Fintype.card_fin]; exact hm2) x, Fintype.card_fin]
    have hmv_lin : ∀ u : Fin m, matVec (adjMat adj) (fun v => x v + t * z v) u =
        matVec (adjMat adj) x u + t * matVec (adjMat adj) z u := by
      intro u; dsimp [matVec]
      have ht : ∀ v : Fin m, adjMat adj u v * (x v + t * z v) =
          adjMat adj u v * x v + t * (adjMat adj u v * z v) := fun v => by ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Fintype.card_fin, hμ_eq]
    simp_rw [hmv_lin]
    have h1 : ∑ u : Fin m, (matVec (adjMat adj) x u + t * matVec (adjMat adj) z u) ^ 2 =
        (∑ u : Fin m, (matVec (adjMat adj) x u) ^ 2) +
        2 * t * (∑ u : Fin m, matVec (adjMat adj) x u * matVec (adjMat adj) z u) +
        t ^ 2 * (∑ u : Fin m, (matVec (adjMat adj) z u) ^ 2) := by
      have ht : ∀ u : Fin m, (matVec (adjMat adj) x u + t * matVec (adjMat adj) z u) ^ 2 =
          (matVec (adjMat adj) x u) ^ 2 + (2 * t) * (matVec (adjMat adj) x u * matVec (adjMat adj) z u) +
          t ^ 2 * (matVec (adjMat adj) z u) ^ 2 := fun u => by ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ u : Fin m, (matVec (adjMat adj) x u + t * matVec (adjMat adj) z u) =
        (∑ u : Fin m, matVec (adjMat adj) x u) + t * (∑ u : Fin m, matVec (adjMat adj) z u) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h3 : ∑ u : Fin m, (x u + t * z u) = (∑ u : Fin m, x u) + t * (∑ u : Fin m, z u) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h4 : ∑ u : Fin m, (x u + t * z u) ^ 2 =
        (∑ u : Fin m, (x u) ^ 2) + 2 * t * (∑ u : Fin m, x u * z u) + t ^ 2 * (∑ u : Fin m, (z u) ^ 2) := by
      have ht : ∀ u : Fin m, (x u + t * z u) ^ 2 = (x u) ^ 2 + (2 * t) * (x u * z u) + t ^ 2 * (z u) ^ 2 :=
        fun u => by ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, h2, h3, h4]
    field_simp [hm1_ne]
    ring
  -- Simplify the linear directional derivative `L(z) = -∑_v (q (Aᵀ g)_v + x v) z v` for `∑ z = 0`!
  have hL_simpl : ∀ z : Fin m → ℝ, ∑ u : Fin m, z u = 0 →
      ((q : ℝ) ^ 2 *
          ((∑ u : Fin m, matVec (adjMat adj) x u * matVec (adjMat adj) z u) -
            (∑ u : Fin m, matVec (adjMat adj) x u) * (∑ u : Fin m, matVec (adjMat adj) z u) / ((m : ℝ) - 1)) +
          ((∑ u : Fin m, x u) * (∑ u : Fin m, z u) - ∑ u : Fin m, x u * z u)) =
      -(∑ v : Fin m, ((q : ℝ) * (∑ u : Fin m, adjMat adj u v * g u) + x v) * z v) := by
    intro z hz0
    rw [hz0, mul_zero, zero_sub]
    have hpair : ∑ v : Fin m, ((q : ℝ) * (∑ u : Fin m, adjMat adj u v * g u)) * z v =
        (q : ℝ) * (∑ u : Fin m, g u * matVec (adjMat adj) z u) := by
      rw [Finset.mul_sum]
      calc ∑ v : Fin m, ((q : ℝ) * ∑ u : Fin m, adjMat adj u v * g u) * z v
          = ∑ v : Fin m, ∑ u : Fin m, (q : ℝ) * (g u * (adjMat adj u v * z v)) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => by ring
        _ = ∑ u : Fin m, ∑ v : Fin m, (q : ℝ) * (g u * (adjMat adj u v * z v)) := Finset.sum_comm
        _ = ∑ u : Fin m, (q : ℝ) * (g u * matVec (adjMat adj) z u) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              dsimp [matVec]; rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hadd : ∑ v : Fin m, ((q : ℝ) * (∑ u : Fin m, adjMat adj u v * g u) + x v) * z v =
        (q : ℝ) * (∑ u : Fin m, g u * matVec (adjMat adj) z u) + ∑ v : Fin m, x v * z v := by
      simp_rw [add_mul, Finset.sum_add_distrib, hpair]
    have hg_dot : ∑ u : Fin m, g u * matVec (adjMat adj) z u =
        G * (∑ u : Fin m, matVec (adjMat adj) z u) -
        (q : ℝ) * (∑ u : Fin m, matVec (adjMat adj) x u * matVec (adjMat adj) z u) := by
      have ht : ∀ u : Fin m, g u * matVec (adjMat adj) z u =
          G * matVec (adjMat adj) z u - (q : ℝ) * (matVec (adjMat adj) x u * matVec (adjMat adj) z u) := by
        intro u; dsimp [g]; ring
      simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hadd, hg_dot]
    dsimp [G]
    field_simp [hm1_ne]
    ring
  -- For EVERY `z` with `∑ z = 0`, `±t` perturbations give BOTH `L(z) = 0` AND `0 ≤ mSubForm adj q z`!
  have hz_laws : ∀ z : Fin m → ℝ, ∑ u : Fin m, z u = 0 →
      (∑ v : Fin m, ((q : ℝ) * (∑ u : Fin m, adjMat adj u v * g u) + x v) * z v = 0) ∧
      0 ≤ mSubForm adj q z := by
    intro z hz0
    set L : ℝ := -(∑ v : Fin m, ((q : ℝ) * (∑ u : Fin m, adjMat adj u v * g u) + x v) * z v)
    set Q : ℝ := mSubForm adj q z
    -- Pick `δ > 0` small enough that `x + t z ∈ simplex m` for all `|t| ≤ δ`:
    have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → (fun u => x u + t * z u) ∈ simplex m := by
      let δu : Fin m → ℝ := fun u => x u / (|z u| + 1)
      have hδu_pos : ∀ u : Fin m, 0 < δu u := fun u => div_pos (hx_pos u) (by positivity)
      have hne_u : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
      let δ := (Finset.univ.image δu).min' (hne_u.image δu)
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_min'_iff]; intro y hy; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy; exact hδu_pos u
      refine ⟨δ, hδ_pos, fun t ht => ⟨fun u => ?_, ?_⟩⟩
      · have hle : |t| ≤ δu u := ht.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem δu (Finset.mem_univ u)))
        have hM : 0 < |z u| + 1 := by positivity
        have h1 : |t| * (|z u| + 1) ≤ x u := (le_div_iff₀ hM).mp hle
        have h2 : |t * z u| ≤ x u := by rw [abs_mul]; nlinarith [abs_nonneg t]
        linarith [(abs_le.mp h2).1]
      · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hz0, mul_zero, add_zero]
    obtain ⟨δ, hδ_pos, hδ⟩ := hex_δ
    have hpoly : ∀ t : ℝ, |t| ≤ δ → 0 ≤ 2 * t * L + t ^ 2 * Q := by
      intro t ht
      have hge := hmin_all _ (hδ t ht)
      have hexp := hquad_exp z t
      rw [hL_simpl z hz0] at hexp
      dsimp [L, Q, μ] at hexp hge ⊢
      linarith
    have hQ_nn : 0 ≤ Q := by
      have h1 := hpoly δ (by rw [abs_of_pos hδ_pos])
      have h2 := hpoly (-δ) (by rw [abs_neg, abs_of_pos hδ_pos])
      have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
      nlinarith
    have hL0 : L = 0 := by
      by_contra hne
      let ε := min δ (|L| / (Q + 1))
      have hε_pos : 0 < ε := lt_min hδ_pos (div_pos (abs_pos.mpr hne) (by linarith))
      have hε_le_δ : ε ≤ δ := min_le_left _ _
      have hε_le_L : ε * (Q + 1) ≤ |L| := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hpoly ε (by rw [abs_of_pos hε_pos]; exact hε_le_δ)
        rw [abs_of_neg hlt] at hε_le_L; nlinarith [sq_nonneg ε]
      · have h1 := hpoly (-ε) (by rw [abs_neg, abs_of_pos hε_pos]; exact hε_le_δ)
        rw [abs_of_pos hgt] at hε_le_L; nlinarith [sq_nonneg ε]
    exact ⟨by dsimp [L] at hL0; linarith, hQ_nn⟩
  -- Deduce exact KKT constant `1 - μ`!
  let c : Fin m → ℝ := fun v => (q : ℝ) * (∑ u : Fin m, adjMat adj u v * g u) + x v
  have hc_const : ∀ u v : Fin m, c u = c v := by
    intro u v
    let z : Fin m → ℝ := fun w => (if w = u then (1 : ℝ) else 0) - (if w = v then (1 : ℝ) else 0)
    have hz0 : ∑ w : Fin m, z w = 0 := by
      dsimp [z]; rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
    have hdot := (hz_laws z hz0).1
    have heval : ∑ w : Fin m, c w * z w = c u - c v := by
      have ht : ∀ w : Fin m, c w * z w = (if w = u then c w else 0) - (if w = v then c w else 0) := by
        intro w; dsimp [z]; split_ifs <;> ring
      simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    linarith
  have hc_val : ∀ v : Fin m, c v = 1 - μ := by
    intro v
    have hsum_cx : ∑ u : Fin m, c u * x u = c v := by
      have ht : ∀ u : Fin m, c u * x u = c v * x u := fun u => by rw [hc_const u v]
      simp_rw [ht, ← Finset.mul_sum, hx.2, mul_one]
    have hdot_x : ∑ u : Fin m, c u * x u = 1 - μ := by
      have hpair : ∑ u : Fin m, ((q : ℝ) * ∑ w : Fin m, adjMat adj w u * g w) * x u =
          (q : ℝ) * ∑ w : Fin m, g w * matVec (adjMat adj) x w := by
        rw [Finset.mul_sum]
        calc ∑ u : Fin m, ((q : ℝ) * ∑ w : Fin m, adjMat adj w u * g w) * x u
            = ∑ u : Fin m, ∑ w : Fin m, (q : ℝ) * (g w * (adjMat adj w u * x u)) := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun w _ => by ring
          _ = ∑ w : Fin m, ∑ u : Fin m, (q : ℝ) * (g w * (adjMat adj w u * x u)) := Finset.sum_comm
          _ = ∑ w : Fin m, (q : ℝ) * (g w * matVec (adjMat adj) x w) := by
                refine Finset.sum_congr rfl fun w _ => ?_
                dsimp [matVec]; rw [← Finset.mul_sum, ← Finset.mul_sum]
      have h1 : ∑ u : Fin m, c u * x u =
          (q : ℝ) * (∑ w : Fin m, g w * matVec (adjMat adj) x w) + ∑ u : Fin m, (x u) ^ 2 := by
        have ht : ∀ u : Fin m, c u * x u =
            ((q : ℝ) * ∑ w : Fin m, adjMat adj w u * g w) * x u + (x u) ^ 2 := by
          intro u; dsimp [c]; ring
        simp_rw [ht, Finset.sum_add_distrib, hpair]
      have hg_dot : ∑ w : Fin m, g w * matVec (adjMat adj) x w =
          G * (∑ w : Fin m, matVec (adjMat adj) x w) -
          (q : ℝ) * (∑ w : Fin m, (matVec (adjMat adj) x w) ^ 2) := by
        have ht : ∀ w : Fin m, g w * matVec (adjMat adj) x w =
            G * matVec (adjMat adj) x w - (q : ℝ) * (matVec (adjMat adj) x w) ^ 2 := by
          intro w; dsimp [g]; ring
        simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hμ_eq := mSubForm_exact_simplified_identity adj q (by rw [Fintype.card_fin]; exact hm2) x
      rw [Fintype.card_fin, hx.2, one_pow] at hμ_eq
      rw [h1, hg_dot]
      dsimp [μ, G] at hμ_eq ⊢
      field_simp [hm1_ne] at hμ_eq ⊢
      linarith
    linarith
  -- Global PSD `M_q^{sub}(D)[z] - μ (∑ z)^2 ≥ 0` on ALL of `ℝ^m`!
  have hPSD : ∀ z : Fin m → ℝ, 0 ≤ mSubForm adj q z - μ * (∑ u : Fin m, z u) ^ 2 := by
    intro z
    set S : ℝ := ∑ u : Fin m, z u
    let h : Fin m → ℝ := fun u => z u - S * x u
    have hh0 : ∑ u : Fin m, h u = 0 := by
      dsimp [h, S]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hx.2]; ring
    obtain ⟨hL0, hQnn⟩ := hz_laws h hh0
    -- Write `z = S • x + h`, scale `mSubForm adj q (S x + h) = S^2 μ + 2 S L(h) + mSubForm adj q h`!
    by_cases hS0 : S = 0
    · have : h = z := by ext u; dsimp [h]; rw [hS0]; ring
      rw [hS0, zero_pow (by norm_num), mul_zero, sub_zero, ← this]
      exact hQnn
    · have hexp := hquad_exp h (1 / S)
      have hlin : (fun u => x u + (1 / S) * h u) = fun u => (1 / S) * z u := by
        ext u; dsimp [h]; field_simp [hS0]; ring
      have hhom : mSubForm adj q (fun u => (1 / S) * z u) = (1 / S) ^ 2 * mSubForm adj q z := by
        rw [mSubForm_exact_simplified_identity adj q (by rw [Fintype.card_fin]; exact hm2),
            mSubForm_exact_simplified_identity adj q (by rw [Fintype.card_fin]; exact hm2) z]
        have hmv_s : ∀ u : Fin m, matVec (adjMat adj) (fun v => (1 / S) * z v) u =
            (1 / S) * matVec (adjMat adj) z u := by
          intro u; dsimp [matVec]
          have ht : ∀ v : Fin m, adjMat adj u v * ((1 / S) * z v) = (1 / S) * (adjMat adj u v * z v) :=
            fun v => by ring
          simp_rw [ht, ← Finset.mul_sum]
        simp_rw [hmv_s, mul_pow, ← Finset.mul_sum]
        ring
      rw [hlin, hhom, hL_simpl h hh0] at hexp
      have hmul := congrArg (fun a : ℝ => S ^ 2 * a) hexp
      have hS2_ne : S ^ 2 ≠ 0 := pow_ne_zero 2 hS0
      have h1 : S ^ 2 * ((1 / S) ^ 2 * mSubForm adj q z) = mSubForm adj q z := by
        field_simp [hS0]
      have h2 : S ^ 2 * (μ + 2 * (1 / S) * -(∑ v : Fin m, c v * h v) + (1 / S) ^ 2 * mSubForm adj q h) =
          S ^ 2 * μ + mSubForm adj q h := by
        have hdot0 : ∑ v : Fin m, c v * h v = 0 := hL0
        rw [hdot0]; field_simp [hS0]; ring
      dsimp [c] at h2
      linarith
  -- Auxiliary properties: `hg_sum`, `hturan`, `hG_pos`, `hno_sink`, `hno_source`, `hdual_rev`!
  have hg_sum : ∑ z : Fin m, g z = G := by
    dsimp [g]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    dsimp [G]; field_simp [hm1_ne]; ring
  have hturan : 1 - ∑ u : Fin m, (x u) ^ 2 <
      (q : ℝ) * ∑ u : Fin m, ∑ v : Fin m, adjMat adj u v * x u * x v := by
    by_contra hle; push Not at hle
    have hnn := mSubForm_nonneg_of_turan_defect adj q (by rw [Fintype.card_fin]; exact hm2) hx.1 hx.2 hle
    linarith
  have hG_pos : 0 < G := by
    have hsum_x2_lt1 : ∑ u : Fin m, (x u) ^ 2 < 1 := by
      have hsq : (∑ u : Fin m, x u) ^ 2 = (∑ u : Fin m, (x u) ^ 2) +
          ∑ u : Fin m, ∑ v ∈ Finset.univ.erase u, x u * x v := by
        rw [sq, Finset.sum_mul]
        have h1 : ∀ u : Fin m, x u * ∑ v : Fin m, x v = (x u) ^ 2 + ∑ v ∈ Finset.univ.erase u, x u * x v := by
          intro u; rw [Finset.mul_sum]
          have hsp := Finset.add_sum_erase Finset.univ (fun v : Fin m => x u * x v) (Finset.mem_univ u)
          linarith [sq (x u)]
        simp_rw [h1, Finset.sum_add_distrib]
      have hpos_off : 0 < ∑ u : Fin m, ∑ v ∈ Finset.univ.erase u, x u * x v := by
        let u0 : Fin m := ⟨0, hm_pos⟩
        let u1 : Fin m := ⟨1, by omega⟩
        have hne01 : u1 ≠ u0 := fun h => by have := congrArg Fin.val h; dsimp [u0, u1] at this; omega
        have h1 : 0 < x u0 * x u1 := mul_pos (hx_pos u0) (hx_pos u1)
        have hle1 : x u0 * x u1 ≤ ∑ v ∈ Finset.univ.erase u0, x u0 * x v :=
          Finset.single_le_sum (fun v _ => mul_nonneg (hx_pos u0).le (hx_pos v).le)
            (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ u1⟩)
        have hle2 : ∑ v ∈ Finset.univ.erase u0, x u0 * x v ≤
            ∑ u : Fin m, ∑ v ∈ Finset.univ.erase u, x u * x v :=
          Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (hx_pos u).le (hx_pos v).le)
            (Finset.mem_univ u0)
        linarith
      rw [hx.2, one_pow] at hsq; linarith
    have hsum_Ax_pos : 0 < ∑ z : Fin m, matVec (adjMat adj) x z := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hpos_quad : 0 < ∑ u : Fin m, ∑ v : Fin m, adjMat adj u v * x u * x v := by nlinarith
      have hle_Ax : ∑ u : Fin m, ∑ v : Fin m, adjMat adj u v * x u * x v ≤
          ∑ u : Fin m, matVec (adjMat adj) x u := by
        refine Finset.sum_le_sum fun u _ => ?_
        dsimp [matVec]
        refine Finset.sum_le_sum fun v _ => ?_
        have hxu_le1 : x u ≤ 1 := by
          have := Finset.single_le_sum (fun w _ => (hx_pos w).le) (Finset.mem_univ u); linarith [hx.2]
        have hnn : 0 ≤ adjMat adj u v * x v := mul_nonneg (by dsimp [adjMat]; split_ifs <;> norm_num) (hx_pos v).le
        nlinarith
      linarith
    dsimp [G]
    exact mul_pos (div_pos (by exact_mod_cast (by omega : 0 < q)) hm1_pos) hsum_Ax_pos
  have hno_sink : ∀ u : Fin m, 1 ≤ (outN adj u).card := by
    intro u; by_contra h0
    have hcard0 : (outN adj u).card = 0 := by omega
    have hno : ∀ y : Fin m, ¬ adj u y := fun y hy => by
      have : 0 < (outN adj u).card := Finset.card_pos.mpr ⟨y, mem_outN.mpr hy⟩; omega
    have hnn := nonneg_of_isSPNAllForm (isSPNAllForm_mSub_of_sink adj q (by rw [Fintype.card_fin]; exact hm2) u hno) hx.1
    linarith
  have hno_source : ∀ v : Fin m, 1 ≤ (inN adj v).card := by
    intro v; by_contra h0
    have hcard0 : (inN adj v).card = 0 := by omega
    have hno : ∀ z : Fin m, ¬ adj z v := fun z hz => by
      have : 0 < (inN adj v).card := Finset.card_pos.mpr ⟨z, mem_inN.mpr hz⟩; omega
    have hzero : ∑ z : Fin m, adjMat adj z v * g z = 0 :=
      Finset.sum_eq_zero fun z _ => by simp [adjMat, hno z]
    have hkkt := hc_val v
    dsimp [c] at hkkt
    rw [hzero, mul_zero, zero_add] at hkkt
    have hxv_le1 : x v ≤ 1 := by
      have := Finset.single_le_sum (fun w _ => (hx_pos w).le) (Finset.mem_univ v); linarith [hx.2]
    linarith
  -- Exact `D^rev` Dual Defect Identity: `G^2 (m - 1) mSubForm D^rev q (g / G) = μ (m (1 - μ) - 1)`!
  have hdual_rev : G ^ 2 * ((m : ℝ) - 1) *
      mSubForm (fun u v => adj v u) q (fun z => g z / G) =
      μ * ((m : ℝ) * (1 - μ) - 1) := by
    have hG_ne : G ≠ 0 := ne_of_gt hG_pos
    rw [mSubForm_exact_simplified_identity (fun u v => adj v u) q (by rw [Fintype.card_fin]; exact hm2)]
    rw [Fintype.card_fin]
    have hsum_ghat : ∑ z : Fin m, g z / G = 1 := by rw [← Finset.sum_div, hg_sum, div_self hG_ne]
    have hmv_rev : ∀ v : Fin m,
        matVec (adjMat (fun u w => adj w u)) (fun z => g z / G) v = (1 - μ - x v) / ((q : ℝ) * G) := by
      intro v
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have h1 : matVec (adjMat (fun u w => adj w u)) (fun z => g z / G) v =
          (∑ z : Fin m, adjMat adj z v * g z) / G := by
        dsimp [matVec, adjMat]
        have ht : ∀ z : Fin m, (if adj z v then (1 : ℝ) else 0) * (g z / G) =
            ((if adj z v then (1 : ℝ) else 0) * g z) / G := fun z => by ring
        simp_rw [ht, ← Finset.sum_div]
      rw [h1]
      have hkkt := hc_val v
      dsimp [c] at hkkt
      field_simp [hq_ne, hG_ne]
      linarith
    have hsum_rev : ∑ v : Fin m, matVec (adjMat (fun u w => adj w u)) (fun z => g z / G) v =
        ((m : ℝ) * (1 - μ) - 1) / ((q : ℝ) * G) := by
      simp_rw [hmv_rev, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hx.2]
      ring
    have hsum_rev2 : ∑ v : Fin m, (matVec (adjMat (fun u w => adj w u)) (fun z => g z / G) v) ^ 2 =
        ((m : ℝ) * (1 - μ) ^ 2 - 2 * (1 - μ) + ∑ v : Fin m, (x v) ^ 2) / ((q : ℝ) * G) ^ 2 := by
      simp_rw [hmv_rev, div_pow, ← Finset.sum_div]
      congr 1
      have ht : ∀ v : Fin m, (1 - μ - x v) ^ 2 = (1 - μ) ^ 2 - (2 * (1 - μ)) * x v + (x v) ^ 2 :=
        fun v => by ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hx.2, mul_one]
    have hsum_g2 : ∑ z : Fin m, (g z) ^ 2 = G ^ 2 + μ - 1 + ∑ v : Fin m, (x v) ^ 2 := by
      have hμ_eq := mSubForm_exact_simplified_identity adj q (by rw [Fintype.card_fin]; exact hm2) x
      rw [Fintype.card_fin, hx.2, one_pow] at hμ_eq
      have hexp : ∑ z : Fin m, (g z) ^ 2 = (m : ℝ) * G ^ 2 -
          2 * (q : ℝ) * G * (∑ z : Fin m, matVec (adjMat adj) x z) +
          (q : ℝ) ^ 2 * ∑ z : Fin m, (matVec (adjMat adj) x z) ^ 2 := by
        have ht : ∀ z : Fin m, (g z) ^ 2 =
            G ^ 2 - (2 * (q : ℝ) * G) * matVec (adjMat adj) x z +
            (q : ℝ) ^ 2 * (matVec (adjMat adj) x z) ^ 2 := by
          intro z; dsimp [g]; ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hY_eq : (q : ℝ) * ∑ z : Fin m, matVec (adjMat adj) x z = ((m : ℝ) - 1) * G := by
        dsimp [G]; field_simp [hm1_ne]
      dsimp [μ] at hμ_eq ⊢
      field_simp [hm1_ne] at hμ_eq
      nlinarith
    have hsum_ghat2 : ∑ z : Fin m, (g z / G) ^ 2 = (G ^ 2 + μ - 1 + ∑ v : Fin m, (x v) ^ 2) / G ^ 2 := by
      simp_rw [div_pow, ← Finset.sum_div, hsum_g2]
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    rw [hsum_ghat, hsum_rev, hsum_rev2, hsum_ghat2]
    field_simp [hq_ne, hG_ne, hm1_ne]
    ring
  -- Exact single-vertex deletion law (zero `max(0, ·)`!) via IH on `D - v`:
  have hdel_v : ∀ v : Fin m,
      (-μ) * (1 - 2 * x v) ≤
        (q : ℝ) ^ 2 * ((inN adj v).card : ℝ) * (x v) ^ 2 - (g v) ^ 2 -
        (g v - (q : ℝ) * ((inN adj v).card : ℝ) * x v) ^ 2 / ((m : ℝ) - 2) := by
    intro v
    have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      linarith
    have hm2_ne : (m : ℝ) - 2 ≠ 0 := ne_of_gt hm2_pos
    let S : Finset (Fin m) := Finset.univ.erase v
    have hS_card : Fintype.card {u : Fin m // u ∈ S} = m - 1 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
    have hS_ne : S.Nonempty := by
      have hc : 0 < S.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]; omega
      exact Finset.card_pos.mp hc
    set W : ℝ := 1 - x v
    have hsum_S : ∑ u ∈ S, x u = W := by
      have hsp := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v); linarith [hx.2]
    have hW_pos : 0 < W := by
      have := Finset.sum_pos (fun u _ => hx_pos u) hS_ne; linarith
    have hW_ne : W ≠ 0 := ne_of_gt hW_pos
    let adjS : {u : Fin m // u ∈ S} → {u : Fin m // u ∈ S} → Prop := fun a b => adj a.1 b.1
    let xS : {u : Fin m // u ∈ S} → ℝ := fun a => x a.1 / W
    have hxS0 : ∀ a, 0 ≤ xS a := fun a => div_nonneg (hx_pos a.1).le hW_pos.le
    have hxS1 : ∑ a : {u : Fin m // u ∈ S}, xS a = 1 := by
      dsimp [xS]; rw [← Finset.sum_div, Finset.sum_attach S x, hsum_S, div_self hW_ne]
    have hIH_v := mSubCopos_of_fintype (hIH (m - 1) (by omega) (by omega)) hS_card adjS
      (isQFree_subtype hfree S) hxS0 hxS1
    have hW2_nn : 0 ≤ W ^ 2 := sq_nonneg W
    have hscaled : 0 ≤ W ^ 2 * mSubForm adjS q xS := mul_nonneg hW2_nn hIH_v
    -- Evaluate `W^2 * mSubForm adjS q xS = mSubForm adjS q (fun a => x a.1)` using `mSubForm_exact_simplified_identity`!
    have hhom_S : W ^ 2 * mSubForm adjS q xS = mSubForm adjS q (fun a => x a.1) := by
      rw [mSubForm_exact_simplified_identity adjS q (by omega),
          mSubForm_exact_simplified_identity adjS q (by omega)]
      have hmv_s : ∀ a : {u : Fin m // u ∈ S}, matVec (adjMat adjS) xS a =
          matVec (adjMat adjS) (fun b => x b.1) a / W := by
        intro a; dsimp [matVec, xS]
        have ht : ∀ b : {u : Fin m // u ∈ S}, adjMat adjS a b * (x b.1 / W) =
            (adjMat adjS a b * x b.1) / W := fun b => by ring
        simp_rw [ht, ← Finset.sum_div]
      simp_rw [hmv_s, div_pow, ← Finset.sum_div]
      dsimp [xS]; simp_rw [div_pow, ← Finset.sum_div]
      field_simp [hW_ne]
    rw [hhom_S] at hscaled
    rw [mSubForm_exact_simplified_identity adjS q (by omega)] at hscaled
    -- Express every `S`-sum in terms of `y z := matVec (adjMat adj) x z`, `g`, `G`, `d⁻(v)`, `x v`!
    set y : Fin m → ℝ := fun z => matVec (adjMat adj) x z
    have hmvS_eq : ∀ a : {u : Fin m // u ∈ S},
        matVec (adjMat adjS) (fun b => x b.1) a = y a.1 - adjMat adj a.1 v * x v := by
      intro a; dsimp [y, matVec, adjMat, adjS]
      rw [Finset.sum_attach S (fun u => (if adj a.1 u then (1 : ℝ) else 0) * x u)]
      have hsp := Finset.add_sum_erase Finset.univ
        (fun u : Fin m => (if adj a.1 u then (1 : ℝ) else 0) * x u) (Finset.mem_univ v)
      linarith
    have hloop : ¬ adj v v := fun h => hfree 1 (by omega) (by omega) v ⟨v, h, rfl⟩
    have hin_sum : ∑ z : Fin m, adjMat adj z v = ((inN adj v).card : ℝ) := by
      dsimp [adjMat]; rw [Finset.sum_boole]
      have hset : Finset.univ.filter (fun z : Fin m => adj z v) = inN adj v := by ext z; simp [mem_inN]
      rw [hset]
    have hin_sumS : ∑ z ∈ S, adjMat adj z v = ((inN adj v).card : ℝ) := by
      have hsp := Finset.add_sum_erase Finset.univ (fun z : Fin m => adjMat adj z v) (Finset.mem_univ v)
      have h0 : adjMat adj v v = 0 := by simp [adjMat, hloop]
      linarith
    have hsum_yS : ∑ a : {u : Fin m // u ∈ S}, matVec (adjMat adjS) (fun b => x b.1) a =
        (∑ z : Fin m, y z) - y v - ((inN adj v).card : ℝ) * x v := by
      simp_rw [hmvS_eq]
      rw [Finset.sum_coe_sort S (fun z => y z - adjMat adj z v * x v),
        Finset.sum_sub_distrib, ← Finset.sum_mul, hin_sumS]
      have hsp := Finset.add_sum_erase Finset.univ y (Finset.mem_univ v)
      linarith
    have hcross_ay : (q : ℝ) ^ 2 * ∑ z ∈ S, adjMat adj z v * y z =
        (q : ℝ) * G * ((inN adj v).card : ℝ) - (1 - μ - x v) := by
      have hfull : ∑ z ∈ S, adjMat adj z v * y z = ∑ z : Fin m, adjMat adj z v * y z := by
        have hsp := Finset.add_sum_erase Finset.univ (fun z : Fin m => adjMat adj z v * y z) (Finset.mem_univ v)
        have h0 : adjMat adj v v * y v = 0 := by simp [adjMat, hloop]
        linarith
      rw [hfull]
      have hq_ay : (q : ℝ) * ∑ z : Fin m, adjMat adj z v * y z =
          G * ((inN adj v).card : ℝ) - ∑ z : Fin m, adjMat adj z v * g z := by
        have ht : ∀ z : Fin m, adjMat adj z v * g z =
            G * adjMat adj z v - (q : ℝ) * (adjMat adj z v * y z) := by
          intro z; dsimp [g, y]; ring
        simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, hin_sum]
        ring
      have hkkt := hc_val v; dsimp [c] at hkkt
      have hmul := congrArg (fun a : ℝ => (q : ℝ) * a) hq_ay
      linarith
    have hsum_y2S : (q : ℝ) ^ 2 * ∑ a : {u : Fin m // u ∈ S}, (matVec (adjMat adjS) (fun b => x b.1) a) ^ 2 =
        (q : ℝ) ^ 2 * (∑ z : Fin m, (y z) ^ 2) - (G - g v) ^ 2 -
        2 * x v * ((q : ℝ) * G * ((inN adj v).card : ℝ) - (1 - μ - x v)) +
        (q : ℝ) ^ 2 * ((inN adj v).card : ℝ) * (x v) ^ 2 := by
      simp_rw [hmvS_eq]
      rw [Finset.sum_coe_sort S (fun z => (y z - adjMat adj z v * x v) ^ 2)]
      have ht : ∀ z : Fin m, (y z - adjMat adj z v * x v) ^ 2 =
          (y z) ^ 2 - (2 * x v) * (adjMat adj z v * y z) + (x v) ^ 2 * adjMat adj z v := by
        intro z; dsimp [adjMat]; split_ifs <;> ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hin_sumS]
      have hsp := Finset.add_sum_erase Finset.univ (fun z : Fin m => (y z) ^ 2) (Finset.mem_univ v)
      have hgv : (q : ℝ) * y v = G - g v := by dsimp [g, y]; ring
      have hqyv2 : (q : ℝ) ^ 2 * (y v) ^ 2 = (G - g v) ^ 2 := by rw [← mul_pow, hgv]
      have h1 : (q : ℝ) ^ 2 * ∑ z ∈ S, (y z) ^ 2 = (q : ℝ) ^ 2 * (∑ z : Fin m, (y z) ^ 2) - (G - g v) ^ 2 := by
        linarith [congrArg (fun a : ℝ => (q : ℝ) ^ 2 * a) hsp]
      have h2 : (q : ℝ) ^ 2 * (2 * x v * ∑ z ∈ S, adjMat adj z v * y z) =
          2 * x v * ((q : ℝ) ^ 2 * ∑ z ∈ S, adjMat adj z v * y z) := by ring
      rw [mul_add, mul_sub, h1, h2, hcross_ay]
      ring
    have hsum_xS : ∑ a : {u : Fin m // u ∈ S}, x a.1 = 1 - x v := by
      rw [Finset.sum_coe_sort S x, hsum_S]
    have hsum_x2S : ∑ a : {u : Fin m // u ∈ S}, (x a.1) ^ 2 = (∑ u : Fin m, (x u) ^ 2) - (x v) ^ 2 := by
      rw [Finset.sum_coe_sort S (fun u => (x u) ^ 2)]
      have hsp := Finset.add_sum_erase Finset.univ (fun u : Fin m => (x u) ^ 2) (Finset.mem_univ v)
      linarith
    have hcardS_cast : ((Fintype.card {u : Fin m // u ∈ S} : ℕ) : ℝ) - 1 = (m : ℝ) - 2 := by
      rw [hS_card, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
    have hqY_eq : (q : ℝ) * ∑ z : Fin m, y z = ((m : ℝ) - 1) * G := by
      dsimp [G, y]; field_simp [hm1_ne]
    have hμ_eq := mSubForm_exact_simplified_identity adj q (by rw [Fintype.card_fin]; exact hm2) x
    rw [Fintype.card_fin, hx.2, one_pow] at hμ_eq
    have hqy_sq : (q : ℝ) ^ 2 * ∑ z : Fin m, (y z) ^ 2 =
        μ + ((m : ℝ) - 1) * G ^ 2 - 1 + ∑ u : Fin m, (x u) ^ 2 := by
      have hdiv : (q : ℝ) ^ 2 * ((∑ z : Fin m, y z) ^ 2 / ((m : ℝ) - 1)) = ((m : ℝ) - 1) * G ^ 2 := by
        have h1 : (q : ℝ) ^ 2 * (∑ z : Fin m, y z) ^ 2 = (((m : ℝ) - 1) * G) ^ 2 := by
          rw [← mul_pow, hqY_eq]
        rw [mul_div_assoc', h1]
        field_simp [hm1_ne]
      have hμ_eq' : μ = (q : ℝ) ^ 2 * (∑ z : Fin m, (y z) ^ 2) -
          (q : ℝ) ^ 2 * ((∑ z : Fin m, y z) ^ 2 / ((m : ℝ) - 1)) + (1 - ∑ u : Fin m, (x u) ^ 2) := by
        dsimp [μ, y] at hμ_eq ⊢; linarith
      linarith
    have hqYS : (q : ℝ) * (∑ a : {u : Fin m // u ∈ S}, matVec (adjMat adjS) (fun b => x b.1) a) =
        ((m : ℝ) - 2) * G + (g v - (q : ℝ) * ((inN adj v).card : ℝ) * x v) := by
      rw [hsum_yS]
      have hgv : (q : ℝ) * y v = G - g v := by dsimp [g, y]; ring
      linarith [hqY_eq]
    rw [hcardS_cast, hsum_xS, hsum_x2S, mul_sub] at hscaled
    have hdivS : (q : ℝ) ^ 2 * ((∑ a : {u : Fin m // u ∈ S}, matVec (adjMat adjS) (fun b => x b.1) a) ^ 2 / ((m : ℝ) - 2)) =
        (((m : ℝ) - 2) * G + (g v - (q : ℝ) * ((inN adj v).card : ℝ) * x v)) ^ 2 / ((m : ℝ) - 2) := by
      rw [mul_div_assoc', ← mul_pow, hqYS]
    rw [hsum_y2S, hqy_sq, hdivS] at hscaled
    have hcancel :
        (μ + ((m : ℝ) - 1) * G ^ 2 - 1 + ∑ u : Fin m, (x u) ^ 2 - (G - g v) ^ 2 -
          2 * x v * ((q : ℝ) * G * ((inN adj v).card : ℝ) - (1 - μ - x v)) +
          (q : ℝ) ^ 2 * ((inN adj v).card : ℝ) * (x v) ^ 2 -
          (((m : ℝ) - 2) * G + (g v - (q : ℝ) * ((inN adj v).card : ℝ) * x v)) ^ 2 / ((m : ℝ) - 2)) +
          ((1 - x v) ^ 2 - (∑ u : Fin m, (x u) ^ 2 - (x v) ^ 2)) =
        μ * (1 - 2 * x v) + (q : ℝ) ^ 2 * ((inN adj v).card : ℝ) * (x v) ^ 2 - (g v) ^ 2 -
          (g v - (q : ℝ) * ((inN adj v).card : ℝ) * x v) ^ 2 / ((m : ℝ) - 2) := by
      field_simp [hm2_ne]; ring
    linarith [hscaled, hcancel]
  exact ⟨m, ⟨{
    hq := hq
    hm := hmq
    adj := adj
    decAdj := inferInstance
    hfree := hfree
    hIH := hIH
    x := x
    hx := hx
    hx_pos := hx_pos
    hmin := hmin_all
    hneg := hneg
    G := G
    g := g
    hG_def := rfl
    hG_pos := hG_pos
    hg_def := fun _ => rfl
    hg_sum := hg_sum
    hKKT := hc_val
    hPSD := hPSD
    hno_sink := hno_sink
    hno_source := hno_source
    hturan := hturan
    hdual_rev := hdual_rev
    hdel_v := hdel_v
  }⟩⟩

/-! ### Part 5: Single-Goal Master Capstone Wired Directly to Literal `CH.CaccettaHaggkvistConjecture`! -/

/-- **THE SINGLE-GOAL LITERAL `CH` CAPSTONE:**
Refuting `MSubKKTObstruction q m` (a single coupled linear-KKT, globally-PSD, prime, sink-free,
source-free, Turán-violating `q`-free digraph) IMMEDIATELY PROVES LITERAL
`CH.CaccettaHaggkvistConjecture` for ALL `q` and ALL `r`! -/
theorem literal_CH_of_no_mSubKKTObstruction
    (hNoObst : ∀ q m : ℕ, ¬ Nonempty (MSubKKTObstruction q m)) :
    CH.CaccettaHaggkvistConjecture := by
  refine full_ch_of_mSubCopos_literal (fun q m hq3 hm2 => ?_)
  by_contra hnot
  obtain ⟨m₀, hobs⟩ := exists_mSubKKTObstruction_of_not_mSubCopos hq3 ⟨m, hm2, hnot⟩
  exact hNoObst q m₀ hobs

end

end LeanCH.Breakthroughs20261207.LiteralCHCapstoneAttack

/-! ### Axiom Verification (`#guard_msgs`) -/

/--
info: 'LeanCH.Breakthroughs20261207.LiteralCHCapstoneAttack.full_ch_of_mSubCopos_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.LiteralCHCapstoneAttack.full_ch_of_mSubCopos_literal

/--
info: 'LeanCH.Breakthroughs20261207.LiteralCHCapstoneAttack.mSubCopos_q2_all_oriented' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.LiteralCHCapstoneAttack.mSubCopos_q2_all_oriented

/--
info: 'LeanCH.Breakthroughs20261207.LiteralCHCapstoneAttack.mSubForm_zero_coord_titu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.LiteralCHCapstoneAttack.mSubForm_zero_coord_titu

/--
info: 'LeanCH.Breakthroughs20261207.LiteralCHCapstoneAttack.mSubForm_nonneg_of_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.LiteralCHCapstoneAttack.mSubForm_nonneg_of_contraction

/--
info: 'LeanCH.Breakthroughs20261207.LiteralCHCapstoneAttack.literal_CH_of_no_mSubKKTObstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.LiteralCHCapstoneAttack.literal_CH_of_no_mSubKKTObstruction
