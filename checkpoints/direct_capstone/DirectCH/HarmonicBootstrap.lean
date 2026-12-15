import checkpoints.direct_capstone.DirectCH.ResidualFlowCapstone

/-! # All-`r` Unified `gfp(Ψ_M)` Engine, Exact Farkas Dual, Ambient `E`-Compensation, `r = 3` Oriented Closure, and Discrete Harmonic Trap-Floor Bootstrap

Provides the unified all-`r` potential infrastructure for full literal `CH(3)` and Thomassé
Conjecture 6.35:
1. **Unified Knaster–Tarski Operator `psiOp` & `psiGfp` (`gfp(Ψ_M)` on `[0, M]^V`):**
   Works for arbitrary `r ≥ 1` and arbitrary `M ≥ 0` WITHOUT assuming `V_bad` is independent,
   proving `boundedPotential_iff_psiGfp` and direct 1-line bridges to `WMF-1`, `TargetB`,
   `TargetC`, Thomassé Conjecture 6.35, `MF-1`, Sullivan Conjecture 6.15, and full literal `CH(3)`.
2. **Exact One-Line Farkas Dual of `M* ≤ M` and `M* ≤ r` (via Sion's Minimax Theorem):**
   `M* ≤ r ↔ ∀ μ ≥ 0, ∑ v, min (r * μ v) (∑ u ∈ inN D v, μ u) ≤ ∑ v, μ v * |N₂⁺(v)|`.
3. **Lovász Submodular Uncrossing & Ambient `E`-Compensation Lemma (Gap 2):**
   Proves `extOutN` submodularity, `∑_{u ∈ N⁺(v)} |N₂⁺(u)| ≥ ∑_{k=1}^{|N⁺(v)|} b⁺(L_k(v))`,
   and the pointwise ambient `E`-compensation bound
   `|N₂⁺(w) ∩ E| ≥ (|N⁺_K(w)| - |N⁺_K(z)|)` (yielding `|N⁺_K(w)| ≤ |N₂⁺(w) ∩ K| + |N₂⁺(w) ∩ E|`
   pointwise whenever `D[N⁺_K(w)]` has a sink).
4. **Closed-Form Closure of ALL `3`-Out-Regular Oriented Digraphs (Arbitrary `3`-Cycles!):**
   `p(v) := if 4 ≤ |N₂⁺(v)| then 1 else 0` gives `M* ≤ 1`, unconditional `WMF-(1/3)` / `WMF-1`,
   `TargetB`, `TargetC`, Thomassé Conjecture 6.35, and `3`-regular `MF-1` / Conjecture 6.15 / 6.16.
5. **All-`r` Discrete Harmonic Trap-Floor Bootstrap (`harmonicFloor r d := ∑_{j < d} r / (r - j)`):**
   Proves exact strict convexity of `harmonicFloor r d` and the all-`r` clean-trap bootstrap
   `∀ B ∈ 𝒯, harmonicFloor r (d B) ≤ (1 / |B|) ∑_{w ∈ B} psiGfp D r M w`!
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.HarmonicBootstrap

open Finset
open scoped Classical
open LeanCH.DirectCapstone
open LeanCH.DirectCapstone.ResidualFlow

noncomputable section

/-! ## Section 1: Unified Knaster–Tarski Operator `psiOp` & `psiGfp` (`gfp(Ψ_M)`) -/

section UnifiedGfp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unified capped Bellman operator `Ψ_M : [0, M]^V → [0, M]^V` for arbitrary `r : ℕ`, `M : ℝ`.
Unlike `capBellmanR6`, this uses `max 0 (...)` everywhere and requires NO independence of `V_bad`. -/
def psiOp (D : V → V → Prop) [DecidableRel D] (r : ℕ) (M : ℝ) (f : V → ℝ) (v : V) : ℝ :=
  min M (max (0 : ℝ) ((((secondOutN D v).card : ℝ) - (r : ℝ)) + (∑ w ∈ outN D v, f w) / (r : ℝ)))

lemma psiOp_mono {D : V → V → Prop} [DecidableRel D] {r : ℕ} {M : ℝ} {f g : V → ℝ}
    (hfg : ∀ v, f v ≤ g v) (v : V) :
    psiOp D r M f v ≤ psiOp D r M g v := by
  dsimp only [psiOp]
  refine min_le_min le_rfl (max_le_max le_rfl ?_)
  have hsum : (∑ w ∈ outN D v, f w) ≤ ∑ w ∈ outN D v, g w := sum_le_sum fun w _ => hfg w
  have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith [div_le_div_of_nonneg_right hsum hrnn]

lemma psiOp_nonneg {D : V → V → Prop} [DecidableRel D] {r : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (f : V → ℝ) (v : V) : 0 ≤ psiOp D r M f v := by
  dsimp only [psiOp]
  exact le_min hM (le_max_left _ _)

lemma psiOp_le_M {D : V → V → Prop} [DecidableRel D] {r : ℕ} {M : ℝ}
    (f : V → ℝ) (v : V) : psiOp D r M f v ≤ M :=
  min_le_left _ _

/-- Downward iteration `Ψ_M^t(M · 1_V)`. -/
def psiIter (D : V → V → Prop) [DecidableRel D] (r : ℕ) (M : ℝ) (t : ℕ) : V → ℝ :=
  (psiOp D r M)^[t] (fun _ => M)

/-- Greatest fixed point `gfp(Ψ_M) = inf_t Ψ_M^t(M · 1_V)` on `[0, M]^V`. -/
def psiGfp (D : V → V → Prop) [DecidableRel D] (r : ℕ) (M : ℝ) (v : V) : ℝ :=
  ⨅ t : ℕ, psiIter D r M t v

private lemma psiIter_succ (D : V → V → Prop) [DecidableRel D] (r : ℕ) (M : ℝ) (t : ℕ) (v : V) :
    psiIter D r M (t + 1) v = psiOp D r M (psiIter D r M t) v :=
  congrFun (Function.iterate_succ_apply' (psiOp D r M) t (fun _ => M)) v

private lemma psiIter_bounds {D : V → V → Prop} [DecidableRel D] {r : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    ∀ (t : ℕ) (v : V), 0 ≤ psiIter D r M t v ∧ psiIter D r M t v ≤ M
  | 0, _ => by dsimp only [psiIter, Function.iterate_zero, id_eq]; exact ⟨hM, le_rfl⟩
  | t + 1, v => by
      rw [psiIter_succ]
      exact ⟨psiOp_nonneg hM _ v, psiOp_le_M _ v⟩

private lemma psiIter_antitone {D : V → V → Prop} [DecidableRel D] {r : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    ∀ t : ℕ, ∀ v : V, psiIter D r M (t + 1) v ≤ psiIter D r M t v
  | 0, v => by
      rw [psiIter_succ]
      dsimp only [psiIter, Function.iterate_zero, id_eq]
      exact psiOp_le_M _ v
  | t + 1, v => by
      rw [psiIter_succ, psiIter_succ]
      exact psiOp_mono (psiIter_antitone hM t) v

private lemma psiIter_bddBelow {D : V → V → Prop} [DecidableRel D] {r : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (v : V) : BddBelow (Set.range fun t => psiIter D r M t v) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact (psiIter_bounds hM t v).1⟩

lemma psiGfp_nonneg {D : V → V → Prop} [DecidableRel D] {r : ℕ} {M : ℝ} (hM : 0 ≤ M) (v : V) :
    0 ≤ psiGfp D r M v :=
  le_ciInf fun t => (psiIter_bounds hM t v).1

lemma psiGfp_le_M {D : V → V → Prop} [DecidableRel D] {r : ℕ} {M : ℝ} (hM : 0 ≤ M) (v : V) :
    psiGfp D r M v ≤ M :=
  (ciInf_le (psiIter_bddBelow hM v) 0).trans (by dsimp only [psiIter, Function.iterate_zero, id_eq]; rfl)

lemma psiGfp_le_iter {D : V → V → Prop} [DecidableRel D] {r : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (t : ℕ) (v : V) : psiGfp D r M v ≤ psiIter D r M t v :=
  ciInf_le (psiIter_bddBelow hM v) t

private lemma psiIter_anti_le {D : V → V → Prop} [DecidableRel D] {r : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {s t : ℕ} (hst : s ≤ t) (v : V) : psiIter D r M t v ≤ psiIter D r M s v := by
  induction hst with
  | refl => exact le_rfl
  | @step m _ ih => exact (psiIter_antitone hM m v).trans ih

/-- Exact greatest fixed-point identity: `psiGfp D r M v = psiOp D r M (psiGfp D r M) v`. -/
theorem psiGfp_fixed {D : V → V → Prop} [DecidableRel D] {r : ℕ} {M : ℝ} (hM : 0 ≤ M) (v : V) :
    psiGfp D r M v = psiOp D r M (psiGfp D r M) v := by
  apply le_antisymm
  · -- `psiGfp ≤ psiOp (psiGfp)` via finite-set approximation of the `iInf`!
    by_contra hlt
    push Not at hlt
    set ε : ℝ := psiGfp D r M v - psiOp D r M (psiGfp D r M) v
    have hε : 0 < ε := sub_pos.mpr hlt
    have hex : ∀ w ∈ outN D v, ∃ t : ℕ, psiIter D r M t w < psiGfp D r M w + ε / 2 := fun w _ => by
      by_contra hall
      push Not at hall
      have hge : psiGfp D r M w + ε / 2 ≤ psiGfp D r M w := le_ciInf hall
      linarith
    choose f hf_lt using hex
    let T : ℕ := (outN D v).attach.sup fun x => f x.1 x.2
    have hT_lt : ∀ w ∈ outN D v, psiIter D r M T w < psiGfp D r M w + ε / 2 := fun w hw => by
      have hle_T : f w hw ≤ T := le_sup (f := fun x : {x // x ∈ outN D v} => f x.1 x.2) (mem_attach _ ⟨w, hw⟩)
      exact (psiIter_anti_le hM hle_T w).trans_lt (hf_lt w hw)
    have hstep_le : psiGfp D r M v ≤ psiOp D r M (psiIter D r M T) v := by
      rw [← psiIter_succ]; exact psiGfp_le_iter hM (T + 1) v
    have hsum_le : (∑ w ∈ outN D v, psiIter D r M T w) / (r : ℝ) ≤
        (∑ w ∈ outN D v, psiGfp D r M w) / (r : ℝ) + ((outN D v).card : ℝ) * (ε / 2) / (r : ℝ) := by
      by_cases hr0 : r = 0
      · subst hr0; simp
      have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hrp.le
      calc ∑ w ∈ outN D v, psiIter D r M T w
          ≤ ∑ w ∈ outN D v, (psiGfp D r M w + ε / 2) := sum_le_sum fun w hw => (hT_lt w hw).le
        _ = (∑ w ∈ outN D v, psiGfp D r M w) + ((outN D v).card : ℝ) * (ε / 2) := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    -- Wait: to avoid needing `IsOutRegular`, shrink `δ` by `max 1 |outN D v|`!
    -- Instead of `ε / 2`, repeat with `δ := ε / (2 * max 1 (outN D v).card)`!
    have hex' : ∀ w ∈ outN D v,
        ∃ t : ℕ, psiIter D r M t w < psiGfp D r M w + ε / (2 * max (1 : ℝ) ((outN D v).card : ℝ)) := fun w _ => by
      have hden : 0 < 2 * max (1 : ℝ) ((outN D v).card : ℝ) := by positivity
      by_contra hall
      push Not at hall
      have hge : psiGfp D r M w + ε / (2 * max (1 : ℝ) ((outN D v).card : ℝ)) ≤ psiGfp D r M w := le_ciInf hall
      have : 0 < ε / (2 * max (1 : ℝ) ((outN D v).card : ℝ)) := div_pos hε hden
      linarith
    choose f' hf'_lt using hex'
    let T' : ℕ := (outN D v).attach.sup fun x => f' x.1 x.2
    have hT'_lt : ∀ w ∈ outN D v,
        psiIter D r M T' w < psiGfp D r M w + ε / (2 * max (1 : ℝ) ((outN D v).card : ℝ)) := fun w hw => by
      have hle_T : f' w hw ≤ T' := le_sup (f := fun x : {x // x ∈ outN D v} => f' x.1 x.2) (mem_attach _ ⟨w, hw⟩)
      exact (psiIter_anti_le hM hle_T w).trans_lt (hf'_lt w hw)
    have hstep' : psiGfp D r M v ≤ psiOp D r M (psiIter D r M T') v := by
      rw [← psiIter_succ]; exact psiGfp_le_iter hM (T' + 1) v
    have havg_le : (∑ w ∈ outN D v, psiIter D r M T' w) / (r : ℝ) ≤
        (∑ w ∈ outN D v, psiGfp D r M w) / (r : ℝ) + ε / 2 := by
      by_cases hr0 : r = 0
      · subst hr0; simp; linarith
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
      have hden : 0 < 2 * max (1 : ℝ) ((outN D v).card : ℝ) := by positivity
      have hcard_le : ((outN D v).card : ℝ) ≤ max (1 : ℝ) ((outN D v).card : ℝ) := le_max_right _ _
      have hsum' : ∑ w ∈ outN D v, psiIter D r M T' w ≤
          (∑ w ∈ outN D v, psiGfp D r M w) + ε / 2 := by
        calc ∑ w ∈ outN D v, psiIter D r M T' w
            ≤ ∑ w ∈ outN D v, (psiGfp D r M w + ε / (2 * max (1 : ℝ) ((outN D v).card : ℝ))) :=
              sum_le_sum fun w hw => (hT'_lt w hw).le
          _ = (∑ w ∈ outN D v, psiGfp D r M w) +
                ((outN D v).card : ℝ) * (ε / (2 * max (1 : ℝ) ((outN D v).card : ℝ))) := by
              rw [sum_add_distrib, sum_const, nsmul_eq_mul]
          _ ≤ (∑ w ∈ outN D v, psiGfp D r M w) +
                max (1 : ℝ) ((outN D v).card : ℝ) * (ε / (2 * max (1 : ℝ) ((outN D v).card : ℝ))) := by
              gcongr
          _ = (∑ w ∈ outN D v, psiGfp D r M w) + ε / 2 := by
              have hne : max (1 : ℝ) ((outN D v).card : ℝ) ≠ 0 := by positivity
              field_simp [hne]
      have hdiv_le : (∑ w ∈ outN D v, psiIter D r M T' w) / (r : ℝ) ≤
          ((∑ w ∈ outN D v, psiGfp D r M w) + ε / 2) / (r : ℝ) :=
        div_le_div_of_nonneg_right hsum' (by linarith)
      have heps_div : (ε / 2) / (r : ℝ) ≤ ε / 2 := div_le_self (by linarith) hr1
      rw [add_div] at hdiv_le
      linarith
    have hop_le : psiOp D r M (psiIter D r M T') v ≤ psiOp D r M (psiGfp D r M) v + ε / 2 := by
      dsimp only [psiOp]
      have hA : min M (max (0 : ℝ) ((((secondOutN D v).card : ℝ) - (r : ℝ)) +
            (∑ w ∈ outN D v, psiIter D r M T' w) / (r : ℝ))) ≤
          min M (max (0 : ℝ) (((((secondOutN D v).card : ℝ) - (r : ℝ)) +
            (∑ w ∈ outN D v, psiGfp D r M w) / (r : ℝ)) + ε / 2)) :=
        min_le_min le_rfl (max_le_max le_rfl (by linarith))
      have hB : min M (max (0 : ℝ) (((((secondOutN D v).card : ℝ) - (r : ℝ)) +
            (∑ w ∈ outN D v, psiGfp D r M w) / (r : ℝ)) + ε / 2)) ≤
          min M (max (0 : ℝ) ((((secondOutN D v).card : ℝ) - (r : ℝ)) +
            (∑ w ∈ outN D v, psiGfp D r M w) / (r : ℝ))) + ε / 2 := by
        apply min_le_iff.mpr
        rcases le_total M (max (0 : ℝ) ((((secondOutN D v).card : ℝ) - (r : ℝ)) +
            (∑ w ∈ outN D v, psiGfp D r M w) / (r : ℝ))) with hle | hge
        · left; rw [min_eq_left hle]; linarith
        · right; rw [min_eq_right hge]
          rcases le_total (0 : ℝ) ((((secondOutN D v).card : ℝ) - (r : ℝ)) +
              (∑ w ∈ outN D v, psiGfp D r M w) / (r : ℝ)) with h0 | h0
          · rw [max_eq_right h0, max_eq_right (by linarith)]
          · rw [max_eq_left h0]; apply max_le <;> linarith
      exact hA.trans hB
    linarith
  · -- `psiOp (psiGfp) ≤ psiGfp`:
    refine le_ciInf fun t => ?_
    cases t with
    | zero => dsimp only [psiIter, Function.iterate_zero, id_eq]; exact psiOp_le_M _ v
    | succ t =>
      rw [psiIter_succ]
      exact psiOp_mono (psiGfp_le_iter hM t) v

/-- Knaster–Tarski greatest post-fixed point property: any `f ≤ M` with `f ≤ Ψ_M(f)` satisfies `f ≤ gfp(Ψ_M)`. -/
theorem psiGfp_greatest {D : V → V → Prop} [DecidableRel D] {r : ℕ} {M : ℝ}
    {f : V → ℝ} (hfM : ∀ v, f v ≤ M) (hpost : ∀ v, f v ≤ psiOp D r M f v) (v : V) :
    f v ≤ psiGfp D r M v := by
  refine le_ciInf fun t => ?_
  induction t generalizing v with
  | zero => dsimp only [psiIter, Function.iterate_zero, id_eq]; exact hfM v
  | succ t ih =>
    rw [psiIter_succ]
    exact (hpost v).trans (psiOp_mono ih v)

/-- Uncapped lower bound on `psiGfp`: whenever `psiGfp D r M v < M`, exact Bellman `≥` holds! -/
lemma psiGfp_ge_of_lt_M {D : V → V → Prop} [DecidableRel D] {r : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {v : V} (hlt : psiGfp D r M v < M) :
    (((secondOutN D v).card : ℝ) - (r : ℝ)) + (∑ w ∈ outN D v, psiGfp D r M w) / (r : ℝ) ≤
      psiGfp D r M v := by
  have hfix := psiGfp_fixed (D := D) (r := r) hM v
  dsimp only [psiOp] at hfix
  by_cases hMle : M ≤ max (0 : ℝ) ((((secondOutN D v).card : ℝ) - (r : ℝ)) +
      (∑ w ∈ outN D v, psiGfp D r M w) / (r : ℝ))
  · rw [min_eq_left hMle] at hfix; linarith
  · push Not at hMle
    rw [min_eq_right hMle.le] at hfix
    rw [hfix]; exact le_max_right _ _

/-- **EXACT EQUIVALENCE (`M* ≤ M` via `gfp(Ψ_M)`):**
A bounded nonnegative potential `p : V → [0, M]` exists if and only if `psiGfp D r M` itself
clears the Bellman condition at every vertex! -/
theorem boundedPotential_iff_psiGfp {D : V → V → Prop} [DecidableRel D] {r : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    (∃ p : V → ℝ, (∀ v, 0 ≤ p v) ∧ (∀ v, p v ≤ M) ∧
      ∀ v, p v - (∑ w ∈ outN D v, p w) / (r : ℝ) ≤ ((secondOutN D v).card : ℝ) - (r : ℝ)) ↔
    (∀ v, (0 : ℝ) ≤ (((secondOutN D v).card : ℝ) - (r : ℝ)) + (∑ w ∈ outN D v, psiGfp D r M w) / (r : ℝ)) := by
  constructor
  · rintro ⟨p, hp0, hpM, hpineq⟩
    have hpost : ∀ v, p v ≤ psiOp D r M p v := fun v => by
      dsimp only [psiOp]
      refine le_min (hpM v) (le_max_of_le_right ?_)
      linarith [hpineq v]
    have hle : ∀ v, p v ≤ psiGfp D r M v := psiGfp_greatest hpM hpost
    intro v
    have hsum : (∑ w ∈ outN D v, p w) / (r : ℝ) ≤ (∑ w ∈ outN D v, psiGfp D r M w) / (r : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun w _ => hle w) (Nat.cast_nonneg r)
    linarith [hp0 v, hpineq v]
  · intro hnn
    refine ⟨psiGfp D r M, psiGfp_nonneg hM, psiGfp_le_M hM, fun v => ?_⟩
    have hfix := psiGfp_fixed (D := D) (r := r) hM v
    dsimp only [psiOp] at hfix
    have hle : psiGfp D r M v ≤ max (0 : ℝ) ((((secondOutN D v).card : ℝ) - (r : ℝ)) +
        (∑ w ∈ outN D v, psiGfp D r M w) / (r : ℝ)) := by
      rw [hfix]; exact min_le_right _ _
    rw [max_eq_right (hnn v)] at hle
    linarith

/-- Exact `psiGfp = M - q*` duality with any Snell-envelope fixed point `q* ∈ [0, M]^V`. -/
theorem psiGfp_ge_M_sub_snell {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 0 < r)
    (hreg : IsOutRegular D r) {M : ℝ} {q : V → ℝ}
    (hq0 : ∀ v, 0 ≤ q v)
    (hq_ge : ∀ v, ((r : ℝ) - ((secondOutN D v).card : ℝ)) + (∑ w ∈ outN D v, q w) / (r : ℝ) ≤ q v) :
    ∀ v, M - q v ≤ psiGfp D r M v := by
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have havg_M : ∀ v, (∑ w ∈ outN D v, (M - q w)) / (r : ℝ) = M - (∑ w ∈ outN D v, q w) / (r : ℝ) := fun v => by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hreg v, sub_div, mul_div_cancel_left₀ _ hrp.ne']
  refine psiGfp_greatest (fun v => by linarith [hq0 v]) (fun v => ?_)
  dsimp only [psiOp]
  rw [havg_M v]
  exact le_min (by linarith [hq0 v]) (le_max_of_le_right (by linarith [hq_ge v]))

/-- Direct 1-line bridge from `psiGfp` to `WMF-1`, `TargetB`, `TargetC`, and Thomassé 6.35! -/
theorem wmf1_and_thomasse635_of_psiGfp {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 0 < r)
    (hreg : IsOutRegular D r)
    (hpsi : ∀ v, (0 : ℝ) ≤ (((secondOutN D v).card : ℝ) - (r : ℝ)) + (∑ w ∈ outN D v, psiGfp D r (r : ℝ) w) / (r : ℝ)) :
    (∀ α, IsStationary D r α → WMF1 D α ∧ TargetB D r α ∧ TargetC D r α) ∧
    (0 : ℝ) ≤ (∑ v, max (0 : ℝ) (((inN D v).card : ℝ) - (r : ℝ))) +
      ∑ v, (((secondOutN D v).card : ℝ) - (r : ℝ)) := by
  obtain ⟨p, hp0, hpM, hpineq⟩ := (boundedPotential_iff_psiGfp (Nat.cast_nonneg r)).mpr hpsi
  refine ⟨fun α hst => ⟨wmf1_of_bounded_potential hr hreg hst le_rfl p hp0 hpM hpineq,
      targetB_of_bounded_potential hr hst p hp0 hpM hpineq,
      targetC_of_bounded_potential hr hreg hst p hp0 hpM hpineq⟩, ?_⟩
  have hth := thomasse635_of_bounded_potential hr p hp0 hpM hpineq
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  rw [div_self hrp.ne', one_mul] at hth
  exact hth

end UnifiedGfp

/-- Direct 1-line capstone bridge from `psiGfp` (at ANY finite `M ≥ 0`) to full literal `CH(3)`! -/
theorem literal_CH3_of_psiGfp {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r) (hsize : n ≤ 3 * r)
    (hpsi : ∀ (D' : Fin n → Fin n → Prop) [DecidableRel D'],
      IsQFree D' 3 → IsOutRegular D' r →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ v : Fin n,
        (0 : ℝ) ≤ (((secondOutN D' v).card : ℝ) - (r : ℝ)) +
          (∑ w ∈ outN D' v, psiGfp D' r M w) / (r : ℝ)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  refine literal_CH3_of_bounded_potential hn hr hloop hdeg hsize ?_
  intro D' _ hfree' hreg'
  obtain ⟨M, hM, hnn⟩ := hpsi D' hfree' hreg'
  obtain ⟨p, hp0, hpM, hpineq⟩ := (boundedPotential_iff_psiGfp (D := D') (r := r) hM).mpr hnn
  exact ⟨M, p, hp0, hpM, hpineq⟩

/-! ## Section 2: Exact One-Line Farkas Dual of `M* ≤ M` and `M* ≤ r` (via Sion Minimax) -/

section ExactFarkasDual

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma sum_inN_eq_sum_outN {D : V → V → Prop} [DecidableRel D] (μ p : V → ℝ) :
    (∑ v : V, μ v * ∑ w ∈ outN D v, p w) = ∑ w : V, p w * ∑ u ∈ inN D w, μ u := by
  have h1 : (∑ v : V, μ v * ∑ w ∈ outN D v, p w) =
      ∑ v : V, ∑ w : V, if D v w then μ v * p w else 0 :=
    sum_congr rfl fun v _ => by
      rw [mul_sum, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext w; simp [mem_outN]
  have h2 : (∑ w : V, p w * ∑ u ∈ inN D w, μ u) =
      ∑ w : V, ∑ v : V, if D v w then μ v * p w else 0 :=
    sum_congr rfl fun w _ => by
      rw [mul_sum, ← sum_filter]
      refine sum_congr ?_ fun v _ => by ring
      ext v; simp [mem_inN]
  rw [h1, h2, sum_comm]

omit [DecidableEq V] in
private lemma sum_inflow_balance {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hreg : IsOutRegular D r) (μ : V → ℝ) :
    (∑ w : V, (∑ u ∈ inN D w, μ u)) = ∑ w : V, (r : ℝ) * μ w := by
  have h := sum_inN_eq_sum_outN (D := D) μ (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  rw [← h]
  refine sum_congr rfl fun v _ => by rw [hreg v]; ring

private lemma sum_max_pos_eq_neg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hzero : ∑ i ∈ s, f i = 0) :
    (∑ i ∈ s, max (0 : ℝ) (f i)) = ∑ i ∈ s, max (0 : ℝ) (-f i) := by
  have hpt : ∀ i ∈ s, max (0 : ℝ) (f i) - max (0 : ℝ) (-f i) = f i := fun i _ => by
    rcases le_total (0 : ℝ) (f i) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hsub : (∑ i ∈ s, max (0 : ℝ) (f i)) - (∑ i ∈ s, max (0 : ℝ) (-f i)) = ∑ i ∈ s, f i := by
    rw [← sum_sub_distrib]; exact sum_congr rfl hpt
  linarith

/-- **EXACT FARKAS DUAL OF BOUNDED POTENTIALS `p ∈ [0, M]^V` (arbitrary `r ≥ 1`, `M ≥ 0`):**
Proved directly from Sion's minimax theorem on `[0, M]^V × Δ(V)`! -/
theorem boundedPotential_iff_farkas [Nonempty V] {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 0 < r) (hreg : IsOutRegular D r) {M : ℝ} (hM : 0 ≤ M) :
    (∃ p : V → ℝ, (∀ v, 0 ≤ p v) ∧ (∀ v, p v ≤ M) ∧
      ∀ v, p v - (∑ w ∈ outN D v, p w) / (r : ℝ) ≤ ((secondOutN D v).card : ℝ) - (r : ℝ)) ↔
    (∀ μ : V → ℝ, (∀ v, 0 ≤ μ v) →
      (0 : ℝ) ≤ (∑ v, μ v * (((secondOutN D v).card : ℝ) - (r : ℝ))) +
        (M / (r : ℝ)) * ∑ w, max (0 : ℝ) ((r : ℝ) * μ w - ∑ u ∈ inN D w, μ u)) := by
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrne : (r : ℝ) ≠ 0 := hrp.ne'
  -- Payoff `L(p, μ) = ∑ v, μ v * (|N₂⁺(v)| - r + (∑_{outN v} p)/r - p v)`.
  let L : (V → ℝ) → (V → ℝ) → ℝ := fun p μ =>
    ∑ v : V, μ v * ((((secondOutN D v).card : ℝ) - (r : ℝ)) + (∑ w ∈ outN D v, p w) / (r : ℝ) - p v)
  have hL_swap : ∀ p μ, L p μ =
      (∑ v : V, μ v * (((secondOutN D v).card : ℝ) - (r : ℝ))) +
      ∑ w : V, p w * ((∑ u ∈ inN D w, μ u) / (r : ℝ) - μ w) := fun p μ => by
    dsimp only [L]
    have h1 : (∑ v : V, μ v * ((((secondOutN D v).card : ℝ) - (r : ℝ)) +
          (∑ w ∈ outN D v, p w) / (r : ℝ) - p v)) =
        (∑ v : V, μ v * (((secondOutN D v).card : ℝ) - (r : ℝ))) +
        (∑ v : V, μ v * ∑ w ∈ outN D v, p w) / (r : ℝ) - ∑ v : V, μ v * p v := by
      have hpt : ∀ v, μ v * ((((secondOutN D v).card : ℝ) - (r : ℝ)) +
            (∑ w ∈ outN D v, p w) / (r : ℝ) - p v) =
          μ v * (((secondOutN D v).card : ℝ) - (r : ℝ)) +
          (μ v * ∑ w ∈ outN D v, p w) / (r : ℝ) - μ v * p v := fun v => by ring
      simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← sum_div]
    rw [h1, sum_inN_eq_sum_outN, add_sub_assoc]
    congr 1
    rw [sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ => by ring
  have hmax_sym : ∀ μ : V → ℝ,
      (∑ w : V, max (0 : ℝ) ((∑ u ∈ inN D w, μ u) / (r : ℝ) - μ w)) =
      (∑ w : V, max (0 : ℝ) ((r : ℝ) * μ w - ∑ u ∈ inN D w, μ u)) / (r : ℝ) := fun μ => by
    have hbal : ∑ w : V, ((∑ u ∈ inN D w, μ u) - (r : ℝ) * μ w) = 0 := by
      rw [sum_sub_distrib, sum_inflow_balance hreg μ, sub_self]
    have hflip := sum_max_pos_eq_neg univ (fun w => (∑ u ∈ inN D w, μ u) - (r : ℝ) * μ w) hbal
    have hneg : ∀ w, -((∑ u ∈ inN D w, μ u) - (r : ℝ) * μ w) = (r : ℝ) * μ w - ∑ u ∈ inN D w, μ u :=
      fun _ => by ring
    simp_rw [hneg] at hflip
    rw [← hflip, sum_div]
    refine sum_congr rfl fun w _ => ?_
    have hdiv : (∑ u ∈ inN D w, μ u) / (r : ℝ) - μ w = ((∑ u ∈ inN D w, μ u) - (r : ℝ) * μ w) / (r : ℝ) := by
      field_simp [hrne]
    rw [hdiv]
    rcases le_total (0 : ℝ) ((∑ u ∈ inN D w, μ u) - (r : ℝ) * μ w) with h | h
    · rw [max_eq_right h, max_eq_right (div_nonneg h hrp.le)]
    · rw [max_eq_left h, max_eq_left (div_nonpos_of_nonpos_of_nonneg h hrp.le), zero_div]
  constructor
  · rintro ⟨p, hp0, hpM, hpineq⟩ μ hμ0
    have hLnn : 0 ≤ L p μ := sum_nonneg fun v _ => mul_nonneg (hμ0 v) (by linarith [hpineq v])
    have hLle : L p μ ≤ (∑ v : V, μ v * (((secondOutN D v).card : ℝ) - (r : ℝ))) +
        M * ∑ w : V, max (0 : ℝ) ((∑ u ∈ inN D w, μ u) / (r : ℝ) - μ w) := by
      rw [hL_swap, mul_sum]
      refine add_le_add le_rfl (sum_le_sum fun w _ => ?_)
      rcases le_total (0 : ℝ) ((∑ u ∈ inN D w, μ u) / (r : ℝ) - μ w) with h | h
      · rw [max_eq_right h]; nlinarith [hpM w]
      · rw [max_eq_left h, mul_zero]; nlinarith [hp0 w]
    rw [hmax_sym μ] at hLle
    have hmul : M * ((∑ w : V, max (0 : ℝ) ((r : ℝ) * μ w - ∑ u ∈ inN D w, μ u)) / (r : ℝ)) =
        (M / (r : ℝ)) * ∑ w : V, max (0 : ℝ) ((r : ℝ) * μ w - ∑ u ∈ inN D w, μ u) := by ring
    linarith
  · intro hdual
    -- Apply Sion minimax on `X = Δ(V)` (minimizer `μ`) and `Y = [0, M]^V` (maximizer `p`)!
    let X : Set (V → ℝ) := LeanCH.BR.FiniteDual.simplex (V := V)
    let Y : Set (V → ℝ) := Set.Icc (fun _ : V => (0 : ℝ)) (fun _ => M)
    have hX_ne : X.Nonempty := LeanCH.BR.FiniteDual.simplex_nonempty
    have hX_conv : Convex ℝ X := LeanCH.BR.FiniteDual.simplex_convex
    have hX_comp : IsCompact X := LeanCH.BR.FiniteDual.simplex_compact
    have hY_ne : Y.Nonempty := ⟨fun _ => 0, fun _ => le_rfl, fun _ => hM⟩
    have hY_conv : Convex ℝ Y := convex_Icc _ _
    have hY_comp : IsCompact Y := isCompact_Icc
    -- Linear maps in `μ` (fixed `p`) and affine maps in `p` (fixed `μ`):
    have hcont_μ : ∀ p : V → ℝ, Continuous (fun μ : V → ℝ => L p μ) := fun p => by
      dsimp only [L]; fun_prop
    have hcont_p : ∀ μ : V → ℝ, Continuous (fun p : V → ℝ => L p μ) := fun μ => by
      dsimp only [L]; fun_prop
    have hconv_μ : ∀ p : V → ℝ, ConvexOn ℝ X (fun μ => L p μ) := fun p => by
      refine ⟨hX_conv, fun x _ y _ a b _ _ _ => ?_⟩
      dsimp only [L]
      have hlin : (∑ v : V, (a • x + b • y) v * ((((secondOutN D v).card : ℝ) - (r : ℝ)) +
            (∑ w ∈ outN D v, p w) / (r : ℝ) - p v)) =
          a * (∑ v : V, x v * ((((secondOutN D v).card : ℝ) - (r : ℝ)) +
            (∑ w ∈ outN D v, p w) / (r : ℝ) - p v)) +
          b * (∑ v : V, y v * ((((secondOutN D v).card : ℝ) - (r : ℝ)) +
            (∑ w ∈ outN D v, p w) / (r : ℝ) - p v)) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum, mul_assoc]
      rw [hlin]; simp only [smul_eq_mul]; exact le_rfl
    have hconc_p : ∀ μ : V → ℝ, ConcaveOn ℝ Y (fun p => L p μ) := fun μ => by
      refine ⟨hY_conv, fun x _ y _ a b _ _ hab => ?_⟩
      have hlin : L (a • x + b • y) μ = a * L x μ + b * L y μ := by
        rw [hL_swap, hL_swap, hL_swap]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, ← mul_sum, mul_assoc]
        calc (∑ v, μ v * (((secondOutN D v).card : ℝ) - (r : ℝ))) +
              (a * (∑ w, x w * ((∑ u ∈ inN D w, μ u) / (r : ℝ) - μ w)) +
               b * (∑ w, y w * ((∑ u ∈ inN D w, μ u) / (r : ℝ) - μ w)))
            = (a + b) * (∑ v, μ v * (((secondOutN D v).card : ℝ) - (r : ℝ))) +
              a * (∑ w, x w * ((∑ u ∈ inN D w, μ u) / (r : ℝ) - μ w)) +
              b * (∑ w, y w * ((∑ u ∈ inN D w, μ u) / (r : ℝ) - μ w)) := by rw [hab, one_mul]; ring
          _ = a * ((∑ v, μ v * (((secondOutN D v).card : ℝ) - (r : ℝ))) +
                ∑ w, x w * ((∑ u ∈ inN D w, μ u) / (r : ℝ) - μ w)) +
              b * ((∑ v, μ v * (((secondOutN D v).card : ℝ) - (r : ℝ))) +
                ∑ w, y w * ((∑ u ∈ inN D w, μ u) / (r : ℝ) - μ w)) := by ring
      dsimp only
      rw [hlin]; simp only [smul_eq_mul]; exact le_rfl
    obtain ⟨μs, hμsX, ps, hpsY, hsaddle⟩ := Sion.exists_isSaddlePointOn
      (f := fun μ p => L p μ) hX_ne hX_conv hX_comp
      (fun p _ => (hcont_μ p).lowerSemicontinuous.lowerSemicontinuousOn X)
      (fun p _ => (hconv_μ p).quasiconvexOn)
      hY_conv hY_ne hY_comp
      (fun μ _ => (hcont_p μ).upperSemicontinuous.upperSemicontinuousOn Y)
      (fun μ _ => (hconc_p μ).quasiconcaveOn)
    -- Choose `p_best ∈ Y` attaining the max against `μs`:
    let p_best : V → ℝ := fun w => if 0 ≤ (∑ u ∈ inN D w, μs u) / (r : ℝ) - μs w then M else 0
    have hp_bestY : p_best ∈ Y := ⟨fun w => by dsimp only [p_best]; split_ifs <;> linarith,
      fun w => by dsimp only [p_best]; split_ifs <;> linarith⟩
    have hL_best : L p_best μs = (∑ v : V, μs v * (((secondOutN D v).card : ℝ) - (r : ℝ))) +
        (M / (r : ℝ)) * ∑ w : V, max (0 : ℝ) ((r : ℝ) * μs w - ∑ u ∈ inN D w, μs u) := by
      rw [hL_swap]
      have hterm : ∑ w : V, p_best w * ((∑ u ∈ inN D w, μs u) / (r : ℝ) - μs w) =
          M * ∑ w : V, max (0 : ℝ) ((∑ u ∈ inN D w, μs u) / (r : ℝ) - μs w) := by
        rw [mul_sum]
        refine sum_congr rfl fun w _ => ?_
        dsimp only [p_best]
        split_ifs with h
        · rw [max_eq_right h]
        · push Not at h; rw [max_eq_left h.le, zero_mul, mul_zero]
      rw [hterm, hmax_sym μs]; ring
    have hL_nn : 0 ≤ L ps μs := by
      have h1 := hdual μs hμsX.1
      have h2 := hsaddle μs hμsX p_best hp_bestY
      linarith
    refine ⟨ps, hpsY.1, hpsY.2, fun v => ?_⟩
    have hv := hsaddle (LeanCH.BR.FiniteDual.point v) (LeanCH.BR.FiniteDual.point_mem v) ps hpsY
    have hpt : L ps (LeanCH.BR.FiniteDual.point v) =
        (((secondOutN D v).card : ℝ) - (r : ℝ)) + (∑ w ∈ outN D v, ps w) / (r : ℝ) - ps v := by
      dsimp only [L, LeanCH.BR.FiniteDual.point]
      simp [ite_mul]
    linarith

/-- **BREATHTAKING ONE-LINE FARKAS DUAL AT `M = r`:**
`M* ≤ r` holds on an `r`-out-regular digraph `D` if and only if for EVERY `μ : V → ℝ≥0`,
`∑ v, min (r * μ v) (∑ u ∈ inN D v, μ u) ≤ ∑ v, μ v * |N₂⁺(v)|`!
Simultaneously subsumes `TargetB` (`μ = α`), `WMF-1` (`μ = α · 1_U`), Thomassé Conjecture 6.35
(`μ = 1_V`), and `r`-regular `MF-1` (`μ = 1_U`)! -/
theorem boundedPotential_r_iff_min_inflow [Nonempty V] {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 0 < r) (hreg : IsOutRegular D r) :
    (∃ p : V → ℝ, (∀ v, 0 ≤ p v) ∧ (∀ v, p v ≤ (r : ℝ)) ∧
      ∀ v, p v - (∑ w ∈ outN D v, p w) / (r : ℝ) ≤ ((secondOutN D v).card : ℝ) - (r : ℝ)) ↔
    (∀ μ : V → ℝ, (∀ v, 0 ≤ μ v) →
      ∑ v, min ((r : ℝ) * μ v) (∑ u ∈ inN D v, μ u) ≤ ∑ v, μ v * ((secondOutN D v).card : ℝ)) := by
  rw [boundedPotential_iff_farkas hr hreg (Nat.cast_nonneg r)]
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h1 : (r : ℝ) / (r : ℝ) = 1 := div_self hrp.ne'
  simp_rw [h1, one_mul]
  constructor <;> intro h μ hμ
  · have h' := h μ hμ
    have hrew : (∑ v : V, μ v * (((secondOutN D v).card : ℝ) - (r : ℝ))) +
          (∑ w : V, max (0 : ℝ) ((r : ℝ) * μ w - ∑ u ∈ inN D w, μ u)) =
        (∑ v : V, μ v * ((secondOutN D v).card : ℝ)) -
          ∑ v : V, min ((r : ℝ) * μ v) (∑ u ∈ inN D v, μ u) := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      rcases le_total ((r : ℝ) * μ v) (∑ u ∈ inN D v, μ u) with hle | hge
      · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
      · rw [min_eq_right hge, max_eq_right (by linarith)]; ring
    linarith
  · have h' := h μ hμ
    have hrew : (∑ v : V, μ v * (((secondOutN D v).card : ℝ) - (r : ℝ))) +
          (∑ w : V, max (0 : ℝ) ((r : ℝ) * μ w - ∑ u ∈ inN D w, μ u)) =
        (∑ v : V, μ v * ((secondOutN D v).card : ℝ)) -
          ∑ v : V, min ((r : ℝ) * μ v) (∑ u ∈ inN D v, μ u) := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      rcases le_total ((r : ℝ) * μ v) (∑ u ∈ inN D v, μ u) with hle | hge
      · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
      · rw [min_eq_right hge, max_eq_right (by linarith)]; ring
    linarith

end ExactFarkasDual

/-! ## Section 3: Lovász Submodular Uncrossing & Ambient `E`-Compensation Lemma -/

section SubmodularAndECompensation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exterior out-neighborhood `b⁺(S) = (⋃_{x ∈ S} N⁺(x)) \ S`. -/
def extOutN (D : V → V → Prop) [DecidableRel D] (S : Finset V) : Finset V :=
  S.biUnion (outN D) \ S

/-- Submodularity of the exterior out-neighborhood boundary `S ↦ |extOutN D S|`. -/
theorem extOutN_submodular {D : V → V → Prop} [DecidableRel D] (A B : Finset V) :
    (extOutN D (A ∪ B)).card + (extOutN D (A ∩ B)).card ≤
      (extOutN D A).card + (extOutN D B).card := by
  -- For every `z : V`, indicator `1_{z ∈ ext(A∪B)} + 1_{z ∈ ext(A∩B)} ≤ 1_{z ∈ ext(A)} + 1_{z ∈ ext(B)}`!
  have hcard : ∀ S : Finset V, (extOutN D S).card = ∑ z : V, if z ∈ extOutN D S then 1 else 0 := fun S => by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext z; simp
  rw [hcard, hcard, hcard, hcard, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases hAB : z ∈ extOutN D (A ∪ B) <;> by_cases hi : z ∈ extOutN D (A ∩ B)
  · -- Both `1`! Then `z ∉ A ∪ B`, and `z` has an in-neighbor in `A ∩ B`, so `z ∈ ext A` AND `z ∈ ext B`!
    obtain ⟨hzu, hz_notU⟩ := mem_sdiff.mp hAB
    obtain ⟨w, hwI, hzw⟩ := mem_biUnion.mp (mem_sdiff.mp hi).1
    have hzA : z ∈ extOutN D A :=
      mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w, (mem_inter.mp hwI).1, hzw⟩, fun h => hz_notU (mem_union_left B h)⟩
    have hzB : z ∈ extOutN D B :=
      mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w, (mem_inter.mp hwI).2, hzw⟩, fun h => hz_notU (mem_union_right A h)⟩
    simp [hAB, hi, hzA, hzB]
  · -- `z ∈ ext(A ∪ B)`, `z ∉ ext(A ∩ B)`: `z` has an in-neighbor in `A` or `B` and `z ∉ A ∪ B`.
    obtain ⟨hzu, hz_notU⟩ := mem_sdiff.mp hAB
    obtain ⟨w, hwU, hzw⟩ := mem_biUnion.mp hzu
    rcases mem_union.mp hwU with hwA | hwB
    · have hzA : z ∈ extOutN D A :=
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w, hwA, hzw⟩, fun h => hz_notU (mem_union_left B h)⟩
      simp only [hAB, hi, hzA, ↓reduceIte, add_zero]; omega
    · have hzB : z ∈ extOutN D B :=
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w, hwB, hzw⟩, fun h => hz_notU (mem_union_right A h)⟩
      simp only [hAB, hi, hzB, ↓reduceIte, add_zero]; omega
  · -- `z ∉ ext(A ∪ B)`, `z ∈ ext(A ∩ B)`: `z` has an in-neighbor in `A ∩ B` and `z ∉ A ∩ B`!
    obtain ⟨hzi, hz_notI⟩ := mem_sdiff.mp hi
    obtain ⟨w, hwI, hzw⟩ := mem_biUnion.mp hzi
    by_cases hzA' : z ∈ A
    · have hz_notB : z ∉ B := fun h => hz_notI (mem_inter.mpr ⟨hzA', h⟩)
      have hzB : z ∈ extOutN D B := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w, (mem_inter.mp hwI).2, hzw⟩, hz_notB⟩
      simp only [hAB, hi, hzB, ↓reduceIte, zero_add]; omega
    · have hzA : z ∈ extOutN D A := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w, (mem_inter.mp hwI).1, hzw⟩, hzA'⟩
      simp only [hAB, hi, hzA, ↓reduceIte, zero_add]; omega
  · simp [hAB, hi]

/-- In any oriented (`2`-free) digraph, `secondOutN D u = extOutN D (outN D u)`. -/
lemma secondOutN_eq_extOutN {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2) (u : V) :
    secondOutN D u = extOutN D (outN D u) := by
  ext z
  simp only [mem_secondOutN, extOutN, mem_sdiff, mem_biUnion, mem_outN]
  constructor
  · rintro ⟨_, hnuz, y, huy, hyz⟩
    exact ⟨⟨y, huy, hyz⟩, hnuz⟩
  · rintro ⟨⟨y, huy, hyz⟩, hnuz⟩
    exact ⟨fun h => isQFree_asymm (le_refl 2) hf2 huy (h ▸ hyz), hnuz, y, huy, hyz⟩

/-- **Lovász Submodular Uncrossing Inequality for Any List of Subsets:**
`∑_{i ∈ range m} b⁺(S_i) ≥ ∑_{k=1}^m b⁺({w : |{i : w ∈ S_i}| ≥ k})`. -/
lemma extOutN_uncross_finset {ι : Type*} [DecidableEq ι] {D : V → V → Prop} [DecidableRel D]
    (I : Finset ι) (S : ι → Finset V) :
    ∑ k ∈ Finset.Icc 1 I.card, (extOutN D (univ.filter fun w => k ≤ (I.filter fun i => w ∈ S i).card)).card ≤
      ∑ i ∈ I, (extOutN D (S i)).card := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [card_insert_of_notMem ha, sum_insert ha]
    -- Let `L k` be the `k`-th level set for `I`, and `L' k` for `insert a I`.
    let L : ℕ → Finset V := fun k => univ.filter fun w => k ≤ (I.filter fun i => w ∈ S i).card
    let L' : ℕ → Finset V := fun k => univ.filter fun w => k ≤ ((insert a I).filter fun i => w ∈ S i).card
    -- Observe: `L' 1 = S a ∪ L 1`, `L' (k + 1) = (S a ∩ L k) ∪ L (k + 1)`, and `S a ∩ L (I.card + 1) = ∅`!
    -- Even cleaner: build `A_k := S a ∩ L k` (`A_0 = S a`, `A_{I.card + 1} = ∅`).
    -- Then `A_k ∪ L (k + 1) = L' (k + 1)` and `A_k ∩ L (k + 1) = A_{k + 1}`!
    let A : ℕ → Finset V := fun k => if k = 0 then S a else S a ∩ L k
    have hA_step : ∀ k : ℕ, 1 ≤ k →
        A (k - 1) ∪ L k = L' k ∧ A (k - 1) ∩ L k = A k := fun k hk => by
      have hcnt : ∀ w : V, ((insert a I).filter fun i => w ∈ S i).card =
          (I.filter fun i => w ∈ S i).card + (if w ∈ S a then 1 else 0) := fun w => by
        rw [filter_insert]; split_ifs with hwa
        · rw [card_insert_of_notMem (fun hm => ha (mem_filter.mp hm).1)]
        · omega
      constructor
      · ext w
        simp only [A, L, L', mem_union, mem_filter, mem_univ, true_and, hcnt w]
        rcases eq_or_ne (k - 1) 0 with hk1 | hk1
        · simp only [hk1, ↓reduceIte]
          have hkeq : k = 1 := by omega
          subst hkeq
          by_cases hwa : w ∈ S a
          · simp [hwa]
          · simp [hwa]
        · simp only [hk1, ↓reduceIte, mem_inter, mem_filter, mem_univ, true_and]
          by_cases hwa : w ∈ S a
          · simp only [hwa, ↓reduceIte, true_and]; omega
          · simp only [hwa, ↓reduceIte, false_and, false_or, add_zero]
      · ext w
        have hk0 : k ≠ 0 := by omega
        simp only [A, L, hk0, ↓reduceIte, mem_inter, mem_filter, mem_univ, true_and]
        rcases eq_or_ne (k - 1) 0 with hk1 | hk1
        · simp only [hk1, ↓reduceIte]
        · simp only [hk1, ↓reduceIte, mem_inter, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨⟨hwa, _⟩, hge⟩; exact ⟨hwa, hge⟩
          · rintro ⟨hwa, hge⟩; exact ⟨⟨hwa, by omega⟩, hge⟩
    have htele : ∀ m : ℕ,
        (∑ k ∈ Finset.Icc 1 m, (extOutN D (L' k)).card) + (extOutN D (A m)).card ≤
        (extOutN D (S a)).card + ∑ k ∈ Finset.Icc 1 m, (extOutN D (L k)).card := fun m => by
      induction m with
      | zero => simp [A]
      | succ m ihm =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hIcc, sum_insert hnot, sum_insert hnot]
        obtain ⟨hu, hi⟩ := hA_step (m + 1) (by omega)
        have hsub := extOutN_submodular (D := D) (A m) (L (m + 1))
        simp only [Nat.add_sub_cancel] at hu hi
        rw [hu, hi] at hsub
        omega
    have hA_end : A (I.card + 1) = ∅ := by
      have hne0 : I.card + 1 ≠ 0 := by omega
      dsimp only [A, L]
      simp only [hne0, ↓reduceIte]
      ext w
      simp only [mem_inter, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and, not_le]
      intro _
      have hle : (I.filter fun i => w ∈ S i).card ≤ I.card := card_filter_le _ _
      omega
    have hL_end : L (I.card + 1) = ∅ := by
      dsimp only [L]; ext w
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_le]
      have hle : (I.filter fun i => w ∈ S i).card ≤ I.card := card_filter_le _ _
      omega
    have hstep_end := htele (I.card + 1)
    have hIcc_end : Finset.Icc 1 (I.card + 1) = insert (I.card + 1) (Finset.Icc 1 I.card) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot_end : I.card + 1 ∉ Finset.Icc 1 I.card := by simp
    have h0 : (extOutN D ∅).card = 0 := by simp [extOutN]
    rw [hA_end, h0, add_zero] at hstep_end
    have hsum_L : ∑ k ∈ Finset.Icc 1 (I.card + 1), (extOutN D (L k)).card =
        ∑ k ∈ Finset.Icc 1 I.card, (extOutN D (L k)).card := by
      rw [hIcc_end, sum_insert hnot_end, hL_end, h0, zero_add]
    rw [hsum_L] at hstep_end
    dsimp only [L, L'] at hstep_end
    exact hstep_end.trans (by omega)

/-- **Lovász Submodular Uncrossing on `N⁺(v)`:**
`∑_{k=1}^{|N⁺(v)|} b⁺(L_k(v)) ≤ ∑_{u ∈ N⁺(v)} |N₂⁺(u)|` for every vertex `v` in any oriented digraph! -/
theorem lovasz_secondOutN_uncrossing {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) (v : V) :
    ∑ k ∈ Finset.Icc 1 (outN D v).card,
        (extOutN D (univ.filter fun w => k ≤ ((outN D v).filter fun u => D u w).card)).card ≤
      ∑ u ∈ outN D v, (secondOutN D u).card := by
  have h := extOutN_uncross_finset (D := D) (outN D v) (outN D)
  have heq1 : (∑ u ∈ outN D v, (extOutN D (outN D u)).card) = ∑ u ∈ outN D v, (secondOutN D u).card :=
    sum_congr rfl fun u _ => by rw [secondOutN_eq_extOutN hf2 u]
  rw [heq1] at h
  exact (le_of_eq (sum_congr rfl fun k _ => by
    congr 2; ext w; simp [mem_outN])).trans h

/-- **Ambient `E`-Compensation Lemma (Gap 2 Fix):**
In any `r`-out-regular oriented digraph `D`, for any subset `K : Finset V` with `E := extOutN D K`
and `e(E → K) = 0`, and any `w ∈ K`, `z ∈ outN D w ∩ K`:
1. `|N⁺_K(w)| - |N⁺_K(z)| ≤ |N₂⁺(w) ∩ E|`,
2. For any `z* ∈ outN D w ∩ K` with `c = |N⁺(z*) ∩ (N⁺(w) ∩ K)|`,
   `|N⁺_K(w)| - c ≤ |N₂⁺(w) ∩ K| + |N₂⁺(w) ∩ E|` (hence `|N⁺_K(w)| ≤ |N₂⁺(w) ∩ (K ∪ E)|`
   POINTWISE whenever `D[N⁺_K(w)]` has a sink `z*`!). -/
theorem ambient_E_compensation_lemma {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hf2 : IsQFree D 2) (hreg : IsOutRegular D r) (K : Finset V)
    {w z : V} (hwK : w ∈ K) (hz : z ∈ outN D w ∩ K) :
    (outN D w ∩ K).card - (outN D z ∩ K).card ≤ (secondOutN D w ∩ extOutN D K).card ∧
    (outN D w ∩ K).card - (outN D z ∩ (outN D w ∩ K)).card ≤
      (secondOutN D w ∩ K).card + (secondOutN D w ∩ extOutN D K).card := by
  have hwz : D w z := mem_outN.mp (mem_inter.mp hz).1
  have hzK : z ∈ K := (mem_inter.mp hz).2
  have hout_K_sub : ∀ x ∈ K, outN D x \ K ⊆ extOutN D K := fun x hx y hy =>
    mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x, hx, (mem_sdiff.mp hy).1⟩, (mem_sdiff.mp hy).2⟩
  have hsubE : (outN D z \ K) \ (outN D w \ K) ⊆ secondOutN D w ∩ extOutN D K := fun y hy => by
    obtain ⟨hyz, hyw⟩ := mem_sdiff.mp hy
    have hDzy : D z y := mem_outN.mp (mem_sdiff.mp hyz).1
    have hy_notK : y ∉ K := (mem_sdiff.mp hyz).2
    refine mem_inter.mpr ⟨mem_secondOutN.mpr ⟨fun h => hy_notK (h ▸ hwK), fun hwy =>
      hyw (mem_sdiff.mpr ⟨mem_outN.mpr hwy, hy_notK⟩), z, hwz, hDzy⟩, hout_K_sub z hzK hyz⟩
  have hsd_w := card_sdiff_add_card_inter (outN D w) K
  have hsd_z := card_sdiff_add_card_inter (outN D z) K
  rw [hreg w] at hsd_w; rw [hreg z] at hsd_z
  have hcardE : (outN D z \ K).card - (outN D w \ K).card ≤ (secondOutN D w ∩ extOutN D K).card := by
    have h1 := card_sdiff_add_card_inter (outN D z \ K) (outN D w \ K)
    have h2 : ((outN D z \ K) ∩ (outN D w \ K)).card ≤ (outN D w \ K).card := card_le_card inter_subset_right
    have h3 : ((outN D z \ K) \ (outN D w \ K)).card ≤ (secondOutN D w ∩ extOutN D K).card := card_le_card hsubE
    omega
  have hpart1 : (outN D w ∩ K).card - (outN D z ∩ K).card ≤ (secondOutN D w ∩ extOutN D K).card := by omega
  -- Part 2: `(outN D z ∩ K) \ (outN D w ∩ K) ⊆ secondOutN D w ∩ K`!
  have hsubK : (outN D z ∩ K) \ (outN D w ∩ K) ⊆ secondOutN D w ∩ K := fun y hy => by
    obtain ⟨hyzK, hy_notwK⟩ := mem_sdiff.mp hy
    have hDzy : D z y := mem_outN.mp (mem_inter.mp hyzK).1
    have hyK : y ∈ K := (mem_inter.mp hyzK).2
    refine mem_inter.mpr ⟨mem_secondOutN.mpr ⟨fun h => isQFree_asymm (le_refl 2) hf2 hwz (h ▸ hDzy),
      fun hwy => hy_notwK (mem_inter.mpr ⟨mem_outN.mpr hwy, hyK⟩), z, hwz, hDzy⟩, hyK⟩
  have hsd_zK := card_sdiff_add_card_inter (outN D z ∩ K) (outN D w ∩ K)
  have hinter_eq : (outN D z ∩ K) ∩ (outN D w ∩ K) = outN D z ∩ (outN D w ∩ K) := by
    ext y; simp only [mem_inter]; tauto
  rw [hinter_eq] at hsd_zK
  have hcardK : (outN D z ∩ K).card - (outN D z ∩ (outN D w ∩ K)).card ≤ (secondOutN D w ∩ K).card := by
    have hle := card_le_card hsubK; omega
  exact ⟨hpart1, by omega⟩

end SubmodularAndECompensation

/-! ## Section 4: Closed-Form Closure of ALL `3`-Out-Regular Oriented Digraphs (`M* ≤ 1`, Arbitrary `3`-Cycles!) -/

section R3OrientedClosure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **CLOSED-FORM `M = 1` BOUNDED POTENTIAL FOR ALL `3`-OUT-REGULAR ORIENTED DIGRAPHS (ARBITRARY `3`-CYCLES!):**
`p(v) := if 4 ≤ |N₂⁺(v)| then 1 else 0` satisfies `0 ≤ p ≤ 1` and
`p(v) - (1/3) ∑_{w ∈ N⁺(v)} p(w) ≤ |N₂⁺(v)| - 3` for EVERY `v ∈ V`! -/
theorem r3_oriented_bounded_potential_one {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) (hreg : IsOutRegular D 3) :
    let p : V → ℝ := fun v => if 4 ≤ (secondOutN D v).card then 1 else 0
    (∀ v, 0 ≤ p v) ∧ (∀ v, p v ≤ 1) ∧
    (∀ v, p v - (∑ w ∈ outN D v, p w) / (3 : ℝ) ≤ ((secondOutN D v).card : ℝ) - (3 : ℝ)) := by
  intro p
  have hp0 : ∀ v, 0 ≤ p v := fun v => by dsimp only [p]; split_ifs <;> norm_num
  have hp1 : ∀ v, p v ≤ 1 := fun v => by dsimp only [p]; split_ifs <;> norm_num
  refine ⟨hp0, hp1, fun v => ?_⟩
  -- Every vertex `v` satisfies `|N₂⁺(v)| ≥ 2`; and if `|N₂⁺(v)| = 2`, EVERY `x ∈ N⁺(v)` has `|N₂⁺(x)| ≥ 4`!
  by_cases hv4 : 4 ≤ (secondOutN D v).card
  · have hsum_nn : 0 ≤ ∑ w ∈ outN D v, p w := sum_nonneg fun w _ => hp0 w
    have hv4R : (4 : ℝ) ≤ ((secondOutN D v).card : ℝ) := by exact_mod_cast hv4
    dsimp only [p]; simp only [hv4, ↓reduceIte]; linarith
  · by_cases hv3 : 3 ≤ (secondOutN D v).card
    · have hsum_nn : 0 ≤ ∑ w ∈ outN D v, p w := sum_nonneg fun w _ => hp0 w
      have hv3R : (3 : ℝ) ≤ ((secondOutN D v).card : ℝ) := by exact_mod_cast hv3
      dsimp only [p]; simp only [hv4, ↓reduceIte]; linarith
    · -- `|N₂⁺(v)| ≤ 2`: prove `|N₂⁺(v)| = 2` AND `∀ x ∈ outN D v, 4 ≤ |N₂⁺(x)|`!
      set H := outN D v
      set B := secondOutN D v
      have hH3 : H.card = 3 := hreg v
      have hB_lt3 : B.card < 3 := by omega
      have hout_sub : ∀ x ∈ H, outN D x \ H ⊆ B := fun x hx y hy => by
        have hxy := mem_outN.mp (mem_sdiff.mp hy).1
        have hy_notH := (mem_sdiff.mp hy).2
        exact mem_secondOutN.mpr ⟨fun h => isQFree_asymm (le_refl 2) hf2 (mem_outN.mp hx) (h ▸ hxy),
          fun hvy => hy_notH (mem_outN.mpr hvy), x, mem_outN.mp hx, hxy⟩
      -- Every `x ∈ H` has `d⁺_H(x) ≥ 1`, else `|outN x \ H| = 3 ≤ |B|`, contradiction!
      have hH_ns : ∀ x ∈ H, 1 ≤ (outN D x ∩ H).card := fun x hx => by
        have hsd := card_sdiff_add_card_inter (outN D x) H
        have hle := card_le_card (hout_sub x hx)
        rw [hreg x] at hsd; omega
      -- In an oriented `3`-vertex digraph, `e(H) ≤ 3`, so `d⁺_H(x) = 1` for EVERY `x ∈ H`!
      have heH_le3 : (∑ x ∈ H, (outN D x ∩ H).card) ≤ 3 := by
        have hle := oriented_edges_le_choose_two hf2 H
        rw [hH3] at hle; omega
      have hH_deg1 : ∀ x ∈ H, (outN D x ∩ H).card = 1 := fun x hx => by
        have hsp := add_sum_erase H (fun z => (outN D z ∩ H).card) hx
        have hge : H.card - 1 ≤ ∑ z ∈ H.erase x, (outN D z ∩ H).card := by
          calc H.card - 1 = (H.erase x).card := (card_erase_of_mem hx).symm
            _ = ∑ _z ∈ H.erase x, 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ z ∈ H.erase x, (outN D z ∩ H).card := sum_le_sum fun z hz => hH_ns z (mem_of_mem_erase hz)
        have := hH_ns x hx; omega
      -- Hence `|outN x \ H| = 2` for every `x ∈ H`, forcing `|B| = 2` and `x → B` complete!
      have hB2 : B.card = 2 := by
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
        have hsd := card_sdiff_add_card_inter (outN D x0) H
        have hle := card_le_card (hout_sub x0 hx0)
        rw [hreg x0, hH_deg1 x0 hx0] at hsd; omega
      have hx_allB : ∀ x ∈ H, ∀ b ∈ B, D x b := fun x hx b hb => by
        have hsd := card_sdiff_add_card_inter (outN D x) H
        rw [hreg x, hH_deg1 x hx] at hsd
        have heq : outN D x \ H = B := Finset.eq_of_subset_of_card_le (hout_sub x hx) (by omega)
        exact mem_outN.mp (mem_sdiff.mp (heq.symm ▸ hb)).1
      -- Pick a sink `b* ∈ B` (`|B| = 2`, oriented ⇒ at least one sink `b*` in `B`!):
      have hb_sink : ∃ bStar ∈ B, outN D bStar ∩ B = ∅ := by
        obtain ⟨b1, b2, h12, hBeq⟩ := Finset.card_eq_two.mp hB2
        by_cases h12D : D b1 b2
        · refine ⟨b2, hBeq ▸ mem_insert_of_mem (mem_singleton_self b2), eq_empty_iff_forall_notMem.mpr fun z hz => ?_⟩
          have hzB := (mem_inter.mp hz).2; rw [hBeq] at hzB
          rcases mem_insert.mp hzB with hzb1 | hzb2
          · exact isQFree_asymm (le_refl 2) hf2 h12D (hzb1 ▸ mem_outN.mp (mem_inter.mp hz).1)
          · have hzb2' : z = b2 := mem_singleton.mp hzb2
            have hDz : D b2 z := mem_outN.mp (mem_inter.mp hz).1
            exact isQFree_irrefl (by omega) hf2 b2 (hzb2' ▸ hDz)
        · refine ⟨b1, hBeq ▸ mem_insert_self b1 _, eq_empty_iff_forall_notMem.mpr fun z hz => ?_⟩
          have hzB := (mem_inter.mp hz).2; rw [hBeq] at hzB
          rcases mem_insert.mp hzB with hzb1 | hzb2
          · have hDz : D b1 z := mem_outN.mp (mem_inter.mp hz).1
            exact isQFree_irrefl (by omega) hf2 b1 (hzb1 ▸ hDz)
          · exact h12D (mem_singleton.mp hzb2 ▸ mem_outN.mp (mem_inter.mp hz).1)
      obtain ⟨bStar, hbStarB, hbStarSink⟩ := hb_sink
      -- Every `x ∈ H` has `outN D bStar ⊆ N₂⁺(x)` (size 3) PLUS its unique 2-step vertex `z_x ∈ H \ {x, y_x}`!
      have hH_all4 : ∀ x ∈ H, 4 ≤ (secondOutN D x).card := fun x hx => by
        have hx_pos : 0 < (outN D x ∩ H).card := by have := hH_ns x hx; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hx_pos
        have hxy : D x y := mem_outN.mp (mem_inter.mp hy).1
        have hyH : y ∈ H := (mem_inter.mp hy).2
        have hxy_ne : x ≠ y := fun h => isQFree_irrefl (by omega) hf2 x (h ▸ hxy)
        have hx_outH : outN D x ∩ H = {y} :=
          (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr hy) (by rw [hH_deg1 x hx, card_singleton])).symm
        have hy_pos : 0 < (outN D y ∩ H).card := by have := hH_ns y hyH; omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hy_pos
        have hyz : D y z := mem_outN.mp (mem_inter.mp hz).1
        have hzH : z ∈ H := (mem_inter.mp hz).2
        have hzx_ne : z ≠ x := fun h => isQFree_asymm (le_refl 2) hf2 hxy (h ▸ hyz)
        have hzy_ne : z ≠ y := fun h => isQFree_irrefl (by omega) hf2 y (h ▸ hyz)
        have hz_N2x : z ∈ secondOutN D x := by
          refine mem_secondOutN.mpr ⟨hzx_ne, fun hxz => ?_, y, hxy, hyz⟩
          have hm : z ∈ outN D x ∩ H := mem_inter.mpr ⟨mem_outN.mpr hxz, hzH⟩
          rw [hx_outH, mem_singleton] at hm; exact hzy_ne hm
        have hbS_sub : outN D bStar ⊆ secondOutN D x := fun f hf => by
          have hbf := mem_outN.mp hf
          refine mem_secondOutN.mpr ⟨fun h => isQFree_asymm (le_refl 2) hf2 (hx_allB x hx bStar hbStarB) (h ▸ hbf),
            fun hxf => ?_, bStar, hx_allB x hx bStar hbStarB, hbf⟩
          by_cases hfH : f ∈ H
          · exact isQFree_asymm (le_refl 2) hf2 (hx_allB f hfH bStar hbStarB) hbf
          · have hfB : f ∈ B := hout_sub x hx (mem_sdiff.mpr ⟨mem_outN.mpr hxf, hfH⟩)
            have : f ∈ outN D bStar ∩ B := mem_inter.mpr ⟨hf, hfB⟩
            rw [hbStarSink] at this; exact Finset.notMem_empty f this
        have hz_not_bS : z ∉ outN D bStar := fun hm =>
          isQFree_asymm (le_refl 2) hf2 (hx_allB z hzH bStar hbStarB) (mem_outN.mp hm)
        have hle := card_le_card (insert_subset hz_N2x hbS_sub)
        rw [card_insert_of_notMem hz_not_bS, hreg bStar] at hle; exact hle
      have hsum_3 : ∑ w ∈ outN D v, p w = 3 := by
        have hpt : ∀ w ∈ outN D v, p w = 1 := fun w hw => by dsimp only [p]; simp only [hH_all4 w hw, ↓reduceIte]
        rw [sum_congr rfl hpt, sum_const, nsmul_eq_mul, hreg v, mul_one]; norm_num
      dsimp only [p]; rw [show (secondOutN D v).card = B.card from rfl, hB2, hsum_3]; norm_num

/-- **Unconditional `WMF-1`, `TargetB`, `TargetC`, and Thomassé Conjecture 6.35 for ALL `3`-Out-Regular Oriented Digraphs!** -/
theorem thomasse635_and_wmf1_of_r3_oriented {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) (hreg : IsOutRegular D 3) :
    (∀ α, IsStationary D 3 α → WMF1 D α ∧ TargetB D 3 α ∧ TargetC D 3 α) ∧
    (0 : ℝ) ≤ (∑ v, max (0 : ℝ) (((inN D v).card : ℝ) - (3 : ℝ))) +
      ∑ v, (((secondOutN D v).card : ℝ) - (3 : ℝ)) := by
  obtain ⟨hp0, hp1, hineq⟩ := r3_oriented_bounded_potential_one hf2 hreg
  have hp3 : ∀ v, (if 4 ≤ (secondOutN D v).card then (1 : ℝ) else 0) ≤ 3 := fun v => (hp1 v).trans (by norm_num)
  refine ⟨fun α hst => ⟨wmf1_of_bounded_potential (by omega : 0 < 3) hreg hst (by norm_num : (1 : ℝ) ≤ 3) _ hp0 hp1 hineq,
      targetB_of_bounded_potential (by omega : 0 < 3) hst _ hp0 hp1 hineq,
      targetC_of_bounded_potential (by omega : 0 < 3) hreg hst _ hp0 hp1 hineq⟩, ?_⟩
  have h := thomasse635_of_bounded_potential (by omega : 0 < 3) _ hp0 hp3 hineq
  have h1 : ((3 : ℝ) / ((3 : ℕ) : ℝ)) = 1 := by norm_num
  rw [h1, one_mul] at h
  simpa using h

/-- **Unconditional `MF-1`, Sullivan Conjecture 6.15, and Conjecture 6.16 for ALL `3`-Regular Oriented Digraphs!** -/
theorem mf1_and_conj615_of_r3_regular_oriented [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) (hreg : IsOutRegular D 3) (hin : ∀ v, (inN D v).card = 3) :
    MF1 D ∧ EulerianTargetA D := by
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  let α : V → ℝ := fun _ => (1 : ℝ) / (Fintype.card V : ℝ)
  have hst : IsStationary D 3 α := by
    refine ⟨fun _ => by dsimp only [α]; positivity, ?_, fun v => ?_⟩
    · dsimp only [α]; rw [sum_const, card_univ, nsmul_eq_mul]; field_simp [hN_pos.ne']
    · dsimp only [α]; rw [sum_const, nsmul_eq_mul, hin v]
  have hw := ((thomasse635_and_wmf1_of_r3_oriented hf2 hreg).1 α hst).1
  have hmf1 : MF1 D := fun U => by
    have hU := hw U
    dsimp only [α] at hU
    rw [← mul_sum, ← mul_sum] at hU
    have hpos : (0 : ℝ) < (1 : ℝ) / (Fintype.card V : ℝ) := by positivity
    exact_mod_cast le_of_mul_le_mul_left hU hpos
  exact ⟨hmf1, eulerianTargetA_of_mf1 hmf1⟩

end R3OrientedClosure

/-! ## Section 5: All-`r` Discrete Harmonic Trap-Floor Bootstrap (`φ_r(d) = ∑_{j < d} r / (r - j)`) -/

section HarmonicTrapBootstrap

/-- Discrete harmonic trap floor `φ_r(d) := ∑_{j=0}^{d-1} r / (r - j)`. -/
def harmonicFloor (r d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range d, (r : ℝ) / ((r : ℝ) - (j : ℝ))

lemma harmonicFloor_zero (r : ℕ) : harmonicFloor r 0 = 0 := by simp [harmonicFloor]

lemma harmonicFloor_succ (r d : ℕ) :
    harmonicFloor r (d + 1) = harmonicFloor r d + (r : ℝ) / ((r : ℝ) - (d : ℝ)) := by
  simp [harmonicFloor, Finset.sum_range_succ]

lemma harmonicFloor_one {r : ℕ} (hr : 0 < r) : harmonicFloor r 1 = 1 := by
  rw [harmonicFloor_succ, harmonicFloor_zero, zero_add]
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  simp [div_self hrp.ne']

lemma harmonicFloor_nonneg {r d : ℕ} (hd : d ≤ r) : 0 ≤ harmonicFloor r d := by
  refine sum_nonneg fun j hj => div_nonneg (Nat.cast_nonneg r) ?_
  have hjlt : j < r := (mem_range.mp hj).trans_le hd
  have : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hjlt.le
  linarith

/-- Strict upward step when `dE < d < r`: `φ_r(d) < φ_r(dE) + (r / (r - d)) * (d - dE)`. -/
lemma harmonicFloor_step_below {r d dE : ℕ} (hdE : dE < d) (hdr : d < r) :
    harmonicFloor r d < harmonicFloor r dE + ((r : ℝ) / ((r : ℝ) - (d : ℝ))) * ((d : ℝ) - (dE : ℝ)) := by
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hdiff : harmonicFloor r d - harmonicFloor r dE =
      ∑ j ∈ Finset.Ico dE d, (r : ℝ) / ((r : ℝ) - (j : ℝ)) := by
    dsimp only [harmonicFloor]
    have hsp : Finset.range d = Finset.range dE ∪ Finset.Ico dE d := by
      ext x; simp only [mem_range, mem_union, mem_Ico]; omega
    have hdj : Disjoint (Finset.range dE) (Finset.Ico dE d) := Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hsp, sum_union hdj]; ring
  have hstrict : ∑ j ∈ Finset.Ico dE d, (r : ℝ) / ((r : ℝ) - (j : ℝ)) <
      ∑ _j ∈ Finset.Ico dE d, (r : ℝ) / ((r : ℝ) - (d : ℝ)) := by
    refine sum_lt_sum_of_nonempty ⟨dE, mem_Ico.mpr ⟨le_rfl, hdE⟩⟩ fun j hj => ?_
    have hjlt : j < d := (mem_Ico.mp hj).2
    have hden1 : 0 < (r : ℝ) - (d : ℝ) := by
      have : (d : ℝ) < (r : ℝ) := by exact_mod_cast hdr
      linarith
    have hden2 : (r : ℝ) - (d : ℝ) < (r : ℝ) - (j : ℝ) := by
      have : (j : ℝ) < (d : ℝ) := by exact_mod_cast hjlt
      linarith
    exact div_lt_div_of_pos_left hrp hden1 hden2
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at hstrict
  have hcast : ((d - dE : ℕ) : ℝ) = (d : ℝ) - (dE : ℝ) := Nat.cast_sub hdE.le
  rw [hcast] at hstrict
  linarith

/-- Strict downward step when `d + 2 ≤ dE ≤ r`: `φ_r(d) < φ_r(dE) - (r / (r - d)) * (dE - d)`. -/
lemma harmonicFloor_step_above {r d dE : ℕ} (hge : d + 2 ≤ dE) (hdEr : dE ≤ r) :
    harmonicFloor r d < harmonicFloor r dE - ((r : ℝ) / ((r : ℝ) - (d : ℝ))) * ((dE : ℝ) - (d : ℝ)) := by
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hdiff : harmonicFloor r dE - harmonicFloor r d =
      ∑ j ∈ Finset.Ico d dE, (r : ℝ) / ((r : ℝ) - (j : ℝ)) := by
    dsimp only [harmonicFloor]
    have hsp : Finset.range dE = Finset.range d ∪ Finset.Ico d dE := by
      ext x; simp only [mem_range, mem_union, mem_Ico]; omega
    have hdj : Disjoint (Finset.range d) (Finset.Ico d dE) := Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hsp, sum_union hdj]; ring
  have hle : ∀ j ∈ Finset.Ico d dE, (r : ℝ) / ((r : ℝ) - (d : ℝ)) ≤ (r : ℝ) / ((r : ℝ) - (j : ℝ)) := fun j hj => by
    have hj1 := (mem_Ico.mp hj).1; have hj2 := (mem_Ico.mp hj).2
    have hden1 : 0 < (r : ℝ) - (j : ℝ) := by
      have : (j : ℝ) < (r : ℝ) := by exact_mod_cast (hj2.trans_le hdEr)
      linarith
    have hden2 : (r : ℝ) - (j : ℝ) ≤ (r : ℝ) - (d : ℝ) := by
      have : (d : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      linarith
    exact div_le_div_of_nonneg_left hrp.le hden1 hden2
  have hlt1 : (r : ℝ) / ((r : ℝ) - (d : ℝ)) < (r : ℝ) / ((r : ℝ) - ((d + 1 : ℕ) : ℝ)) := by
    have hden1 : 0 < (r : ℝ) - ((d + 1 : ℕ) : ℝ) := by
      have : ((d + 1 : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : d + 1 < r)
      linarith
    have hden2 : (r : ℝ) - ((d + 1 : ℕ) : ℝ) < (r : ℝ) - (d : ℝ) := by push_cast; linarith
    exact div_lt_div_of_pos_left hrp hden1 hden2
  have hstrict : ∑ _j ∈ Finset.Ico d dE, (r : ℝ) / ((r : ℝ) - (d : ℝ)) <
      ∑ j ∈ Finset.Ico d dE, (r : ℝ) / ((r : ℝ) - (j : ℝ)) :=
    sum_lt_sum hle ⟨d + 1, mem_Ico.mpr ⟨by omega, by omega⟩, hlt1⟩
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at hstrict
  have hcast : ((dE - d : ℕ) : ℝ) = (dE : ℝ) - (d : ℝ) := Nat.cast_sub (by omega)
  rw [hcast] at hstrict
  linarith

/-- Whenever `3 * d ≤ r` and `0 < r`, `harmonicFloor r d ≤ (1 / 2) * r` (comfortably `< r`!). -/
lemma harmonicFloor_le_half_r {r d : ℕ} (h3d : 3 * d ≤ r) :
    harmonicFloor r d ≤ (r : ℝ) / 2 := by
  dsimp only [harmonicFloor]
  calc ∑ j ∈ Finset.range d, (r : ℝ) / ((r : ℝ) - (j : ℝ))
      ≤ ∑ _j ∈ Finset.range d, (3 : ℝ) / 2 := sum_le_sum fun j hj => by
        have hjlt : j < d := mem_range.mp hj
        have hden : 0 < (r : ℝ) - (j : ℝ) := by
          have : (j : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : j < r)
          linarith
        rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
        have h3j : 3 * (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 3 * j ≤ r)
        linarith
    _ = (d : ℝ) * ((3 : ℝ) / 2) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (r : ℝ) / 2 := by
        have h3dR : 3 * (d : ℝ) ≤ (r : ℝ) := by exact_mod_cast h3d
        linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **ALL-`r` DISCRETE HARMONIC TRAP-FLOOR BOOTSTRAP (Clean `d`-Regular Trap Family):**
Let `D` be any finite `r`-out-regular oriented digraph (`r ≥ 1`), `M > 0`, and let `𝒯` be any
family of clean traps `B ⊆ V` such that for every `B ∈ 𝒯` (writing `E := extOutN D B`,
`d := r - E.card`):
1. `B.Nonempty`, `1 ≤ d`, `d < r`, and `∀ w ∈ B, (outN D w ∩ B).card = d` (`D[B]` is `d`-out-regular);
2. `e(E → B) = 0` (`∀ e ∈ E, ∀ w ∈ B, ¬ D e w`);
3. Inductive `TargetB` on `D[B]`: `B.card * d ≤ ∑ w ∈ B, (secondOutN D w ∩ B).card`;
4. Closure: either `E ∈ 𝒯` or `r ≤ (extOutN D E).card`;
5. Cap clearance: `(B.card : ℝ) * harmonicFloor r d < M` (automatic for `M = r^2` when `|B| ≤ r, 3d ≤ r`!).

Then EVERY `B ∈ 𝒯` satisfies `(1 / |B|) ∑_{w ∈ B} psiGfp D r M w ≥ harmonicFloor r (r - |extOutN D B|)`! -/
theorem clean_trap_harmonic_floor_bootstrap {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 0 < r) (hreg : IsOutRegular D r) {M : ℝ} (hM : 0 < M)
    (𝒯 : Finset (Finset V))
    (h𝒯_ne : ∀ B ∈ 𝒯, B.Nonempty)
    (h𝒯_dpos : ∀ B ∈ 𝒯, 1 ≤ r - (extOutN D B).card ∧ (extOutN D B).card ≥ 1)
    (h𝒯_outreg : ∀ B ∈ 𝒯, ∀ w ∈ B, (outN D w ∩ B).card = r - (extOutN D B).card)
    (h𝒯_inreg : ∀ B ∈ 𝒯, ∀ w ∈ B, (inN D w ∩ B).card = r - (extOutN D B).card)
    (h𝒯_noBack : ∀ B ∈ 𝒯, ∀ e ∈ extOutN D B, ∀ w ∈ B, ¬ D e w)
    (h𝒯_ind : ∀ B ∈ 𝒯, B.card * (r - (extOutN D B).card) ≤ ∑ w ∈ B, (secondOutN D w ∩ B).card)
    (h𝒯_closed : ∀ B ∈ 𝒯, extOutN D B ∈ 𝒯 ∨ r ≤ (extOutN D (extOutN D B)).card)
    (h𝒯_cap : ∀ B ∈ 𝒯, (B.card : ℝ) * harmonicFloor r (r - (extOutN D B).card) < M) :
    ∀ B ∈ 𝒯, harmonicFloor r (r - (extOutN D B).card) ≤
      (∑ w ∈ B, psiGfp D r M w) / (B.card : ℝ) := by
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let dStar := psiGfp D r M
  let defB : Finset V → ℕ := fun B => r - (extOutN D B).card
  let slack : Finset V → ℝ := fun B => (∑ w ∈ B, dStar w) / (B.card : ℝ) - harmonicFloor r (defB B)
  -- Helper: on any `B ∈ 𝒯`, EVERY `w ∈ B` is complete to `E = extOutN D B` and has
  -- `|N₂⁺(w)| ≥ |N₂⁺(w) ∩ B| + |extOutN D E|`!
  have hB_props : ∀ B ∈ 𝒯,
      (∀ w ∈ B, outN D w \ B = extOutN D B) ∧
      (∀ w ∈ B, (secondOutN D w ∩ B).card + (extOutN D (extOutN D B)).card ≤ (secondOutN D w).card) := fun B hB => by
    have hE_pos : 1 ≤ (extOutN D B).card := (h𝒯_dpos B hB).2
    have hd_pos : 1 ≤ r - (extOutN D B).card := (h𝒯_dpos B hB).1
    have hcomplete : ∀ w ∈ B, outN D w \ B = extOutN D B := fun w hw => by
      have hsub : outN D w \ B ⊆ extOutN D B := fun e he =>
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w, hw, (mem_sdiff.mp he).1⟩, (mem_sdiff.mp he).2⟩
      have hsd := card_sdiff_add_card_inter (outN D w) B
      rw [hreg w, h𝒯_outreg B hB w hw] at hsd
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    refine ⟨hcomplete, fun w hw => ?_⟩
    have hExtE_sub : extOutN D (extOutN D B) ⊆ secondOutN D w \ B := fun f hf => by
      obtain ⟨hfU, hf_notE⟩ := mem_sdiff.mp hf
      obtain ⟨e, heE, hef⟩ := mem_biUnion.mp hfU
      have hf_notB : f ∉ B := fun hfB => h𝒯_noBack B hB e heE f hfB (mem_outN.mp hef)
      have hwe : D w e := mem_outN.mp (mem_sdiff.mp (hcomplete w hw ▸ heE)).1
      refine mem_sdiff.mpr ⟨mem_secondOutN.mpr ⟨fun h => hf_notB (h ▸ hw), fun hwf => ?_, e, hwe, mem_outN.mp hef⟩, hf_notB⟩
      have : f ∈ outN D w \ B := mem_sdiff.mpr ⟨mem_outN.mpr hwf, hf_notB⟩
      rw [hcomplete w hw] at this; exact hf_notE this
    have hdj : Disjoint (secondOutN D w ∩ B) (extOutN D (extOutN D B)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (hExtE_sub h2)).2 (mem_inter.mp h1).2
    have hu_sub : (secondOutN D w ∩ B) ∪ extOutN D (extOutN D B) ⊆ secondOutN D w :=
      union_subset inter_subset_left (hExtE_sub.trans sdiff_subset)
    have hle := card_le_card hu_sub
    rw [card_union_of_disjoint hdj] at hle; exact hle
  -- Fundamental escape inequality AND equality-forcing on any `B ∈ 𝒯` with `d* < M` on `B`:
  have hescape : ∀ B ∈ 𝒯, (∀ w ∈ B, dStar w < M) →
      ((∑ e ∈ extOutN D B, dStar e) / ((extOutN D B).card : ℝ) +
        ((r : ℝ) / ((extOutN D B).card : ℝ)) *
          ((defB B : ℝ) - ((r : ℝ) - ((extOutN D (extOutN D B)).card : ℝ))) ≤
        (∑ w ∈ B, dStar w) / (B.card : ℝ)) ∧
      ((∑ e ∈ extOutN D B, dStar e) / ((extOutN D B).card : ℝ) +
        ((r : ℝ) / ((extOutN D B).card : ℝ)) *
          ((defB B : ℝ) - ((r : ℝ) - ((extOutN D (extOutN D B)).card : ℝ))) =
        (∑ w ∈ B, dStar w) / (B.card : ℝ) →
        ∀ w ∈ B, (((secondOutN D w).card : ℝ) - (r : ℝ)) + (∑ z ∈ outN D w, dStar z) / (r : ℝ) = dStar w) := by
    intro B hB hltM
    set E := extOutN D B with hE_def
    have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (h𝒯_ne B hB)
    have hEpos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast (h𝒯_dpos B hB).2
    have hEle : E.card < r := by have := (h𝒯_dpos B hB).1; rw [← hE_def] at this; omega
    have hcomplete := (hB_props B hB).1
    have hN2_ge := (hB_props B hB).2
    have hpt : ∀ w ∈ B, (((secondOutN D w).card : ℝ) - (r : ℝ)) + (∑ z ∈ outN D w, dStar z) / (r : ℝ) ≤ dStar w :=
      fun w hw => psiGfp_ge_of_lt_M (D := D) (r := r) hM.le (hltM w hw)
    have hswap : (∑ w ∈ B, ∑ z ∈ outN D w ∩ B, dStar z) = (defB B : ℝ) * ∑ z ∈ B, dStar z := by
      have h1 : (∑ w ∈ B, ∑ z ∈ outN D w ∩ B, dStar z) =
          ∑ w ∈ B, ∑ z ∈ B, if D w z then dStar z else 0 :=
        sum_congr rfl fun w _ => by
          rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl; ext z; simp [mem_inter, mem_outN, and_comm]
      have h2 : (∑ z ∈ B, ∑ w ∈ B, if D w z then dStar z else 0) =
          ∑ z ∈ B, ((inN D z ∩ B).card : ℝ) * dStar z :=
        sum_congr rfl fun z _ => by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          have hset : B.filter (fun w => D w z) = inN D z ∩ B := by
            ext w; simp [mem_inter, mem_inN, and_comm]
          rw [hset]
      rw [h1, sum_comm, h2, mul_sum]
      refine sum_congr rfl fun z hz => by rw [h𝒯_inreg B hB z hz]
    have hsplit_sum : (∑ w ∈ B, ∑ z ∈ outN D w, dStar z) =
        (defB B : ℝ) * (∑ z ∈ B, dStar z) + (B.card : ℝ) * ∑ e ∈ E, dStar e := by
      have hpt_sp : ∀ w ∈ B, (∑ z ∈ outN D w, dStar z) = (∑ z ∈ outN D w ∩ B, dStar z) + ∑ e ∈ E, dStar e :=
        fun w hw => by
          rw [hE_def, ← hcomplete w hw]
          have hu : (outN D w ∩ B) ∪ (outN D w \ B) = outN D w := by
            ext z; simp only [mem_union, mem_inter, mem_sdiff]; tauto
          have hdj : Disjoint (outN D w ∩ B) (outN D w \ B) :=
            Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
          rw [← sum_union hdj, hu]
      rw [sum_congr rfl hpt_sp, sum_add_distrib, hswap, sum_const, nsmul_eq_mul]
    have hN2_sum : (B.card : ℝ) * ((defB B : ℝ) - ((r : ℝ) - ((extOutN D E).card : ℝ))) ≤
        ∑ w ∈ B, (((secondOutN D w).card : ℝ) - (r : ℝ)) := by
      have hindR : (B.card : ℝ) * (defB B : ℝ) ≤ ∑ w ∈ B, ((secondOutN D w ∩ B).card : ℝ) := by
        exact_mod_cast h𝒯_ind B hB
      have hle_sum : ∑ w ∈ B, (((secondOutN D w ∩ B).card : ℝ) + ((extOutN D E).card : ℝ) - (r : ℝ)) ≤
          ∑ w ∈ B, (((secondOutN D w).card : ℝ) - (r : ℝ)) := sum_le_sum fun w hw => by
        have hnat : ((secondOutN D w ∩ B).card : ℝ) + ((extOutN D E).card : ℝ) ≤ ((secondOutN D w).card : ℝ) := by
          exact_mod_cast hN2_ge w hw
        linarith
      have hconst : ∑ w ∈ B, (((secondOutN D w ∩ B).card : ℝ) + ((extOutN D E).card : ℝ) - (r : ℝ)) =
          (∑ w ∈ B, ((secondOutN D w ∩ B).card : ℝ)) + (B.card : ℝ) * (((extOutN D E).card : ℝ) - (r : ℝ)) := by
        have : ∀ w ∈ B, ((secondOutN D w ∩ B).card : ℝ) + ((extOutN D E).card : ℝ) - (r : ℝ) =
            ((secondOutN D w ∩ B).card : ℝ) + (((extOutN D E).card : ℝ) - (r : ℝ)) := fun _ _ => by ring
        rw [sum_congr rfl this, sum_add_distrib, sum_const, nsmul_eq_mul]
      linarith
    have hdef_cast : (defB B : ℝ) = (r : ℝ) - (E.card : ℝ) := Nat.cast_sub hEle.le
    have hsum_pt := sum_le_sum hpt
    rw [sum_add_distrib, ← sum_div, hsplit_sum] at hsum_pt
    have hmul_r := mul_le_mul_of_nonneg_left hsum_pt hrp.le
    rw [mul_add, mul_div_cancel₀ _ hrp.ne'] at hmul_r
    have hcomb : (B.card : ℝ) * (∑ e ∈ E, dStar e) +
        (r : ℝ) * ((B.card : ℝ) * ((defB B : ℝ) - ((r : ℝ) - ((extOutN D E).card : ℝ)))) ≤
        (E.card : ℝ) * ∑ w ∈ B, dStar w := by
      have : (r : ℝ) * ((B.card : ℝ) * ((defB B : ℝ) - ((r : ℝ) - ((extOutN D E).card : ℝ)))) ≤
          (r : ℝ) * ∑ w ∈ B, (((secondOutN D w).card : ℝ) - (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hN2_sum hrp.le
      have hre : (E.card : ℝ) * ∑ w ∈ B, dStar w = (r : ℝ) * (∑ w ∈ B, dStar w) - (defB B : ℝ) * ∑ w ∈ B, dStar w := by
        rw [hdef_cast]; ring
      linarith
    have hdiv_ineq : (∑ e ∈ E, dStar e) / (E.card : ℝ) +
        ((r : ℝ) / (E.card : ℝ)) * ((defB B : ℝ) - ((r : ℝ) - ((extOutN D E).card : ℝ))) ≤
        (∑ w ∈ B, dStar w) / (B.card : ℝ) := by
      have hBE_pos : 0 < (B.card : ℝ) * (E.card : ℝ) := mul_pos hBpos hEpos
      have hstep := div_le_div_of_nonneg_right hcomb hBE_pos.le
      have hL : ((B.card : ℝ) * (∑ e ∈ E, dStar e) +
            (r : ℝ) * ((B.card : ℝ) * ((defB B : ℝ) - ((r : ℝ) - ((extOutN D E).card : ℝ))))) /
            ((B.card : ℝ) * (E.card : ℝ)) =
          (∑ e ∈ E, dStar e) / (E.card : ℝ) +
          ((r : ℝ) / (E.card : ℝ)) * ((defB B : ℝ) - ((r : ℝ) - ((extOutN D E).card : ℝ))) := by
        field_simp [hBpos.ne', hEpos.ne']
      have hR : ((E.card : ℝ) * ∑ w ∈ B, dStar w) / ((B.card : ℝ) * (E.card : ℝ)) =
          (∑ w ∈ B, dStar w) / (B.card : ℝ) := by
        field_simp [hBpos.ne', hEpos.ne']
      linarith
    refine ⟨hdiv_ineq, fun heq => ?_⟩
    -- Equality forces `hsum_pt` to be an equality, hence EVERY term `w ∈ B` in `hpt` is an equality!
    have hcomb_eq : (B.card : ℝ) * (∑ e ∈ E, dStar e) +
        (r : ℝ) * ((B.card : ℝ) * ((defB B : ℝ) - ((r : ℝ) - ((extOutN D E).card : ℝ)))) =
        (E.card : ℝ) * ∑ w ∈ B, dStar w := by
      have h1 := congrArg (fun x => x * ((B.card : ℝ) * (E.card : ℝ))) heq
      have hL : ((∑ e ∈ E, dStar e) / (E.card : ℝ) +
            ((r : ℝ) / (E.card : ℝ)) * ((defB B : ℝ) - ((r : ℝ) - ((extOutN D E).card : ℝ)))) *
            ((B.card : ℝ) * (E.card : ℝ)) =
          (B.card : ℝ) * (∑ e ∈ E, dStar e) +
          (r : ℝ) * ((B.card : ℝ) * ((defB B : ℝ) - ((r : ℝ) - ((extOutN D E).card : ℝ)))) := by
        field_simp [hBpos.ne', hEpos.ne']
      have hR : ((∑ w ∈ B, dStar w) / (B.card : ℝ)) * ((B.card : ℝ) * (E.card : ℝ)) =
          (E.card : ℝ) * ∑ w ∈ B, dStar w := by
        field_simp [hBpos.ne', hEpos.ne']
      linarith
    have hsum_eq : (∑ w ∈ B, ((((secondOutN D w).card : ℝ) - (r : ℝ)) +
        (∑ z ∈ outN D w, dStar z) / (r : ℝ))) = ∑ w ∈ B, dStar w := by
      rw [sum_add_distrib, ← sum_div, hsplit_sum]
      have : (r : ℝ) * ((B.card : ℝ) * ((defB B : ℝ) - ((r : ℝ) - ((extOutN D E).card : ℝ)))) ≤
          (r : ℝ) * ∑ w ∈ B, (((secondOutN D w).card : ℝ) - (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hN2_sum hrp.le
      have hre : (E.card : ℝ) * ∑ w ∈ B, dStar w = (r : ℝ) * (∑ w ∈ B, dStar w) - (defB B : ℝ) * ∑ w ∈ B, dStar w := by
        rw [hdef_cast]; ring
      have hmul_eq : (r : ℝ) * (∑ w ∈ B, (((secondOutN D w).card : ℝ) - (r : ℝ))) +
          ((defB B : ℝ) * (∑ z ∈ B, dStar z) + (B.card : ℝ) * ∑ e ∈ E, dStar e) =
          (r : ℝ) * ∑ w ∈ B, dStar w := by linarith
      have hmul_eq' : (r : ℝ) * ((∑ w ∈ B, (((secondOutN D w).card : ℝ) - (r : ℝ))) +
          ((defB B : ℝ) * (∑ z ∈ B, dStar z) + (B.card : ℝ) * ∑ e ∈ E, dStar e) / (r : ℝ)) =
          (r : ℝ) * ∑ w ∈ B, dStar w := by
        rw [mul_add, mul_div_cancel₀ _ hrp.ne']; exact hmul_eq
      exact mul_left_cancel₀ hrp.ne' hmul_eq'
    have hdiff_zero : ∑ w ∈ B, (dStar w - ((((secondOutN D w).card : ℝ) - (r : ℝ)) +
        (∑ z ∈ outN D w, dStar z) / (r : ℝ))) = 0 := by
      rw [sum_sub_distrib, hsum_eq, sub_self]
    have hall_zero := (sum_eq_zero_iff_of_nonneg fun w hw => sub_nonneg.mpr (hpt w hw)).mp hdiff_zero
    intro w hw
    linarith [hall_zero w hw]
  -- Now prove `∀ B ∈ 𝒯, 0 ≤ slack B` by contradiction!
  by_contra hbad
  push Not at hbad
  obtain ⟨B0, hB0𝒯, hB0_neg⟩ := hbad
  have h𝒯_nonempty : 𝒯.Nonempty := ⟨B0, hB0𝒯⟩
  obtain ⟨Bmin, hBmin𝒯, hmin_le⟩ := exists_min_image 𝒯 slack h𝒯_nonempty
  set ε0 : ℝ := slack Bmin
  have hε0_neg : ε0 < 0 := by
    have hle : ε0 ≤ slack B0 := hmin_le B0 hB0𝒯
    dsimp only [slack] at hle
    linarith
  let ℳ : Finset (Finset V) := 𝒯.filter fun B => slack B = ε0
  have hℳ_ne : ℳ.Nonempty := ⟨Bmin, mem_filter.mpr ⟨hBmin𝒯, rfl⟩⟩
  -- Every `B ∈ ℳ` has `d*(w) < M` for ALL `w ∈ B` (1-line cap kill!), `extOutN D B ∈ ℳ`,
  -- AND exact Bellman equality at every `w ∈ B`!
  have hℳ_props : ∀ B ∈ ℳ,
      (∀ w ∈ B, dStar w < M) ∧
      extOutN D B ∈ ℳ ∧
      (∀ w ∈ B, (((secondOutN D w).card : ℝ) - (r : ℝ)) + (∑ z ∈ outN D w, dStar z) / (r : ℝ) = dStar w) := by
    intro B hBℳ
    obtain ⟨hB𝒯, hB_sl⟩ := mem_filter.mp hBℳ
    have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (h𝒯_ne B hB𝒯)
    -- 1. Cap kill: `∀ w ∈ B, dStar w < M`!
    have hltM : ∀ w ∈ B, dStar w < M := fun w hw => by
      by_contra hge
      push Not at hge
      have hMle : M ≤ ∑ x ∈ B, dStar x := hge.trans (single_le_sum (fun x _ => psiGfp_nonneg hM.le x) hw)
      have hdiv := div_le_div_of_nonneg_right hMle hBpos.le
      have hcap := h𝒯_cap B hB𝒯
      have hphi_lt : harmonicFloor r (defB B) < M / (B.card : ℝ) := (lt_div_iff₀ hBpos).mpr (by linarith)
      dsimp only [slack] at hB_sl
      linarith
    obtain ⟨hesc, hesc_eq⟩ := hescape B hB𝒯 hltM
    set E := extOutN D B with hE_def
    have hEpos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast (h𝒯_dpos B hB𝒯).2
    have hEle : E.card < r := by have := (h𝒯_dpos B hB𝒯).1; rw [← hE_def] at this; omega
    have hdefB_lt : defB B < r := by dsimp only [defB]; have := (h𝒯_dpos B hB𝒯).2; omega
    have hdef_cast : (defB B : ℝ) = (r : ℝ) - (E.card : ℝ) := Nat.cast_sub hEle.le
    have hE_cast : (E.card : ℝ) = (r : ℝ) - (defB B : ℝ) := by linarith
    -- 2. Rule out `E ∉ 𝒯` (then `r ≤ |extOutN D E|`)!
    have hE𝒯 : E ∈ 𝒯 := by
      rcases h𝒯_closed B hB𝒯 with h | hge_r
      · exact h
      · exfalso
        have hnn : 0 ≤ (∑ e ∈ E, dStar e) / (E.card : ℝ) :=
          div_nonneg (sum_nonneg fun e _ => psiGfp_nonneg hM.le e) hEpos.le
        have hstep := harmonicFloor_step_below (r := r) (d := defB B) (dE := 0) (h𝒯_dpos B hB𝒯).1 hdefB_lt
        rw [harmonicFloor_zero, zero_add, Nat.cast_zero, sub_zero, ← hE_cast] at hstep
        have hr_le_ext : (r : ℝ) ≤ ((extOutN D E).card : ℝ) := by exact_mod_cast hge_r
        have hterm_ge : ((r : ℝ) / (E.card : ℝ)) * (defB B : ℝ) ≤
            ((r : ℝ) / (E.card : ℝ)) * ((defB B : ℝ) - ((r : ℝ) - ((extOutN D E).card : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hrp.le hEpos.le)
        dsimp only [slack] at hB_sl
        linarith
    -- 3. `E ∈ 𝒯`: compare `defB E` vs `defB B` using strict convexity of `harmonicFloor`!
    have hE_sl_ge : ε0 ≤ slack E := hmin_le E hE𝒯
    have hE_dpos := h𝒯_dpos E hE𝒯
    have hEE_lt : (extOutN D E).card < r := by omega
    have hdefE_le : defB E ≤ r := by dsimp only [defB]; omega
    have hdefE_cast : (defB E : ℝ) = (r : ℝ) - ((extOutN D E).card : ℝ) := Nat.cast_sub hEE_lt.le
    rw [← hdefE_cast] at hesc hesc_eq
    have hphi_ineq : harmonicFloor r (defB B) ≤
        harmonicFloor r (defB E) + ((r : ℝ) / (E.card : ℝ)) * ((defB B : ℝ) - (defB E : ℝ)) := by
      rcases lt_trichotomy (defB E) (defB B) with hlt | heq | hgt
      · have hst := harmonicFloor_step_below hlt hdefB_lt
        rw [← hE_cast] at hst; exact hst.le
      · rw [heq]; simp
      · by_cases hsucc : defB E = defB B + 1
        · rw [hsucc, harmonicFloor_succ, ← hE_cast]; push_cast; ring_nf; exact le_rfl
        · have hge2 : defB B + 2 ≤ defB E := by omega
          have hst := harmonicFloor_step_above hge2 hdefE_le
          rw [← hE_cast] at hst; linarith
    -- Combine `slack E ≥ ε0` + `hesc` + `hphi_ineq` to force `slack E = ε0` AND equality in `hesc`!
    dsimp only [slack] at hB_sl hE_sl_ge
    have hE_eq : (∑ e ∈ E, dStar e) / (E.card : ℝ) - harmonicFloor r (defB E) = ε0 := by linarith
    have hesc_eq' : (∑ e ∈ E, dStar e) / (E.card : ℝ) +
        ((r : ℝ) / (E.card : ℝ)) * ((defB B : ℝ) - (defB E : ℝ)) =
        (∑ w ∈ B, dStar w) / (B.card : ℝ) := by linarith
    exact ⟨hltM, mem_filter.mpr ⟨hE𝒯, hE_eq⟩, hesc_eq hesc_eq'⟩
  -- Let `U := ℳ.biUnion id`! `U` is nonempty, out-closed, `< M`, and satisfies exact Bellman equality!
  let U : Finset V := ℳ.biUnion id
  have hU_ne : U.Nonempty := by
    obtain ⟨B, hBℳ⟩ := hℳ_ne
    obtain ⟨w, hwB⟩ := h𝒯_ne B (mem_filter.mp hBℳ).1
    exact ⟨w, mem_biUnion.mpr ⟨B, hBℳ, hwB⟩⟩
  have hU_outClosed : ∀ w ∈ U, outN D w ⊆ U := fun w hw z hz => by
    obtain ⟨B, hBℳ, hwB⟩ := mem_biUnion.mp hw
    by_cases hzB : z ∈ B
    · exact mem_biUnion.mpr ⟨B, hBℳ, hzB⟩
    · have hzE : z ∈ extOutN D B := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w, hwB, hz⟩, hzB⟩
      exact mem_biUnion.mpr ⟨extOutN D B, (hℳ_props B hBℳ).2.1, hzE⟩
  have hU_ltM : ∀ w ∈ U, dStar w < M := fun w hw => by
    obtain ⟨B, hBℳ, hwB⟩ := mem_biUnion.mp hw
    exact (hℳ_props B hBℳ).1 w hwB
  have hU_eq : ∀ w ∈ U, (((secondOutN D w).card : ℝ) - (r : ℝ)) + (∑ z ∈ outN D w, dStar z) / (r : ℝ) = dStar w :=
    fun w hw => by
      obtain ⟨B, hBℳ, hwB⟩ := mem_biUnion.mp hw
      exact (hℳ_props B hBℳ).2.2 w hwB
  -- Bump `dStar` on `U` by `δ := min_{w ∈ U} (M - dStar w) > 0` to contradict `psiGfp_greatest`!
  obtain ⟨w0, hw0U, hw0_min⟩ := exists_min_image U (fun w => M - dStar w) hU_ne
  set δ : ℝ := M - dStar w0
  have hδ_pos : 0 < δ := sub_pos.mpr (hU_ltM w0 hw0U)
  let g : V → ℝ := fun v => if v ∈ U then dStar v + δ else dStar v
  have hg_leM : ∀ v, g v ≤ M := fun v => by
    dsimp only [g]
    split_ifs with hvU
    · have := hw0_min v hvU; linarith
    · exact psiGfp_le_M hM.le v
  have hg_ge_d : ∀ v, dStar v ≤ g v := fun v => by
    dsimp only [g]; split_ifs <;> linarith
  have hg_post : ∀ v, g v ≤ psiOp D r M g v := fun v => by
    by_cases hvU : v ∈ U
    · have hsum_g : (∑ z ∈ outN D v, g z) = (∑ z ∈ outN D v, dStar z) + (r : ℝ) * δ := by
        have hpt : ∀ z ∈ outN D v, g z = dStar z + δ := fun z hz => by
          have hzU := hU_outClosed v hvU hz
          dsimp only [g]; simp only [hzU, ↓reduceIte]
        rw [sum_congr rfl hpt, sum_add_distrib, sum_const, nsmul_eq_mul, hreg v]
      have heval : (((secondOutN D v).card : ℝ) - (r : ℝ)) + (∑ z ∈ outN D v, g z) / (r : ℝ) = g v := by
        rw [hsum_g, add_div, mul_div_cancel_left₀ _ hrp.ne']
        dsimp only [g]; simp only [hvU, ↓reduceIte]; linarith [hU_eq v hvU]
      have hgv_nn : 0 ≤ g v := (psiGfp_nonneg hM.le v).trans (hg_ge_d v)
      dsimp only [psiOp]
      rw [heval, max_eq_right hgv_nn, min_eq_right (hg_leM v)]
    · have hv_eq : g v = dStar v := by dsimp only [g]; simp only [hvU, ↓reduceIte]
      rw [hv_eq]
      change psiGfp D r M v ≤ psiOp D r M g v
      rw [psiGfp_fixed (D := D) (r := r) hM.le v]
      exact psiOp_mono hg_ge_d v
  have hcontr := psiGfp_greatest (D := D) (r := r) hg_leM hg_post w0
  dsimp only [g] at hcontr
  simp only [hw0U, ↓reduceIte] at hcontr
  linarith

end HarmonicTrapBootstrap

/-! ## Section 6: All-`r` Oriented Zero-Set & Argmax Layering Theorems (Zero `3`-Freeness Needed!) -/

section LayeringTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- BFS reachability sets `R k` to `V_bad ∩ Z0` inside `Z0`. -/
def layerReach (D : V → V → Prop) [DecidableRel D] (r : ℕ) (Z0 : Finset V) : ℕ → Finset V
  | 0 => Z0.filter fun u => (secondOutN D u).card < r
  | k + 1 => layerReach D r Z0 k ∪ Z0.filter fun x => (outN D x ∩ layerReach D r Z0 k).Nonempty

/-- Strict BFS layers `L 0 = R 0`, `L (k + 1) = R (k + 1) \ R k` inside `Z0`. -/
def layerSet (D : V → V → Prop) [DecidableRel D] (r : ℕ) (Z0 : Finset V) : ℕ → Finset V
  | 0 => layerReach D r Z0 0
  | k + 1 => layerReach D r Z0 (k + 1) \ layerReach D r Z0 k

private lemma layerReach_sub_Z0 {D : V → V → Prop} [DecidableRel D] {r : ℕ} {Z0 : Finset V} :
    ∀ k, layerReach D r Z0 k ⊆ Z0
  | 0 => filter_subset _ _
  | k + 1 => union_subset (layerReach_sub_Z0 k) (filter_subset _ _)

private lemma layerReach_mono {D : V → V → Prop} [DecidableRel D] {r : ℕ} {Z0 : Finset V}
    (k : ℕ) : layerReach D r Z0 k ⊆ layerReach D r Z0 (k + 1) :=
  subset_union_left

private lemma layerReach_mono_le {D : V → V → Prop} [DecidableRel D] {r : ℕ} {Z0 : Finset V}
    {j k : ℕ} (hjk : j ≤ k) : layerReach D r Z0 j ⊆ layerReach D r Z0 k := by
  induction hjk with
  | refl => exact Subset.refl _
  | @step m _ ih => exact ih.trans (layerReach_mono m)

private lemma layerReach_stabilizes {D : V → V → Prop} [DecidableRel D] {r : ℕ} {Z0 : Finset V} :
    layerReach D r Z0 (Fintype.card V + 1) = layerReach D r Z0 (Fintype.card V) := by
  by_contra hne
  -- If `R k ⊂ R (k + 1)` for all `k ≤ |V|`, then `k ≤ |R k|` for all `k ≤ |V| + 1`, contradicting `|R(|V|+1)| ≤ |V|`!
  have hstrict : ∀ k ≤ Fintype.card V, layerReach D r Z0 k ≠ layerReach D r Z0 (k + 1) := fun k hk heq => by
    have hconst : ∀ m, layerReach D r Z0 (k + m) = layerReach D r Z0 k := fun m => by
      induction m with
      | zero => rfl
      | succ m ihm =>
        have hstep : layerReach D r Z0 (k + m + 1) = layerReach D r Z0 (k + 1) := by
          dsimp only [layerReach]; rw [ihm]
        rw [← Nat.add_assoc, hstep, heq]
    have h1 := hconst (Fintype.card V - k)
    have h2 := hconst (Fintype.card V + 1 - k)
    have he1 : k + (Fintype.card V - k) = Fintype.card V := by omega
    have he2 : k + (Fintype.card V + 1 - k) = Fintype.card V + 1 := by omega
    rw [he1] at h1; rw [he2] at h2
    exact hne (h2.trans h1.symm)
  have hcard_ge : ∀ k ≤ Fintype.card V + 1, k ≤ (layerReach D r Z0 k).card := fun k => by
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have hsub := layerReach_mono (D := D) (r := r) (Z0 := Z0) k
      have hneq := hstrict k (by omega)
      have hss : layerReach D r Z0 k ⊂ layerReach D r Z0 (k + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq⟩
      have hlt := card_lt_card hss
      have := ih (by omega)
      omega
  have hbig := hcard_ge (Fintype.card V + 1) le_rfl
  have hle : (layerReach D r Z0 (Fintype.card V + 1)).card ≤ Fintype.card V := card_le_univ _
  omega

/-- **Abstract All-`r` Oriented Layering Theorem (Zero `3`-Freeness Needed!):**
Any subset `Z0` of an `r`-out-regular oriented digraph where:
1. every `x ∈ Z0 \ V_bad` has `|N₂⁺(x)| = r` and `N⁺(x) ⊆ Z0`,
2. `N⁺(Z0 ∩ V_bad) ∩ Z0 = ∅`, and
3. `Z0` contains no nonempty `V_bad`-free out-closed subset,
partitions strictly into BFS layers `L_0, L_1, ..., L_{|V|}` with `N⁺(L_{k+1}) ⊆ L_k`,
so every `x ∈ Z0 \ V_bad` has an INDEPENDENT out-neighborhood `D[N⁺(x)] ≅ I_r` and
`D[Z0]` is a strictly layered transitive-triangle-free DAG! -/
theorem layering_of_zero_set {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hf2 : IsQFree D 2) (hreg : IsOutRegular D r) (Z0 : Finset V)
    (hgood : ∀ x ∈ Z0, r ≤ (secondOutN D x).card → (secondOutN D x).card = r ∧ outN D x ⊆ Z0)
    (hsep : ∀ u ∈ Z0, (secondOutN D u).card < r → ∀ v ∈ outN D u, v ∉ Z0)
    (hno_outClosed : ∀ U : Finset V, U ⊆ Z0 → U.Nonempty →
      (∀ x ∈ U, r ≤ (secondOutN D x).card) → ¬ (∀ x ∈ U, outN D x ⊆ U)) :
    (Z0 ⊆ layerReach D r Z0 (Fintype.card V)) ∧
    (∀ k : ℕ, ∀ x ∈ layerSet D r Z0 (k + 1), outN D x ⊆ layerSet D r Z0 k) ∧
    (∀ x ∈ Z0, r ≤ (secondOutN D x).card → ∀ y ∈ outN D x, ∀ y' ∈ outN D x, ¬ D y y') ∧
    (∀ x ∈ Z0, ∀ y ∈ Z0, ∀ z ∈ Z0, D x y → D y z → ¬ D x z) := by
  let R := layerReach D r Z0
  let L := layerSet D r Z0
  -- 1. `Z0 ⊆ R (card V)`:
  have hcover : Z0 ⊆ R (Fintype.card V) := by
    by_contra hnot
    let U := Z0 \ R (Fintype.card V)
    have hU_ne : U.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; apply hnot
      intro x hx; by_contra hnx
      have : x ∈ U := mem_sdiff.mpr ⟨hx, hnx⟩
      rw [hemp] at this; exact notMem_empty x this
    have hU_sub : U ⊆ Z0 := sdiff_subset
    have hU_nobad : ∀ x ∈ U, r ≤ (secondOutN D x).card := fun x hx => by
      by_contra hlt; push Not at hlt
      have hxR0 : x ∈ R 0 := mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hlt⟩
      exact (mem_sdiff.mp hx).2 (layerReach_mono_le (Nat.zero_le _) hxR0)
    have hU_closed : ∀ x ∈ U, outN D x ⊆ U := fun x hx y hy => by
      have hxZ : x ∈ Z0 := (mem_sdiff.mp hx).1
      have hyZ : y ∈ Z0 := (hgood x hxZ (hU_nobad x hx)).2 hy
      refine mem_sdiff.mpr ⟨hyZ, fun hyR => ?_⟩
      have hxR1 : x ∈ R (Fintype.card V + 1) :=
        mem_union_right _ (mem_filter.mpr ⟨hxZ, ⟨y, mem_inter.mpr ⟨hy, hyR⟩⟩⟩)
      dsimp only [R] at hxR1
      rw [layerReach_stabilizes] at hxR1
      exact (mem_sdiff.mp hx).2 hxR1
    exact hno_outClosed U hU_sub hU_ne hU_nobad hU_closed
  -- 2. By induction on `k`, `∀ x ∈ L (k + 1), outN D x ⊆ L k`!
  have hlayer : ∀ k : ℕ, ∀ x ∈ L (k + 1), outN D x ⊆ L k := by
    intro k
    induction k with
    | zero =>
      intro x hx y hy
      obtain ⟨hxR1, hx_notR0⟩ := mem_sdiff.mp hx
      have hxZ : x ∈ Z0 := layerReach_sub_Z0 1 hxR1
      have hx_nobad : r ≤ (secondOutN D x).card := by
        by_contra hlt; push Not at hlt; exact hx_notR0 (mem_filter.mpr ⟨hxZ, hlt⟩)
      obtain ⟨hxN2_r, hx_outZ⟩ := hgood x hxZ hx_nobad
      have hx_hit : (outN D x ∩ R 0).Nonempty := by
        rcases mem_union.mp hxR1 with h0 | h1
        · exact absurd h0 hx_notR0
        · exact (mem_filter.mp h1).2
      obtain ⟨z, hz⟩ := hx_hit
      have hz_outx : z ∈ outN D x := (mem_inter.mp hz).1
      obtain ⟨hzZ, hz_bad⟩ := mem_filter.mp (mem_inter.mp hz).2
      have hz_disjZ : ∀ w ∈ outN D z, w ∉ Z0 := hsep z hzZ hz_bad
      have hz_sub_N2 : outN D z ⊆ secondOutN D x := fun w hw =>
        mem_secondOutN.mpr ⟨fun h => hz_disjZ w hw (h ▸ hxZ),
          fun hxw => hz_disjZ w hw (hx_outZ (mem_outN.mpr hxw)), z, mem_outN.mp hz_outx, mem_outN.mp hw⟩
      have hN2_eq : secondOutN D x = outN D z :=
        (Finset.eq_of_subset_of_card_le hz_sub_N2 (by rw [hreg z, hxN2_r])).symm
      by_contra hy_notL0
      have hyZ : y ∈ Z0 := hx_outZ hy
      have hy_nobad : r ≤ (secondOutN D y).card := by
        by_contra hlt; push Not at hlt; exact hy_notL0 (mem_filter.mpr ⟨hyZ, hlt⟩)
      have hy_outZ : outN D y ⊆ Z0 := (hgood y hyZ hy_nobad).2
      have hy_sub_x : outN D y ⊆ outN D x := fun w hw => by
        by_contra hw_notx
        have hw_N2 : w ∈ secondOutN D x :=
          mem_secondOutN.mpr ⟨fun h => isQFree_asymm (le_refl 2) hf2 (mem_outN.mp hy) (h ▸ mem_outN.mp hw),
            fun hxw => hw_notx (mem_outN.mpr hxw), y, mem_outN.mp hy, mem_outN.mp hw⟩
        rw [hN2_eq] at hw_N2
        exact hz_disjZ w hw_N2 (hy_outZ hw)
      have hy_sub_er : outN D y ⊆ (outN D x).erase y := fun w hw =>
        mem_erase.mpr ⟨fun h => by have hDy : D y w := mem_outN.mp hw; exact isQFree_irrefl (by omega) hf2 y (h ▸ hDy), hy_sub_x hw⟩
      have hle := card_le_card hy_sub_er
      rw [card_erase_of_mem hy, hreg y, hreg x] at hle
      have hpos : 1 ≤ (outN D x).card := Finset.card_pos.mpr ⟨y, hy⟩
      rw [hreg x] at hpos; omega
    | succ k ih =>
      intro x hx y hy
      obtain ⟨hxR2, hx_notR1⟩ := mem_sdiff.mp hx
      have hxZ : x ∈ Z0 := layerReach_sub_Z0 (k + 2) hxR2
      have hx_nobad : r ≤ (secondOutN D x).card := by
        by_contra hlt; push Not at hlt
        exact hx_notR1 (layerReach_mono_le (Nat.zero_le _) (mem_filter.mpr ⟨hxZ, hlt⟩))
      obtain ⟨hxN2_r, hx_outZ⟩ := hgood x hxZ hx_nobad
      have hx_not_hit_Rk : ∀ w ∈ outN D x, w ∉ R k := fun w hw hwRk =>
        hx_notR1 (mem_union_right _ (mem_filter.mpr ⟨hxZ, ⟨w, mem_inter.mpr ⟨hw, hwRk⟩⟩⟩))
      have hx_hit : (outN D x ∩ R (k + 1)).Nonempty := by
        rcases mem_union.mp hxR2 with h1 | h2
        · exact absurd h1 hx_notR1
        · exact (mem_filter.mp h2).2
      obtain ⟨z, hz⟩ := hx_hit
      have hz_outx : z ∈ outN D x := (mem_inter.mp hz).1
      have hz_Lk1 : z ∈ L (k + 1) := mem_sdiff.mpr ⟨(mem_inter.mp hz).2, hx_not_hit_Rk z hz_outx⟩
      have hz_out_Lk : outN D z ⊆ L k := ih z hz_Lk1
      have hz_out_Rk : outN D z ⊆ R k := fun w hw => by
        have hwL := hz_out_Lk hw
        cases k with
        | zero => exact hwL
        | succ m => exact (mem_sdiff.mp hwL).1
      have hz_sub_N2 : outN D z ⊆ secondOutN D x := fun w hw =>
        mem_secondOutN.mpr ⟨fun h => hx_notR1 (layerReach_mono k (h ▸ hz_out_Rk hw)),
          fun hxw => hx_not_hit_Rk w (mem_outN.mpr hxw) (hz_out_Rk hw), z, mem_outN.mp hz_outx, mem_outN.mp hw⟩
      have hN2_eq : secondOutN D x = outN D z :=
        (Finset.eq_of_subset_of_card_le hz_sub_N2 (by rw [hreg z, hxN2_r])).symm
      refine mem_sdiff.mpr ⟨?_, hx_not_hit_Rk y hy⟩
      by_contra hy_notR1
      have hyZ : y ∈ Z0 := hx_outZ hy
      have hy_not_hit_Rk : ∀ w ∈ outN D y, w ∉ R k := fun w hw hwRk =>
        hy_notR1 (mem_union_right _ (mem_filter.mpr ⟨hyZ, ⟨w, mem_inter.mpr ⟨hw, hwRk⟩⟩⟩))
      have hy_sub_x : outN D y ⊆ outN D x := fun w hw => by
        by_contra hw_notx
        have hw_N2 : w ∈ secondOutN D x :=
          mem_secondOutN.mpr ⟨fun h => isQFree_asymm (le_refl 2) hf2 (mem_outN.mp hy) (h ▸ mem_outN.mp hw),
            fun hxw => hw_notx (mem_outN.mpr hxw), y, mem_outN.mp hy, mem_outN.mp hw⟩
        rw [hN2_eq] at hw_N2
        exact hy_not_hit_Rk w hw (hz_out_Rk hw_N2)
      have hy_sub_er : outN D y ⊆ (outN D x).erase y := fun w hw =>
        mem_erase.mpr ⟨fun h => by have hDy : D y w := mem_outN.mp hw; exact isQFree_irrefl (by omega) hf2 y (h ▸ hDy), hy_sub_x hw⟩
      have hle := card_le_card hy_sub_er
      rw [card_erase_of_mem hy, hreg y, hreg x] at hle
      have hpos : 1 ≤ (outN D x).card := Finset.card_pos.mpr ⟨y, hy⟩
      rw [hreg x] at hpos; omega
  -- Helper: every `x ∈ Z0` belongs to a unique layer `L k`:
  have hex_layer : ∀ x ∈ Z0, ∃ k, x ∈ L k := fun x hx => by
    have hxR : x ∈ R (Fintype.card V) := hcover hx
    have hstep : ∀ m, x ∈ R m → ∃ k, x ∈ L k := fun m => by
      induction m with
      | zero => intro h0; exact ⟨0, h0⟩
      | succ m ihm =>
        intro hm1
        by_cases hm : x ∈ R m
        · exact ihm hm
        · exact ⟨m + 1, mem_sdiff.mpr ⟨hm1, hm⟩⟩
    exact hstep (Fintype.card V) hxR
  have hlayer_disj : ∀ j k, j ≠ k → Disjoint (L j) (L k) := fun j k hjk =>
    Finset.disjoint_left.mpr fun x hj hk => by
      wlog hlt : j < k generalizing j k
      · exact this k j hjk.symm hk hj (by omega)
      cases k with
      | zero => omega
      | succ m =>
        have hjRm : x ∈ R m := by
          cases j with
          | zero => exact layerReach_mono_le (by omega) hj
          | succ j' => exact layerReach_mono_le (by omega) (mem_sdiff.mp hj).1
        exact (mem_sdiff.mp hk).2 hjRm
  -- 3. Every `x ∈ Z0 \ V_bad` has an independent out-neighborhood!
  have hindep : ∀ x ∈ Z0, r ≤ (secondOutN D x).card → ∀ y ∈ outN D x, ∀ y' ∈ outN D x, ¬ D y y' := by
    intro x hxZ hx_nobad y hy y' hy' hyy'
    obtain ⟨k, hxLk⟩ := hex_layer x hxZ
    cases k with
    | zero => exact absurd (mem_filter.mp hxLk).2 (not_lt.mpr hx_nobad)
    | succ k =>
      have hyLk : y ∈ L k := hlayer k x hxLk hy
      have hy'Lk : y' ∈ L k := hlayer k x hxLk hy'
      cases k with
      | zero =>
        obtain ⟨hyZ, hy_bad⟩ := mem_filter.mp hyLk
        exact hsep y hyZ hy_bad y' (mem_outN.mpr hyy') (mem_filter.mp hy'Lk).1
      | succ m =>
        have hy'Lm : y' ∈ L m := hlayer m y hyLk (mem_outN.mpr hyy')
        exact Finset.disjoint_left.mp (hlayer_disj m (m + 1) (by omega)) hy'Lm hy'Lk
  -- 4. `D[Z0]` has NO transitive triangle!
  have hno_tt : ∀ x ∈ Z0, ∀ y ∈ Z0, ∀ z ∈ Z0, D x y → D y z → ¬ D x z := by
    intro x hxZ y hyZ z _ hxy hyz hxz
    have hx_nobad : r ≤ (secondOutN D x).card := by
      by_contra hlt; push Not at hlt
      exact hsep x hxZ hlt y (mem_outN.mpr hxy) hyZ
    exact hindep x hxZ hx_nobad y (mem_outN.mpr hxy) z (mem_outN.mpr hxz) hyz
  exact ⟨hcover, hlayer, hindep, hno_tt⟩

/-- **All-`r` Oriented Zero-Set Layering Theorem for `psiGfp` (`Z0 = {v : psiGfp D r M v = 0}`):**
Whenever `N⁺(V_bad) ∩ Z0 = ∅` (zero `3`-freeness assumed!), `Z0` strictly layers into
`L_K → ... → L_1 → L_0` (`L_0 = Z0 ∩ V_bad`), every `x ∈ Z0 \ V_bad` has independent `D[N⁺(x)] ≅ I_r`,
and `D[Z0]` is transitive-triangle-free! -/
theorem zero_set_layering_theorem {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 0 < r) (hf2 : IsQFree D 2) (hreg : IsOutRegular D r) {M : ℝ} (hM : 0 < M)
    (hsep : ∀ u : V, (secondOutN D u).card < r → psiGfp D r M u = 0 →
      ∀ v ∈ outN D u, psiGfp D r M v ≠ 0) :
    let Z0 : Finset V := univ.filter fun v => psiGfp D r M v = 0
    (Z0 ⊆ layerReach D r Z0 (Fintype.card V)) ∧
    (∀ k : ℕ, ∀ x ∈ layerSet D r Z0 (k + 1), outN D x ⊆ layerSet D r Z0 k) ∧
    (∀ x ∈ Z0, r ≤ (secondOutN D x).card → ∀ y ∈ outN D x, ∀ y' ∈ outN D x, ¬ D y y') ∧
    (∀ x ∈ Z0, ∀ y ∈ Z0, ∀ z ∈ Z0, D x y → D y z → ¬ D x z) := by
  intro Z0
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  refine layering_of_zero_set hf2 hreg Z0 ?_ ?_ ?_
  · intro x hxZ hx_nobad
    have hx0 : psiGfp D r M x = 0 := (mem_filter.mp hxZ).2
    have hge := psiGfp_ge_of_lt_M (D := D) (r := r) hM.le (by rw [hx0]; exact hM)
    rw [hx0] at hge
    have hcard_ge : (0 : ℝ) ≤ ((secondOutN D x).card : ℝ) - (r : ℝ) := by
      have : (r : ℝ) ≤ ((secondOutN D x).card : ℝ) := by exact_mod_cast hx_nobad
      linarith
    have hsum_nn : 0 ≤ (∑ w ∈ outN D x, psiGfp D r M w) / (r : ℝ) :=
      div_nonneg (sum_nonneg fun w _ => psiGfp_nonneg hM.le w) hrp.le
    have hcard_eqR : ((secondOutN D x).card : ℝ) = (r : ℝ) := by linarith
    have hsum_zero : ∑ w ∈ outN D x, psiGfp D r M w = 0 := by
      have hdiv0 : (∑ w ∈ outN D x, psiGfp D r M w) / (r : ℝ) = 0 := by linarith
      exact (div_eq_zero_iff.mp hdiv0).resolve_right hrp.ne'
    have hall0 := (sum_eq_zero_iff_of_nonneg fun w _ => psiGfp_nonneg hM.le w).mp hsum_zero
    exact ⟨by exact_mod_cast hcard_eqR, fun w hw => mem_filter.mpr ⟨mem_univ w, hall0 w hw⟩⟩
  · intro u huZ hu_bad v hv hvZ
    exact hsep u hu_bad (mem_filter.mp huZ).2 v hv (mem_filter.mp hvZ).2
  · intro U hUZ hUne hUnobad hUclosed
    let g : V → ℝ := fun v => if v ∈ U then M else psiGfp D r M v
    have hgM : ∀ v, g v ≤ M := fun v => by
      dsimp only [g]; split_ifs; exact le_rfl; exact psiGfp_le_M hM.le v
    have hge_d : ∀ v, psiGfp D r M v ≤ g v := fun v => by
      dsimp only [g]; split_ifs; exact psiGfp_le_M hM.le v; exact le_rfl
    have hg_post : ∀ v, g v ≤ psiOp D r M g v := fun v => by
      by_cases hvU : v ∈ U
      · have hsumM : (∑ w ∈ outN D v, g w) / (r : ℝ) = M := by
          have hpt : ∀ w ∈ outN D v, g w = M := fun w hw => by
            have hwU := hUclosed v hvU hw
            dsimp only [g]; simp only [hwU, ↓reduceIte]
          rw [sum_congr rfl hpt, sum_const, nsmul_eq_mul, hreg v, mul_div_cancel_left₀ _ hrp.ne']
        have hcard_ge : (0 : ℝ) ≤ ((secondOutN D v).card : ℝ) - (r : ℝ) := by
          have : (r : ℝ) ≤ ((secondOutN D v).card : ℝ) := by exact_mod_cast hUnobad v hvU
          linarith
        dsimp only [g, psiOp]
        simp only [hvU, ↓reduceIte]
        rw [hsumM]
        exact le_min le_rfl (le_max_of_le_right (by linarith))
      · have hv_eq : g v = psiGfp D r M v := by dsimp only [g]; simp only [hvU, ↓reduceIte]
        rw [hv_eq, psiGfp_fixed (D := D) (r := r) hM.le v]
        exact psiOp_mono hge_d v
    obtain ⟨u0, hu0U⟩ := hUne
    have hcontr := psiGfp_greatest (D := D) (r := r) hgM hg_post u0
    have hu0_0 : psiGfp D r M u0 = 0 := (mem_filter.mp (hUZ hu0U)).2
    dsimp only [g] at hcontr
    simp only [hu0U, ↓reduceIte] at hcontr
    linarith

/-- **All-`r` Oriented Argmax Layering Theorem for the Snell Envelope (`A* = argmax q*`):**
For ANY minimal Snell-envelope fixed point `q* : V → [0, M]` (`M > 0`), whenever
`N⁺(A* ∩ V_bad) ∩ A* = ∅`, `A*` strictly layers into `L_K → ... → L_1 → L_0` (`L_0 = A* ∩ V_bad`),
every `x ∈ A* \ V_bad` has independent `D[N⁺(x)] ≅ I_r`, and `D[A*]` is transitive-triangle-free! -/
theorem argmax_layering_theorem {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 0 < r) (hf2 : IsQFree D 2) (hreg : IsOutRegular D r) {M : ℝ} (hM : 0 < M)
    {q : V → ℝ} (hq0 : ∀ v, 0 ≤ q v) (hqM : ∀ v, q v ≤ M)
    (hq_fix : ∀ v, q v = max (0 : ℝ) (((r : ℝ) - ((secondOutN D v).card : ℝ)) + (∑ w ∈ outN D v, q w) / (r : ℝ)))
    (hq_min : ∀ q' : V → ℝ, (∀ v, 0 ≤ q' v) →
      (∀ v, ((r : ℝ) - ((secondOutN D v).card : ℝ)) + (∑ w ∈ outN D v, q' w) / (r : ℝ) ≤ q' v) →
      ∀ v, q v ≤ q' v)
    (hsep : ∀ u : V, (secondOutN D u).card < r → q u = M → ∀ v ∈ outN D u, q v ≠ M) :
    let Astar : Finset V := univ.filter fun v => q v = M
    (Astar ⊆ layerReach D r Astar (Fintype.card V)) ∧
    (∀ k : ℕ, ∀ x ∈ layerSet D r Astar (k + 1), outN D x ⊆ layerSet D r Astar k) ∧
    (∀ x ∈ Astar, r ≤ (secondOutN D x).card → ∀ y ∈ outN D x, ∀ y' ∈ outN D x, ¬ D y y') ∧
    (∀ x ∈ Astar, ∀ y ∈ Astar, ∀ z ∈ Astar, D x y → D y z → ¬ D x z) := by
  intro Astar
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  refine layering_of_zero_set hf2 hreg Astar ?_ ?_ ?_
  · intro x hxA hx_nobad
    have hxM : q x = M := (mem_filter.mp hxA).2
    have hfix := hq_fix x
    rw [hxM] at hfix
    have hmax_pos : M = ((r : ℝ) - ((secondOutN D x).card : ℝ)) + (∑ w ∈ outN D x, q w) / (r : ℝ) := by
      rcases le_total (0 : ℝ) (((r : ℝ) - ((secondOutN D x).card : ℝ)) + (∑ w ∈ outN D x, q w) / (r : ℝ)) with h | h
      · rw [max_eq_right h] at hfix; exact hfix
      · rw [max_eq_left h] at hfix; linarith
    have hsum_le : (∑ w ∈ outN D x, q w) / (r : ℝ) ≤ M := by
      have hs : ∑ w ∈ outN D x, q w ≤ ∑ _w ∈ outN D x, M := sum_le_sum fun w _ => hqM w
      rw [sum_const, nsmul_eq_mul, hreg x] at hs
      have := div_le_div_of_nonneg_right hs hrp.le
      rwa [mul_div_cancel_left₀ _ hrp.ne'] at this
    have hcard_le : (r : ℝ) - ((secondOutN D x).card : ℝ) ≤ 0 := by
      have : (r : ℝ) ≤ ((secondOutN D x).card : ℝ) := by exact_mod_cast hx_nobad
      linarith
    have hcard_eqR : ((secondOutN D x).card : ℝ) = (r : ℝ) := by linarith
    have hsum_eq : ∑ w ∈ outN D x, q w = (r : ℝ) * M := by
      have hdivM : (∑ w ∈ outN D x, q w) / (r : ℝ) = M := by linarith
      calc ∑ w ∈ outN D x, q w = ((∑ w ∈ outN D x, q w) / (r : ℝ)) * (r : ℝ) := (div_mul_cancel₀ _ hrp.ne').symm
        _ = (r : ℝ) * M := by rw [hdivM]; ring
    have hdiff0 : ∑ w ∈ outN D x, (M - q w) = 0 := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hreg x, hsum_eq, sub_self]
    have hallM := (sum_eq_zero_iff_of_nonneg fun w _ => sub_nonneg.mpr (hqM w)).mp hdiff0
    exact ⟨by exact_mod_cast hcard_eqR, fun w hw => mem_filter.mpr ⟨mem_univ w, by linarith [hallM w hw]⟩⟩
  · intro u huA hu_bad v hv hvA
    exact hsep u hu_bad (mem_filter.mp huA).2 v hv (mem_filter.mp hvA).2
  · intro U hUA hUne hUnobad hUclosed
    let q' : V → ℝ := fun v => if v ∈ U then 0 else q v
    have hq'0 : ∀ v, 0 ≤ q' v := fun v => by dsimp only [q']; split_ifs; exact le_rfl; exact hq0 v
    have hq'_le : ∀ v, q' v ≤ q v := fun v => by dsimp only [q']; split_ifs; exact hq0 v; exact le_rfl
    have hq'_super : ∀ v, ((r : ℝ) - ((secondOutN D v).card : ℝ)) + (∑ w ∈ outN D v, q' w) / (r : ℝ) ≤ q' v := by
      intro v
      by_cases hvU : v ∈ U
      · have hsum0 : ∑ w ∈ outN D v, q' w = 0 := sum_eq_zero fun w hw => by
          have hwU := hUclosed v hvU hw
          dsimp only [q']; simp only [hwU, ↓reduceIte]
        have hcard_le : (r : ℝ) - ((secondOutN D v).card : ℝ) ≤ 0 := by
          have : (r : ℝ) ≤ ((secondOutN D v).card : ℝ) := by exact_mod_cast hUnobad v hvU
          linarith
        dsimp only [q']; simp only [hvU, ↓reduceIte]; rw [hsum0, zero_div, add_zero]; exact hcard_le
      · have hv_eq : q' v = q v := by dsimp only [q']; simp only [hvU, ↓reduceIte]
        have hsum_le : (∑ w ∈ outN D v, q' w) / (r : ℝ) ≤ (∑ w ∈ outN D v, q w) / (r : ℝ) :=
          div_le_div_of_nonneg_right (sum_le_sum fun w _ => hq'_le w) hrp.le
        have hq_ge : ((r : ℝ) - ((secondOutN D v).card : ℝ)) + (∑ w ∈ outN D v, q w) / (r : ℝ) ≤ q v := by
          rw [hq_fix v]; exact le_max_right _ _
        linarith
    obtain ⟨u0, hu0U⟩ := hUne
    have hcontr := hq_min q' hq'0 hq'_super u0
    have hu0M : q u0 = M := (mem_filter.mp (hUA hu0U)).2
    dsimp only [q'] at hcontr
    simp only [hu0U, ↓reduceIte] at hcontr
    linarith

end LayeringTheorems

end

/-! ## Section 7: Axiom Guards -/

/--
info: 'LeanCH.DirectCapstone.HarmonicBootstrap.boundedPotential_iff_psiGfp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundedPotential_iff_psiGfp

/--
info: 'LeanCH.DirectCapstone.HarmonicBootstrap.wmf1_and_thomasse635_of_psiGfp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wmf1_and_thomasse635_of_psiGfp

/--
info: 'LeanCH.DirectCapstone.HarmonicBootstrap.literal_CH3_of_psiGfp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_psiGfp

/--
info: 'LeanCH.DirectCapstone.HarmonicBootstrap.boundedPotential_r_iff_min_inflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundedPotential_r_iff_min_inflow

/--
info: 'LeanCH.DirectCapstone.HarmonicBootstrap.lovasz_secondOutN_uncrossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lovasz_secondOutN_uncrossing

/--
info: 'LeanCH.DirectCapstone.HarmonicBootstrap.ambient_E_compensation_lemma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ambient_E_compensation_lemma

/--
info: 'LeanCH.DirectCapstone.HarmonicBootstrap.r3_oriented_bounded_potential_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms r3_oriented_bounded_potential_one

/--
info: 'LeanCH.DirectCapstone.HarmonicBootstrap.thomasse635_and_wmf1_of_r3_oriented' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms thomasse635_and_wmf1_of_r3_oriented

/--
info: 'LeanCH.DirectCapstone.HarmonicBootstrap.mf1_and_conj615_of_r3_regular_oriented' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mf1_and_conj615_of_r3_regular_oriented

/--
info: 'LeanCH.DirectCapstone.HarmonicBootstrap.clean_trap_harmonic_floor_bootstrap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms clean_trap_harmonic_floor_bootstrap

/--
info: 'LeanCH.DirectCapstone.HarmonicBootstrap.zero_set_layering_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_set_layering_theorem

/--
info: 'LeanCH.DirectCapstone.HarmonicBootstrap.argmax_layering_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms argmax_layering_theorem

end LeanCH.DirectCapstone.HarmonicBootstrap
