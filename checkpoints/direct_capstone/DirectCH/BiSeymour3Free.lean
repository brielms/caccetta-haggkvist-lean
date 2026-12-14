import checkpoints.direct_capstone.DirectCH.QuadHinge
import checkpoints.direct_capstone.DirectCH.PruningBlowup
import checkpoints.direct_capstone.DirectCH.SeymourPack
import OAI.Combinatorics.SecondNeighborhood.SubsetAugmentation

/-! # `BI-SEYMOUR-3FREE` — Purely Unweighted 2-Step `CH(3)` Target & All-`q` `SubsetDeficit`

This module formalizes the sharpest purely combinatorial unweighted target for full literal `CH(3)`
and the exact all-`q` arc-deletion engine for `(q - 2)`-fold Seymour:

1. **Purely Unweighted 2-Step `BiSeymour3FreeUnweighted` (`N^{++} ∪ N^{--}`, `w ≡ 1`):**
   On any finite nonempty 3-free digraph `D = (V, A)`, let `twoStepN D v = secondOutN D v ∪ secondInN D v`
   (which satisfies `twoStepN D v ⊆ E(v)` on every 3-free digraph, with exact equality on maximal
   3-free digraphs). For every bipartition `S` and `τ : ℕ` with `max_S d⁻ ≤ τ ≤ min_{¬S} d⁻`:
   `∃ v, 0 ≤ α * (|twoStepN(v) ∩ S| - |O_v ∩ S|) + (1 - α) * (|twoStepN(v) ∩ ¬S| - |I_v ∩ ¬S|)`.
   - `biSeymour3Free_nat_of_unweighted`: independent-set blowup preserves 3-freeness and all 1-step
     and 2-step neighborhoods identically.
   - `monotoneBiSeymour_of_biSeymour3FreeUnweighted`: support restriction `supp(w)` + strict gap
     `δ = min_{S₀} w > 0` lifts unweighted `w ≡ 1` `BiSeymour3FreeUnweighted` directly to
     real-weighted `MonotoneBiSeymour 3 α`!
   - `literal_CH_fixedQ_of_quadHinge` & `literal_CH3_of_biSeymour3FreeUnweighted`:
     proving unweighted `BiSeymour3FreeUnweighted (2/3)` on all finite nonempty 3-free digraphs
     proves **FULL LITERAL `CaccettaHaggkvistFixedQ 3`**!

2. **Unconditional Closures of `BiSeymour3Free`:**
   - `biSeymour3Free_of_no_T_to_S`: 2-line closure via `OAI` (`weighted_secondNeighborhood_nat`)
     whenever no arc goes from `¬S` to `S` (including both endpoints `S = ∅` and `¬S = ∅`).
   - `biSeymour3Free_of_sink_in_S`: 4-line closure for all `α ∈ [1/2, 1]` whenever `S` contains a
     sink `v₀` of `D` whose `¬S`-in-neighborhood `I_{v₀} ∩ ¬S` has a source (covering all DAGs).

3. **All-`q` Exact `LevelBiSeymourStrict` Collapse & All-`q` `OAI`-Style `SubsetDeficit`:**
   - `levelBiSeymourStrict_collapse`: eliminates `u = w - z` identically for all `q ≥ 2`:
     `(q - 1)(E z - (q - 2) A z) + (E u - (q - 2) Aᵀ u) = (E w - (q - 2) Aᵀ w) + (q - 2)(Z - z - q A z)`.
   - `allQ_subsetDeficit_of_arcMinimal`: exact all-`q` generalization of `OAI`'s `Deletion.lean`
     + `SubsetAugmentation.lean`: every arc-minimal `q`-free counterexample to `(q - 2)`-fold
     Seymour (`|R_{≤q-1}(v)| ≥ (q - 1) |N₁⁺(v)|`) satisfies
     `|R_{≤q-1}(S) \ N₁⁺(S)| < (q - 2) |N₁⁺(S) \ S|` for every subset `S` with nonempty
     out-boundary `N₁⁺(S) \ S`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

/-! ### Part 1: Literal Fixed-`q` Caccetta–Häggkvist Statement & Bridge from `QuadHinge` -/

/-- Literal fixed-`q` Caccetta–Häggkvist statement: every loopless digraph on `n ≥ 1` vertices
    with `n ≤ q * r` (`r ≥ 1`) and minimum outdegree at least `r` has a directed cycle of
    length at most `q`. -/
def CaccettaHaggkvistFixedQ (q : ℕ) : Prop :=
  ∀ (n r : ℕ) (G : CH.Digraph),
    1 ≤ n → 1 ≤ r → n ≤ q * r →
    CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
    CH.HasDirectedCycleAtMost G n q

/-- **Fixed-`q` Direct Bridge `QuadHinge q` ⇒ `CaccettaHaggkvistFixedQ q` (`q ≥ 3`):** -/
theorem literal_CH_fixedQ_of_quadHinge {q : ℕ} (hq : 3 ≤ q)
    (hQH : ∀ m : ℕ, 1 ≤ m →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D], IsQFree D q → QuadHinge q D) :
    CaccettaHaggkvistFixedQ q := by
  intro n r G hn hr hnr hloop hmin
  by_contra hno
  have hfree : IsQFree (chAdj G n) q := ch_noCycle_to_isQFree hloop hno
  have hfree_rev : IsQFree (revAdj (chAdj G n)) q := isQFree_revAdj hfree
  have hfree2_rev : IsQFree (revAdj (chAdj G n)) 2 :=
    fun k hk1 hk2 => hfree_rev k hk1 (by omega)
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hbound : FracDomNonedge q (revAdj (chAdj G n)) :=
    @fracDomNonedge_of_quadHinge (Fin n) _ _ hne q (revAdj (chAdj G n)) _
      (hQH n hn (revAdj (chAdj G n)) hfree_rev)
  let x : Fin n → ℝ := fun _ => (r : ℝ)⁻¹
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hx_nn : ∀ v, 0 ≤ x v := fun _ => inv_nonneg.mpr hr_pos.le
  have hx_dom : ∀ v, 1 ≤ inLoad (revAdj (chAdj G n)) x v := by
    intro v
    have hcard_eq : (inN (revAdj (chAdj G n)) v).card = (outN (chAdj G n) v).card := rfl
    have hdeg : (r : ℝ) ≤ ((inN (revAdj (chAdj G n)) v).card : ℝ) := by
      rw [hcard_eq]; exact_mod_cast ch_minOutdeg_to_finset_card hmin v
    unfold inLoad x
    rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, one_le_div hr_pos]
    exact hdeg
  have hne_ge := hbound x hx_nn hx_dom
  have hpart := oriented_quad_partition hfree2_rev x
  have hsum_x : (∑ _u : Fin n, x _u) = (n : ℝ) / (r : ℝ) := by
    simp [x, Finset.sum_const, div_eq_mul_inv]
  have hsum_sq : (∑ _u : Fin n, (x _u) ^ 2) = (n : ℝ) / (r : ℝ) ^ 2 := by
    simp [x, Finset.sum_const, div_eq_mul_inv, inv_pow]
  have harc_ge : (n : ℝ) / (r : ℝ) ≤ ∑ u : Fin n, x u * outLoad (revAdj (chAdj G n)) x u := by
    rw [← sum_mul_inLoad_eq_outLoad]
    calc (n : ℝ) / (r : ℝ) = ∑ _v : Fin n, (r : ℝ)⁻¹ * 1 := by
            simp [Finset.sum_const, div_eq_mul_inv]
      _ ≤ ∑ v : Fin n, x v * inLoad (revAdj (chAdj G n)) x v :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hx_dom v) (hx_nn v)
  rw [hsum_x, hsum_sq] at hpart
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnr_r : (n : ℝ) ≤ (q : ℝ) * (r : ℝ) := by exact_mod_cast hnr
  have hq2_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  unfold fdnConst at hne_ge
  have hmul : ((n : ℝ) / (r : ℝ)) ^ 2 ≥ (n : ℝ) / (r : ℝ) ^ 2 + 2 * ((n : ℝ) / (r : ℝ)) +
      (q : ℝ) * ((q : ℝ) - 2) := by linarith
  have hclear : (n : ℝ) ^ 2 ≥ (n : ℝ) + 2 * (n : ℝ) * (r : ℝ) + (q : ℝ) * ((q : ℝ) - 2) * (r : ℝ) ^ 2 := by
    have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := sq_pos_of_pos hr_pos
    have h1 := mul_le_mul_of_nonneg_right hmul hr2.le
    have hlhs : ((n : ℝ) / (r : ℝ)) ^ 2 * (r : ℝ) ^ 2 = (n : ℝ) ^ 2 := by field_simp
    have hrhs : ((n : ℝ) / (r : ℝ) ^ 2 + 2 * ((n : ℝ) / (r : ℝ)) +
        (q : ℝ) * ((q : ℝ) - 2)) * (r : ℝ) ^ 2 =
        (n : ℝ) + 2 * (n : ℝ) * (r : ℝ) + (q : ℝ) * ((q : ℝ) - 2) * (r : ℝ) ^ 2 := by field_simp
    linarith
  have hr_le_n : (r : ℝ) ≤ (n : ℝ) := by
    have hdeg0 := ch_minOutdeg_to_finset_card hmin ⟨0, hn⟩
    have hcard : (outN (chAdj G n) ⟨0, hn⟩).card ≤ n := by
      calc (outN (chAdj G n) ⟨0, hn⟩).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    exact_mod_cast le_trans hdeg0 hcard
  have hnr2 : ((n : ℝ) - (r : ℝ)) ^ 2 ≤ (((q : ℝ) - 1) * (r : ℝ)) ^ 2 := by nlinarith
  nlinarith

/-! ### Part 2: 2-Step Neighborhoods & Purely Integer `BiSeymour3FreeUnweighted` -/

/-- Second out-neighborhood `N^{++}(v) = {u ≠ v : ¬ D v u ∧ ∃ w, D v w ∧ D w u}`. -/
def secondOutN {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => u ≠ v ∧ ¬ D v u ∧ ∃ w : V, D v w ∧ D w u

/-- Second in-neighborhood `N^{--}(v) = {u ≠ v : ¬ D u v ∧ ∃ w, D u w ∧ D w v}`. -/
def secondInN {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => u ≠ v ∧ ¬ D u v ∧ ∃ w : V, D u w ∧ D w v

/-- Symmetric 2-step neighborhood `twoStepN D v = N^{++}(v) ∪ N^{--}(v)`.
    On every 3-free digraph, `twoStepN D v ⊆ E(v)`, with equality on maximal 3-free digraphs! -/
def twoStepN {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (v : V) : Finset V :=
  secondOutN D v ∪ secondInN D v

@[simp] lemma mem_secondOutN {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {v u : V} :
    u ∈ secondOutN D v ↔ u ≠ v ∧ ¬ D v u ∧ ∃ w : V, D v w ∧ D w u := by
  classical
  simp [secondOutN]

@[simp] lemma mem_secondInN {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {v u : V} :
    u ∈ secondInN D v ↔ u ≠ v ∧ ¬ D u v ∧ ∃ w : V, D u w ∧ D w v := by
  classical
  simp [secondInN]

@[simp] lemma mem_twoStepN {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {v u : V} :
    u ∈ twoStepN D v ↔ u ∈ secondOutN D v ∨ u ∈ secondInN D v := by
  simp [twoStepN]

/-- On any 3-free digraph, every `u ∈ secondOutN D v` is a non-neighbor of `v`. -/
lemma secondOutN_subset_nonEdge {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf3 : IsQFree D 3) {v u : V}
    (hu : u ∈ secondOutN D v) : v ≠ u ∧ ¬ D v u ∧ ¬ D u v := by
  obtain ⟨huv, hnot, w, hvw, hwu⟩ := mem_secondOutN.mp hu
  refine ⟨huv.symm, hnot, fun huv' => ?_⟩
  exact hf3 3 (by omega) (by omega) v ⟨w, hvw, ⟨u, hwu, ⟨v, huv', rfl⟩⟩⟩

/-- On any 3-free digraph, every `u ∈ secondInN D v` is a non-neighbor of `v`. -/
lemma secondInN_subset_nonEdge {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf3 : IsQFree D 3) {v u : V}
    (hu : u ∈ secondInN D v) : v ≠ u ∧ ¬ D v u ∧ ¬ D u v := by
  obtain ⟨huv, hnot, w, huw, hwv⟩ := mem_secondInN.mp hu
  refine ⟨huv.symm, fun hvu => ?_, hnot⟩
  exact hf3 3 (by omega) (by omega) v ⟨u, hvu, ⟨w, huw, ⟨v, hwv, rfl⟩⟩⟩

/-- On any 3-free digraph, every `u ∈ twoStepN D v` is a non-neighbor of `v`. -/
lemma twoStepN_subset_nonEdge {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf3 : IsQFree D 3) {v u : V}
    (hu : u ∈ twoStepN D v) : v ≠ u ∧ ¬ D v u ∧ ¬ D u v := by
  rcases mem_twoStepN.mp hu with h | h
  · exact secondOutN_subset_nonEdge hf3 h
  · exact secondInN_subset_nonEdge hf3 h

/-- **Purely Combinatorial Unweighted 3-Free 2-Step Bi-Seymour (`w ≡ 1`, integer `τ`):**
    For every bipartition `S` with `∀ x ∈ S, d⁻(x) ≤ τ` and `∀ y ∉ S, τ ≤ d⁻(y)`:
    `∃ v, 0 ≤ α * (|twoStepN(v) ∩ S| - |O_v ∩ S|) + (1 - α) * (|twoStepN(v) ∩ ¬S| - |I_v ∩ ¬S|)`. -/
def BiSeymour3FreeUnweighted {V : Type*} [Fintype V] [DecidableEq V]
    (α : ℝ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ (S : V → Prop) [DecidablePred S] (τ : ℕ),
    (∀ x, S x → (inN D x).card ≤ τ) →
    (∀ y, ¬ S y → τ ≤ (inN D y).card) →
    ∃ v : V,
      0 ≤ α * (((twoStepN D v).filter S).card - ((outN D v).filter S).card : ℝ) +
          (1 - α) * (((twoStepN D v).filter (fun y => ¬ S y)).card -
            ((inN D v).filter (fun y => ¬ S y)).card : ℝ)

/-! ### Part 3: Unweighted Independent-Set Blowup ⇒ Real-Weighted `MonotoneBiSeymour 3` ⇒ Full `CH(3)` -/

/-- Exact integer-weight lift via independent-set blowup (preserving `IsQFree 3`!): -/
theorem biSeymour3Free_nat_of_unweighted
    {α : ℝ}
    (hU : ∀ m : ℕ, 1 ≤ m →
      ∀ (G : Fin m → Fin m → Prop) [DecidableRel G], IsQFree G 3 → BiSeymour3FreeUnweighted α G)
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D] (hf3 : IsQFree D 3)
    (S : V → Prop) [DecidablePred S]
    (k : V → ℕ) (hk : ∀ v, 0 < k v)
    (τ : ℕ)
    (hS : ∀ x, S x → (∑ u ∈ inN D x, k u) ≤ τ)
    (hT : ∀ y, ¬ S y → τ ≤ (∑ u ∈ inN D y, k u)) :
    ∃ v : V,
      0 ≤ α * ((∑ x ∈ (twoStepN D v).filter S, (k x : ℝ)) -
               (∑ x ∈ (outN D v).filter S, (k x : ℝ))) +
          (1 - α) * ((∑ y ∈ (twoStepN D v).filter (fun u => ¬ S u), (k y : ℝ)) -
                     (∑ y ∈ (inN D v).filter (fun u => ¬ S u), (k y : ℝ))) := by
  classical
  let B := Σ v : V, Fin (k v)
  have hBne : Nonempty B := ⟨⟨Classical.arbitrary V, ⟨0, hk _⟩⟩⟩
  set m := Fintype.card B
  have hm1 : 1 ≤ m := Fintype.card_pos_iff.mpr hBne
  let e : B ≃ Fin m := Fintype.equivFin B
  let R : B → B → Prop := fun a b => D a.1 b.1
  let G : Fin m → Fin m → Prop := fun i j => R (e.symm i) (e.symm j)
  have hasym : ∀ u v : V, D u v → ¬ D v u := fun u v huv hvu =>
    hf3 2 (by omega) (by omega) u ⟨v, huv, ⟨u, hvu, rfl⟩⟩
  have hG3 : IsQFree G 3 := by
    have hwalk : ∀ {len : ℕ} {i j : Fin m}, hasWalk G len i j → hasWalk D len (e.symm i).1 (e.symm j).1 := by
      intro len
      induction len with
      | zero => intro i j h; rw [hasWalk] at h ⊢; subst h; rfl
      | succ l ih => intro i j ⟨z, hiz, hzj⟩; exact ⟨(e.symm z).1, hiz, ih hzj⟩
    intro r hr1 hr2 i hcyc
    exact hf3 r hr1 hr2 (e.symm i).1 (hwalk hcyc)
  let SB : B → Prop := fun a => S a.1
  let SG : Fin m → Prop := fun i => SB (e.symm i)
  have hcard_in : ∀ a : B, (inN G (e a)).card = ∑ u ∈ inN D a.1, k u := by
    intro a
    have h1 : (inN G (e a)).card = (Finset.univ.filter fun b : B => R b a).card := by
      unfold inN
      refine Finset.card_bij (fun i _ => e.symm i) (fun i hi => ?_) (fun i₁ _ i₂ _ h => e.symm.injective h)
        (fun b hb => ⟨e b, ?_, e.symm_apply_apply b⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, G] at hi ⊢
        simpa [e.symm_apply_apply] using hi
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, G] at hb ⊢
        simpa [e.symm_apply_apply] using hb
    have h2 : (Finset.univ.filter fun b : B => R b a) =
        (inN D a.1).sigma (fun u => (Finset.univ : Finset (Fin (k u)))) := by
      ext ⟨u, i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R]
      exact (Finset.mem_sigma.trans (by simp [mem_inN])).symm
    rw [h1, h2, Finset.card_sigma]
    simp
  have hGS : ∀ i : Fin m, SG i → (inN G i).card ≤ τ := by
    intro i hi
    have hEq := hcard_in (e.symm i)
    rw [e.apply_symm_apply] at hEq
    rw [hEq]
    exact hS (e.symm i).1 hi
  have hGT : ∀ i : Fin m, ¬ SG i → τ ≤ (inN G i).card := by
    intro i hi
    have hEq := hcard_in (e.symm i)
    rw [e.apply_symm_apply] at hEq
    rw [hEq]
    exact hT (e.symm i).1 hi
  obtain ⟨i₀, hi₀⟩ := hU m hm1 G hG3 SG τ hGS hGT
  let a₀ : B := e.symm i₀
  have hi₀_eq : e a₀ = i₀ := e.apply_symm_apply i₀
  refine ⟨a₀.1, ?_⟩
  have hcard_sigma_bij : ∀ (P : Fin m → Prop) [DecidablePred P] (Q : V → Prop) [DecidablePred Q],
      (∀ b : B, P (e b) ↔ Q b.1) →
      ((Finset.univ.filter P).card : ℝ) = ∑ u ∈ Finset.univ.filter Q, (k u : ℝ) := by
    intro P _ Q _ hiff
    have h1 : (Finset.univ.filter P).card = (Finset.univ.filter fun b : B => Q b.1).card := by
      refine Finset.card_bij (fun i _ => e.symm i) (fun i hi => ?_) (fun i₁ _ i₂ _ h => e.symm.injective h)
        (fun b hb => ⟨e b, ?_, e.symm_apply_apply b⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact (hiff (e.symm i)).mp (by simpa [e.apply_symm_apply] using hi)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact (hiff b).mpr hb
    have h2 : (Finset.univ.filter fun b : B => Q b.1) =
        (Finset.univ.filter Q).sigma (fun u => (Finset.univ : Finset (Fin (k u)))) := by
      ext ⟨u, i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_sigma.trans (by simp)).symm
    rw [h1, h2, Finset.card_sigma]
    simp
  have hmem_out : ∀ b : B, (e b ∈ (outN G i₀).filter SG) ↔ (b.1 ∈ (outN D a₀.1).filter S) := by
    intro b; simp [mem_outN, G, R, SG, SB, a₀, e.symm_apply_apply]
  have hmem_in : ∀ b : B, (e b ∈ (inN G i₀).filter (fun y => ¬ SG y)) ↔
      (b.1 ∈ (inN D a₀.1).filter (fun u => ¬ S u)) := by
    intro b; simp [mem_inN, G, R, SG, SB, a₀, e.symm_apply_apply]
  have hmem_secOut : ∀ b : B, (e b ∈ secondOutN G i₀) ↔ (b.1 ∈ secondOutN D a₀.1) := by
    intro b
    simp only [mem_secondOutN, G, R, a₀, e.symm_apply_apply]
    constructor
    · rintro ⟨_, hnot, w, h1, h2⟩
      refine ⟨?_, hnot, (e.symm w).1, h1, h2⟩
      intro heq; rw [heq] at h2; exact hasym a₀.1 (e.symm w).1 h1 h2
    · rintro ⟨hne, hnot, w, h1, h2⟩
      refine ⟨fun heq => hne (congrArg Sigma.fst (e.injective (by simpa [hi₀_eq] using heq))), hnot,
        e ⟨w, ⟨0, hk w⟩⟩, ?_, ?_⟩
      · simpa [e.symm_apply_apply] using h1
      · simpa [e.symm_apply_apply] using h2
  have hmem_secIn : ∀ b : B, (e b ∈ secondInN G i₀) ↔ (b.1 ∈ secondInN D a₀.1) := by
    intro b
    simp only [mem_secondInN, G, R, a₀, e.symm_apply_apply]
    constructor
    · rintro ⟨_, hnot, w, h1, h2⟩
      refine ⟨?_, hnot, (e.symm w).1, h1, h2⟩
      intro heq; rw [heq] at h1; exact hasym a₀.1 (e.symm w).1 h1 h2
    · rintro ⟨hne, hnot, w, h1, h2⟩
      refine ⟨fun heq => hne (congrArg Sigma.fst (e.injective (by simpa [hi₀_eq] using heq))), hnot,
        e ⟨w, ⟨0, hk w⟩⟩, ?_, ?_⟩
      · simpa [e.symm_apply_apply] using h1
      · simpa [e.symm_apply_apply] using h2
  have hmem_twoS : ∀ b : B, (e b ∈ (twoStepN G i₀).filter SG) ↔ (b.1 ∈ (twoStepN D a₀.1).filter S) := by
    intro b; simp only [Finset.mem_filter, mem_twoStepN, hmem_secOut b, hmem_secIn b, SG, SB, e.symm_apply_apply]
  have hmem_twoT : ∀ b : B, (e b ∈ (twoStepN G i₀).filter (fun y => ¬ SG y)) ↔
      (b.1 ∈ (twoStepN D a₀.1).filter (fun u => ¬ S u)) := by
    intro b; simp only [Finset.mem_filter, mem_twoStepN, hmem_secOut b, hmem_secIn b, SG, SB, e.symm_apply_apply]
  have h1 : (((twoStepN G i₀).filter SG).card : ℝ) = ∑ x ∈ (twoStepN D a₀.1).filter S, (k x : ℝ) := by
    have := hcard_sigma_bij (fun i => i ∈ (twoStepN G i₀).filter SG)
      (fun u => u ∈ (twoStepN D a₀.1).filter S) hmem_twoS
    simpa only [Finset.filter_mem_eq_inter, Finset.univ_inter] using this
  have h2 : (((outN G i₀).filter SG).card : ℝ) = ∑ x ∈ (outN D a₀.1).filter S, (k x : ℝ) := by
    have := hcard_sigma_bij (fun i => i ∈ (outN G i₀).filter SG)
      (fun u => u ∈ (outN D a₀.1).filter S) hmem_out
    simpa only [Finset.filter_mem_eq_inter, Finset.univ_inter] using this
  have h3 : (((twoStepN G i₀).filter (fun y => ¬ SG y)).card : ℝ) =
      ∑ y ∈ (twoStepN D a₀.1).filter (fun u => ¬ S u), (k y : ℝ) := by
    have := hcard_sigma_bij (fun i => i ∈ (twoStepN G i₀).filter (fun y => ¬ SG y))
      (fun u => u ∈ (twoStepN D a₀.1).filter (fun u => ¬ S u)) hmem_twoT
    simpa only [Finset.filter_mem_eq_inter, Finset.univ_inter] using this
  have h4 : (((inN G i₀).filter (fun y => ¬ SG y)).card : ℝ) =
      ∑ y ∈ (inN D a₀.1).filter (fun u => ¬ S u), (k y : ℝ) := by
    have := hcard_sigma_bij (fun i => i ∈ (inN G i₀).filter (fun y => ¬ SG y))
      (fun u => u ∈ (inN D a₀.1).filter (fun u => ¬ S u)) hmem_in
    simpa only [Finset.filter_mem_eq_inter, Finset.univ_inter] using this
  rw [h1, h2, h3, h4] at hi₀
  exact hi₀

/-- **Unconditional Endpoint & One-Way Cut Closure (`no T → S arcs`):**
    On ANY finite nonempty oriented graph `D` with bipartition `S` such that no arc goes from
    `¬S` to `S` (including both endpoints `S = ∅` and `¬S = ∅`), the 2-step Bi-Seymour inequality
    holds for every `α ∈ [0, 1]` directly from `OAI`'s `weighted_secondNeighborhood_nat`! -/
theorem biSeymour3Free_of_no_T_to_S {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2)
    (S : V → Prop) [DecidablePred S]
    (hnoTS : ∀ y x, ¬ S y → S x → ¬ D y x)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    let z : V → ℝ := fun x => if S x then w x else 0
    let u : V → ℝ := fun x => if S x then 0 else w x
    ∃ v : V,
      0 ≤ α * ((∑ x ∈ twoStepN D v, z x) - outLoad D z v) +
          (1 - α) * ((∑ y ∈ twoStepN D v, u y) - inLoad D u v) := by
  classical
  dsimp only
  set z : V → ℝ := fun x => if S x then w x else 0
  set u : V → ℝ := fun x => if S x then 0 else w x
  have hz_nn : ∀ v, 0 ≤ z v := fun v => by dsimp only [z]; split_ifs; exact hw v; exact le_rfl
  have hu_nn : ∀ v, 0 ≤ u v := fun v => by dsimp only [u]; split_ifs; exact le_rfl; exact hw v
  by_cases hT : ∃ y : V, ¬ S y
  · let Tsub := {v : V // ¬ S v}
    have hTne : Nonempty Tsub := by obtain ⟨y, hy⟩ := hT; exact ⟨⟨y, hy⟩⟩
    let DT : Tsub → Tsub → Prop := fun a b => D a.1 b.1
    have hDT2 : IsQFree DT 2 := by
      have hwalk : ∀ {l : ℕ} {a b : Tsub}, hasWalk DT l a b → hasWalk D l a.1 b.1 := by
        intro l; induction l with
        | zero => intro a b h; rw [hasWalk] at h ⊢; subst h; rfl
        | succ m ih => intro a b ⟨c, hac, hcb⟩; exact ⟨c.1, hac, ih hcb⟩
      intro r hr1 hr2 a hcyc; exact hf2 r hr1 hr2 a.1 (hwalk hcyc)
    have hori_DTrev : OAI.SeymourSecondNeighborhood.IsOriented (fun a b : Tsub => DT b a) :=
      ⟨fun v hvv => hDT2 1 (by omega) (by omega) v ⟨v, hvv, rfl⟩,
       fun {a b} hab hba => hDT2 2 (by omega) (by omega) a ⟨b, hba, ⟨a, hab, rfl⟩⟩⟩
    have hstep : ∀ K : ℕ, 0 < K → ∃ v : Tsub,
        (∑ y ∈ inN DT v, u y.1) ≤ (∑ y ∈ secondInN DT v, u y.1) + ((Fintype.card Tsub : ℝ) / (K : ℝ)) := by
      intro K hK
      have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      let kn : Tsub → ℕ := fun a => Nat.floor ((K : ℝ) * u a.1) + 1
      obtain ⟨v, hv⟩ := @weighted_secondNeighborhood_nat Tsub _ _ hTne (fun a b => DT b a) hori_DTrev kn (fun _ => Nat.succ_pos _)
      refine ⟨v, ?_⟩
      have hv_r : (∑ a ∈ OAI.SeymourSecondNeighborhood.firstNeighbors (fun a b => DT b a) v, (kn a : ℝ)) ≤
          ∑ a ∈ OAI.SeymourSecondNeighborhood.secondNeighbors (fun a b => DT b a) v, (kn a : ℝ) := by
        exact_mod_cast hv
      have hfn : OAI.SeymourSecondNeighborhood.firstNeighbors (fun a b => DT b a) v = inN DT v := by
        ext a; simp [OAI.SeymourSecondNeighborhood.mem_firstNeighbors, mem_inN]
      have hsn : OAI.SeymourSecondNeighborhood.secondNeighbors (fun a b => DT b a) v = secondInN DT v := by
        ext a; simp only [OAI.SeymourSecondNeighborhood.mem_secondNeighbors, mem_secondInN]
        constructor
        · rintro ⟨hne, hnot, c, hvc, hca⟩; exact ⟨hne, hnot, c, hca, hvc⟩
        · rintro ⟨hne, hnot, c, hac, hcv⟩; exact ⟨hne, hnot, c, hcv, hac⟩
      rw [hfn, hsn] at hv_r
      have hlo : (K : ℝ) * (∑ y ∈ inN DT v, u y.1) ≤ ∑ y ∈ inN DT v, (kn y : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        have hlt := Nat.lt_floor_add_one ((K : ℝ) * u y.1)
        have : (kn y : ℝ) = (Nat.floor ((K : ℝ) * u y.1) : ℝ) + 1 := by dsimp [kn]; push_cast; ring
        linarith
      have hhi : (∑ y ∈ secondInN DT v, (kn y : ℝ)) ≤ (K : ℝ) * (∑ y ∈ secondInN DT v, u y.1) + (Fintype.card Tsub : ℝ) := by
        have h1 : (∑ y ∈ secondInN DT v, (kn y : ℝ)) ≤ ∑ y ∈ secondInN DT v, ((K : ℝ) * u y.1 + 1) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hfl := Nat.floor_le (mul_nonneg hKpos.le (hu_nn y.1))
          have : (kn y : ℝ) = (Nat.floor ((K : ℝ) * u y.1) : ℝ) + 1 := by dsimp [kn]; push_cast; ring
          linarith
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
        have hcard : ((secondInN DT v).card : ℝ) ≤ (Fintype.card Tsub : ℝ) := by
          exact_mod_cast Finset.card_le_univ (secondInN DT v)
        linarith
      have hcomb : (K : ℝ) * (∑ y ∈ inN DT v, u y.1) ≤ (K : ℝ) * (∑ y ∈ secondInN DT v, u y.1) + (Fintype.card Tsub : ℝ) := by
        linarith
      have hdiv := div_le_div_of_nonneg_right hcomb hKpos.le
      rw [mul_div_cancel_left₀ _ hKpos.ne', add_div, mul_div_cancel_left₀ _ hKpos.ne'] at hdiv
      exact hdiv
    have hex_v : ∃ v : Tsub, (∑ y ∈ inN DT v, u y.1) ≤ ∑ y ∈ secondInN DT v, u y.1 := by
      by_contra hall; push Not at hall
      let gap : Tsub → ℝ := fun v => (∑ y ∈ inN DT v, u y.1) - ∑ y ∈ secondInN DT v, u y.1
      have hgap_pos : ∀ v : Tsub, 0 < gap v := fun v => sub_pos.mpr (hall v)
      have hTuniv_ne : (Finset.univ : Finset Tsub).Nonempty := by
        obtain ⟨a⟩ := hTne; exact ⟨a, Finset.mem_univ a⟩
      obtain ⟨vmin, _, hmin⟩ := Finset.exists_min_image Finset.univ gap hTuniv_ne
      set δ := gap vmin
      have hδ_pos : 0 < δ := hgap_pos vmin
      obtain ⟨K, hK⟩ := exists_nat_gt ((Fintype.card Tsub : ℝ) / δ)
      have hK_pos : 0 < K := by
        by_contra h0; have : K = 0 := by omega
        subst this; simp at hK
        have : (0 : ℝ) ≤ (Fintype.card Tsub : ℝ) / δ := div_nonneg (Nat.cast_nonneg _) hδ_pos.le
        linarith
      obtain ⟨v, hv⟩ := hstep K hK_pos
      have hδ_le : δ ≤ gap v := hmin v (Finset.mem_univ v)
      have hsmall : (Fintype.card Tsub : ℝ) / (K : ℝ) < δ := by
        have hKpos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
        rw [div_lt_iff₀ hKpos_r]
        have := (div_lt_iff₀ hδ_pos).mp hK
        linarith
      unfold gap at hδ_le; linarith
    obtain ⟨v, hv⟩ := hex_v
    refine ⟨v.1, ?_⟩
    have hout_z : outLoad D z v.1 = 0 := by
      unfold outLoad outN
      rw [Finset.sum_filter]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hxS : S x
      · simp [hnoTS v.1 x v.2 hxS]
      · simp [z, hxS]
    have hbi_nn : 0 ≤ ∑ x ∈ twoStepN D v.1, z x := Finset.sum_nonneg fun x _ => hz_nn x
    have hin_eq : inLoad D u v.1 = ∑ y ∈ inN DT v, u y.1 := by
      have hfilt : inLoad D u v.1 = ∑ y ∈ (inN D v.1).filter (fun y => ¬ S y), u y := by
        unfold inLoad
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : S y <;> simp [u, hy]
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun a _ => a.1)
        (fun a ha => by
          have hda : DT a v := mem_inN.mp ha
          exact Finset.mem_filter.mpr ⟨mem_inN.mpr hda, a.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun y hy => by
          have hy' := Finset.mem_filter.mp hy
          have hdy : D y v.1 := mem_inN.mp hy'.1
          exact ⟨⟨y, hy'.2⟩, mem_inN.mpr hdy, rfl⟩)
        (fun _ _ => rfl)
    have hsec_le : (∑ y ∈ secondInN DT v, u y.1) ≤ ∑ y ∈ twoStepN D v.1, u y := by
      have hinj : (∑ y ∈ secondInN DT v, u y.1) =
          ∑ y ∈ (secondInN DT v).image Subtype.val, u y := by
        rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      rw [hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hu_nn y)
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hne, hnot, c, hac, hcv⟩ := mem_secondInN.mp ha
      exact mem_twoStepN.mpr (Or.inr (mem_secondInN.mpr ⟨fun h => hne (Subtype.ext h), hnot, c.1, hac, hcv⟩))
    rw [hout_z, sub_zero, hin_eq]
    have h1 : 0 ≤ α * (∑ x ∈ twoStepN D v.1, z x) := mul_nonneg hα0 hbi_nn
    have h2 : 0 ≤ (1 - α) * ((∑ y ∈ twoStepN D v.1, u y) - ∑ y ∈ inN DT v, u y.1) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · push Not at hT
    have hu0 : ∀ y, u y = 0 := fun y => by simp [u, hT y]
    have hori : OAI.SeymourSecondNeighborhood.IsOriented D :=
      ⟨fun v hvv => hf2 1 (by omega) (by omega) v ⟨v, hvv, rfl⟩,
       fun {a b} hab hba => hf2 2 (by omega) (by omega) a ⟨b, hab, ⟨a, hba, rfl⟩⟩⟩
    have hstep : ∀ K : ℕ, 0 < K → ∃ v : V,
        outLoad D z v ≤ (∑ x ∈ secondOutN D v, z x) + ((Fintype.card V : ℝ) / (K : ℝ)) := by
      intro K hK
      have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      let kn : V → ℕ := fun a => Nat.floor ((K : ℝ) * z a) + 1
      obtain ⟨v, hv⟩ := weighted_secondNeighborhood_nat D hori kn (fun _ => Nat.succ_pos _)
      refine ⟨v, ?_⟩
      have hv_r : (∑ a ∈ OAI.SeymourSecondNeighborhood.firstNeighbors D v, (kn a : ℝ)) ≤
          ∑ a ∈ OAI.SeymourSecondNeighborhood.secondNeighbors D v, (kn a : ℝ) := by
        exact_mod_cast hv
      have hfn : OAI.SeymourSecondNeighborhood.firstNeighbors D v = outN D v := by
        ext a; simp [OAI.SeymourSecondNeighborhood.mem_firstNeighbors, mem_outN]
      have hsn : OAI.SeymourSecondNeighborhood.secondNeighbors D v = secondOutN D v := by
        ext a; simp [OAI.SeymourSecondNeighborhood.mem_secondNeighbors, mem_secondOutN]
      rw [hfn, hsn] at hv_r
      have hlo : (K : ℝ) * outLoad D z v ≤ ∑ x ∈ outN D v, (kn x : ℝ) := by
        unfold outLoad; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have hlt := Nat.lt_floor_add_one ((K : ℝ) * z x)
        have : (kn x : ℝ) = (Nat.floor ((K : ℝ) * z x) : ℝ) + 1 := by dsimp [kn]; push_cast; ring
        linarith
      have hhi : (∑ x ∈ secondOutN D v, (kn x : ℝ)) ≤ (K : ℝ) * (∑ x ∈ secondOutN D v, z x) + (Fintype.card V : ℝ) := by
        have h1 : (∑ x ∈ secondOutN D v, (kn x : ℝ)) ≤ ∑ x ∈ secondOutN D v, ((K : ℝ) * z x + 1) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hfl := Nat.floor_le (mul_nonneg hKpos.le (hz_nn x))
          have : (kn x : ℝ) = (Nat.floor ((K : ℝ) * z x) : ℝ) + 1 := by dsimp [kn]; push_cast; ring
          linarith
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
        have hcard : ((secondOutN D v).card : ℝ) ≤ (Fintype.card V : ℝ) := by
          exact_mod_cast Finset.card_le_univ (secondOutN D v)
        linarith
      have hcomb : (K : ℝ) * outLoad D z v ≤ (K : ℝ) * (∑ x ∈ secondOutN D v, z x) + (Fintype.card V : ℝ) := by
        linarith
      have hdiv := div_le_div_of_nonneg_right hcomb hKpos.le
      rw [mul_div_cancel_left₀ _ hKpos.ne', add_div, mul_div_cancel_left₀ _ hKpos.ne'] at hdiv
      exact hdiv
    have hex_v : ∃ v : V, outLoad D z v ≤ ∑ x ∈ secondOutN D v, z x := by
      by_contra hall; push Not at hall
      let gap : V → ℝ := fun v => outLoad D z v - ∑ x ∈ secondOutN D v, z x
      have hgap_pos : ∀ v : V, 0 < gap v := fun v => sub_pos.mpr (hall v)
      obtain ⟨vmin, _, hmin⟩ := Finset.exists_min_image Finset.univ gap Finset.univ_nonempty
      set δ := gap vmin
      have hδ_pos : 0 < δ := hgap_pos vmin
      obtain ⟨K, hK⟩ := exists_nat_gt ((Fintype.card V : ℝ) / δ)
      have hK_pos : 0 < K := by
        by_contra h0; have : K = 0 := by omega
        subst this; simp at hK
        have : (0 : ℝ) ≤ (Fintype.card V : ℝ) / δ := div_nonneg (Nat.cast_nonneg _) hδ_pos.le
        linarith
      obtain ⟨v, hv⟩ := hstep K hK_pos
      have hδ_le : δ ≤ gap v := hmin v (Finset.mem_univ v)
      have hsmall : (Fintype.card V : ℝ) / (K : ℝ) < δ := by
        have hKpos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
        rw [div_lt_iff₀ hKpos_r]
        have := (div_lt_iff₀ hδ_pos).mp hK
        linarith
      unfold gap at hδ_le; linarith
    obtain ⟨v, hv⟩ := hex_v
    refine ⟨v, ?_⟩
    have hsub : secondOutN D v ⊆ twoStepN D v := fun x hx => mem_twoStepN.mpr (Or.inl hx)
    have hbi_ge : (∑ x ∈ secondOutN D v, z x) ≤ ∑ x ∈ twoStepN D v, z x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hz_nn x)
    have hu_sum1 : (∑ y ∈ twoStepN D v, u y) = 0 := Finset.sum_eq_zero fun y _ => hu0 y
    have hu_sum2 : inLoad D u v = 0 := by unfold inLoad; exact Finset.sum_eq_zero fun y _ => hu0 y
    rw [hu_sum1, hu_sum2, sub_zero, mul_zero, add_zero]
    exact mul_nonneg hα0 (by linarith)

/-- **Unconditional Sink/Source Closure (All `α ∈ [1/2, 1]`):**
    If `v₀ ∈ S` is a sink of `D` (`outN D v₀ = ∅`) and `I_{v₀} ∩ ¬S` either is empty or contains
    a source `b` of `D[I_{v₀} ∩ ¬S]`, then `v₀` wins the 2-step Bi-Seymour inequality for every
    `α ∈ [1/2, 1]`! (4-line proof; exact at `α = 1/2`!) -/
theorem biSeymour3Free_of_sink_in_S {V : Type*} [Fintype V] [DecidableEq V]
    {α : ℝ} (hα_half : (1 : ℝ) / 2 ≤ α) (hα1 : α ≤ 1)
    {D : V → V → Prop} [DecidableRel D]
    (S : V → Prop) [DecidablePred S] (w : V → ℝ) (τ : ℝ)
    (hw : ∀ v, 0 ≤ w v)
    (hS : ∀ x, S x → inLoad D w x ≤ τ)
    (hT : ∀ y, ¬ S y → τ ≤ inLoad D w y)
    (v₀ : V) (hv₀S : S v₀) (hv₀_sink : ∀ u, ¬ D v₀ u)
    (hsrc : (∃ b : V, D b v₀ ∧ ¬ S b ∧ ∀ c : V, D c v₀ → ¬ S c → ¬ D c b) ∨
            (∀ b : V, D b v₀ → S b)) :
    let z : V → ℝ := fun x => if S x then w x else 0
    let u : V → ℝ := fun x => if S x then 0 else w x
    0 ≤ α * ((∑ x ∈ twoStepN D v₀, z x) - outLoad D z v₀) +
        (1 - α) * ((∑ y ∈ twoStepN D v₀, u y) - inLoad D u v₀) := by
  dsimp only
  set z : V → ℝ := fun x => if S x then w x else 0
  set u : V → ℝ := fun x => if S x then 0 else w x
  have hz_nn : ∀ v, 0 ≤ z v := fun v => by dsimp only [z]; split_ifs; exact hw v; exact le_rfl
  have hu_nn : ∀ v, 0 ≤ u v := fun v => by dsimp only [u]; split_ifs; exact le_rfl; exact hw v
  have hout0 : outLoad D z v₀ = 0 := by
    unfold outLoad outN; rw [Finset.sum_filter]
    exact Finset.sum_eq_zero fun x _ => by simp [hv₀_sink x]
  rw [hout0, sub_zero]
  rcases hsrc with ⟨b, hbv₀, hbT, hb_src⟩ | hallS
  · have hsub_secIn : inN D b \ inN D v₀ ⊆ secondInN D v₀ := by
      intro x hx
      obtain ⟨hxb, hnot⟩ := Finset.mem_sdiff.mp hx
      have hxb' : D x b := mem_inN.mp hxb
      have hnot' : ¬ D x v₀ := fun h => hnot (mem_inN.mpr h)
      refine mem_secondInN.mpr ⟨?_, hnot', b, hxb', hbv₀⟩
      intro hxeq; subst hxeq; exact hv₀_sink b hxb'
    have hsub_diff : (inN D v₀).filter (fun y => ¬ S y) ⊆ inN D v₀ \ inN D b := by
      intro y hy
      obtain ⟨hyv₀, hyT⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_sdiff.mpr ⟨hyv₀, fun hyb => hb_src y (mem_inN.mp hyv₀) hyT (mem_inN.mp hyb)⟩
    have hmono : inLoad D w v₀ ≤ inLoad D w b := le_trans (hS v₀ hv₀S) (hT b hbT)
    have hdiff_le : (∑ y ∈ inN D v₀ \ inN D b, w y) ≤ ∑ x ∈ inN D b \ inN D v₀, w x := by
      have h1 : inLoad D w v₀ = (∑ y ∈ inN D v₀ \ inN D b, w y) + ∑ y ∈ inN D v₀ ∩ inN D b, w y := by
        unfold inLoad
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
      have h2 : inLoad D w b = (∑ x ∈ inN D b \ inN D v₀, w x) + ∑ x ∈ inN D b ∩ inN D v₀, w x := by
        unfold inLoad
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
      rw [Finset.inter_comm] at h2
      linarith
    have hin_u_le : inLoad D u v₀ ≤ ∑ y ∈ inN D v₀ \ inN D b, w y := by
      have hfilt : inLoad D u v₀ = ∑ y ∈ (inN D v₀).filter (fun y => ¬ S y), w y := by
        unfold inLoad; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : S y <;> simp [u, hy]
      rw [hfilt]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_diff (fun y _ _ => hw y)
    have hsec_w_ge : (∑ x ∈ inN D b \ inN D v₀, w x) ≤ ∑ x ∈ secondInN D v₀, w x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_secIn (fun x _ _ => hw x)
    have hsec_split : (∑ x ∈ secondInN D v₀, w x) =
        (∑ x ∈ secondInN D v₀, z x) + ∑ x ∈ secondInN D v₀, u x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by dsimp only [z, u]; split_ifs <;> ring
    have hsec_sub : secondInN D v₀ ⊆ twoStepN D v₀ := fun x hx => mem_twoStepN.mpr (Or.inr hx)
    have hbi_z_ge : (∑ x ∈ secondInN D v₀, z x) ≤ ∑ x ∈ twoStepN D v₀, z x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsec_sub (fun x _ _ => hz_nn x)
    have hbi_u_ge : (∑ y ∈ secondInN D v₀, u y) ≤ ∑ y ∈ twoStepN D v₀, u y :=
      Finset.sum_le_sum_of_subset_of_nonneg hsec_sub (fun y _ _ => hu_nn y)
    have hbi_nn : 0 ≤ ∑ x ∈ twoStepN D v₀, z x := Finset.sum_nonneg fun x _ => hz_nn x
    have h1a_le : 1 - α ≤ α := by linarith
    have h1a_nn : 0 ≤ 1 - α := by linarith
    nlinarith
  · have hinu0 : inLoad D u v₀ = 0 := by
      unfold inLoad inN; rw [Finset.sum_filter]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : D b v₀
      · simp [hb, u, hallS b hb]
      · simp [hb]
    rw [hinu0, sub_zero]
    exact add_nonneg (mul_nonneg (by linarith) (Finset.sum_nonneg fun x _ => hz_nn x))
      (mul_nonneg (by linarith) (Finset.sum_nonneg fun y _ => hu_nn y))

/-- **EXACT LIFT `BiSeymour3FreeUnweighted α` (ALL 3-FREE DIGRAPHS) ⇒ `MonotoneBiSeymour 3 α` (ALL 3-FREE DIGRAPHS):** -/
theorem monotoneBiSeymour_of_biSeymour3FreeUnweighted
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hU : ∀ m : ℕ, 1 ≤ m →
      ∀ (G : Fin m → Fin m → Prop) [DecidableRel G], IsQFree G 3 → BiSeymour3FreeUnweighted α G)
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D] (hf3 : IsQFree D 3) :
    MonotoneBiSeymour 3 α D := by
  classical
  intro S _ w τ hw hS hT
  set z : V → ℝ := fun x => if S x then w x else 0
  set u : V → ℝ := fun x => if S x then 0 else w x
  have hz_nn : ∀ v, 0 ≤ z v := fun v => by dsimp only [z]; split_ifs; exact hw v; exact le_rfl
  have hu_nn : ∀ v, 0 ≤ u v := fun v => by dsimp only [u]; split_ifs; exact le_rfl; exact hw v
  by_cases hsupp : ∃ v : V, 0 < w v
  · let V₀ := {v : V // 0 < w v}
    have hV₀ne : Nonempty V₀ := by obtain ⟨v, hv⟩ := hsupp; exact ⟨⟨v, hv⟩⟩
    let D₀ : V₀ → V₀ → Prop := fun a b => D a.1 b.1
    have hD₀3 : IsQFree D₀ 3 := by
      have hwalk : ∀ {l : ℕ} {a b : V₀}, hasWalk D₀ l a b → hasWalk D l a.1 b.1 := by
        intro l; induction l with
        | zero => intro a b h; rw [hasWalk] at h ⊢; subst h; rfl
        | succ m ih => intro a b ⟨c, hac, hcb⟩; exact ⟨c.1, hac, ih hcb⟩
      intro r hr1 hr2 a hcyc; exact hf3 r hr1 hr2 a.1 (hwalk hcyc)
    have hD₀2 : IsQFree D₀ 2 := fun k hk1 hk2 => hD₀3 k hk1 (by omega)
    let S₀ : V₀ → Prop := fun a => S a.1
    let w₀ : V₀ → ℝ := fun a => w a.1
    have hw₀_pos : ∀ a : V₀, 0 < w₀ a := fun a => a.2
    have hw₀_nn : ∀ a : V₀, 0 ≤ w₀ a := fun a => (hw₀_pos a).le
    have hin_eq_V₀ : ∀ a : V₀, inLoad D₀ w₀ a = inLoad D w a.1 := by
      intro a
      have hfilt : inLoad D w a.1 = ∑ x ∈ (inN D a.1).filter (fun x => 0 < w x), w x := by
        unfold inLoad; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : 0 < w x
        · simp [hx]
        · have hx0 : w x = 0 := le_antisymm (le_of_not_gt hx) (hw x)
          simp [hx0]
      rw [hfilt]
      unfold inLoad
      refine Finset.sum_bij (fun b _ => b.1)
        (fun b hb => by
          have hdb : D₀ b a := mem_inN.mp hb
          exact Finset.mem_filter.mpr ⟨mem_inN.mpr hdb, b.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => by
          have hx' := Finset.mem_filter.mp hx
          have hdx : D x a.1 := mem_inN.mp hx'.1
          exact ⟨⟨x, hx'.2⟩, mem_inN.mpr hdx, rfl⟩)
        (fun _ _ => rfl)
    have hex_a : ∃ a : V₀,
        let z₀ : V₀ → ℝ := fun x => if S₀ x then w₀ x else 0
        let u₀ : V₀ → ℝ := fun x => if S₀ x then 0 else w₀ x
        0 ≤ α * ((∑ x ∈ twoStepN D₀ a, z₀ x) - outLoad D₀ z₀ a) +
            (1 - α) * ((∑ y ∈ twoStepN D₀ a, u₀ y) - inLoad D₀ u₀ a) := by
      by_cases hS₀ne : ∃ a : V₀, S₀ a
      · by_cases hT₀ne : ∃ b : V₀, ¬ S₀ b
        · let S₀fin : Finset V₀ := Finset.univ.filter S₀
          have hS₀fin : S₀fin.Nonempty := by
            obtain ⟨a, ha⟩ := hS₀ne; exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
          obtain ⟨amin, _, hamin_le⟩ := Finset.exists_min_image S₀fin w₀ hS₀fin
          set δ := w₀ amin
          have hδ_pos : 0 < δ := hw₀_pos amin
          have hgap : ∀ a b : V₀, S₀ a → ¬ S₀ b → inLoad D₀ w₀ a + δ ≤ inLoad D₀ w₀ b := by
            intro a b ha hb
            have hda : δ ≤ w₀ a := hamin_le a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
            have h1 := hS a.1 ha
            have h2 := hT b.1 hb
            rw [hin_eq_V₀ a, hin_eq_V₀ b]
            dsimp only [w₀] at hda
            linarith
          let z₀ : V₀ → ℝ := fun x => if S₀ x then w₀ x else 0
          let u₀ : V₀ → ℝ := fun x => if S₀ x then 0 else w₀ x
          have hstep : ∀ K : ℕ, ((Fintype.card V₀ : ℝ) / δ) < (K : ℝ) →
              ∃ a : V₀,
                -((Fintype.card V₀ : ℝ) / (K : ℝ)) ≤
                  α * ((∑ x ∈ twoStepN D₀ a, z₀ x) - outLoad D₀ z₀ a) +
                  (1 - α) * ((∑ y ∈ twoStepN D₀ a, u₀ y) - inLoad D₀ u₀ a) := by
            intro K hK
            have hKpos : (0 : ℝ) < (K : ℝ) := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hδ_pos.le) hK
            let k : V₀ → ℕ := fun x => Nat.floor ((K : ℝ) * w₀ x) + 1
            have hk_pos : ∀ x : V₀, 0 < k x := fun _ => Nat.succ_pos _
            have hk_le : ∀ x : V₀, (k x : ℝ) ≤ (K : ℝ) * w₀ x + 1 := fun x => by
              have hfl := Nat.floor_le (mul_nonneg hKpos.le (hw₀_nn x))
              have : (k x : ℝ) = (Nat.floor ((K : ℝ) * w₀ x) : ℝ) + 1 := by dsimp [k]; push_cast; ring
              linarith
            have hk_gt : ∀ x : V₀, (K : ℝ) * w₀ x < (k x : ℝ) := fun x => by
              have hlt := Nat.lt_floor_add_one ((K : ℝ) * w₀ x)
              have : (k x : ℝ) = (Nat.floor ((K : ℝ) * w₀ x) : ℝ) + 1 := by dsimp [k]; push_cast; ring
              linarith
            have hk_mono : ∀ a b : V₀, S₀ a → ¬ S₀ b →
                (∑ x ∈ inN D₀ a, k x) ≤ ∑ x ∈ inN D₀ b, k x := by
              intro a b ha hb
              have hreal : ((∑ x ∈ inN D₀ a, k x : ℕ) : ℝ) ≤ ((∑ x ∈ inN D₀ b, k x : ℕ) : ℝ) := by
                push_cast
                have h1 : (∑ x ∈ inN D₀ a, (k x : ℝ)) ≤ (K : ℝ) * inLoad D₀ w₀ a + (Fintype.card V₀ : ℝ) := by
                  have hle1 : (∑ x ∈ inN D₀ a, (k x : ℝ)) ≤ ∑ x ∈ inN D₀ a, ((K : ℝ) * w₀ x + 1) :=
                    Finset.sum_le_sum fun x _ => hk_le x
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at hle1
                  have hcard : ((inN D₀ a).card : ℝ) ≤ (Fintype.card V₀ : ℝ) := by
                    exact_mod_cast Finset.card_le_univ (inN D₀ a)
                  unfold inLoad; linarith
                have h2 : (K : ℝ) * inLoad D₀ w₀ b ≤ ∑ x ∈ inN D₀ b, (k x : ℝ) := by
                  unfold inLoad; rw [Finset.mul_sum]
                  exact Finset.sum_le_sum fun x _ => (hk_gt x).le
                have hKd : (Fintype.card V₀ : ℝ) < (K : ℝ) * δ := by
                  have := (div_lt_iff₀ hδ_pos).mp hK; linarith
                have hg := mul_le_mul_of_nonneg_left (hgap a b ha hb) hKpos.le
                linarith
              exact_mod_cast hreal
            obtain ⟨amax, hamax_mem, hamax⟩ := Finset.exists_max_image S₀fin (fun a => ∑ x ∈ inN D₀ a, k x) hS₀fin
            set τn := ∑ x ∈ inN D₀ amax, k x
            have hSn : ∀ a : V₀, S₀ a → (∑ x ∈ inN D₀ a, k x) ≤ τn := fun a ha =>
              hamax a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
            have hTn : ∀ b : V₀, ¬ S₀ b → τn ≤ ∑ x ∈ inN D₀ b, k x := fun b hb =>
              hk_mono amax b (Finset.mem_filter.mp hamax_mem).2 hb
            obtain ⟨a, ha⟩ := @biSeymour3Free_nat_of_unweighted α hU V₀ _ _ hV₀ne D₀ _ hD₀3 S₀ _ k hk_pos τn hSn hTn
            refine ⟨a, ?_⟩
            have hS_hi : (∑ x ∈ (twoStepN D₀ a).filter S₀, (k x : ℝ)) ≤
                (K : ℝ) * (∑ x ∈ twoStepN D₀ a, z₀ x) + (Fintype.card V₀ : ℝ) := by
              have h1 : (∑ x ∈ (twoStepN D₀ a).filter S₀, (k x : ℝ)) ≤
                  ∑ x ∈ (twoStepN D₀ a).filter S₀, ((K : ℝ) * w₀ x + 1) :=
                Finset.sum_le_sum fun x _ => hk_le x
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
              have h2 : (∑ x ∈ (twoStepN D₀ a).filter S₀, w₀ x) = ∑ x ∈ twoStepN D₀ a, z₀ x := by
                rw [Finset.sum_filter]
              have hc : (((twoStepN D₀ a).filter S₀).card : ℝ) ≤ (Fintype.card V₀ : ℝ) := by
                exact_mod_cast Finset.card_le_univ _
              rw [h2] at h1; linarith
            have hS_lo : (K : ℝ) * outLoad D₀ z₀ a ≤ ∑ x ∈ (outN D₀ a).filter S₀, (k x : ℝ) := by
              have h2 : outLoad D₀ z₀ a = ∑ x ∈ (outN D₀ a).filter S₀, w₀ x := by
                unfold outLoad; rw [Finset.sum_filter]
              rw [h2, Finset.mul_sum]
              exact Finset.sum_le_sum fun x _ => (hk_gt x).le
            have hT_hi : (∑ y ∈ (twoStepN D₀ a).filter (fun x => ¬ S₀ x), (k y : ℝ)) ≤
                (K : ℝ) * (∑ y ∈ twoStepN D₀ a, u₀ y) + (Fintype.card V₀ : ℝ) := by
              have h1 : (∑ y ∈ (twoStepN D₀ a).filter (fun x => ¬ S₀ x), (k y : ℝ)) ≤
                  ∑ y ∈ (twoStepN D₀ a).filter (fun x => ¬ S₀ x), ((K : ℝ) * w₀ y + 1) :=
                Finset.sum_le_sum fun y _ => hk_le y
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
              have h2 : (∑ y ∈ (twoStepN D₀ a).filter (fun x => ¬ S₀ x), w₀ y) = ∑ y ∈ twoStepN D₀ a, u₀ y := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun y _ => by dsimp only [u₀]; by_cases hy : S₀ y <;> simp [hy]
              have hc : (((twoStepN D₀ a).filter (fun x => ¬ S₀ x)).card : ℝ) ≤ (Fintype.card V₀ : ℝ) := by
                exact_mod_cast Finset.card_le_univ _
              rw [h2] at h1; linarith
            have hT_lo : (K : ℝ) * inLoad D₀ u₀ a ≤ ∑ y ∈ (inN D₀ a).filter (fun x => ¬ S₀ x), (k y : ℝ) := by
              have h2 : inLoad D₀ u₀ a = ∑ y ∈ (inN D₀ a).filter (fun x => ¬ S₀ x), w₀ y := by
                unfold inLoad; rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun y _ => by dsimp only [u₀]; by_cases hy : S₀ y <;> simp [hy]
              rw [h2, Finset.mul_sum]
              exact Finset.sum_le_sum fun y _ => (hk_gt y).le
            have h1a_nn : 0 ≤ 1 - α := by linarith
            have hcomb : 0 ≤ (K : ℝ) * (α * ((∑ x ∈ twoStepN D₀ a, z₀ x) - outLoad D₀ z₀ a) +
                (1 - α) * ((∑ y ∈ twoStepN D₀ a, u₀ y) - inLoad D₀ u₀ a)) + (Fintype.card V₀ : ℝ) := by
              have hA := mul_le_mul_of_nonneg_left (show (∑ x ∈ (twoStepN D₀ a).filter S₀, (k x : ℝ)) -
                  (∑ x ∈ (outN D₀ a).filter S₀, (k x : ℝ)) ≤
                  (K : ℝ) * ((∑ x ∈ twoStepN D₀ a, z₀ x) - outLoad D₀ z₀ a) + (Fintype.card V₀ : ℝ) by linarith) hα0
              have hB := mul_le_mul_of_nonneg_left (show (∑ y ∈ (twoStepN D₀ a).filter (fun x => ¬ S₀ x), (k y : ℝ)) -
                  (∑ y ∈ (inN D₀ a).filter (fun x => ¬ S₀ x), (k y : ℝ)) ≤
                  (K : ℝ) * ((∑ y ∈ twoStepN D₀ a, u₀ y) - inLoad D₀ u₀ a) + (Fintype.card V₀ : ℝ) by linarith) h1a_nn
              linarith
            have hdiv := div_le_div_of_nonneg_right hcomb hKpos.le
            rw [zero_div, add_div, mul_div_cancel_left₀ _ hKpos.ne'] at hdiv
            linarith
          by_contra hall; push Not at hall
          let val : V₀ → ℝ := fun a =>
            -(α * ((∑ x ∈ twoStepN D₀ a, z₀ x) - outLoad D₀ z₀ a) +
              (1 - α) * ((∑ y ∈ twoStepN D₀ a, u₀ y) - inLoad D₀ u₀ a))
          have hval_pos : ∀ a : V₀, 0 < val a := fun a => by
            have ha := hall a; dsimp only at ha
            exact neg_pos.mpr (not_le.mp ha)
          have hV₀univ : (Finset.univ : Finset V₀).Nonempty := by
            obtain ⟨a⟩ := hV₀ne; exact ⟨a, Finset.mem_univ a⟩
          obtain ⟨amin', _, hmin'⟩ := Finset.exists_min_image Finset.univ val hV₀univ
          set ε := val amin'
          have hε_pos : 0 < ε := hval_pos amin'
          obtain ⟨K, hK⟩ := exists_nat_gt (max ((Fintype.card V₀ : ℝ) / δ) ((Fintype.card V₀ : ℝ) / ε))
          have hK1 : (Fintype.card V₀ : ℝ) / δ < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
          have hK2 : (Fintype.card V₀ : ℝ) / ε < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
          have hKpos : (0 : ℝ) < (K : ℝ) := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hε_pos.le) hK2
          obtain ⟨a, ha⟩ := hstep K hK1
          have hε_le : ε ≤ val a := hmin' a (Finset.mem_univ a)
          have hsmall : (Fintype.card V₀ : ℝ) / (K : ℝ) < ε := by
            rw [div_lt_iff₀ hKpos]
            have := (div_lt_iff₀ hε_pos).mp hK2
            linarith
          unfold val at hε_le; linarith
        · push Not at hT₀ne
          exact @biSeymour3Free_of_no_T_to_S V₀ _ _ hV₀ne α hα0 hα1 D₀ _ hD₀2 S₀ _
            (fun y _ hy => absurd (hT₀ne y) hy) w₀ hw₀_nn
      · push Not at hS₀ne
        exact @biSeymour3Free_of_no_T_to_S V₀ _ _ hV₀ne α hα0 hα1 D₀ _ hD₀2 S₀ _
          (fun _ x _ hx => absurd hx (hS₀ne x)) w₀ hw₀_nn
    obtain ⟨a, ha⟩ := hex_a
    dsimp only at ha
    refine ⟨a.1, ?_⟩
    have hbi_z_le : (∑ x ∈ twoStepN D₀ a, (if S₀ x then w₀ x else 0)) ≤ nonEdgeLoad D z a.1 := by
      have himg : (∑ x ∈ twoStepN D₀ a, (if S₀ x then w₀ x else 0)) =
          ∑ x ∈ (twoStepN D₀ a).image Subtype.val, z x := by
        rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      have hrhs : nonEdgeLoad D z a.1 =
          ∑ x ∈ Finset.univ.filter (fun x : V => a.1 ≠ x ∧ ¬ D a.1 x ∧ ¬ D x a.1), z x := by
        unfold nonEdgeLoad; rw [Finset.sum_filter]
      rw [himg, hrhs]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hz_nn x)
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      have hne := twoStepN_subset_nonEdge hD₀3 hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b.1, fun h => hne.1 (Subtype.ext h), hne.2.1, hne.2.2⟩
    have hbi_u_le : (∑ y ∈ twoStepN D₀ a, (if S₀ y then 0 else w₀ y)) ≤ nonEdgeLoad D u a.1 := by
      have himg : (∑ y ∈ twoStepN D₀ a, (if S₀ y then 0 else w₀ y)) =
          ∑ y ∈ (twoStepN D₀ a).image Subtype.val, u y := by
        rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      have hrhs : nonEdgeLoad D u a.1 =
          ∑ y ∈ Finset.univ.filter (fun y : V => a.1 ≠ y ∧ ¬ D a.1 y ∧ ¬ D y a.1), u y := by
        unfold nonEdgeLoad; rw [Finset.sum_filter]
      rw [himg, hrhs]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hu_nn y)
      intro y hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      have hne := twoStepN_subset_nonEdge hD₀3 hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b.1, fun h => hne.1 (Subtype.ext h), hne.2.1, hne.2.2⟩
    have hout_eq : outLoad D z a.1 = outLoad D₀ (fun x => if S₀ x then w₀ x else 0) a := by
      have hfilt : outLoad D z a.1 = ∑ x ∈ (outN D a.1).filter (fun x => 0 < w x), z x := by
        unfold outLoad; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : 0 < w x
        · simp [hx]
        · have hx0 : w x = 0 := le_antisymm (le_of_not_gt hx) (hw x)
          simp [z, hx0]
      rw [hfilt]; unfold outLoad; symm
      refine Finset.sum_bij (fun b _ => b.1)
        (fun b hb => by
          have hdb : D₀ a b := mem_outN.mp hb
          exact Finset.mem_filter.mpr ⟨mem_outN.mpr hdb, b.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => by
          have hx' := Finset.mem_filter.mp hx
          have hdx : D a.1 x := mem_outN.mp hx'.1
          exact ⟨⟨x, hx'.2⟩, mem_outN.mpr hdx, rfl⟩)
        (fun _ _ => rfl)
    have hin_eq : inLoad D u a.1 = inLoad D₀ (fun x => if S₀ x then 0 else w₀ x) a := by
      have hfilt : inLoad D u a.1 = ∑ x ∈ (inN D a.1).filter (fun x => 0 < w x), u x := by
        unfold inLoad; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : 0 < w x
        · simp [hx]
        · have hx0 : w x = 0 := le_antisymm (le_of_not_gt hx) (hw x)
          simp [u, hx0]
      rw [hfilt]; unfold inLoad; symm
      refine Finset.sum_bij (fun b _ => b.1)
        (fun b hb => by
          have hdb : D₀ b a := mem_inN.mp hb
          exact Finset.mem_filter.mpr ⟨mem_inN.mpr hdb, b.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => by
          have hx' := Finset.mem_filter.mp hx
          have hdx : D x a.1 := mem_inN.mp hx'.1
          exact ⟨⟨x, hx'.2⟩, mem_inN.mpr hdx, rfl⟩)
        (fun _ _ => rfl)
    have hq3 : ((3 : ℕ) : ℝ) - 2 = 1 := by norm_num
    rw [hq3, one_mul, one_mul, hout_eq, hin_eq]
    have h1a_nn : 0 ≤ 1 - α := by linarith
    nlinarith
  · push Not at hsupp
    have hw0 : ∀ v, w v = 0 := fun v => le_antisymm (hsupp v) (hw v)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨v₀, ?_⟩
    have hz0 : ∀ x, z x = 0 := fun x => by dsimp only [z]; rw [hw0 x]; simp
    have hu0 : ∀ x, u x = 0 := fun x => by dsimp only [u]; rw [hw0 x]; simp
    have h1 : nonEdgeLoad D z v₀ = 0 := by
      unfold nonEdgeLoad; exact Finset.sum_eq_zero fun x _ => by simp [hz0 x]
    have h2 : outLoad D z v₀ = 0 := by
      unfold outLoad; exact Finset.sum_eq_zero fun x _ => hz0 x
    have h3 : nonEdgeLoad D u v₀ = 0 := by
      unfold nonEdgeLoad; exact Finset.sum_eq_zero fun x _ => by simp [hu0 x]
    have h4 : inLoad D u v₀ = 0 := by
      unfold inLoad; exact Finset.sum_eq_zero fun x _ => hu0 x
    rw [h1, h2, h3, h4]; norm_num

/-- **SINGLE-LEAF UNWEIGHTED 2-STEP COMBINATORIAL CLOSURE OF FULL LITERAL `CH(3)`:**
    Proving the purely unweighted (`w ≡ 1`, integer `τ`) 2-step inequality `BiSeymour3FreeUnweighted (2/3)`
    on all finite nonempty **3-free** digraphs proves **FULL LITERAL `CaccettaHaggkvistFixedQ 3`**! -/
theorem literal_CH3_of_biSeymour3FreeUnweighted
    (hU : ∀ m : ℕ, 1 ≤ m →
      ∀ (G : Fin m → Fin m → Prop) [DecidableRel G], IsQFree G 3 →
        BiSeymour3FreeUnweighted ((2 : ℝ) / 3) G) :
    CaccettaHaggkvistFixedQ 3 := by
  refine literal_CH_fixedQ_of_quadHinge (by omega) fun m hm D _ hf3 => ?_
  have hf2 : IsQFree D 2 := fun k hk1 hk2 => hf3 k hk1 (by omega)
  refine quadHinge_of_levelBiSeymour (by omega) m (Fintype.card_fin m) hf2 fun S hSne => ?_
  obtain ⟨v₀, hv₀⟩ := hSne
  have hSne' : Nonempty {v : Fin m // v ∈ S} := ⟨⟨v₀, hv₀⟩⟩
  let DS : {v : Fin m // v ∈ S} → {v : Fin m // v ∈ S} → Prop := fun a b => D a.1 b.1
  have hDS3 : IsQFree DS 3 := by
    have hwalk : ∀ {l : ℕ} {a b : {v : Fin m // v ∈ S}}, hasWalk DS l a b → hasWalk D l a.1 b.1 := by
      intro l; induction l with
      | zero => intro a b h; rw [hasWalk] at h ⊢; subst h; rfl
      | succ k ih => intro a b ⟨c, hac, hcb⟩; exact ⟨c.1, hac, ih hcb⟩
    intro r hr1 hr2 a hcyc; exact hf3 r hr1 hr2 a.1 (hwalk hcyc)
  have hDS2 : IsQFree DS 2 := fun k hk1 hk2 => hDS3 k hk1 (by omega)
  apply levelBiSeymour_of_strict (by omega)
  apply levelBiSeymourStrict_of_alpha (by omega)
  have halpha : (((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) = (2 : ℝ) / 3 := by norm_num
  rw [halpha]
  refine levelBiSeymourAlpha_of_monotoneBiSeymour hDS2 ?_
  have hBne : Nonempty ({v : Fin m // v ∈ S} × Bool) := by
    obtain ⟨a⟩ := hSne'; exact ⟨(a, false)⟩
  exact @monotoneBiSeymour_of_biSeymour3FreeUnweighted ((2 : ℝ) / 3) (by norm_num) (by norm_num) hU
    ({v : Fin m // v ∈ S} × Bool) _ _ hBne (blowup2Rel DS) _ (isQFree_blowup2Rel hDS3)

/-! ### Part 4: Exact All-`q` Collapse Identity for `LevelBiSeymourStrict` -/

/-- **EXACT ALL-`q` `LevelBiSeymourStrict` COLLAPSE IDENTITY (Eliminating `u = w - z`):**
    On any 2-free digraph `D`, for every `q : ℕ`, `w : V → ℝ`, `τ : ℝ`, and `v : V`,
    letting `z = qhCut D w τ`, `u = qhComp D w τ`, and `Z = ∑ x, z x`:
    `(q - 1) * (nonEdgeLoad D z v - (q - 2) * outLoad D z v) +
       (nonEdgeLoad D u v - (q - 2) * inLoad D u v) =
     (nonEdgeLoad D w v - (q - 2) * inLoad D w v) +
       (q - 2) * (Z - z v - q * outLoad D z v)`. -/
theorem levelBiSeymourStrict_collapse {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2)
    (q : ℕ) (w : V → ℝ) (τ : ℝ) (v : V) :
    let z := qhCut D w τ
    let u := qhComp D w τ
    ((q : ℝ) - 1) * (nonEdgeLoad D z v - ((q : ℝ) - 2) * outLoad D z v) +
      (nonEdgeLoad D u v - ((q : ℝ) - 2) * inLoad D u v) =
    (nonEdgeLoad D w v - ((q : ℝ) - 2) * inLoad D w v) +
      ((q : ℝ) - 2) * ((∑ x : V, z x) - z v - (q : ℝ) * outLoad D z v) := by
  dsimp only
  set z := qhCut D w τ
  set u := qhComp D w τ
  have hirr : ¬ D v v := fun h => hf2 1 (by omega) (by omega) v ⟨v, h, rfl⟩
  have hasym : ∀ x, D v x → ¬ D x v := fun x h1 h2 =>
    hf2 2 (by omega) (by omega) v ⟨x, h1, ⟨v, h2, rfl⟩⟩
  have hwu : ∀ x, z x + u x = w x := qhCut_add_qhComp D w τ
  have hz_part : (∑ x : V, z x) = z v + outLoad D z v + inLoad D z v + nonEdgeLoad D z v := by
    unfold outLoad outN inLoad inN nonEdgeLoad
    rw [Finset.sum_filter, Finset.sum_filter]
    have hsplit : (∑ x : V, z x) =
        ∑ x : V, ((if x = v then z x else 0) + (if D v x then z x else 0) +
          (if D x v then z x else 0) + (if v ≠ x ∧ ¬ D v x ∧ ¬ D x v then z x else 0)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxv : x = v
      · subst hxv; simp [hirr]
      · have hvx : v ≠ x := Ne.symm hxv
        by_cases h1 : D v x
        · simp [hxv, hvx, h1, hasym x h1]
        · by_cases h2 : D x v
          · simp [hxv, hvx, h1, h2]
          · simp [hxv, hvx, h1, h2]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp
  have hne_add : nonEdgeLoad D z v + nonEdgeLoad D u v = nonEdgeLoad D w v := by
    unfold nonEdgeLoad
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> linarith [hwu x]
  have hin_add : inLoad D z v + inLoad D u v = inLoad D w v := by
    unfold inLoad
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => hwu x
  nlinarith

/-! ### Part 5: All-`q` `OAI`-Style Arc-Deletion + Subset-Deficit for `(q - 2)`-Fold Seymour -/

/-- Vertices reachable from `v` via a directed walk of length `1 ≤ l ≤ k`. -/
def reachLe {V : Type*} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (k : ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun x => ∃ l : ℕ, 1 ≤ l ∧ l ≤ k ∧ hasWalk r l v x

/-- Vertices reachable from a subset `T` via a directed walk of length `1 ≤ l ≤ k`. -/
def reachLeSet {V : Type*} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (k : ℕ) (T : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun x => ∃ t ∈ T, ∃ l : ℕ, 1 ≤ l ∧ l ≤ k ∧ hasWalk r l t x

/-- Out-image `N₁⁺(S)` of a subset `S` under relation `r`. -/
def outImage {V : Type*} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun x => ∃ s ∈ S, r s x

/-- `(q - 2)`-fold Seymour counterexample: every vertex has `|R_{≤q-1}(v)| < (q - 1) * |N₁⁺(v)|`. -/
def QFoldCounterexample {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (r : V → V → Prop) : Prop :=
  ∀ v : V, (reachLe r (q - 1) v).card < (q - 1) * (outImage r {v}).card

/-- Number of arcs of a binary relation `r` on a finite vertex set `V`. -/
def arcCard {V : Type*} [Fintype V] (r : V → V → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : V × V => r p.1 p.2).card

/-- Arc-minimality among `q`-free counterexamples to `(q - 2)`-fold Seymour. -/
def QFoldArcMinimal {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (r : V → V → Prop) : Prop :=
  ∀ s : V → V → Prop, IsQFree s q → QFoldCounterexample q s →
    arcCard r ≤ arcCard s

/-- Generalized augmentation lemma with integer slope `c`. -/
lemma strict_deficit_of_augmentation_slope {V : Type*} [DecidableEq V]
    (E : Finset V) (hE : E.Nonempty) (c : ℕ)
    (g : Finset V → ℕ) (hempty : g ∅ = 0)
    (step : ∀ T : Finset V, T ⊆ E → T ≠ E →
      ∃ Q : Finset V, Q.Nonempty ∧ Q ⊆ E \ T ∧ g (T ∪ Q) < g T + c * Q.card) :
    g E < c * E.card := by
  classical
  let feasible := E.powerset.filter fun T => T = ∅ ∨ g T < c * T.card
  have hfeasible : feasible.Nonempty := ⟨∅, by simp [feasible]⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image feasible Finset.card hfeasible
  have hTE : T ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hinv : T = ∅ ∨ g T < c * T.card := (Finset.mem_filter.mp hT).2
  have hgle : g T ≤ c * T.card := by
    rcases hinv with ht | ht
    · subst T; simp [hempty]
    · exact Nat.le_of_lt ht
  have heq : T = E := by
    by_contra hne
    obtain ⟨Q, hQne, hQsub, hstep⟩ := step T hTE hne
    have hdisj : Disjoint T Q := Finset.disjoint_left.mpr fun v hvT hvQ =>
      (Finset.mem_sdiff.mp (hQsub hvQ)).2 hvT
    have hcard : (T ∪ Q).card = T.card + Q.card := Finset.card_union_of_disjoint hdisj
    have hunion : T ∪ Q ⊆ E := fun v hv => by
      rcases Finset.mem_union.mp hv with hv | hv
      · exact hTE hv
      · exact (Finset.mem_sdiff.mp (hQsub hv)).1
    have hstrict : g (T ∪ Q) < c * (T ∪ Q).card := by
      rw [hcard, Nat.mul_add]; omega
    have hnew : T ∪ Q ∈ feasible := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hunion, Or.inr hstrict⟩
    have hmax' := hmax (T ∪ Q) hnew
    have hpos : 0 < Q.card := Finset.card_pos.mpr hQne
    omega
  rcases hinv with h0 | hstrict
  · exact (hE.ne_empty (heq.symm.trans h0)).elim
  · simpa only [heq] using hstrict

/-- **ALL-`q` `OAI`-STYLE SUBSET-DEFICIT THEOREM FOR `(q - 2)`-FOLD SEYMOUR (`q ≥ 3`):**
    In ANY arc-minimal `q`-free counterexample `r` to `|R_{≤q-1}(v)| ≥ (q - 1) |N₁⁺(v)|`,
    every subset `S` with nonempty out-boundary `E = N₁⁺(S) \ S` satisfies
    `|R_{≤q-1}(S) \ N₁⁺(S)| < (q - 2) * |N₁⁺(S) \ S|`! -/
theorem allQ_subsetDeficit_of_arcMinimal {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) {r : V → V → Prop}
    (hfq : IsQFree r q)
    (hcounter : QFoldCounterexample q r)
    (hmin : QFoldArcMinimal q r)
    (S : Finset V) (hE : (outImage r S \ S).Nonempty) :
    (reachLeSet r (q - 1) S \ outImage r S).card < (q - 2) * (outImage r S \ S).card := by
  classical
  let E := outImage r S \ S
  let I := outImage r S ∩ S
  let pot : Finset V → ℕ := fun T => ((T ∪ reachLeSet r (q - 2) T) \ I).card
  have hpot_empty : pot ∅ = 0 := by
    have h0 : reachLeSet r (q - 2) ∅ = ∅ := by ext x; simp [reachLeSet]
    simp [pot, h0]
  have hstep : ∀ T : Finset V, T ⊆ E → T ≠ E →
      ∃ Q : Finset V, Q.Nonempty ∧ Q ⊆ E \ T ∧ pot (T ∪ Q) < pot T + (q - 1) * Q.card := by
    intro T hTE hTne
    let s : V → V → Prop := fun a b => r a b ∧ ¬ (a ∈ S ∧ b ∈ E \ T)
    have hs_walk : ∀ {l : ℕ} {a b : V}, hasWalk s l a b → hasWalk r l a b := by
      intro l; induction l with
      | zero => intro _ _ h; exact h
      | succ m ih => intro a b ⟨c, hac, hcb⟩; exact ⟨c, hac.1, ih hcb⟩
    have hs_qfree : IsQFree s q := fun k hk1 hk2 a hcyc => hfq k hk1 hk2 a (hs_walk hcyc)
    have hET_ne : (E \ T).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hTne (Finset.Subset.antisymm hTE (Finset.sdiff_eq_empty_iff_subset.mp hempty))
    obtain ⟨b₀, hb₀⟩ := hET_ne
    have hb₀E : b₀ ∈ E := (Finset.mem_sdiff.mp hb₀).1
    obtain ⟨a₀, ha₀S, ha₀b₀⟩ : ∃ a ∈ S, r a b₀ := by
      have := (Finset.mem_sdiff.mp hb₀E).1
      simpa [outImage] using this
    have hcard_lt : arcCard s < arcCard r := by
      unfold arcCard
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨(a₀, b₀), by simp [ha₀b₀], ?_⟩
        intro hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, s] at hmem
        exact hmem.2 ⟨ha₀S, hb₀⟩
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.1
    have hnotc : ¬ QFoldCounterexample q s := fun hc => not_lt_of_ge (hmin s hs_qfree hc) hcard_lt
    unfold QFoldCounterexample at hnotc; push Not at hnotc
    obtain ⟨v, hv_good⟩ := hnotc
    have hreach_sub : reachLe s (q - 1) v ⊆ reachLe r (q - 1) v := by
      intro x hx
      simp only [reachLe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨l, hl1, hl2, hw⟩ := hx
      exact ⟨l, hl1, hl2, hs_walk hw⟩
    have hlost : ∃ u, r v u ∧ ¬ s v u := by
      by_contra hall; push Not at hall
      have h1 : outImage r {v} ⊆ outImage s {v} := by
        intro u hu
        simp only [outImage, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hu ⊢
        obtain ⟨a, rfl, hvu⟩ := hu
        exact ⟨a, rfl, hall u hvu⟩
      have hc1 := Finset.card_le_card h1
      have hc2 := Finset.card_le_card hreach_sub
      have hv_bad := hcounter v
      have hmul := Nat.mul_le_mul_left (q - 1) hc1
      omega
    obtain ⟨u₀, hvu₀, hnsvu₀⟩ := hlost
    have hvS : v ∈ S := by
      by_contra hn; exact hnsvu₀ ⟨hvu₀, fun h => hn h.1⟩
    let Q := outImage r {v} ∩ (E \ T)
    have hQne : Q.Nonempty := ⟨u₀, Finset.mem_inter.mpr ⟨by simp [outImage, hvu₀], by
      by_contra hn; exact hnsvu₀ ⟨hvu₀, fun h => hn h.2⟩⟩⟩
    have hQsub : Q ⊆ E \ T := fun x hx => (Finset.mem_inter.mp hx).2
    have hQout : Q ⊆ outImage r {v} := fun x hx => (Finset.mem_inter.mp hx).1
    have hout_eq : outImage s {v} = outImage r {v} \ Q := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter, Q]
      constructor
      · intro hx
        simp only [outImage, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, s] at hx
        obtain ⟨a, rfl, hrvx, hnot⟩ := hx
        exact ⟨by simp [outImage, hrvx], fun h => hnot ⟨hvS, Finset.mem_sdiff.mpr h.2⟩⟩
      · rintro ⟨hx1, hxnot⟩
        simp only [outImage, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx1 ⊢
        obtain ⟨a, rfl, hrvx⟩ := hx1
        exact ⟨a, rfl, hrvx, fun h => hxnot ⟨by simp [outImage, hrvx], Finset.mem_sdiff.mp h.2⟩⟩
    have hout_card : (outImage s {v}).card + Q.card = (outImage r {v}).card := by
      rw [hout_eq]; exact Finset.card_sdiff_add_card_eq_card hQout
    let C := (Q ∪ reachLeSet r (q - 2) Q) \ (I ∪ T ∪ reachLeSet r (q - 2) T)
    have hC_in_r : C ⊆ reachLe r (q - 1) v := by
      intro x hx
      have hx1 := (Finset.mem_sdiff.mp hx).1
      simp only [reachLe, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_union.mp hx1 with hxQ | hxR
      · have hrvx : r v x := by
          have := hQout hxQ; simp [outImage] at this; exact this
        exact ⟨1, le_rfl, by omega, ⟨x, hrvx, rfl⟩⟩
      · simp only [reachLeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxR
        obtain ⟨u, huQ, l, hl1, hl2, hwalk⟩ := hxR
        have hrvu : r v u := by
          have := hQout huQ; simp [outImage] at this; exact this
        exact ⟨l + 1, by omega, by omega, ⟨u, hrvu, hwalk⟩⟩
    have hs_step_S : ∀ a ∈ S, ∀ b, s a b → b ∈ I ∪ T := by
      intro a haS b hsab
      have hbi : b ∈ outImage r S := by simp [outImage]; exact ⟨a, haS, hsab.1⟩
      by_cases hbS : b ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hbi, hbS⟩)
      · have hbE : b ∈ E := Finset.mem_sdiff.mpr ⟨hbi, hbS⟩
        by_cases hbT : b ∈ T
        · exact Finset.mem_union_right _ hbT
        · exact absurd ⟨haS, Finset.mem_sdiff.mpr ⟨hbE, hbT⟩⟩ hsab.2
    have hwalk_cover : ∀ {l : ℕ} {a x : V}, 1 ≤ l → l ≤ q - 1 → a ∈ S → hasWalk s l a x →
        x ∈ I ∪ T ∪ reachLeSet r (q - 2) T := by
      intro l
      induction l with
      | zero => intro _ _ h; omega
      | succ m ih =>
        intro a x _ hlm haS ⟨b, hsab, hbx⟩
        cases m with
        | zero =>
          rw [hasWalk] at hbx; subst hbx
          exact Finset.mem_union_left _ (hs_step_S a haS b hsab)
        | succ m' =>
          rcases Finset.mem_union.mp (hs_step_S a haS b hsab) with hbI | hbT
          · exact ih (by omega) (by omega) (Finset.mem_inter.mp hbI).2 hbx
          · refine Finset.mem_union_right _ ?_
            simp only [reachLeSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨b, hbT, m' + 1, by omega, by omega, hs_walk hbx⟩
    have hC_disj : Disjoint C (reachLe s (q - 1) v) := by
      refine Finset.disjoint_left.mpr fun x hxC hxs => ?_
      simp only [reachLe, Finset.mem_filter, Finset.mem_univ, true_and] at hxs
      obtain ⟨l, hl1, hl2, hw⟩ := hxs
      exact (Finset.mem_sdiff.mp hxC).2 (hwalk_cover hl1 hl2 hvS hw)
    have hC_card_le : C.card + (reachLe s (q - 1) v).card ≤ (reachLe r (q - 1) v).card := by
      rw [← Finset.card_union_of_disjoint hC_disj]
      exact Finset.card_le_card (Finset.union_subset hC_in_r hreach_sub)
    have hR_union : reachLeSet r (q - 2) (T ∪ Q) = reachLeSet r (q - 2) T ∪ reachLeSet r (q - 2) Q := by
      ext x
      simp only [reachLeSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, htT | htQ, hw⟩
        · exact Or.inl ⟨t, htT, hw⟩
        · exact Or.inr ⟨t, htQ, hw⟩
      · rintro (⟨t, htT, hw⟩ | ⟨t, htQ, hw⟩)
        · exact ⟨t, Or.inl htT, hw⟩
        · exact ⟨t, Or.inr htQ, hw⟩
    have hpot_eq : pot (T ∪ Q) = pot T + C.card := by
      dsimp only [pot, C]
      set A₁ := T ∪ reachLeSet r (q - 2) T
      set A₂ := Q ∪ reachLeSet r (q - 2) Q
      have hU : (T ∪ Q) ∪ reachLeSet r (q - 2) (T ∪ Q) = A₁ ∪ A₂ := by
        rw [hR_union]; dsimp only [A₁, A₂]
        ext x; simp only [Finset.mem_union]; tauto
      have hset : (A₁ ∪ A₂) \ I = (A₁ \ I) ∪ (A₂ \ (I ∪ A₁)) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        by_cases hx1 : x ∈ A₁ <;> by_cases hx2 : x ∈ A₂ <;> by_cases hxI : x ∈ I <;> simp [hx1, hx2, hxI]
      have hdisj' : Disjoint (A₁ \ I) (A₂ \ (I ∪ A₁)) := by
        refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp h1).1)
      have hC_eq : I ∪ T ∪ reachLeSet r (q - 2) T = I ∪ A₁ := by
        dsimp only [A₁]; exact Finset.union_assoc I T _
      rw [hU, hset, Finset.card_union_of_disjoint hdisj', hC_eq]
    have hv_bad := hcounter v
    refine ⟨Q, hQne, hQsub, ?_⟩
    rw [hpot_eq]
    have hmul_eq : (q - 1) * (outImage s {v}).card + (q - 1) * Q.card =
        (q - 1) * (outImage r {v}).card := by
      rw [← Nat.mul_add, hout_card]
    omega
  have hpot_lt : pot E < (q - 1) * E.card :=
    strict_deficit_of_augmentation_slope E hE (q - 1) pot hpot_empty hstep
  have hterm : pot E = E.card + (reachLeSet r (q - 1) S \ outImage r S).card := by
    dsimp only [pot]
    have hsplit : (E ∪ reachLeSet r (q - 2) E) \ I = E ∪ (reachLeSet r (q - 1) S \ outImage r S) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxE | hxR, hxnotI⟩
        · exact Or.inl hxE
        · by_cases hxout : x ∈ outImage r S
          · left
            have hxnotS : x ∉ S := fun hxS => hxnotI (Finset.mem_inter.mpr ⟨hxout, hxS⟩)
            exact Finset.mem_sdiff.mpr ⟨hxout, hxnotS⟩
          · right
            refine ⟨?_, hxout⟩
            simp only [reachLeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxR ⊢
            obtain ⟨e, heE, l, hl1, hl2, hwalk⟩ := hxR
            have heout : e ∈ outImage r S := (Finset.mem_sdiff.mp heE).1
            simp only [outImage, Finset.mem_filter, Finset.mem_univ, true_and] at heout
            obtain ⟨s₀, hs₀S, hs₀e⟩ := heout
            exact ⟨s₀, hs₀S, l + 1, by omega, by omega, ⟨e, hs₀e, hwalk⟩⟩
      · rintro (hxE | hxR)
        · refine ⟨Or.inl hxE, fun hxI => (Finset.mem_sdiff.mp hxE).2 (Finset.mem_inter.mp hxI).2⟩
        · obtain ⟨hxreach, hxnotout⟩ := hxR
          refine ⟨Or.inr ?_, fun hxI => hxnotout (Finset.mem_inter.mp hxI).1⟩
          simp only [reachLeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxreach ⊢
          obtain ⟨s₀, hs₀S, l, hl1, hl2, hwalk⟩ := hxreach
          have hex_exit : ∀ {m : ℕ} {a : V}, 1 ≤ m → a ∈ S → hasWalk r m a x → x ∉ outImage r S →
              ∃ e ∈ E, ∃ l' : ℕ, 1 ≤ l' ∧ l' ≤ m - 1 ∧ hasWalk r l' e x := by
            intro m
            induction m with
            | zero => intro _ h; omega
            | succ k ih =>
              intro a _ haS ⟨b, hrab, hbx⟩ hnotout
              cases k with
              | zero =>
                rw [hasWalk] at hbx; subst hbx
                exact absurd (by simp [outImage]; exact ⟨a, haS, hrab⟩) hnotout
              | succ k' =>
                by_cases hbS : b ∈ S
                · obtain ⟨e, heE, l', hl'1, hl'2, hw'⟩ := ih (by omega) hbS hbx hnotout
                  exact ⟨e, heE, l', hl'1, by omega, hw'⟩
                · refine ⟨b, Finset.mem_sdiff.mpr ⟨by simp [outImage]; exact ⟨a, haS, hrab⟩, hbS⟩,
                    k' + 1, by omega, by omega, hbx⟩
          obtain ⟨e, heE, l', hl'1, hl'2, hw'⟩ := hex_exit hl1 hs₀S hwalk hxnotout
          exact ⟨e, heE, l', hl'1, by omega, hw'⟩
    have hdisjE : Disjoint E (reachLeSet r (q - 1) S \ outImage r S) :=
      Finset.disjoint_left.mpr fun x hxE hxR =>
        (Finset.mem_sdiff.mp hxR).2 (Finset.mem_sdiff.mp hxE).1
    rw [hsplit, Finset.card_union_of_disjoint hdisjE]
  rw [hterm] at hpot_lt
  have hmul : (q - 1) * E.card = E.card + (q - 2) * E.card := by
    have : q - 1 = 1 + (q - 2) := by omega
    rw [this, Nat.add_mul, Nat.one_mul]
  dsimp only [E] at hpot_lt hmul
  omega

/-! ### Part 6: `CUT-FREE BI-SEYMOUR(q)` — Realizability-Free All-`q` Target & Inductive Closures -/

/-- **EXACT `CUT-FREE BI-SEYMOUR(q)` FARKAS DUAL (`inLoad` convention, All `q ≥ 3`):**
    Strengthens `MonotoneBiSeymourFarkasDual q ((q-1)/q) D S` by dropping `+ λ_x` on `S` and
    imposing the exact sharp cap `0 ≤ λ_x ≤ ((q - 2) / (q - 1)) * p_x` on `S`, eliminating the
    monotonicity/realizability hypothesis on `S` completely! -/
def CutFreeBiSeymourFarkasDual {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D] (S : V → Prop) : Prop :=
  ∃ (p lam mu : V → ℝ),
    (∀ v, 0 ≤ p v) ∧ (∑ v : V, p v = 1) ∧
    (∀ v, 0 ≤ lam v) ∧ (∀ v, ¬ S v → lam v = 0) ∧
    (∀ x, S x → lam x ≤ (((q : ℝ) - 2) / ((q : ℝ) - 1)) * p x) ∧
    (∀ v, 0 ≤ mu v) ∧ (∀ v, S v → mu v = 0) ∧
    (∑ v : V, lam v = ∑ v : V, mu v) ∧
    (∀ x, S x →
      0 ≤ (((q : ℝ) - 1) / (q : ℝ)) * (nonEdgeLoad D p x - ((q : ℝ) - 2) * inLoad D p x) +
          (outLoad D lam x - outLoad D mu x)) ∧
    (∀ y, ¬ S y →
      0 ≤ (1 / (q : ℝ)) * (nonEdgeLoad D p y - ((q : ℝ) - 2) * outLoad D p y) +
          (outLoad D lam y - outLoad D mu y))

/-- **1-Line Bridge `CutFreeBiSeymourFarkasDual` ⇒ `MonotoneBiSeymourFarkasDual` (All `q ≥ 3`):** -/
theorem monotoneBiSeymourFarkasDual_of_cutFree {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop} [DecidableRel D] {S : V → Prop}
    (hCF : CutFreeBiSeymourFarkasDual q D S) :
    MonotoneBiSeymourFarkasDual q (((q : ℝ) - 1) / (q : ℝ)) D S := by
  obtain ⟨p, lam, mu, hp_nn, hp_sum, hlam_nn, hlam0, _, hmu_nn, hmu0, hbal, hdS, hdT⟩ := hCF
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have h1a : 1 - ((q : ℝ) - 1) / (q : ℝ) = 1 / (q : ℝ) := by field_simp [hq_pos.ne']; ring
  refine ⟨p, lam, mu, hp_nn, hp_sum, hlam_nn, hlam0, hmu_nn, hmu0, hbal, ?_, ?_⟩
  · intro x hx; linarith [hdS x hx, hlam_nn x]
  · intro y hy; rw [h1a]; exact hdT y hy

/-- **SINGLE-LEAF REALIZABILITY-FREE CLOSURE TARGET FOR FULL ALL-`q` `CH`:**
    Proving `CutFreeBiSeymourFarkasDual q D S` for all `q ≥ 3`, all finite nonempty `q`-free
    digraphs `D`, and all bipartitions `S` proves **FULL LITERAL `CH.CaccettaHaggkvistConjecture`**! -/
theorem literal_CH_of_cutFreeBiSeymourFarkasDual
    (hCF : ∀ q m : ℕ, 3 ≤ q → 1 ≤ m →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D], IsQFree D q →
        ∀ S : Fin m → Prop, [DecidablePred S] →
          CutFreeBiSeymourFarkasDual q D S) :
    CH.CaccettaHaggkvistConjecture :=
  literal_CH_of_farkasDual fun q m hq hm D _ hfq S _ =>
    monotoneBiSeymourFarkasDual_of_cutFree (by omega) (hCF q m hq hm D hfq S)

/-- **Exact Realizability-Free Primal Theorem from `CutFreeBiSeymourFarkasDual` (All `q ≥ 3`):**
    For EVERY `z ≥ 0` on `S`, `u ≥ 0` on `¬S` (`w = z + u`), and EVERY `τ ≤ min_{y ∉ S} (Aᵀ w)_y`
    (with **NO** upper bound required on `S`!), some vertex `v` satisfies:
    `(q - 1)(E z - (q - 2) A z)_v + (E u - (q - 2) Aᵀ u)_v + (q(q-2)/(q-1)) 1_{S v} ((Aᵀ w)_v - τ)_+ ≥ 0`. -/
theorem cutFreeBiSeymour_primal_of_farkasDual {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) {D : V → V → Prop} [DecidableRel D]
    {S : V → Prop} [DecidablePred S]
    (hCF : CutFreeBiSeymourFarkasDual q D S)
    (w : V → ℝ) (τ : ℝ) (hw : ∀ v, 0 ≤ w v)
    (hT : ∀ y, ¬ S y → τ ≤ inLoad D w y) :
    let z : V → ℝ := fun x => if S x then w x else 0
    let u : V → ℝ := fun x => if S x then 0 else w x
    ∃ v : V,
      0 ≤ ((q : ℝ) - 1) * (nonEdgeLoad D z v - ((q : ℝ) - 2) * outLoad D z v) +
          (nonEdgeLoad D u v - ((q : ℝ) - 2) * inLoad D u v) +
          ((q : ℝ) * ((q : ℝ) - 2) / ((q : ℝ) - 1)) *
            (if S v then max 0 (inLoad D w v - τ) else 0) := by
  dsimp only
  obtain ⟨p, lam, mu, hp_nn, hp_sum, hlam_nn, hlam0, hlam_cap, hmu_nn, hmu0, hbal, hdS, hdT⟩ := hCF
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  set z : V → ℝ := fun x => if S x then w x else 0
  set u : V → ℝ := fun x => if S x then 0 else w x
  set f : V → ℝ := fun v =>
    ((q : ℝ) - 1) * (nonEdgeLoad D z v - ((q : ℝ) - 2) * outLoad D z v) +
    (nonEdgeLoad D u v - ((q : ℝ) - 2) * inLoad D u v) +
    ((q : ℝ) * ((q : ℝ) - 2) / ((q : ℝ) - 1)) * (if S v then max 0 (inLoad D w v - τ) else 0)
  have h1 : (∑ v : V, p v * (nonEdgeLoad D z v - ((q : ℝ) - 2) * outLoad D z v)) =
      ∑ v : V, z v * (nonEdgeLoad D p v - ((q : ℝ) - 2) * inLoad D p v) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hne := sum_mul_nonEdgeLoad_symm D p z
    have hio : (∑ v : V, p v * (((q : ℝ) - 2) * outLoad D z v)) =
        ∑ v : V, z v * (((q : ℝ) - 2) * inLoad D p v) := by
      have ha : (∑ v : V, p v * (((q : ℝ) - 2) * outLoad D z v)) =
          ((q : ℝ) - 2) * ∑ v : V, p v * outLoad D z v := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      have hb : (∑ v : V, z v * (((q : ℝ) - 2) * inLoad D p v)) =
          ((q : ℝ) - 2) * ∑ v : V, z v * inLoad D p v := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      rw [ha, hb, sum_mul_inLoad_eq_outLoad]
    linarith
  have h2 : (∑ v : V, p v * (nonEdgeLoad D u v - ((q : ℝ) - 2) * inLoad D u v)) =
      ∑ v : V, u v * (nonEdgeLoad D p v - ((q : ℝ) - 2) * outLoad D p v) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hne := sum_mul_nonEdgeLoad_symm D p u
    have hio : (∑ v : V, p v * (((q : ℝ) - 2) * inLoad D u v)) =
        ∑ v : V, u v * (((q : ℝ) - 2) * outLoad D p v) := by
      have ha : (∑ v : V, p v * (((q : ℝ) - 2) * inLoad D u v)) =
          ((q : ℝ) - 2) * ∑ v : V, p v * inLoad D u v := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      have hb : (∑ v : V, u v * (((q : ℝ) - 2) * outLoad D p v)) =
          ((q : ℝ) - 2) * ∑ v : V, u v * outLoad D p v := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      rw [ha, hb, sum_mul_inLoad_eq_outLoad]
    linarith
  -- Key cut-free penalty inequality: `∑ w_v (A λ - A μ)_v ≤ ∑ p_v * ((q-2)/(q-1)) * 1_{S v} ((Aᵀ w)_v - τ)_+`!
  have hpen : (∑ v : V, w v * (outLoad D lam v - outLoad D mu v)) ≤
      ∑ v : V, p v * ((((q : ℝ) - 2) / ((q : ℝ) - 1)) * (if S v then max 0 (inLoad D w v - τ) else 0)) := by
    have hexp : (∑ v : V, w v * (outLoad D lam v - outLoad D mu v)) =
        (∑ v : V, lam v * inLoad D w v) - ∑ v : V, mu v * inLoad D w v := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [← sum_mul_inLoad_eq_outLoad D w lam, ← sum_mul_inLoad_eq_outLoad D w mu]
    rw [hexp]
    have hmu_ge : (∑ v : V, mu v * τ) ≤ ∑ v : V, mu v * inLoad D w v := by
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hv : S v
      · rw [hmu0 v hv, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hT v hv) (hmu_nn v)
    have hbal_tau : (∑ v : V, lam v * τ) = ∑ v : V, mu v * τ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, hbal]
    have hlam_diff : (∑ v : V, lam v * inLoad D w v) - ∑ v : V, lam v * τ =
        ∑ v : V, lam v * (inLoad D w v - τ) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
    have hstep : (∑ v : V, lam v * (inLoad D w v - τ)) ≤
        ∑ v : V, p v * ((((q : ℝ) - 2) / ((q : ℝ) - 1)) * (if S v then max 0 (inLoad D w v - τ) else 0)) := by
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hv : S v
      · simp only [hv, ↓reduceIte]
        have hm_nn : 0 ≤ max 0 (inLoad D w v - τ) := le_max_left _ _
        have h1' : lam v * (inLoad D w v - τ) ≤ lam v * max 0 (inLoad D w v - τ) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (hlam_nn v)
        have h2' : lam v * max 0 (inLoad D w v - τ) ≤
            ((((q : ℝ) - 2) / ((q : ℝ) - 1)) * p v) * max 0 (inLoad D w v - τ) :=
          mul_le_mul_of_nonneg_right (hlam_cap v hv) hm_nn
        linarith
      · simp [hv, hlam0 v hv]
    linarith
  -- Combine `∑ p_v (f_v / q) ≥ 0`!
  have hsum_nn : 0 ≤ ∑ v : V, p v * f v := by
    have hdual_sum : 0 ≤ ∑ v : V, w v *
        ((if S v then (((q : ℝ) - 1) / (q : ℝ)) * (nonEdgeLoad D p v - ((q : ℝ) - 2) * inLoad D p v)
          else (1 / (q : ℝ)) * (nonEdgeLoad D p v - ((q : ℝ) - 2) * outLoad D p v)) +
         (outLoad D lam v - outLoad D mu v)) := by
      refine Finset.sum_nonneg fun v _ => mul_nonneg (hw v) ?_
      by_cases hv : S v
      · simp only [hv, ↓reduceIte]; exact hdS v hv
      · simp only [hv, ↓reduceIte]; exact hdT v hv
    have hsplit : (∑ v : V, w v *
        ((if S v then (((q : ℝ) - 1) / (q : ℝ)) * (nonEdgeLoad D p v - ((q : ℝ) - 2) * inLoad D p v)
          else (1 / (q : ℝ)) * (nonEdgeLoad D p v - ((q : ℝ) - 2) * outLoad D p v)) +
         (outLoad D lam v - outLoad D mu v))) =
        ((((q : ℝ) - 1) / (q : ℝ)) * (∑ v : V, z v * (nonEdgeLoad D p v - ((q : ℝ) - 2) * inLoad D p v))) +
        ((1 / (q : ℝ)) * (∑ v : V, u v * (nonEdgeLoad D p v - ((q : ℝ) - 2) * outLoad D p v))) +
        (∑ v : V, w v * (outLoad D lam v - outLoad D mu v)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [z, u]; by_cases hv : S v <;> simp [hv] <;> ring
    rw [hsplit, ← h1, ← h2] at hdual_sum
    have hpf_eq : (∑ v : V, p v * f v) = (q : ℝ) *
        ((((q : ℝ) - 1) / (q : ℝ)) * (∑ v : V, p v * (nonEdgeLoad D z v - ((q : ℝ) - 2) * outLoad D z v)) +
         (1 / (q : ℝ)) * (∑ v : V, p v * (nonEdgeLoad D u v - ((q : ℝ) - 2) * inLoad D u v)) +
         ∑ v : V, p v * ((((q : ℝ) - 2) / ((q : ℝ) - 1)) * (if S v then max 0 (inLoad D w v - τ) else 0))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [f]
      field_simp [hq_pos.ne', hq1_pos.ne']
    rw [hpf_eq]
    exact mul_nonneg hq_pos.le (by linarith)
  by_contra hneg; push Not at hneg
  have hlt : (∑ v : V, p v * f v) < 0 := by
    have hne : ∃ v : V, 0 < p v := by
      by_contra h0; push Not at h0
      have hzero : (∑ v : V, p v) = 0 :=
        Finset.sum_eq_zero fun v _ => le_antisymm (h0 v) (hp_nn v)
      linarith
    obtain ⟨v₀, hv₀⟩ := hne
    calc (∑ v : V, p v * f v)
        = p v₀ * f v₀ + ∑ v ∈ Finset.univ.erase v₀, p v * f v :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)).symm
      _ < 0 + 0 := add_lt_add_of_lt_of_le (mul_neg_of_pos_of_neg hv₀ (hneg v₀))
          (Finset.sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos (hp_nn v) (hneg v).le)
      _ = 0 := add_zero 0
  linarith

/-- **One-Way Cut Closure 1 (`A_{T → S} = 0`, All `q ≥ 3`, 2-line proof):**
    Whenever no arc goes from `¬S` to `S` and `D[¬S]` admits a reverse `(q - 2)`-fold Seymour
    distribution `pT` (`E pT ≥ (q - 2) A pT` on `¬S`), `CutFreeBiSeymourFarkasDual q D S` holds
    with `λ = μ = 0`! -/
theorem cutFreeBiSeymourFarkasDual_of_no_T_to_S {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) {D : V → V → Prop} [DecidableRel D]
    {S : V → Prop} (hnoTS : ∀ y x, ¬ S y → S x → ¬ D y x)
    (pT : V → ℝ) (hp_nn : ∀ v, 0 ≤ pT v) (hp_sum : ∑ v : V, pT v = 1)
    (hp_supp : ∀ x, S x → pT x = 0)
    (hp_rev : ∀ y, ¬ S y → ((q : ℝ) - 2) * outLoad D pT y ≤ nonEdgeLoad D pT y) :
    CutFreeBiSeymourFarkasDual q D S := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1_nn : (0 : ℝ) ≤ ((q : ℝ) - 1) / (q : ℝ) := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact div_nonneg (by linarith) hq_pos.le
  have hq2_nn : (0 : ℝ) ≤ ((q : ℝ) - 2) / ((q : ℝ) - 1) := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact div_nonneg (by linarith) (by linarith)
  refine ⟨pT, fun _ => 0, fun _ => 0, hp_nn, hp_sum, fun _ => le_rfl, fun _ _ => rfl,
    fun x _ => mul_nonneg hq2_nn (hp_nn x), fun _ => le_rfl, fun _ _ => rfl, rfl, ?_, ?_⟩
  · intro x hx
    have h0 : outLoad D (fun _ => (0 : ℝ)) x = 0 := by unfold outLoad; simp
    have hin0 : inLoad D pT x = 0 := by
      unfold inLoad inN; rw [Finset.sum_filter]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : S y
      · simp [hp_supp y hy]
      · simp [hnoTS y x hy hx]
    have hne_nn : 0 ≤ nonEdgeLoad D pT x := by
      unfold nonEdgeLoad; exact Finset.sum_nonneg fun y _ => by split_ifs; exact hp_nn y; exact le_rfl
    rw [h0, hin0, mul_zero, sub_zero, sub_self, add_zero]
    exact mul_nonneg hq1_nn hne_nn
  · intro y hy
    have h0 : outLoad D (fun _ => (0 : ℝ)) y = 0 := by unfold outLoad; simp
    rw [h0, sub_self, add_zero]
    exact mul_nonneg (div_nonneg zero_le_one hq_pos.le) (by linarith [hp_rev y hy])

/-- **One-Way Cut Closure 2 (`A_{S → T} = 0`, All `q ≥ 3`, 4-line EXACT all-`q` inductive proof):**
    Whenever no arc goes from `S` to `¬S`, `D[S]` admits a forward `(q - 2)`-fold Seymour
    distribution `pS` (`E pS ≥ (q - 2) Aᵀ pS` on `S`), and `D[¬S]` admits a weighted `CH(q)` dual
    `μ̃ ∈ Δ_{¬S}` (`∀ y ∉ S, (A μ̃)_y ≤ 1/q`), setting `p = pS`, `λ = ((q-2)/(q-1)) pS`,
    `μ = ((q-2)/(q-1)) μ̃` closes `CutFreeBiSeymourFarkasDual q D S` with EXACT equality! -/
theorem cutFreeBiSeymourFarkasDual_of_no_S_to_T {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) {D : V → V → Prop} [DecidableRel D]
    {S : V → Prop} (hnoST : ∀ x y, S x → ¬ S y → ¬ D x y)
    (pS : V → ℝ) (hp_nn : ∀ v, 0 ≤ pS v) (hp_sum : ∑ v : V, pS v = 1)
    (hp_supp : ∀ y, ¬ S y → pS y = 0)
    (hp_fwd : ∀ x, S x → ((q : ℝ) - 2) * inLoad D pS x ≤ nonEdgeLoad D pS x)
    (muT : V → ℝ) (hmu_nn : ∀ v, 0 ≤ muT v) (hmu_sum : ∑ v : V, muT v = 1)
    (hmu_supp : ∀ x, S x → muT x = 0)
    (hmu_ch : ∀ y, ¬ S y → outLoad D muT y ≤ 1 / (q : ℝ)) :
    CutFreeBiSeymourFarkasDual q D S := by
  have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  set c : ℝ := ((q : ℝ) - 2) / ((q : ℝ) - 1)
  have hc_nn : 0 ≤ c := div_nonneg (by linarith) hq1_pos.le
  refine ⟨pS, fun v => c * pS v, fun v => c * muT v, hp_nn, hp_sum,
    fun v => mul_nonneg hc_nn (hp_nn v), fun v hv => by dsimp only; rw [hp_supp v hv, mul_zero],
    fun x _ => le_rfl, fun v => mul_nonneg hc_nn (hmu_nn v),
    fun v hv => by dsimp only; rw [hmu_supp v hv, mul_zero],
    by rw [← Finset.mul_sum, ← Finset.mul_sum, hp_sum, hmu_sum], ?_, ?_⟩
  · intro x hx
    have hout_mu : outLoad D (fun v => c * muT v) x = 0 := by
      unfold outLoad outN; rw [Finset.sum_filter]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : S y
      · simp [hmu_supp y hy]
      · simp [hnoST x y hx hy]
    have hout_lam_nn : 0 ≤ outLoad D (fun v => c * pS v) x := by
      unfold outLoad; exact Finset.sum_nonneg fun y _ => mul_nonneg hc_nn (hp_nn y)
    rw [hout_mu, sub_zero]
    exact add_nonneg (mul_nonneg (div_nonneg (by linarith) hq_pos.le) (by linarith [hp_fwd x hx]))
      hout_lam_nn
  · intro y hy
    -- Since `A_{S → T} = 0` and `supp(pS) ⊆ S`, `nonEdgeLoad D pS y + outLoad D pS y = 1`!
    have hpart_y : nonEdgeLoad D pS y + outLoad D pS y = 1 := by
      rw [← hp_sum]
      unfold nonEdgeLoad outLoad outN
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : S x
      · have hxy : y ≠ x := fun h => hy (h ▸ hx)
        have hnot : ¬ D x y := hnoST x y hx hy
        by_cases hdyx : D y x <;> simp [hxy, hnot, hdyx]
      · simp [hp_supp x hx]
    have hout_lam : outLoad D (fun v => c * pS v) y = c * outLoad D pS y := by
      unfold outLoad; rw [← Finset.mul_sum]
    have hout_mu : outLoad D (fun v => c * muT v) y = c * outLoad D muT y := by
      unfold outLoad; rw [← Finset.mul_sum]
    rw [hout_lam, hout_mu]
    have hne_nn : 0 ≤ nonEdgeLoad D pS y := by
      unfold nonEdgeLoad; exact Finset.sum_nonneg fun x _ => by split_ifs; exact hp_nn x; exact le_rfl
    have hcoef_le : ((q : ℝ) - 2) / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 1 / (q : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hq_pos hq1_pos) hq_pos]
      nlinarith
    have hcoef_eq : c - (1 / (q : ℝ)) * ((q : ℝ) - 2) = ((q : ℝ) - 2) / ((q : ℝ) * ((q : ℝ) - 1)) := by
      dsimp only [c]; field_simp [hq_pos.ne', hq1_pos.ne']; ring
    have hmu_bd : c * outLoad D muT y ≤ ((q : ℝ) - 2) / ((q : ℝ) * ((q : ℝ) - 1)) := by
      have h1 := mul_le_mul_of_nonneg_left (hmu_ch y hy) hc_nn
      have h2 : c * (1 / (q : ℝ)) = ((q : ℝ) - 2) / ((q : ℝ) * ((q : ℝ) - 1)) := by
        dsimp only [c]; field_simp [hq_pos.ne', hq1_pos.ne']
      linarith
    have hrew : (1 / (q : ℝ)) * (nonEdgeLoad D pS y - ((q : ℝ) - 2) * outLoad D pS y) +
        (c * outLoad D pS y - c * outLoad D muT y) =
        (1 / (q : ℝ)) * nonEdgeLoad D pS y +
          (c - (1 / (q : ℝ)) * ((q : ℝ) - 2)) * outLoad D pS y - c * outLoad D muT y := by ring
    rw [hrew, hcoef_eq]
    have hcomb : ((q : ℝ) - 2) / ((q : ℝ) * ((q : ℝ) - 1)) * (nonEdgeLoad D pS y + outLoad D pS y) ≤
        (1 / (q : ℝ)) * nonEdgeLoad D pS y +
          ((q : ℝ) - 2) / ((q : ℝ) * ((q : ℝ) - 1)) * outLoad D pS y := by
      nlinarith
    rw [hpart_y, mul_one] at hcomb
    linarith

/-- **Singleton `S = {s}` Closure When `E_s = ∅` (`q = 3`, 4-line 3-free proof):**
    If `D` is 3-free, `s : V` has no non-neighbors (`E_s = ∅`), and `D[I_s]` admits a weighted
    `CH(3)` dual `μ̃ ∈ Δ_{I_s}` (`∀ y ∈ I_s, (A μ̃)_y ≤ 1/3`), then setting `p = e_s`, `λ = (1/2) e_s`,
    `μ = (1/2) μ̃` closes `CutFreeBiSeymourFarkasDual 3 D (fun x => x = s)` in 4 lines
    (3-freeness kills all arcs `O_s → I_s`)! -/
theorem cutFreeBiSeymourFarkasDual_q3_of_singleton_no_nonEdge {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf3 : IsQFree D 3) (s : V)
    (hnoE : ∀ y : V, y ≠ s → D s y ∨ D y s)
    (muI : V → ℝ) (hmu_nn : ∀ v, 0 ≤ muI v) (hmu_sum : ∑ v : V, muI v = 1)
    (hmu_supp : ∀ v, ¬ D v s → muI v = 0)
    (hmu_ch : ∀ y, D y s → outLoad D muI y ≤ (1 : ℝ) / 3) :
    CutFreeBiSeymourFarkasDual 3 D (fun x => x = s) := by
  have hirr : ¬ D s s := fun h => hf3 1 (by omega) (by omega) s ⟨s, h, rfl⟩
  have hasym : ∀ u v, D u v → ¬ D v u := fun u v h1 h2 =>
    hf3 2 (by omega) (by omega) u ⟨v, h1, ⟨u, h2, rfl⟩⟩
  let p : V → ℝ := fun v => if v = s then 1 else 0
  let lam : V → ℝ := fun v => if v = s then (1 : ℝ) / 2 else 0
  let mu : V → ℝ := fun v => ((1 : ℝ) / 2) * muI v
  have hp_sum : ∑ v : V, p v = 1 := by simp [p]
  have hlam_sum : ∑ v : V, lam v = (1 : ℝ) / 2 := by simp [lam]
  have hmu_sum' : ∑ v : V, mu v = (1 : ℝ) / 2 := by
    dsimp only [mu]; rw [← Finset.mul_sum, hmu_sum, mul_one]
  have hmu_s0 : mu s = 0 := by dsimp only [mu]; rw [hmu_supp s hirr, mul_zero]
  refine ⟨p, lam, mu,
    fun v => by dsimp only [p]; split_ifs <;> norm_num, hp_sum,
    fun v => by dsimp only [lam]; split_ifs <;> norm_num,
    fun v hv => by dsimp only [lam]; simp [hv],
    fun x hx => by subst hx; dsimp only [p, lam]; norm_num,
    fun v => mul_nonneg (by norm_num) (hmu_nn v),
    fun v hv => by subst hv; exact hmu_s0,
    by rw [hlam_sum, hmu_sum'], ?_, ?_⟩
  · intro x hx
    change x = s at hx
    rw [hx]
    have hne0 : nonEdgeLoad D p s = 0 := by
      unfold nonEdgeLoad; refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : v = s
      · simp [hv]
      · simp [p, hv]
    have hin0 : inLoad D p s = 0 := by
      unfold inLoad inN; rw [Finset.sum_filter]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : v = s
      · rw [hv]; simp [hirr]
      · simp [p, hv]
    have hlam0 : outLoad D lam s = 0 := by
      unfold outLoad outN; rw [Finset.sum_filter]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : v = s
      · rw [hv]; simp [hirr]
      · simp [lam, hv]
    have hmu0 : outLoad D mu s = 0 := by
      unfold outLoad outN; rw [Finset.sum_filter]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hdv : D s v
      · simp [hdv, mu, hmu_supp v (hasym s v hdv)]
      · simp [hdv]
    rw [hne0, hin0, hlam0, hmu0]; norm_num
  · intro y hy
    have hne_y : nonEdgeLoad D p y = 0 := by
      unfold nonEdgeLoad; refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : v = s
      · rw [hv]
        rcases hnoE y hy with h1 | h2
        · simp [h1]
        · simp [h2]
      · simp [p, hv]
    have hout_mu : outLoad D mu y = ((1 : ℝ) / 2) * outLoad D muI y := by
      unfold outLoad mu; rw [← Finset.mul_sum]
    rcases hnoE y hy with hsy | hys
    · have hp_y : outLoad D p y = 0 := by
        unfold outLoad outN; rw [Finset.sum_filter]
        refine Finset.sum_eq_zero fun v _ => ?_
        by_cases hv : v = s
        · rw [hv]; simp [hasym s y hsy]
        · simp [p, hv]
      have hlam_y : outLoad D lam y = 0 := by
        unfold outLoad outN; rw [Finset.sum_filter]
        refine Finset.sum_eq_zero fun v _ => ?_
        by_cases hv : v = s
        · rw [hv]; simp [hasym s y hsy]
        · simp [lam, hv]
      have hmu_y : outLoad D muI y = 0 := by
        unfold outLoad outN; rw [Finset.sum_filter]
        refine Finset.sum_eq_zero fun v _ => ?_
        by_cases hdv : D y v
        · have hnot : ¬ D v s := fun hvs =>
            hf3 3 (by omega) (by omega) s ⟨y, hsy, ⟨v, hdv, ⟨s, hvs, rfl⟩⟩⟩
          simp [hdv, hmu_supp v hnot]
        · simp [hdv]
      rw [hne_y, hp_y, hlam_y, hout_mu, hmu_y]; norm_num
    · -- `y ∈ I_s`: `outLoad D p y = 1`, `outLoad D lam y = 1/2`, `outLoad D mu y ≤ 1/6`!
      have hp_y : outLoad D p y = 1 := by
        unfold outLoad outN; rw [Finset.sum_filter]
        have h1 : (∑ v : V, if D y v then p v else 0) = ∑ v : V, if v = s then 1 else 0 :=
          Finset.sum_congr rfl fun v _ => by
            by_cases hv : v = s
            · subst hv; simp [hys, p]
            · simp [p, hv]
        rw [h1]; simp
      have hlam_y : outLoad D lam y = (1 : ℝ) / 2 := by
        unfold outLoad outN; rw [Finset.sum_filter]
        have h1 : (∑ v : V, if D y v then lam v else 0) = ∑ v : V, if v = s then (1 : ℝ) / 2 else 0 :=
          Finset.sum_congr rfl fun v _ => by
            by_cases hv : v = s
            · subst hv; simp [hys, lam]
            · simp [lam, hv]
        rw [h1]; simp
      have hbd := hmu_ch y hys
      rw [hne_y, hp_y, hlam_y, hout_mu]
      norm_num at *
      linarith

/-- **Singleton `T = {t}` Closure When `E_t = ∅` (ALL `q ≥ 3`, 3-line UNCONDITIONAL proof — zero `CH(q)` induction!):**
    If `D` is 3-free, `t : V` has no non-neighbors (`E_t = ∅`), and `D[O_t]` admits a forward
    `(q - 2)`-fold Seymour distribution `pO ∈ Δ_{O_t}` (`(q - 2) Aᵀ pO ≤ E pO` on `O_t`,
    unconditional via `OAI` at `q = 3`!), then setting `p = pO`, `λ = ((q - 2) / q) pO`,
    `μ = ((q - 2) / q) e_t` closes `CutFreeBiSeymourFarkasDual q D (fun x => x ≠ t)`! -/
theorem cutFreeBiSeymourFarkasDual_of_singleton_T_no_nonEdge {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) {D : V → V → Prop} [DecidableRel D] (hf3 : IsQFree D 3) (t : V)
    (hnoE : ∀ x : V, x ≠ t → D t x ∨ D x t)
    (pO : V → ℝ) (hp_nn : ∀ v, 0 ≤ pO v) (hp_sum : ∑ v : V, pO v = 1)
    (hp_supp : ∀ v, ¬ D t v → pO v = 0)
    (hp_fwd : ∀ x, D t x → ((q : ℝ) - 2) * inLoad D pO x ≤ nonEdgeLoad D pO x) :
    CutFreeBiSeymourFarkasDual q D (fun x => x ≠ t) := by
  have hirr : ¬ D t t := fun h => hf3 1 (by omega) (by omega) t ⟨t, h, rfl⟩
  have hasym : ∀ u v, D u v → ¬ D v u := fun u v h1 h2 =>
    hf3 2 (by omega) (by omega) u ⟨v, h1, ⟨u, h2, rfl⟩⟩
  have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  set c : ℝ := ((q : ℝ) - 2) / (q : ℝ)
  have hc_nn : 0 ≤ c := div_nonneg (by linarith) hq_pos.le
  have hc_le : c ≤ ((q : ℝ) - 2) / ((q : ℝ) - 1) := by
    dsimp only [c]; rw [div_le_div_iff₀ hq_pos hq1_pos]; nlinarith
  let lam : V → ℝ := fun v => c * pO v
  let mu : V → ℝ := fun v => if v = t then c else 0
  have hlam_t0 : lam t = 0 := by dsimp only [lam]; rw [hp_supp t hirr, mul_zero]
  have hbal : ∑ v : V, lam v = ∑ v : V, mu v := by
    have h1 : ∑ v : V, lam v = c := by dsimp only [lam]; rw [← Finset.mul_sum, hp_sum, mul_one]
    have h2 : ∑ v : V, mu v = c := by simp [mu]
    rw [h1, h2]
  refine ⟨pO, lam, mu, hp_nn, hp_sum,
    fun v => mul_nonneg hc_nn (hp_nn v),
    fun v hv => by push Not at hv; rw [hv]; exact hlam_t0,
    fun x _ => mul_le_mul_of_nonneg_right hc_le (hp_nn x),
    fun v => by dsimp only [mu]; split_ifs; exact hc_nn; exact le_rfl,
    fun v hv => by dsimp only [mu]; simp [hv],
    hbal, ?_, ?_⟩
  · intro x hx
    rcases hnoE x hx with htx | hxt
    · -- `x ∈ O_t`: `outLoad D mu x = 0`, `outLoad D lam x ≥ 0`, and `hp_fwd x htx`!
      have hmu0 : outLoad D mu x = 0 := by
        unfold outLoad outN; rw [Finset.sum_filter]
        refine Finset.sum_eq_zero fun v _ => ?_
        by_cases hv : v = t
        · rw [hv]; simp [hasym t x htx]
        · simp [mu, hv]
      have hlam_nn : 0 ≤ outLoad D lam x := by
        unfold outLoad; exact Finset.sum_nonneg fun v _ => mul_nonneg hc_nn (hp_nn v)
      rw [hmu0, sub_zero]
      exact add_nonneg (mul_nonneg (div_nonneg (by linarith) hq_pos.le) (by linarith [hp_fwd x htx]))
        hlam_nn
    · -- `x ∈ I_t`: 3-freeness kills `O_t → I_t`, so `inLoad D pO x = 0` and `E pO + A pO = 1`!
      have hin0 : inLoad D pO x = 0 := by
        unfold inLoad inN; rw [Finset.sum_filter]
        refine Finset.sum_eq_zero fun v _ => ?_
        by_cases htv : D t v
        · have hnot : ¬ D v x := fun hvx =>
            hf3 3 (by omega) (by omega) t ⟨v, htv, ⟨x, hvx, ⟨t, hxt, rfl⟩⟩⟩
          simp [hnot]
        · simp [hp_supp v htv]
      have hpart_x : nonEdgeLoad D pO x + outLoad D pO x = 1 := by
        rw [← hp_sum]
        unfold nonEdgeLoad outLoad outN
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases htv : D t v
        · have hxv : x ≠ v := fun h => hasym t x (h ▸ htv) hxt
          have hnot : ¬ D v x := fun hvx =>
            hf3 3 (by omega) (by omega) t ⟨v, htv, ⟨x, hvx, ⟨t, hxt, rfl⟩⟩⟩
          by_cases hdxv : D x v <;> simp [hxv, hnot, hdxv]
        · simp [hp_supp v htv]
      have hlam_x : outLoad D lam x = c * outLoad D pO x := by
        unfold outLoad lam; rw [← Finset.mul_sum]
      have hmu_x : outLoad D mu x = c := by
        unfold outLoad outN; rw [Finset.sum_filter]
        have h1 : (∑ v : V, if D x v then mu v else 0) = ∑ v : V, if v = t then c else 0 :=
          Finset.sum_congr rfl fun v _ => by
            by_cases hv : v = t
            · rw [hv]; simp [hxt, mu]
            · simp [mu, hv]
        rw [h1]; simp
      have hne_nn : 0 ≤ nonEdgeLoad D pO x := by
        unfold nonEdgeLoad; exact Finset.sum_nonneg fun v _ => by split_ifs; exact hp_nn v; exact le_rfl
      have hc_lt : c ≤ ((q : ℝ) - 1) / (q : ℝ) := by
        dsimp only [c]; rw [div_le_div_iff₀ hq_pos hq_pos]; nlinarith
      rw [hin0, mul_zero, sub_zero, hlam_x, hmu_x]
      nlinarith
  · intro y hy
    push Not at hy; rw [hy]
    have hne_nn : 0 ≤ nonEdgeLoad D pO t := by
      unfold nonEdgeLoad; exact Finset.sum_nonneg fun v _ => by split_ifs; exact hp_nn v; exact le_rfl
    have hout_t : outLoad D pO t = 1 := by
      rw [← hp_sum]
      unfold outLoad outN; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases htv : D t v
      · simp [htv]
      · simp [htv, hp_supp v htv]
    have hlam_t : outLoad D lam t = c := by
      unfold outLoad lam; rw [← Finset.mul_sum]; change c * outLoad D pO t = c
      rw [hout_t, mul_one]
    have hmu_t : outLoad D mu t = 0 := by
      unfold outLoad outN; rw [Finset.sum_filter]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : v = t
      · rw [hv]; simp [hirr]
      · simp [mu, hv]
    rw [hout_t, mul_one, hlam_t, hmu_t, sub_zero]
    have hcancel : (1 / (q : ℝ)) * (nonEdgeLoad D pO t - ((q : ℝ) - 2)) + c =
        (1 / (q : ℝ)) * nonEdgeLoad D pO t := by
      dsimp only [c]; field_simp [hq_pos.ne']; ring
    rw [hcancel]
    exact mul_nonneg (div_nonneg zero_le_one hq_pos.le) hne_nn

end

end LeanCH.DirectCapstone
