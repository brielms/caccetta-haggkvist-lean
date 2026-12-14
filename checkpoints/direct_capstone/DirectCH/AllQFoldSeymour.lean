import checkpoints.direct_capstone.DirectCH.NoOtoISeymour

/-! # `AllQFoldSeymour` — Direct All-`q` `k`-Fold Seymour Chain & Submodular `Ψ_q` Single-Leaf Closure

This module establishes the shortest, bipartition-free, `QuadHinge`-free all-`q` reduction of
full literal `CH.CaccettaHaggkvistConjecture` (`q ≥ 2`):

1. **`k`-Fold Seymour (`KFoldSeymour k D`):**
   `∃ v : V, k * |N₁⁺(v)| ≤ |R_{≤k}(v)|` (equivalently `(k - 1) * |N₁⁺(v)| ≤ |R_{≤k}(v) \ N₁⁺(v)|`).
   - At `q = k = 2` (oriented digraphs): `KFoldSeymour 2` is literally Seymour's Second Neighborhood
     Conjecture (`|N⁺(v)| ≤ |N⁺⁺(v)|`), proved unconditionally in `kFoldSeymour_q2` from `OAI`.
   - At `k = q` on `q`-free digraphs (`q = 3`: `|N⁺⁺(v) ∪ N⁺⁺⁺(v)| ≥ 2 |N⁺(v)|`):
     **3-line direct bridge to full literal `CH(q)`** (`literal_CH_fixedQ_of_allQFoldSeymour`,
     `literal_CH_of_allQFoldSeymour`), since `q`-freeness gives `v ∉ R_{≤q}(v)` and hence
     `n - 1 ≥ |R_{≤q}(v)| ≥ q |N₁⁺(v)| ≥ q r`.

2. **Exact Independent-Set Blowup Lift (`kFoldSeymour_natWeighted_of_unweighted`,
   `kFoldSeymour_realWeighted_of_unweighted`):**
   Independent-set blowup preserves `IsQFree D q` and every `R_{≤k}(v)` identically, lifting
   unweighted `KFoldSeymour k` directly to arbitrary nonnegative real weights `w : V → ℝ`.

3. **Generalized All-`q`, All-`k` Arc-Deletion & Submodular `Ψ_k` Functional:**
   Defining `closedOut D X = X ∪ N₁⁺(X)`, `closedReachLe D j X = X ∪ R_{≤j}(X)`, and
   `psiQ D k X = ∑ j ∈ Icc 1 (k - 1), |X^{+j} \ X|`:
   - `psiQ_submodular`: `Ψ_k(X ∩ Y) + Ψ_k(X ∪ Y) ≤ Ψ_k(X) + Ψ_k(Y)` on every digraph (`k ≥ 2`).
   - `psiQ_step_identity`: exact integer telescoping identity
     `Ψ_k(X⁺) + (k - 1) |X⁺ \ X| = Ψ_k(X) + |X^{+k} \ X⁺|`.
   - `kFold_subsetDeficit_of_arcMinimal`: every arc-minimal `q`-free counterexample to
     `KFoldSeymour k` satisfies `|R_{≤k}(S) \ N₁⁺(S)| < (k - 1) |N₁⁺(S) \ S|`.
   - `kFoldSeymour_of_psiQNoStrictDrop` & `literal_CH_of_psiQNoStrictDrop`:
     reduces **full literal `CH.CaccettaHaggkvistConjecture`** (and every fixed `CaccettaHaggkvistFixedQ q`)
     to the single purely combinatorial submodular drop leaf `PsiQNoStrictDrop q q`:
     no finite `q`-free digraph on `≥ 2` vertices satisfies `Ψ_q(X⁺) < Ψ_q(X)` for every
     nonempty proper subset `X`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

/-! ### Part 1: `KFoldSeymour`, `q = 2` Base Case, and Direct 3-Line Bridge to Literal `CH` -/

/-- `k`-fold Seymour property: some vertex `v` satisfies `k * |N₁⁺(v)| ≤ |R_{≤k}(v)|`.
    On `q`-free digraphs with `k = q`, `v ∉ R_{≤q}(v)` and `N₁⁺(v) ⊆ R_{≤q}(v)`, so this is
    identically `|R_{≤q}(v) \ N₁⁺[v]| ≥ (q - 1) |N₁⁺(v)|` (`q = 2`: Seymour's conjecture;
    `q = 3`: `|N⁺⁺(v) ∪ N⁺⁺⁺(v)| ≥ 2 |N⁺(v)|`). -/
def KFoldSeymour {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (D : V → V → Prop) : Prop :=
  ∃ v : V, k * (outImage D {v}).card ≤ (reachLe D k v).card

/-- Counterexample to `KFoldSeymour k`: every vertex has `|R_{≤k}(v)| < k * |N₁⁺(v)|`. -/
def KFoldCounterexample {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (D : V → V → Prop) : Prop :=
  ∀ v : V, (reachLe D k v).card < k * (outImage D {v}).card

/-- Arc-minimality among `q`-free counterexamples to `KFoldSeymour k` on fixed `V`. -/
def KFoldArcMinimal {V : Type*} [Fintype V] [DecidableEq V]
    (q k : ℕ) (D : V → V → Prop) : Prop :=
  ∀ s : V → V → Prop, IsQFree s q → KFoldCounterexample k s → arcCard D ≤ arcCard s

lemma outImage_singleton_eq_outN {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (v : V) :
    outImage D {v} = outN D v := by
  classical
  ext x
  simp [outImage, mem_outN]

lemma not_mem_reachLe_self_of_isQFree {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} {D : V → V → Prop} (hfq : IsQFree D q) (v : V) :
    v ∉ reachLe D q v := by
  classical
  intro hv
  simp only [reachLe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨l, hl1, hl2, hw⟩ := hv
  exact hfq l hl1 hl2 v hw

/-- **Unconditional Base Case `q = 2` (`KFoldSeymour 2` from `OAI` Seymour's theorem):** -/
theorem kFoldSeymour_q2 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} (hf2 : IsQFree D 2) :
    KFoldSeymour 2 D := by
  classical
  have hori : OAI.SeymourSecondNeighborhood.IsOriented D :=
    ⟨fun v hvv => hf2 1 (by omega) (by omega) v ⟨v, hvv, rfl⟩,
     fun {u v} huv hvu => hf2 2 (by omega) (by omega) u ⟨v, huv, ⟨u, hvu, rfl⟩⟩⟩
  obtain ⟨v, hv⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex D hori
  refine ⟨v, ?_⟩
  have h1_eq : OAI.SeymourSecondNeighborhood.firstNeighbors D v = outImage D {v} := by
    ext x
    simp [OAI.SeymourSecondNeighborhood.mem_firstNeighbors, outImage]
  have h1_sub : OAI.SeymourSecondNeighborhood.firstNeighbors D v ⊆ reachLe D 2 v := by
    intro x hx
    have hvx : D v x := OAI.SeymourSecondNeighborhood.mem_firstNeighbors.mp hx
    simp only [reachLe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨1, le_rfl, by omega, ⟨x, hvx, rfl⟩⟩
  have h2_sub : OAI.SeymourSecondNeighborhood.secondNeighbors D v ⊆ reachLe D 2 v := by
    intro x hx
    obtain ⟨_, _, w, hvw, hwx⟩ := OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp hx
    simp only [reachLe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨2, by omega, le_rfl, ⟨w, hvw, ⟨x, hwx, rfl⟩⟩⟩
  have hdisj : Disjoint (OAI.SeymourSecondNeighborhood.firstNeighbors D v)
      (OAI.SeymourSecondNeighborhood.secondNeighbors D v) := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    exact (OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp hx2).2.1
      (OAI.SeymourSecondNeighborhood.mem_firstNeighbors.mp hx1)
  have hunion : (OAI.SeymourSecondNeighborhood.firstNeighbors D v ∪
      OAI.SeymourSecondNeighborhood.secondNeighbors D v).card ≤ (reachLe D 2 v).card :=
    Finset.card_le_card (Finset.union_subset h1_sub h2_sub)
  rw [Finset.card_union_of_disjoint hdisj, h1_eq] at hunion
  dsimp only [OAI.SeymourSecondNeighborhood.GoodVertex] at hv
  rw [h1_eq] at hv
  omega

/-- **3-Line Direct Bridge `AllQFoldSeymour q` ⇒ `CaccettaHaggkvistFixedQ q` (All `q ≥ 2`):**
    Bypasses `QuadHinge`, `BiSeymour`, `CutFree`, and all bipartitions completely! -/
theorem literal_CH_fixedQ_of_allQFoldSeymour {q : ℕ}
    (hK : ∀ m : ℕ, 1 ≤ m → ∀ (D : Fin m → Fin m → Prop), IsQFree D q → KFoldSeymour q D) :
    CaccettaHaggkvistFixedQ q := by
  classical
  intro n r G hn hr hnr hloop hmin
  by_contra hno
  have hfree : IsQFree (chAdj G n) q := ch_noCycle_to_isQFree hloop hno
  obtain ⟨v, hv⟩ := hK n hn (chAdj G n) hfree
  have hv_not : v ∉ reachLe (chAdj G n) q v := not_mem_reachLe_self_of_isQFree hfree v
  have hsub : reachLe (chAdj G n) q v ⊆ Finset.univ.erase v := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hv_not (h ▸ hx), Finset.mem_univ x⟩
  have hreach_lt : (reachLe (chAdj G n) q v).card < n := by
    have h1 := Finset.card_le_card hsub
    have h2 : (Finset.univ.erase v : Finset (Fin n)).card = n - 1 := by simp
    omega
  have hdeg : r ≤ (outImage (chAdj G n) {v}).card := by
    rw [outImage_singleton_eq_outN]
    exact ch_minOutdeg_to_finset_card hmin v
  have hmul : q * r ≤ q * (outImage (chAdj G n) {v}).card := Nat.mul_le_mul_left q hdeg
  omega

/-- **Direct Bridge `AllQFoldSeymour` (All `q ≥ 3`) ⇒ Full Literal `CH.CaccettaHaggkvistConjecture`:** -/
theorem literal_CH_of_allQFoldSeymour
    (hK : ∀ q m : ℕ, 3 ≤ q → 1 ≤ m →
      ∀ (D : Fin m → Fin m → Prop), IsQFree D q → KFoldSeymour q D) :
    CH.CaccettaHaggkvistConjecture := by
  intro n r G hn hr hloop hmin
  by_cases hle2 : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin hle2
  push Not at hle2
  set q := CH.ceilDiv n r with hq_def
  have hq3 : 3 ≤ q := by
    rw [hq_def]; dsimp [CH.ceilDiv]
    exact (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have hnr : n ≤ q * r := by
    rw [hq_def]; dsimp [CH.ceilDiv]
    have h2 : n + r - 1 < (n + r - 1) / r * r + r := by
      have := Nat.lt_div_mul_add (a := n + r - 1) hr; omega
    omega
  exact literal_CH_fixedQ_of_allQFoldSeymour (fun m hm D hfq => hK q m hq3 hm D hfq)
    n r G hn hr hnr hloop hmin

/-! ### Part 2: Exact Blowup Lift to Weighted `k`-Fold Seymour (`w : V → ℝ_{≥0}`) -/

/-- Weighted `k`-step reachability load `∑_{u ∈ R_{≤k}(v)} w u`. -/
def reachLeLoad {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (k : ℕ) (w : V → ℝ) (v : V) : ℝ :=
  ∑ u ∈ reachLe D k v, w u

/-- Exact natural-weight lift via independent-set blowup (preserving `IsQFree D q` and `reachLe`!). -/
theorem kFoldSeymour_natWeighted_of_unweighted {q k : ℕ}
    (hU : ∀ m : ℕ, 1 ≤ m → ∀ (G : Fin m → Fin m → Prop), IsQFree G q → KFoldSeymour k G)
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} (hfq : IsQFree D q)
    (w : V → ℕ) (hw : ∀ v, 0 < w v) :
    ∃ v : V, k * (∑ u ∈ outImage D {v}, w u) ≤ ∑ u ∈ reachLe D k v, w u := by
  classical
  let B := Σ v : V, Fin (w v)
  have hBne : Nonempty B := ⟨⟨Classical.arbitrary V, ⟨0, hw _⟩⟩⟩
  set m := Fintype.card B
  have hm1 : 1 ≤ m := Fintype.card_pos_iff.mpr hBne
  let e : B ≃ Fin m := Fintype.equivFin B
  let R : B → B → Prop := fun a b => D a.1 b.1
  let G : Fin m → Fin m → Prop := fun i j => R (e.symm i) (e.symm j)
  have hwalk_to : ∀ {len : ℕ} {i j : Fin m}, hasWalk G len i j →
      hasWalk D len (e.symm i).1 (e.symm j).1 := by
    intro len
    induction len with
    | zero => intro i j h; rw [hasWalk] at h ⊢; subst h; rfl
    | succ l ih => intro i j ⟨z, hiz, hzj⟩; exact ⟨(e.symm z).1, hiz, ih hzj⟩
  have hwalk_from : ∀ {len : ℕ} {a b : B}, 1 ≤ len → hasWalk D len a.1 b.1 →
      hasWalk G len (e a) (e b) := by
    intro len
    induction len with
    | zero => intro _ _ h; omega
    | succ l ih =>
      intro a b _ ⟨u, hau, hub⟩
      cases l with
      | zero =>
        rw [hasWalk] at hub
        refine ⟨e b, ?_, rfl⟩
        change D (e.symm (e a)).1 (e.symm (e b)).1
        simpa [e.symm_apply_apply, hub] using hau
      | succ l' =>
        let c : B := ⟨u, ⟨0, hw u⟩⟩
        refine ⟨e c, ?_, ih (by omega) hub⟩
        change D (e.symm (e a)).1 (e.symm (e c)).1
        simpa [e.symm_apply_apply, c] using hau
  have hGq : IsQFree G q := fun l hl1 hl2 i hcyc => hfq l hl1 hl2 (e.symm i).1 (hwalk_to hcyc)
  obtain ⟨i₀, hi₀⟩ := hU m hm1 G hGq
  let a₀ : B := e.symm i₀
  have hi₀_eq : e a₀ = i₀ := e.apply_symm_apply i₀
  refine ⟨a₀.1, ?_⟩
  have hcard_sigma : ∀ (P : Fin m → Prop) [DecidablePred P] (Q : V → Prop) [DecidablePred Q],
      (∀ b : B, P (e b) ↔ Q b.1) →
      (Finset.univ.filter P).card = ∑ u ∈ Finset.univ.filter Q, w u := by
    intro P _ Q _ hiff
    have h1 : (Finset.univ.filter P).card = (Finset.univ.filter fun b : B => Q b.1).card := by
      refine Finset.card_bij (fun i _ => e.symm i) (fun i hi => ?_)
        (fun _ _ _ _ h => e.symm.injective h)
        (fun b hb => ⟨e b, ?_, e.symm_apply_apply b⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact (hiff (e.symm i)).mp (by simpa [e.apply_symm_apply] using hi)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact (hiff b).mpr hb
    have h2 : (Finset.univ.filter fun b : B => Q b.1) =
        (Finset.univ.filter Q).sigma (fun u => (Finset.univ : Finset (Fin (w u)))) := by
      ext ⟨u, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_sigma.trans (by simp)).symm
    rw [h1, h2, Finset.card_sigma]
    simp
  have hout_card : (outImage G {i₀}).card = ∑ u ∈ outImage D {a₀.1}, w u := by
    have h1 : outImage G {i₀} = Finset.univ.filter (fun j : Fin m => G i₀ j) := by
      ext j; simp [outImage]
    have h2 : outImage D {a₀.1} = Finset.univ.filter (fun u : V => D a₀.1 u) := by
      ext u; simp [outImage]
    rw [h1, h2]
    exact hcard_sigma _ _ fun b => by
      simp only [G, R, a₀, e.symm_apply_apply]
  have hreach_card : (reachLe G k i₀).card = ∑ u ∈ reachLe D k a₀.1, w u := by
    unfold reachLe
    exact hcard_sigma _ _ fun b => by
      constructor
      · rintro ⟨l, hl1, hl2, hwG⟩
        exact ⟨l, hl1, hl2, by simpa [a₀, e.symm_apply_apply] using hwalk_to hwG⟩
      · rintro ⟨l, hl1, hl2, hwD⟩
        exact ⟨l, hl1, hl2, by simpa [hi₀_eq] using hwalk_from hl1 hwD⟩
  rw [hout_card, hreach_card] at hi₀
  exact hi₀

/-- Exact real-weight lift (`w : V → ℝ_{≥0}`): unweighted `KFoldSeymour k` on `q`-free digraphs
    implies weighted `k * outLoad D w v ≤ reachLeLoad D k w v` for every `w ≥ 0`! -/
theorem kFoldSeymour_realWeighted_of_unweighted {q k : ℕ}
    (hU : ∀ m : ℕ, 1 ≤ m → ∀ (G : Fin m → Fin m → Prop), IsQFree G q → KFoldSeymour k G)
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D] (hfq : IsQFree D q)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ v : V, (k : ℝ) * outLoad D w v ≤ reachLeLoad D k w v := by
  classical
  have hstep : ∀ K : ℕ, 0 < K → ∃ v : V,
      (k : ℝ) * outLoad D w v ≤ reachLeLoad D k w v + ((Fintype.card V : ℝ) / (K : ℝ)) := by
    intro K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    let wn : V → ℕ := fun u => Nat.floor ((K : ℝ) * w u) + 1
    have hwn_pos : ∀ u, 0 < wn u := fun u => Nat.succ_pos _
    obtain ⟨v, hv⟩ := kFoldSeymour_natWeighted_of_unweighted hU hfq wn hwn_pos
    refine ⟨v, ?_⟩
    have hv_real : (k : ℝ) * (∑ u ∈ outImage D {v}, (wn u : ℝ)) ≤
        ∑ u ∈ reachLe D k v, (wn u : ℝ) := by
      exact_mod_cast hv
    have hlo : (K : ℝ) * ((k : ℝ) * outLoad D w v) ≤
        (k : ℝ) * (∑ u ∈ outImage D {v}, (wn u : ℝ)) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [mul_left_comm, outImage_singleton_eq_outN]
      refine mul_le_mul_of_nonneg_left ?_ hk_nn
      unfold outLoad
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have hlt : (K : ℝ) * w u < (Nat.floor ((K : ℝ) * w u) : ℝ) + 1 :=
        Nat.lt_floor_add_one ((K : ℝ) * w u)
      have hwn_eq : (wn u : ℝ) = (Nat.floor ((K : ℝ) * w u) : ℝ) + 1 := by
        dsimp only [wn]; push_cast; ring
      linarith
    have hhi : (∑ u ∈ reachLe D k v, (wn u : ℝ)) ≤
        (K : ℝ) * reachLeLoad D k w v + (Fintype.card V : ℝ) := by
      have h1 : (∑ u ∈ reachLe D k v, (wn u : ℝ)) ≤
          ∑ u ∈ reachLe D k v, ((K : ℝ) * w u + 1) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hfl : (Nat.floor ((K : ℝ) * w u) : ℝ) ≤ (K : ℝ) * w u :=
          Nat.floor_le (mul_nonneg hKpos.le (hw u))
        have hwn_eq : (wn u : ℝ) = (Nat.floor ((K : ℝ) * w u) : ℝ) + 1 := by
          dsimp only [wn]; push_cast; ring
        linarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      have hcard : ((reachLe D k v).card : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast Finset.card_le_univ _
      unfold reachLeLoad
      linarith
    have hcomb : (K : ℝ) * ((k : ℝ) * outLoad D w v) ≤
        (K : ℝ) * reachLeLoad D k w v + (Fintype.card V : ℝ) :=
      hlo.trans (hv_real.trans hhi)
    have hdiv := (le_div_iff₀ hKpos).mpr (by linarith :
      ((k : ℝ) * outLoad D w v) * (K : ℝ) ≤
        (K : ℝ) * reachLeLoad D k w v + (Fintype.card V : ℝ))
    have hrew : ((K : ℝ) * reachLeLoad D k w v + (Fintype.card V : ℝ)) / (K : ℝ) =
        reachLeLoad D k w v + (Fintype.card V : ℝ) / (K : ℝ) := by
      field_simp [hKpos.ne']
    linarith
  by_contra hnone
  push Not at hnone
  obtain ⟨v0, _, hv0_min⟩ := Finset.exists_min_image Finset.univ
    (fun v => (k : ℝ) * outLoad D w v - reachLeLoad D k w v) Finset.univ_nonempty
  set δ : ℝ := (k : ℝ) * outLoad D w v0 - reachLeLoad D k w v0
  have hδ : 0 < δ := sub_pos.mpr (hnone v0)
  obtain ⟨K, hK⟩ := exists_nat_gt ((Fintype.card V : ℝ) / δ)
  have hKpos_r : (0 : ℝ) < (K : ℝ) :=
    lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hδ.le) hK
  have hKpos : 0 < K := Nat.cast_pos.mp hKpos_r
  obtain ⟨v, hv⟩ := hstep K hKpos
  have hv_ge : δ ≤ (k : ℝ) * outLoad D w v - reachLeLoad D k w v := hv0_min v (Finset.mem_univ v)
  have hlt : (Fintype.card V : ℝ) / (K : ℝ) < δ := by
    rw [div_lt_iff₀ hKpos_r]
    have h1 := (div_lt_iff₀ hδ).mp hK
    linarith
  linarith

/-! ### Part 3: Submodular `Ψ_k` Functional & Exact Telescoping Identity -/

/-- Closed 1-step out-neighborhood `X⁺ = X ∪ N₁⁺(X)`. -/
def closedOut {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (X : Finset V) : Finset V :=
  X ∪ outImage D X

/-- Closed `j`-step reachability `X^{+j} = X ∪ R_{≤j}(X)`. -/
def closedReachLe {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (j : ℕ) (X : Finset V) : Finset V :=
  X ∪ reachLeSet D j X

/-- Submodular multi-step boundary functional `Ψ_k(X) = ∑_{j=1}^{k-1} |X^{+j} \ X|`.
    At `k = 2`, `Ψ_2(X) = |X⁺ \ X| = b(X)`. At `k = 3`, `Ψ_3(X) = |X⁺ \ X| + |X⁺⁺ \ X|`. -/
def psiQ {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (k : ℕ) (X : Finset V) : ℕ :=
  ∑ j ∈ Finset.Icc 1 (k - 1), (closedReachLe D j X \ X).card

lemma closedReachLe_one {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (X : Finset V) :
    closedReachLe D 1 X = closedOut D X := by
  classical
  ext x
  simp only [closedReachLe, closedOut, reachLeSet, outImage, Finset.mem_union,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (hx | ⟨t, ht, l, hl1, hl2, hw⟩)
    · exact Or.inl hx
    · have hl : l = 1 := by omega
      subst hl
      obtain ⟨y, hty, hyx⟩ := hw
      rw [hasWalk] at hyx; subst hyx
      exact Or.inr ⟨t, ht, hty⟩
  · rintro (hx | ⟨t, ht, htx⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨t, ht, 1, le_rfl, le_rfl, ⟨x, htx, rfl⟩⟩

lemma closedReachLe_closedOut {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (j : ℕ) (X : Finset V) :
    closedReachLe D j (closedOut D X) = closedReachLe D (j + 1) X := by
  classical
  ext x
  simp only [closedReachLe, closedOut, reachLeSet, outImage, Finset.mem_union,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ((hx | ⟨t, ht, htx⟩) | ⟨u, hu | ⟨t, ht, htu⟩, l, hl1, hl2, hw⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨t, ht, 1, le_rfl, by omega, ⟨x, htx, rfl⟩⟩
    · exact Or.inr ⟨u, hu, l, hl1, by omega, hw⟩
    · exact Or.inr ⟨t, ht, l + 1, by omega, by omega, ⟨u, htu, hw⟩⟩
  · rintro (hx | ⟨t, ht, l, hl1, hl2, hw⟩)
    · exact Or.inl (Or.inl hx)
    · cases l with
      | zero => omega
      | succ m =>
        obtain ⟨u, htu, hux⟩ := hw
        cases m with
        | zero =>
          rw [hasWalk] at hux; subst hux
          exact Or.inl (Or.inr ⟨t, ht, htu⟩)
        | succ m' =>
          exact Or.inr ⟨u, Or.inr ⟨t, ht, htu⟩, m' + 1, by omega, by omega, hux⟩

lemma closedReachLe_union {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (j : ℕ) (X Y : Finset V) :
    closedReachLe D j (X ∪ Y) = closedReachLe D j X ∪ closedReachLe D j Y := by
  classical
  ext x
  simp only [closedReachLe, reachLeSet, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ((hx | hx) | ⟨t, ht | ht, l, hl1, hl2, hw⟩)
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inl hx)
    · exact Or.inl (Or.inr ⟨t, ht, l, hl1, hl2, hw⟩)
    · exact Or.inr (Or.inr ⟨t, ht, l, hl1, hl2, hw⟩)
  · rintro ((hx | ⟨t, ht, hw⟩) | (hx | ⟨t, ht, hw⟩))
    · exact Or.inl (Or.inl hx)
    · exact Or.inr ⟨t, Or.inl ht, hw⟩
    · exact Or.inl (Or.inr hx)
    · exact Or.inr ⟨t, Or.inr ht, hw⟩

lemma closedReachLe_inter_subset {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (j : ℕ) (X Y : Finset V) :
    closedReachLe D j (X ∩ Y) ⊆ closedReachLe D j X ∩ closedReachLe D j Y := by
  classical
  intro x hx
  simp only [closedReachLe, reachLeSet, Finset.mem_inter, Finset.mem_union,
    Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with ⟨hxX, hxY⟩ | ⟨t, ⟨htX, htY⟩, hw⟩
  · exact ⟨Or.inl hxX, Or.inl hxY⟩
  · exact ⟨Or.inr ⟨t, htX, hw⟩, Or.inr ⟨t, htY, hw⟩⟩

/-- **Submodularity of `Ψ_k` (Every digraph `D`, every `k`):**
    `Ψ_k(X ∩ Y) + Ψ_k(X ∪ Y) ≤ Ψ_k(X) + Ψ_k(Y)`. -/
theorem psiQ_submodular {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (k : ℕ) (X Y : Finset V) :
    psiQ D k (X ∩ Y) + psiQ D k (X ∪ Y) ≤ psiQ D k X + psiQ D k Y := by
  classical
  unfold psiQ
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsubX : X ⊆ closedReachLe D j X := Finset.subset_union_left
  have hsubY : Y ⊆ closedReachLe D j Y := Finset.subset_union_left
  have hsubI : X ∩ Y ⊆ closedReachLe D j (X ∩ Y) := Finset.subset_union_left
  have hsubU : X ∪ Y ⊆ closedReachLe D j (X ∪ Y) := Finset.subset_union_left
  have h1 := Finset.card_sdiff_add_card_eq_card hsubX
  have h2 := Finset.card_sdiff_add_card_eq_card hsubY
  have h3 := Finset.card_sdiff_add_card_eq_card hsubI
  have h4 := Finset.card_sdiff_add_card_eq_card hsubU
  have hXY := Finset.card_union_add_card_inter X Y
  have hf := Finset.card_union_add_card_inter (closedReachLe D j X) (closedReachLe D j Y)
  have hle_inter := Finset.card_le_card (closedReachLe_inter_subset D j X Y)
  have h4' : (closedReachLe D j (X ∪ Y) \ (X ∪ Y)).card + (X ∪ Y).card =
      (closedReachLe D j X ∪ closedReachLe D j Y).card := by
    rw [← closedReachLe_union]; exact h4
  omega

/-- **Exact Integer Telescoping Identity for `Ψ_k` (Every digraph `D`, every `k ≥ 2`):**
    `Ψ_k(X⁺) + (k - 1) |X⁺ \ X| = Ψ_k(X) + |X^{+k} \ X⁺|`. -/
theorem psiQ_step_identity {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) {k : ℕ} (hk : 2 ≤ k) (X : Finset V) :
    psiQ D k (closedOut D X) + (k - 1) * (closedOut D X \ X).card =
      psiQ D k X + (closedReachLe D k X \ closedOut D X).card := by
  classical
  have hcard_Icc : (Finset.Icc 1 (k - 1)).card = k - 1 := by simp
  have hsum_X : psiQ D k X + (k - 1) * X.card =
      ∑ j ∈ Finset.Icc 1 (k - 1), (closedReachLe D j X).card := by
    unfold psiQ
    have hconst : (k - 1) * X.card = ∑ _j ∈ Finset.Icc 1 (k - 1), X.card := by
      rw [Finset.sum_const, hcard_Icc, smul_eq_mul]
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.card_sdiff_add_card_eq_card Finset.subset_union_left
  have hsum_Xp : psiQ D k (closedOut D X) + (k - 1) * (closedOut D X).card =
      ∑ j ∈ Finset.Icc 1 (k - 1), (closedReachLe D (j + 1) X).card := by
    unfold psiQ
    have hconst : (k - 1) * (closedOut D X).card =
        ∑ _j ∈ Finset.Icc 1 (k - 1), (closedOut D X).card := by
      rw [Finset.sum_const, hcard_Icc, smul_eq_mul]
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub_Xp : closedOut D X ⊆ closedReachLe D j (closedOut D X) := Finset.subset_union_left
    rw [Finset.card_sdiff_add_card_eq_card hsub_Xp, closedReachLe_closedOut]
  have htele : (∑ j ∈ Finset.Icc 1 (k - 1), (closedReachLe D (j + 1) X).card) +
      (closedReachLe D 1 X).card =
      (∑ j ∈ Finset.Icc 1 (k - 1), (closedReachLe D j X).card) +
      (closedReachLe D k X).card := by
    have hshift : (∑ j ∈ Finset.Icc 1 (k - 1), (closedReachLe D (j + 1) X).card) =
        ∑ j ∈ Finset.Icc 2 k, (closedReachLe D j X).card := by
      refine Finset.sum_bij (fun j _ => j + 1)
        (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun _ _ _ _ h => by omega)
        (fun j hj => ⟨j - 1, by simp only [Finset.mem_Icc] at hj ⊢; omega, by
          simp only [Finset.mem_Icc] at hj; omega⟩)
        (fun _ _ => rfl)
    rw [hshift]
    have hsplit1 : Finset.Icc 1 (k - 1) = insert 1 (Finset.Icc 2 (k - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1_not : 1 ∉ Finset.Icc 2 (k - 1) := by simp
    have hk_not : k ∉ Finset.Icc 2 (k - 1) := by simp; omega
    rw [hsplit1, hsplit2, Finset.sum_insert h1_not, Finset.sum_insert hk_not]
    omega
  rw [closedReachLe_one] at htele
  have hsub1 : X ⊆ closedOut D X := Finset.subset_union_left
  have hsub2 : closedOut D X ⊆ closedReachLe D k X := by
    rw [← closedReachLe_one]
    intro x hx
    simp only [closedReachLe, reachLeSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx ⊢
    rcases hx with hx | ⟨t, ht, l, hl1, hl2, hw⟩
    · exact Or.inl hx
    · exact Or.inr ⟨t, ht, l, hl1, by omega, hw⟩
  have hc1 := Finset.card_sdiff_add_card_eq_card hsub1
  have hc2 := Finset.card_sdiff_add_card_eq_card hsub2
  have hmul_c1 : (k - 1) * (closedOut D X \ X).card + (k - 1) * X.card =
      (k - 1) * (closedOut D X).card := by
    rw [← Nat.mul_add, hc1]
  omega

/-! ### Part 4: All-`q`, All-`k` Arc-Deletion & Reduction to Single Leaf `PsiQNoStrictDrop` -/

/-- **Generalized All-`q`, All-`k` `OAI`-Style Subset-Deficit Theorem (`k ≥ 2`):**
    In ANY arc-minimal `q`-free counterexample `r` to `KFoldSeymour k`
    (`∀ v, |R_{≤k}(v)| < k * |N₁⁺(v)|`), every subset `S` with nonempty out-boundary
    `E = N₁⁺(S) \ S` satisfies `|R_{≤k}(S) \ N₁⁺(S)| < (k - 1) * |N₁⁺(S) \ S|`. -/
theorem kFold_subsetDeficit_of_deletionMinimal {V : Type*} [Fintype V] [DecidableEq V]
    {q k : ℕ} (hk : 2 ≤ k) {r : V → V → Prop}
    (hfq : IsQFree r q)
    (hcounter : KFoldCounterexample k r)
    (hmin : ∀ s, (∀ x y, s x y → r x y) → IsQFree s q → KFoldCounterexample k s → arcCard r ≤ arcCard s)
    (S : Finset V) (hE : (outImage r S \ S).Nonempty) :
    (reachLeSet r k S \ outImage r S).card < (k - 1) * (outImage r S \ S).card := by
  classical
  let E := outImage r S \ S
  let I := outImage r S ∩ S
  let pot : Finset V → ℕ := fun T => ((T ∪ reachLeSet r (k - 1) T) \ I).card
  have hpot_empty : pot ∅ = 0 := by
    have h0 : reachLeSet r (k - 1) ∅ = ∅ := by ext x; simp [reachLeSet]
    simp [pot, h0]
  have hstep : ∀ T : Finset V, T ⊆ E → T ≠ E →
      ∃ Q : Finset V, Q.Nonempty ∧ Q ⊆ E \ T ∧ pot (T ∪ Q) < pot T + k * Q.card := by
    intro T hTE hTne
    let s : V → V → Prop := fun a b => r a b ∧ ¬ (a ∈ S ∧ b ∈ E \ T)
    have hs_walk : ∀ {l : ℕ} {a b : V}, hasWalk s l a b → hasWalk r l a b := by
      intro l; induction l with
      | zero => intro _ _ h; exact h
      | succ m ih => intro a b ⟨c, hac, hcb⟩; exact ⟨c, hac.1, ih hcb⟩
    have hs_qfree : IsQFree s q := fun l hl1 hl2 a hcyc => hfq l hl1 hl2 a (hs_walk hcyc)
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
    have hnotc : ¬ KFoldCounterexample k s := fun hc => not_lt_of_ge (hmin s (fun _ _ h => h.1) hs_qfree hc) hcard_lt
    unfold KFoldCounterexample at hnotc; push Not at hnotc
    obtain ⟨v, hv_good⟩ := hnotc
    have hreach_sub : reachLe s k v ⊆ reachLe r k v := by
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
      have hmul := Nat.mul_le_mul_left k hc1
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
    let C := (Q ∪ reachLeSet r (k - 1) Q) \ (I ∪ T ∪ reachLeSet r (k - 1) T)
    have hC_in_r : C ⊆ reachLe r k v := by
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
    have hwalk_cover : ∀ {l : ℕ} {a x : V}, 1 ≤ l → l ≤ k → a ∈ S → hasWalk s l a x →
        x ∈ I ∪ T ∪ reachLeSet r (k - 1) T := by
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
    have hC_disj : Disjoint C (reachLe s k v) := by
      refine Finset.disjoint_left.mpr fun x hxC hxs => ?_
      simp only [reachLe, Finset.mem_filter, Finset.mem_univ, true_and] at hxs
      obtain ⟨l, hl1, hl2, hw⟩ := hxs
      exact (Finset.mem_sdiff.mp hxC).2 (hwalk_cover hl1 hl2 hvS hw)
    have hC_card_le : C.card + (reachLe s k v).card ≤ (reachLe r k v).card := by
      rw [← Finset.card_union_of_disjoint hC_disj]
      exact Finset.card_le_card (Finset.union_subset hC_in_r hreach_sub)
    have hR_union : reachLeSet r (k - 1) (T ∪ Q) =
        reachLeSet r (k - 1) T ∪ reachLeSet r (k - 1) Q := by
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
      set A₁ := T ∪ reachLeSet r (k - 1) T
      set A₂ := Q ∪ reachLeSet r (k - 1) Q
      have hU : (T ∪ Q) ∪ reachLeSet r (k - 1) (T ∪ Q) = A₁ ∪ A₂ := by
        rw [hR_union]; dsimp only [A₁, A₂]
        ext x; simp only [Finset.mem_union]; tauto
      have hset : (A₁ ∪ A₂) \ I = (A₁ \ I) ∪ (A₂ \ (I ∪ A₁)) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        by_cases hx1 : x ∈ A₁ <;> by_cases hx2 : x ∈ A₂ <;> by_cases hxI : x ∈ I <;> simp [hx1, hx2, hxI]
      have hdisj' : Disjoint (A₁ \ I) (A₂ \ (I ∪ A₁)) := by
        refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp h1).1)
      have hC_eq : I ∪ T ∪ reachLeSet r (k - 1) T = I ∪ A₁ := by
        dsimp only [A₁]; exact Finset.union_assoc I T _
      rw [hU, hset, Finset.card_union_of_disjoint hdisj', hC_eq]
    have hv_bad := hcounter v
    refine ⟨Q, hQne, hQsub, ?_⟩
    rw [hpot_eq]
    have hmul_eq : k * (outImage s {v}).card + k * Q.card = k * (outImage r {v}).card := by
      rw [← Nat.mul_add, hout_card]
    omega
  have hpot_lt : pot E < k * E.card :=
    strict_deficit_of_augmentation_slope E hE k pot hpot_empty hstep
  have hterm : pot E = E.card + (reachLeSet r k S \ outImage r S).card := by
    dsimp only [pot]
    have hsplit : (E ∪ reachLeSet r (k - 1) E) \ I = E ∪ (reachLeSet r k S \ outImage r S) := by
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
            | succ n ih =>
              intro a _ haS ⟨b, hrab, hbx⟩ hnotout
              cases n with
              | zero =>
                rw [hasWalk] at hbx; subst hbx
                exact absurd (by simp [outImage]; exact ⟨a, haS, hrab⟩) hnotout
              | succ n' =>
                by_cases hbS : b ∈ S
                · obtain ⟨e, heE, l', hl'1, hl'2, hw'⟩ := ih (by omega) hbS hbx hnotout
                  exact ⟨e, heE, l', hl'1, by omega, hw'⟩
                · refine ⟨b, Finset.mem_sdiff.mpr ⟨by simp [outImage]; exact ⟨a, haS, hrab⟩, hbS⟩,
                    n' + 1, by omega, by omega, hbx⟩
          obtain ⟨e, heE, l', hl'1, hl'2, hw'⟩ := hex_exit hl1 hs₀S hwalk hxnotout
          exact ⟨e, heE, l', hl'1, by omega, hw'⟩
    have hdisjE : Disjoint E (reachLeSet r k S \ outImage r S) :=
      Finset.disjoint_left.mpr fun x hxE hxR =>
        (Finset.mem_sdiff.mp hxR).2 (Finset.mem_sdiff.mp hxE).1
    rw [hsplit, Finset.card_union_of_disjoint hdisjE]
  rw [hterm] at hpot_lt
  have hmul : k * E.card = E.card + (k - 1) * E.card := by
    conv_lhs => rw [show k = 1 + (k - 1) by omega]
    rw [Nat.add_mul, Nat.one_mul]
  dsimp only [E] at hpot_lt hmul
  omega

theorem kFold_subsetDeficit_of_arcMinimal {V : Type*} [Fintype V] [DecidableEq V]
    {q k : ℕ} (hk : 2 ≤ k) {r : V → V → Prop}
    (hfq : IsQFree r q)
    (hcounter : KFoldCounterexample k r)
    (hmin : KFoldArcMinimal q k r)
    (S : Finset V) (hE : (outImage r S \ S).Nonempty) :
    (reachLeSet r k S \ outImage r S).card < (k - 1) * (outImage r S \ S).card := by
  exact kFold_subsetDeficit_of_deletionMinimal hk hfq hcounter (fun s _ => hmin s) S hE

/-- **Single Purely Combinatorial Open Leaf (`PsiQNoStrictDrop q k`):**
    No finite `q`-free digraph `D` on `m ≥ 2` vertices satisfies `Ψ_k(X⁺) < Ψ_k(X)` for every
    nonempty proper subset `X ⊂neq univ` (which automatically forces strong connectivity!). -/
def PsiQNoStrictDrop (q k : ℕ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ (D : Fin m → Fin m → Prop), IsQFree D q →
    ¬ (∀ X : Finset (Fin m), X.Nonempty → X ≠ Finset.univ →
        psiQ D k (closedOut D X) < psiQ D k X)

/-- It suffices to test subgraphs of the input. Vertices and arcs may both
be discarded, so the inclusion of the surviving arcs is one-way. -/
theorem kFoldSeymour_of_noDrop_subgraphs {q k : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k) :
    ∀ m : ℕ, 1 ≤ m → ∀ (D : Fin m → Fin m → Prop), IsQFree D q →
      (∀ n : ℕ, 2 ≤ n → ∀ (E : Fin n → Fin n → Prop), IsQFree E q →
        ∀ f : Fin n ↪ Fin m, (∀ x y, E x y → D (f x) (f y)) →
        ¬ (∀ X : Finset (Fin n), X.Nonempty → X ≠ Finset.univ →
          psiQ E k (closedOut E X) < psiQ E k X)) → KFoldSeymour k D := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm D hfq hLeaf
    by_contra hnot
    -- Collect all q-free counterexample relations on `Fin m` encoded as Bool matrices
    let decRel : (Fin m → Fin m → Bool) → (Fin m → Fin m → Prop) :=
      fun B a b => B a b = true
    let cands : Finset (Fin m → Fin m → Bool) :=
      Finset.univ.filter fun B => IsQFree (decRel B) q ∧ KFoldCounterexample k (decRel B) ∧
        ∀ x y, decRel B x y → D x y
    have hD_counter : KFoldCounterexample k D := by
      intro v; by_contra hge; exact hnot ⟨v, by omega⟩
    let B0 : Fin m → Fin m → Bool := fun a b => decide (D a b)
    have hB0_eq : decRel B0 = D := by
      funext a b; simp [decRel, B0]
    have hcands_ne : cands.Nonempty :=
      ⟨B0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB0_eq ▸ hfq, hB0_eq ▸ hD_counter,
        fun x y h => by rwa [hB0_eq] at h⟩⟩
    obtain ⟨Bmin, hBmin_mem, hBmin_le⟩ :=
      Finset.exists_min_image cands (fun B => arcCard (decRel B)) hcands_ne
    set r : Fin m → Fin m → Prop := decRel Bmin
    have hr_qfree : IsQFree r q := (Finset.mem_filter.mp hBmin_mem).2.1
    have hr_counter : KFoldCounterexample k r := (Finset.mem_filter.mp hBmin_mem).2.2.1
    have hr_sub : ∀ x y, r x y → D x y := (Finset.mem_filter.mp hBmin_mem).2.2.2
    have hr_min : ∀ s, (∀ x y, s x y → r x y) → IsQFree s q → KFoldCounterexample k s → arcCard r ≤ arcCard s := by
      intro s hs_sub hs_q hs_c
      let Bs : Fin m → Fin m → Bool := fun a b => decide (s a b)
      have hBs_eq : decRel Bs = s := by funext a b; simp [decRel, Bs]
      have hBs_mem : Bs ∈ cands :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBs_eq ▸ hs_q, hBs_eq ▸ hs_c,
          fun x y h => hr_sub x y (hs_sub x y (by rwa [hBs_eq] at h))⟩
      simpa [r, hBs_eq] using hBmin_le Bs hBs_mem
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by omega
      subst hm1
      have hbad := hr_counter ⟨0, by omega⟩
      have hout0 : outImage r {⟨0, by omega⟩} = ∅ := by
        ext x
        simp only [outImage, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨a, rfl, hax⟩
        have hx0 : x = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hx0] at hax
        exact hr_qfree 1 le_rfl hq ⟨0, by omega⟩ ⟨⟨0, by omega⟩, hax, rfl⟩
      rw [hout0] at hbad
      simp at hbad
    -- Strong connectivity of `r` by vertex-minimality (`ih` on `X.card < m`)
    have hstrong : ∀ X : Finset (Fin m), X.Nonempty → X ≠ Finset.univ →
        (outImage r X \ X).Nonempty := by
      intro X hXne hXuniv
      by_contra hnoE
      rw [Finset.not_nonempty_iff_eq_empty] at hnoE
      have hclosed : outImage r X ⊆ X := Finset.sdiff_eq_empty_iff_subset.mp hnoE
      have hstep_X : ∀ a ∈ X, ∀ b, r a b → b ∈ X := fun a ha b hab =>
        hclosed (by simp [outImage]; exact ⟨a, ha, hab⟩)
      have hwalk_X : ∀ {l : ℕ} {a b : Fin m}, a ∈ X → hasWalk r l a b → b ∈ X := by
        intro l; induction l with
        | zero => intro a b ha h; rw [hasWalk] at h; subst h; exact ha
        | succ l' ihl => intro a b ha ⟨c, hac, hcb⟩; exact ihl (hstep_X a ha c hac) hcb
      set m' := X.card
      have hm'_pos : 1 ≤ m' := Finset.card_pos.mpr hXne
      have hm'_lt : m' < m := by
        have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hXuniv)
        simpa [m'] using hlt
      let eX : {v : Fin m // v ∈ X} ≃ Fin m' :=
        (Fintype.equivFin {v : Fin m // v ∈ X}).trans (finCongr (Fintype.card_coe X))
      let rX : Fin m' → Fin m' → Prop := fun a b => r (eX.symm a).1 (eX.symm b).1
      have hwalk_to : ∀ {l : ℕ} {a b : Fin m'}, hasWalk rX l a b →
          hasWalk r l (eX.symm a).1 (eX.symm b).1 := by
        intro l; induction l with
        | zero => intro a b h; rw [hasWalk] at h ⊢; subst h; rfl
        | succ l' ihl => intro a b ⟨c, hac, hcb⟩; exact ⟨(eX.symm c).1, hac, ihl hcb⟩
      have hwalk_from : ∀ {l : ℕ} {a b : {v : Fin m // v ∈ X}}, hasWalk r l a.1 b.1 →
          hasWalk rX l (eX a) (eX b) := by
        intro l; induction l with
        | zero =>
          intro a b h; rw [hasWalk] at h ⊢
          exact congrArg eX (Subtype.ext h)
        | succ l' ihl =>
          intro a b ⟨c, hac, hcb⟩
          let cx : {v : Fin m // v ∈ X} := ⟨c, hstep_X a.1 a.2 c hac⟩
          refine ⟨eX cx, ?_, ihl hcb⟩
          change r (eX.symm (eX a)).1 (eX.symm (eX cx)).1
          simpa [eX.symm_apply_apply, cx] using hac
      have hrX_qfree : IsQFree rX q := fun l hl1 hl2 a hcyc =>
        hr_qfree l hl1 hl2 (eX.symm a).1 (hwalk_to hcyc)
      let inc : Fin m' ↪ Fin m :=
        ⟨fun y => (eX.symm y).1, fun _ _ h => eX.symm.injective (Subtype.ext h)⟩
      obtain ⟨v0, hv0⟩ := ih m' hm'_lt hm'_pos rX hrX_qfree
        (fun n hn E he f sub => hLeaf n hn E he (f.trans inc)
          (fun x y h => hr_sub _ _ (sub x y h)))
      let x0 : {v : Fin m // v ∈ X} := eX.symm v0
      have hout_eq : (outImage rX {v0}).card = (outImage r {x0.1}).card := by
        refine Finset.card_bij (fun b _ => (eX.symm b).1) (fun b hb => ?_)
          (fun b₁ _ b₂ _ h => eX.symm.injective (Subtype.ext h))
          (fun y hy => ?_)
        · simp only [outImage, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton] at hb ⊢
          obtain ⟨a, rfl, hab⟩ := hb
          exact ⟨x0.1, rfl, hab⟩
        · simp only [outImage, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton] at hy
          obtain ⟨a, ha, hay⟩ := hy
          rw [ha] at hay
          let yx : {v : Fin m // v ∈ X} := ⟨y, hstep_X x0.1 x0.2 y hay⟩
          refine ⟨eX yx, ?_, by simp [yx]⟩
          simp only [outImage, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨v0, rfl, ?_⟩
          change r (eX.symm v0).1 (eX.symm (eX yx)).1
          simpa [x0, yx] using hay
      have hreach_eq : (reachLe rX k v0).card = (reachLe r k x0.1).card := by
        refine Finset.card_bij (fun b _ => (eX.symm b).1) (fun b hb => ?_)
          (fun b₁ _ b₂ _ h => eX.symm.injective (Subtype.ext h))
          (fun y hy => ?_)
        · simp only [reachLe, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          obtain ⟨l, hl1, hl2, hw⟩ := hb
          exact ⟨l, hl1, hl2, hwalk_to hw⟩
        · simp only [reachLe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          obtain ⟨l, hl1, hl2, hw⟩ := hy
          let yx : {v : Fin m // v ∈ X} := ⟨y, hwalk_X x0.2 hw⟩
          refine ⟨eX yx, ?_, by simp [yx]⟩
          simp only [reachLe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨l, hl1, hl2, by simpa [x0, eX.apply_symm_apply] using hwalk_from (a := x0) (b := yx) hw⟩
      rw [hout_eq, hreach_eq] at hv0
      have hbad := hr_counter x0.1
      omega
    -- Apply `hLeaf` to `(r, hr_qfree)` via `kFold_subsetDeficit_of_arcMinimal` + `psiQ_step_identity`
    refine hLeaf m hm2 r hr_qfree (Function.Embedding.refl _) hr_sub fun X hXne hXuniv => ?_
    have hEne : (outImage r X \ X).Nonempty := hstrong X hXne hXuniv
    have hdef := kFold_subsetDeficit_of_deletionMinimal hk hr_qfree hr_counter hr_min X hEne
    have htele := psiQ_step_identity r hk X
    have hE_eq : closedOut r X \ X = outImage r X \ X := by
      ext x; simp only [closedOut, Finset.mem_sdiff, Finset.mem_union]; tauto
    have hR_sub : closedReachLe r k X \ closedOut r X ⊆ reachLeSet r k X \ outImage r X := by
      intro x hx
      simp only [closedReachLe, closedOut, Finset.mem_sdiff, Finset.mem_union] at hx ⊢
      tauto
    have hR_le := Finset.card_le_card hR_sub
    rw [hE_eq] at htele
    omega

/-- **Half 1 Master Reduction `PsiQNoStrictDrop q k` ⇒ `KFoldSeymour k` on all `q`-free digraphs
    (`q ≥ 1, k ≥ 2`):** Extracts a `(vertex, arc)`-minimal counterexample, proves strong
    connectivity from vertex-minimality, and applies `kFold_subsetDeficit_of_arcMinimal` +
    `psiQ_step_identity` to obtain strict `Ψ_k(X⁺) < Ψ_k(X)` on every nonempty proper subset `X`! -/
theorem kFoldSeymour_of_psiQNoStrictDrop {q k : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k)
    (hLeaf : PsiQNoStrictDrop q k) :
    ∀ m : ℕ, 1 ≤ m → ∀ (D : Fin m → Fin m → Prop), IsQFree D q → KFoldSeymour k D := by
  intro m hm D hfq
  exact kFoldSeymour_of_noDrop_subgraphs hq hk m hm D hfq
    (fun n hn E he _ _ => hLeaf n hn E he)

/-- **SINGLE-LEAF DIRECT CLOSURE OF FIXED-`q` `CH(q)` (`q ≥ 2`):**
    Proving `PsiQNoStrictDrop q q` proves **FULL LITERAL `CaccettaHaggkvistFixedQ q`**! -/
theorem literal_CH_fixedQ_of_psiQNoStrictDrop {q : ℕ} (hq : 2 ≤ q)
    (hLeaf : PsiQNoStrictDrop q q) :
    CaccettaHaggkvistFixedQ q :=
  literal_CH_fixedQ_of_allQFoldSeymour (kFoldSeymour_of_psiQNoStrictDrop (by omega) hq hLeaf)

/-- **SINGLE-LEAF DIRECT CLOSURE OF FULL ALL-`q` `CH`:**
    Proving `PsiQNoStrictDrop q q` for all `q ≥ 3` proves **FULL LITERAL `CH.CaccettaHaggkvistConjecture`**! -/
theorem literal_CH_of_psiQNoStrictDrop
    (hLeaf : ∀ q : ℕ, 3 ≤ q → PsiQNoStrictDrop q q) :
    CH.CaccettaHaggkvistConjecture :=
  literal_CH_of_allQFoldSeymour fun q m hq hm D hfq =>
    kFoldSeymour_of_psiQNoStrictDrop (by omega) (by omega) (hLeaf q hq) m hm D hfq

end

end LeanCH.DirectCapstone
