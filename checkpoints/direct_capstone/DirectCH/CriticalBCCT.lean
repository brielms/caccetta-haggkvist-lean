import checkpoints.direct_capstone.DirectCH.CriticalCore
import checkpoints.direct_capstone.DirectCH.OrientedClosure

/-! # Weighted BCCT Non-Saturation on `PurePSDCriticalObstruction 3 m`, All-`q` `R⁺` Girth Preservation, & Mixed-Neighborhood `CH(3)` Bridge

Connects the weighted Bourneuf–Charbit–Coulomb–Thomassé (BCCT) residual contraction theorem
(`OrientedClosure.weighted_bcct_contraction`) directly to `PurePSDCriticalObstruction 3 m`
and formalizes three clean structural results:

1. **All-`q` Girth Preservation of the BCCT Residual Expansion (`residualPlus_isQFree`):**
   For EVERY `q ≥ 2` and EVERY `q`-free extension `H ⊇ G`, the strict residual-expansion
   relation `RPlus G H u v := v ≠ u ∧ v ∈ plusG G (residualSet G H u)` is STILL a `q`-free
   extension of `G`!
2. **Exact Non-Saturation Obstruction on EVERY `PurePSDCriticalObstruction 3 m`:**
   - `PurePSDCriticalObstruction.residual_self_eq_singleton` (all `q ≥ 3`): `R_v(G, G) = {v}`,
     so `phiW_residual G G w = wᵀ A w`.
   - `PurePSDCriticalObstruction.phiW_self_eq_secondN` & `expW_add_nonNeighbors_q3`:
     at `q = 3`, `phiW G G w = wᵀ N₂ w = wᵀ E w`, and adding any `S ⊆ E(u)` to `closedOutN G u`
     changes `expW G w` by **exactly** `w(N⁺(S) ∩ N⁻(u)) - w(S)`.
   - `PurePSDCriticalObstruction.not_isWSaturated_q3`: combining `weighted_bcct_contraction`
     with `strict_asymmetry_and_conjE_violation_q3` proves `¬ IsWSaturated P.adj P.adj P.w`
     unconditionally!
   - `PurePSDCriticalObstruction.exists_nonSaturation_cut_q3` & `exists_nonSaturation_cut_rev_q3`:
     unconditionally extracts a vertex `u` and nonempty `S ⊆ E(u)` with `w(N⁺(S) ∩ N⁻(u)) < w(S)`,
     and dually `v` and nonempty `T ⊆ E(v)` with `r(N⁻(T) ∩ N⁺(v)) < r(T)`, strictly separating
     `PurePSDCriticalObstruction 3 m` from both `C_{3r+1}` and `(1 + ε) C_{3r+1}`.
   - `PurePSDCriticalObstruction.exists_strict_minimizing_extension_q3`: extracts a strict
     `w`-saturated oriented supergraph `H* ⊃neq P.adj` with
     `phiW_residual G H* w ≤ phiW G H* w < wᵀ N₂ w < (q₀ - 2) wᵀ A w`.
3. **Pure Oriented-Graph Mixed-Neighborhood Bridge (`M1 → CH(3)`):**
   `literal_CH3_of_mixed_neighborhood_bound` and `literal_CH3_of_weighted_mixed_neighborhood`:
   proving `∃ v, d⁻(v) + d⁺⁺(v) ≥ 2 d⁺(v)` (or its weighted form) for all oriented graphs
   immediately closes literal `CH(3)`.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset
open OrientedClosure

noncomputable section

/-! ### Part 1: All-`q` Girth Preservation of the BCCT Residual Expansion `R⁺` -/

/-- Strict residual-expansion relation `R⁺(G, H)`: `u → v` iff `v ≠ u` and `v ∈ (R_u)^+`. -/
def residualPlus {V : Type*} [Fintype V] [DecidableEq V]
    (G H : V → V → Prop) [DecidableRel G] [DecidableRel H] (u v : V) : Prop :=
  v ≠ u ∧ v ∈ plusG G (residualSet G H u)

/-- Helper: every reflexive-step walk `u = v ∨ H u v` of length `k` compresses to a strict
    `H`-walk of length `l ≤ k`. -/
private lemma exists_strict_walk_of_refl_walk {V : Type*} {H : V → V → Prop} :
    ∀ (k : ℕ) (a b : V), hasWalk (fun x y => x = y ∨ H x y) k a b →
      ∃ l : ℕ, l ≤ k ∧ hasWalk H l a b := by
  intro k
  induction k with
  | zero =>
    intro a b h
    exact ⟨0, le_rfl, h⟩
  | succ k ih =>
    intro a b ⟨c, hac, hcb⟩
    obtain ⟨l, hlk, hl⟩ := ih c b hcb
    rcases hac with rfl | hHac
    · exact ⟨l, by omega, hl⟩
    · exact ⟨l + 1, by omega, ⟨c, hHac, hl⟩⟩

/-- Helper: extracting a strict step from a reflexive-step closed walk containing at least one
    non-constant step yields a strict closed `H`-walk of length `1 ≤ l ≤ k`. -/
private lemma exists_strict_cycle_of_refl_cycle {V : Type*} {H : V → V → Prop} :
    ∀ (k : ℕ) (a b : V), hasWalk (fun x y => x = y ∨ H x y) k a b →
      (a ≠ b → ∃ l : ℕ, 1 ≤ l ∧ l ≤ k ∧ hasWalk H l a b) := by
  intro k a b hw hab
  obtain ⟨l, hlk, hl⟩ := exists_strict_walk_of_refl_walk k a b hw
  have hl1 : 1 ≤ l := by
    by_contra h0
    have hlz : l = 0 := by omega
    subst hlz
    exact hab hl
  exact ⟨l, hl1, hlk, hl⟩

/-- Every vertex belongs to its own BCCT residual set `v ∈ R_v` whenever `G ⊆ H`. -/
lemma self_mem_residualSet {V : Type*} [Fintype V] [DecidableEq V]
    {G H : V → V → Prop} [DecidableRel G] [DecidableRel H]
    (hGH : ∀ u v, G u v → H u v) (v : V) :
    v ∈ residualSet G H v := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
  simp only [closedInN, Finset.mem_insert, mem_inN] at hu
  simp only [closedOutN, Finset.mem_insert, mem_outN]
  rcases hu with rfl | hGuv
  · exact Or.inl rfl
  · exact Or.inr (hGH u v hGuv)

/-- `residualPlus G H` extends `G` whenever `H` is an oriented extension of `G`. -/
theorem residualPlus_extends {V : Type*} [Fintype V] [DecidableEq V]
    {G H : V → V → Prop} [DecidableRel G] [DecidableRel H]
    (hExt : IsExtension G H) :
    ∀ u v : V, G u v → residualPlus G H u v := by
  intro u v hGuv
  refine ⟨fun hvu => by subst hvu; exact hExt.1.1 v (hExt.2 v v hGuv), ?_⟩
  simp only [plusG, Finset.mem_union, Finset.mem_biUnion, mem_outN]
  exact Or.inr ⟨u, self_mem_residualSet hExt.2 u, hGuv⟩

/-- **All-`q` Girth Preservation of `R⁺` (`residualPlus_isQFree`):**
    For EVERY `q ≥ 2` and EVERY `q`-free extension `H ⊇ G`, `residualPlus G H` is ALSO `q`-free!
    In particular, `residualPlus G H` is a `q`-free extension of `G`. -/
theorem residualPlus_isQFree {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (hq : 2 ≤ q)
    {G H : V → V → Prop} [DecidableRel G] [DecidableRel H]
    (hGH : ∀ u v, G u v → H u v) (hfree : IsQFree H q) :
    IsQFree (residualPlus G H) q := by
  have hirr : ∀ u : V, ¬ H u u := isQFree_irrefl (by omega) hfree
  have hasym : ∀ u v : V, H u v → ¬ H v u := fun _ _ => isQFree_asym hq hfree
  -- Step 1: Every `R⁺`-edge `u → v` has a witness `x ∈ R_u` with `x ∈ N⁻_G[v]`
  have hstep : ∀ u v : V, residualPlus G H u v →
      ∃ x : V, x ∈ residualSet G H u ∧ (x = v ∨ G x v) := by
    intro u v ⟨_, hv_plus⟩
    simp only [plusG, Finset.mem_union, Finset.mem_biUnion, mem_outN] at hv_plus
    rcases hv_plus with hvR | ⟨x, hxR, hGxv⟩
    · exact ⟨v, hvR, Or.inl rfl⟩
    · exact ⟨x, hxR, Or.inr hGxv⟩
  -- Step 2: If `x ∈ N⁻_G[v]` and `y ∈ R_v`, then `x = y ∨ H x y`
  have hchain : ∀ x v y : V, (x = v ∨ G x v) → y ∈ residualSet G H v → (x = y ∨ H x y) := by
    intro x v y hxv hyR
    have hx_in : x ∈ closedInN G v := by
      simp only [closedInN, Finset.mem_insert, mem_inN]
      exact hxv
    have hy_out : y ∈ closedOutN H x := (Finset.mem_filter.mp hyR).2 x hx_in
    simp only [closedOutN, Finset.mem_insert, mem_outN] at hy_out
    rcases hy_out with rfl | hHxy
    · exact Or.inl rfl
    · exact Or.inr hHxy
  -- Step 3: Lift any `R⁺`-walk `u →^k w` to a witness `x_start ∈ R_u` and `x_end ∈ N⁻_G[w]`
  -- connected by a reflexive-`H`-walk of length `k - 1` (for `k ≥ 1`)
  have hwalk_lift : ∀ (k : ℕ) (u w : V), 1 ≤ k → hasWalk (residualPlus G H) k u w →
      ∃ x y : V, x ∈ residualSet G H u ∧ (y = w ∨ G y w) ∧
        hasWalk (fun a b => a = b ∨ H a b) (k - 1) x y ∧
        (x = y → ∃ v : V, residualPlus G H u v ∧ x ∈ residualSet G H u ∧ (x = v ∨ G x v) ∧
          (x = w ∨ H x w)) := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ k ih =>
      intro u w _ ⟨v, huv, hvw⟩
      obtain ⟨x, hxR, hxv⟩ := hstep u v huv
      cases k with
      | zero =>
        have hvw_eq : v = w := hvw
        subst hvw_eq
        refine ⟨x, x, hxR, hxv, rfl, fun _ => ⟨v, huv, hxR, hxv, ?_⟩⟩
        rcases hxv with rfl | hGxv
        · exact Or.inl rfl
        · exact Or.inr (hGH x v hGxv)
      | succ k' =>
        obtain ⟨x', y, hx'R, hyw, hpath, _⟩ := ih v w (by omega) hvw
        have hxx' : x = x' ∨ H x x' := hchain x v x' hxv hx'R
        refine ⟨x, y, hxR, hyw, ⟨x', hxx', hpath⟩, fun hxy => ?_⟩
        subst hxy
        -- `x = y`, so `x →_refl x' →_refl^{k'} x`; wait, we only need `x = y` case via direct `v`!
        refine ⟨v, huv, hxR, hxv, ?_⟩
        rcases hyw with rfl | hGyw
        · exact Or.inl rfl
        · exact Or.inr (hGH x w hGyw)
  -- Now refute any `R⁺`-cycle of length `1 ≤ k ≤ q`
  intro k hk1 hkq u hcyc
  -- Unpack first step `u → v` and remaining `k - 1` steps `v →^{k-1} u`
  cases k with
  | zero => omega
  | succ k' =>
    obtain ⟨v, huv, hvu⟩ := hcyc
    cases k' with
    | zero =>
      -- `k = 1`: `v = u` contradicts `huv.1 : v ≠ u`
      exact huv.1 hvu
    | succ k'' =>
      -- `k = k'' + 2 ≥ 2`: extract witness `x ∈ R_u` for `u → v`, and `y` at end of `v →^{k''+1} u`
      obtain ⟨x, hxR, hxv⟩ := hstep u v huv
      obtain ⟨x', y, hx'R, hyu, hpath, _⟩ := hwalk_lift (k'' + 1) v u (by omega) hvu
      have hxx' : x = x' ∨ H x x' := hchain x v x' hxv hx'R
      have hyx : y = x ∨ H y x := hchain y u x hyu hxR
      -- Closed reflexive-`H` walk `x →_refl x' →_refl^{k''} y →_refl x` of length `k'' + 2 = k ≤ q`
      by_cases hxy : x = y
      · subst hxy
        -- Check whether `x = x'`
        by_cases hxx'_eq : x = x'
        · subst hxx'_eq
          -- Wait: if `x = u`, then `u ∈ N⁻_G[v]` vs `v ∈ R_u`? No! Check `x ∈ R_u` and `x ∈ N⁻_G[u]`!
          -- `x ∈ R_u → x ∈ closedOutN H u`, AND `hyu : x = u ∨ G x u → u ∈ closedOutN H x`!
          have hx_out_u : x ∈ closedOutN H u :=
            (Finset.mem_filter.mp hxR).2 u (by simp [closedInN])
          have hxu : x = u := by
            simp only [closedOutN, Finset.mem_insert, mem_outN] at hx_out_u
            rcases hx_out_u with rfl | hHux
            · rfl
            · rcases hyu with rfl | hGxu
              · exact absurd hHux (hirr x)
              · exact absurd (hGH x u hGxu) (hasym u x hHux)
          subst hxu
          -- Similarly `x = x' ∈ R_v → x ∈ closedOutN H v`, AND `hxv : x = v ∨ G x v → v ∈ closedOutN H x`!
          have hx_out_v : x ∈ closedOutN H v :=
            (Finset.mem_filter.mp hx'R).2 v (by simp [closedInN])
          have hxv_eq : x = v := by
            simp only [closedOutN, Finset.mem_insert, mem_outN] at hx_out_v
            rcases hx_out_v with rfl | hHvx
            · rfl
            · rcases hxv with rfl | hGxv
              · exact absurd hHvx (hirr x)
              · exact absurd (hGH x v hGxv) (hasym v x hHvx)
          exact huv.1 hxv_eq.symm
        · -- `x ≠ x'`, so `H x x'`, and `hpath` compresses `x' →^* x` to `hasWalk H l x' x` (`l ≤ k''`)
          have hHxx' : H x x' := hxx'.resolve_left hxx'_eq
          obtain ⟨l, hlk, hl⟩ := exists_strict_walk_of_refl_walk k'' x' x hpath
          exact hfree (l + 1) (by omega) (by omega) x ⟨x', hHxx', hl⟩
      · -- `x ≠ y`, so `hyx` is strict `H y x`, and `x →_refl x' →_refl^{k''} y` compresses to `hasWalk H l x y` (`l ≤ k'' + 1`)
        have hHyx : H y x := hyx.resolve_left (Ne.symm hxy)
        obtain ⟨l, hlk, hl⟩ := exists_strict_walk_of_refl_walk (k'' + 1) x y ⟨x', hxx', hpath⟩
        exact hfree (l + 1) (by omega) (by omega) y ⟨x, hHyx, hl⟩

/-! ### Part 2: Exact Weighted-BCCT Non-Saturation Obstruction on `PurePSDCriticalObstruction 3 m` -/

/-- **All-`q` Singleton Residual Set (`R_v(G, G) = {v}`):**
    On EVERY `PurePSDCriticalObstruction q m` (`q ≥ 3`), no-in-domination (`not_inN_subset`)
    forces the BCCT self-residual set to be a singleton `residualSet P.adj P.adj v = {v}`. -/
theorem PurePSDCriticalObstruction.residual_self_eq_singleton {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (v : Fin m) :
    let _ := P.decAdj
    residualSet P.adj P.adj v = {v} := by
  let _ := P.decAdj
  dsimp only
  have hq3 : 3 ≤ q := P.hq
  have hasym : ∀ a b : Fin m, P.adj a b → ¬ P.adj b a := fun _ _ => isQFree_asym (by omega) P.hfree
  ext x
  simp only [Finset.mem_singleton]
  constructor
  · intro hxR
    simp only [residualSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxR
    by_contra hxv
    have hx_v : x ∈ closedOutN P.adj v := hxR v (by simp [closedInN])
    simp only [closedOutN, Finset.mem_insert, mem_outN] at hx_v
    have hPvx : P.adj v x := hx_v.resolve_left hxv
    have hsub : inN P.adj v ⊆ inN P.adj x := by
      intro u hu
      have huv : P.adj u v := mem_inN.mp hu
      have hx_u : x ∈ closedOutN P.adj u := hxR u (by simp [closedInN, mem_inN, huv])
      simp only [closedOutN, Finset.mem_insert, mem_outN] at hx_u
      rcases hx_u with rfl | hPux
      · exact absurd huv (hasym v x hPvx)
      · exact mem_inN.mpr hPux
    exact P.not_inN_subset (Ne.symm hxv) hsub
  · rintro rfl
    exact self_mem_residualSet (fun _ _ h => h) x

/-- **Exact Self-Residual Energy (`Φ_w(R(G, G)) = wᵀ A w`, All `q ≥ 3`):** -/
theorem PurePSDCriticalObstruction.phiW_residual_self_eq {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) :
    let _ := P.decAdj
    phiW_residual P.adj P.adj P.w =
      ∑ v : Fin m, P.w v * matVec (adjMat P.adj) P.w v := by
  let _ := P.decAdj
  dsimp only
  have hirr : ∀ v : Fin m, ¬ P.adj v v := isQFree_irrefl (by have := P.hq; omega) P.hfree
  unfold phiW_residual
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [P.residual_self_eq_singleton v, matVec_adjMat_eq_outN]
  congr 1
  unfold expW
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [Finset.mem_sdiff, plusG, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_singleton, mem_outN]
  constructor
  · rintro ⟨rfl | ⟨x, rfl, hxy⟩, hne⟩
    · exact absurd rfl hne
    · exact hxy
  · intro hvy
    exact ⟨Or.inr ⟨v, rfl, hvy⟩, fun h => hirr v (h ▸ hvy)⟩

/-- For EVERY oriented graph `G`, `plusG G (closedOutN G v) \ closedOutN G v` equals
    `OAI.SeymourSecondNeighborhood.secondNeighbors G v`. -/
lemma plusG_closedOutN_sdiff_eq_secondNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : V → V → Prop) [DecidableRel G] (v : V) :
    plusG G (closedOutN G v) \ closedOutN G v =
      OAI.SeymourSecondNeighborhood.secondNeighbors G v := by
  classical
  ext y
  simp only [Finset.mem_sdiff, plusG, closedOutN, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_insert, mem_outN, OAI.SeymourSecondNeighborhood.mem_secondNeighbors]
  constructor
  · rintro ⟨(hyv | hGvy) | ⟨x, rfl | hGvx, hGxy⟩, hnot⟩
    · exact absurd (Or.inl hyv) hnot
    · exact absurd (Or.inr hGvy) hnot
    · exact absurd (Or.inr hGxy) hnot
    · push Not at hnot
      exact ⟨hnot.1, hnot.2, ⟨x, hGvx, hGxy⟩⟩
  · rintro ⟨hyv, hnotGvy, ⟨x, hGvx, hGxy⟩⟩
    exact ⟨Or.inr ⟨x, Or.inr hGvx, hGxy⟩, fun h => h.elim hyv hnotGvy⟩

/-- **Exact Self-Expansion Identity (`Φ_w(G, G) = wᵀ N₂ w`):** -/
theorem phiW_self_eq_secondN {V : Type*} [Fintype V] [DecidableEq V]
    (G : V → V → Prop) [DecidableRel G] (w : V → ℝ) :
    phiW G G w =
      ∑ v : V, w v * ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors G v, w z := by
  unfold phiW expW
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [plusG_closedOutN_sdiff_eq_secondNeighbors]

/-- **Exact Non-Neighbor Complement Identity on `PurePSDCriticalObstruction 3 m`:**
    Because every non-edge has a mutual 2-path (`nonedge_mutual_dist2_at_q3`),
    `plusG P.adj (closedOutN P.adj u) = Finset.univ \ inN P.adj u` identically! -/
theorem PurePSDCriticalObstruction.plusG_closedOutN_eq_compl_inN_q3 {m : ℕ}
    (P : PurePSDCriticalObstruction 3 m) (u : Fin m) :
    let _ := P.decAdj
    plusG P.adj (closedOutN P.adj u) = Finset.univ \ inN P.adj u := by
  let _ := P.decAdj
  dsimp only
  have hirr : ∀ x : Fin m, ¬ P.adj x x := isQFree_irrefl (by decide : 1 ≤ 3) P.hfree
  have hasym : ∀ a b : Fin m, P.adj a b → ¬ P.adj b a := fun _ _ => isQFree_asym (by decide : 2 ≤ 3) P.hfree
  have hno3 : ∀ a b c : Fin m, P.adj a b → P.adj b c → ¬ P.adj c a :=
    fun _ _ _ => isQFree_no_tri (le_refl 3) P.hfree
  ext y
  simp only [plusG, closedOutN, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_sdiff, Finset.mem_univ, true_and, mem_outN, mem_inN]
  constructor
  · rintro ((heq | huy) | ⟨x, hxu | hux, hxy⟩) hyu
    · exact hirr u (heq ▸ hyu)
    · exact hasym u y huy hyu
    · exact hasym u y (hxu ▸ hxy) hyu
    · exact hno3 u x y hux hxy hyu
  · intro hnyu
    by_cases hyu : y = u
    · exact Or.inl (Or.inl hyu)
    · by_cases huy : P.adj u y
      · exact Or.inl (Or.inr huy)
      · obtain ⟨⟨z, huz, hzy⟩, _⟩ := P.nonedge_mutual_dist2_at_q3 (Ne.symm hyu) huy hnyu
        exact Or.inr ⟨z, Or.inr huz, hzy⟩

/-- **Exact Local Variation Formula (`expW` under Adding Any Non-Neighbor Subset `S ⊆ E(u)`):**
    On EVERY `PurePSDCriticalObstruction 3 m`, for every `u` and every subset `S` of non-neighbors
    of `u`,
    `expW P.adj P.w (closedOutN P.adj u ∪ S) - expW P.adj P.w (closedOutN P.adj u) =
      w(N⁺(S) ∩ N⁻(u)) - w(S)`. -/
theorem PurePSDCriticalObstruction.expW_union_nonNeighbors_q3 {m : ℕ}
    (P : PurePSDCriticalObstruction 3 m) (u : Fin m)
    (S : Finset (Fin m)) (hS : ∀ x ∈ S, x ≠ u ∧ ¬ P.adj u x ∧ ¬ P.adj x u) :
    let _ := P.decAdj
    expW P.adj P.w (closedOutN P.adj u ∪ S) - expW P.adj P.w (closedOutN P.adj u) =
      (∑ z ∈ S.biUnion (outN P.adj) ∩ inN P.adj u, P.w z) - ∑ x ∈ S, P.w x := by
  let _ := P.decAdj
  dsimp only
  let X : Finset (Fin m) := closedOutN P.adj u
  have hX_plus : plusG P.adj X = Finset.univ \ inN P.adj u :=
    P.plusG_closedOutN_eq_compl_inN_q3 u
  have hS_disj_X : Disjoint X S := by
    rw [Finset.disjoint_left]
    intro x hxX hxS
    have h := hS x hxS
    simp only [X, closedOutN, Finset.mem_insert, mem_outN] at hxX
    exact hxX.elim h.1 h.2.1
  have hS_sub_Xplus : S ⊆ plusG P.adj X := by
    rw [hX_plus]
    intro x hxS
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (hS x hxS).2.2 (mem_inN.mp h)⟩
  have hXS_plus : plusG P.adj (X ∪ S) = plusG P.adj X ∪ (S.biUnion (outN P.adj) ∩ inN P.adj u) := by
    ext y
    simp only [plusG, Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter, mem_outN, mem_inN]
    constructor
    · rintro ((hyX | hyS) | ⟨x, hxX | hxS, hxy⟩)
      · exact Or.inl (Or.inl hyX)
      · have h := hS_sub_Xplus hyS
        simp only [plusG, Finset.mem_union, Finset.mem_biUnion, mem_outN] at h
        exact Or.inl h
      · exact Or.inl (Or.inr ⟨x, hxX, hxy⟩)
      · by_cases hyu : P.adj y u
        · exact Or.inr ⟨⟨x, hxS, hxy⟩, hyu⟩
        · have hy_compl : y ∈ Finset.univ \ inN P.adj u :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hyu (mem_inN.mp h)⟩
          rw [← hX_plus] at hy_compl
          simp only [plusG, Finset.mem_union, Finset.mem_biUnion, mem_outN] at hy_compl
          exact Or.inl hy_compl
    · rintro ((hyX | ⟨x, hxX, hxy⟩) | ⟨⟨x, hxS, hxy⟩, _⟩)
      · exact Or.inl (Or.inl hyX)
      · exact Or.inr ⟨x, Or.inl hxX, hxy⟩
      · exact Or.inr ⟨x, Or.inr hxS, hxy⟩
  have hdisj_plus : Disjoint (plusG P.adj X) (S.biUnion (outN P.adj) ∩ inN P.adj u) := by
    rw [hX_plus, Finset.disjoint_left]
    intro y hy1 hy2
    exact (Finset.mem_sdiff.mp hy1).2 (Finset.mem_inter.mp hy2).2
  have hexp_sub : ∀ A : Finset (Fin m), expW P.adj P.w A =
      (∑ y ∈ plusG P.adj A, P.w y) - ∑ y ∈ A, P.w y := fun A => by
    unfold expW
    have h := Finset.sum_sdiff (f := P.w) (show A ⊆ plusG P.adj A from Finset.subset_union_left)
    linarith
  rw [hexp_sub (X ∪ S), hexp_sub X, hXS_plus, Finset.sum_union hdisj_plus, Finset.sum_union hS_disj_X]
  ring

/-- **Unconditional Weighted-BCCT Non-Saturation of `PurePSDCriticalObstruction 3 m`:**
    Every `PurePSDCriticalObstruction 3 m` is strictly NOT `w`-saturated (`¬ IsWSaturated P.adj P.adj P.w`). -/
theorem PurePSDCriticalObstruction.not_isWSaturated_q3 {m : ℕ}
    (P : PurePSDCriticalObstruction 3 m) :
    let _ := P.decAdj
    ¬ IsWSaturated P.adj P.adj P.w := by
  let _ := P.decAdj
  dsimp only
  intro hSat
  have hExt : IsExtension P.adj P.adj :=
    ⟨⟨isQFree_irrefl (by decide : 1 ≤ 3) P.hfree, fun _ _ => isQFree_asym (by decide : 2 ≤ 3) P.hfree⟩,
      fun _ _ h => h⟩
  have hbcct := weighted_bcct_contraction P.adj P.adj hExt P.w P.hw_pos hSat
  rw [P.phiW_residual_self_eq, phiW_self_eq_secondN] at hbcct
  obtain ⟨hturan, _, _, hconjE⟩ := P.strict_asymmetry_and_conjE_violation_q3
  have h1mS2_pos : 0 < 1 - ∑ u : Fin m, (P.w u) ^ 2 := by
    have hm4 : 4 ≤ m := by have := P.hm; omega
    have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hsum_sq : (∑ u : Fin m, (P.w u) ^ 2) < (∑ u : Fin m, P.w u) ^ 2 := by
      have hexp : (∑ u : Fin m, P.w u) ^ 2 = ∑ u : Fin m, ∑ v : Fin m, P.w u * P.w v := by
        rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
      rw [hexp]
      refine Finset.sum_lt_sum (fun u _ => ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
      · rw [sq]; exact Finset.single_le_sum (fun v _ => mul_nonneg (P.hw_pos u).le (P.hw_pos v).le)
          (Finset.mem_univ u)
      · rw [sq]
        have hsp := Finset.add_sum_erase Finset.univ (fun v => P.w ⟨0, by omega⟩ * P.w v)
          (Finset.mem_univ (⟨0, by omega⟩ : Fin m))
        have h1 : P.w ⟨0, by omega⟩ * P.w ⟨1, by omega⟩ ≤
            ∑ v ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), P.w ⟨0, by omega⟩ * P.w v :=
          Finset.single_le_sum (fun v _ => mul_nonneg (P.hw_pos _).le (P.hw_pos v).le)
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)
        have hpos : 0 < P.w ⟨0, by omega⟩ * P.w ⟨1, by omega⟩ :=
          mul_pos (P.hw_pos _) (P.hw_pos _)
        linarith
    rw [P.hw_sum, one_pow] at hsum_sq
    linarith
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have hq₀_lt3 : P.q₀ < 3 := by exact_mod_cast P.hq₀_lt
  have hwAw_pos : 0 < ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u := by nlinarith
  nlinarith

/-- **Unconditional Non-Saturation Cut on EVERY `PurePSDCriticalObstruction 3 m`:**
    There exists a vertex `u` and a nonempty subset `S ⊆ E(u)` of non-neighbors of `u` such that
    `w(N⁺(S) ∩ N⁻(u)) < w(S)`. -/
theorem PurePSDCriticalObstruction.exists_nonSaturation_cut_q3 {m : ℕ}
    (P : PurePSDCriticalObstruction 3 m) :
    let _ := P.decAdj
    ∃ u : Fin m, ∃ S : Finset (Fin m),
      S.Nonempty ∧
      (∀ x ∈ S, x ≠ u ∧ ¬ P.adj u x ∧ ¬ P.adj x u) ∧
      (∑ z ∈ S.biUnion (outN P.adj) ∩ inN P.adj u, P.w z) < ∑ x ∈ S, P.w x := by
  let _ := P.decAdj
  dsimp only
  have hnsat := P.not_isWSaturated_q3
  dsimp only at hnsat
  unfold IsWSaturated at hnsat
  push Not at hnsat
  obtain ⟨H, _, hExtH, hlt⟩ := hnsat
  -- Some vertex `u` must have strictly smaller `expW` in `H` than in `P.adj`
  have hex_u : ∃ u : Fin m, expW P.adj P.w (closedOutN H u) < expW P.adj P.w (closedOutN P.adj u) := by
    by_contra hall
    push Not at hall
    have hge : phiW P.adj P.adj P.w ≤ phiW P.adj H P.w :=
      Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hall u) (P.hw_pos u).le
    linarith
  obtain ⟨u, hu_lt⟩ := hex_u
  let S : Finset (Fin m) := outN H u \ outN P.adj u
  have hS_ne_prop : ∀ x ∈ S, x ≠ u ∧ ¬ P.adj u x ∧ ¬ P.adj x u := by
    intro x hxS
    obtain ⟨hxH, hxnotG⟩ := Finset.mem_sdiff.mp hxS
    have hHux : H u x := mem_outN.mp hxH
    have hnotGux : ¬ P.adj u x := fun h => hxnotG (mem_outN.mpr h)
    refine ⟨fun h => hExtH.1.1 u (h ▸ hHux), hnotGux, fun hGxu => hExtH.1.2 u x hHux (hExtH.2 x u hGxu)⟩
  have hclosed_eq : closedOutN H u = closedOutN P.adj u ∪ S := by
    ext x
    simp only [closedOutN, S, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, mem_outN]
    constructor
    · rintro (rfl | hHux)
      · exact Or.inl (Or.inl rfl)
      · by_cases hGux : P.adj u x
        · exact Or.inl (Or.inr hGux)
        · exact Or.inr ⟨hHux, hGux⟩
    · rintro ((rfl | hGux) | ⟨hHux, _⟩)
      · exact Or.inl rfl
      · exact Or.inr (hExtH.2 u x hGux)
      · exact Or.inr hHux
  have hS_nonempty : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.union_empty] at hclosed_eq
    rw [hclosed_eq] at hu_lt
    exact lt_irrefl _ hu_lt
  have hvar := P.expW_union_nonNeighbors_q3 u S hS_ne_prop
  dsimp only at hvar
  rw [← hclosed_eq] at hvar
  exact ⟨u, S, hS_nonempty, hS_ne_prop, by linarith⟩

/-- **Unconditional Dual Non-Saturation Cut on EVERY `PurePSDCriticalObstruction 3 m`:**
    By orientation reversal (`P.rev`), there exists `v` and nonempty `T ⊆ E(v)` such that
    `r(N⁻(T) ∩ N⁺(v)) < r(T)`. -/
theorem PurePSDCriticalObstruction.exists_nonSaturation_cut_rev_q3 {m : ℕ}
    (P : PurePSDCriticalObstruction 3 m) :
    let _ := P.decAdj
    ∃ v : Fin m, ∃ T : Finset (Fin m),
      T.Nonempty ∧
      (∀ x ∈ T, x ≠ v ∧ ¬ P.adj v x ∧ ¬ P.adj x v) ∧
      (∑ z ∈ T.biUnion (inN P.adj) ∩ outN P.adj v, P.r z) < ∑ x ∈ T, P.r x := by
  let _ := P.decAdj
  dsimp only
  let _ := P.rev.decAdj
  obtain ⟨v, T, hT_ne, hT_prop, hT_lt⟩ := P.rev.exists_nonSaturation_cut_q3
  refine ⟨v, T, hT_ne, fun x hx => ?_, ?_⟩
  · have h := hT_prop x hx
    exact ⟨h.1, h.2.2, h.2.1⟩
  · have hset : T.biUnion (outN P.rev.adj) ∩ inN P.rev.adj v =
        T.biUnion (inN P.adj) ∩ outN P.adj v := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_biUnion, mem_outN, mem_inN]
      rfl
    rw [hset] at hT_lt
    change (∑ z ∈ T.biUnion (inN P.adj) ∩ outN P.adj v, P.r z / P.t) <
      ∑ x ∈ T, P.r x / P.t at hT_lt
    rw [← Finset.sum_div, ← Finset.sum_div] at hT_lt
    exact (div_lt_div_iff_of_pos_right P.ht_pos).mp hT_lt

/-- **Strict `w`-Saturated Minimizing Oriented Extension on `PurePSDCriticalObstruction 3 m`:**
    Extracts an oriented supergraph `H* ⊃neq P.adj` that is `w`-saturated and satisfies
    `phiW_residual P.adj H* P.w ≤ phiW P.adj H* P.w < phiW P.adj P.adj P.w < (q₀ - 2) wᵀ A w`. -/
theorem PurePSDCriticalObstruction.exists_strict_minimizing_extension_q3 {m : ℕ}
    (P : PurePSDCriticalObstruction 3 m) :
    let _ := P.decAdj
    ∃ (H : Fin m → Fin m → Prop) (_ : DecidableRel H),
      IsExtension P.adj H ∧
      IsWSaturated P.adj H P.w ∧
      (∃ a b : Fin m, H a b ∧ ¬ P.adj a b) ∧
      phiW_residual P.adj H P.w ≤ phiW P.adj H P.w ∧
      phiW P.adj H P.w < phiW P.adj P.adj P.w ∧
      phiW P.adj P.adj P.w < (P.q₀ - 2) * ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u := by
  let _ := P.decAdj
  dsimp only
  classical
  let Ext : Finset (Fin m → Fin m → Bool) :=
    Finset.univ.filter fun B => IsExtension P.adj (fun a b => B a b = true)
  have hExt_ne : Ext.Nonempty := by
    refine ⟨fun a b => decide (P.adj a b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    refine ⟨⟨fun v h => isQFree_irrefl (by decide : 1 ≤ 3) P.hfree v (of_decide_eq_true h),
      fun a b h1 h2 => isQFree_asym (by decide : 2 ≤ 3) P.hfree (of_decide_eq_true h1) (of_decide_eq_true h2)⟩,
      fun a b h => decide_eq_true h⟩
  obtain ⟨Bstar, hBstar_mem, hBstar_min⟩ :=
    Finset.exists_min_image Ext (fun B => phiW P.adj (fun a b => B a b = true) P.w) hExt_ne
  let Hstar : Fin m → Fin m → Prop := fun a b => Bstar a b = true
  have hExt_star : IsExtension P.adj Hstar := (Finset.mem_filter.mp hBstar_mem).2
  have hSat_star : IsWSaturated P.adj Hstar P.w := by
    intro H' _ hExt'
    let B' : Fin m → Fin m → Bool := fun a b => decide (H' a b)
    have hB'_eq : (fun a b => B' a b = true) = H' := by
      funext a b; exact decide_eq_true_eq
    have hB'_mem : B' ∈ Ext := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hB'_eq]
      exact ⟨hExt'.1, fun a b h => hExt'.2 a b (hExt_star.2 a b h)⟩
    have hle := hBstar_min B' hB'_mem
    have hphi_eq : phiW P.adj (fun a b => B' a b = true) P.w = phiW P.adj H' P.w := by
      unfold phiW expW
      refine Finset.sum_congr rfl fun v _ => ?_
      have hco : closedOutN (fun a b => B' a b = true) v = closedOutN H' v := by
        ext y; simp [closedOutN, mem_outN, hB'_eq]
      rw [hco]
    linarith
  have hlt_orig : phiW P.adj Hstar P.w < phiW P.adj P.adj P.w := by
    have hnsat := P.not_isWSaturated_q3
    dsimp only at hnsat
    unfold IsWSaturated at hnsat
    push Not at hnsat
    obtain ⟨H1, _, hExt1, hlt1⟩ := hnsat
    let B1 : Fin m → Fin m → Bool := fun a b => decide (H1 a b)
    have hB1_eq : (fun a b => B1 a b = true) = H1 := by
      funext a b; exact decide_eq_true_eq
    have hB1_mem : B1 ∈ Ext := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB1_eq.symm ▸ hExt1⟩
    have hle := hBstar_min B1 hB1_mem
    have hphi_eq : phiW P.adj (fun a b => B1 a b = true) P.w = phiW P.adj H1 P.w := by
      unfold phiW expW
      refine Finset.sum_congr rfl fun v _ => ?_
      have hco : closedOutN (fun a b => B1 a b = true) v = closedOutN H1 v := by
        ext y; simp [closedOutN, mem_outN, hB1_eq]
      rw [hco]
    linarith
  have hstrict : ∃ a b : Fin m, Hstar a b ∧ ¬ P.adj a b := by
    by_contra hno
    push Not at hno
    have heq : Hstar = P.adj := funext fun a => funext fun b =>
      propext ⟨hno a b, hExt_star.2 a b⟩
    have hphi_eq : phiW P.adj Hstar P.w = phiW P.adj P.adj P.w := by
      unfold phiW expW
      refine Finset.sum_congr rfl fun v _ => ?_
      have hco : closedOutN Hstar v = closedOutN P.adj v := by
        ext y; simp [closedOutN, mem_outN, heq]
      rw [hco]
    linarith
  have hbcct := weighted_bcct_contraction P.adj Hstar hExt_star P.w P.hw_pos hSat_star
  have hconjE := P.strict_asymmetry_and_conjE_violation_q3.2.2.2
  rw [← phiW_self_eq_secondN] at hconjE
  exact ⟨Hstar, inferInstance, hExt_star, hSat_star, hstrict, hbcct, hlt_orig, hconjE⟩

/-! ### Part 3: Pure Oriented-Graph Mixed-Neighborhood Bridge (`M1 → CH(3)`) -/

/-- **Mixed-Neighborhood Bridge to Literal `CH(3)` (Unweighted `M1 → CH(3)`):**
    If every nonempty oriented graph has a vertex `v` with `d⁻(v) + d⁺⁺(v) ≥ 2 d⁺(v)`
    (no 3-freeness required in the hypothesis!), then literal `CH(3)` holds unconditionally. -/
theorem literal_CH3_of_mixed_neighborhood_bound
    (hM1 : ∀ (n : ℕ) [NeZero n] (D : Fin n → Fin n → Prop) [DecidableRel D],
      IsQFree D 2 →
      ∃ v : Fin n,
        2 * (outN D v).card ≤
          (inN D v).card + (OAI.SeymourSecondNeighborhood.secondNeighbors D v).card) :
    ∀ (n r : ℕ) (D : Fin n → Fin n → Prop) [DecidableRel D],
      1 ≤ n → IsQFree D 3 → (∀ v : Fin n, r ≤ (outN D v).card) → 3 * r + 1 ≤ n := by
  intro n r D _ hn hf hdeg
  have : NeZero n := ⟨by omega⟩
  obtain ⟨v, hv⟩ := hM1 n D (fun k hk1 hk2 => hf k hk1 (by omega))
  have hirr : ∀ u : Fin n, ¬ D u u := isQFree_irrefl (by decide : 1 ≤ 3) hf
  have hasym : ∀ a b : Fin n, D a b → ¬ D b a := fun _ _ => isQFree_asym (by decide : 2 ≤ 3) hf
  have hno3 : ∀ a b c : Fin n, D a b → D b c → ¬ D c a := fun _ _ _ => isQFree_no_tri (le_refl 3) hf
  let S0 : Finset (Fin n) := {v}
  let S1 : Finset (Fin n) := outN D v
  let S2 : Finset (Fin n) := inN D v
  let S3 : Finset (Fin n) := OAI.SeymourSecondNeighborhood.secondNeighbors D v
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    rw [Finset.mem_singleton] at hx0; subst hx0; exact hirr x (mem_outN.mp hx1)
  have hd02 : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]; intro x hx0 hx2
    rw [Finset.mem_singleton] at hx0; subst hx0; exact hirr x (mem_inN.mp hx2)
  have hd03 : Disjoint S0 S3 := by
    rw [Finset.disjoint_left]; intro x hx0 hx3
    rw [Finset.mem_singleton] at hx0; subst hx0
    exact (OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp hx3).1 rfl
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact hasym v x (mem_outN.mp hx1) (mem_inN.mp hx2)
  have hd13 : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]; intro x hx1 hx3
    exact (OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp hx3).2.1 (mem_outN.mp hx1)
  have hd23 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]; intro x hx2 hx3
    obtain ⟨_, _, z, hvz, hzx⟩ := OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp hx3
    exact hno3 v z x hvz hzx (mem_inN.mp hx2)
  have hcard : S0.card + S1.card + S2.card + S3.card ≤ n := by
    have h1 : (S0 ∪ S1).card = S0.card + S1.card := Finset.card_union_of_disjoint hd01
    have h2 : ((S0 ∪ S1) ∪ S2).card = (S0 ∪ S1).card + S2.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩)
    have h3 : (((S0 ∪ S1) ∪ S2) ∪ S3).card = ((S0 ∪ S1) ∪ S2).card + S3.card :=
      Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩)
    have hle : (((S0 ∪ S1) ∪ S2) ∪ S3).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hS0 : S0.card = 1 := Finset.card_singleton v
  have hdv := hdeg v
  dsimp only [S1, S2, S3] at hcard
  omega

/-- **Weighted Mixed-Neighborhood Bridge to Literal `CH(3)` (Weighted `M1 → CH(3)`):**
    If every nonempty oriented graph with positive real weights `w > 0` has a vertex `v` with
    `w(N⁻(v)) + w(N⁺⁺(v)) ≥ 2 w(N⁺(v))`, then literal `CH(3)` holds unconditionally. -/
theorem literal_CH3_of_weighted_mixed_neighborhood
    (hM1w : ∀ (n : ℕ) [NeZero n] (D : Fin n → Fin n → Prop) [DecidableRel D],
      IsQFree D 2 →
      ∀ (w : Fin n → ℝ), (∀ u, 0 < w u) →
      ∃ v : Fin n,
        2 * (∑ z ∈ outN D v, w z) ≤
          (∑ z ∈ inN D v, w z) +
          (∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors D v, w z)) :
    ∀ (n r : ℕ) (D : Fin n → Fin n → Prop) [DecidableRel D],
      1 ≤ n → IsQFree D 3 → (∀ v : Fin n, r ≤ (outN D v).card) → 3 * r + 1 ≤ n := by
  refine literal_CH3_of_mixed_neighborhood_bound fun n _ D _ hf => ?_
  obtain ⟨v, hv⟩ := hM1w n D hf (fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hv
  exact ⟨v, by exact_mod_cast hv⟩

end

end LeanCH.DirectCapstone
