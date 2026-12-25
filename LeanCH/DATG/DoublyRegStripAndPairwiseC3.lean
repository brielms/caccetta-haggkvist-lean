/-
  LeanCH/DATG/DoublyRegStripAndPairwiseC3.lean
  Stage `§5.28` Modular Leaf Module #4 (Module 43) — NEW Unconditional Doubly `d`-Regular `CH(4)`
  World Record via Exact `E₁ E₂` Forbidden-Strip & 3-Quadratic Completed-Square Certificates
  (`d < ((1641 + √424328) / 8442)(n - 1) ≈ 0.271548(n - 1)` and
   `d < ((3057849 + √1504609155885) / 15778698)(n - 1) ≈ 0.271535(n - 1)` — `V64` Thm 2.1),
  Pairwise-3-Cycle Pigeonhole (`A_e + A_f ≤ 1` on `C_3`) ⇒ Weighted-Eulerian `CH(4)` Bridge,
  Kneser–Hall Exact 2-Factor Bijection on ALL Odd Finite Abelian Cayley Tournaments (`V64` Thm 3.1),
  Weighted-Regular `c_3^w - t_2^w = (w_x + w_y) / 2` Identity (`V64` Prop 3.2),
  2-Line TU Integral Layering Equivalence (`V65` Thm 2.1), Cyclic Coboundary Collapse (`LP_cob`,
  `V65` Thms 3.1–3.2), Universal 1-Factor Coboundary Theorem (`V65` Thm 4.1), Zero-Potential &
  Rank-1 Tensor Multiscale Coboundary Composition (`V65` Thms 5.1, 5.3), and Scale-Invariant
  Randomized Quicksort 2-Cochain Theorem (`V65` Thm 6.1):

  - **Part 1 — Exact `E₁ E₂` Forbidden-Strip & Doubly `d`-Regular `CH(4)` World Record (`V64` §2):**
    `pointwise_forbidden_strip_linear_bound`,
    `doublyRegular_qfree4_strip_world_record_clean`,
    `doublyRegular_qfree4_strip_world_record_sharp`.
  - **Part 2 — Pairwise-3-Cycle Pigeonhole, Odd Abelian Cayley 2-Factor, & Weighted-Regular Law (`V64` §3):**
    `PairwiseC3PigeonholeHolds`,
    `pairwiseC3_pigeonhole_implies_weightedEulerianCH4`,
    `oddAbelianCayley_kneserHall_twoFactor_bijection`,
    `weightedRegular_c3_sub_t2_identity`.
  - **Part 3 — TU Integral Layering Equivalence & Cyclic Coboundary Collapse (`V65` §§2–3):**
    `digraph_max_eulerian_eq_min_integral_layering`,
    `IntegralLayeringHolds`,
    `tu_integral_layering_iff_weightedEulerianCH4`,
    `cyclicCoboundaryLaplacian`, `cyclicCoboundaryDualVal`,
    `cyclicCoboundary_weak_duality`,
    `CyclicCoboundaryHolds`,
    `cyclicCoboundary_implies_weightedEulerianCH4`,
    `tournament_three_cycle_degree_sum_identity`.
  - **Part 4 — 1-Factor Coboundary, Multiscale Tensor Composition, & Scale-Invariant Quicksort (`V65` §§4–6):**
    `oneFactor_coboundary_bound`,
    `lexSubEqual`,
    `zeroPotential_multiscale_coboundary_composition`,
    `rank1Tensor_coboundary_composition`,
    `quicksortCycleProb`, `quicksortSevenThirdsVal`,
    `quicksort_equalSize_scale_invariance_and_sevenThirds_closure`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.FourFreeFASAndTwentyEightTwentyFifths
import LeanCH.DATG.SixRegularCH4AndBHall

open scoped BigOperators Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    Part 1 — Exact `E₁ E₂` Forbidden-Strip & Doubly `d`-Regular `CH(4)` World Record
    ========================================================================== -/

/-- Helper: integer Bellman–Ford potential on a finite graph (local self-contained helper for Part 3). -/
private lemma m43_bellman_ford_potential {m : ℕ} (adj : Fin m → Fin m → Bool) (w : Fin m → Fin m → ℤ)
    (hcyc : ∀ (L : ℕ) (hL : 0 < L) (γ : Fin L → Fin m),
      (∀ t : Fin L, adj (γ t) (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩) = true) →
      0 ≤ ∑ t : Fin L, w (γ t) (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩)) :
    ∃ φ : Fin m → ℤ, ∀ u v : Fin m, adj u v = true → φ v - φ u ≤ w u v := by
  let stepDP : (Fin m → ℤ) → (Fin m → ℤ) := fun d v =>
    (insert (d v) ((Finset.univ.filter fun u => adj u v = true).image fun u => d u + w u v)).min'
      (Finset.insert_nonempty _ _)
  let dp : ℕ → Fin m → ℤ := fun k => Nat.rec (fun _ => (0 : ℤ)) (fun _ d => stepDP d) k
  have hdp_le : ∀ k v, dp (k + 1) v ≤ dp k v := fun k v =>
    Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hdp_arc : ∀ k u v, adj u v = true → dp (k + 1) v ≤ dp k u + w u v := fun k u v huv =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩))
  have hdp_mono : ∀ {a b : ℕ}, a ≤ b → ∀ v, dp b v ≤ dp a v := by
    intro a b hab
    induction hab with
    | refl => intro _; exact le_rfl
    | @step k _ ih => intro v; exact le_trans (hdp_le k v) (ih v)
  have hwalk_ge : ∀ (L : ℕ) (p : Fin (L + 1) → Fin m),
      (∀ t : Fin L, adj (p t.castSucc) (p t.succ) = true) →
      dp L (p ⟨L, Nat.lt_succ_self L⟩) ≤ ∑ t : Fin L, w (p t.castSucc) (p t.succ) := fun L => by
    induction L with
    | zero => intro _ _; simp [dp]
    | succ L ih =>
        intro p hp
        let p' : Fin (L + 1) → Fin m := fun i => p i.castSucc
        have hp' : ∀ t : Fin L, adj (p' t.castSucc) (p' t.succ) = true := fun t => hp t.castSucc
        have h1 := ih p' hp'
        have h2 := hdp_arc L (p ⟨L, by omega⟩) (p ⟨L + 1, Nat.lt_succ_self _⟩) (hp ⟨L, Nat.lt_succ_self L⟩)
        rw [Fin.sum_univ_castSucc]
        exact le_trans h2 (add_le_add h1 le_rfl)
  have hdp_realize : ∀ (k : ℕ) (v : Fin m),
      ∃ (L : ℕ) (p : Fin (L + 1) → Fin m), L ≤ k ∧ p ⟨L, Nat.lt_succ_self L⟩ = v ∧
        (∀ t : Fin L, adj (p t.castSucc) (p t.succ) = true) ∧
        ∑ t : Fin L, w (p t.castSucc) (p t.succ) = dp k v := fun k => by
    induction k with
    | zero =>
        intro v
        refine ⟨0, fun _ => v, le_rfl, rfl, fun t => t.elim0, by simp [dp]⟩
    | succ k ih =>
        intro v
        have hmem := Finset.min'_mem
          (insert (dp k v) ((Finset.univ.filter fun u => adj u v = true).image fun u => dp k u + w u v))
          (Finset.insert_nonempty _ _)
        rcases Finset.mem_insert.mp hmem with hsame | himg
        · obtain ⟨L, p, hLk, hpv, hpa, hps⟩ := ih v
          exact ⟨L, p, by omega, hpv, hpa, hps.trans hsame.symm⟩
        · obtain ⟨u, hu, hval⟩ := Finset.mem_image.mp himg
          have huv : adj u v = true := (Finset.mem_filter.mp hu).2
          obtain ⟨L, p, hLk, hpu, hpa, hps⟩ := ih u
          let p' : Fin (L + 1 + 1) → Fin m := fun i =>
            if h : i.val ≤ L then p ⟨i.val, by omega⟩ else v
          refine ⟨L + 1, p', by omega, by simp [p'], fun t => ?_, ?_⟩
          · by_cases ht : t.val < L
            · simp only [p', show t.castSucc.val ≤ L by simp; omega, show t.succ.val ≤ L by simp; omega, ↓reduceDIte]
              exact hpa ⟨t.val, ht⟩
            · have htL : t.val = L := by omega
              simp only [p', show t.castSucc.val ≤ L by simp; omega, show ¬(t.succ.val ≤ L) by simp; omega, ↓reduceDIte]
              have : p ⟨t.castSucc.val, by simp; omega⟩ = u := by
                convert hpu using 2; apply Fin.ext; simp [htL]
              rw [this]; exact huv
          · rw [Fin.sum_univ_castSucc]
            have hprefix : ∑ t : Fin L, w (p' t.castSucc.castSucc) (p' t.castSucc.succ) =
                ∑ t : Fin L, w (p t.castSucc) (p t.succ) :=
              Finset.sum_congr rfl fun t _ => by
                have ht : t.val < L := t.isLt
                simp only [p', Fin.val_castSucc, Fin.val_succ, show t.val ≤ L by omega,
                  show t.val + 1 ≤ L by omega, ↓reduceDIte]
                rfl
            have hlast : w (p' (Fin.last L).castSucc) (p' (Fin.last L).succ) = w u v := by
              simp only [p', Fin.val_castSucc, Fin.val_last, le_refl, ↓reduceDIte, Fin.val_succ,
                show ¬(L + 1 ≤ L) by omega]
              rw [hpu]
            rw [hprefix, hlast, hps]; exact hval
  have hshorten : ∀ (L : ℕ) (p : Fin (L + 1) → Fin m),
      (∀ t : Fin L, adj (p t.castSucc) (p t.succ) = true) →
      dp m (p ⟨L, Nat.lt_succ_self L⟩) ≤ ∑ t : Fin L, w (p t.castSucc) (p t.succ) := fun L => by
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro p hp
      by_cases hLm : L ≤ m
      · exact le_trans (hdp_mono hLm _) (hwalk_ge L p hp)
      · have hnotinj : ¬Function.Injective p := fun hinj => by
          have := Fintype.card_le_of_injective p hinj
          simp only [Fintype.card_fin] at this; omega
        obtain ⟨a, b, hab_eq, hab_ne⟩ := Function.not_injective_iff.mp hnotinj
        have hex_lt : ∃ i j : Fin (L + 1), i.val < j.val ∧ p i = p j := by
          rcases lt_or_gt_of_ne (fun h => hab_ne (Fin.ext h)) with hlt | hgt
          · exact ⟨a, b, hlt, hab_eq⟩
          · exact ⟨b, a, hgt, hab_eq.symm⟩
        obtain ⟨i, j, hij, hpij⟩ := hex_lt
        set d := j.val - i.val
        have hd_pos : 0 < d := by omega
        let γ : Fin d → Fin m := fun t => p ⟨i.val + t.val, by omega⟩
        have hγ_cyc : ∀ t : Fin d, adj (γ t) (γ ⟨(t.val + 1) % d, Nat.mod_lt _ hd_pos⟩) = true := fun t => by
          by_cases hlast : t.val + 1 < d
          · have hmod : (t.val + 1) % d = t.val + 1 := Nat.mod_eq_of_lt hlast
            simp only [γ, hmod]
            have h1 := hp ⟨i.val + t.val, by omega⟩
            have heq1 : (⟨i.val + t.val, by omega⟩ : Fin L).castSucc = ⟨i.val + t.val, by omega⟩ := Fin.ext rfl
            have heq2 : (⟨i.val + t.val, by omega⟩ : Fin L).succ = ⟨i.val + (t.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rwa [heq1, heq2] at h1
          · have ht_eq : t.val + 1 = d := by omega
            have hmod : (t.val + 1) % d = 0 := by rw [ht_eq, Nat.mod_self]
            simp only [γ, hmod, add_zero]
            have h1 := hp ⟨i.val + t.val, by omega⟩
            have heq1 : (⟨i.val + t.val, by omega⟩ : Fin L).castSucc = ⟨i.val + t.val, by omega⟩ := Fin.ext rfl
            have heq2 : (⟨i.val + t.val, by omega⟩ : Fin L).succ = j := Fin.ext (by dsimp; omega)
            have hi_eq : (⟨i.val, by omega⟩ : Fin (L + 1)) = i := Fin.ext rfl
            rw [heq1, heq2, ← hpij] at h1
            rwa [hi_eq]
        have hγ_nn : 0 ≤ ∑ t : Fin d, w (γ t) (γ ⟨(t.val + 1) % d, Nat.mod_lt _ hd_pos⟩) :=
          hcyc d hd_pos γ hγ_cyc
        set L' := L - d
        let q : Fin (L' + 1) → Fin m := fun t =>
          if h : t.val ≤ i.val then p ⟨t.val, by omega⟩ else p ⟨t.val + d, by omega⟩
        have hq_adj : ∀ t : Fin L', adj (q t.castSucc) (q t.succ) = true := fun t => by
          by_cases h1 : t.val < i.val
          · simp only [q, Fin.val_castSucc, Fin.val_succ, show t.val ≤ i.val by omega,
              show t.val + 1 ≤ i.val by omega, ↓reduceDIte]
            exact hp ⟨t.val, by omega⟩
          · by_cases h2 : t.val = i.val
            · simp only [q, Fin.val_castSucc, Fin.val_succ, show t.val ≤ i.val by omega,
                show ¬(t.val + 1 ≤ i.val) by omega, ↓reduceDIte]
              have hi_eq : (⟨t.val, by omega⟩ : Fin (L + 1)) = i := Fin.ext h2
              rw [hi_eq, hpij]
              have h1 := hp ⟨j.val, by omega⟩
              have heq1 : (⟨j.val, by omega⟩ : Fin L).castSucc = j := Fin.ext rfl
              have heq2 : (⟨j.val, by omega⟩ : Fin L).succ = ⟨t.val + 1 + d, by omega⟩ := Fin.ext (by dsimp; omega)
              rwa [heq1, heq2] at h1
            · simp only [q, Fin.val_castSucc, Fin.val_succ, show ¬(t.val ≤ i.val) by omega,
                show ¬(t.val + 1 ≤ i.val) by omega, ↓reduceDIte]
              have h1 := hp ⟨t.val + d, by omega⟩
              have heq1 : (⟨t.val + d, by omega⟩ : Fin L).castSucc = ⟨t.val + d, by omega⟩ := Fin.ext rfl
              have heq2 : (⟨t.val + d, by omega⟩ : Fin L).succ = ⟨t.val + 1 + d, by omega⟩ := Fin.ext (by dsimp; omega)
              rwa [heq1, heq2] at h1
        have hq_end : q ⟨L', Nat.lt_succ_self L'⟩ = p ⟨L, Nat.lt_succ_self L⟩ := by
          dsimp [q]
          by_cases h : L' ≤ i.val
          · have hL_eq : j.val = L := by omega
            have hiL' : L' = i.val := by omega
            rw [dite_eq_left h]
            have : (⟨L', by omega⟩ : Fin (L + 1)) = i := Fin.ext hiL'
            rw [this, hpij]; congr 1; exact Fin.ext hL_eq
          · rw [dite_eq_right h]; congr 1; apply Fin.ext; dsimp; omega
        have hsum_eq : ∑ t : Fin L, w (p t.castSucc) (p t.succ) =
            (∑ t : Fin L', w (q t.castSucc) (q t.succ)) +
            (∑ t : Fin d, w (γ t) (γ ⟨(t.val + 1) % d, Nat.mod_lt _ hd_pos⟩)) := by
          let e_idx : Fin L' ⊕ Fin d ≃ Fin L :=
            { toFun := fun z => match z with
                | Sum.inl t => if t.val < i.val then ⟨t.val, by omega⟩ else ⟨t.val + d, by omega⟩
                | Sum.inr t => ⟨i.val + t.val, by omega⟩
              invFun := fun t =>
                if h1 : t.val < i.val then Sum.inl ⟨t.val, by omega⟩
                else if h2 : t.val < j.val then Sum.inr ⟨t.val - i.val, by omega⟩
                else Sum.inl ⟨t.val - d, by omega⟩
              left_inv := by
                rintro (t | t)
                · by_cases h : t.val < i.val
                  · simp only [h, ↓reduceIte, ↓reduceDIte]
                  · simp only [h, ↓reduceIte]
                    have h1 : ¬(t.val + d < i.val) := by omega
                    have h2 : ¬(t.val + d < j.val) := by omega
                    simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
                · have h1 : ¬(i.val + t.val < i.val) := by omega
                  have h2 : i.val + t.val < j.val := by omega
                  simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
              right_inv := fun t => by
                by_cases h1 : t.val < i.val
                · simp only [h1, ↓reduceDIte, ↓reduceIte]
                · by_cases h2 : t.val < j.val
                  · simp only [h1, h2, ↓reduceDIte]; apply Fin.ext; dsimp; omega
                  · simp only [h1, h2, ↓reduceDIte, show ¬(t.val - d < i.val) by omega, ↓reduceIte]
                    apply Fin.ext; dsimp; omega }
          rw [← Equiv.sum_comp e_idx, Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun t _ => ?_
            dsimp [e_idx, q]
            by_cases h1 : t.val < i.val
            · simp only [h1, ↓reduceIte, show t.val ≤ i.val by omega,
                show t.val + 1 ≤ i.val by omega, ↓reduceDIte]; rfl
            · by_cases h2 : t.val = i.val
              · simp only [h1, ↓reduceIte, show t.val ≤ i.val by omega,
                  show ¬(t.val + 1 ≤ i.val) by omega, ↓reduceDIte]
                have hi_eq : (⟨t.val, by omega⟩ : Fin (L + 1)) = i := Fin.ext h2
                rw [hi_eq, hpij]
                have heq1 : (⟨t.val + d, by omega⟩ : Fin L).castSucc = j := Fin.ext (by dsimp; omega)
                have heq2 : (⟨t.val + d, by omega⟩ : Fin L).succ = ⟨t.val + 1 + d, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [heq1, heq2]
              · simp only [h1, ↓reduceIte, show ¬(t.val ≤ i.val) by omega,
                  show ¬(t.val + 1 ≤ i.val) by omega, ↓reduceDIte]
                have heq1 : (⟨t.val + d, by omega⟩ : Fin L).castSucc = ⟨t.val + d, by omega⟩ := Fin.ext rfl
                have heq2 : (⟨t.val + d, by omega⟩ : Fin L).succ = ⟨t.val + 1 + d, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [heq1, heq2]
          · refine Finset.sum_congr rfl fun t _ => ?_
            dsimp [e_idx, γ]
            by_cases hlast : t.val + 1 < d
            · simp only [Nat.mod_eq_of_lt hlast]
              exact congrArg (w _) (congrArg p (Fin.ext (by dsimp; omega)))
            · have ht_eq : t.val + 1 = d := by omega
              simp only [show (t.val + 1) % d = 0 by rw [ht_eq, Nat.mod_self], add_zero]
              have h1 : (⟨i.val + t.val + 1, by omega⟩ : Fin (L + 1)) = j := Fin.ext (by dsimp; omega)
              have h2 : (⟨i.val, by omega⟩ : Fin (L + 1)) = i := Fin.ext rfl
              rw [h1, h2, hpij]
        have hih := ih L' (by omega) q hq_adj
        rw [hq_end] at hih
        linarith
  refine ⟨dp m, fun u v huv => ?_⟩
  obtain ⟨L, p, _, hpv, hpa, hps⟩ := hdp_realize (m + 1) v
  have hge := hshorten L p hpa
  rw [hpv, hps] at hge
  have hle := hdp_arc m u v huv
  linarith

/-- Helper: sum of `k` distinct positive integers is at least `k * (k + 1) / 2`. -/
private lemma m43_sum_distinct_pos_ge {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (hpos : ∀ x ∈ S, 1 ≤ f x) (hinj : Set.InjOn f S) :
    S.card * (S.card + 1) ≤ 2 * ∑ x ∈ S, f x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      -- Pick the maximum of `f` on `insert a S` so the induction step cleanly adds `≥ |S| + 1`!
      clear ha ih
      generalize hcard : (insert a S).card = m
      set T := insert a S
      clear_value T
      revert T hpos hinj hcard
      induction m with
      | zero => intro T _ _ h; simp [Finset.card_eq_zero.mp h]
      | succ m ih =>
          intro T hpos hinj hcard
          have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image T f hTne
          set T' := T.erase x0
          have hT'card : T'.card = m := by rw [Finset.card_erase_of_mem hx0, hcard]; omega
          have hih := ih T' (fun x hx => hpos x (Finset.mem_of_mem_erase hx))
            (hinj.mono (Finset.erase_subset x0 T)) hT'card
          have hfx0 : m + 1 ≤ f x0 := by
            have hsub : T.image f ⊆ Finset.Icc 1 (f x0) := fun y hy => by
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
              exact Finset.mem_Icc.mpr ⟨hpos x hx, hmax x hx⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_image_of_injOn hinj, hcard, Nat.card_Icc] at hc; omega
          rw [← Finset.add_sum_erase T f hx0]
          dsimp only [T'] at hih hT'card
          have : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
          have hmul : 2 * (f x0 + ∑ x ∈ T.erase x0, f x) = 2 * f x0 + 2 * ∑ x ∈ T.erase x0, f x := by ring
          omega

/-- **Pointwise `E₁ E₂` Forbidden-Strip Linear Lower Bound (`V64` Lem 2.1, Ironclad `r_v ≤ y⁺` Proof):**
    Let `(T, D)` be a doubly `d`-regular `QFree(4)` directed-triangle-marking (`IsTriangleFreeMarking T D`).
    Fix `v : Fin n`, `Y_v⁺ := T.outNbrs v \ D.outNbrs v` (`y⁺ := |Y_v⁺| = t_v - d`),
    `a_v := (2 * d : ℝ) - T.outDeg v = d - y⁺`, `M_v := nonadjPairCount D (D.outNbrs v)`,
    and `0 < γ ≤ 1 / 2` such that `D.outNbrs v` admits a linear ordering with `B_v ≤ γ * M_v`
    backward arcs (unconditionally `γ = 1 / 3` by `qfree4_subset_exists_fas_le_third_gaps`).
    Put `s_v := √(2 * γ * M_v)` and `r_v := √(max (2 * γ * M_v - (max a_v 0)²) 0)`.
    Then `r_v ≤ y⁺` unconditionally, and for EVERY `α > 1` and EVERY `w ∈ T.inNbrs v \ D.inNbrs v`:
    `α * η_{vw} - max (α * (s_v - a_v)) ((α - 1) * y⁺ - a_v + r_v) ≤ N_v(w)`! -/
theorem pointwise_forbidden_strip_linear_bound {n d : ℕ} (T D : OrientedDigraph n)
    (hM : IsTriangleFreeMarking T D) (hreg : D.DoublyRegular d)
    (v : Fin n) (γ : ℝ) (hγ0 : 0 < γ) (hγ_half : γ ≤ 1 / 2)
    (ord : Fin d ≃ D.outNbrs v)
    (hB : (∑ i : Fin d, ∑ j : Fin d, if j.val < i.val ∧ D.adj (ord i).1 (ord j).1 = true then (1 : ℝ) else 0) ≤
      γ * (nonadjPairCount D (D.outNbrs v) : ℝ))
    (α : ℝ) (hα : 1 < α)
    (w : Fin n) (_hw : T.adj w v = true ∧ D.adj w v = false) :
    let Yp : Finset (Fin n) := T.outNbrs v \ D.outNbrs v
    let yp : ℝ := (Yp.card : ℝ)
    let av : ℝ := (d : ℝ) - yp
    let Mv : ℝ := (nonadjPairCount D (D.outNbrs v) : ℝ)
    let sv : ℝ := Real.sqrt (2 * γ * Mv)
    let rv : ℝ := Real.sqrt (max (2 * γ * Mv - (max av 0) ^ 2) 0)
    let ξ : Fin n → ℕ := fun x => (D.outNbrs x ∩ Yp).card
    let η : ℕ := (D.inNbrs w ∩ Yp).card
    let Nvw : ℕ := ((D.outNbrs v).filter fun x => Yp.card < ξ x + η).card
    rv ≤ yp ∧
    α * (η : ℝ) - max (α * (sv - av)) ((α - 1) * yp - av + rv) ≤ (Nvw : ℝ) := by
  intro Yp yp av Mv sv rv ξ η Nvw
  have hdv : (D.outNbrs v).card = d := hreg.1 v
  -- First prove `2 * Mv ≤ d²`, hence `rv ≤ yp` unconditionally for all `γ ≤ 1 / 2`!
  have h2M_le : 2 * Mv ≤ (d : ℝ) ^ 2 := by
    have hnat : 2 * nonadjPairCount D (D.outNbrs v) ≤ d * d := by
      unfold nonadjPairCount
      have hcard : (D.outNbrs v).card = d := hdv
      have hle : ∑ u ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v,
          (if u.val < x.val ∧ D.adj u x = false ∧ D.adj x u = false then 1 else 0) ≤
          ∑ u ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, (if u.val < x.val then 1 else 0) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun x _ => by split_ifs <;> omega
      have hsym : 2 * ∑ u ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, (if u.val < x.val then 1 else 0) ≤ d * d := by
        have hswap : (∑ u ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, if u.val < x.val then 1 else 0) =
            ∑ u ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, if x.val < u.val then 1 else 0 := Finset.sum_comm
        have hadd : (∑ u ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, if u.val < x.val then 1 else 0) +
            (∑ u ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, if x.val < u.val then 1 else 0) ≤
            ∑ _u ∈ D.outNbrs v, ∑ _x ∈ D.outNbrs v, 1 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun u _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun x _ => by split_ifs <;> omega
        simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard] at hadd; omega
      omega
    have hR : ((2 * nonadjPairCount D (D.outNbrs v) : ℕ) : ℝ) ≤ ((d * d : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR; dsimp only [Mv]; nlinarith
  have hrv_le_yp : rv ≤ yp := by
    dsimp only [rv]
    rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
    refine max_le ?_ (sq_nonneg _)
    have h1 : 2 * γ * Mv ≤ γ * (d : ℝ) ^ 2 := by nlinarith
    have h2 : γ * (d : ℝ) ^ 2 - (max av 0) ^ 2 ≤ yp ^ 2 := by
      have hd_eq : (d : ℝ) = yp + av := by dsimp [av]; ring
      rw [hd_eq]
      by_cases ha : 0 ≤ av
      · rw [max_eq_left ha]
        have : yp ^ 2 - (γ * (yp + av) ^ 2 - av ^ 2) =
            γ * (yp - av) ^ 2 + (1 - 2 * γ) * (yp ^ 2 + av ^ 2) := by ring
        nlinarith [sq_nonneg (yp - av), sq_nonneg yp, sq_nonneg av]
      · rw [max_eq_right (le_of_not_ge ha)]
        have : 0 ≤ yp := Nat.cast_nonneg _
        have : yp + av ≤ yp := by linarith
        have : 0 ≤ yp + av := by rw [← hd_eq]; exact Nat.cast_nonneg d
        nlinarith
    linarith
  -- Step 1: exact disjoint accounting `∑ r_i ≤ R_v`!
  have hxi_eq : ∀ x ∈ D.outNbrs v, (D.outNbrs x ∩ D.outNbrs v).card + ξ x = d := by
    intro x hx
    have hdisj : Disjoint (D.outNbrs x ∩ D.outNbrs v) (D.outNbrs x ∩ Yp) :=
      Finset.disjoint_left.mpr fun u h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hunion : (D.outNbrs x ∩ D.outNbrs v) ∪ (D.outNbrs x ∩ Yp) = D.outNbrs x := by
      ext u; simp only [Finset.mem_union, Finset.mem_inter, Yp, Finset.mem_sdiff]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro hxu
        by_cases hvu : u ∈ D.outNbrs v
        · exact Or.inl ⟨hxu, hvu⟩
        · refine Or.inr ⟨hxu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hvu⟩
          have hvx : D.adj v x = true := (Finset.mem_filter.mp hx).2
          have hxu' : D.adj x u = true := (Finset.mem_filter.mp hxu).2
          have hne : v ≠ u := by
            rintro rfl; rw [D.antisymm v x hvx] at hxu'; cases hxu'
          rcases hM.1 v u hne with h1 | h2
          · exact h1
          · exact absurd ⟨hvx, hxu'⟩ (hM.2.2 v x u (hM.2.1 v x hvx) (hM.2.1 x u hxu') h2)
    rw [← Finset.card_union_of_disjoint hdisj, hunion]; exact hreg.1 x
  let bout : Fin d → ℕ := fun i =>
    ∑ j : Fin d, if j.val < i.val ∧ D.adj (ord i).1 (ord j).1 = true then 1 else 0
  let rf : Fin d → ℕ := fun i => min (i.val + 1) Yp.card - ξ (ord i).1
  have hxi_le_yp : ∀ i : Fin d, ξ (ord i).1 ≤ Yp.card := fun i =>
    Finset.card_le_card Finset.inter_subset_right
  have hbout_ge : ∀ i : Fin d, (i.val + 1 - Yp.card) + rf i ≤ bout i := fun i => by
    have hs_le : (D.outNbrs (ord i).1 ∩ D.outNbrs v).card ≤ (d - 1 - i.val) + bout i := by
      have hfilt : (D.outNbrs (ord i).1 ∩ D.outNbrs v).card =
          ∑ j : Fin d, if D.adj (ord i).1 (ord j).1 = true then 1 else 0 := by
        have h1 : D.outNbrs (ord i).1 ∩ D.outNbrs v =
            (D.outNbrs v).filter fun y => D.adj (ord i).1 y = true := by
          ext y; simp [OrientedDigraph.outNbrs, and_comm]
        rw [h1, Finset.card_filter, ← Finset.sum_coe_sort (D.outNbrs v), ← Equiv.sum_comp ord]
      rw [hfilt]
      have hgt_card : (∑ j : Fin d, if i.val < j.val then 1 else 0) = d - 1 - i.val := by
        rw [← Finset.card_filter]
        have hbij : (Finset.univ.filter fun j : Fin d => i.val < j.val).card =
            (Finset.univ : Finset (Fin (d - 1 - i.val))).card :=
          Finset.card_bij (fun j hj => ⟨j.val - (i.val + 1), by
              have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun j1 hj1 j2 hj2 heq => Fin.ext (by
              have h1 := (Finset.mem_filter.mp hj1).2; have h2 := (Finset.mem_filter.mp hj2).2
              have hv := congrArg Fin.val heq; dsimp at hv; omega))
            (fun k _ => ⟨⟨i.val + 1 + k.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
        rw [hbij, Finset.card_fin]
      calc ∑ j : Fin d, (if D.adj (ord i).1 (ord j).1 = true then 1 else 0)
          ≤ ∑ j : Fin d, ((if i.val < j.val then 1 else 0) +
              (if j.val < i.val ∧ D.adj (ord i).1 (ord j).1 = true then 1 else 0)) :=
            Finset.sum_le_sum fun j _ => by
              rcases lt_trichotomy j.val i.val with hlt | heq | hgt
              · simp [hlt, show ¬(i.val < j.val) by omega]
              · have : j = i := Fin.ext heq; subst this; simp [D.irrefl]
              · simp [hgt, show ¬(j.val < i.val) by omega]; split_ifs <;> omega
        _ = (d - 1 - i.val) + bout i := by rw [Finset.sum_add_distrib, hgt_card]
    have hxi_ge := hxi_eq (ord i).1 (ord i).2
    have hxi_hi := hxi_le_yp i
    dsimp only [rf]; have := i.isLt; omega
  have hsum_tail : (∑ i : Fin d, (i.val + 1 - Yp.card)) = (d - Yp.card) * (d - Yp.card + 1) / 2 := by
    have hfilt : (∑ i : Fin d, (i.val + 1 - Yp.card)) =
        ∑ t ∈ Finset.range (d - Yp.card), (t + 1) := by
      by_cases hle : d ≤ Yp.card
      · rw [Nat.sub_eq_zero_of_le hle, Finset.range_zero, Finset.sum_empty]
        exact Finset.sum_eq_zero fun i _ => by have := i.isLt; omega
      · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => Yp.card ≤ i.val)]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬Yp.card ≤ i.val), (i.val + 1 - Yp.card) = 0 :=
          Finset.sum_eq_zero fun i hi => by have := (Finset.mem_filter.mp hi).2; omega
        rw [h0, add_zero]
        refine Finset.sum_bij (fun i _ => i.val - Yp.card) (fun i hi => ?_) (fun i1 hi1 i2 hi2 heq => ?_)
          (fun t ht => ?_) (fun i hi => ?_)
        · have := (Finset.mem_filter.mp hi).2; have := i.isLt; exact Finset.mem_range.mpr (by omega)
        · have h1 := (Finset.mem_filter.mp hi1).2; have h2 := (Finset.mem_filter.mp hi2).2
          exact Fin.ext (by omega)
        · have ht' := Finset.mem_range.mp ht
          exact ⟨⟨Yp.card + t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
        · have := (Finset.mem_filter.mp hi).2; omega
    rw [hfilt]
    clear hfilt
    induction (d - Yp.card) with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have heven : 2 ∣ k * (k + 1) := by
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨m * (m + m + 1), by ring⟩
          · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
        obtain ⟨q, hq⟩ := heven
        rw [hq, show (k + 1) * (k + 1 + 1) = 2 * (q + (k + 1)) by linarith,
          Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
  set Rv : ℝ := 2 * γ * Mv - (max av 0) ^ 2
  have hsum_rf : 2 * (∑ i : Fin d, (rf i : ℝ)) ≤ Rv := by
    have hnat : (d - Yp.card) * (d - Yp.card + 1) / 2 + ∑ i : Fin d, rf i ≤ ∑ i : Fin d, bout i := by
      rw [← hsum_tail, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hbout_ge i
    have h2 : (d - Yp.card) * (d - Yp.card) + 2 * ∑ i : Fin d, rf i ≤ 2 * ∑ i : Fin d, bout i := by
      have heven : 2 ∣ (d - Yp.card) * (d - Yp.card + 1) := by
        rcases Nat.even_or_odd (d - Yp.card) with ⟨m, hm⟩ | ⟨m, hm⟩
        · rw [hm]; exact ⟨m * (m + m + 1), by ring⟩
        · rw [hm]; exact ⟨(2 * m + 1) * (m + 1), by ring⟩
      have hmul := Nat.mul_div_cancel' heven
      nlinarith
    have hR : ((d - Yp.card : ℕ) : ℝ) * ((d - Yp.card : ℕ) : ℝ) + 2 * ∑ i : Fin d, (rf i : ℝ) ≤
        2 * ∑ i : Fin d, (bout i : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr h2; push_cast at this; exact this
    have hbout_eq : ∑ i : Fin d, (bout i : ℝ) =
        ∑ i : Fin d, ∑ j : Fin d, if j.val < i.val ∧ D.adj (ord i).1 (ord j).1 = true then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => by simp [bout]
    have hmax_sq : (max av 0) ^ 2 = ((d - Yp.card : ℕ) : ℝ) * ((d - Yp.card : ℕ) : ℝ) := by
      by_cases hle : Yp.card ≤ d
      · have hav : av = ((d - Yp.card : ℕ) : ℝ) := by dsimp [av, yp]; rw [Nat.cast_sub hle]
        rw [hav, max_eq_left (Nat.cast_nonneg _), sq]
      · have hav : av ≤ 0 := by
          dsimp only [av, yp]
          have hlt : (d : ℝ) < (Yp.card : ℝ) := by exact_mod_cast (show d < Yp.card by omega)
          linarith
        rw [max_eq_right hav, Nat.sub_eq_zero_of_le (by omega)]; simp
    rw [hbout_eq] at hR; dsimp only [Rv, Mv] at hB ⊢; rw [hmax_sq]; linarith
  have hRv_nn : 0 ≤ Rv := by
    have : 0 ≤ ∑ i : Fin d, (rf i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
    linarith
  have hrv_sq : rv ^ 2 = Rv := by
    dsimp only [rv]; rw [max_eq_left hRv_nn, Real.sq_sqrt hRv_nn]
  have hsv_sq : sv ^ 2 = 2 * γ * Mv := Real.sq_sqrt (by positivity)
  -- Step 2: Analyze `w ∈ Y_v⁻` via `I(η)` and `K_fail`!
  refine ⟨hrv_le_yp, ?_⟩
  by_cases hη0 : η = 0
  · rw [hη0, Nat.cast_zero, mul_zero, zero_sub]
    have hnn : (0 : ℝ) ≤ (Nvw : ℝ) := Nat.cast_nonneg _
    have hsv_ge_av : av ≤ sv := by
      by_cases ha : 0 ≤ av
      · rw [← Real.sqrt_sq ha]
        apply Real.sqrt_le_sqrt
        dsimp only [Rv] at hRv_nn
        rw [max_eq_left ha] at hRv_nn; linarith
      · exact le_trans (le_of_not_ge ha) (Real.sqrt_nonneg _)
    have hbr1 : 0 ≤ α * (sv - av) := mul_nonneg (by linarith) (by linarith)
    linarith [le_max_left (α * (sv - av)) ((α - 1) * yp - av + rv)]
  have hη_pos : 1 ≤ η := Nat.pos_of_ne_zero hη0
  have hη_le : η ≤ Yp.card := Finset.card_le_card Finset.inter_subset_right
  set τ : ℕ := Yp.card - η
  let I : Finset (Fin d) := Finset.univ.filter fun i => τ < min (i.val + 1) Yp.card
  let Kfail : Finset (Fin d) := I.filter fun i => ξ (ord i).1 ≤ τ
  have hI_iff : ∀ i : Fin d, i ∈ I ↔ τ ≤ i.val := fun i => by
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [τ]; omega
  have hI_card : I.card = d - τ := by
    by_cases hle : d ≤ τ
    · rw [Nat.sub_eq_zero_of_le hle, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; have := i.isLt; dsimp [τ]; omega
    · have hbij : I.card = (Finset.univ : Finset (Fin (d - τ))).card :=
        Finset.card_bij (fun i hi => ⟨i.val - τ, by have := (hI_iff i).mp hi; have := i.isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i1 hi1 i2 hi2 heq => Fin.ext (by
            have h1 := (hI_iff i1).mp hi1; have h2 := (hI_iff i2).mp hi2
            have hv := congrArg Fin.val heq; dsimp at hv; omega))
          (fun t _ => ⟨⟨τ + t.val, by omega⟩, (hI_iff _).mpr (by dsimp; omega), Fin.ext (by dsimp; omega)⟩)
      rw [hbij, Finset.card_fin]
  have hN_ge : I.card - Kfail.card ≤ Nvw := by
    have hsub : (I \ Kfail).image (fun i => (ord i).1) ⊆ (D.outNbrs v).filter (fun x => Yp.card < ξ x + η) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hiI, hiNot⟩ := Finset.mem_sdiff.mp hi
      have hgt : τ < ξ (ord i).1 := by
        by_contra hle; apply hiNot; exact Finset.mem_filter.mpr ⟨hiI, not_lt.mp hle⟩
      exact Finset.mem_filter.mpr ⟨(ord i).2, by dsimp [τ] at hgt; omega⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun i1 i2 h => ord.injective (Subtype.ext h)),
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hc
    exact hc
  -- Partition `Kfail` into `Klo` (`i.val + 1 ≤ Yp.card`) and `Khi` (`Yp.card < i.val + 1`).
  let Klo : Finset (Fin d) := Kfail.filter fun i => i.val + 1 ≤ Yp.card
  let Khi : Finset (Fin d) := Kfail.filter fun i => ¬(i.val + 1 ≤ Yp.card)
  have hK_split : Klo.card + Khi.card = Kfail.card := Finset.card_filter_add_card_filter_not _
  have hKlo_le : Klo.card ≤ η := by
    have hsub : Klo.image (fun i => i.val - τ) ⊆ Finset.range η := fun t ht => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      have h1 := (hI_iff i).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
      have h2 := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by dsimp [τ] at h1 ⊢; omega)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range, Finset.card_image_of_injOn (fun i1 hi1 i2 hi2 heq => Fin.ext (by
      have h1 := (hI_iff i1).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).1
      have h2 := (hI_iff i2).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi2).1).1
      omega))] at hc
    exact hc
  have hrf_Klo : Klo.card * (Klo.card + 1) ≤ 2 * ∑ i ∈ Klo, rf i := by
    have h1 := m43_sum_distinct_pos_ge Klo (fun i => i.val + 1 - τ)
      (fun i hi => by have := (hI_iff i).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1; omega)
      (fun i1 hi1 i2 hi2 heq => Fin.ext (by
        have h1 := (hI_iff i1).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).1
        have h2 := (hI_iff i2).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi2).1).1
        dsimp at heq; omega))
    have h2 : ∑ i ∈ Klo, (i.val + 1 - τ) ≤ ∑ i ∈ Klo, rf i :=
      Finset.sum_le_sum fun i hi => by
        have hle1 := (Finset.mem_filter.mp hi).2
        have hle2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        dsimp [rf]; omega
    omega
  have hrf_Khi : Khi.card * η ≤ ∑ i ∈ Khi, rf i := by
    calc Khi.card * η = ∑ _i ∈ Khi, η := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ Khi, rf i := Finset.sum_le_sum fun i hi => by
          have hgt := (Finset.mem_filter.mp hi).2
          have hle2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          dsimp [rf, τ] at hle2 ⊢; omega
  have hsum_Kfail_le : ∑ i ∈ Klo, rf i + ∑ i ∈ Khi, rf i ≤ ∑ i : Fin d, rf i := by
    have hdisj : Disjoint Klo Khi := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  set k := Kfail.card
  by_cases hk_le : k ≤ η
  · -- Case 1 (`k ≤ η`): `k² ≤ 2 ∑ rf ≤ Rv = rv² ⇒ k ≤ rv ⇒ N_v(w) ≥ a_v + η - rv`!
    have hk2 : k * k ≤ 2 * ∑ i : Fin d, rf i := by
      have h1 : Klo.card * (Klo.card + 1) + 2 * (Khi.card * η) ≤ 2 * ∑ i : Fin d, rf i := by
        linarith [hrf_Klo, hrf_Khi, hsum_Kfail_le]
      have h2 : k * k ≤ Klo.card * (Klo.card + 1) + 2 * (Khi.card * η) := by
        have hkl : Klo.card + Khi.card = k := hK_split
        nlinarith [hkl, hk_le, hKlo_le]
      omega
    have hk_le_rv : (k : ℝ) ≤ rv := by
      rw [Real.le_sqrt (Nat.cast_nonneg k) (le_max_right _ _)]
      have hR : ((k * k : ℕ) : ℝ) ≤ 2 * ∑ i : Fin d, (rf i : ℝ) := by exact_mod_cast hk2
      push_cast at hR; rw [← sq] at hR; exact le_trans hR (le_trans hsum_rf (le_max_left _ _))
    have hN_R : av + (η : ℝ) - (k : ℝ) ≤ (Nvw : ℝ) := by
      by_cases hdτ : τ ≤ d
      · have hI_R : (I.card : ℝ) = av + (η : ℝ) := by
          rw [hI_card, Nat.cast_sub hdτ]
          dsimp only [τ, av, yp]; rw [Nat.cast_sub hη_le]; ring
        have h1 : (I.card : ℝ) - (k : ℝ) ≤ (Nvw : ℝ) := by
          by_cases hki : k ≤ I.card
          · have := (Nat.cast_le (α := ℝ)).mpr hN_ge
            rw [Nat.cast_sub hki] at this; exact this
          · have : (I.card : ℝ) - (k : ℝ) ≤ 0 := by
              have : (I.card : ℝ) < (k : ℝ) := by exact_mod_cast (not_le.mp hki)
              linarith
            linarith [Nat.cast_nonneg (α := ℝ) Nvw]
        linarith
      · have hneg : av + (η : ℝ) ≤ 0 := by
          have : (d : ℝ) < (τ : ℝ) := by exact_mod_cast (not_le.mp hdτ)
          dsimp only [τ, av, yp] at this ⊢; rw [Nat.cast_sub hη_le] at this; linarith
        linarith [Nat.cast_nonneg (α := ℝ) Nvw, Nat.cast_nonneg (α := ℝ) k]
    have hη_le_yp : (η : ℝ) ≤ yp := by dsimp only [yp]; exact_mod_cast hη_le
    have hbr2 : α * (η : ℝ) - ((α - 1) * yp - av + rv) ≤ av + (η : ℝ) - rv := by nlinarith [hα, hη_le_yp]
    linarith [le_max_right (α * (sv - av)) ((α - 1) * yp - av + rv)]
  · -- Case 2 (`k > η`): forces `av ≥ 0`, `η < rv`, and `2 * η * k ≤ η² + rv²`!
    have hk_gt : η < k := not_le.mp hk_le
    have hKhi_pos : 0 < Khi.card := by omega
    have hYp_lt_d : Yp.card < d := by
      obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hKhi_pos
      have h1 := (Finset.mem_filter.mp hi0).2
      have := i0.isLt; omega
    have hav_pos : 0 < av := by
      dsimp only [av, yp]
      have hlt : (Yp.card : ℝ) < (d : ℝ) := by exact_mod_cast hYp_lt_d
      linarith
    have hsv_sq_eq : sv ^ 2 = av ^ 2 + rv ^ 2 := by
      rw [hsv_sq, hrv_sq]; dsimp only [Rv]; rw [max_eq_left (le_of_lt hav_pos)]; ring
    have h2ηk : 2 * (η : ℝ) * (k : ℝ) ≤ (η : ℝ) ^ 2 + rv ^ 2 := by
      have hnat : η * (η + 1) + 2 * ((k - η) * η) ≤ 2 * ∑ i : Fin d, rf i := by
        have h1 : Klo.card * (Klo.card + 1) + 2 * (Khi.card * η) ≤ 2 * ∑ i : Fin d, rf i := by
          linarith [hrf_Klo, hrf_Khi, hsum_Kfail_le]
        have h2 : η * (η + 1) + 2 * ((k - η) * η) ≤ Klo.card * (Klo.card + 1) + 2 * (Khi.card * η) := by
          have hkl : Klo.card + Khi.card = k := hK_split
          zify [le_of_lt hk_gt]
          have hz1 : (Klo.card : ℤ) ≤ (η : ℤ) := by exact_mod_cast hKlo_le
          have hz2 : (Klo.card : ℤ) + (Khi.card : ℤ) = (k : ℤ) := by exact_mod_cast hkl
          have hgap : (η : ℤ) - (Klo.card : ℤ) = 0 ∨ 1 ≤ (η : ℤ) - (Klo.card : ℤ) := by omega
          have hprod : 0 ≤ ((η : ℤ) - (Klo.card : ℤ)) * ((η : ℤ) - (Klo.card : ℤ) - 1) := by
            rcases hgap with h | h
            · rw [h]; norm_num
            · nlinarith only [h]
          nlinarith only [hz2, hprod]
        omega
      have hR : ((η * (η + 1) + 2 * ((k - η) * η) : ℕ) : ℝ) ≤ 2 * ∑ i : Fin d, (rf i : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (le_of_lt hk_gt)] at hR
      rw [hrv_sq]; nlinarith only [hR, hsum_rf, Nat.cast_nonneg (α := ℝ) η]
    have hη_posR : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη_pos
    have hη_lt_rv : (η : ℝ) < rv := by
      have h1 : (η : ℝ) ^ 2 < rv ^ 2 := by
        have hk_gtR : (η : ℝ) < (k : ℝ) := by exact_mod_cast hk_gt
        nlinarith only [h2ηk, hk_gtR, hη_posR]
      have hrv_nn : 0 ≤ rv := Real.sqrt_nonneg _
      nlinarith only [h1, hrv_nn, hη_posR]
    have hN_ge_g : av + (η : ℝ) / 2 - rv ^ 2 / (2 * (η : ℝ)) ≤ (Nvw : ℝ) := by
      have hdτ : τ ≤ d := by dsimp [τ]; omega
      have hI_R : (I.card : ℝ) = av + (η : ℝ) := by
        rw [hI_card, Nat.cast_sub hdτ]
        dsimp only [τ, av, yp]; rw [Nat.cast_sub hη_le]; ring
      have h1 : (I.card : ℝ) - (k : ℝ) ≤ (Nvw : ℝ) := by
        by_cases hki : k ≤ I.card
        · have := (Nat.cast_le (α := ℝ)).mpr hN_ge
          rw [Nat.cast_sub hki] at this; exact this
        · have : (I.card : ℝ) - (k : ℝ) ≤ 0 := by
            have : (I.card : ℝ) < (k : ℝ) := by exact_mod_cast (not_le.mp hki)
            linarith
          linarith [Nat.cast_nonneg (α := ℝ) Nvw]
      have hk_bd : (k : ℝ) ≤ (η : ℝ) / 2 + rv ^ 2 / (2 * (η : ℝ)) := by
        have hne : 2 * (η : ℝ) ≠ 0 := by linarith only [hη_posR]
        have hmul : (k : ℝ) * (2 * (η : ℝ)) ≤ ((η : ℝ) / 2 + rv ^ 2 / (2 * (η : ℝ))) * (2 * (η : ℝ)) := by
          have : ((η : ℝ) / 2 + rv ^ 2 / (2 * (η : ℝ))) * (2 * (η : ℝ)) = (η : ℝ) ^ 2 + rv ^ 2 := by
            field_simp [hne]
          linarith only [h2ηk, this]
        exact le_of_mul_le_mul_right hmul (by linarith only [hη_posR] : (0 : ℝ) < 2 * (η : ℝ))
      linarith only [hI_R, h1, hk_bd]
    set η0 : ℝ := sv - av
    have hrv_pos : 0 < rv := lt_trans hη_posR hη_lt_rv
    have hη0_pos : 0 < η0 := by
      dsimp only [η0]
      have hsv_nn : 0 ≤ sv := Real.sqrt_nonneg _
      nlinarith only [hsv_sq_eq, hrv_pos, hsv_nn]
    have hη0_lt_rv : η0 < rv := by
      dsimp only [η0]
      have hsv_nn : 0 ≤ sv := Real.sqrt_nonneg _
      nlinarith only [hsv_sq_eq, hav_pos, hrv_pos, hsv_nn]
    by_cases hη_le_η0 : (η : ℝ) ≤ η0
    · have h1 : α * (η : ℝ) - α * (sv - av) ≤ 0 := by
        have hη_le' : (η : ℝ) ≤ sv - av := hη_le_η0
        nlinarith only [hα, hη_le']
      linarith only [h1, le_max_left (α * (sv - av)) ((α - 1) * yp - av + rv), Nat.cast_nonneg (α := ℝ) Nvw]
    · -- `η0 < η < rv ≤ yp`: pure rational convexity of `1 / η` between `η0` and `rv`!
      have hη_gt_η0 : η0 < (η : ℝ) := not_le.mp hη_le_η0
      set Φ : ℝ := max (α * (sv - av)) ((α - 1) * yp - av + rv)
      have hΦ1 : α * η0 ≤ Φ := le_max_left _ _
      have hΦ2 : α * rv - av ≤ Φ := by
        have : α * rv - av ≤ (α - 1) * yp - av + rv := by nlinarith only [hα, hrv_le_yp]
        exact le_trans this (le_max_right _ _)
      have h0_eq : 2 * av * η0 + η0 ^ 2 = rv ^ 2 := by dsimp only [η0]; nlinarith only [hsv_sq_eq]
      let fq : ℝ → ℝ := fun t => (1 - 2 * α) * t ^ 2 + 2 * (av + Φ) * t - rv ^ 2
      have hfq_id : (rv - η0) * fq (η : ℝ) =
          (rv - (η : ℝ)) * fq η0 + ((η : ℝ) - η0) * fq rv +
            (2 * α - 1) * (rv - η0) * ((η : ℝ) - η0) * (rv - (η : ℝ)) := by
        dsimp only [fq]; ring
      have hfq0 : 0 ≤ fq η0 := by dsimp only [fq]; nlinarith only [h0_eq, hΦ1, hη0_pos]
      have hfqr : 0 ≤ fq rv := by dsimp only [fq]; nlinarith only [hΦ2, hrv_pos]
      have hfq_nn : 0 ≤ fq (η : ℝ) := by
        have hmul_nn : 0 ≤ (rv - η0) * fq (η : ℝ) := by
          rw [hfq_id]
          have h1 : 0 ≤ (rv - (η : ℝ)) * fq η0 := mul_nonneg (by linarith only [hη_lt_rv]) hfq0
          have h2 : 0 ≤ ((η : ℝ) - η0) * fq rv := mul_nonneg (by linarith only [hη_gt_η0]) hfqr
          have h3 : 0 ≤ (2 * α - 1) * (rv - η0) * ((η : ℝ) - η0) * (rv - (η : ℝ)) := by
            have : 0 < 2 * α - 1 := by linarith only [hα]
            have : 0 < rv - η0 := by linarith only [hη0_lt_rv]
            have : 0 < (η : ℝ) - η0 := by linarith only [hη_gt_η0]
            have : 0 < rv - (η : ℝ) := by linarith only [hη_lt_rv]
            positivity
          linarith only [h1, h2, h3]
        nlinarith only [hmul_nn, hη0_lt_rv]
      have hgoal_mul : 2 * (η : ℝ) * (α * (η : ℝ) - Φ) ≤ 2 * (η : ℝ) * (av + (η : ℝ) / 2 - rv ^ 2 / (2 * (η : ℝ))) := by
        have hne : 2 * (η : ℝ) ≠ 0 := by linarith only [hη_posR]
        have hrhs : 2 * (η : ℝ) * (av + (η : ℝ) / 2 - rv ^ 2 / (2 * (η : ℝ))) =
            2 * av * (η : ℝ) + (η : ℝ) ^ 2 - rv ^ 2 := by field_simp [hne]
        rw [hrhs]; dsimp only [fq] at hfq_nn; linarith only [hfq_nn]
      have hgoal : α * (η : ℝ) - Φ ≤ av + (η : ℝ) / 2 - rv ^ 2 / (2 * (η : ℝ)) :=
        le_of_mul_le_mul_left hgoal_mul (by linarith only [hη_posR] : (0 : ℝ) < 2 * (η : ℝ))
      exact le_trans hgoal hN_ge_g

/-- Helper: exact `C100` count (directed 3-cycles of `T` with `D` on 1 arc) obeys `2 C100 = nd² + nd + 2 M + 2 U00`. -/
private lemma m43_dtm_C100_eq {n : ℕ} (T D : OrientedDigraph n)
    (hM : IsTriangleFreeMarking T D) (hEul : D.IsEulerian) :
    2 * (∑ v : Fin n, ∑ x ∈ D.outNbrs v, ∑ w ∈ T.inNbrs v \ D.inNbrs v,
      if T.adj x w = true ∧ D.adj x w = false then (1 : ℝ) else 0) =
    (∑ v : Fin n, (D.outDeg v : ℝ) ^ 2) + (arcCount D : ℝ) +
      2 * (outNbrNonadjSum D : ℝ) + 2 * (dtmU00Count T D : ℝ) := by
  -- Step 1: `C100 = ∑_{v, x ∈ D} cyc3Count T v x`!
  have hC100_eq : (∑ v : Fin n, ∑ x ∈ D.outNbrs v, ∑ w ∈ T.inNbrs v \ D.inNbrs v,
      if T.adj x w = true ∧ D.adj x w = false then (1 : ℝ) else 0) =
      ∑ v : Fin n, ∑ x : Fin n, if D.adj v x = true then (cyc3Count T v x : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hvx : D.adj v x = true := (Finset.mem_filter.mp hx).2
    have hTvx : T.adj v x = true := hM.2.1 v x hvx
    have hfilt : (T.inNbrs v \ D.inNbrs v).filter (fun w => T.adj x w = true ∧ D.adj x w = false) =
        T.inNbrs v ∩ T.outNbrs x := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, OrientedDigraph.inNbrs,
        OrientedDigraph.outNbrs, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hwv, _⟩, hxw, _⟩; exact ⟨hwv, hxw⟩
      · rintro ⟨hwv, hxw⟩
        have hDwv : D.adj w v = false := Bool.eq_false_iff.mpr fun h =>
          hM.2.2 w v x hwv hTvx hxw ⟨h, hvx⟩
        have hDxw : D.adj x w = false := Bool.eq_false_iff.mpr fun h =>
          hM.2.2 v x w hTvx hxw hwv ⟨hvx, h⟩
        exact ⟨⟨hwv, by simp [hDwv]⟩, hxw, hDxw⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  -- Step 2: `∑_{u, v ∈ T} cyc3Count T u v = 3 * C100 + 3 * C000`!
  have hc3_split : (∑ u : Fin n, ∑ x ∈ T.outNbrs u, (cyc3Count T u x : ℝ)) =
      3 * (∑ v : Fin n, ∑ x : Fin n, if D.adj v x = true then (cyc3Count T v x : ℝ) else 0) +
      3 * (dtmC000Count T D : ℝ) := by
    let pC (u x y : Fin n) : ℝ := if T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true then 1 else 0
    let pD (u x y : Fin n) : ℝ := if T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true ∧ D.adj u x = true then 1 else 0
    let p0 (u x y : Fin n) : ℝ :=
      if u.val < x.val ∧ u.val < y.val ∧ T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true ∧
        D.adj u x = false ∧ D.adj x y = false ∧ D.adj y u = false then 1 else 0
    have hcyc3 : ∀ u x : Fin n, (cyc3Count T u x : ℝ) =
        ∑ y : Fin n, if T.adj x y = true ∧ T.adj y u = true then (1 : ℝ) else 0 := fun u x => by
      have hfilt : T.inNbrs u ∩ T.outNbrs x =
          Finset.univ.filter fun y => T.adj x y = true ∧ T.adj y u = true := by
        ext y; simp [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, and_comm]
      rw [cyc3Count, hfilt, Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hL : (∑ u : Fin n, ∑ x ∈ T.outNbrs u, (cyc3Count T u x : ℝ)) = ∑ u, ∑ x, ∑ y, pC u x y := by
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold OrientedDigraph.outNbrs
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hux : T.adj u x = true
      · rw [ite_eq_left hux, hcyc3 u x]
        refine Finset.sum_congr rfl fun y _ => by simp only [pC, hux, true_and]
      · rw [ite_eq_right hux]; symm
        exact Finset.sum_eq_zero fun y _ => ite_eq_right (fun h => hux h.1)
    have hR1 : (∑ v : Fin n, ∑ x : Fin n, if D.adj v x = true then (cyc3Count T v x : ℝ) else 0) =
        ∑ u, ∑ x, ∑ y, pD u x y := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
      by_cases hux : D.adj u x = true
      · have hTux : T.adj u x = true := hM.2.1 u x hux
        rw [ite_eq_left hux, hcyc3 u x]
        refine Finset.sum_congr rfl fun y _ => by simp only [pD, hux, hTux, true_and, and_true]
      · rw [ite_eq_right hux]; symm
        exact Finset.sum_eq_zero fun y _ => ite_eq_right (fun h => hux h.2.2.2)
    have hR0 : (dtmC000Count T D : ℝ) = ∑ u, ∑ x, ∑ y, p0 u x y := by
      unfold dtmC000Count; rw [Finset.card_filter, Fintype.sum_prod_type]
      push_cast; refine Finset.sum_congr rfl fun u _ => Fintype.sum_prod_type _
    have hrot1 : ∀ f : Fin n → Fin n → Fin n → ℝ, ∑ u, ∑ x, ∑ y, f u x y = ∑ u, ∑ x, ∑ y, f x y u := fun f => by
      calc ∑ u, ∑ x, ∑ y, f u x y = ∑ u, ∑ y, ∑ x, f u x y := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ y, ∑ u, ∑ x, f u x y := Finset.sum_comm
    have hrot2 : ∀ f : Fin n → Fin n → Fin n → ℝ, ∑ u, ∑ x, ∑ y, f u x y = ∑ u, ∑ x, ∑ y, f y u x := fun f => by
      calc ∑ u, ∑ x, ∑ y, f u x y = ∑ x, ∑ u, ∑ y, f u x y := Finset.sum_comm
        _ = ∑ x, ∑ y, ∑ u, f u x y := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hL, hR1, hR0]
    have h3D : 3 * ∑ u, ∑ x, ∑ y, pD u x y = ∑ u, ∑ x, ∑ y, (pD u x y + pD x y u + pD y u x) := by
      simp_rw [Finset.sum_add_distrib]; rw [← hrot1 pD, ← hrot2 pD]; ring
    have h30 : 3 * ∑ u, ∑ x, ∑ y, p0 u x y = ∑ u, ∑ x, ∑ y, (p0 u x y + p0 x y u + p0 y u x) := by
      simp_rw [Finset.sum_add_distrib]; rw [← hrot1 p0, ← hrot2 p0]; ring
    rw [h3D, h30, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hC : T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true
    · rcases hC with ⟨h1, h2, h3⟩
      have hne1 : u.val ≠ x.val := Fin.val_ne_of_ne (by rintro rfl; rw [T.irrefl] at h1; cases h1)
      have hne2 : x.val ≠ y.val := Fin.val_ne_of_ne (by rintro rfl; rw [T.irrefl] at h2; cases h2)
      have hne3 : y.val ≠ u.val := Fin.val_ne_of_ne (by rintro rfl; rw [T.irrefl] at h3; cases h3)
      cases d1 : D.adj u x <;> cases d2 : D.adj x y <;> cases d3 : D.adj y u
      · have hpC : pC u x y = 1 := by simp [pC, h1, h2, h3]
        have hpD1 : pD u x y = 0 := by simp [pD, d1]
        have hpD2 : pD x y u = 0 := by simp [pD, d2]
        have hpD3 : pD y u x = 0 := by simp [pD, d3]
        have hp01 : p0 u x y = if u.val < x.val ∧ u.val < y.val then 1 else 0 := by simp [p0, h1, h2, h3, d1, d2, d3]
        have hp02 : p0 x y u = if x.val < y.val ∧ x.val < u.val then 1 else 0 := by simp [p0, h1, h2, h3, d1, d2, d3]
        have hp03 : p0 y u x = if y.val < u.val ∧ y.val < x.val then 1 else 0 := by simp [p0, h1, h2, h3, d1, d2, d3]
        rw [hpC, hpD1, hpD2, hpD3, hp01, hp02, hp03]; split_ifs <;> first | omega | norm_num
      · simp [pC, pD, p0, h1, h2, h3, d1, d2, d3]
      · simp [pC, pD, p0, h1, h2, h3, d1, d2, d3]
      · exact absurd ⟨d2, d3⟩ (hM.2.2 x y u h2 h3 h1)
      · simp [pC, pD, p0, h1, h2, h3, d1, d2, d3]
      · exact absurd ⟨d3, d1⟩ (hM.2.2 y u x h3 h1 h2)
      · exact absurd ⟨d1, d2⟩ (hM.2.2 u x y h1 h2 h3)
      · exact absurd ⟨d1, d2⟩ (hM.2.2 u x y h1 h2 h3)
    · have hpC : pC u x y = 0 := by simp [pC, hC]
      have hpD1 : pD u x y = 0 := by dsimp [pD]; split_ifs with h; exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hC; rfl
      have hpD2 : pD x y u = 0 := by dsimp [pD]; split_ifs with h; exact absurd ⟨h.2.2.1, h.1, h.2.1⟩ hC; rfl
      have hpD3 : pD y u x = 0 := by dsimp [pD]; split_ifs with h; exact absurd ⟨h.2.1, h.2.2.1, h.1⟩ hC; rfl
      have hp01 : p0 u x y = 0 := by dsimp [p0]; split_ifs with h; exact absurd ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩ hC; rfl
      have hp02 : p0 x y u = 0 := by dsimp [p0]; split_ifs with h; exact absurd ⟨h.2.2.2.2.1, h.2.2.1, h.2.2.2.1⟩ hC; rfl
      have hp03 : p0 y u x = 0 := by dsimp [p0]; split_ifs with h; exact absurd ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.1⟩ hC; rfl
      rw [hpC, hpD1, hpD2, hpD3, hp01, hp02, hp03]; norm_num
  have hmoon := tournament_moon_three_cycle_identity T hM.1
  have hmoonR : 8 * (∑ u : Fin n, ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℝ)) +
      12 * tournamentScoreVar T = (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
    have hcast := congrArg (Int.cast (R := ℝ)) hmoon; push_cast at hcast
    have hW : 3 * ∑ u : Fin n, (2 * (T.outDeg u : ℝ) - ((n : ℝ) - 1)) ^ 2 = 12 * tournamentScoreVar T := by
      unfold tournamentScoreVar; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    linarith
  have hD1 := eulerian_dtm_exact_complement_conservation T D hM hEul
  rw [hC100_eq]; linarith

/-- Helper: single-orientation `E₁ E₂` forbidden-strip bound `(α - 1) C100 ≤ KM * M + ∑ max(Q1 δ_v, Q2 δ_v)`. -/
private lemma m43_strip_single_orientation {n d : ℕ} (hn : 2 ≤ n) (T D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (hM : IsTriangleFreeMarking T D) (hreg : D.DoublyRegular d)
    (α τ₂ : ℝ) (hα : 1 < α) (hτ2 : 0 < τ₂) :
    let N : ℝ := (n : ℝ) - 1
    let C100 : ℝ := ∑ v : Fin n, ∑ x ∈ D.outNbrs v, ∑ w ∈ T.inNbrs v \ D.inNbrs v,
      if T.adj x w = true ∧ D.adj x w = false then (1 : ℝ) else 0
    let M : ℝ := (outNbrNonadjSum D : ℝ)
    let τ₁ := α * τ₂
    let KM := (1 / 3 : ℝ) / τ₂
    let Q1 : ℝ → ℝ := fun δ => α * ((τ₁ / 2) * (N / 2 - (d : ℝ) - δ) ^ 2 - (N / 2 - (d : ℝ) - δ) * (2 * (d : ℝ) - N / 2 - δ))
    let Q2 : ℝ → ℝ := fun δ =>
      -(1 / (2 * τ₂)) * (max (2 * (d : ℝ) - N / 2 - δ) 0) ^ 2 + (τ₂ / 2) * (N / 2 - (d : ℝ) - δ) ^ 2 +
        (N / 2 - (d : ℝ) - δ) * ((α - 1) * (N / 2 - (d : ℝ) + δ) - (2 * (d : ℝ) - N / 2 - δ))
    (α - 1) * C100 ≤ KM * M + ∑ v : Fin n, max (Q1 ((T.outDeg v : ℝ) - N / 2)) (Q2 ((T.outDeg v : ℝ) - N / 2)) := by
  intro N C100 M τ₁ KM Q1 Q2
  -- Key pigeonhole per `(v, w)`: `N_v(w) ≤ |{x ∈ O_D(v) : B(x, w)}|`!
  have hpig : ∀ (v : Fin n) (w : Fin n), T.adj w v = true → D.adj w v = false →
      (((D.outNbrs v).filter fun x => (T.outNbrs v \ D.outNbrs v).card <
        (D.outNbrs x ∩ (T.outNbrs v \ D.outNbrs v)).card + (D.inNbrs w ∩ (T.outNbrs v \ D.outNbrs v)).card).card : ℝ) ≤
      ∑ x ∈ D.outNbrs v, if T.adj x w = true ∧ D.adj x w = false then (1 : ℝ) else 0 := by
    intro v w hTw hDw
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card (fun x hx => by
      obtain ⟨hxv, hgt⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hxv, ?_⟩
      set Yp := T.outNbrs v \ D.outNbrs v
      -- Pigeonhole inside `Yp`: `(D.outNbrs x ∩ Yp) ∩ (D.inNbrs w ∩ Yp)` is nonempty!
      have hne : ((D.outNbrs x ∩ Yp) ∩ (D.inNbrs w ∩ Yp)).Nonempty := by
        by_contra hemp
        have hdj : Disjoint (D.outNbrs x ∩ Yp) (D.inNbrs w ∩ Yp) :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
        have hsub : (D.outNbrs x ∩ Yp) ∪ (D.inNbrs w ∩ Yp) ⊆ Yp :=
          Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdj] at hc; omega
      obtain ⟨y, hy⟩ := hne
      have hxy : D.adj x y = true := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).1).2
      have hyw : D.adj y w = true := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hy).2).1).2
      have hne_xw : x ≠ w := by rintro rfl; rw [D.antisymm x y hxy] at hyw; cases hyw
      have hTxw : T.adj x w = true := by
        rcases hM.1 x w hne_xw with h1 | h2
        · exact h1
        · exact absurd ⟨hxy, hyw⟩ (hM.2.2 x y w (hM.2.1 x y hxy) (hM.2.1 y w hyw) h2)
      have hDxw : D.adj x w = false := Bool.eq_false_iff.mpr fun hDxw =>
        hM.2.2 v x w (hM.2.1 v x (Finset.mem_filter.mp hxv).2) hTxw hTw ⟨(Finset.mem_filter.mp hxv).2, hDxw⟩
      exact ⟨hTxw, hDxw⟩)
  -- Global identity: `∑_v ∑_{w ∈ Y_v⁻} η_{vw} = C100`!
  have hη_sum : ∑ v : Fin n, ∑ w ∈ T.inNbrs v \ D.inNbrs v,
      ((D.inNbrs w ∩ (T.outNbrs v \ D.outNbrs v)).card : ℝ) = C100 := by
    have hL : ∀ v : Fin n, ∑ w ∈ T.inNbrs v \ D.inNbrs v, ((D.inNbrs w ∩ (T.outNbrs v \ D.outNbrs v)).card : ℝ) =
        ∑ w : Fin n, ∑ y : Fin n,
          if T.adj w v = true ∧ D.adj w v = false ∧ D.adj y w = true ∧ T.adj v y = true ∧ D.adj v y = false then (1 : ℝ) else 0 := by
      intro v
      have hsf : T.inNbrs v \ D.inNbrs v = Finset.univ.filter (fun w => T.adj w v = true ∧ D.adj w v = false) := by
        ext w; simp [OrientedDigraph.inNbrs]
      rw [hsf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : T.adj w v = true ∧ D.adj w v = false
      · rw [ite_eq_left hw]
        have hiy : D.inNbrs w ∩ (T.outNbrs v \ D.outNbrs v) =
            Finset.univ.filter (fun y => D.adj y w = true ∧ T.adj v y = true ∧ D.adj v y = false) := by
          ext y; simp [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs]
        rw [hiy, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun y _ => by
          simp only [hw.1, hw.2, true_and, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      · rw [ite_eq_right hw]; symm
        exact Finset.sum_eq_zero fun y _ => ite_eq_right (fun h => hw ⟨h.1, h.2.1⟩)
    have hR : C100 = ∑ v : Fin n, ∑ x : Fin n, ∑ w : Fin n,
        if D.adj v x = true ∧ T.adj w v = true ∧ D.adj w v = false ∧ T.adj x w = true ∧ D.adj x w = false then (1 : ℝ) else 0 := by
      dsimp only [C100]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold OrientedDigraph.outNbrs
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : D.adj v x = true
      · rw [ite_eq_left hx]
        have hsf : T.inNbrs v \ D.inNbrs v = Finset.univ.filter (fun w => T.adj w v = true ∧ D.adj w v = false) := by
          ext w; simp [OrientedDigraph.inNbrs]
        rw [hsf, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => by simp only [hx, true_and]; split_ifs <;> tauto
      · rw [ite_eq_right hx]; symm
        exact Finset.sum_eq_zero fun w _ => ite_eq_right (fun h => hx h.1)
    simp_rw [hL]; rw [hR]
    -- Reindex `(v, w, y) ↦ (y, w, v)` (cyclic permutation of the 3-cycle)!
    calc ∑ v, ∑ w, ∑ y, (if T.adj w v = true ∧ D.adj w v = false ∧ D.adj y w = true ∧ T.adj v y = true ∧ D.adj v y = false then (1 : ℝ) else 0)
        = ∑ w, ∑ v, ∑ y, (if T.adj w v = true ∧ D.adj w v = false ∧ D.adj y w = true ∧ T.adj v y = true ∧ D.adj v y = false then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ w, ∑ y, ∑ v, (if T.adj w v = true ∧ D.adj w v = false ∧ D.adj y w = true ∧ T.adj v y = true ∧ D.adj v y = false then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y, ∑ w, ∑ v, (if T.adj w v = true ∧ D.adj w v = false ∧ D.adj y w = true ∧ T.adj v y = true ∧ D.adj v y = false then (1 : ℝ) else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => by
            split_ifs <;> tauto
  -- Per-vertex AM–GM bound on `y_v⁻ * Φ_α(v)`!
  have hper_v : ∀ v : Fin n,
      α * (∑ w ∈ T.inNbrs v \ D.inNbrs v, ((D.inNbrs w ∩ (T.outNbrs v \ D.outNbrs v)).card : ℝ)) -
      (∑ x ∈ D.outNbrs v, ∑ w ∈ T.inNbrs v \ D.inNbrs v, if T.adj x w = true ∧ D.adj x w = false then (1 : ℝ) else 0) ≤
      KM * (nonadjPairCount D (D.outNbrs v) : ℝ) +
        max (Q1 ((T.outDeg v : ℝ) - N / 2)) (Q2 ((T.outDeg v : ℝ) - N / 2)) := by
    intro v
    -- Build the `γ = 1/3` backward-arc ordering of `D.outNbrs v` from `qfree4_subset_exists_fas_le_third_gaps`!
    obtain ⟨ord0, hord0⟩ := qfree4_subset_exists_fas_le_third_gaps D hfree (D.outNbrs v)
    have hdv : (D.outNbrs v).card = d := hreg.1 v
    let eRev : Fin d ≃ Fin (D.outNbrs v).card := (finCongr hdv.symm).trans
      { toFun := fun i => ⟨(D.outNbrs v).card - 1 - i.val, by have := i.isLt; omega⟩
        invFun := fun i => ⟨(D.outNbrs v).card - 1 - i.val, by have := i.isLt; omega⟩
        left_inv := fun i => Fin.ext (by dsimp; have := i.isLt; omega)
        right_inv := fun i => Fin.ext (by dsimp; have := i.isLt; omega) }
    let ord : Fin d ≃ D.outNbrs v := eRev.trans ord0
    have hB : (∑ i : Fin d, ∑ j : Fin d, if j.val < i.val ∧ D.adj (ord i).1 (ord j).1 = true then (1 : ℝ) else 0) ≤
        (1 / 3 : ℝ) * (nonadjPairCount D (D.outNbrs v) : ℝ) := by
      have heq_sum : (∑ i : Fin d, ∑ j : Fin d, if j.val < i.val ∧ D.adj (ord i).1 (ord j).1 = true then (1 : ℕ) else 0) =
          ∑ i : Fin (D.outNbrs v).card, ∑ j : Fin (D.outNbrs v).card,
            if i.val < j.val ∧ D.adj (ord0 i).1 (ord0 j).1 = true then 1 else 0 := by
        rw [← Equiv.sum_comp eRev]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp eRev]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hilt : (eRev i).val < (eRev j).val ↔ j.val < i.val := by
          dsimp [eRev]; have := i.isLt; have := j.isLt; omega
        simp only [ord, Equiv.trans_apply, hilt]; rfl
      have hnat : 3 * ∑ i : Fin d, ∑ j : Fin d,
          (if j.val < i.val ∧ D.adj (ord i).1 (ord j).1 = true then 1 else 0) ≤
          nonadjPairCount D (D.outNbrs v) := by rw [heq_sum]; exact hord0
      have hR : 3 * (∑ i : Fin d, ∑ j : Fin d,
          if j.val < i.val ∧ D.adj (ord i).1 (ord j).1 = true then (1 : ℝ) else 0) ≤
          (nonadjPairCount D (D.outNbrs v) : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).mpr hnat; push_cast at this; exact this
      linarith
    set Yp := T.outNbrs v \ D.outNbrs v
    set Ym := T.inNbrs v \ D.inNbrs v
    set δ := (T.outDeg v : ℝ) - N / 2
    -- Exact sizes: `|Yp| = N/2 - d + δ`, `|Ym| = N/2 - d - δ`, `av = d - |Yp| = 2d - N/2 - δ`!
    have hD_sub_out : D.outNbrs v ⊆ T.outNbrs v := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM.2.1 v x (Finset.mem_filter.mp hx).2⟩
    have hD_sub_in : D.inNbrs v ⊆ T.inNbrs v := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM.2.1 x v (Finset.mem_filter.mp hx).2⟩
    have hT_deg_sum : T.outDeg v + T.inDeg v = n - 1 := by
      have hdj : Disjoint (T.outNbrs v) (T.inNbrs v) := Finset.disjoint_left.mpr fun x h1 h2 => by
        have := T.antisymm v x (Finset.mem_filter.mp h1).2; rw [(Finset.mem_filter.mp h2).2] at this; cases this
      change (T.outNbrs v).card + (T.inNbrs v).card = n - 1
      rw [← Finset.card_union_of_disjoint hdj]
      have hu : T.outNbrs v ∪ T.inNbrs v = Finset.univ.erase v := by
        ext x; simp only [Finset.mem_union, OrientedDigraph.outNbrs, OrientedDigraph.inNbrs,
          Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro (h | h) <;> refine ⟨fun heq => (by subst heq; rw [T.irrefl] at h; cases h), trivial⟩
        · rintro ⟨hne, _⟩; exact hM.1 v x (Ne.symm hne)
      rw [hu, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
    have hyp_eq : (Yp.card : ℝ) = N / 2 - (d : ℝ) + δ := by
      have hcard : Yp.card = T.outDeg v - d := by
        dsimp only [Yp]; rw [Finset.card_sdiff_of_subset hD_sub_out]; exact congrArg (T.outDeg v - ·) hdv
      have hle : d ≤ T.outDeg v := hdv ▸ Finset.card_le_card hD_sub_out
      rw [hcard, Nat.cast_sub hle]; dsimp only [δ]; ring
    have hym_eq : (Ym.card : ℝ) = N / 2 - (d : ℝ) - δ := by
      have hcard : Ym.card = T.inDeg v - d := by
        dsimp only [Ym]; rw [Finset.card_sdiff_of_subset hD_sub_in]; exact congrArg (T.inDeg v - ·) (hreg.2 v)
      have hle : d ≤ T.inDeg v := hreg.2 v ▸ Finset.card_le_card hD_sub_in
      have hsumR : (T.outDeg v : ℝ) + (T.inDeg v : ℝ) = N := by
        have := (congrArg (Nat.cast (R := ℝ)) hT_deg_sum)
        push_cast at this; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this; exact this
      rw [hcard, Nat.cast_sub hle]; dsimp only [δ]; linarith
    -- Sum `pointwise_forbidden_strip_linear_bound` over `w ∈ Ym`!
    set Mv := (nonadjPairCount D (D.outNbrs v) : ℝ)
    set av := (d : ℝ) - (Yp.card : ℝ)
    set sv := Real.sqrt (2 * (1 / 3 : ℝ) * Mv)
    set rv := Real.sqrt (max (2 * (1 / 3 : ℝ) * Mv - (max av 0) ^ 2) 0)
    set Φ := max (α * (sv - av)) ((α - 1) * (Yp.card : ℝ) - av + rv)
    have hsum_w : α * (∑ w ∈ Ym, ((D.inNbrs w ∩ Yp).card : ℝ)) - (Ym.card : ℝ) * Φ ≤
        ∑ x ∈ D.outNbrs v, ∑ w ∈ Ym, if T.adj x w = true ∧ D.adj x w = false then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      calc (∑ w ∈ Ym, α * ((D.inNbrs w ∩ Yp).card : ℝ)) - (Ym.card : ℝ) * Φ
          = ∑ w ∈ Ym, (α * ((D.inNbrs w ∩ Yp).card : ℝ) - Φ) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ Ym, (((D.outNbrs v).filter fun x => Yp.card <
              (D.outNbrs x ∩ Yp).card + (D.inNbrs w ∩ Yp).card).card : ℝ) :=
              Finset.sum_le_sum fun w hw => by
                have hw' : T.adj w v = true ∧ D.adj w v = false := by
                  simp only [Ym, Finset.mem_sdiff, OrientedDigraph.inNbrs, Finset.mem_filter,
                    Finset.mem_univ, true_and, Bool.not_eq_true] at hw; exact hw
                exact (pointwise_forbidden_strip_linear_bound T D hM hreg v (1 / 3) (by norm_num) (by norm_num)
                  ord hB α hα w hw').2
        _ ≤ ∑ w ∈ Ym, ∑ x ∈ D.outNbrs v, if T.adj x w = true ∧ D.adj x w = false then (1 : ℝ) else 0 :=
              Finset.sum_le_sum fun w hw => by
                have hw' : T.adj w v = true ∧ D.adj w v = false := by
                  simp only [Ym, Finset.mem_sdiff, OrientedDigraph.inNbrs, Finset.mem_filter,
                    Finset.mem_univ, true_and, Bool.not_eq_true] at hw; exact hw
                exact hpig v w hw'.1 hw'.2
    -- Apply matched-slope AM–GM (`τ₁ = α τ₂`) on `(Ym.card : ℝ) * Φ`!
    have hτ1_pos : 0 < τ₁ := mul_pos (by linarith) hτ2
    have hbr1 : (Ym.card : ℝ) * (α * (sv - av)) ≤ KM * Mv + Q1 δ := by
      have ham : (Ym.card : ℝ) * sv ≤ (1 / 3 : ℝ) * Mv / τ₁ + (τ₁ / 2) * (Ym.card : ℝ) ^ 2 := by
        have hsq : 0 ≤ (τ₁ * (Ym.card : ℝ) - sv) ^ 2 := sq_nonneg _
        have hsv_sq : sv ^ 2 = 2 * (1 / 3 : ℝ) * Mv := Real.sq_sqrt (by positivity)
        have hmul : 2 * τ₁ * ((Ym.card : ℝ) * sv) ≤
            2 * τ₁ * ((1 / 3 : ℝ) * Mv / τ₁ + (τ₁ / 2) * (Ym.card : ℝ) ^ 2) := by
          have hrhs : 2 * τ₁ * ((1 / 3 : ℝ) * Mv / τ₁ + (τ₁ / 2) * (Ym.card : ℝ) ^ 2) =
              2 * (1 / 3 : ℝ) * Mv + τ₁ ^ 2 * (Ym.card : ℝ) ^ 2 := by
            field_simp [ne_of_gt hτ1_pos]
          rw [hrhs]; nlinarith only [hsq, hsv_sq]
        exact le_of_mul_le_mul_left hmul (by linarith only [hτ1_pos])
      have hav_eq : av = 2 * (d : ℝ) - N / 2 - δ := by dsimp only [av]; linarith only [hyp_eq]
      have hcoef : α * ((1 / 3 : ℝ) * Mv / τ₁) = KM * Mv := by
        dsimp only [τ₁, KM]; field_simp [ne_of_gt hτ2, show α ≠ 0 by linarith only [hα]]
      dsimp only [Q1]; rw [← hym_eq, ← hav_eq]; nlinarith only [hα, ham, hcoef]
    have hbr2 : (Ym.card : ℝ) * ((α - 1) * (Yp.card : ℝ) - av + rv) ≤ KM * Mv + Q2 δ := by
      have ham : (Ym.card : ℝ) * rv ≤
          ((1 / 3 : ℝ) * Mv - (max av 0) ^ 2 / 2) / τ₂ + (τ₂ / 2) * (Ym.card : ℝ) ^ 2 := by
        have hpos_R : 0 ≤ 2 * (1 / 3 : ℝ) * Mv - (max av 0) ^ 2 := by
          by_cases hle : Yp.card ≤ d
          · have hsum_ge : (d - Yp.card) * (d - Yp.card) ≤
                2 * ∑ i : Fin d, ∑ j : Fin d, if j.val < i.val ∧ D.adj (ord i).1 (ord j).1 = true then 1 else 0 := by
              have hper_i : ∀ i : Fin d, i.val + 1 - Yp.card ≤
                  ∑ j : Fin d, if j.val < i.val ∧ D.adj (ord i).1 (ord j).1 = true then 1 else 0 := fun i => by
                have hxi_le : (D.outNbrs (ord i).1 ∩ Yp).card ≤ Yp.card := Finset.card_le_card Finset.inter_subset_right
                have hdisj : Disjoint (D.outNbrs (ord i).1 ∩ D.outNbrs v) (D.outNbrs (ord i).1 ∩ Yp) :=
                  Finset.disjoint_left.mpr fun u h1 h2 =>
                    (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
                have hunion : (D.outNbrs (ord i).1 ∩ D.outNbrs v) ∪ (D.outNbrs (ord i).1 ∩ Yp) = D.outNbrs (ord i).1 := by
                  ext u; simp only [Finset.mem_union, Finset.mem_inter, Yp, Finset.mem_sdiff]
                  constructor
                  · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
                  · intro hxu
                    by_cases hvu : u ∈ D.outNbrs v
                    · exact Or.inl ⟨hxu, hvu⟩
                    · refine Or.inr ⟨hxu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hvu⟩
                      have hvx := (Finset.mem_filter.mp (ord i).2).2
                      have hxu' := (Finset.mem_filter.mp hxu).2
                      have hne : v ≠ u := by rintro rfl; rw [D.antisymm v _ hvx] at hxu'; cases hxu'
                      rcases hM.1 v u hne with h1 | h2
                      · exact h1
                      · exact absurd ⟨hvx, hxu'⟩ (hM.2.2 v (ord i).1 u (hM.2.1 _ _ hvx) (hM.2.1 _ _ hxu') h2)
                have htot : (D.outNbrs (ord i).1 ∩ D.outNbrs v).card + (D.outNbrs (ord i).1 ∩ Yp).card = d := by
                  rw [← Finset.card_union_of_disjoint hdisj, hunion]; exact hreg.1 (ord i).1
                have hs_eq : (D.outNbrs (ord i).1 ∩ D.outNbrs v).card =
                    ∑ j : Fin d, if D.adj (ord i).1 (ord j).1 = true then 1 else 0 := by
                  have h1 : D.outNbrs (ord i).1 ∩ D.outNbrs v =
                      (D.outNbrs v).filter fun y => D.adj (ord i).1 y = true := by
                    ext y; simp [OrientedDigraph.outNbrs, and_comm]
                  rw [h1, Finset.card_filter, ← Finset.sum_coe_sort (D.outNbrs v), ← Equiv.sum_comp ord]
                have hgt_card : (∑ j : Fin d, if i.val < j.val then 1 else 0) = d - 1 - i.val := by
                  rw [← Finset.card_filter]
                  have hbij : (Finset.univ.filter fun j : Fin d => i.val < j.val).card =
                      (Finset.univ : Finset (Fin (d - 1 - i.val))).card :=
                    Finset.card_bij (fun j hj => ⟨j.val - (i.val + 1), by
                        have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega⟩)
                      (fun _ _ => Finset.mem_univ _)
                      (fun j1 hj1 j2 hj2 heq => Fin.ext (by
                        have h1 := (Finset.mem_filter.mp hj1).2; have h2 := (Finset.mem_filter.mp hj2).2
                        have hv := congrArg Fin.val heq; dsimp at hv; omega))
                      (fun k _ => ⟨⟨i.val + 1 + k.val, by omega⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
                  rw [hbij, Finset.card_fin]
                have hle_s : (D.outNbrs (ord i).1 ∩ D.outNbrs v).card ≤ (d - 1 - i.val) +
                    ∑ j : Fin d, if j.val < i.val ∧ D.adj (ord i).1 (ord j).1 = true then 1 else 0 := by
                  rw [hs_eq]
                  calc _ ≤ ∑ j : Fin d, ((if i.val < j.val then 1 else 0) +
                        (if j.val < i.val ∧ D.adj (ord i).1 (ord j).1 = true then 1 else 0)) :=
                      Finset.sum_le_sum fun j _ => by
                        rcases lt_trichotomy j.val i.val with hlt | heq | hgt
                        · simp [hlt, show ¬(i.val < j.val) by omega]
                        · have : j = i := Fin.ext heq; subst this; simp [D.irrefl]
                        · simp [hgt, show ¬(j.val < i.val) by omega]; split_ifs <;> omega
                    _ = _ := by rw [Finset.sum_add_distrib, hgt_card]
                have := i.isLt; omega
              have htail : (d - Yp.card) * (d - Yp.card) ≤ 2 * ∑ i : Fin d, (i.val + 1 - Yp.card) := by
                have hsum_t : (∑ i : Fin d, (i.val + 1 - Yp.card)) = ∑ t ∈ Finset.range (d - Yp.card), (t + 1) := by
                  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => Yp.card ≤ i.val)]
                  have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬Yp.card ≤ i.val), (i.val + 1 - Yp.card) = 0 :=
                    Finset.sum_eq_zero fun i hi => by have := (Finset.mem_filter.mp hi).2; omega
                  rw [h0, add_zero]
                  refine Finset.sum_bij (fun i _ => i.val - Yp.card) (fun i hi => ?_) (fun i1 hi1 i2 hi2 heq => ?_)
                    (fun t ht => ?_) (fun i hi => ?_)
                  · have := (Finset.mem_filter.mp hi).2; have := i.isLt; exact Finset.mem_range.mpr (by omega)
                  · have h1 := (Finset.mem_filter.mp hi1).2; have h2 := (Finset.mem_filter.mp hi2).2; exact Fin.ext (by omega)
                  · have ht' := Finset.mem_range.mp ht
                    exact ⟨⟨Yp.card + t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
                  · have := (Finset.mem_filter.mp hi).2; omega
                rw [hsum_t]
                clear hsum_t hper_i
                induction (d - Yp.card) with
                | zero => simp
                | succ k ih => rw [Finset.sum_range_succ]; nlinarith
              have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hper_i i
              omega
            have hR : ((d - Yp.card : ℕ) : ℝ) * ((d - Yp.card : ℕ) : ℝ) ≤ 2 * (1 / 3 : ℝ) * Mv := by
              have h1 := (Nat.cast_le (α := ℝ)).mpr hsum_ge
              simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h1
              dsimp only [Mv]; linarith [h1, hB]
            have hav_eq : max av 0 = ((d - Yp.card : ℕ) : ℝ) := by
              have : av = ((d - Yp.card : ℕ) : ℝ) := by dsimp [av]; rw [Nat.cast_sub hle]
              rw [this, max_eq_left (Nat.cast_nonneg _)]
            rw [hav_eq, sq]; linarith
          · have hav_neg : av ≤ 0 := by
              dsimp only [av]
              have hlt : (d : ℝ) < (Yp.card : ℝ) := by exact_mod_cast (not_le.mp hle)
              linarith
            rw [max_eq_right hav_neg, zero_pow two_ne_zero, sub_zero]; positivity
        have hsq : 0 ≤ (τ₂ * (Ym.card : ℝ) - rv) ^ 2 := sq_nonneg _
        have hrv_sq : rv ^ 2 = 2 * (1 / 3 : ℝ) * Mv - (max av 0) ^ 2 := by
          dsimp only [rv]; rw [max_eq_left hpos_R, Real.sq_sqrt hpos_R]
        have hmul : 2 * τ₂ * ((Ym.card : ℝ) * rv) ≤
            2 * τ₂ * (((1 / 3 : ℝ) * Mv - (max av 0) ^ 2 / 2) / τ₂ + (τ₂ / 2) * (Ym.card : ℝ) ^ 2) := by
          have hrhs : 2 * τ₂ * (((1 / 3 : ℝ) * Mv - (max av 0) ^ 2 / 2) / τ₂ + (τ₂ / 2) * (Ym.card : ℝ) ^ 2) =
              (2 * (1 / 3 : ℝ) * Mv - (max av 0) ^ 2) + τ₂ ^ 2 * (Ym.card : ℝ) ^ 2 := by
            field_simp [ne_of_gt hτ2]
          rw [hrhs]; nlinarith only [hsq, hrv_sq]
        exact le_of_mul_le_mul_left hmul (by linarith only [hτ2])
      have hav_eq : av = 2 * (d : ℝ) - N / 2 - δ := by dsimp only [av]; linarith only [hyp_eq]
      have hcoef : ((1 / 3 : ℝ) * Mv - (max av 0) ^ 2 / 2) / τ₂ = KM * Mv - (1 / (2 * τ₂)) * (max av 0) ^ 2 := by
        dsimp only [KM]; ring
      dsimp only [Q2]; rw [← hym_eq, ← hyp_eq, ← hav_eq]; linarith only [ham, hcoef]
    have hYM_nn : 0 ≤ (Ym.card : ℝ) := Nat.cast_nonneg _
    have hmul_max : (Ym.card : ℝ) * Φ = max ((Ym.card : ℝ) * (α * (sv - av))) ((Ym.card : ℝ) * ((α - 1) * (Yp.card : ℝ) - av + rv)) := by
      dsimp only [Φ]; exact mul_max_of_nonneg _ _ hYM_nn
    have hmax_le : (Ym.card : ℝ) * Φ ≤ KM * Mv + max (Q1 δ) (Q2 δ) := by
      rw [hmul_max]; exact max_le (le_trans hbr1 (add_le_add le_rfl (le_max_left _ _)))
        (le_trans hbr2 (add_le_add le_rfl (le_max_right _ _)))
    linarith only [hsum_w, hmax_le]
  -- Sum `hper_v` over all `v : Fin n` and substitute `hη_sum`!
  have hsum_all := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hper_v v
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hη_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
  have hM_eq : (∑ v : Fin n, (nonadjPairCount D (D.outNbrs v) : ℝ)) = M := by
    dsimp only [M, outNbrNonadjSum]; push_cast; rfl
  rw [hM_eq] at hsum_all
  change α * C100 - C100 ≤ _ at hsum_all
  linarith

/-- Helper: in any doubly `d`-regular oriented digraph `D`, reversing all arcs preserves `outNbrNonadjSum`. -/
private lemma m43_outNbrNonadjSum_rev {n d : ℕ} (D : OrientedDigraph n) (hreg : D.DoublyRegular d) :
    (outNbrNonadjSum D.rev : ℝ) = (outNbrNonadjSum D : ℝ) := by
  have hrev_reg : D.rev.DoublyRegular d :=
    ⟨fun v => by change (D.rev.outNbrs v).card = d; rw [OrientedDigraph.rev_outNbrs]; exact hreg.2 v,
     fun v => by change (D.rev.inNbrs v).card = d; rw [OrientedDigraph.rev_inNbrs]; exact hreg.1 v⟩
  have htri_eq : ∀ E : OrientedDigraph n, E.DoublyRegular d →
      2 * outNbrNonadjSum E + 2 * (∑ u : Fin n, ∑ y : Fin n, ∑ x : Fin n,
        if E.adj u y = true ∧ E.adj y x = true ∧ E.adj u x = true then 1 else 0) =
      n * (d * (d - 1)) := fun E hEr => by
    have hper : ∀ v : Fin n, 2 * nonadjPairCount E (E.outNbrs v) +
        2 * ∑ y ∈ E.outNbrs v, ∑ x ∈ E.outNbrs v, (if E.adj y x = true then 1 else 0) = d * (d - 1) := fun v => by
      have h1 : 2 * nonadjPairCount E (E.outNbrs v) =
          ∑ y ∈ E.outNbrs v, ∑ x ∈ E.outNbrs v,
            if y ≠ x ∧ E.adj y x = false ∧ E.adj x y = false then 1 else 0 := by
        unfold nonadjPairCount
        have hsw : (∑ y ∈ E.outNbrs v, ∑ x ∈ E.outNbrs v,
            if y.val < x.val ∧ E.adj y x = false ∧ E.adj x y = false then 1 else 0) =
            ∑ y ∈ E.outNbrs v, ∑ x ∈ E.outNbrs v,
              if x.val < y.val ∧ E.adj y x = false ∧ E.adj x y = false then 1 else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
            split_ifs <;> tauto
        rw [two_mul]; conv_lhs => arg 2; rw [hsw]
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => by
          rcases lt_trichotomy y.val x.val with h | h | h
          · have hne : y ≠ x := fun heq => by subst heq; omega
            simp [h, show ¬(x.val < y.val) by omega, hne]
          · have heq : y = x := Fin.ext h; subst heq; simp
          · have hne : y ≠ x := fun heq => by subst heq; omega
            simp [h, show ¬(y.val < x.val) by omega, hne]
      have h2 : 2 * ∑ y ∈ E.outNbrs v, ∑ x ∈ E.outNbrs v, (if E.adj y x = true then 1 else 0) =
          ∑ y ∈ E.outNbrs v, ∑ x ∈ E.outNbrs v,
            ((if E.adj y x = true then 1 else 0) + (if E.adj x y = true then 1 else 0)) := by
        rw [two_mul]; conv_lhs => arg 2; rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => Finset.sum_add_distrib.symm
      rw [h1, h2, ← Finset.sum_add_distrib]
      calc _ = ∑ y ∈ E.outNbrs v, ∑ x ∈ E.outNbrs v, (if y ≠ x then 1 else 0) :=
            Finset.sum_congr rfl fun y _ => by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => by
                by_cases hyx : y = x
                · subst hyx; simp [E.irrefl]
                · cases h1 : E.adj y x <;> cases h2 : E.adj x y
                  · simp [hyx]
                  · simp [hyx]
                  · simp [hyx]
                  · rw [E.antisymm y x h1] at h2; cases h2
        _ = ∑ y ∈ E.outNbrs v, ((E.outNbrs v).erase y).card := Finset.sum_congr rfl fun y _ => by
              rw [← Finset.card_filter]; congr 1; ext x; simp [Finset.mem_erase, ne_comm, and_comm]
        _ = ∑ _y ∈ E.outNbrs v, (d - 1) := Finset.sum_congr rfl fun y hy => by
              have hdv : (E.outNbrs v).card = d := hEr.1 v
              rw [Finset.card_erase_of_mem hy, hdv]
        _ = d * (d - 1) := by
              have hdv : (E.outNbrs v).card = d := hEr.1 v
              rw [Finset.sum_const, smul_eq_mul, hdv]
    have htot := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => hper v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, smul_eq_mul] at htot
    have htri : (∑ v : Fin n, ∑ y ∈ E.outNbrs v, ∑ x ∈ E.outNbrs v, if E.adj y x = true then 1 else 0) =
        ∑ u : Fin n, ∑ y : Fin n, ∑ x : Fin n,
          if E.adj u y = true ∧ E.adj y x = true ∧ E.adj u x = true then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold OrientedDigraph.outNbrs
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ => ?_
      by_cases huy : E.adj u y = true
      · rw [ite_eq_left huy, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => by simp only [huy, true_and]; split_ifs <;> tauto
      · rw [ite_eq_right huy]; symm
        exact Finset.sum_eq_zero fun x _ => ite_eq_right (fun h => huy h.1)
    rw [htri] at htot; exact htot
  have h1 := htri_eq D hreg
  have h2 := htri_eq D.rev hrev_reg
  have htri_rev : (∑ u : Fin n, ∑ y : Fin n, ∑ x : Fin n,
        if D.rev.adj u y = true ∧ D.rev.adj y x = true ∧ D.rev.adj u x = true then 1 else 0) =
      ∑ u : Fin n, ∑ y : Fin n, ∑ x : Fin n,
        if D.adj u y = true ∧ D.adj y x = true ∧ D.adj u x = true then 1 else 0 := by
    calc ∑ u, ∑ y, ∑ x, (if D.adj y u = true ∧ D.adj x y = true ∧ D.adj x u = true then 1 else 0)
        = ∑ y, ∑ u, ∑ x, (if D.adj y u = true ∧ D.adj x y = true ∧ D.adj x u = true then 1 else 0) := Finset.sum_comm
      _ = ∑ y, ∑ x, ∑ u, (if D.adj y u = true ∧ D.adj x y = true ∧ D.adj x u = true then 1 else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ u, (if D.adj y u = true ∧ D.adj x y = true ∧ D.adj x u = true then 1 else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => by
            split_ifs <;> tauto
  have hnat : outNbrNonadjSum D.rev = outNbrNonadjSum D := by omega
  exact_mod_cast hnat

/-- Helper: scale-homogeneity of the strip quadratic envelope `max(Q1, Q2)` under `δ ↦ δ * N`. -/
private lemma m43_strip_scale_max (α τ₂ N d u t : ℝ) (hN_pos : 0 < N) (huN : d = u * N) :
    N ^ 2 * max
      (α * ((α * τ₂ / 2) * ((1 / 2 - u) - t) ^ 2 - ((1 / 2 - u) - t) * ((2 * u - 1 / 2) - t)))
      (-(1 / (2 * τ₂)) * (max ((2 * u - 1 / 2) - t) 0) ^ 2 + (τ₂ / 2) * ((1 / 2 - u) - t) ^ 2 +
        ((1 / 2 - u) - t) * ((α - 1) * ((1 / 2 - u) + t) - ((2 * u - 1 / 2) - t))) =
    max
      (α * ((α * τ₂ / 2) * (N / 2 - d - t * N) ^ 2 - (N / 2 - d - t * N) * (2 * d - N / 2 - t * N)))
      (-(1 / (2 * τ₂)) * (max (2 * d - N / 2 - t * N) 0) ^ 2 + (τ₂ / 2) * (N / 2 - d - t * N) ^ 2 +
        (N / 2 - d - t * N) * ((α - 1) * (N / 2 - d + t * N) - (2 * d - N / 2 - t * N))) := by
  rw [mul_max_of_nonneg _ _ (sq_nonneg N)]
  congr 1
  · rw [huN]; ring
  · have hmaxN : N * max ((2 * u - 1 / 2) - t) 0 = max (2 * d - N / 2 - t * N) 0 := by
      rw [mul_max_of_nonneg _ _ (le_of_lt hN_pos), mul_zero, huN]; ring_nf
    have hsqN : N ^ 2 * (max ((2 * u - 1 / 2) - t) 0) ^ 2 = (max (2 * d - N / 2 - t * N) 0) ^ 2 := by
      rw [← hmaxN, mul_pow]
    have h1 : N ^ 2 * (-(1 / (2 * τ₂)) * (max ((2 * u - 1 / 2) - t) 0) ^ 2) =
        -(1 / (2 * τ₂)) * (max (2 * d - N / 2 - t * N) 0) ^ 2 := by
      rw [← hsqN]; ring
    have h2 : N ^ 2 * ((τ₂ / 2) * ((1 / 2 - u) - t) ^ 2 +
        ((1 / 2 - u) - t) * ((α - 1) * ((1 / 2 - u) + t) - ((2 * u - 1 / 2) - t))) =
        (τ₂ / 2) * (N / 2 - d - t * N) ^ 2 +
        (N / 2 - d - t * N) * ((α - 1) * (N / 2 - d + t * N) - (2 * d - N / 2 - t * N)) := by
      rw [huN]; ring
    calc N ^ 2 * (-(1 / (2 * τ₂)) * (max ((2 * u - 1 / 2) - t) 0) ^ 2 + (τ₂ / 2) * ((1 / 2 - u) - t) ^ 2 +
            ((1 / 2 - u) - t) * ((α - 1) * ((1 / 2 - u) + t) - ((2 * u - 1 / 2) - t)))
        = N ^ 2 * (-(1 / (2 * τ₂)) * (max ((2 * u - 1 / 2) - t) 0) ^ 2) +
          N ^ 2 * ((τ₂ / 2) * ((1 / 2 - u) - t) ^ 2 +
            ((1 / 2 - u) - t) * ((α - 1) * ((1 / 2 - u) + t) - ((2 * u - 1 / 2) - t))) := by ring
      _ = _ := by rw [h1, h2]; ring

/-- Generic exact-certificate engine for the doubly `d`-regular `QFree(4)` `E₁ E₂` forbidden-strip bound (`V64` Thm 2.1). -/
private lemma doublyRegular_qfree4_strip_master_cert {n d : ℕ} (hn : 2 ≤ n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (hreg : D.DoublyRegular d)
    (α τ₂ uStar : ℝ) (hα : 1 < α) (hτ2 : 0 < τ₂) (hKM : α - 1 < (1 / 3 : ℝ) / τ₂)
    (huStar_lo : 1 / 4 < uStar)
    (hquad : ∀ (u δ : ℝ), uStar ≤ u → u ≤ 1 / 2 → 0 ≤ δ →
      let y := 1 / 2 - u
      let a := 2 * u - 1 / 2
      let τ₁ := α * τ₂
      let cW := ((1 / 3 : ℝ) / τ₂ - (α - 1)) / 2
      let Q1 : ℝ → ℝ := fun t => α * ((τ₁ / 2) * (y - t) ^ 2 - (y - t) * (a - t))
      let Q2 : ℝ → ℝ := fun t =>
        -(1 / (2 * τ₂)) * (max (a - t) 0) ^ 2 + (τ₂ / 2) * (y - t) ^ 2 +
          (y - t) * ((α - 1) * (y + t) - (a - t))
      (max (Q1 δ) (Q2 δ) + max (Q1 (-δ)) (Q2 (-δ))) / 2 - cW * δ ^ 2 ≤
        ((α - 1) / 2) * u ^ 2 - cW * (1 / 12 - u ^ 2)) :
    (d : ℝ) < uStar * ((n : ℝ) - 1) := by
  set N : ℝ := (n : ℝ) - 1
  have hN_pos : 0 < N := by
    dsimp only [N]
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set u : ℝ := (d : ℝ) / N
  by_contra hge; push Not at hge
  have hu_ge : uStar ≤ u := (le_div_iff₀ hN_pos).mpr hge
  have h2d_le : 2 * d ≤ n - 1 := by
    have hdisj : Disjoint (D.outNbrs ⟨0, by omega⟩) (D.inNbrs ⟨0, by omega⟩) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        have := D.antisymm _ _ (Finset.mem_filter.mp h1).2
        rw [(Finset.mem_filter.mp h2).2] at this; cases this
    have hsub : D.outNbrs ⟨0, by omega⟩ ∪ D.inNbrs ⟨0, by omega⟩ ⊆ Finset.univ.erase ⟨0, by omega⟩ := by
      intro x hx; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      rcases Finset.mem_union.mp hx with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; rw [D.irrefl] at this; cases this
      · have := (Finset.mem_filter.mp h2).2; rw [D.irrefl] at this; cases this
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hc
    have h1 : (D.outNbrs ⟨0, by omega⟩).card = d := hreg.1 ⟨0, by omega⟩
    have h2 : (D.inNbrs ⟨0, by omega⟩).card = d := hreg.2 ⟨0, by omega⟩
    omega
  have hu_le : u ≤ 1 / 2 := by
    rw [div_le_iff₀ hN_pos]
    have h2dR : 2 * (d : ℝ) ≤ N := by
      have := (Nat.cast_le (α := ℝ)).mpr h2d_le; push_cast at this
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this; exact this
    linarith
  have hEul : D.IsEulerian := fun v => (hreg.1 v).trans (hreg.2 v).symm
  obtain ⟨T, hM⟩ := qfree4_exists_host_tournament D hfree
  -- Apply `m43_strip_single_orientation` to BOTH `(T, D)` and `(T.rev, D.rev)`!
  have hrev_free : ¬D.rev.hasDirectedCycleLe 4 := by
    rintro ⟨L, hL1, hL4, v, hw⟩
    have hback : ∀ (t : ℕ) (a b : Fin n), D.rev.hasWalk t a b → D.hasWalk t b a := fun t => by
      induction t with
      | zero => intro a b h; exact h.symm
      | succ t ih => intro a b ⟨w, haw, hwb⟩; exact D.hasWalk_trans (ih w b hwb) ⟨a, haw, rfl⟩
    exact hfree ⟨L, hL1, hL4, v, hback L v v hw⟩
  have hrev_M : IsTriangleFreeMarking T.rev D.rev :=
    ⟨fun u v huv => (hM.1 v u huv.symm), fun u v h => hM.2.1 v u h,
      fun u v w h1 h2 h3 ⟨d1, d2⟩ => hM.2.2 w v u h2 h1 h3 ⟨d2, d1⟩⟩
  have hrev_reg : D.rev.DoublyRegular d :=
    ⟨fun v => by change (D.rev.outNbrs v).card = d; rw [OrientedDigraph.rev_outNbrs]; exact hreg.2 v,
     fun v => by change (D.rev.inNbrs v).card = d; rw [OrientedDigraph.rev_inNbrs]; exact hreg.1 v⟩
  have hfwd := m43_strip_single_orientation hn T D hfree hM hreg α τ₂ hα hτ2
  have hbwd := m43_strip_single_orientation hn T.rev D.rev hrev_free hrev_M hrev_reg α τ₂ hα hτ2
  -- Show `C100(T.rev, D.rev) = C100(T, D)`, `M(D.rev) = M(D)`, and `T.rev.outDeg v - N/2 = -(T.outDeg v - N/2)`!
  have hC100_rev : (∑ v : Fin n, ∑ x ∈ D.rev.outNbrs v, ∑ w ∈ T.rev.inNbrs v \ D.rev.inNbrs v,
        if T.rev.adj x w = true ∧ D.rev.adj x w = false then (1 : ℝ) else 0) =
      ∑ v : Fin n, ∑ x ∈ D.outNbrs v, ∑ w ∈ T.inNbrs v \ D.inNbrs v,
        if T.adj x w = true ∧ D.adj x w = false then (1 : ℝ) else 0 := by
    have hL : ∀ (T' D' : OrientedDigraph n),
        (∑ v : Fin n, ∑ x ∈ D'.outNbrs v, ∑ w ∈ T'.inNbrs v \ D'.inNbrs v,
          if T'.adj x w = true ∧ D'.adj x w = false then (1 : ℝ) else 0) =
        ∑ v : Fin n, ∑ x : Fin n, ∑ w : Fin n,
          if D'.adj v x = true ∧ T'.adj w v = true ∧ D'.adj w v = false ∧ T'.adj x w = true ∧ D'.adj x w = false then (1 : ℝ) else 0 := fun T' D' => by
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold OrientedDigraph.outNbrs
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : D'.adj v x = true
      · rw [ite_eq_left hx]
        have hsf : T'.inNbrs v \ D'.inNbrs v = Finset.univ.filter (fun w => T'.adj w v = true ∧ D'.adj w v = false) := by
          ext w; simp [OrientedDigraph.inNbrs]
        rw [hsf, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => by simp only [hx, true_and]; split_ifs <;> tauto
      · rw [ite_eq_right hx]; symm
        exact Finset.sum_eq_zero fun w _ => ite_eq_right (fun h => hx h.1)
    rw [hL T.rev D.rev, hL T D]
    calc ∑ v, ∑ x, ∑ w, (if D.adj x v = true ∧ T.adj v w = true ∧ D.adj v w = false ∧ T.adj w x = true ∧ D.adj w x = false then (1 : ℝ) else 0)
        = ∑ x, ∑ v, ∑ w, (if D.adj x v = true ∧ T.adj v w = true ∧ D.adj v w = false ∧ T.adj w x = true ∧ D.adj w x = false then (1 : ℝ) else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by
            split_ifs <;> tauto
  have hM_rev : (outNbrNonadjSum D.rev : ℝ) = (outNbrNonadjSum D : ℝ) := m43_outNbrNonadjSum_rev D hreg
  have hdeg_rev : ∀ v : Fin n, (T.rev.outDeg v : ℝ) - N / 2 = -((T.outDeg v : ℝ) - N / 2) := fun v => by
    have hT_deg_sum : T.outDeg v + T.inDeg v = n - 1 := by
      have hdj : Disjoint (T.outNbrs v) (T.inNbrs v) := Finset.disjoint_left.mpr fun x h1 h2 => by
        have := T.antisymm v x (Finset.mem_filter.mp h1).2; rw [(Finset.mem_filter.mp h2).2] at this; cases this
      change (T.outNbrs v).card + (T.inNbrs v).card = n - 1
      rw [← Finset.card_union_of_disjoint hdj]
      have hu : T.outNbrs v ∪ T.inNbrs v = Finset.univ.erase v := by
        ext x; simp only [Finset.mem_union, OrientedDigraph.outNbrs, OrientedDigraph.inNbrs,
          Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro (h | h) <;> refine ⟨fun heq => (by subst heq; rw [T.irrefl] at h; cases h), trivial⟩
        · rintro ⟨hne, _⟩; exact hM.1 v x (Ne.symm hne)
      rw [hu, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
    have hr : T.rev.outDeg v = T.inDeg v := by simp [OrientedDigraph.outDeg, OrientedDigraph.rev_outNbrs, OrientedDigraph.inDeg]
    have hsumR : (T.outDeg v : ℝ) + (T.inDeg v : ℝ) = N := by
      have := congrArg (Nat.cast (R := ℝ)) hT_deg_sum
      push_cast at this; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this; exact this
    rw [hr]; linarith
  -- Average `hfwd` and `hbwd`, eliminate `C100, M, W_T` via `m43_dtm_C100_eq` and `(D.1)`, and apply `hquad`!
  rw [hC100_rev, hM_rev] at hbwd
  set C100 := ∑ v : Fin n, ∑ x ∈ D.outNbrs v, ∑ w ∈ T.inNbrs v \ D.inNbrs v,
    if T.adj x w = true ∧ D.adj x w = false then (1 : ℝ) else 0
  set M := (outNbrNonadjSum D : ℝ)
  set KM := (1 / 3 : ℝ) / τ₂
  set cW := (KM - (α - 1)) / 2
  have hcW_pos : 0 < cW := by dsimp [cW, KM]; linarith
  have harc : (arcCount D : ℝ) = (n : ℝ) * (d : ℝ) := by
    rw [arcCount_eq_sum_ite]; push_cast
    have : ∑ i : Fin n, ∑ j : Fin n, (if D.adj i j = true then (1 : ℝ) else 0) =
        ∑ i : Fin n, (D.outDeg i : ℝ) := Finset.sum_congr rfl fun i _ => by
      rw [OrientedDigraph.outDeg, OrientedDigraph.outNbrs, Finset.card_filter]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [this]; simp [hreg.1]
  have hDsq : ∑ v : Fin n, (D.outDeg v : ℝ) ^ 2 = (n : ℝ) * (d : ℝ) ^ 2 := by simp [hreg.1]
  have huN : (d : ℝ) = u * N := by dsimp [u]; field_simp [ne_of_gt hN_pos]
  have hC100_gt : (n : ℝ) * N ^ 2 * u ^ 2 / 2 + M < C100 := by
    have h1 := m43_dtm_C100_eq T D hM hEul
    have hd_pos : 0 < (d : ℝ) := by
      have : (0 : ℝ) < u * N := mul_pos (by linarith) hN_pos
      linarith
    have hU00 : (0 : ℝ) ≤ (dtmU00Count T D : ℝ) := Nat.cast_nonneg _
    rw [hDsq, harc, huN] at h1; nlinarith
  have hM_lt : 2 * M + tournamentScoreVar T < (n : ℝ) * N ^ 2 * (1 / 12 - u ^ 2) := by
    have hD1 := eulerian_dtm_exact_complement_conservation T D hM hEul
    have hU00 : (0 : ℝ) ≤ (dtmU00Count T D : ℝ) := Nat.cast_nonneg _
    have hC000 : (0 : ℝ) ≤ (dtmC000Count T D : ℝ) := Nat.cast_nonneg _
    have hident : (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 - (n : ℝ) * (u * N) ^ 2 - (n : ℝ) * (u * N) =
        (n : ℝ) * N ^ 2 * (1 / 12 - u ^ 2) + (n : ℝ) * N * (1 / 6 - u) := by
      dsimp only [N]; ring
    rw [hDsq, harc, huN] at hD1
    have hneg : (n : ℝ) * N * (1 / 6 - u) < 0 := mul_neg_of_pos_of_neg (mul_pos hn_pos hN_pos) (by linarith)
    linarith
  have hWT_eq : tournamentScoreVar T = ∑ v : Fin n, ((T.outDeg v : ℝ) - N / 2) ^ 2 := by
    unfold tournamentScoreVar; refine Finset.sum_congr rfl fun v _ => by dsimp only [N]
  -- Define compact aliases for `Q1, Q2` at scale `N` and unit scale so scaling is instant (zero expression blowup!).
  let Q1N : ℝ → ℝ := fun δ => α * ((α * τ₂ / 2) * (N / 2 - (d : ℝ) - δ) ^ 2 - (N / 2 - (d : ℝ) - δ) * (2 * (d : ℝ) - N / 2 - δ))
  let Q2N : ℝ → ℝ := fun δ =>
    -(1 / (2 * τ₂)) * (max (2 * (d : ℝ) - N / 2 - δ) 0) ^ 2 + (τ₂ / 2) * (N / 2 - (d : ℝ) - δ) ^ 2 +
      (N / 2 - (d : ℝ) - δ) * ((α - 1) * (N / 2 - (d : ℝ) + δ) - (2 * (d : ℝ) - N / 2 - δ))
  let Q1u : ℝ → ℝ := fun t => α * ((α * τ₂ / 2) * ((1 / 2 - u) - t) ^ 2 - ((1 / 2 - u) - t) * ((2 * u - 1 / 2) - t))
  let Q2u : ℝ → ℝ := fun t =>
    -(1 / (2 * τ₂)) * (max ((2 * u - 1 / 2) - t) 0) ^ 2 + (τ₂ / 2) * ((1 / 2 - u) - t) ^ 2 +
      ((1 / 2 - u) - t) * ((α - 1) * ((1 / 2 - u) + t) - ((2 * u - 1 / 2) - t))
  have hscale_max : ∀ t : ℝ, N ^ 2 * max (Q1u t) (Q2u t) = max (Q1N (t * N)) (Q2N (t * N)) :=
    fun t => m43_strip_scale_max α τ₂ N (d : ℝ) u t hN_pos huN
  have hper_q : ∀ v : Fin n,
      (max (Q1N ((T.outDeg v : ℝ) - N / 2)) (Q2N ((T.outDeg v : ℝ) - N / 2)) +
       max (Q1N (-((T.outDeg v : ℝ) - N / 2))) (Q2N (-((T.outDeg v : ℝ) - N / 2)))) / 2 -
      cW * ((T.outDeg v : ℝ) - N / 2) ^ 2 ≤
      N ^ 2 * (((α - 1) / 2) * u ^ 2 - cW * (1 / 12 - u ^ 2)) := by
    intro v
    set δv : ℝ := (T.outDeg v : ℝ) - N / 2
    set δhat : ℝ := |δv| / N
    have hq : (max (Q1u δhat) (Q2u δhat) + max (Q1u (-δhat)) (Q2u (-δhat))) / 2 - cW * δhat ^ 2 ≤
        ((α - 1) / 2) * u ^ 2 - cW * (1 / 12 - u ^ 2) :=
      hquad u δhat hu_ge hu_le (div_nonneg (abs_nonneg _) (le_of_lt hN_pos))
    have hmul := mul_le_mul_of_nonneg_left hq (sq_nonneg N)
    have hδN : δhat * N = |δv| := div_mul_cancel₀ _ (ne_of_gt hN_pos)
    have hsqδ : N ^ 2 * (cW * δhat ^ 2) = cW * δv ^ 2 := by
      calc N ^ 2 * (cW * δhat ^ 2) = cW * (δhat * N) ^ 2 := by ring
        _ = cW * δv ^ 2 := by rw [hδN, sq_abs]
    have h1 := hscale_max δhat
    have h2 := hscale_max (-δhat)
    rw [hδN] at h1; rw [neg_mul, hδN] at h2
    have hL_eq : N ^ 2 * ((max (Q1u δhat) (Q2u δhat) + max (Q1u (-δhat)) (Q2u (-δhat))) / 2 - cW * δhat ^ 2) =
        (max (Q1N δv) (Q2N δv) + max (Q1N (-δv)) (Q2N (-δv))) / 2 - cW * δv ^ 2 := by
      have hdist : N ^ 2 * ((max (Q1u δhat) (Q2u δhat) + max (Q1u (-δhat)) (Q2u (-δhat))) / 2 - cW * δhat ^ 2) =
          (N ^ 2 * max (Q1u δhat) (Q2u δhat) + N ^ 2 * max (Q1u (-δhat)) (Q2u (-δhat))) / 2 -
            N ^ 2 * (cW * δhat ^ 2) := by ring
      rw [hdist, hsqδ]
      rcases le_or_gt 0 δv with hpos | hneg
      · rw [abs_of_nonneg hpos] at h1 h2; rw [h1, h2]
      · rw [abs_of_neg hneg] at h1 h2; rw [neg_neg] at h2; rw [h1, h2, add_comm]
    linarith only [hmul, hL_eq]
  have hsum_le : (∑ v : Fin n,
      (max (Q1N ((T.outDeg v : ℝ) - N / 2)) (Q2N ((T.outDeg v : ℝ) - N / 2)) +
       max (Q1N (-((T.outDeg v : ℝ) - N / 2))) (Q2N (-((T.outDeg v : ℝ) - N / 2)))) / 2) -
      cW * tournamentScoreVar T ≤
      (n : ℝ) * N ^ 2 * (((α - 1) / 2) * u ^ 2 - cW * (1 / 12 - u ^ 2)) := by
    have h1 : ∑ v : Fin n, ((max (Q1N ((T.outDeg v : ℝ) - N / 2)) (Q2N ((T.outDeg v : ℝ) - N / 2)) +
          max (Q1N (-((T.outDeg v : ℝ) - N / 2))) (Q2N (-((T.outDeg v : ℝ) - N / 2)))) / 2 -
          cW * ((T.outDeg v : ℝ) - N / 2) ^ 2) ≤
        (n : ℝ) * N ^ 2 * (((α - 1) / 2) * u ^ 2 - cW * (1 / 12 - u ^ 2)) := by
      calc _ ≤ ∑ _v : Fin n, N ^ 2 * (((α - 1) / 2) * u ^ 2 - cW * (1 / 12 - u ^ 2)) :=
              Finset.sum_le_sum fun v _ => hper_q v
        _ = (n : ℝ) * N ^ 2 * (((α - 1) / 2) * u ^ 2 - cW * (1 / 12 - u ^ 2)) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hWT_eq] at h1
    exact h1
  have hfwd' : (α - 1) * C100 ≤ KM * M +
      ∑ v : Fin n, max (Q1N ((T.outDeg v : ℝ) - N / 2)) (Q2N ((T.outDeg v : ℝ) - N / 2)) := hfwd
  have hbwd0 : (α - 1) * C100 ≤ KM * M +
      ∑ v : Fin n, max (Q1N ((T.rev.outDeg v : ℝ) - N / 2)) (Q2N ((T.rev.outDeg v : ℝ) - N / 2)) := hbwd
  have hbwd' : (α - 1) * C100 ≤ KM * M +
      ∑ v : Fin n, max (Q1N (-((T.outDeg v : ℝ) - N / 2))) (Q2N (-((T.outDeg v : ℝ) - N / 2))) := by
    simpa only [hdeg_rev] using hbwd0
  have havg : (α - 1) * C100 ≤ KM * M +
      ∑ v : Fin n, (max (Q1N ((T.outDeg v : ℝ) - N / 2)) (Q2N ((T.outDeg v : ℝ) - N / 2)) +
        max (Q1N (-((T.outDeg v : ℝ) - N / 2))) (Q2N (-((T.outDeg v : ℝ) - N / 2)))) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    linarith only [hfwd', hbwd']
  have h1 := mul_lt_mul_of_pos_left hC100_gt (by linarith only [hα] : 0 < α - 1)
  have h2 := mul_lt_mul_of_pos_left hM_lt hcW_pos
  have hKM_eq : KM = 2 * cW + (α - 1) := by dsimp only [cW]; ring
  have hcomb : (α - 1) * ((n : ℝ) * N ^ 2 * u ^ 2 / 2 + M) + cW * (2 * M + tournamentScoreVar T) =
      KM * M + cW * tournamentScoreVar T + (n : ℝ) * N ^ 2 * (((α - 1) / 2) * u ^ 2) := by
    rw [hKM_eq]; ring
  have hcomb2 : cW * ((n : ℝ) * N ^ 2 * (1 / 12 - u ^ 2)) +
      (n : ℝ) * N ^ 2 * (((α - 1) / 2) * u ^ 2 - cW * (1 / 12 - u ^ 2)) =
      (n : ℝ) * N ^ 2 * (((α - 1) / 2) * u ^ 2) := by ring
  linarith only [havg, hsum_le, h1, h2, hcomb, hcomb2]

/-- **NEW Unconditional Doubly `d`-Regular `CH(4)` World Record — Clean 4-Digit Certificate (`V64` Thm 2.1(1)):**
    Every doubly `d`-regular `QFree(4)` oriented digraph on `n ≥ 2` vertices satisfies
    `d < ((1641 + √424328) / 8442) * (n - 1) ≈ 0.27154758 * (n - 1)`
    (strictly beating Module 36's `((9 + √3)/39) n ≈ 0.275181 n` and Module 33's `5n/18`). -/
theorem doublyRegular_qfree4_strip_world_record_clean {n d : ℕ} (hn : 2 ≤ n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4) (hreg : D.DoublyRegular d) :
    (d : ℝ) < ((1641 + Real.sqrt 424328) / 8442) * ((n : ℝ) - 1) := by
  set uStar : ℝ := (1641 + Real.sqrt 424328) / 8442
  have hrt_lo : (6514 / 10 : ℝ) < Real.sqrt 424328 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6514 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrt_sq : Real.sqrt 424328 ^ 2 = 424328 := Real.sq_sqrt (by norm_num)
  have huStar_lo : (1 / 4 : ℝ) < uStar := by dsimp [uStar]; linarith
  have huStar_gt : (2715 / 10000 : ℝ) < uStar := by dsimp [uStar]; linarith
  refine doublyRegular_qfree4_strip_master_cert hn D hfree hreg (17 / 15) (11 / 60) uStar
    (by norm_num) (by norm_num) (by norm_num) huStar_lo ?_
  intro u δ hu1 hu2 hδ0
  dsimp only
  -- Exact rational 3-quadratic completed-square check at `(α, τ₂) = (17/15, 11/60)`!
  have hP22 : 0 ≤ 151956 * u ^ 2 - 59076 * u + 4837 := by
    have hfac : 151956 * u ^ 2 - 59076 * u + 4837 =
        151956 * (u - uStar) * (u - (1641 - Real.sqrt 424328) / 8442) := by
      dsimp only [uStar]; nlinarith [hrt_sq]
    rw [hfac]
    have h2 : 0 ≤ u - (1641 - Real.sqrt 424328) / 8442 := by linarith
    nlinarith [sub_nonneg.mpr hu1]
  -- Check the 4 branches of `(max Q1 Q2 + max Q1(-δ) Q2(-δ))/2 - cW δ² ≤ L(u)` directly!
  have hneg_a : 0 ≤ 2 * u - 1 / 2 - (-δ) := by linarith
  rw [max_eq_left hneg_a]
  -- Helper for `δ ≤ a` (`Q2 = Q2p`) and `δ ≥ a` (`Q2 = Q2z`):
  set y := 1 / 2 - u; set a := 2 * u - 1 / 2
  set L : ℝ := ((17 / 15 - 1) / 2) * u ^ 2 - (((1 / 3 : ℝ) / (11 / 60) - (17 / 15 - 1)) / 2) * (1 / 12 - u ^ 2)
  set cW : ℝ := ((1 / 3 : ℝ) / (11 / 60) - (17 / 15 - 1)) / 2
  set Q1p : ℝ := (17 / 15) * (((17 / 15 * (11 / 60)) / 2) * (y - δ) ^ 2 - (y - δ) * (a - δ))
  set Q1m : ℝ := (17 / 15) * (((17 / 15 * (11 / 60)) / 2) * (y - (-δ)) ^ 2 - (y - (-δ)) * (a - (-δ)))
  set Q2pp : ℝ := -(1 / (2 * (11 / 60))) * (a - δ) ^ 2 + ((11 / 60) / 2) * (y - δ) ^ 2 +
      (y - δ) * ((17 / 15 - 1) * (y + δ) - (a - δ))
  set Q2pm : ℝ := -(1 / (2 * (11 / 60))) * (a - (-δ)) ^ 2 + ((11 / 60) / 2) * (y - (-δ)) ^ 2 +
      (y - (-δ)) * ((17 / 15 - 1) * (y + (-δ)) - (a - (-δ)))
  set Q2zp : ℝ := ((11 / 60) / 2) * (y - δ) ^ 2 + (y - δ) * ((17 / 15 - 1) * (y + δ) - (a - δ))
  have h11 : (Q1p + Q1m) / 2 - cW * δ ^ 2 ≤ L := by
    have hident : L - ((Q1p + Q1m) / 2 - cW * δ ^ 2) =
        (551831 / 297000 : ℝ) * δ ^ 2 +
          (-(438169 / 297000 : ℝ) * u ^ 2 + (49079 / 27000 : ℝ) * u - 454969 / 1188000) := by
      dsimp only [L, Q1p, Q1m, cW, y, a]; ring
    have hpoly : 0 ≤ -(438169 / 297000 : ℝ) * u ^ 2 + (49079 / 27000 : ℝ) * u - 454969 / 1188000 := by
      let f : ℝ → ℝ := fun t => -(438169 / 297000 : ℝ) * t ^ 2 + (49079 / 27000 : ℝ) * t - 454969 / 1188000
      have hconc : (1 / 2 - 2715 / 10000 : ℝ) * f u =
          (1 / 2 - u) * f (2715 / 10000) + (u - 2715 / 10000) * f (1 / 2) +
            (438169 / 297000 : ℝ) * (1 / 2 - 2715 / 10000) * (u - 2715 / 10000) * (1 / 2 - u) := by
        dsimp only [f]; ring
      have hf0 : 0 ≤ f (2715 / 10000) := by dsimp only [f]; norm_num
      have hf1 : 0 ≤ f (1 / 2) := by dsimp only [f]; norm_num
      have hu0 : (2715 / 10000 : ℝ) ≤ u := by linarith only [huStar_gt, hu1]
      nlinarith only [hconc, hf0, hf1, hu0, hu2]
    nlinarith only [hident, hpoly, sq_nonneg δ]
  have h22p : (Q2pp + Q2pm) / 2 - cW * δ ^ 2 ≤ L := by
    have hident : L - ((Q2pp + Q2pm) / 2 - cW * δ ^ 2) =
        (2029 / 440 : ℝ) * δ ^ 2 + (1 / 15840 : ℝ) * (151956 * u ^ 2 - 59076 * u + 4837) := by
      dsimp only [L, Q2pp, Q2pm, cW, y, a]; ring
    nlinarith only [hident, sq_nonneg δ, hP22]
  have h12_all : ∀ s : ℝ,
      ((17 / 15) * (((17 / 15 * (11 / 60)) / 2) * (y - s) ^ 2 - (y - s) * (a - s)) +
        (-(1 / (2 * (11 / 60))) * (a + s) ^ 2 + ((11 / 60) / 2) * (y + s) ^ 2 +
          (y + s) * ((17 / 15 - 1) * (y - s) - (a + s)))) / 2 - cW * s ^ 2 ≤ L := by
    intro s
    have hident : 4 * (960703 / 297000 : ℝ) *
        (L - (((17 / 15) * (((17 / 15 * (11 / 60)) / 2) * (y - s) ^ 2 - (y - s) * (a - s)) +
          (-(1 / (2 * (11 / 60))) * (a + s) ^ 2 + ((11 / 60) / 2) * (y + s) ^ 2 +
            (y + s) * ((17 / 15 - 1) * (y - s) - (a + s)))) / 2 - cW * s ^ 2)) =
        (2 * (960703 / 297000 : ℝ) * s + ((199057 / 37125 : ℝ) * u - 50141 / 37125)) ^ 2 +
        ((31060819 / 1306800 : ℝ) * u ^ 2 + (13820113 / 6534000 : ℝ) * u - 2735855981 / 1176120000) := by
      dsimp only [L, cW, y, a]; ring
    have hdisc : 0 ≤ (31060819 / 1306800 : ℝ) * u ^ 2 + (13820113 / 6534000 : ℝ) * u -
        2735855981 / 1176120000 := by
      have hu0 : (2715 / 10000 : ℝ) ≤ u := by linarith only [huStar_gt, hu1]
      nlinarith only [hu0, sq_nonneg (u - 2715 / 10000)]
    nlinarith only [hident, hdisc, sq_nonneg (2 * (960703 / 297000 : ℝ) * s + ((199057 / 37125 : ℝ) * u - 50141 / 37125))]
  have h12p : (Q1p + Q2pm) / 2 - cW * δ ^ 2 ≤ L := by
    have h := h12_all δ
    have heq : (Q1p + Q2pm) / 2 - cW * δ ^ 2 =
        ((17 / 15) * (((17 / 15 * (11 / 60)) / 2) * (y - δ) ^ 2 - (y - δ) * (a - δ)) +
          (-(1 / (2 * (11 / 60))) * (a + δ) ^ 2 + ((11 / 60) / 2) * (y + δ) ^ 2 +
            (y + δ) * ((17 / 15 - 1) * (y - δ) - (a + δ)))) / 2 - cW * δ ^ 2 := by
      dsimp only [Q1p, Q2pm]; ring
    linarith only [h, heq]
  have h21p : (Q2pp + Q1m) / 2 - cW * δ ^ 2 ≤ L := by
    have h := h12_all (-δ)
    have heq : (Q2pp + Q1m) / 2 - cW * δ ^ 2 =
        ((17 / 15) * (((17 / 15 * (11 / 60)) / 2) * (y - (-δ)) ^ 2 - (y - (-δ)) * (a - (-δ))) +
          (-(1 / (2 * (11 / 60))) * (a + (-δ)) ^ 2 + ((11 / 60) / 2) * (y + (-δ)) ^ 2 +
            (y + (-δ)) * ((17 / 15 - 1) * (y - (-δ)) - (a + (-δ))))) / 2 - cW * (-δ) ^ 2 := by
      dsimp only [Q2pp, Q1m]; ring
    linarith only [h, heq]
  have ha_def : a = 2 * u - 1 / 2 := rfl
  by_cases hδa : δ ≤ a
  · have hmax_eq : max (2 * u - 1 / 2 - δ) 0 = a - δ := max_eq_left (by linarith only [hδa, ha_def])
    rw [hmax_eq]
    change (max Q1p Q2pp + max Q1m Q2pm) / 2 - cW * δ ^ 2 ≤ L
    rcases le_total Q1p Q2pp with h1 | h1 <;> rcases le_total Q1m Q2pm with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]; exact h22p
    · rw [max_eq_right h1, max_eq_left h2]; exact h21p
    · rw [max_eq_left h1, max_eq_right h2]; exact h12p
    · rw [max_eq_left h1, max_eq_left h2]; exact h11
  · have hmax_eq : max (2 * u - 1 / 2 - δ) 0 = 0 := max_eq_right (by linarith only [hδa, ha_def])
    rw [hmax_eq]
    have ht_nn : 0 ≤ δ - a := by linarith only [hδa]
    have h2z2p : (Q2zp + Q2pm) / 2 - cW * δ ^ 2 ≤ L := by
      set t := δ - a
      have hval0 : (-(1 / (2 * (11 / 60))) * (a - a) ^ 2 + ((11 / 60) / 2) * (y - a) ^ 2 +
          (y - a) * ((17 / 15 - 1) * (y + a) - (a - a)) +
          (-(1 / (2 * (11 / 60))) * (a - (-a)) ^ 2 + ((11 / 60) / 2) * (y - (-a)) ^ 2 +
            (y - (-a)) * ((17 / 15 - 1) * (y + (-a)) - (a - (-a))))) / 2 - cW * a ^ 2 ≤ L := by
        have hident : L - ((-(1 / (2 * (11 / 60))) * (a - a) ^ 2 + ((11 / 60) / 2) * (y - a) ^ 2 +
            (y - a) * ((17 / 15 - 1) * (y + a) - (a - a)) +
            (-(1 / (2 * (11 / 60))) * (a - (-a)) ^ 2 + ((11 / 60) / 2) * (y - (-a)) ^ 2 +
              (y - (-a)) * ((17 / 15 - 1) * (y + (-a)) - (a - (-a))))) / 2 - cW * a ^ 2) =
            (2029 / 440 : ℝ) * a ^ 2 + (1 / 15840 : ℝ) * (151956 * u ^ 2 - 59076 * u + 4837) := by
          dsimp only [L, cW, y, a]; ring
        nlinarith only [hident, sq_nonneg a, hP22]
      have hdiff : L - ((Q2zp + Q2pm) / 2 - cW * δ ^ 2) =
          (L - ((-(1 / (2 * (11 / 60))) * (a - a) ^ 2 + ((11 / 60) / 2) * (y - a) ^ 2 +
            (y - a) * ((17 / 15 - 1) * (y + a) - (a - a)) +
            (-(1 / (2 * (11 / 60))) * (a - (-a)) ^ 2 + ((11 / 60) / 2) * (y - (-a)) ^ 2 +
              (y - (-a)) * ((17 / 15 - 1) * (y + (-a)) - (a - (-a))))) / 2 - cW * a ^ 2)) +
          (1429 / 440 : ℝ) * t ^ 2 + ((2029 / 110 : ℝ) * u - 2029 / 440) * t := by
        dsimp only [L, Q2zp, Q2pm, cW, y, a, t]; ring
      have hsl : 0 ≤ (2029 / 110 : ℝ) * u - 2029 / 440 := by linarith only [huStar_lo, hu1]
      nlinarith only [hdiff, hval0, hsl, ht_nn, sq_nonneg t]
    have h2z1 : (Q2zp + Q1m) / 2 - cW * δ ^ 2 ≤ L := by
      set t := δ - a
      have hval0 := h12_all (-a)
      have hdiff : L - ((Q2zp + Q1m) / 2 - cW * δ ^ 2) =
          (L - (((17 / 15) * (((17 / 15 * (11 / 60)) / 2) * (y - (-a)) ^ 2 - (y - (-a)) * (a - (-a))) +
            (-(1 / (2 * (11 / 60))) * (a + (-a)) ^ 2 + ((11 / 60) / 2) * (y + (-a)) ^ 2 +
              (y + (-a)) * ((17 / 15 - 1) * (y - (-a)) - (a + (-a))))) / 2 - cW * (-a) ^ 2)) +
          (555703 / 297000 : ℝ) * t ^ 2 + ((562589 / 74250 : ℝ) * u - 829 / 440) * t := by
        dsimp only [L, Q2zp, Q1m, cW, y, a, t]; ring
      have hsl : 0 ≤ (562589 / 74250 : ℝ) * u - 829 / 440 := by linarith only [huStar_lo, hu1]
      nlinarith only [hdiff, hval0, hsl, ht_nn, sq_nonneg t]
    have hQ2zp_eq : -(1 / (2 * (11 / 60))) * (0 : ℝ) ^ 2 + ((11 / 60) / 2) * (y - δ) ^ 2 +
        (y - δ) * ((17 / 15 - 1) * (y + δ) - (a - δ)) = Q2zp := by dsimp [Q2zp]; ring
    change (max Q1p (-(1 / (2 * (11 / 60))) * (0 : ℝ) ^ 2 + ((11 / 60) / 2) * (y - δ) ^ 2 +
      (y - δ) * ((17 / 15 - 1) * (y + δ) - (a - δ))) + max Q1m Q2pm) / 2 - cW * δ ^ 2 ≤ L
    rw [hQ2zp_eq]
    rcases le_total Q1p Q2zp with h1 | h1 <;> rcases le_total Q1m Q2pm with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]; exact h2z2p
    · rw [max_eq_right h1, max_eq_left h2]; exact h2z1
    · rw [max_eq_left h1, max_eq_right h2]; exact h12p
    · rw [max_eq_left h1, max_eq_left h2]; exact h11

/-- **NEW Unconditional Doubly `d`-Regular `CH(4)` World Record — Sharpest Exact Certificate (`V64` Thm 2.1(2)):**
    Every doubly `d`-regular `QFree(4)` oriented digraph on `n ≥ 2` vertices satisfies
    `d < ((3057849 + √1504609155885) / 15778698) * (n - 1) ≈ 0.27153534 * (n - 1)`! -/
theorem doublyRegular_qfree4_strip_world_record_sharp {n d : ℕ} (hn : 2 ≤ n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4) (hreg : D.DoublyRegular d) :
    (d : ℝ) < ((3057849 + Real.sqrt 1504609155885) / 15778698) * ((n : ℝ) - 1) := by
  set uStar : ℝ := (3057849 + Real.sqrt 1504609155885) / 15778698
  have hrt_lo : (1226625 : ℝ) < Real.sqrt 1504609155885 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1226625)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrt_sq : Real.sqrt 1504609155885 ^ 2 = 1504609155885 := Real.sq_sqrt (by norm_num)
  have huStar_lo : (1 / 4 : ℝ) < uStar := by dsimp [uStar]; linarith
  have huStar_gt : (271535 / 1000000 : ℝ) < uStar := by dsimp [uStar]; linarith
  refine doublyRegular_qfree4_strip_master_cert hn D hfree hreg (113 / 100) (93 / 500) uStar
    (by norm_num) (by norm_num) (by norm_num) huStar_lo ?_
  intro u δ hu1 hu2 hδ0
  dsimp only
  have hP22 : 0 ≤ 7889349 * u ^ 2 - 3057849 * u + 248621 := by
    have hfac : 7889349 * u ^ 2 - 3057849 * u + 248621 =
        7889349 * (u - uStar) * (u - (3057849 - Real.sqrt 1504609155885) / 15778698) := by
      dsimp only [uStar]; nlinarith [hrt_sq]
    rw [hfac]
    have h2 : 0 ≤ u - (3057849 - Real.sqrt 1504609155885) / 15778698 := by linarith
    nlinarith [sub_nonneg.mpr hu1]
  have hneg_a : 0 ≤ 2 * u - 1 / 2 - (-δ) := by linarith
  rw [max_eq_left hneg_a]
  set y := 1 / 2 - u; set a := 2 * u - 1 / 2
  set L : ℝ := ((113 / 100 - 1) / 2) * u ^ 2 - (((1 / 3 : ℝ) / (93 / 500) - (113 / 100 - 1)) / 2) * (1 / 12 - u ^ 2)
  set cW : ℝ := ((1 / 3 : ℝ) / (93 / 500) - (113 / 100 - 1)) / 2
  set Q1p : ℝ := (113 / 100) * (((113 / 100 * (93 / 500)) / 2) * (y - δ) ^ 2 - (y - δ) * (a - δ))
  set Q1m : ℝ := (113 / 100) * (((113 / 100 * (93 / 500)) / 2) * (y - (-δ)) ^ 2 - (y - (-δ)) * (a - (-δ)))
  set Q2pp : ℝ := -(1 / (2 * (93 / 500))) * (a - δ) ^ 2 + ((93 / 500) / 2) * (y - δ) ^ 2 +
      (y - δ) * ((113 / 100 - 1) * (y + δ) - (a - δ))
  set Q2pm : ℝ := -(1 / (2 * (93 / 500))) * (a - (-δ)) ^ 2 + ((93 / 500) / 2) * (y - (-δ)) ^ 2 +
      (y - (-δ)) * ((113 / 100 - 1) * (y + (-δ)) - (a - (-δ)))
  set Q2zp : ℝ := ((93 / 500) / 2) * (y - δ) ^ 2 + (y - δ) * ((113 / 100 - 1) * (y + δ) - (a - δ))
  have h11 : (Q1p + Q1m) / 2 - cW * δ ^ 2 ≤ L := by
    have hident : L - ((Q1p + Q1m) / 2 - cW * δ ^ 2) =
        (5140032757 / 2790000000 : ℝ) * δ ^ 2 +
          (-(4136717243 / 2790000000 : ℝ) * u ^ 2 + (18137517 / 10000000 : ℝ) * u - 12770701729 / 33480000000) := by
      dsimp only [L, Q1p, Q1m, cW, y, a]; ring
    have hpoly : 0 ≤ -(4136717243 / 2790000000 : ℝ) * u ^ 2 + (18137517 / 10000000 : ℝ) * u -
        12770701729 / 33480000000 := by
      let f : ℝ → ℝ := fun t => -(4136717243 / 2790000000 : ℝ) * t ^ 2 + (18137517 / 10000000 : ℝ) * t -
        12770701729 / 33480000000
      have hconc : (1 / 2 - 2715 / 10000 : ℝ) * f u =
          (1 / 2 - u) * f (2715 / 10000) + (u - 2715 / 10000) * f (1 / 2) +
            (4136717243 / 2790000000 : ℝ) * (1 / 2 - 2715 / 10000) * (u - 2715 / 10000) * (1 / 2 - u) := by
        dsimp only [f]; ring
      have hf0 : 0 ≤ f (2715 / 10000) := by dsimp only [f]; norm_num
      have hf1 : 0 ≤ f (1 / 2) := by dsimp only [f]; norm_num
      have hu0 : (2715 / 10000 : ℝ) ≤ u := by linarith only [huStar_gt, hu1]
      nlinarith only [hconc, hf0, hf1, hu0, hu2]
    nlinarith only [hident, hpoly, sq_nonneg δ]
  have h22p : (Q2pp + Q2pm) / 2 - cW * δ ^ 2 ≤ L := by
    have hident : L - ((Q2pp + Q2pm) / 2 - cW * δ ^ 2) =
        (317797 / 69750 : ℝ) * δ ^ 2 + (1 / 837000 : ℝ) * (7889349 * u ^ 2 - 3057849 * u + 248621) := by
      dsimp only [L, Q2pp, Q2pm, cW, y, a]; ring
    nlinarith only [hident, sq_nonneg δ, hP22]
  have h12_all : ∀ s : ℝ,
      ((113 / 100) * (((113 / 100 * (93 / 500)) / 2) * (y - s) ^ 2 - (y - s) * (a - s)) +
        (-(1 / (2 * (93 / 500))) * (a + s) ^ 2 + ((93 / 500) / 2) * (y + s) ^ 2 +
          (y + s) * ((113 / 100 - 1) * (y - s) - (a + s)))) / 2 - cW * s ^ 2 ≤ L := by
    intro s
    have hident : 4 * (17851912757 / 5580000000 : ℝ) *
        (L - (((113 / 100) * (((113 / 100 * (93 / 500)) / 2) * (y - s) ^ 2 - (y - s) * (a - s)) +
          (-(1 / (2 * (93 / 500))) * (a + s) ^ 2 + ((93 / 500) / 2) * (y + s) ^ 2 +
            (y + s) * ((113 / 100 - 1) * (y - s) - (a + s)))) / 2 - cW * s ^ 2)) =
        (2 * (17851912757 / 5580000000 : ℝ) * s +
          ((4915600919 / 930000000 : ℝ) * u - 2476050919 / 1860000000)) ^ 2 +
        ((8907502999107047 / 389205000000000 : ℝ) * u ^ 2 +
          (298620436497151 / 129735000000000 : ℝ) * u - 674935616229479 / 291903750000000) := by
      dsimp only [L, cW, y, a]; ring
    have hdisc : 0 ≤ (8907502999107047 / 389205000000000 : ℝ) * u ^ 2 +
        (298620436497151 / 129735000000000 : ℝ) * u - 674935616229479 / 291903750000000 := by
      have hu0 : (271535 / 1000000 : ℝ) ≤ u := by linarith only [huStar_gt, hu1]
      nlinarith only [hu0, sq_nonneg (u - 271535 / 1000000)]
    nlinarith only [hident, hdisc, sq_nonneg (2 * (17851912757 / 5580000000 : ℝ) * s +
      ((4915600919 / 930000000 : ℝ) * u - 2476050919 / 1860000000))]
  have h12p : (Q1p + Q2pm) / 2 - cW * δ ^ 2 ≤ L := by
    have h := h12_all δ
    have heq : (Q1p + Q2pm) / 2 - cW * δ ^ 2 =
        ((113 / 100) * (((113 / 100 * (93 / 500)) / 2) * (y - δ) ^ 2 - (y - δ) * (a - δ)) +
          (-(1 / (2 * (93 / 500))) * (a + δ) ^ 2 + ((93 / 500) / 2) * (y + δ) ^ 2 +
            (y + δ) * ((113 / 100 - 1) * (y - δ) - (a + δ)))) / 2 - cW * δ ^ 2 := by
      dsimp only [Q1p, Q2pm]; ring
    linarith only [h, heq]
  have h21p : (Q2pp + Q1m) / 2 - cW * δ ^ 2 ≤ L := by
    have h := h12_all (-δ)
    have heq : (Q2pp + Q1m) / 2 - cW * δ ^ 2 =
        ((113 / 100) * (((113 / 100 * (93 / 500)) / 2) * (y - (-δ)) ^ 2 - (y - (-δ)) * (a - (-δ))) +
          (-(1 / (2 * (93 / 500))) * (a + (-δ)) ^ 2 + ((93 / 500) / 2) * (y + (-δ)) ^ 2 +
            (y + (-δ)) * ((113 / 100 - 1) * (y - (-δ)) - (a + (-δ))))) / 2 - cW * (-δ) ^ 2 := by
      dsimp only [Q2pp, Q1m]; ring
    linarith only [h, heq]
  have ha_def : a = 2 * u - 1 / 2 := rfl
  by_cases hδa : δ ≤ a
  · have hmax_eq : max (2 * u - 1 / 2 - δ) 0 = a - δ := max_eq_left (by linarith only [hδa, ha_def])
    rw [hmax_eq]
    change (max Q1p Q2pp + max Q1m Q2pm) / 2 - cW * δ ^ 2 ≤ L
    rcases le_total Q1p Q2pp with h1 | h1 <;> rcases le_total Q1m Q2pm with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]; exact h22p
    · rw [max_eq_right h1, max_eq_left h2]; exact h21p
    · rw [max_eq_left h1, max_eq_right h2]; exact h12p
    · rw [max_eq_left h1, max_eq_left h2]; exact h11
  · have hmax_eq : max (2 * u - 1 / 2 - δ) 0 = 0 := max_eq_right (by linarith only [hδa, ha_def])
    rw [hmax_eq]
    have ht_nn : 0 ≤ δ - a := by linarith only [hδa]
    have h2z2p : (Q2zp + Q2pm) / 2 - cW * δ ^ 2 ≤ L := by
      set t := δ - a
      have hval0 : (-(1 / (2 * (93 / 500))) * (a - a) ^ 2 + ((93 / 500) / 2) * (y - a) ^ 2 +
          (y - a) * ((113 / 100 - 1) * (y + a) - (a - a)) +
          (-(1 / (2 * (93 / 500))) * (a - (-a)) ^ 2 + ((93 / 500) / 2) * (y - (-a)) ^ 2 +
            (y - (-a)) * ((113 / 100 - 1) * (y + (-a)) - (a - (-a))))) / 2 - cW * a ^ 2 ≤ L := by
        have hident : L - ((-(1 / (2 * (93 / 500))) * (a - a) ^ 2 + ((93 / 500) / 2) * (y - a) ^ 2 +
            (y - a) * ((113 / 100 - 1) * (y + a) - (a - a)) +
            (-(1 / (2 * (93 / 500))) * (a - (-a)) ^ 2 + ((93 / 500) / 2) * (y - (-a)) ^ 2 +
              (y - (-a)) * ((113 / 100 - 1) * (y + (-a)) - (a - (-a))))) / 2 - cW * a ^ 2) =
            (317797 / 69750 : ℝ) * a ^ 2 + (1 / 837000 : ℝ) * (7889349 * u ^ 2 - 3057849 * u + 248621) := by
          dsimp only [L, cW, y, a]; ring
        nlinarith only [hident, sq_nonneg a, hP22]
      have hdiff : L - ((Q2zp + Q2pm) / 2 - cW * δ ^ 2) =
          (L - ((-(1 / (2 * (93 / 500))) * (a - a) ^ 2 + ((93 / 500) / 2) * (y - a) ^ 2 +
            (y - a) * ((113 / 100 - 1) * (y + a) - (a - a)) +
            (-(1 / (2 * (93 / 500))) * (a - (-a)) ^ 2 + ((93 / 500) / 2) * (y - (-a)) ^ 2 +
              (y - (-a)) * ((113 / 100 - 1) * (y + (-a)) - (a - (-a))))) / 2 - cW * a ^ 2)) +
          (224047 / 69750 : ℝ) * t ^ 2 + ((635594 / 34875 : ℝ) * u - 317797 / 69750) * t := by
        dsimp only [L, Q2zp, Q2pm, cW, y, a, t]; ring
      have hsl : 0 ≤ (635594 / 34875 : ℝ) * u - 317797 / 69750 := by linarith only [huStar_lo, hu1]
      nlinarith only [hdiff, hval0, hsl, ht_nn, sq_nonneg t]
    have h2z1 : (Q2zp + Q1m) / 2 - cW * δ ^ 2 ≤ L := by
      set t := δ - a
      have hval0 := h12_all (-a)
      have hdiff : L - ((Q2zp + Q1m) / 2 - cW * δ ^ 2) =
          (L - (((113 / 100) * (((113 / 100 * (93 / 500)) / 2) * (y - (-a)) ^ 2 - (y - (-a)) * (a - (-a))) +
            (-(1 / (2 * (93 / 500))) * (a + (-a)) ^ 2 + ((93 / 500) / 2) * (y + (-a)) ^ 2 +
              (y + (-a)) * ((113 / 100 - 1) * (y - (-a)) - (a + (-a))))) / 2 - cW * (-a) ^ 2)) +
          (10351912757 / 5580000000 : ℝ) * t ^ 2 + ((20957022757 / 2790000000 : ℝ) * u - 130297 / 69750) * t := by
        dsimp only [L, Q2zp, Q1m, cW, y, a, t]; ring
      have hsl : 0 ≤ (20957022757 / 2790000000 : ℝ) * u - 130297 / 69750 := by linarith only [huStar_lo, hu1]
      nlinarith only [hdiff, hval0, hsl, ht_nn, sq_nonneg t]
    have hQ2zp_eq : -(1 / (2 * (93 / 500))) * (0 : ℝ) ^ 2 + ((93 / 500) / 2) * (y - δ) ^ 2 +
        (y - δ) * ((113 / 100 - 1) * (y + δ) - (a - δ)) = Q2zp := by dsimp [Q2zp]; ring
    change (max Q1p (-(1 / (2 * (93 / 500))) * (0 : ℝ) ^ 2 + ((93 / 500) / 2) * (y - δ) ^ 2 +
      (y - δ) * ((113 / 100 - 1) * (y + δ) - (a - δ))) + max Q1m Q2pm) / 2 - cW * δ ^ 2 ≤ L
    rw [hQ2zp_eq]
    rcases le_total Q1p Q2zp with h1 | h1 <;> rcases le_total Q1m Q2pm with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]; exact h2z2p
    · rw [max_eq_right h1, max_eq_left h2]; exact h2z1
    · rw [max_eq_left h1, max_eq_right h2]; exact h12p
    · rw [max_eq_left h1, max_eq_left h2]; exact h11

/-! ==========================================================================
    Part 2 — Pairwise-3-Cycle Pigeonhole (`A_e + A_f ≤ 1`), Odd Abelian Cayley
             Kneser–Hall 2-Factor Bijection, & Weighted-Regular Conservation
    ========================================================================== -/

/-- **Pairwise-3-Cycle Pigeonhole Property (`V64` §3.1):**
    Every finite tournament `T` on `n` vertices and every Eulerian `[0, 1]`-edge weighting `A`
    satisfying `A(u, v) + A(v, w) ≤ 1` on every directed 3-cycle `u → v → w → u` of `T`
    obeys `∑_{u → v} A(u, v) ≤ n(n - 1) / 4`. -/
def PairwiseC3PigeonholeHolds : Prop :=
  ∀ (n : ℕ) (T : OrientedDigraph n), IsTournament T →
    ∀ A : Fin n → Fin n → ℝ,
      (∀ u v, T.adj u v = true → 0 ≤ A u v ∧ A u v ≤ 1) →
      (∀ u v w, T.adj u v = true → T.adj v w = true → T.adj w u = true → A u v + A v w ≤ 1) →
      (∀ v, ∑ u : Fin n, (if T.adj v u = true then A v u else 0) =
        ∑ u : Fin n, (if T.adj u v = true then A u v else 0)) →
      ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then A u v else 0) ≤
        ((n * (n - 1) : ℕ) : ℝ) / 4

/-- **Bridge (`V64` §3.1):** `PairwiseC3PigeonholeHolds` unconditionally implies
    full all-`n` `WeightedEulerianCH4`! -/
theorem pairwiseC3_pigeonhole_implies_weightedEulerianCH4
    (hP : PairwiseC3PigeonholeHolds) : WeightedEulerianCH4 := by
  rw [← unweighted_eulerian_qfree4_four_arcs_le_iff_weightedEulerianCH4]
  intro n D hfree hEul
  obtain ⟨T, hM⟩ := qfree4_exists_host_tournament D hfree
  let A : Fin n → Fin n → ℝ := fun u v => if D.adj u v = true then 1 else 0
  have hA_rng : ∀ u v, T.adj u v = true → 0 ≤ A u v ∧ A u v ≤ 1 := fun u v _ => by
    dsimp only [A]; split_ifs <;> norm_num
  have hA_c3 : ∀ u v w, T.adj u v = true → T.adj v w = true → T.adj w u = true → A u v + A v w ≤ 1 := by
    intro u v w huv hvw hwu
    dsimp only [A]
    by_cases h1 : D.adj u v = true <;> by_cases h2 : D.adj v w = true
    · exact absurd ⟨h1, h2⟩ (hM.2.2 u v w huv hvw hwu)
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hA_eul : ∀ v, ∑ u : Fin n, (if T.adj v u = true then A v u else 0) =
      ∑ u : Fin n, (if T.adj u v = true then A u v else 0) := fun v => by
    have hL : ∑ u : Fin n, (if T.adj v u = true then A v u else 0) = (D.outDeg v : ℝ) := by
      simp only [OrientedDigraph.outDeg, OrientedDigraph.outNbrs, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => by
        dsimp only [A]; by_cases h : D.adj v u = true
        · simp [h, hM.2.1 v u h]
        · simp [h]
    have hR : ∑ u : Fin n, (if T.adj u v = true then A u v else 0) = (D.inDeg v : ℝ) := by
      simp only [OrientedDigraph.inDeg, OrientedDigraph.inNbrs, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => by
        dsimp only [A]; by_cases h : D.adj u v = true
        · simp [h, hM.2.1 u v h]
        · simp [h]
    have hE : (D.outDeg v : ℝ) = (D.inDeg v : ℝ) := by exact_mod_cast hEul v
    rw [hL, hR, hE]
  have hbd := hP n T hM.1 A hA_rng hA_c3 hA_eul
  have hsum_eq : ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then A u v else 0) = (arcCount D : ℝ) := by
    rw [arcCount_eq_sum_ite]; push_cast
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      dsimp only [A]; by_cases h : D.adj u v = true
      · simp [h, hM.2.1 u v h]
      · simp [h]
  rw [hsum_eq] at hbd
  have hR : (4 * arcCount D : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by linarith
  exact_mod_cast hR

/-- Predicate for an odd-group Abelian tournament connection set `S ⊔ (-S) = G \ {0}`. -/
def IsTournamentConnSet {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G) : Prop :=
  (0 : G) ∉ S ∧ (∀ s ∈ S, -s ∉ S) ∧ (∀ x : G, x ≠ 0 → x ∈ S ∨ -x ∈ S)

/-- **Kneser–Hall Exact 2-Factor Bijection & Unconditional Pairwise-3-Cycle Closure on ALL
    Odd Finite Abelian Cayley Tournaments (`V64` Thm 3.1):**
    For EVERY finite `AddCommGroup G` and EVERY tournament connection set `S ⊔ (-S) = G \ {0}`:
    1. Universal Hall expansion: `∀ I ⊆ S, |I| ≤ |(S + I) ∩ (-S)|`.
    2. Exact 2-factor bijection `π : S ≃ S` with `-(s + π s) ∈ S` for all `s ∈ S`.
    3. Unconditional `0.250000` bound (WITHOUT Eulerian balance, sign, or Cayley symmetry!):
       every `A : G → G → ℝ` obeying `A x y + A y z ≤ 1` on every directed 3-cycle of `Cay(G, S)`
       satisfies `∑_{x ∈ G} ∑_{s ∈ S} A x (x + s) ≤ |G| * (|G| - 1) / 4`! -/
theorem oddAbelianCayley_kneserHall_twoFactor_bijection
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (hT : IsTournamentConnSet S) :
    (∀ I : Finset G, I ⊆ S → I.card ≤ (addFinset S I ∩ S.image (-·)).card) ∧
    (∃ π : Equiv.Perm { s : G // s ∈ S }, ∀ s : { s : G // s ∈ S }, -(s.1 + (π s).1) ∈ S) ∧
    (∀ A : G → G → ℝ,
      (∀ x y z : G, y - x ∈ S → z - y ∈ S → x - z ∈ S → A x y + A y z ≤ 1) →
      ∑ x : G, ∑ s ∈ S, A x (x + s) ≤ ((Fintype.card G * (Fintype.card G - 1) : ℕ) : ℝ) / 4) := by
  -- 1. Universal Hall expansion directly from `abelian_qfree2_sumset_hall`!
  have hHall : ∀ I : Finset G, I ⊆ S → I.card ≤ (addFinset S I ∩ S.image (-·)).card := by
    intro I hI
    have h1 := abelian_qfree2_sumset_hall S hT.1 hT.2.1 I hI
    have heq : addFinset S I \ S = addFinset S I ∩ S.image (-·) := by
      ext g; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨hg_sum, hg_not⟩
        refine ⟨hg_sum, -g, ?_, neg_neg g⟩
        unfold addFinset at hg_sum
        obtain ⟨a, ha, hbi⟩ := Finset.mem_biUnion.mp hg_sum
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hbi
        have hne0 : a + b ≠ 0 := fun h0 => by
          have hb_eq : b = -a := eq_neg_of_add_eq_zero_right h0
          rw [hb_eq] at hb; exact hT.2.1 a ha (hI hb)
        rcases hT.2.2 (a + b) hne0 with hS | hmS
        · exact absurd hS hg_not
        · exact hmS
      · rintro ⟨hg_sum, s, hs, rfl⟩
        exact ⟨hg_sum, hT.2.1 s hs⟩
    rwa [← heq]
  -- 2. Exact 2-factor bijection `π : S ≃ S` via Hall's Marriage Theorem!
  have hBij : ∃ π : Equiv.Perm { s : G // s ∈ S }, ∀ s : { s : G // s ∈ S }, -(s.1 + (π s).1) ∈ S := by
    let adjF : { s : G // s ∈ S } → Finset { s : G // s ∈ S } := fun s =>
      Finset.univ.filter fun t => -(s.1 + t.1) ∈ S
    have hcond : ∀ I : Finset { s : G // s ∈ S }, I.card ≤ (I.biUnion adjF).card := by
      intro I
      let Ig : Finset G := I.image Subtype.val
      have hIg_sub : Ig ⊆ S := fun x hx => by
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx; exact s.2
      have hIg_card : Ig.card = I.card := Finset.card_image_of_injective I Subtype.val_injective
      have hbi_eq : (I.biUnion adjF).card = (addFinset S Ig ∩ S.image (-·)).card := by
        refine Finset.card_bij (fun t _ => -t.1) (fun t ht => ?_) (fun t1 _ t2 _ heq => ?_) (fun x hx => ?_)
        · obtain ⟨s, hsI, ht_adj⟩ := Finset.mem_biUnion.mp ht
          have hmem : -(s.1 + t.1) ∈ S := (Finset.mem_filter.mp ht_adj).2
          refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image.mpr ⟨t.1, t.2, rfl⟩⟩
          unfold addFinset
          refine Finset.mem_biUnion.mpr ⟨-(s.1 + t.1), hmem, Finset.mem_image.mpr
            ⟨s.1, Finset.mem_image.mpr ⟨s, hsI, rfl⟩, by abel⟩⟩
        · exact Subtype.ext (neg_injective heq)
        · obtain ⟨hx_sum, hx_neg⟩ := Finset.mem_inter.mp hx
          obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp hx_neg
          unfold addFinset at hx_sum
          obtain ⟨u, huS, hbi⟩ := Finset.mem_biUnion.mp hx_sum
          obtain ⟨sg, hsg, hadd⟩ := Finset.mem_image.mp hbi
          obtain ⟨s, hsI, rfl⟩ := Finset.mem_image.mp hsg
          have hu_eq : -(s.1 + t0) = u := by
            have h0 : u + (s.1 + t0) = 0 := by rw [← add_assoc, hadd]; abel
            exact (eq_neg_of_add_eq_zero_left h0).symm
          refine ⟨⟨t0, ht0⟩, Finset.mem_biUnion.mpr ⟨s, hsI, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hu_eq.symm ▸ huS⟩⟩, rfl⟩
      rw [hbi_eq, ← hIg_card]
      exact hHall Ig hIg_sub
    obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective adjF).mp hcond
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩
    exact ⟨Equiv.ofBijective f hbij, fun s => (Finset.mem_filter.mp (hfmem s)).2⟩
  -- 3. Unconditional `0.250000` bound by summing `A(x, x+s) + A(x+s, x+s+π s) ≤ 1`!
  refine ⟨hHall, hBij, fun A hPair => ?_⟩
  obtain ⟨π, hπ⟩ := hBij
  have h2S : 2 * S.card = Fintype.card G - 1 := by
    have hdisj : Disjoint S (S.image (-·)) := Finset.disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h2; exact hT.2.1 s hs h1
    have hunion : S ∪ S.image (-·) = Finset.univ.erase (0 : G) := by
      ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro (h | ⟨s, hs, rfl⟩)
        · rintro rfl; exact hT.1 h
        · intro h0; have : s = 0 := neg_eq_zero.mp h0; subst this; exact hT.1 hs
      · intro hne
        rcases hT.2.2 x hne with h | h
        · exact Or.inl h
        · exact Or.inr ⟨-x, h, neg_neg x⟩
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S neg_injective,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hc
    omega
  have hsum2 : 2 * ∑ x : G, ∑ s ∈ S, A x (x + s) ≤ ((Fintype.card G * S.card : ℕ) : ℝ) := by
    have hreidx : ∑ x : G, ∑ s : { s : G // s ∈ S }, A (x + s.1) (x + s.1 + (π s).1) =
        ∑ x : G, ∑ s : { s : G // s ∈ S }, A x (x + s.1) := by
      rw [Finset.sum_comm]
      have h1 : ∀ s : { s : G // s ∈ S }, ∑ x : G, A (x + s.1) (x + s.1 + (π s).1) =
          ∑ y : G, A y (y + (π s).1) := fun s =>
        Fintype.sum_equiv (Equiv.addRight s.1) _ _ fun x => by simp [add_assoc]
      simp_rw [h1]
      rw [Equiv.sum_comp π (fun t : { s : G // s ∈ S } => ∑ y : G, A y (y + t.1)), Finset.sum_comm]
    have hcoe : ∑ x : G, ∑ s ∈ S, A x (x + s) = ∑ x : G, ∑ s : { s : G // s ∈ S }, A x (x + s.1) :=
      Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort S (fun s => A x (x + s))).symm
    rw [hcoe, two_mul]
    conv_lhs => arg 2; rw [← hreidx]
    rw [← Finset.sum_add_distrib]
    calc ∑ x : G, ((∑ s : { s : G // s ∈ S }, A x (x + s.1)) +
            ∑ s : { s : G // s ∈ S }, A (x + s.1) (x + s.1 + (π s).1))
        = ∑ x : G, ∑ s : { s : G // s ∈ S }, (A x (x + s.1) + A (x + s.1) (x + s.1 + (π s).1)) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_add_distrib.symm
      _ ≤ ∑ _x : G, ∑ _s : { s : G // s ∈ S }, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s _ =>
              hPair x (x + s.1) (x + s.1 + (π s).1) (by simp [s.2])
                (by simp [(π s).2]) (by
                  have : x - (x + s.1 + (π s).1) = -(s.1 + (π s).1) := by abel
                  rw [this]; exact hπ s)
      _ = ((Fintype.card G * S.card : ℕ) : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hmul_nat : 2 * (Fintype.card G * S.card) = Fintype.card G * (Fintype.card G - 1) := by
    rw [← h2S]; ring
  have hmul_R : 2 * ((Fintype.card G * S.card : ℕ) : ℝ) = ((Fintype.card G * (Fintype.card G - 1) : ℕ) : ℝ) := by
    exact_mod_cast hmul_nat
  linarith

/-- **Weighted-Regular (Bipartisan) 3-Cycle/Transitive Conservation Identity & Single-Arc `2×` Expansion (`V64` Prop 3.2):**
    For any tournament `T` with weighted-regular (bipartisan) weights `w : Fin n → ℝ`
    (`∀ u, ∑_{u → z} w z = ∑_{z → u} w z`), every arc `x → y` satisfies:
    1. `c_3^w(x, y) - t_2^w(x, y) = (w x + w y) / 2`.
    2. If `w ≥ 0`, then `2 * (w x * w y) ≤ (w x + w y) * c_3^w(x, y)` (single-arc `2×` expansion!). -/
theorem weightedRegular_c3_sub_t2_identity {n : ℕ} (T : OrientedDigraph n) (hT : IsTournament T)
    (w : Fin n → ℝ)
    (hbip : ∀ u : Fin n, ∑ z : Fin n, (if T.adj u z = true then w z else 0) =
      ∑ z : Fin n, (if T.adj z u = true then w z else 0))
    (x y : Fin n) (hxy : T.adj x y = true) :
    let c3w := ∑ z : Fin n, if T.adj y z = true ∧ T.adj z x = true then w z else 0
    let t2w := ∑ z : Fin n, if T.adj x z = true ∧ T.adj z y = true then w z else 0
    (c3w - t2w = (w x + w y) / 2) ∧
    ((∀ u, 0 ≤ w u) → 2 * (w x * w y) ≤ (w x + w y) * c3w) := by
  intro c3w t2w
  have hne : x ≠ y := fun h => by subst h; rw [T.irrefl] at hxy; cases hxy
  have hyx : T.adj y x = false := T.antisymm x y hxy
  have hdiff_zero :
      (∑ z : Fin n, ((if T.adj y z = true then w z else 0) - (if T.adj z y = true then w z else 0))) -
      (∑ z : Fin n, ((if T.adj x z = true then w z else 0) - (if T.adj z x = true then w z else 0))) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hbip y, hbip x, sub_self, sub_self, sub_self]
  have hcombine :
      ∑ z : Fin n, (((if T.adj y z = true then w z else 0) - (if T.adj z y = true then w z else 0)) -
        ((if T.adj x z = true then w z else 0) - (if T.adj z x = true then w z else 0))) =
      2 * c3w - 2 * t2w - (w x + w y) := by
    have hterm : ∀ z : Fin n,
        (((if T.adj y z = true then w z else 0) - (if T.adj z y = true then w z else 0)) -
          ((if T.adj x z = true then w z else 0) - (if T.adj z x = true then w z else 0))) =
        2 * (if T.adj y z = true ∧ T.adj z x = true then w z else 0) -
        2 * (if T.adj x z = true ∧ T.adj z y = true then w z else 0) -
        (if z = x then w x else 0) - (if z = y then w y else 0) := fun z => by
      by_cases hzx : z = x
      · subst hzx; simp [T.irrefl, hxy, hyx, hne]
      · by_cases hzy : z = y
        · subst hzy; simp [T.irrefl, hxy, hyx, Ne.symm hne]
        · rcases hT x z (Ne.symm hzx) with hxz | hzx' <;> rcases hT y z (Ne.symm hzy) with hyz | hzy'
          · simp [hzx, hzy, hxz, T.antisymm _ _ hxz, hyz, T.antisymm _ _ hyz]
          · simp [hzx, hzy, hxz, T.antisymm _ _ hxz, hzy', T.antisymm _ _ hzy']; ring
          · simp [hzx, hzy, hzx', T.antisymm _ _ hzx', hyz, T.antisymm _ _ hyz]; ring
          · simp [hzx, hzy, hzx', T.antisymm _ _ hzx', hzy', T.antisymm _ _ hzy']
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only [c3w, t2w]; ring
  rw [← Finset.sum_sub_distrib, hcombine] at hdiff_zero
  have hid : c3w - t2w = (w x + w y) / 2 := by linarith
  refine ⟨hid, fun hw => ?_⟩
  have ht2_nn : 0 ≤ t2w := Finset.sum_nonneg fun z _ => by split_ifs; exact hw z; exact le_rfl
  have hc3_ge : (w x + w y) / 2 ≤ c3w := by linarith
  have h1 : (w x + w y) * ((w x + w y) / 2) ≤ (w x + w y) * c3w :=
    mul_le_mul_of_nonneg_left hc3_ge (add_nonneg (hw x) (hw y))
  nlinarith [sq_nonneg (w x - w y)]

/-! ==========================================================================
    Part 3 — 2-Line TU Integral Layering Equivalence & Cyclic Coboundary
             Collapse (`LP_cob` / `Cob-FHT`) (`V65` §§2–3)
    ========================================================================== -/

/-- **Integral Layering Exact Max–Min Theorem (`V65` Thm 2.1(1)–(2)):**
    For EVERY finite oriented digraph `R` on `n` vertices (no Eulerian hypothesis, no `QFree` hypothesis!):
    1. Weak duality: every Eulerian subdigraph `D ⊆ R` and every integer potential `h : Fin n → ℤ` obey
       `|A(D)| ≤ ∑_{(u, v) ∈ E(R)} max(1 + h u - h v, 0)`.
    2. Strong integral duality: there EXISTS an Eulerian subdigraph `D* ⊆ R` AND an integer layering
       `h* : Fin n → ℤ` attaining exact equality! -/
theorem digraph_max_eulerian_eq_min_integral_layering {n : ℕ} (R : OrientedDigraph n) :
    (∀ (D : OrientedDigraph n), (∀ u v, D.adj u v = true → R.adj u v = true) →
        D.IsEulerian → ∀ (h : Fin n → ℤ),
      (arcCount D : ℤ) ≤ ∑ u : Fin n, ∑ v : Fin n,
        if R.adj u v = true then max (1 + h u - h v) 0 else 0) ∧
    (∃ (D : OrientedDigraph n) (h : Fin n → ℤ),
      (∀ u v, D.adj u v = true → R.adj u v = true) ∧ D.IsEulerian ∧
      (arcCount D : ℤ) = ∑ u : Fin n, ∑ v : Fin n,
        if R.adj u v = true then max (1 + h u - h v) 0 else 0) := by
  -- Weak duality: sum `1 + h u - h v` over Eulerian `D ⊆ R` (potentials telescope to 0!).
  have hweak : ∀ (D : OrientedDigraph n), (∀ u v, D.adj u v = true → R.adj u v = true) →
      D.IsEulerian → ∀ h : Fin n → ℤ,
      (arcCount D : ℤ) ≤ ∑ u : Fin n, ∑ v : Fin n,
        if R.adj u v = true then max (1 + h u - h v) 0 else 0 := by
    intro D hsub hEul h
    have htel : ∑ u : Fin n, ∑ v : Fin n, (if D.adj u v = true then (h u - h v) else 0) = 0 := by
      have h1 : ∑ u : Fin n, ∑ v : Fin n, (if D.adj u v = true then (h u - h v) else 0) =
          (∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then h u else 0) -
          (∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then h v else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [h1]
      have hL : ∑ u : Fin n, ∑ v : Fin n, (if D.adj u v = true then h u else 0) =
          ∑ u : Fin n, (D.outDeg u : ℤ) * h u := Finset.sum_congr rfl fun u _ => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
      have hR : ∑ u : Fin n, ∑ v : Fin n, (if D.adj u v = true then h v else 0) =
          ∑ v : Fin n, (D.inDeg v : ℤ) * h v := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
      have hE : ∀ v, (D.outDeg v : ℤ) = (D.inDeg v : ℤ) := fun v => by exact_mod_cast hEul v
      rw [hL, hR]; simp_rw [hE]; exact sub_self _
    have hD_eq : (arcCount D : ℤ) = ∑ u : Fin n, ∑ v : Fin n,
        if D.adj u v = true then (1 + h u - h v) else 0 := by
      have hsplit : ∑ u : Fin n, ∑ v : Fin n, (if D.adj u v = true then (1 + h u - h v) else 0) =
          (∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then (1 : ℤ) else 0) +
          (∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then (h u - h v) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [hsplit, htel, add_zero, arcCount_eq_sum_ite]; push_cast; rfl
    rw [hD_eq]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    by_cases hD : D.adj u v = true
    · rw [ite_eq_left hD, ite_eq_left (hsub u v hD)]; exact le_max_left _ _
    · rw [ite_eq_right hD]
      by_cases hR : R.adj u v = true
      · rw [ite_eq_left hR]; exact le_max_right _ _
      · rw [ite_eq_right hR]
  refine ⟨hweak, ?_⟩
  -- Strong integral duality: choose an Eulerian subdigraph `D* ⊆ R` maximizing `arcCount`!
  let eulPred (A : Fin n → Fin n → Bool) : Prop :=
    (∀ u v, A u v = true → R.adj u v = true) ∧
    (∀ v, (Finset.univ.filter fun u => A v u = true).card = (Finset.univ.filter fun u => A u v = true).card)
  let eulSet : Finset (Fin n → Fin n → Bool) := Finset.univ.filter eulPred
  have h0_mem : (fun _ _ => false) ∈ eulSet :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun _ _ h => (by cases h), fun _ => by simp⟩⟩
  obtain ⟨Astar, hAstar_mem, hAstar_max⟩ := Finset.exists_max_image eulSet
    (fun A => ∑ u : Fin n, ∑ v : Fin n, if A u v = true then 1 else 0) ⟨_, h0_mem⟩
  have hAstar_sub : ∀ u v, Astar u v = true → R.adj u v = true := (Finset.mem_filter.mp hAstar_mem).2.1
  have hAstar_eul : ∀ v, (Finset.univ.filter fun u => Astar v u = true).card =
      (Finset.univ.filter fun u => Astar u v = true).card := (Finset.mem_filter.mp hAstar_mem).2.2
  let Dstar : OrientedDigraph n :=
    { adj := Astar
      irrefl := fun v => Bool.eq_false_iff.mpr fun h => by have := hAstar_sub v v h; rw [R.irrefl] at this; cases this
      antisymm := fun u v h => Bool.eq_false_iff.mpr fun h' => by
        have h1 := hAstar_sub u v h; have h2 := hAstar_sub v u h'
        rw [R.antisymm u v h1] at h2; cases h2 }
  -- Residual digraph: `u → v` weight `-1` if `R(u,v) ∧ ¬D*(u,v)`; `v → u` weight `+1` if `D*(u,v)`!
  let resAdj : Fin n → Fin n → Bool := fun u v =>
    decide ((R.adj u v = true ∧ Astar u v = false) ∨ Astar v u = true)
  let resW : Fin n → Fin n → ℤ := fun u v =>
    if R.adj u v = true ∧ Astar u v = false then -1 else if Astar v u = true then 1 else 0
  have hres_excl : ∀ u v, ¬((R.adj u v = true ∧ Astar u v = false) ∧ Astar v u = true) := by
    intro u v ⟨⟨hR, _⟩, hA⟩
    have hR' := hAstar_sub v u hA; rw [R.antisymm u v hR] at hR'; cases hR'
  -- Prove EVERY nonempty closed residual walk has weight `≥ 0` (by strong induction on length `L`,
  -- toggling `Astar` along a simple negative cycle gives a larger Eulerian subdigraph!).
  have hno_neg : ∀ (L : ℕ) (hL : 0 < L) (γ : Fin L → Fin n),
      (∀ t : Fin L, resAdj (γ t) (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩) = true) →
      0 ≤ ∑ t : Fin L, resW (γ t) (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩) := fun L => by
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro hL γ hγ
      by_cases hinj : Function.Injective γ
      · -- Simple cycle `γ`: toggle `Astar` along `γ`!
        let nxt (t : Fin L) : Fin n := γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩
        have hγ_ne : ∀ t : Fin L, γ t ≠ nxt t := fun t heq => by
          have h1 := decide_eq_true_iff.mp (hγ t)
          rw [heq] at h1
          rcases h1 with ⟨hR, _⟩ | hA
          · rw [R.irrefl] at hR; cases hR
          · have := hAstar_sub _ _ hA; rw [R.irrefl] at this; cases this
        -- Every ordered pair `(u, v)` appears at most once as `(γ t, nxt t)` (by injectivity of `γ`),
        -- AND `(γ t, nxt t)` and `(nxt t', γ t')` can NEVER both occur in `resAdj` if `R(u,v)`!
        have hon_fwd : ∀ u v : Fin n,
            (∃ t : Fin L, γ t = u ∧ nxt t = v) → (∃ t' : Fin L, γ t' = v ∧ nxt t' = u) →
            R.adj u v = true → False := by
          rintro u v ⟨t, rfl, rfl⟩ ⟨t', h1, h2⟩ hRuv
          have ht1 := decide_eq_true_iff.mp (hγ t)
          have ht2 := decide_eq_true_iff.mp (hγ t')
          change (R.adj (γ t') (nxt t') = true ∧ Astar (γ t') (nxt t') = false) ∨ Astar (nxt t') (γ t') = true at ht2
          rw [h1, h2] at ht2
          have hRvu : R.adj (nxt t) (γ t) = false := R.antisymm _ _ hRuv
          rcases ht1 with ⟨_, hAf⟩ | hAb
          · rcases ht2 with ⟨hR2, _⟩ | hA2
            · rw [hRvu] at hR2; cases hR2
            · rw [hAf] at hA2; cases hA2
          · have := hAstar_sub _ _ hAb; rw [hRvu] at this; cases this
        let isFwd (u v : Fin n) : Prop :=
          ∃ t : Fin L, γ t = u ∧ nxt t = v ∧ R.adj u v = true ∧ Astar u v = false
        let isBwd (u v : Fin n) : Prop :=
          ∃ t : Fin L, γ t = v ∧ nxt t = u ∧ Astar u v = true
        let Anew : Fin n → Fin n → Bool := fun u v =>
          if isFwd u v then true else if isBwd u v then false else Astar u v
        have hAnew_sub : ∀ u v, Anew u v = true → R.adj u v = true := by
          intro u v h; dsimp only [Anew] at h
          by_cases h1 : isFwd u v
          · obtain ⟨_, _, _, hR, _⟩ := h1; exact hR
          · by_cases h2 : isBwd u v
            · simp only [h1, h2, ↓reduceIte] at h; cases h
            · simp only [h1, h2, ↓reduceIte] at h; exact hAstar_sub u v h
        have hdiff_uv : ∀ u v : Fin n,
            (if Anew u v = true then (1 : ℤ) else 0) - (if Astar u v = true then (1 : ℤ) else 0) =
            (if isFwd u v then (1 : ℤ) else 0) - (if isBwd u v then (1 : ℤ) else 0) := by
          intro u v; dsimp only [Anew]
          by_cases hf : isFwd u v
          · have ⟨_, _, _, _, hAf⟩ := hf
            have hnb : ¬isBwd u v := by rintro ⟨_, _, _, hAt⟩; rw [hAf] at hAt; cases hAt
            simp [hf, hnb, hAf]
          · by_cases hb : isBwd u v
            · have ⟨_, _, _, hAt⟩ := hb
              simp [hf, hb, hAt]
            · simp [hf, hb]
        -- Since `γ` is injective, for each `(u, v)` there is at most one `t` with `(γ t, nxt t) = (u, v)`,
        -- so indicator of `isFwd u v` equals `∑ t, if γ t = u ∧ nxt t = v ∧ R.adj u v ∧ ¬Astar u v then 1 else 0`!
        have hfwd_sum : ∀ u v : Fin n,
            (if isFwd u v then (1 : ℤ) else 0) =
            ∑ t : Fin L, if γ t = u ∧ nxt t = v ∧ R.adj u v = true ∧ Astar u v = false then (1 : ℤ) else 0 := by
          intro u v
          by_cases hf : isFwd u v
          · obtain ⟨t0, ht1, ht2, hR, hAf⟩ := hf
            rw [ite_eq_left ⟨t0, ht1, ht2, hR, hAf⟩, Finset.sum_eq_single t0]
            · simp [ht1, ht2, hR, hAf]
            · intro t _ hne; simp only [ite_eq_right_iff]; rintro ⟨h1, _, _, _⟩
              exact absurd (hinj (h1.trans ht1.symm)) hne
            · intro h; exact absurd (Finset.mem_univ t0) h
          · rw [ite_eq_right hf]; symm; refine Finset.sum_eq_zero fun t _ => ?_
            exact ite_eq_right (fun h => hf ⟨t, h⟩)
        have hbwd_sum : ∀ u v : Fin n,
            (if isBwd u v then (1 : ℤ) else 0) =
            ∑ t : Fin L, if γ t = v ∧ nxt t = u ∧ Astar u v = true then (1 : ℤ) else 0 := by
          intro u v
          by_cases hb : isBwd u v
          · obtain ⟨t0, ht1, ht2, hAt⟩ := hb
            rw [ite_eq_left ⟨t0, ht1, ht2, hAt⟩, Finset.sum_eq_single t0]
            · simp [ht1, ht2, hAt]
            · intro t _ hne; simp only [ite_eq_right_iff]; rintro ⟨h1, _, _⟩
              exact absurd (hinj (h1.trans ht1.symm)) hne
            · intro h; exact absurd (Finset.mem_univ t0) h
          · rw [ite_eq_right hb]; symm; refine Finset.sum_eq_zero fun t _ => ?_
            exact ite_eq_right (fun h => hb ⟨t, h⟩)
        have hstep_dich : ∀ t : Fin L,
            ((R.adj (γ t) (nxt t) = true ∧ Astar (γ t) (nxt t) = false) ∧ Astar (nxt t) (γ t) = false) ∨
            (¬(R.adj (γ t) (nxt t) = true ∧ Astar (γ t) (nxt t) = false) ∧ Astar (nxt t) (γ t) = true) := by
          intro t
          rcases decide_eq_true_iff.mp (hγ t) with ⟨hR, hAf⟩ | hAt
          · left; refine ⟨⟨hR, hAf⟩, Bool.eq_false_iff.mpr fun hAt => hres_excl _ _ ⟨⟨hR, hAf⟩, hAt⟩⟩
          · right; refine ⟨fun h => hres_excl _ _ ⟨h, hAt⟩, hAt⟩
        -- Prove `Anew` is Eulerian!
        have hAnew_eul : ∀ v : Fin n,
            (Finset.univ.filter fun u => Anew v u = true).card =
            (Finset.univ.filter fun u => Anew u v = true).card := by
          intro v
          have hZ : ((Finset.univ.filter fun u => Anew v u = true).card : ℤ) -
              ((Finset.univ.filter fun u => Anew u v = true).card : ℤ) = 0 := by
            have hstar0 : ((Finset.univ.filter fun u => Astar v u = true).card : ℤ) -
                ((Finset.univ.filter fun u => Astar u v = true).card : ℤ) = 0 := by
              rw [hAstar_eul v, sub_self]
            have hdelta : (((Finset.univ.filter fun u => Anew v u = true).card : ℤ) -
                ((Finset.univ.filter fun u => Anew u v = true).card : ℤ)) -
                (((Finset.univ.filter fun u => Astar v u = true).card : ℤ) -
                ((Finset.univ.filter fun u => Astar u v = true).card : ℤ)) =
                ∑ t : Fin L, ((if γ t = v then (1 : ℤ) else 0) - (if nxt t = v then (1 : ℤ) else 0)) := by
              simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
              have h1 : (∑ u : Fin n, if Anew v u = true then (1 : ℤ) else 0) -
                  (∑ u : Fin n, if Astar v u = true then (1 : ℤ) else 0) =
                  ∑ t : Fin L, ((if γ t = v ∧ R.adj (γ t) (nxt t) = true ∧ Astar (γ t) (nxt t) = false then (1 : ℤ) else 0) -
                    (if nxt t = v ∧ Astar (nxt t) (γ t) = true then (1 : ℤ) else 0)) := by
                rw [← Finset.sum_sub_distrib]
                simp_rw [hdiff_uv v, hfwd_sum v, hbwd_sum v]
                rw [Finset.sum_sub_distrib]
                conv_lhs => arg 1; rw [Finset.sum_comm]
                conv_lhs => arg 2; rw [Finset.sum_comm]
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun t _ => ?_
                have hF : (∑ u : Fin n, if γ t = v ∧ nxt t = u ∧ R.adj v u = true ∧ Astar v u = false then (1 : ℤ) else 0) =
                    if γ t = v ∧ R.adj (γ t) (nxt t) = true ∧ Astar (γ t) (nxt t) = false then 1 else 0 := by
                  rw [Finset.sum_eq_single (nxt t)]
                  · by_cases hv : γ t = v
                    · subst hv; simp
                    · simp [hv]
                  · intro u _ hne; simp [Ne.symm hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                have hB : (∑ u : Fin n, if γ t = u ∧ nxt t = v ∧ Astar v u = true then (1 : ℤ) else 0) =
                    if nxt t = v ∧ Astar (nxt t) (γ t) = true then 1 else 0 := by
                  rw [Finset.sum_eq_single (γ t)]
                  · by_cases hv : nxt t = v
                    · subst hv; simp
                    · simp [hv]
                  · intro u _ hne; simp [Ne.symm hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [hF, hB]
              have h2 : (∑ u : Fin n, if Anew u v = true then (1 : ℤ) else 0) -
                  (∑ u : Fin n, if Astar u v = true then (1 : ℤ) else 0) =
                  ∑ t : Fin L, ((if nxt t = v ∧ R.adj (γ t) (nxt t) = true ∧ Astar (γ t) (nxt t) = false then (1 : ℤ) else 0) -
                    (if γ t = v ∧ Astar (nxt t) (γ t) = true then (1 : ℤ) else 0)) := by
                rw [← Finset.sum_sub_distrib]
                simp_rw [hdiff_uv _ v, hfwd_sum _ v, hbwd_sum _ v]
                rw [Finset.sum_sub_distrib]
                conv_lhs => arg 1; rw [Finset.sum_comm]
                conv_lhs => arg 2; rw [Finset.sum_comm]
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun t _ => ?_
                have hF : (∑ u : Fin n, if γ t = u ∧ nxt t = v ∧ R.adj u v = true ∧ Astar u v = false then (1 : ℤ) else 0) =
                    if nxt t = v ∧ R.adj (γ t) (nxt t) = true ∧ Astar (γ t) (nxt t) = false then 1 else 0 := by
                  rw [Finset.sum_eq_single (γ t)]
                  · by_cases hv : nxt t = v
                    · subst hv; simp
                    · simp [hv]
                  · intro u _ hne; simp [Ne.symm hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                have hB : (∑ u : Fin n, if γ t = v ∧ nxt t = u ∧ Astar u v = true then (1 : ℤ) else 0) =
                    if γ t = v ∧ Astar (nxt t) (γ t) = true then 1 else 0 := by
                  rw [Finset.sum_eq_single (nxt t)]
                  · by_cases hv : γ t = v
                    · subst hv; simp
                    · simp [hv]
                  · intro u _ hne; simp [Ne.symm hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [hF, hB]
              have hrearr : ((∑ u, if Anew v u = true then (1 : ℤ) else 0) - (∑ u, if Anew u v = true then (1 : ℤ) else 0)) -
                  ((∑ u, if Astar v u = true then (1 : ℤ) else 0) - (∑ u, if Astar u v = true then (1 : ℤ) else 0)) =
                  ((∑ u, if Anew v u = true then (1 : ℤ) else 0) - (∑ u, if Astar v u = true then (1 : ℤ) else 0)) -
                  ((∑ u, if Anew u v = true then (1 : ℤ) else 0) - (∑ u, if Astar u v = true then (1 : ℤ) else 0)) := by ring
              rw [hrearr, h1, h2, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun t _ => ?_
              rcases hstep_dich t with ⟨⟨hR, hAf⟩, hAn⟩ | ⟨hnf, hAt⟩
              · simp [hR, hAf, hAn]
              · simp [hnf, hAt]; ring
            have hcyc0 : ∑ t : Fin L, ((if γ t = v then (1 : ℤ) else 0) - (if nxt t = v then (1 : ℤ) else 0)) = 0 := by
              rw [Finset.sum_sub_distrib]
              let σ : Fin L → Fin L := fun t => ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩
              have hbij : Function.Bijective σ :=
                (Fintype.bijective_iff_injective_and_card σ).mpr ⟨fun x y hxy => Fin.ext (by
                  have hv := congrArg Fin.val hxy; dsimp [σ] at hv
                  have hx := x.isLt; have hy := y.isLt
                  by_cases h1 : x.val + 1 < L <;> by_cases h2 : y.val + 1 < L
                  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
                  · rw [Nat.mod_eq_of_lt h1, show y.val + 1 = L by omega, Nat.mod_self] at hv; omega
                  · rw [Nat.mod_eq_of_lt h2, show x.val + 1 = L by omega, Nat.mod_self] at hv; omega
                  · omega), rfl⟩
              have hEq : ∑ t : Fin L, (if nxt t = v then (1 : ℤ) else 0) =
                  ∑ t : Fin L, (if γ t = v then (1 : ℤ) else 0) :=
                Fintype.sum_bijective σ hbij _ _ (fun _ => rfl)
              rw [hEq, sub_self]
            linarith
          exact_mod_cast (sub_eq_zero.mp hZ)
        have hAnew_mem : Anew ∈ eulSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hAnew_sub, hAnew_eul⟩⟩
        have hle_max := hAstar_max Anew hAnew_mem
        have hle_Z : ((∑ u : Fin n, ∑ v : Fin n, if Anew u v = true then (1 : ℤ) else 0) -
            (∑ u : Fin n, ∑ v : Fin n, if Astar u v = true then (1 : ℤ) else 0)) ≤ 0 := by
          have : (∑ u : Fin n, ∑ v : Fin n, if Anew u v = true then (1 : ℤ) else 0) ≤
              (∑ u : Fin n, ∑ v : Fin n, if Astar u v = true then (1 : ℤ) else 0) := by
            exact_mod_cast hle_max
          linarith
        have htot_eq : (∑ u : Fin n, ∑ v : Fin n, if Anew u v = true then (1 : ℤ) else 0) -
            (∑ u : Fin n, ∑ v : Fin n, if Astar u v = true then (1 : ℤ) else 0) =
            -(∑ t : Fin L, resW (γ t) (nxt t)) := by
          rw [← Finset.sum_sub_distrib]
          have h1 : ∑ u : Fin n, ((∑ v : Fin n, if Anew u v = true then (1 : ℤ) else 0) -
              (∑ v : Fin n, if Astar u v = true then (1 : ℤ) else 0)) =
              ∑ u : Fin n, ∑ v : Fin n, ((if isFwd u v then (1 : ℤ) else 0) - (if isBwd u v then (1 : ℤ) else 0)) :=
            Finset.sum_congr rfl fun u _ => by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => hdiff_uv u v
          rw [h1]
          simp_rw [hfwd_sum, hbwd_sum, Finset.sum_sub_distrib]
          have hFtot : (∑ u : Fin n, ∑ v : Fin n, ∑ t : Fin L,
              if γ t = u ∧ nxt t = v ∧ R.adj u v = true ∧ Astar u v = false then (1 : ℤ) else 0) =
              ∑ t : Fin L, if R.adj (γ t) (nxt t) = true ∧ Astar (γ t) (nxt t) = false then (1 : ℤ) else 0 := by
            trans (∑ u : Fin n, ∑ t : Fin L, ∑ v : Fin n,
              if γ t = u ∧ nxt t = v ∧ R.adj u v = true ∧ Astar u v = false then (1 : ℤ) else 0)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_eq_single (γ t)]
              · rw [Finset.sum_eq_single (nxt t)]
                · simp
                · intro v _ hne; simp [Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro u _ hne; exact Finset.sum_eq_zero fun v _ => by simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
          have hBtot : (∑ u : Fin n, ∑ v : Fin n, ∑ t : Fin L,
              if γ t = v ∧ nxt t = u ∧ Astar u v = true then (1 : ℤ) else 0) =
              ∑ t : Fin L, if Astar (nxt t) (γ t) = true then (1 : ℤ) else 0 := by
            trans (∑ u : Fin n, ∑ t : Fin L, ∑ v : Fin n,
              if γ t = v ∧ nxt t = u ∧ Astar u v = true then (1 : ℤ) else 0)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_eq_single (nxt t)]
              · rw [Finset.sum_eq_single (γ t)]
                · simp
                · intro v _ hne; simp [Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro u _ hne; exact Finset.sum_eq_zero fun v _ => by simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
          rw [hFtot, hBtot, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          dsimp only [resW]
          rcases hstep_dich t with ⟨⟨hR, hAf⟩, hAn⟩ | ⟨hnf, hAt⟩
          · simp [hR, hAf, hAn]
          · simp [hnf, hAt]
        linarith
      · -- Non-injective cycle `γ`: split at `i < j` with `γ i = γ j` into two strictly shorter closed cycles!
        obtain ⟨a, b, hab_eq, hab_ne⟩ := Function.not_injective_iff.mp hinj
        have hex : ∃ i j : Fin L, i.val < j.val ∧ γ i = γ j := by
          rcases lt_or_gt_of_ne (fun h => hab_ne (Fin.ext h)) with hlt | hgt
          · exact ⟨a, b, hlt, hab_eq⟩
          · exact ⟨b, a, hgt, hab_eq.symm⟩
        obtain ⟨i, j, hij, hγij⟩ := hex
        set d1 := j.val - i.val
        set d2 := L - d1
        have hd1_pos : 0 < d1 := by omega
        have hd2_pos : 0 < d2 := by have := j.isLt; omega
        have hd1_lt : d1 < L := by have := j.isLt; omega
        have hd2_lt : d2 < L := by omega
        let γ1 : Fin d1 → Fin n := fun t => γ ⟨i.val + t.val, by have := j.isLt; omega⟩
        let γ2 : Fin d2 → Fin n := fun t =>
          if h : t.val < i.val then γ ⟨t.val, by omega⟩ else γ ⟨t.val + d1, by have := j.isLt; omega⟩
        have hγ1 : ∀ t : Fin d1, resAdj (γ1 t) (γ1 ⟨(t.val + 1) % d1, Nat.mod_lt _ hd1_pos⟩) = true := fun t => by
          by_cases hlast : t.val + 1 < d1
          · simp only [γ1, Nat.mod_eq_of_lt hlast]
            have h1 := hγ ⟨i.val + t.val, by have := j.isLt; omega⟩
            have hmod : (i.val + t.val + 1) % L = i.val + (t.val + 1) := Nat.mod_eq_of_lt (by have := j.isLt; omega)
            simpa only [hmod] using h1
          · have ht_eq : t.val + 1 = d1 := by omega
            simp only [γ1, show (t.val + 1) % d1 = 0 by rw [ht_eq, Nat.mod_self], add_zero]
            have h1 := hγ ⟨i.val + t.val, by have := j.isLt; omega⟩
            have hmod : (i.val + t.val + 1) % L = j.val := by
              rw [show i.val + t.val + 1 = j.val by omega]; exact Nat.mod_eq_of_lt j.isLt
            have hi_eq : (⟨i.val, by have := j.isLt; omega⟩ : Fin L) = i := Fin.ext rfl
            have hj_eq : (⟨(i.val + t.val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = j := Fin.ext hmod
            rw [hj_eq, ← hγij] at h1; rwa [hi_eq]
        have hγ2 : ∀ t : Fin d2, resAdj (γ2 t) (γ2 ⟨(t.val + 1) % d2, Nat.mod_lt _ hd2_pos⟩) = true := fun t => by
          by_cases h1 : t.val + 1 < i.val
          · have hmod : (t.val + 1) % d2 = t.val + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [γ2, hmod, show t.val < i.val by omega, h1, ↓reduceDIte]
            have := hγ ⟨t.val, by omega⟩
            have hmL : (t.val + 1) % L = t.val + 1 := Nat.mod_eq_of_lt (by omega)
            simpa only [hmL] using this
          · by_cases h2 : t.val + 1 = i.val
            · have hmod : (t.val + 1) % d2 = t.val + 1 := Nat.mod_eq_of_lt (by omega)
              simp only [γ2, hmod, show t.val < i.val by omega, show ¬(t.val + 1 < i.val) by omega, ↓reduceDIte]
              have hcur := hγ ⟨t.val, by omega⟩
              have hmL : (t.val + 1) % L = i.val := by rw [h2, Nat.mod_eq_of_lt i.isLt]
              have heq1 : (⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = i := Fin.ext hmL
              have heq2 : (⟨t.val + 1 + d1, by have := j.isLt; omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
              rw [heq1, hγij] at hcur; rwa [heq2]
            · by_cases h3 : t.val + 1 < d2
              · have hmod : (t.val + 1) % d2 = t.val + 1 := Nat.mod_eq_of_lt h3
                simp only [γ2, hmod, show ¬(t.val < i.val) by omega, show ¬(t.val + 1 < i.val) by omega, ↓reduceDIte]
                have hcur := hγ ⟨t.val + d1, by have := j.isLt; omega⟩
                have hmL : (t.val + d1 + 1) % L = t.val + 1 + d1 := by
                  rw [show t.val + d1 + 1 = t.val + 1 + d1 by omega]
                  exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
                simpa only [hmL] using hcur
              · have hlast : t.val + 1 = d2 := by omega
                have hmod : (t.val + 1) % d2 = 0 := by rw [hlast, Nat.mod_self]
                simp only [γ2, hmod, show ¬(t.val < i.val) by omega, ↓reduceDIte]
                have hcur := hγ ⟨t.val + d1, by have := j.isLt; omega⟩
                have hmL : (t.val + d1 + 1) % L = 0 := by rw [show t.val + d1 + 1 = L by omega, Nat.mod_self]
                by_cases hi0 : 0 < i.val
                · simp only [hi0, ↓reduceDIte]
                  simpa only [hmL] using hcur
                · simp only [hi0, ↓reduceDIte, zero_add]
                  have hi_eq : (⟨(t.val + d1 + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = i := Fin.ext (by dsimp; rw [hmL]; omega)
                  have hj_eq : (⟨d1, by have := j.isLt; omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
                  rw [hi_eq, hγij] at hcur; rwa [hj_eq]
        have hnn1 := ih d1 hd1_lt hd1_pos γ1 hγ1
        have hnn2 := ih d2 hd2_lt hd2_pos γ2 hγ2
        let e_cyc : Fin d1 ⊕ Fin d2 ≃ Fin L :=
          { toFun := fun z => match z with
              | Sum.inl t => ⟨i.val + t.val, by have := j.isLt; omega⟩
              | Sum.inr t => if t.val < i.val then ⟨t.val, by omega⟩ else ⟨t.val + d1, by have := j.isLt; omega⟩
            invFun := fun t =>
              if h1 : t.val < i.val then Sum.inr ⟨t.val, by omega⟩
              else if h2 : t.val < j.val then Sum.inl ⟨t.val - i.val, by omega⟩
              else Sum.inr ⟨t.val - d1, by have := t.isLt; omega⟩
            left_inv := by
              rintro (t | t)
              · simp only [show ¬(i.val + t.val < i.val) by omega, show i.val + t.val < j.val by omega, ↓reduceDIte]
                congr 1; exact Fin.ext (by dsimp; omega)
              · by_cases h : t.val < i.val
                · simp [h]
                · simp only [h, ↓reduceIte, show ¬(t.val + d1 < i.val) by omega, show ¬(t.val + d1 < j.val) by omega, ↓reduceDIte]
                  congr 1; exact Fin.ext (by dsimp; omega)
            right_inv := fun t => by
              by_cases h1 : t.val < i.val
              · simp [h1]
              · by_cases h2 : t.val < j.val
                · simp only [h1, h2, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
                · simp only [h1, h2, ↓reduceDIte, show ¬(t.val - d1 < i.val) by omega, ↓reduceIte]
                  exact Fin.ext (by dsimp; omega) }
        have hsum_split : ∑ t : Fin L, resW (γ t) (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩) =
            (∑ t : Fin d1, resW (γ1 t) (γ1 ⟨(t.val + 1) % d1, Nat.mod_lt _ hd1_pos⟩)) +
            (∑ t : Fin d2, resW (γ2 t) (γ2 ⟨(t.val + 1) % d2, Nat.mod_lt _ hd2_pos⟩)) := by
          rw [← Equiv.sum_comp e_cyc, Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun t _ => ?_
            dsimp [e_cyc, γ1]
            by_cases hlast : t.val + 1 < d1
            · simp only [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by have := j.isLt; omega : i.val + t.val + 1 < L)]
              exact congrArg (resW _) (congrArg γ (Fin.ext (by dsimp; omega)))
            · have ht_eq : t.val + 1 = d1 := by omega
              simp only [show (t.val + 1) % d1 = 0 by rw [ht_eq, Nat.mod_self], add_zero]
              have hj_eq : (⟨(i.val + t.val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = j :=
                Fin.ext (by dsimp; rw [show i.val + t.val + 1 = j.val by omega]; exact Nat.mod_eq_of_lt j.isLt)
              have hi_eq : (⟨i.val, by have := j.isLt; omega⟩ : Fin L) = i := Fin.ext rfl
              rw [hj_eq, hi_eq, hγij]
          · refine Finset.sum_congr rfl fun t _ => ?_
            dsimp [e_cyc, γ2]
            by_cases h1 : t.val + 1 < i.val
            · simp only [show t.val < i.val by omega, h1, ↓reduceIte, ↓reduceDIte,
                Nat.mod_eq_of_lt (by omega : t.val + 1 < d2), Nat.mod_eq_of_lt (by omega : t.val + 1 < L)]
            · by_cases h2 : t.val + 1 = i.val
              · simp only [show t.val < i.val by omega, show ¬(t.val + 1 < i.val) by omega, ↓reduceIte, ↓reduceDIte,
                  Nat.mod_eq_of_lt (by omega : t.val + 1 < d2)]
                have heq1 : (⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = i :=
                  Fin.ext (by dsimp; rw [h2]; exact Nat.mod_eq_of_lt i.isLt)
                have heq2 : (⟨t.val + 1 + d1, by have := j.isLt; omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
                rw [heq1, heq2, hγij]
              · by_cases h3 : t.val + 1 < d2
                · simp only [show ¬(t.val < i.val) by omega, show ¬(t.val + 1 < i.val) by omega, ↓reduceIte, ↓reduceDIte,
                    Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt (by have := j.isLt; omega : t.val + d1 + 1 < L)]
                  exact congrArg (resW _) (congrArg γ (Fin.ext (by dsimp; omega)))
                · have hlast : t.val + 1 = d2 := by omega
                  simp only [show ¬(t.val < i.val) by omega, ↓reduceIte, ↓reduceDIte,
                    show (t.val + 1) % d2 = 0 by rw [hlast, Nat.mod_self]]
                  have hmL : (t.val + d1 + 1) % L = 0 := by rw [show t.val + d1 + 1 = L by omega, Nat.mod_self]
                  by_cases hi0 : 0 < i.val
                  · simp only [hi0, ↓reduceDIte, hmL]
                  · simp only [hi0, ↓reduceDIte, zero_add]
                    have hi_eq : (⟨(t.val + d1 + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = i := Fin.ext (by dsimp; rw [hmL]; omega)
                    have hj_eq : (⟨d1, by have := j.isLt; omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
                    rw [hi_eq, hj_eq, hγij]
        linarith
  -- Invoke `m43_bellman_ford_potential` on `(resAdj, resW)` and set `h* := -φ`!
  obtain ⟨φ, hφ⟩ := m43_bellman_ford_potential resAdj resW hno_neg
  refine ⟨Dstar, fun v => -φ v, hAstar_sub, hAstar_eul, ?_⟩
  apply le_antisymm (hweak Dstar hAstar_sub hAstar_eul (fun v => -φ v))
  have htel : ∑ u : Fin n, ∑ v : Fin n, (if Astar u v = true then ((-φ u) - (-φ v)) else 0) = 0 := by
    have h1 : ∑ u : Fin n, ∑ v : Fin n, (if Astar u v = true then ((-φ u) - (-φ v)) else 0) =
        (∑ u : Fin n, ∑ v : Fin n, if Astar u v = true then (-φ u) else 0) -
        (∑ u : Fin n, ∑ v : Fin n, if Astar u v = true then (-φ v) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [h1]
    have hL : ∑ u : Fin n, ∑ v : Fin n, (if Astar u v = true then (-φ u) else 0) =
        ∑ u : Fin n, ((Finset.univ.filter fun v => Astar u v = true).card : ℤ) * (-φ u) :=
      Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hR : ∑ u : Fin n, ∑ v : Fin n, (if Astar u v = true then (-φ v) else 0) =
        ∑ v : Fin n, ((Finset.univ.filter fun u => Astar u v = true).card : ℤ) * (-φ v) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hL, hR]; simp_rw [hAstar_eul]; exact sub_self _
  have hD_eq : (arcCount Dstar : ℤ) = ∑ u : Fin n, ∑ v : Fin n,
      if Astar u v = true then (1 + (-φ u) - (-φ v)) else 0 := by
    have hsplit : ∑ u : Fin n, ∑ v : Fin n, (if Astar u v = true then (1 + (-φ u) - (-φ v)) else 0) =
        (∑ u : Fin n, ∑ v : Fin n, if Astar u v = true then (1 : ℤ) else 0) +
        (∑ u : Fin n, ∑ v : Fin n, if Astar u v = true then ((-φ u) - (-φ v)) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [hsplit, htel, add_zero, arcCount_eq_sum_ite]; push_cast; rfl
  rw [hD_eq]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  by_cases hR : R.adj u v = true
  · by_cases hA : Astar u v = true
    · rw [ite_eq_left hR, ite_eq_left hA]
      have hadj : resAdj v u = true := decide_eq_true_iff.mpr (Or.inr hA)
      have h1 := hφ v u hadj
      have hW : resW v u = 1 := by
        dsimp only [resW]; rw [ite_eq_right (fun h => hres_excl v u ⟨h, hA⟩), ite_eq_left hA]
      rw [hW] at h1
      rw [max_eq_left (by omega)]
    · have hAf : Astar u v = false := Bool.eq_false_iff.mpr hA
      rw [ite_eq_left hR, ite_eq_right hA]
      have hadj : resAdj u v = true := decide_eq_true_iff.mpr (Or.inl ⟨hR, hAf⟩)
      have h1 := hφ u v hadj
      have hW : resW u v = -1 := by dsimp only [resW]; rw [ite_eq_left ⟨hR, hAf⟩]
      rw [hW] at h1
      rw [max_eq_right (by omega)]
  · have hAn : Astar u v ≠ true := fun h => hR (hAstar_sub u v h)
    simp [hR, hAn]

/-- **2-Line TU Integral Layering Property (`V65` Thm 2.1(3)):**
    Every `QFree(4)` digraph `R` on `K` vertices admits an integer layering `h : Fin K → ℤ`
    with `4 * ∑_{(u, v) ∈ E(R)} max(1 + h u - h v, 0) ≤ K * (K - 1)`. -/
def IntegralLayeringHolds : Prop :=
  ∀ (K : ℕ) (R : OrientedDigraph K), ¬R.hasDirectedCycleLe 4 →
    ∃ h : Fin K → ℤ,
      4 * (∑ u : Fin K, ∑ v : Fin K, if R.adj u v = true then max (1 + h u - h v) 0 else 0) ≤
        ((K * (K - 1) : ℕ) : ℤ)

/-- **Exact Equivalence (`V65` Thm 2.1(3)):**
    `IntegralLayeringHolds ↔ WeightedEulerianCH4`! -/
theorem tu_integral_layering_iff_weightedEulerianCH4 :
    IntegralLayeringHolds ↔ WeightedEulerianCH4 := by
  rw [← unweighted_eulerian_qfree4_four_arcs_le_iff_weightedEulerianCH4]
  constructor
  · intro hIL m E hfree hEul
    obtain ⟨h, hh⟩ := hIL m E hfree
    have hweak := (digraph_max_eulerian_eq_min_integral_layering E).1 E (fun _ _ h => h) hEul h
    have hZ : (4 * (arcCount E : ℤ)) ≤ ((m * (m - 1) : ℕ) : ℤ) := by linarith
    exact_mod_cast hZ
  · intro hU K R hfree
    obtain ⟨Dstar, hstar, hsub, hEul, heq⟩ := (digraph_max_eulerian_eq_min_integral_layering R).2
    have hDfree : ¬Dstar.hasDirectedCycleLe 4 := by
      rintro ⟨L, hL1, hL4, v, hw⟩
      have hlift : ∀ (t : ℕ) (a b : Fin K), Dstar.hasWalk t a b → R.hasWalk t a b := fun t => by
        induction t with
        | zero => intro a b h; exact h
        | succ t ih => intro a b ⟨w, haw, hwb⟩; exact ⟨w, hsub a w haw, ih w b hwb⟩
      exact hfree ⟨L, hL1, hL4, v, hlift L v v hw⟩
    have hbd := hU K Dstar hDfree hEul
    refine ⟨hstar, ?_⟩
    rw [← heq]; exact_mod_cast hbd

/-- Number of directed 3-cycles of `T` containing arc `(u, v)`: `c_3(u, v) = |{z : v → z → u}|`. -/
def tournamentC3Count {n : ℕ} (T : OrientedDigraph n) (u v : Fin n) : ℕ :=
  (Finset.univ.filter fun z : Fin n => T.adj v z = true ∧ T.adj z u = true).card

/-- Cyclic up-Laplacian `(Δ_1^{cyc} w)_{uv}` on an arc `(u, v)` of a tournament `T` (`V65` §3.1). -/
def cyclicCoboundaryLaplacian {n : ℕ} (T : OrientedDigraph n) (w : Fin n → Fin n → ℝ) (u v : Fin n) : ℝ :=
  (tournamentC3Count T u v : ℝ) * w u v +
    ∑ z : Fin n, if T.adj v z = true ∧ T.adj z u = true then w v z + w z u else 0

/-- Cyclic coboundary dual objective `⟨c_3, w⟩ + ∑_{(u,v) ∈ E(T)} max(2 + θ_u - θ_v - (Δ_1^{cyc} w)_{uv}, 0)` (`V65` (3.2)). -/
def cyclicCoboundaryDualVal {n : ℕ} (T : OrientedDigraph n) (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) : ℝ :=
  (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) * w u v else 0) +
  (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then max (2 + θ u - θ v - cyclicCoboundaryLaplacian T w u v) 0 else 0)

/-- **Cyclic Coboundary Weak Duality (`V65` Thm 3.1(1)):**
    For EVERY finite tournament `T`, EVERY `w ≥ 0`, EVERY `θ : Fin n → ℝ`, and EVERY Eulerian
    fractional DTM circulation `x ∈ [0, 1]^{E(T)}` (`x(u,v) + x(v,z) + x(z,u) ≤ 1` on `C_3`),
    `2 * ∑_{(u,v) ∈ E(T)} x u v ≤ cyclicCoboundaryDualVal T w θ`! -/
theorem cyclicCoboundary_weak_duality {n : ℕ} (T : OrientedDigraph n)
    (w : Fin n → Fin n → ℝ) (hw : ∀ u v, 0 ≤ w u v) (θ : Fin n → ℝ)
    (x : Fin n → Fin n → ℝ) (hx01 : ∀ u v, T.adj u v = true → 0 ≤ x u v ∧ x u v ≤ 1)
    (hEul : ∀ v : Fin n, ∑ u : Fin n, (if T.adj v u = true then x v u else 0) =
      ∑ u : Fin n, (if T.adj u v = true then x u v else 0))
    (hc3 : ∀ u v z : Fin n, T.adj u v = true → T.adj v z = true → T.adj z u = true →
      x u v + x v z + x z u ≤ 1) :
    2 * ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then x u v else 0) ≤
      cyclicCoboundaryDualVal T w θ := by
  -- 1. Potential telescoping: `∑_{T(u,v)} (θ u - θ v) * x u v = 0`.
  have htel : ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then (θ u - θ v) * x u v else 0) = 0 := by
    have hsplit : ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then (θ u - θ v) * x u v else 0) =
        (∑ u : Fin n, θ u * ∑ v : Fin n, if T.adj u v = true then x u v else 0) -
        (∑ v : Fin n, θ v * ∑ u : Fin n, if T.adj u v = true then x u v else 0) := by
      have hL : ∑ u : Fin n, θ u * ∑ v : Fin n, (if T.adj u v = true then x u v else 0) =
          ∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then θ u * x u v else 0 :=
        Finset.sum_congr rfl fun u _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      have hR2 : ∑ v : Fin n, θ v * ∑ u : Fin n, (if T.adj u v = true then x u v else 0) =
          ∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then θ v * x u v else 0 := by
        calc ∑ v, θ v * ∑ u, (if T.adj u v = true then x u v else 0)
            = ∑ v, ∑ u, if T.adj u v = true then θ v * x u v else 0 :=
                Finset.sum_congr rfl fun v _ => by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
          _ = ∑ u, ∑ v, if T.adj u v = true then θ v * x u v else 0 := Finset.sum_comm
      rw [hL, hR2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [hsplit]; simp_rw [hEul]; exact sub_self _
  -- 2. Symmetry + 3-cycle upper bound: `∑_{T(u,v)} (Δ_1^{cyc} w)_{uv} * x_{uv} ≤ ∑_{T(u,v)} c_3(u,v) * w_{uv}`!
  have hlap_le : ∑ u : Fin n, ∑ v : Fin n,
      (if T.adj u v = true then cyclicCoboundaryLaplacian T w u v * x u v else 0) ≤
      ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then (tournamentC3Count T u v : ℝ) * w u v else 0) := by
    have hLHS : ∑ u : Fin n, ∑ v : Fin n,
        (if T.adj u v = true then cyclicCoboundaryLaplacian T w u v * x u v else 0) =
        ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w u v * (x u v + x v z + x z u) else 0 := by
      have hexp : ∀ u v : Fin n,
          (if T.adj u v = true then cyclicCoboundaryLaplacian T w u v * x u v else 0) =
          (∑ z : Fin n, if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w u v * x u v else 0) +
          (∑ z : Fin n, if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w v z * x u v else 0) +
          (∑ z : Fin n, if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w z u * x u v else 0) := fun u v => by
        by_cases huv : T.adj u v = true
        · simp only [huv, true_and, ↓reduceIte, cyclicCoboundaryLaplacian, add_mul, Finset.sum_mul]
          have hc3_sum : (tournamentC3Count T u v : ℝ) * w u v * x u v =
              ∑ z : Fin n, if T.adj v z = true ∧ T.adj z u = true then w u v * x u v else 0 := by
            simp only [tournamentC3Count, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
          rw [hc3_sum, add_assoc]; congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
        · simp [huv]
      simp_rw [hexp, Finset.sum_add_distrib]
      have hcyc1 : (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
            if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w v z * x u v else 0) =
          ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
            if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w u v * x z u else 0 := by
        -- Cyclic shift `(u, v, z) ↦ (z, u, v)`!
        calc ∑ u, ∑ v, ∑ z, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w v z * x u v else 0)
            = ∑ v, ∑ u, ∑ z, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w v z * x u v else 0) := Finset.sum_comm
          _ = ∑ v, ∑ z, ∑ u, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w v z * x u v else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by
                split_ifs <;> tauto
      have hcyc2 : (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
            if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w z u * x u v else 0) =
          ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
            if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w u v * x v z else 0 := by
        -- Cyclic shift `(u, v, z) ↦ (v, z, u)`!
        calc ∑ u, ∑ v, ∑ z, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w z u * x u v else 0)
            = ∑ u, ∑ z, ∑ v, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w z u * x u v else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ z, ∑ u, ∑ v, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w z u * x u v else 0) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
                split_ifs <;> tauto
      rw [hcyc1, hcyc2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    have hRHS : ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then (tournamentC3Count T u v : ℝ) * w u v else 0) =
        ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w u v else 0 := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : T.adj u v = true
      · simp only [huv, true_and, ↓reduceIte, tournamentC3Count, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
          Nat.cast_one, Nat.cast_zero, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      · simp [huv]
    rw [hLHS, hRHS]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun z _ => ?_
    split_ifs with h
    · exact mul_le_of_le_one_right (hw u v) (hc3 u v z h.1 h.2.1 h.2.2)
    · exact le_rfl
  -- 3. Combine: `2 ∑ x = ∑ (2 + θ_u - θ_v - Δw) x + ∑ (Δw) x ≤ ∑ max(2 + θ_u - θ_v - Δw, 0) + ⟨c_3, w⟩`!
  have hstep : 2 * ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then x u v else 0) =
      (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (2 + θ u - θ v - cyclicCoboundaryLaplacian T w u v) * x u v else 0) +
      (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then cyclicCoboundaryLaplacian T w u v * x u v else 0) := by
    have h2 : 2 * ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then x u v else 0) =
        (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then 2 * x u v else 0) +
        (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (θ u - θ v) * x u v else 0) := by
      rw [htel, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  have hslack_le : ∑ u : Fin n, ∑ v : Fin n,
      (if T.adj u v = true then (2 + θ u - θ v - cyclicCoboundaryLaplacian T w u v) * x u v else 0) ≤
      ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then max (2 + θ u - θ v - cyclicCoboundaryLaplacian T w u v) 0 else 0) := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    split_ifs with huv
    · have h01 := hx01 u v huv
      calc (2 + θ u - θ v - cyclicCoboundaryLaplacian T w u v) * x u v
          ≤ max (2 + θ u - θ v - cyclicCoboundaryLaplacian T w u v) 0 * x u v :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) h01.1
        _ ≤ max (2 + θ u - θ v - cyclicCoboundaryLaplacian T w u v) 0 * 1 :=
              mul_le_mul_of_nonneg_left h01.2 (le_max_right _ _)
        _ = _ := mul_one _
    · exact le_rfl
  unfold cyclicCoboundaryDualVal; linarith

/-- **Cyclic Coboundary Collapse Conjecture (`Cob-FHT`, `V65` Conj 3.1):**
    Every finite tournament `T` on `n` vertices admits `w ≥ 0` and `θ : Fin n → ℝ`
    with `cyclicCoboundaryDualVal T w θ ≤ n * (n - 1) / 2 = C(n, 2)`. -/
def CyclicCoboundaryHolds : Prop :=
  ∀ (n : ℕ) (T : OrientedDigraph n), IsTournament T →
    ∃ (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ),
      (∀ u v, 0 ≤ w u v) ∧ cyclicCoboundaryDualVal T w θ ≤ ((n * (n - 1) : ℕ) : ℝ) / 2

/-- **Bridge (`V65` Thm 3.1):** `CyclicCoboundaryHolds` (`Cob-FHT`) unconditionally implies
    full all-`n` `WeightedEulerianCH4`! -/
theorem cyclicCoboundary_implies_weightedEulerianCH4
    (hCob : CyclicCoboundaryHolds) : WeightedEulerianCH4 := by
  rw [← unweighted_eulerian_qfree4_four_arcs_le_iff_weightedEulerianCH4]
  intro n D hfree hEul
  obtain ⟨T, hM⟩ := qfree4_exists_host_tournament D hfree
  obtain ⟨w, θ, hw, hbd⟩ := hCob n T hM.1
  let x : Fin n → Fin n → ℝ := fun u v => if D.adj u v = true then 1 else 0
  have hx01 : ∀ u v, T.adj u v = true → 0 ≤ x u v ∧ x u v ≤ 1 := fun u v _ => by
    dsimp only [x]; split_ifs <;> norm_num
  have hxEul : ∀ v : Fin n, ∑ u : Fin n, (if T.adj v u = true then x v u else 0) =
      ∑ u : Fin n, (if T.adj u v = true then x u v else 0) := fun v => by
    have hL : ∑ u : Fin n, (if T.adj v u = true then x v u else 0) = (D.outDeg v : ℝ) := by
      simp only [OrientedDigraph.outDeg, OrientedDigraph.outNbrs, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => by
        dsimp only [x]; by_cases h : D.adj v u = true; simp [h, hM.2.1 v u h]; simp [h]
    have hR : ∑ u : Fin n, (if T.adj u v = true then x u v else 0) = (D.inDeg v : ℝ) := by
      simp only [OrientedDigraph.inDeg, OrientedDigraph.inNbrs, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => by
        dsimp only [x]; by_cases h : D.adj u v = true; simp [h, hM.2.1 u v h]; simp [h]
    have hE : (D.outDeg v : ℝ) = (D.inDeg v : ℝ) := by exact_mod_cast hEul v
    rw [hL, hR, hE]
  have hxc3 : ∀ u v z : Fin n, T.adj u v = true → T.adj v z = true → T.adj z u = true →
      x u v + x v z + x z u ≤ 1 := by
    intro u v z huv hvw hwu; dsimp only [x]
    by_cases h1 : D.adj u v = true <;> by_cases h2 : D.adj v z = true <;> by_cases h3 : D.adj z u = true
    · exact absurd ⟨h1, h2⟩ (hM.2.2 u v z huv hvw hwu)
    · exact absurd ⟨h1, h2⟩ (hM.2.2 u v z huv hvw hwu)
    · exact absurd ⟨h3, h1⟩ (hM.2.2 z u v hwu huv hvw)
    · simp [h1, h2, h3]
    · exact absurd ⟨h2, h3⟩ (hM.2.2 v z u hvw hwu huv)
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
  have hwd := cyclicCoboundary_weak_duality T w hw θ x hx01 hxEul hxc3
  have hsum_eq : ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then x u v else 0) = (arcCount D : ℝ) := by
    rw [arcCount_eq_sum_ite]; push_cast
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      dsimp only [x]; by_cases h : D.adj u v = true; simp [h, hM.2.1 u v h]; simp [h]
  rw [hsum_eq] at hwd
  have hR : (4 * arcCount D : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by linarith
  exact_mod_cast hR

/-- **Exact 3-Cycle Degree-Sum Conservation Law (`V65` Thm 3.2(1),(3)):**
    For EVERY finite tournament `T` on `n` vertices and EVERY directed 3-cycle `x → y → z → x`:
    `c_3(x, y) + c_3(y, z) + c_3(z, x) + |I(x) ∩ I(y) ∩ I(z)| + |O(x) ∩ O(y) ∩ O(z)| = n`!
    In particular, `(c_3(x, y) + c_3(y, z) + c_3(z, x)) ≤ n`, so `c_3 / n ∈ P(T)`! -/
theorem tournament_three_cycle_degree_sum_identity {n : ℕ} (T : OrientedDigraph n) (hT : IsTournament T)
    (x y z : Fin n) (hxy : T.adj x y = true) (hyz : T.adj y z = true) (hzx : T.adj z x = true) :
    let aC := (Finset.univ.filter fun w : Fin n => T.adj w x = true ∧ T.adj w y = true ∧ T.adj w z = true).card
    let bC := (Finset.univ.filter fun w : Fin n => T.adj x w = true ∧ T.adj y w = true ∧ T.adj z w = true).card
    tournamentC3Count T x y + tournamentC3Count T y z + tournamentC3Count T z x + aC + bC = n := by
  intro aC bC
  have hne_xy : x ≠ y := fun h => by subst h; rw [T.irrefl] at hxy; cases hxy
  have hne_yz : y ≠ z := fun h => by subst h; rw [T.irrefl] at hyz; cases hyz
  have hne_zx : z ≠ x := fun h => by subst h; rw [T.irrefl] at hzx; cases hzx
  have hsum : ∑ w : Fin n,
      ((if T.adj y w = true ∧ T.adj w x = true then 1 else 0) +
       (if T.adj z w = true ∧ T.adj w y = true then 1 else 0) +
       (if T.adj x w = true ∧ T.adj w z = true then 1 else 0) +
       (if T.adj w x = true ∧ T.adj w y = true ∧ T.adj w z = true then 1 else 0) +
       (if T.adj x w = true ∧ T.adj y w = true ∧ T.adj z w = true then 1 else 0)) = n := by
    have h1 : ∀ w : Fin n,
        (if T.adj y w = true ∧ T.adj w x = true then 1 else 0) +
        (if T.adj z w = true ∧ T.adj w y = true then 1 else 0) +
        (if T.adj x w = true ∧ T.adj w z = true then 1 else 0) +
        (if T.adj w x = true ∧ T.adj w y = true ∧ T.adj w z = true then 1 else 0) +
        (if T.adj x w = true ∧ T.adj y w = true ∧ T.adj z w = true then 1 else 0) = 1 := fun w => by
      by_cases hwx : w = x
      · subst hwx; simp [T.irrefl, hxy, hzx, T.antisymm _ _ hxy, T.antisymm _ _ hzx]
      · by_cases hwy : w = y
        · subst hwy; simp [T.irrefl, hxy, hyz, T.antisymm _ _ hxy, T.antisymm _ _ hyz]
        · by_cases hwz : w = z
          · subst hwz; simp [T.irrefl, hyz, hzx, T.antisymm _ _ hyz, T.antisymm _ _ hzx]
          · rcases hT x w (Ne.symm hwx) with h1 | h1 <;>
            rcases hT y w (Ne.symm hwy) with h2 | h2 <;>
            rcases hT z w (Ne.symm hwz) with h3 | h3 <;>
            simp [h1, h2, h3, T.antisymm _ _ h1, T.antisymm _ _ h2, T.antisymm _ _ h3]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  simpa only [tournamentC3Count, aC, bC, Finset.card_filter, Finset.sum_add_distrib] using hsum

/-! ==========================================================================
    Part 4 — Universal 1-Factor Coboundary Theorem, Multiscale Zero-Potential
             & Rank-1 Tensor Composition, & Scale-Invariant Quicksort 2-Cochain
    ========================================================================== -/

/-- **Universal 1-Factor Coboundary Theorem (`V65` Thm 4.1):**
    For EVERY finite tournament `T` on `n` vertices and EVERY directed 1-factor `σ : Perm (Fin n)`
    with `∀ u, T.adj u (σ u) = true` (present in every strongly connected tournament!),
    setting `w_σ(u, v) := 1_{v = σ u}` and `θ ≡ 0` yields:
    `cyclicCoboundaryDualVal T w_σ 0 ≤ n * (n - 1) - ∑ u, c_3(u, σ u)`! -/
theorem oneFactor_coboundary_bound {n : ℕ} (T : OrientedDigraph n) (hT : IsTournament T)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ u : Fin n, T.adj u (σ u) = true) :
    let wσ : Fin n → Fin n → ℝ := fun u v => if v = σ u then 1 else 0
    cyclicCoboundaryDualVal T wσ (fun _ => 0) ≤
      ((n * (n - 1) : ℕ) : ℝ) - ∑ u : Fin n, (tournamentC3Count T u (σ u) : ℝ) := by
  intro wσ
  -- 1. Cycle cost: `⟨c_3, w_σ⟩ = ∑ u, c_3(u, σ u)`.
  have hcost : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) * wσ u v else 0) =
      ∑ u : Fin n, (tournamentC3Count T u (σ u) : ℝ) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (σ u)]
    · simp [wσ, hσ u]
    · intro v _ hne; simp [wσ, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- 2. Pointwise arc coverage lower bound: `max(2 - (Δ_1 w_σ)_{xy}, 0) ≤ 1_{x → σ y} + 1_{σ⁻¹ x → y}`!
  have hpt : ∀ x y : Fin n, T.adj x y = true →
      max (2 + (0 : ℝ) - 0 - cyclicCoboundaryLaplacian T wσ x y) 0 ≤
      (if T.adj x (σ y) = true then (1 : ℝ) else 0) + (if T.adj (σ.symm x) y = true then (1 : ℝ) else 0) := by
    intro x y hxy
    have hcov : (if T.adj (σ y) x = true then (1 : ℝ) else 0) + (if T.adj y (σ.symm x) = true then (1 : ℝ) else 0) ≤
        cyclicCoboundaryLaplacian T wσ x y := by
      unfold cyclicCoboundaryLaplacian
      have hdiag : 0 ≤ (tournamentC3Count T x y : ℝ) * wσ x y := by
        dsimp only [wσ]; split_ifs <;> positivity
      have hsum_ge : (if T.adj (σ y) x = true then (1 : ℝ) else 0) + (if T.adj y (σ.symm x) = true then (1 : ℝ) else 0) ≤
          ∑ z : Fin n, if T.adj y z = true ∧ T.adj z x = true then wσ y z + wσ z x else 0 := by
        have hsplit : (∑ z : Fin n, if T.adj y z = true ∧ T.adj z x = true then wσ y z + wσ z x else 0) =
            (∑ z : Fin n, if T.adj y z = true ∧ T.adj z x = true then wσ y z else 0) +
            (∑ z : Fin n, if T.adj y z = true ∧ T.adj z x = true then wσ z x else 0) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
        rw [hsplit]
        have h1 : (∑ z : Fin n, if T.adj y z = true ∧ T.adj z x = true then wσ y z else 0) =
            if T.adj (σ y) x = true then 1 else 0 := by
          rw [Finset.sum_eq_single (σ y)]
          · simp [wσ, hσ y]
          · intro z _ hne; simp [wσ, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : (∑ z : Fin n, if T.adj y z = true ∧ T.adj z x = true then wσ z x else 0) =
            if T.adj y (σ.symm x) = true then 1 else 0 := by
          rw [Finset.sum_eq_single (σ.symm x)]
          · have hax : T.adj (σ.symm x) x = true := by simpa using hσ (σ.symm x)
            simp [wσ, hax]
          · intro z _ hne
            have hne' : x ≠ σ z := fun h => hne (by rw [h, σ.symm_apply_apply])
            simp [wσ, hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, h2]
      linarith
    have hne1 : x ≠ σ y := fun h => by
      have hyx : T.adj y x = true := h ▸ hσ y
      rw [T.antisymm x y hxy] at hyx; cases hyx
    have hne2 : σ.symm x ≠ y := fun h => by
      have hyx : T.adj y x = true := h ▸ (by simpa using hσ (σ.symm x))
      rw [T.antisymm x y hxy] at hyx; cases hyx
    have hcomp1 : (if T.adj (σ y) x = true then (1 : ℝ) else 0) + (if T.adj x (σ y) = true then (1 : ℝ) else 0) = 1 := by
      rcases hT x (σ y) hne1 with h | h <;> simp [h, T.antisymm _ _ h]
    have hcomp2 : (if T.adj y (σ.symm x) = true then (1 : ℝ) else 0) + (if T.adj (σ.symm x) y = true then (1 : ℝ) else 0) = 1 := by
      rcases hT (σ.symm x) y hne2 with h | h <;> simp [h, T.antisymm _ _ h]
    apply max_le
    · linarith
    · positivity
  -- 3. Exact summation of misses: `∑_{x → y} 1_{x → σ y} = ∑ y (d⁻(y) - c_3(y, σ y))`,
  --    and `∑_{x → y} 1_{σ⁻¹ x → y} = ∑ z (d⁺(σ z) - c_3(z, σ z))`!
  have hmiss1 : (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then (if T.adj x (σ y) = true then (1 : ℝ) else 0) else 0) =
      (∑ y : Fin n, (T.inDeg y : ℝ)) - ∑ y : Fin n, (tournamentC3Count T y (σ y) : ℝ) := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hpart : (T.inDeg y : ℝ) =
        (∑ x : Fin n, if T.adj x y = true ∧ T.adj x (σ y) = true then (1 : ℝ) else 0) +
        (∑ x : Fin n, if T.adj x y = true ∧ T.adj (σ y) x = true then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      simp only [OrientedDigraph.inDeg, OrientedDigraph.inNbrs, Finset.card_filter, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxy : T.adj x y = true
      · have hne : x ≠ σ y := fun h => by
          have hyx : T.adj y x = true := h ▸ hσ y
          rw [T.antisymm x y hxy] at hyx; cases hyx
        rcases hT x (σ y) hne with h | h <;> simp [hxy, h, T.antisymm _ _ h]
      · simp [hxy]
    have hc3_y : (tournamentC3Count T y (σ y) : ℝ) =
        ∑ x : Fin n, if T.adj x y = true ∧ T.adj (σ y) x = true then (1 : ℝ) else 0 := by
      simp only [tournamentC3Count, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> tauto
    have hlhs : (∑ x : Fin n, if T.adj x y = true then (if T.adj x (σ y) = true then (1 : ℝ) else 0) else 0) =
        ∑ x : Fin n, if T.adj x y = true ∧ T.adj x (σ y) = true then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun x _ => by split_ifs <;> tauto
    linarith
  have hmiss2 : (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then (if T.adj (σ.symm x) y = true then (1 : ℝ) else 0) else 0) =
      (∑ z : Fin n, (T.outDeg (σ z) : ℝ)) - ∑ z : Fin n, (tournamentC3Count T z (σ z) : ℝ) := by
    rw [← Equiv.sum_comp σ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [σ.symm_apply_apply]
    have hpart : (T.outDeg (σ z) : ℝ) =
        (∑ y : Fin n, if T.adj (σ z) y = true ∧ T.adj z y = true then (1 : ℝ) else 0) +
        (∑ y : Fin n, if T.adj (σ z) y = true ∧ T.adj y z = true then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      simp only [OrientedDigraph.outDeg, OrientedDigraph.outNbrs, Finset.card_filter, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hzy : T.adj (σ z) y = true
      · have hne : z ≠ y := fun h => by
          subst h; have h1 := hσ z; rw [T.antisymm _ _ h1] at hzy; cases hzy
        rcases hT z y hne with h | h <;> simp [hzy, h, T.antisymm _ _ h]
      · simp [hzy]
    have hc3_z : (tournamentC3Count T z (σ z) : ℝ) =
        ∑ y : Fin n, if T.adj (σ z) y = true ∧ T.adj y z = true then (1 : ℝ) else 0 := by
      simp only [tournamentC3Count, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hlhs : (∑ y : Fin n, if T.adj (σ z) y = true then (if T.adj z y = true then (1 : ℝ) else 0) else 0) =
        ∑ y : Fin n, if T.adj (σ z) y = true ∧ T.adj z y = true then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun y _ => by split_ifs <;> tauto
    linarith
  -- 4. Exact tournament degree sum: `∑ y, d⁻(y) + ∑ z, d⁺(σ z) = 2 * C(n, 2) = n * (n - 1)`!
  have hdeg_sum : (∑ y : Fin n, (T.inDeg y : ℝ)) + (∑ z : Fin n, (T.outDeg (σ z) : ℝ)) =
      ((n * (n - 1) : ℕ) : ℝ) := by
    rw [Equiv.sum_comp σ (fun v : Fin n => (T.outDeg v : ℝ)), ← Finset.sum_add_distrib]
    have hper : ∀ v : Fin n, (T.inDeg v : ℝ) + (T.outDeg v : ℝ) = ((n - 1 : ℕ) : ℝ) := fun v => by
      have hnat : T.inDeg v + T.outDeg v = n - 1 := by
        have hdj : Disjoint (T.inNbrs v) (T.outNbrs v) := Finset.disjoint_left.mpr fun u h1 h2 => by
          have := T.antisymm u v (Finset.mem_filter.mp h1).2; rw [(Finset.mem_filter.mp h2).2] at this; cases this
        change (T.inNbrs v).card + (T.outNbrs v).card = n - 1
        rw [← Finset.card_union_of_disjoint hdj]
        have hu : T.inNbrs v ∪ T.outNbrs v = Finset.univ.erase v := by
          ext u; simp only [Finset.mem_union, OrientedDigraph.inNbrs, OrientedDigraph.outNbrs,
            Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          constructor
          · rintro (h | h) <;> refine ⟨fun heq => (by subst heq; rw [T.irrefl] at h; cases h), trivial⟩
          · rintro ⟨hne, _⟩; exact hT u v hne
        rw [hu, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
      exact_mod_cast hnat
    simp_rw [hper, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hslack_le : (∑ x : Fin n, ∑ y : Fin n,
        if T.adj x y = true then max (2 + (0 : ℝ) - 0 - cyclicCoboundaryLaplacian T wσ x y) 0 else 0) ≤
      ((n * (n - 1) : ℕ) : ℝ) - 2 * ∑ u : Fin n, (tournamentC3Count T u (σ u) : ℝ) := by
    calc _ ≤ ∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then
            ((if T.adj x (σ y) = true then (1 : ℝ) else 0) + (if T.adj (σ.symm x) y = true then (1 : ℝ) else 0)) else 0 :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
            by_cases hxy : T.adj x y = true
            · rw [ite_eq_left hxy, ite_eq_left hxy]; exact hpt x y hxy
            · rw [ite_eq_right hxy, ite_eq_right hxy]
      _ = (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then (if T.adj x (σ y) = true then (1 : ℝ) else 0) else 0) +
          (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then (if T.adj (σ.symm x) y = true then (1 : ℝ) else 0) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      _ = _ := by rw [hmiss1, hmiss2]; linarith
  unfold cyclicCoboundaryDualVal; linarith

@[local simp] private lemma finProdFinEquiv_divNat {m r : ℕ} (a : Fin m) (u : Fin r) :
    (finProdFinEquiv (a, u)).divNat = a :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, u))

@[local simp] private lemma finProdFinEquiv_modNat {m r : ℕ} (a : Fin m) (u : Fin r) :
    (finProdFinEquiv (a, u)).modNat = u :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a, u))

/-- Equal-size modular substitution `T_0[T_1, ..., T_m]` on `Fin (m * r)` via `finProdFinEquiv` (`V65` §5–§6). -/
def lexSubEqual {m r : ℕ} (T0 : OrientedDigraph m) (Ts : Fin m → OrientedDigraph r) :
    OrientedDigraph (m * r) where
  adj := fun x y =>
    let p := finProdFinEquiv.symm x
    let q := finProdFinEquiv.symm y
    if p.1 = q.1 then (Ts p.1).adj p.2 q.2 else T0.adj p.1 q.1
  irrefl := fun x => by simp [(Ts _).irrefl]
  antisymm := fun x y h => by
    dsimp only at h ⊢
    by_cases h1 : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1
    · rw [ite_eq_left h1] at h
      rw [ite_eq_left h1.symm, ← h1]
      exact (Ts _).antisymm _ _ h
    · rw [ite_eq_right h1] at h
      rw [ite_eq_right (Ne.symm h1)]
      exact T0.antisymm _ _ h

/-- Helper: `lexSubEqual` of tournaments is a tournament. -/
theorem lexSubEqual_isTournament {m r : ℕ} (T0 : OrientedDigraph m) (Ts : Fin m → OrientedDigraph r)
    (h0 : IsTournament T0) (hs : ∀ a, IsTournament (Ts a)) :
    IsTournament (lexSubEqual T0 Ts) := by
  intro x y hxy
  dsimp only [lexSubEqual]
  by_cases h1 : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1
  · rw [ite_eq_left h1, ite_eq_left h1.symm, ← h1]
    have hne : (finProdFinEquiv.symm x).2 ≠ (finProdFinEquiv.symm y).2 := fun h2 =>
      hxy (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
    exact hs (finProdFinEquiv.symm x).1 _ _ hne
  · rw [ite_eq_right h1, ite_eq_right (Ne.symm h1)]
    exact h0 _ _ h1

/-- Exact `c_3` formula on an ACTUAL arc `(a, u) → (b, v)` of `lexSubEqual`! -/
private lemma lexSubEqual_c3_of_adj {m r : ℕ} (T0 : OrientedDigraph m) (Ts : Fin m → OrientedDigraph r)
    (a b : Fin m) (u v : Fin r) (hadj : (lexSubEqual T0 Ts).adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true) :
    tournamentC3Count (lexSubEqual T0 Ts) (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) =
    if a = b then tournamentC3Count (Ts a) u v else r * tournamentC3Count T0 a b := by
  unfold tournamentC3Count
  rw [Finset.card_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, Finset.card_filter]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun z _ => by simp [lexSubEqual]
    · intro c _ hne; refine Finset.sum_eq_zero fun z _ => ?_
      simp only [lexSubEqual, Equiv.symm_apply_apply, hne, Ne.symm hne, ↓reduceIte, ite_eq_right_iff]
      rintro ⟨h1, h2⟩; rw [T0.antisymm a c h1] at h2; cases h2
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hT0ab : T0.adj a b = true := by simpa [lexSubEqual, hab] using hadj
    have hT0ba : T0.adj b a = false := T0.antisymm a b hT0ab
    simp only [hab, ↓reduceIte, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hca : c = a
    · subst hca; simp [lexSubEqual, Ne.symm hab, hT0ba, T0.irrefl]
    · by_cases hcb : c = b
      · subst hcb; simp [lexSubEqual, Ne.symm hab, hT0ba, T0.irrefl]
      · simp [lexSubEqual, hca, Ne.symm hcb, Finset.sum_const, smul_eq_mul]

/-- **Zero-Potential Multiscale Coboundary Composition (`V65` Thm 5.1):**
    On ANY equal-size modular substitution `T = T_0[T_1, ..., T_m]` (`r ≥ 1`), combining any outer
    coboundary dual `(ω₀, θ₀)` (scaled by `1/r` on cross-block arcs) with arbitrary zero-potential
    inner duals `(ω_a, 0)` achieves EXACT additivity:
    `cyclicCoboundaryDualVal T ω_comb θ_comb = r² * cyclicCoboundaryDualVal T₀ ω₀ θ₀ + ∑_a cyclicCoboundaryDualVal (T_a) (ω_a) 0`! -/
theorem zeroPotential_multiscale_coboundary_composition {m r : ℕ} (hr : 0 < r)
    (T0 : OrientedDigraph m) (Ts : Fin m → OrientedDigraph r)
    (ω0 : Fin m → Fin m → ℝ) (θ0 : Fin m → ℝ)
    (ωs : Fin m → Fin r → Fin r → ℝ) :
    let T := lexSubEqual T0 Ts
    let ωc : Fin (m * r) → Fin (m * r) → ℝ := fun x y =>
      let p := finProdFinEquiv.symm x
      let q := finProdFinEquiv.symm y
      if p.1 = q.1 then ωs p.1 p.2 q.2 else ω0 p.1 q.1 / (r : ℝ)
    let θc : Fin (m * r) → ℝ := fun x => θ0 (finProdFinEquiv.symm x).1
    cyclicCoboundaryDualVal T ωc θc =
      (r : ℝ) ^ 2 * cyclicCoboundaryDualVal T0 ω0 θ0 +
      ∑ a : Fin m, cyclicCoboundaryDualVal (Ts a) (ωs a) (fun _ => 0) := by
  intro T ωc θc
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hr)
  -- Helper: Laplacian on internal arcs = inner Laplacian; on cross-block arcs = outer Laplacian!
  have hlap_in : ∀ (a : Fin m) (u v : Fin r), (Ts a).adj u v = true →
      cyclicCoboundaryLaplacian T ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) =
      cyclicCoboundaryLaplacian (Ts a) (ωs a) u v := by
    intro a u v huv
    have hadj : T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = true := by simpa [T, lexSubEqual] using huv
    unfold cyclicCoboundaryLaplacian
    rw [lexSubEqual_c3_of_adj T0 Ts a a u v hadj, ite_eq_left rfl]
    simp only [ωc, Equiv.symm_apply_apply, ↓reduceIte]
    congr 1
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun z _ => by simp [T, lexSubEqual]
    · intro c _ hne; refine Finset.sum_eq_zero fun z _ => ?_
      simp only [T, lexSubEqual, Equiv.symm_apply_apply, hne, Ne.symm hne, ↓reduceIte, ite_eq_right_iff]
      rintro ⟨h1, h2⟩; rw [T0.antisymm a c h1] at h2; cases h2
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlap_out : ∀ (a b : Fin m) (u v : Fin r), T0.adj a b = true →
      cyclicCoboundaryLaplacian T ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) =
      cyclicCoboundaryLaplacian T0 ω0 a b := by
    intro a b u v hab
    have hne : a ≠ b := fun h => by subst h; rw [T0.irrefl] at hab; cases hab
    have hba : T0.adj b a = false := T0.antisymm a b hab
    have hadj : T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true := by simpa [T, lexSubEqual, hne] using hab
    unfold cyclicCoboundaryLaplacian
    rw [lexSubEqual_c3_of_adj T0 Ts a b u v hadj, ite_eq_right hne]
    simp only [ωc, Equiv.symm_apply_apply, hne, ↓reduceIte, Nat.cast_mul]
    have hdiag : (r : ℝ) * (tournamentC3Count T0 a b : ℝ) * (ω0 a b / (r : ℝ)) =
        (tournamentC3Count T0 a b : ℝ) * ω0 a b := by field_simp [hrR]
    rw [hdiag]; congr 1
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hca : c = a
    · subst hca; simp [T, lexSubEqual, Ne.symm hne, hba, T0.irrefl]
    · by_cases hcb : c = b
      · subst hcb; simp [T, lexSubEqual, Ne.symm hne, hba, T0.irrefl]
      · simp only [T, lexSubEqual, Equiv.symm_apply_apply, hca, Ne.symm hcb, ↓reduceIte]
        by_cases hc : T0.adj b c = true ∧ T0.adj c a = true
        · simp only [hc, and_self, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hrR]
        · simp [hc]
  -- Split both sums of `cyclicCoboundaryDualVal T ωc θc` into `a = b` (internal) and `a ≠ b` (cross-block)!
  have hsplit_sum : ∀ f : Fin (m * r) → Fin (m * r) → ℝ,
      (∑ x : Fin (m * r), ∑ y : Fin (m * r), f x y) =
      (∑ a : Fin m, ∑ u : Fin r, ∑ v : Fin r, f (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v))) +
      (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then ∑ u : Fin r, ∑ v : Fin r, f (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) else 0) := by
    intro f
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have h1 : ∀ a : Fin m, ∑ u : Fin r, ∑ y : Fin (m * r), f (finProdFinEquiv (a, u)) y =
        ∑ b : Fin m, ∑ u : Fin r, ∑ v : Fin r, f (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) := fun a => by
      have : ∀ u : Fin r, ∑ y : Fin (m * r), f (finProdFinEquiv (a, u)) y =
          ∑ b : Fin m, ∑ v : Fin r, f (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) := fun u => by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp_rw [this]; exact Finset.sum_comm
    simp_rw [h1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hdiag : (∑ b : Fin m, if a = b then ∑ u : Fin r, ∑ v : Fin r, f (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) else 0) =
        ∑ u : Fin r, ∑ v : Fin r, f (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) := by
      rw [Finset.sum_ite_eq]; simp
    rw [← hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by
      by_cases h : a = b
      · subst h; simp
      · simp [h]
  unfold cyclicCoboundaryDualVal
  rw [hsplit_sum, hsplit_sum]
  have hcost_in : (∑ a : Fin m, ∑ u : Fin r, ∑ v : Fin r,
        if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = true then
          (tournamentC3Count T (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) : ℝ) *
            ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) else 0) =
      ∑ a : Fin m, ∑ u : Fin r, ∑ v : Fin r,
        if (Ts a).adj u v = true then (tournamentC3Count (Ts a) u v : ℝ) * ωs a u v else 0 := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : (Ts a).adj u v = true
    · have hadj : T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = true := by simpa [T, lexSubEqual] using huv
      rw [ite_eq_left hadj, ite_eq_left huv, lexSubEqual_c3_of_adj T0 Ts a a u v hadj, ite_eq_left rfl]
      simp [ωc]
    · have hadj : ¬T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = true := by simpa [T, lexSubEqual] using huv
      rw [ite_eq_right hadj, ite_eq_right huv]
  have hcost_out : (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then ∑ u : Fin r, ∑ v : Fin r,
        if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true then
          (tournamentC3Count T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) : ℝ) *
            ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) else 0 else 0) =
      (r : ℝ) ^ 2 * ∑ a : Fin m, ∑ b : Fin m,
        if T0.adj a b = true then (tournamentC3Count T0 a b : ℝ) * ω0 a b else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : T0.adj a b = true
    · have hne : a ≠ b := fun h => by subst h; rw [T0.irrefl] at hab; cases hab
      rw [ite_eq_left hne, ite_eq_left hab]
      have hterm : ∀ u v : Fin r,
          (if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true then
            (tournamentC3Count T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) : ℝ) *
              ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) else 0) =
          (tournamentC3Count T0 a b : ℝ) * ω0 a b := fun u v => by
        have hadj : T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true := by simpa [T, lexSubEqual, hne] using hab
        rw [ite_eq_left hadj, lexSubEqual_c3_of_adj T0 Ts a b u v hadj, ite_eq_right hne]
        simp only [ωc, Equiv.symm_apply_apply, hne, ↓reduceIte, Nat.cast_mul]
        field_simp [hrR]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    · rw [ite_eq_right hab, mul_zero]
      by_cases hne : a ≠ b
      · rw [ite_eq_left hne]; refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        have hadj : ¬T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true := by simpa [T, lexSubEqual, hne] using hab
        rw [ite_eq_right hadj]
      · rw [ite_eq_right hne]
  have hslack_in : (∑ a : Fin m, ∑ u : Fin r, ∑ v : Fin r,
        if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = true then
          max (2 + θc (finProdFinEquiv (a, u)) - θc (finProdFinEquiv (a, v)) -
            cyclicCoboundaryLaplacian T ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v))) 0 else 0) =
      ∑ a : Fin m, ∑ u : Fin r, ∑ v : Fin r,
        if (Ts a).adj u v = true then max (2 + (0 : ℝ) - 0 - cyclicCoboundaryLaplacian (Ts a) (ωs a) u v) 0 else 0 := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : (Ts a).adj u v = true
    · have hadj : T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = true := by simpa [T, lexSubEqual] using huv
      rw [ite_eq_left hadj, ite_eq_left huv, hlap_in a u v huv]
      simp only [θc, Equiv.symm_apply_apply]; ring_nf
    · have hadj : ¬T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = true := by simpa [T, lexSubEqual] using huv
      rw [ite_eq_right hadj, ite_eq_right huv]
  have hslack_out : (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then ∑ u : Fin r, ∑ v : Fin r,
        if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true then
          max (2 + θc (finProdFinEquiv (a, u)) - θc (finProdFinEquiv (b, v)) -
            cyclicCoboundaryLaplacian T ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v))) 0 else 0 else 0) =
      (r : ℝ) ^ 2 * ∑ a : Fin m, ∑ b : Fin m,
        if T0.adj a b = true then max (2 + θ0 a - θ0 b - cyclicCoboundaryLaplacian T0 ω0 a b) 0 else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : T0.adj a b = true
    · have hne : a ≠ b := fun h => by subst h; rw [T0.irrefl] at hab; cases hab
      rw [ite_eq_left hne, ite_eq_left hab]
      have hterm : ∀ u v : Fin r,
          (if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true then
            max (2 + θc (finProdFinEquiv (a, u)) - θc (finProdFinEquiv (b, v)) -
              cyclicCoboundaryLaplacian T ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v))) 0 else 0) =
          max (2 + θ0 a - θ0 b - cyclicCoboundaryLaplacian T0 ω0 a b) 0 := fun u v => by
        have hadj : T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true := by simpa [T, lexSubEqual, hne] using hab
        rw [ite_eq_left hadj, hlap_out a b u v hab]; simp [θc]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    · rw [ite_eq_right hab, mul_zero]
      by_cases hne : a ≠ b
      · rw [ite_eq_left hne]; refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        have hadj : ¬T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true := by simpa [T, lexSubEqual, hne] using hab
        rw [ite_eq_right hadj]
      · rw [ite_eq_right hne]
  rw [hcost_in, hcost_out, hslack_in, hslack_out, Finset.sum_add_distrib]; ring

/-- **Rank-1 Tensor Coboundary Composition Theorem (`V65` Thm 5.3):**
    Given ANY left-right balanced outer 1-cochain `ω0 ≥ 0` on `T0` (`L_{ab} ≥ 1`, `R_{ab} ≥ 1` on
    every arc of `T0`) and arbitrary inner duals `(ω_a ≥ 0, θ_a)` with `θ_a u ∈ [-1, 1]` and
    mean-zero `∑ u, θ_a u = 0`, the rank-1 tensor cross-block 1-cochain
    `ω_ext((a, u), (b, v)) = (ω0 a b / r) * (1 - θ_a u) * (1 + θ_b v) ≥ 0`
    achieves **ZERO cross-block edge slack** and certifies:
    `cyclicCoboundaryDualVal T ω_comb θ_comb ≤ r² * ⟨c_3(T0), ω0⟩ + ∑_a cyclicCoboundaryDualVal (Ts a) (ω_a) (θ_a)`! -/
theorem rank1Tensor_coboundary_composition {m r : ℕ} (hr : 0 < r)
    (T0 : OrientedDigraph m) (Ts : Fin m → OrientedDigraph r)
    (ω0 : Fin m → Fin m → ℝ) (hω0 : ∀ a b, 0 ≤ ω0 a b)
    (hL : ∀ a b : Fin m, T0.adj a b = true →
      1 ≤ ∑ c : Fin m, if T0.adj b c = true ∧ T0.adj c a = true then ω0 c a else 0)
    (hR : ∀ a b : Fin m, T0.adj a b = true →
      1 ≤ ∑ c : Fin m, if T0.adj b c = true ∧ T0.adj c a = true then ω0 b c else 0)
    (ωs : Fin m → Fin r → Fin r → ℝ) (θs : Fin m → Fin r → ℝ)
    (hθ_rng : ∀ a u, -1 ≤ θs a u ∧ θs a u ≤ 1)
    (hθ_zero : ∀ a, ∑ u : Fin r, θs a u = 0) :
    let T := lexSubEqual T0 Ts
    let ωc : Fin (m * r) → Fin (m * r) → ℝ := fun x y =>
      let p := finProdFinEquiv.symm x
      let q := finProdFinEquiv.symm y
      if p.1 = q.1 then ωs p.1 p.2 q.2
      else (ω0 p.1 q.1 / (r : ℝ)) * (1 - θs p.1 p.2) * (1 + θs q.1 q.2)
    let θc : Fin (m * r) → ℝ := fun x =>
      let p := finProdFinEquiv.symm x; θs p.1 p.2
    (∀ x y, (finProdFinEquiv.symm x).1 ≠ (finProdFinEquiv.symm y).1 → 0 ≤ ωc x y) ∧
    cyclicCoboundaryDualVal T ωc θc ≤
      (r : ℝ) ^ 2 * (∑ a : Fin m, ∑ b : Fin m, if T0.adj a b = true then (tournamentC3Count T0 a b : ℝ) * ω0 a b else 0) +
      ∑ a : Fin m, cyclicCoboundaryDualVal (Ts a) (ωs a) (θs a) := by
  intro T ωc θc
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h1m_sum : ∀ a : Fin m, ∑ u : Fin r, (1 - θs a u) = (r : ℝ) := fun a => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hθ_zero a, sub_zero]
  have h1p_sum : ∀ a : Fin m, ∑ u : Fin r, (1 + θs a u) = (r : ℝ) := fun a => by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hθ_zero a, add_zero]
  have hnn_ext : ∀ x y, (finProdFinEquiv.symm x).1 ≠ (finProdFinEquiv.symm y).1 → 0 ≤ ωc x y := by
    intro x y hne
    dsimp only [ωc]; rw [ite_eq_right hne]
    have h1 := hθ_rng (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
    have h2 := hθ_rng (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm y).2
    exact mul_nonneg (mul_nonneg (div_nonneg (hω0 _ _) (le_of_lt hrR)) (by linarith)) (by linarith)
  refine ⟨hnn_ext, ?_⟩
  -- Helper: internal arcs keep exact inner Laplacian; cross-block arcs have Laplacian ≥ 2 + θ_a(u) - θ_b(v) (zero slack!)
  have hlap_in : ∀ (a : Fin m) (u v : Fin r), (Ts a).adj u v = true →
      cyclicCoboundaryLaplacian T ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) =
      cyclicCoboundaryLaplacian (Ts a) (ωs a) u v := by
    intro a u v huv
    have hadj : T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = true := by simpa [T, lexSubEqual] using huv
    unfold cyclicCoboundaryLaplacian
    rw [lexSubEqual_c3_of_adj T0 Ts a a u v hadj, ite_eq_left rfl]
    simp only [ωc, Equiv.symm_apply_apply, ↓reduceIte]; congr 1
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun z _ => by simp [T, lexSubEqual]
    · intro c _ hne; refine Finset.sum_eq_zero fun z _ => ?_
      simp only [T, lexSubEqual, Equiv.symm_apply_apply, hne, Ne.symm hne, ↓reduceIte, ite_eq_right_iff]
      rintro ⟨h1, h2⟩; rw [T0.antisymm a c h1] at h2; cases h2
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlap_out_ge : ∀ (a b : Fin m) (u v : Fin r), T0.adj a b = true →
      2 + θs a u - θs b v ≤ cyclicCoboundaryLaplacian T ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) := by
    intro a b u v hab
    have hne : a ≠ b := fun h => by subst h; rw [T0.irrefl] at hab; cases hab
    have hba : T0.adj b a = false := T0.antisymm a b hab
    unfold cyclicCoboundaryLaplacian
    have hdiag_nn : 0 ≤ (tournamentC3Count T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) : ℝ) *
        ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) :=
      mul_nonneg (Nat.cast_nonneg _) (hnn_ext _ _ (by simpa using hne))
    have hsum_eq : (∑ z : Fin (m * r),
          if T.adj (finProdFinEquiv (b, v)) z = true ∧ T.adj z (finProdFinEquiv (a, u)) = true then
            ωc (finProdFinEquiv (b, v)) z + ωc z (finProdFinEquiv (a, u)) else 0) =
        (∑ c : Fin m, if T0.adj b c = true ∧ T0.adj c a = true then ω0 b c else 0) * (1 - θs b v) +
        (∑ c : Fin m, if T0.adj b c = true ∧ T0.adj c a = true then ω0 c a else 0) * (1 + θs a u) := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hca : c = a
      · subst hca; simp [T, lexSubEqual, Ne.symm hne, hba, T0.irrefl]
      · by_cases hcb : c = b
        · subst hcb; simp [T, lexSubEqual, Ne.symm hne, hba, T0.irrefl]
        · simp only [T, lexSubEqual, ωc, Equiv.symm_apply_apply, hca, Ne.symm hcb, ↓reduceIte]
          by_cases hc : T0.adj b c = true ∧ T0.adj c a = true
          · simp only [hc, and_self, ↓reduceIte, Finset.sum_add_distrib]
            have h1 : (∑ z : Fin r, (ω0 b c / (r : ℝ)) * (1 - θs b v) * (1 + θs c z)) = ω0 b c * (1 - θs b v) := by
              rw [← Finset.mul_sum, h1p_sum c]; field_simp [ne_of_gt hrR]
            have h2 : (∑ z : Fin r, (ω0 c a / (r : ℝ)) * (1 - θs c z) * (1 + θs a u)) = ω0 c a * (1 + θs a u) := by
              have : ∀ z : Fin r, (ω0 c a / (r : ℝ)) * (1 - θs c z) * (1 + θs a u) =
                  ((ω0 c a / (r : ℝ)) * (1 + θs a u)) * (1 - θs c z) := fun _ => by ring
              simp_rw [this, ← Finset.mul_sum, h1m_sum c]; field_simp [ne_of_gt hrR]
            rw [h1, h2]
          · simp [hc]
    have h1 := hθ_rng a u; have h2 := hθ_rng b v
    have hR1 := mul_le_mul_of_nonneg_right (hR a b hab) (by linarith : 0 ≤ 1 - θs b v)
    have hL1 := mul_le_mul_of_nonneg_right (hL a b hab) (by linarith : 0 ≤ 1 + θs a u)
    linarith
  -- Split both sums into internal (`a = b`) and cross-block (`a ≠ b`)!
  have hsplit_sum : ∀ f : Fin (m * r) → Fin (m * r) → ℝ,
      (∑ x : Fin (m * r), ∑ y : Fin (m * r), f x y) =
      (∑ a : Fin m, ∑ u : Fin r, ∑ v : Fin r, f (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v))) +
      (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then ∑ u : Fin r, ∑ v : Fin r, f (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) else 0) := by
    intro f
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have h1 : ∀ a : Fin m, ∑ u : Fin r, ∑ y : Fin (m * r), f (finProdFinEquiv (a, u)) y =
        ∑ b : Fin m, ∑ u : Fin r, ∑ v : Fin r, f (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) := fun a => by
      have : ∀ u : Fin r, ∑ y : Fin (m * r), f (finProdFinEquiv (a, u)) y =
          ∑ b : Fin m, ∑ v : Fin r, f (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) := fun u => by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp_rw [this]; exact Finset.sum_comm
    simp_rw [h1]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hdiag : (∑ b : Fin m, if a = b then ∑ u : Fin r, ∑ v : Fin r, f (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) else 0) =
        ∑ u : Fin r, ∑ v : Fin r, f (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) := by
      rw [Finset.sum_ite_eq]; simp
    rw [← hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by
      by_cases h : a = b
      · subst h; simp
      · simp [h]
  unfold cyclicCoboundaryDualVal
  rw [hsplit_sum, hsplit_sum]
  have hcost_in : (∑ a : Fin m, ∑ u : Fin r, ∑ v : Fin r,
        if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = true then
          (tournamentC3Count T (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) : ℝ) *
            ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) else 0) =
      ∑ a : Fin m, ∑ u : Fin r, ∑ v : Fin r,
        if (Ts a).adj u v = true then (tournamentC3Count (Ts a) u v : ℝ) * ωs a u v else 0 := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : (Ts a).adj u v = true
    · have hadj : T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = true := by simpa [T, lexSubEqual] using huv
      rw [ite_eq_left hadj, ite_eq_left huv, lexSubEqual_c3_of_adj T0 Ts a a u v hadj, ite_eq_left rfl]; simp [ωc]
    · have hadj : ¬T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = true := by simpa [T, lexSubEqual] using huv
      rw [ite_eq_right hadj, ite_eq_right huv]
  have hcost_out : (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then ∑ u : Fin r, ∑ v : Fin r,
        if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true then
          (tournamentC3Count T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) : ℝ) *
            ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) else 0 else 0) =
      (r : ℝ) ^ 2 * ∑ a : Fin m, ∑ b : Fin m,
        if T0.adj a b = true then (tournamentC3Count T0 a b : ℝ) * ω0 a b else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : T0.adj a b = true
    · have hne : a ≠ b := fun h => by subst h; rw [T0.irrefl] at hab; cases hab
      rw [ite_eq_left hne, ite_eq_left hab]
      have hterm : ∀ u v : Fin r,
          (if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true then
            (tournamentC3Count T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) : ℝ) *
              ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) else 0) =
          ((tournamentC3Count T0 a b : ℝ) * ω0 a b) * (1 - θs a u) * (1 + θs b v) := fun u v => by
        have hadj : T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true := by simpa [T, lexSubEqual, hne] using hab
        rw [ite_eq_left hadj, lexSubEqual_c3_of_adj T0 Ts a b u v hadj, ite_eq_right hne]
        simp only [ωc, Equiv.symm_apply_apply, hne, ↓reduceIte, Nat.cast_mul]
        field_simp [ne_of_gt hrR]
      simp_rw [hterm, ← Finset.mul_sum, h1p_sum b]
      have : ∑ u : Fin r, ((tournamentC3Count T0 a b : ℝ) * ω0 a b * (1 - θs a u)) * (r : ℝ) =
          ((tournamentC3Count T0 a b : ℝ) * ω0 a b * (r : ℝ)) * ∑ u : Fin r, (1 - θs a u) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
      rw [this, h1m_sum a]; ring
    · rw [ite_eq_right hab, mul_zero]
      by_cases hne : a ≠ b
      · rw [ite_eq_left hne]; refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        have hadj : ¬T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true := by simpa [T, lexSubEqual, hne] using hab
        rw [ite_eq_right hadj]
      · rw [ite_eq_right hne]
  have hslack_in : (∑ a : Fin m, ∑ u : Fin r, ∑ v : Fin r,
        if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = true then
          max (2 + θc (finProdFinEquiv (a, u)) - θc (finProdFinEquiv (a, v)) -
            cyclicCoboundaryLaplacian T ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v))) 0 else 0) =
      ∑ a : Fin m, ∑ u : Fin r, ∑ v : Fin r,
        if (Ts a).adj u v = true then max (2 + θs a u - θs a v - cyclicCoboundaryLaplacian (Ts a) (ωs a) u v) 0 else 0 := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : (Ts a).adj u v = true
    · have hadj : T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = true := by simpa [T, lexSubEqual] using huv
      rw [ite_eq_left hadj, ite_eq_left huv, hlap_in a u v huv]; simp [θc]
    · have hadj : ¬T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = true := by simpa [T, lexSubEqual] using huv
      rw [ite_eq_right hadj, ite_eq_right huv]
  have hslack_out : (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then ∑ u : Fin r, ∑ v : Fin r,
        if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true then
          max (2 + θc (finProdFinEquiv (a, u)) - θc (finProdFinEquiv (b, v)) -
            cyclicCoboundaryLaplacian T ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v))) 0 else 0 else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hne : a ≠ b
    · rw [ite_eq_left hne]; refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      by_cases hab : T0.adj a b = true
      · have hadj : T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true := by simpa [T, lexSubEqual, hne] using hab
        rw [ite_eq_left hadj]; simp only [θc, Equiv.symm_apply_apply]
        exact max_eq_right (by linarith [hlap_out_ge a b u v hab])
      · have hadj : ¬T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true := by simpa [T, lexSubEqual, hne] using hab
        rw [ite_eq_right hadj]
    · rw [ite_eq_right hne]
  rw [hcost_in, hcost_out, hslack_in, hslack_out, Finset.sum_add_distrib]; linarith

/-- **Randomized Tournament Quicksort 3-Cycle Survival Probability `q_C^{QS}(T; S)` (`V65` §6.1):**
    Defined recursively by subset cardinality `|S|`: probability that directed 3-cycle `(x, y, z)`
    remains intact inside `S` until one of `{x, y, z}` is chosen as pivot. -/
noncomputable def quicksortCycleProbOn {n : ℕ} (T : OrientedDigraph n) (x y z : Fin n)
    (S : Finset (Fin n)) : ℝ :=
  if x ∈ S ∧ y ∈ S ∧ z ∈ S then
    (1 / (S.card : ℝ)) * (3 +
      (∑ p ∈ (S.filter (fun p => T.adj p x = true ∧ T.adj p y = true ∧ T.adj p z = true)).attach,
        quicksortCycleProbOn T x y z (S.filter fun w => T.adj p.1 w = true)) +
      (∑ p ∈ (S.filter (fun p => T.adj x p = true ∧ T.adj y p = true ∧ T.adj z p = true)).attach,
        quicksortCycleProbOn T x y z (S.filter fun w => T.adj w p.1 = true)))
  else 0
termination_by S.card
decreasing_by
  · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq => by
        have hpS : p.1 ∈ S := (Finset.mem_filter.mp p.2).1
        have hpF : p.1 ∈ S.filter (fun w => T.adj p.1 w = true) := heq.symm ▸ hpS
        have := (Finset.mem_filter.mp hpF).2; rw [T.irrefl] at this; cases this⟩)
  · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq => by
        have hpS : p.1 ∈ S := (Finset.mem_filter.mp p.2).1
        have hpF : p.1 ∈ S.filter (fun w => T.adj w p.1 = true) := heq.symm ▸ hpS
        have := (Finset.mem_filter.mp hpF).2; rw [T.irrefl] at this; cases this⟩)

private lemma quicksortCycleProbOn_eq {n : ℕ} (T : OrientedDigraph n) (x y z : Fin n)
    (S : Finset (Fin n)) :
    quicksortCycleProbOn T x y z S =
      if x ∈ S ∧ y ∈ S ∧ z ∈ S then
        (1 / (S.card : ℝ)) * (3 +
          (∑ p ∈ S.filter (fun p => T.adj p x = true ∧ T.adj p y = true ∧ T.adj p z = true),
            quicksortCycleProbOn T x y z (S.filter fun w => T.adj p w = true)) +
          (∑ p ∈ S.filter (fun p => T.adj x p = true ∧ T.adj y p = true ∧ T.adj z p = true),
            quicksortCycleProbOn T x y z (S.filter fun w => T.adj w p = true)))
      else 0 := by
  conv_lhs => rw [quicksortCycleProbOn]
  by_cases hmem : x ∈ S ∧ y ∈ S ∧ z ∈ S
  · rw [ite_eq_left hmem, ite_eq_left hmem]
    congr 2; congr 1
    · exact Finset.sum_attach _ (fun p => quicksortCycleProbOn T x y z (S.filter fun w => T.adj p w = true))
    · exact Finset.sum_attach _ (fun p => quicksortCycleProbOn T x y z (S.filter fun w => T.adj w p = true))
  · rw [ite_eq_right hmem, ite_eq_right hmem]

/-- Full-tournament Quicksort 3-cycle survival probability `q_C^{QS}(T) = q_C^{QS}(T; V)`. -/
noncomputable def quicksortCycleProb {n : ℕ} (T : OrientedDigraph n) (x y z : Fin n) : ℝ :=
  quicksortCycleProbOn T x y z Finset.univ

/-- Quicksort backward-arc probability `p_{uv}^{QS}(T) = (1/3) ∑_{z : v → z → u} q^{QS}(u, v, z)`. -/
noncomputable def quicksortArcProb {n : ℕ} (T : OrientedDigraph n) (u v : Fin n) : ℝ :=
  (1 / 3 : ℝ) * ∑ z : Fin n, if T.adj v z = true ∧ T.adj z u = true then quicksortCycleProb T u v z else 0

/-- Universal parameter-free, module-blind `y_C = (7/3) q_C^{QS}` dual functional `F_{7/3}^{QS}(T)` (`V65` Thm 6.1(2))!
    (The factor `1/3` accounts for summing over ordered directed 3-cycles `(u, v, z)`.) -/
noncomputable def quicksortSevenThirdsVal {n : ℕ} (T : OrientedDigraph n) : ℝ :=
  (7 / 9 : ℝ) * (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
    if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then quicksortCycleProb T u v z else 0) +
  ∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then max (2 - 7 * quicksortArcProb T u v) 0 else 0

/-- **Scale-Invariant Quicksort 2-Cochain Theorem (`V65` Thm 6.1):**
    For EVERY equal-size modular substitution `T = T_0[T_1, ..., T_m]` (`r ≥ 1`) of tournaments:
    1. **Internal 3-cycle invariance:** `q^{QS}(T; (a,x), (a,y), (a,z)) = q^{QS}(T_a; x, y, z)`.
    2. **Cross-block `1/r` scaling:** `q^{QS}(T; (a,u), (b,v), (c,w)) = (1 / r) * q^{QS}(T_0; a, b, c)`
       for every directed 3-cycle `a → b → c → a` in `T_0`.
    3. **Exact arc-probability invariance:** `p^{QS}(T)` equals `p^{QS}(T_a)` on internal arcs and
       `p^{QS}(T_0)` on cross-block arcs!
    4. **Exact additivity of `F_{7/3}^{QS}`:**
       `quicksortSevenThirdsVal T = r² * quicksortSevenThirdsVal T_0 + ∑_a quicksortSevenThirdsVal (T_a)`!
    5. **Universal weak duality (`y_C = (7/3) q_C^{QS}`):** For EVERY finite tournament `T` and EVERY
       Eulerian fractional DTM circulation `x ∈ P(T)`, `2 * ∑_{E(T)} x ≤ quicksortSevenThirdsVal T`! -/
theorem quicksort_equalSize_scale_invariance_and_sevenThirds_closure :
    (∀ {m r : ℕ} (_hr : 0 < r) (T0 : OrientedDigraph m) (Ts : Fin m → OrientedDigraph r),
      IsTournament T0 → (∀ a, IsTournament (Ts a)) →
      let T := lexSubEqual T0 Ts
      (∀ (a : Fin m) (x y z : Fin r),
        quicksortCycleProb T (finProdFinEquiv (a, x)) (finProdFinEquiv (a, y)) (finProdFinEquiv (a, z)) =
        quicksortCycleProb (Ts a) x y z) ∧
      (∀ (a b c : Fin m) (u v w : Fin r),
        T0.adj a b = true → T0.adj b c = true → T0.adj c a = true →
        quicksortCycleProb T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w)) =
        (1 / (r : ℝ)) * quicksortCycleProb T0 a b c) ∧
      (∀ (a : Fin m) (u v : Fin r), (Ts a).adj u v = true →
        quicksortArcProb T (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = quicksortArcProb (Ts a) u v) ∧
      (∀ (a b : Fin m) (u v : Fin r), T0.adj a b = true →
        quicksortArcProb T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = quicksortArcProb T0 a b) ∧
      (quicksortSevenThirdsVal T =
        (r : ℝ) ^ 2 * quicksortSevenThirdsVal T0 + ∑ a : Fin m, quicksortSevenThirdsVal (Ts a))) ∧
    (∀ {n : ℕ} (T : OrientedDigraph n) (x : Fin n → Fin n → ℝ),
      (∀ u v, T.adj u v = true → 0 ≤ x u v ∧ x u v ≤ 1) →
      (∀ v, ∑ u : Fin n, (if T.adj v u = true then x v u else 0) =
        ∑ u : Fin n, (if T.adj u v = true then x u v else 0)) →
      (∀ u v z, T.adj u v = true → T.adj v z = true → T.adj z u = true → x u v + x v z + x z u ≤ 1) →
      2 * ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then x u v else 0) ≤ quicksortSevenThirdsVal T) := by
  -- Helper: nonnegativity and cyclic symmetry of `quicksortCycleProbOn`.
  have hqs_nn : ∀ {n : ℕ} (T : OrientedDigraph n) (x y z : Fin n) (S : Finset (Fin n)),
      0 ≤ quicksortCycleProbOn T x y z S := by
    intro n T x y z S
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | h k ih =>
      rw [quicksortCycleProbOn_eq]
      split_ifs with hmem
      · refine mul_nonneg (by positivity) (add_nonneg (add_nonneg (by norm_num) ?_) ?_)
        · refine Finset.sum_nonneg fun p hp => ih _ ?_ _ rfl
          rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset _ _, fun heq => by
              have hpS := (Finset.mem_filter.mp hp).1; rw [← heq] at hpS
              have := (Finset.mem_filter.mp hpS).2; rw [T.irrefl] at this; cases this⟩)
        · refine Finset.sum_nonneg fun p hp => ih _ ?_ _ rfl
          rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset _ _, fun heq => by
              have hpS := (Finset.mem_filter.mp hp).1; rw [← heq] at hpS
              have := (Finset.mem_filter.mp hpS).2; rw [T.irrefl] at this; cases this⟩)
      · exact le_rfl
  have hqs_cyc : ∀ {n : ℕ} (T : OrientedDigraph n) (x y z : Fin n) (S : Finset (Fin n)),
      quicksortCycleProbOn T x y z S = quicksortCycleProbOn T y z x S := by
    intro n T x y z S
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | h k ih =>
      rw [quicksortCycleProbOn_eq, quicksortCycleProbOn_eq]
      have hiff : (x ∈ S ∧ y ∈ S ∧ z ∈ S) ↔ (y ∈ S ∧ z ∈ S ∧ x ∈ S) := by tauto
      by_cases hmem : x ∈ S ∧ y ∈ S ∧ z ∈ S
      · rw [ite_eq_left hmem, ite_eq_left (hiff.mp hmem)]; congr 1; congr 1
        · congr 1
          have hf : S.filter (fun p => T.adj p x = true ∧ T.adj p y = true ∧ T.adj p z = true) =
              S.filter (fun p => T.adj p y = true ∧ T.adj p z = true ∧ T.adj p x = true) := by
            ext p; simp only [Finset.mem_filter]; tauto
          rw [hf]; refine Finset.sum_congr rfl fun p hp => ih _ ?_ _ rfl
          rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset _ _, fun heq => by
              have hpS := (Finset.mem_filter.mp hp).1; rw [← heq] at hpS
              have := (Finset.mem_filter.mp hpS).2; rw [T.irrefl] at this; cases this⟩)
        · have hf : S.filter (fun p => T.adj x p = true ∧ T.adj y p = true ∧ T.adj z p = true) =
              S.filter (fun p => T.adj y p = true ∧ T.adj z p = true ∧ T.adj x p = true) := by
            ext p; simp only [Finset.mem_filter]; tauto
          rw [hf]; refine Finset.sum_congr rfl fun p hp => ih _ ?_ _ rfl
          rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset _ _, fun heq => by
              have hpS := (Finset.mem_filter.mp hp).1; rw [← heq] at hpS
              have := (Finset.mem_filter.mp hpS).2; rw [T.irrefl] at this; cases this⟩)
      · rw [ite_eq_right hmem, ite_eq_right (fun h => hmem (hiff.mpr h))]
  constructor
  · intro m r hr T0 Ts hT0 hTs T
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hT_same : ∀ (p : Fin (m * r)) (a : Fin m) (u : Fin r), (finProdFinEquiv.symm p).1 = a →
        T.adj p (finProdFinEquiv (a, u)) = (Ts a).adj (finProdFinEquiv.symm p).2 u ∧
        T.adj (finProdFinEquiv (a, u)) p = (Ts a).adj u (finProdFinEquiv.symm p).2 := by
      intro p a u hpa
      constructor <;> (dsimp only [T, lexSubEqual]; rw [Equiv.symm_apply_apply, hpa, ite_eq_left rfl])
    have hT_ne : ∀ (p : Fin (m * r)) (a : Fin m) (u : Fin r), (finProdFinEquiv.symm p).1 ≠ a →
        T.adj p (finProdFinEquiv (a, u)) = T0.adj (finProdFinEquiv.symm p).1 a ∧
        T.adj (finProdFinEquiv (a, u)) p = T0.adj a (finProdFinEquiv.symm p).1 := by
      intro p a u hne
      constructor
      · dsimp only [T, lexSubEqual]; rw [Equiv.symm_apply_apply, ite_eq_right hne]
      · dsimp only [T, lexSubEqual]; rw [Equiv.symm_apply_apply, ite_eq_right (Ne.symm hne)]
    -- 1. Internal 3-cycle invariance: prove for ALL `S ⊆ Fin (m * r)` with slice `Sa = {u : (a, u) ∈ S}`!
    have hin_gen : ∀ (a : Fin m) (x y z : Fin r) (S : Finset (Fin (m * r))),
        let Sa : Finset (Fin r) := Finset.univ.filter fun u => finProdFinEquiv (a, u) ∈ S
        quicksortCycleProbOn T (finProdFinEquiv (a, x)) (finProdFinEquiv (a, y)) (finProdFinEquiv (a, z)) S =
        quicksortCycleProbOn (Ts a) x y z Sa := by
      intro a x y z S
      induction hcard : S.card using Nat.strong_induction_on generalizing S with
      | h k ih =>
        intro Sa
        have hmem_iff : (finProdFinEquiv (a, x) ∈ S ∧ finProdFinEquiv (a, y) ∈ S ∧ finProdFinEquiv (a, z) ∈ S) ↔
            (x ∈ Sa ∧ y ∈ Sa ∧ z ∈ Sa) := by simp [Sa]
        rw [quicksortCycleProbOn_eq]
        by_cases hmem : finProdFinEquiv (a, x) ∈ S ∧ finProdFinEquiv (a, y) ∈ S ∧ finProdFinEquiv (a, z) ∈ S
        · rw [ite_eq_left hmem]
          set S_in := S.filter fun p => (finProdFinEquiv.symm p).1 = a
          set S_out := S.filter fun p => (finProdFinEquiv.symm p).1 ≠ a
          have hSa_card : S_in.card = Sa.card :=
            Finset.card_bij (fun p _ => (finProdFinEquiv.symm p).2)
              (fun p hp => by
                have h1 := Finset.mem_filter.mp hp
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                have : finProdFinEquiv (a, (finProdFinEquiv.symm p).2) = p := by
                  rw [← h1.2, Prod.mk.eta, Equiv.apply_symm_apply]
                rw [this]; exact h1.1)
              (fun p1 hp1 p2 hp2 heq => finProdFinEquiv.symm.injective
                (Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq))
              (fun u hu => ⟨finProdFinEquiv (a, u), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, by simp⟩, by simp⟩)
          have hS_card : S.card = Sa.card + S_out.card := by
            rw [← hSa_card]; exact (Finset.card_filter_add_card_filter_not _).symm
          have hSa_pos : 0 < Sa.card := Finset.card_pos.mpr ⟨x, (hmem_iff.mp hmem).1⟩
          have hout_in : ∀ p ∈ S_out,
              (T.adj p (finProdFinEquiv (a, x)) = true ∧ T.adj p (finProdFinEquiv (a, y)) = true ∧ T.adj p (finProdFinEquiv (a, z)) = true) ↔
              T0.adj (finProdFinEquiv.symm p).1 a = true := fun p hp => by
            have hne := (Finset.mem_filter.mp hp).2
            rw [(hT_ne p a x hne).1, (hT_ne p a y hne).1, (hT_ne p a z hne).1]; simp
          have hout_out : ∀ p ∈ S_out,
              (T.adj (finProdFinEquiv (a, x)) p = true ∧ T.adj (finProdFinEquiv (a, y)) p = true ∧ T.adj (finProdFinEquiv (a, z)) p = true) ↔
              T0.adj a (finProdFinEquiv.symm p).1 = true := fun p hp => by
            have hne := (Finset.mem_filter.mp hp).2
            rw [(hT_ne p a x hne).2, (hT_ne p a y hne).2, (hT_ne p a z hne).2]; simp
          have hsplit_sum1 : (∑ p ∈ S.filter (fun p => T.adj p (finProdFinEquiv (a, x)) = true ∧
                T.adj p (finProdFinEquiv (a, y)) = true ∧ T.adj p (finProdFinEquiv (a, z)) = true),
                quicksortCycleProbOn T (finProdFinEquiv (a, x)) (finProdFinEquiv (a, y)) (finProdFinEquiv (a, z))
                  (S.filter fun w => T.adj p w = true)) =
              (∑ u ∈ Sa.filter (fun u => (Ts a).adj u x = true ∧ (Ts a).adj u y = true ∧ (Ts a).adj u z = true),
                quicksortCycleProbOn (Ts a) x y z (Sa.filter fun w => (Ts a).adj u w = true)) +
              ((S_out.filter fun p => T0.adj (finProdFinEquiv.symm p).1 a = true).card : ℝ) *
                quicksortCycleProbOn (Ts a) x y z Sa := by
            rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => (finProdFinEquiv.symm p).1 = a)]
            congr 1
            · refine Finset.sum_bij (fun p _ => (finProdFinEquiv.symm p).2) (fun p hp => ?_) (fun p1 hp1 p2 hp2 heq => ?_)
                (fun u hu => ?_) (fun p hp => ?_)
              · obtain ⟨hp1, hpa⟩ := Finset.mem_filter.mp hp
                obtain ⟨hpS, hadj⟩ := Finset.mem_filter.mp hp1
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · have : finProdFinEquiv (a, (finProdFinEquiv.symm p).2) = p := by
                    rw [← hpa, Prod.mk.eta, Equiv.apply_symm_apply]
                  rwa [this]
                · rw [(hT_same p a x hpa).1, (hT_same p a y hpa).1, (hT_same p a z hpa).1] at hadj; exact hadj
              · exact finProdFinEquiv.symm.injective
                  (Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq)
              · obtain ⟨huSa, hadj⟩ := Finset.mem_filter.mp hu
                refine ⟨finProdFinEquiv (a, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨(Finset.mem_filter.mp huSa).2, by simpa [T, lexSubEqual] using hadj⟩, by simp⟩, by simp⟩
              · obtain ⟨hp1, hpa⟩ := Finset.mem_filter.mp hp
                have hlt : (S.filter fun w => T.adj p w = true).card < k := by
                  rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.filter_subset _ _, fun heq => by
                      have hpS := (Finset.mem_filter.mp hp1).1; rw [← heq] at hpS
                      have := (Finset.mem_filter.mp hpS).2; rw [T.irrefl] at this; cases this⟩)
                rw [ih _ hlt _ rfl]; congr 1; ext w
                simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and, (hT_same p a w hpa).1]
            · have hf_eq : (S.filter (fun p => T.adj p (finProdFinEquiv (a, x)) = true ∧
                  T.adj p (finProdFinEquiv (a, y)) = true ∧ T.adj p (finProdFinEquiv (a, z)) = true)).filter
                  (fun p => ¬(finProdFinEquiv.symm p).1 = a) =
                S_out.filter (fun p => T0.adj (finProdFinEquiv.symm p).1 a = true) := by
                ext p; simp only [S_out, Finset.mem_filter]
                constructor
                · rintro ⟨⟨hpS, hadj⟩, hne⟩
                  exact ⟨⟨hpS, hne⟩, (hout_in p (Finset.mem_filter.mpr ⟨hpS, hne⟩)).mp hadj⟩
                · rintro ⟨⟨hpS, hne⟩, hT0p⟩
                  exact ⟨⟨hpS, (hout_in p (Finset.mem_filter.mpr ⟨hpS, hne⟩)).mpr hT0p⟩, hne⟩
              rw [hf_eq]
              have hconst : ∀ p ∈ S_out.filter (fun p => T0.adj (finProdFinEquiv.symm p).1 a = true),
                  quicksortCycleProbOn T (finProdFinEquiv (a, x)) (finProdFinEquiv (a, y)) (finProdFinEquiv (a, z))
                    (S.filter fun w => T.adj p w = true) = quicksortCycleProbOn (Ts a) x y z Sa := fun p hp => by
                obtain ⟨hpO, hT0p⟩ := Finset.mem_filter.mp hp
                obtain ⟨hpS, hne⟩ := Finset.mem_filter.mp hpO
                have hlt : (S.filter fun w => T.adj p w = true).card < k := by
                  rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.filter_subset _ _, fun heq => by
                      rw [← heq] at hpS; have := (Finset.mem_filter.mp hpS).2; rw [T.irrefl] at this; cases this⟩)
                rw [ih _ hlt _ rfl]; congr 1; ext w
                simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and, (hT_ne p a w hne).1, hT0p, and_true]
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          have hsplit_sum2 : (∑ p ∈ S.filter (fun p => T.adj (finProdFinEquiv (a, x)) p = true ∧
                T.adj (finProdFinEquiv (a, y)) p = true ∧ T.adj (finProdFinEquiv (a, z)) p = true),
                quicksortCycleProbOn T (finProdFinEquiv (a, x)) (finProdFinEquiv (a, y)) (finProdFinEquiv (a, z))
                  (S.filter fun w => T.adj w p = true)) =
              (∑ u ∈ Sa.filter (fun u => (Ts a).adj x u = true ∧ (Ts a).adj y u = true ∧ (Ts a).adj z u = true),
                quicksortCycleProbOn (Ts a) x y z (Sa.filter fun w => (Ts a).adj w u = true)) +
              ((S_out.filter fun p => T0.adj a (finProdFinEquiv.symm p).1 = true).card : ℝ) *
                quicksortCycleProbOn (Ts a) x y z Sa := by
            rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => (finProdFinEquiv.symm p).1 = a)]
            congr 1
            · refine Finset.sum_bij (fun p _ => (finProdFinEquiv.symm p).2) (fun p hp => ?_) (fun p1 hp1 p2 hp2 heq => ?_)
                (fun u hu => ?_) (fun p hp => ?_)
              · obtain ⟨hp1, hpa⟩ := Finset.mem_filter.mp hp
                obtain ⟨hpS, hadj⟩ := Finset.mem_filter.mp hp1
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · have : finProdFinEquiv (a, (finProdFinEquiv.symm p).2) = p := by
                    rw [← hpa, Prod.mk.eta, Equiv.apply_symm_apply]
                  rwa [this]
                · rw [(hT_same p a x hpa).2, (hT_same p a y hpa).2, (hT_same p a z hpa).2] at hadj; exact hadj
              · exact finProdFinEquiv.symm.injective
                  (Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq)
              · obtain ⟨huSa, hadj⟩ := Finset.mem_filter.mp hu
                refine ⟨finProdFinEquiv (a, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨(Finset.mem_filter.mp huSa).2, by simpa [T, lexSubEqual] using hadj⟩, by simp⟩, by simp⟩
              · obtain ⟨hp1, hpa⟩ := Finset.mem_filter.mp hp
                have hlt : (S.filter fun w => T.adj w p = true).card < k := by
                  rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.filter_subset _ _, fun heq => by
                      have hpS := (Finset.mem_filter.mp hp1).1; rw [← heq] at hpS
                      have := (Finset.mem_filter.mp hpS).2; rw [T.irrefl] at this; cases this⟩)
                rw [ih _ hlt _ rfl]; congr 1; ext w
                simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and, (hT_same p a w hpa).2]
            · have hf_eq : (S.filter (fun p => T.adj (finProdFinEquiv (a, x)) p = true ∧
                  T.adj (finProdFinEquiv (a, y)) p = true ∧ T.adj (finProdFinEquiv (a, z)) p = true)).filter
                  (fun p => ¬(finProdFinEquiv.symm p).1 = a) =
                S_out.filter (fun p => T0.adj a (finProdFinEquiv.symm p).1 = true) := by
                ext p; simp only [S_out, Finset.mem_filter]
                constructor
                · rintro ⟨⟨hpS, hadj⟩, hne⟩
                  exact ⟨⟨hpS, hne⟩, (hout_out p (Finset.mem_filter.mpr ⟨hpS, hne⟩)).mp hadj⟩
                · rintro ⟨⟨hpS, hne⟩, hT0p⟩
                  exact ⟨⟨hpS, (hout_out p (Finset.mem_filter.mpr ⟨hpS, hne⟩)).mpr hT0p⟩, hne⟩
              rw [hf_eq]
              have hconst : ∀ p ∈ S_out.filter (fun p => T0.adj a (finProdFinEquiv.symm p).1 = true),
                  quicksortCycleProbOn T (finProdFinEquiv (a, x)) (finProdFinEquiv (a, y)) (finProdFinEquiv (a, z))
                    (S.filter fun w => T.adj w p = true) = quicksortCycleProbOn (Ts a) x y z Sa := fun p hp => by
                obtain ⟨hpO, hT0p⟩ := Finset.mem_filter.mp hp
                obtain ⟨hpS, hne⟩ := Finset.mem_filter.mp hpO
                have hlt : (S.filter fun w => T.adj w p = true).card < k := by
                  rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.filter_subset _ _, fun heq => by
                      rw [← heq] at hpS; have := (Finset.mem_filter.mp hpS).2; rw [T.irrefl] at this; cases this⟩)
                rw [ih _ hlt _ rfl]; congr 1; ext w
                simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and, (hT_ne p a w hne).2, hT0p, and_true]
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          have hout_card : (S_out.filter fun p => T0.adj (finProdFinEquiv.symm p).1 a = true).card +
              (S_out.filter fun p => T0.adj a (finProdFinEquiv.symm p).1 = true).card = S_out.card := by
            have hdj : Disjoint (S_out.filter fun p => T0.adj (finProdFinEquiv.symm p).1 a = true)
                (S_out.filter fun p => T0.adj a (finProdFinEquiv.symm p).1 = true) :=
              Finset.disjoint_left.mpr fun p h1 h2 => by
                have := T0.antisymm _ _ (Finset.mem_filter.mp h1).2
                rw [(Finset.mem_filter.mp h2).2] at this; cases this
            rw [← Finset.card_union_of_disjoint hdj]
            congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hp
              rcases hT0 (finProdFinEquiv.symm p).1 a (Finset.mem_filter.mp hp).2 with h | h
              · exact Or.inl ⟨hp, h⟩
              · exact Or.inr ⟨hp, h⟩
          have hSa_eq : (Sa.card : ℝ) * quicksortCycleProbOn (Ts a) x y z Sa = 3 +
              (∑ u ∈ Sa.filter (fun u => (Ts a).adj u x = true ∧ (Ts a).adj u y = true ∧ (Ts a).adj u z = true),
                quicksortCycleProbOn (Ts a) x y z (Sa.filter fun w => (Ts a).adj u w = true)) +
              (∑ u ∈ Sa.filter (fun u => (Ts a).adj x u = true ∧ (Ts a).adj y u = true ∧ (Ts a).adj z u = true),
                quicksortCycleProbOn (Ts a) x y z (Sa.filter fun w => (Ts a).adj w u = true)) := by
            conv_lhs => rw [quicksortCycleProbOn_eq, ite_eq_left (hmem_iff.mp hmem)]
            have hne : (Sa.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hSa_pos)
            field_simp [hne]
          rw [hsplit_sum1, hsplit_sum2]
          have hS_pos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hSR : (S.card : ℝ) = (Sa.card : ℝ) + (S_out.card : ℝ) := by exact_mod_cast hS_card
          have houtR : ((S_out.filter fun p => T0.adj (finProdFinEquiv.symm p).1 a = true).card : ℝ) +
              ((S_out.filter fun p => T0.adj a (finProdFinEquiv.symm p).1 = true).card : ℝ) = (S_out.card : ℝ) := by
            exact_mod_cast hout_card
          rw [div_mul_eq_mul_div, one_mul, div_eq_iff hS_pos]
          set qSa := quicksortCycleProbOn (Ts a) x y z Sa
          have h1 : ((S_out.filter fun p => T0.adj (finProdFinEquiv.symm p).1 a = true).card : ℝ) * qSa +
              ((S_out.filter fun p => T0.adj a (finProdFinEquiv.symm p).1 = true).card : ℝ) * qSa =
              (S_out.card : ℝ) * qSa := by rw [← add_mul, houtR]
          have h2 : qSa * (S.card : ℝ) = (Sa.card : ℝ) * qSa + (S_out.card : ℝ) * qSa := by
            rw [hSR]; ring
          linarith only [hSa_eq, h1, h2]
        · rw [ite_eq_right hmem, quicksortCycleProbOn_eq, ite_eq_right (fun h => hmem (hmem_iff.mpr h))]
    have hin : ∀ (a : Fin m) (x y z : Fin r),
        quicksortCycleProb T (finProdFinEquiv (a, x)) (finProdFinEquiv (a, y)) (finProdFinEquiv (a, z)) =
        quicksortCycleProb (Ts a) x y z := fun a x y z => by
      simpa [quicksortCycleProb] using hin_gen a x y z Finset.univ
    -- 2. Cross-block `1/r` scaling:
    have hcross_gen : ∀ (a b c : Fin m) (u v w : Fin r),
        T0.adj a b = true → T0.adj b c = true → T0.adj c a = true →
        ∀ (S : Finset (Fin (m * r))) (B : Finset (Fin m)),
          (a ∈ B ∧ b ∈ B ∧ c ∈ B) →
          (∀ d ∈ B, ∀ t : Fin r, finProdFinEquiv (d, t) ∈ S) →
          (∀ p ∈ S, (finProdFinEquiv.symm p).1 ∉ B →
            (∀ d ∈ B, T0.adj (finProdFinEquiv.symm p).1 d = true) ∨
            (∀ d ∈ B, T0.adj d (finProdFinEquiv.symm p).1 = true)) →
          quicksortCycleProbOn T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w)) S =
          (1 / (r : ℝ)) * quicksortCycleProbOn T0 a b c B := by
      intro a b c u v w hab hbc hca S
      have hne_ab : a ≠ b := fun h => by subst h; rw [T0.irrefl] at hab; cases hab
      have hne_bc : b ≠ c := fun h => by subst h; rw [T0.irrefl] at hbc; cases hbc
      have hne_ca : c ≠ a := fun h => by subst h; rw [T0.irrefl] at hca; cases hca
      induction hcard : S.card using Nat.strong_induction_on generalizing S with
      | h k ih =>
        intro B hmemB hB_in hExt
        have hmemS : finProdFinEquiv (a, u) ∈ S ∧ finProdFinEquiv (b, v) ∈ S ∧ finProdFinEquiv (c, w) ∈ S :=
          ⟨hB_in a hmemB.1 u, hB_in b hmemB.2.1 v, hB_in c hmemB.2.2 w⟩
        rw [quicksortCycleProbOn_eq, ite_eq_left hmemS]
        set S_B := S.filter fun p => (finProdFinEquiv.symm p).1 ∈ B
        set S_ext := S.filter fun p => (finProdFinEquiv.symm p).1 ∉ B
        have hSB_card : S_B.card = B.card * r := by
          have hEq : S_B = Finset.univ.filter fun p : Fin (m * r) => (finProdFinEquiv.symm p).1 ∈ B := by
            ext p; simp only [S_B, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun hpB => ⟨by
              have := hB_in _ hpB (finProdFinEquiv.symm p).2
              rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this, hpB⟩⟩
          rw [hEq, Finset.card_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          simp only [Equiv.symm_apply_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.card_filter, mul_comm]; congr 2
          ext d; simp
        have hS_card : S.card = B.card * r + S_ext.card := by
          rw [← hSB_card]; exact (Finset.card_filter_add_card_filter_not _).symm
        have hB_pos : 0 < B.card := Finset.card_pos.mpr ⟨a, hmemB.1⟩
        have hsum_in : (∑ p ∈ S.filter (fun p => T.adj p (finProdFinEquiv (a, u)) = true ∧
              T.adj p (finProdFinEquiv (b, v)) = true ∧ T.adj p (finProdFinEquiv (c, w)) = true),
              quicksortCycleProbOn T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w))
                (S.filter fun z => T.adj p z = true)) =
            (∑ d ∈ B.filter (fun d => T0.adj d a = true ∧ T0.adj d b = true ∧ T0.adj d c = true),
              quicksortCycleProbOn T0 a b c (B.filter fun e => T0.adj d e = true)) +
            ((S_ext.filter fun p => ∀ d ∈ B, T0.adj (finProdFinEquiv.symm p).1 d = true).card : ℝ) *
              ((1 / (r : ℝ)) * quicksortCycleProbOn T0 a b c B) := by
          rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => (finProdFinEquiv.symm p).1 ∈ B)]
          congr 1
          · set Bin := B.filter fun d => T0.adj d a = true ∧ T0.adj d b = true ∧ T0.adj d c = true
            have hset : (S.filter (fun p => T.adj p (finProdFinEquiv (a, u)) = true ∧
                  T.adj p (finProdFinEquiv (b, v)) = true ∧ T.adj p (finProdFinEquiv (c, w)) = true)).filter
                  (fun p => (finProdFinEquiv.symm p).1 ∈ B) =
                (Bin ×ˢ (Finset.univ : Finset (Fin r))).image finProdFinEquiv := by
              ext p; simp only [Bin, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
              constructor
              · rintro ⟨⟨_, hadj⟩, hpB⟩
                refine ⟨finProdFinEquiv.symm p, ⟨hpB, ?_⟩, Equiv.apply_symm_apply _ _⟩
                have hda : (finProdFinEquiv.symm p).1 ≠ a := fun h => by
                  have hc : (finProdFinEquiv.symm p).1 ≠ c := h ▸ Ne.symm hne_ca
                  have h3 := (hT_ne p c w hc).1 ▸ hadj.2.2
                  rw [h, T0.antisymm c a hca] at h3; cases h3
                have hdb : (finProdFinEquiv.symm p).1 ≠ b := fun h => by
                  have ha : (finProdFinEquiv.symm p).1 ≠ a := h ▸ Ne.symm hne_ab
                  have h1 := (hT_ne p a u ha).1 ▸ hadj.1
                  rw [h, T0.antisymm a b hab] at h1; cases h1
                have hdc : (finProdFinEquiv.symm p).1 ≠ c := fun h => by
                  have hb : (finProdFinEquiv.symm p).1 ≠ b := h ▸ Ne.symm hne_bc
                  have h2 := (hT_ne p b v hb).1 ▸ hadj.2.1
                  rw [h, T0.antisymm b c hbc] at h2; cases h2
                exact ⟨(hT_ne p a u hda).1 ▸ hadj.1, (hT_ne p b v hdb).1 ▸ hadj.2.1, (hT_ne p c w hdc).1 ▸ hadj.2.2⟩
              · rintro ⟨⟨d, t⟩, ⟨hdB, hda, hdb, hdc⟩, rfl⟩
                have hne1 : d ≠ a := fun h => by subst h; rw [T0.irrefl] at hda; cases hda
                have hne2 : d ≠ b := fun h => by subst h; rw [T0.irrefl] at hdb; cases hdb
                have hne3 : d ≠ c := fun h => by subst h; rw [T0.irrefl] at hdc; cases hdc
                exact ⟨⟨hB_in d hdB t, by simp [T, lexSubEqual, hne1, hne2, hne3, hda, hdb, hdc]⟩, by simpa using hdB⟩
            rw [hset, Finset.sum_image (fun _ _ _ _ h => finProdFinEquiv.injective h), Finset.sum_product]
            refine Finset.sum_congr rfl fun d hd => ?_
            have hval : ∀ t : Fin r,
                quicksortCycleProbOn T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w))
                  (S.filter fun z => T.adj (finProdFinEquiv (d, t)) z = true) =
                (1 / (r : ℝ)) * quicksortCycleProbOn T0 a b c (B.filter fun e => T0.adj d e = true) := fun t => by
              obtain ⟨hdB, hda, hdb, hdc⟩ := Finset.mem_filter.mp hd
              have hlt : (S.filter fun z => T.adj (finProdFinEquiv (d, t)) z = true).card < k := by
                rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.filter_subset _ _, fun heq => by
                    have hmemp := hB_in d hdB t; rw [← heq] at hmemp
                    have := (Finset.mem_filter.mp hmemp).2; rw [T.irrefl] at this; cases this⟩)
              refine ih _ hlt _ rfl (B.filter fun e => T0.adj d e = true)
                ⟨Finset.mem_filter.mpr ⟨hmemB.1, hda⟩, Finset.mem_filter.mpr ⟨hmemB.2.1, hdb⟩,
                  Finset.mem_filter.mpr ⟨hmemB.2.2, hdc⟩⟩ ?_ ?_
              · intro e he s
                obtain ⟨heB, hde⟩ := Finset.mem_filter.mp he
                have hne : d ≠ e := fun h => by subst h; rw [T0.irrefl] at hde; cases hde
                exact Finset.mem_filter.mpr ⟨hB_in e heB s, by simpa [T, lexSubEqual, hne] using hde⟩
              · intro q hq hqnot
                obtain ⟨hqS, hTdq⟩ := Finset.mem_filter.mp hq
                by_cases hqB : (finProdFinEquiv.symm q).1 ∈ B
                · have hqd : (finProdFinEquiv.symm q).1 = d := by
                    by_contra hne
                    have hT0dq : T0.adj d (finProdFinEquiv.symm q).1 = true := (hT_ne q d t hne).2 ▸ hTdq
                    exact hqnot (Finset.mem_filter.mpr ⟨hqB, hT0dq⟩)
                  left; intro e he; rw [hqd]; exact (Finset.mem_filter.mp he).2
                · rcases hExt q hqS hqB with h1 | h2
                  · left; intro e he; exact h1 e (Finset.mem_filter.mp he).1
                  · right; intro e he; exact h2 e (Finset.mem_filter.mp he).1
            rw [Finset.sum_congr rfl (fun t _ => hval t), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hrR]
          · have hf_eq : (S.filter (fun p => T.adj p (finProdFinEquiv (a, u)) = true ∧
                  T.adj p (finProdFinEquiv (b, v)) = true ∧ T.adj p (finProdFinEquiv (c, w)) = true)).filter
                  (fun p => ¬(finProdFinEquiv.symm p).1 ∈ B) =
                S_ext.filter (fun p => ∀ d ∈ B, T0.adj (finProdFinEquiv.symm p).1 d = true) := by
              ext p; simp only [S_ext, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hpS, hadj⟩, hnotB⟩
                refine ⟨⟨hpS, hnotB⟩, ?_⟩
                rcases hExt p hpS hnotB with hdom | hsub
                · exact hdom
                · have h1 := hsub a hmemB.1
                  have hne : (finProdFinEquiv.symm p).1 ≠ a := fun h => hnotB (h ▸ hmemB.1)
                  have h2 : T0.adj (finProdFinEquiv.symm p).1 a = true := (hT_ne p a u hne).1 ▸ hadj.1
                  rw [T0.antisymm _ _ h1] at h2; cases h2
              · rintro ⟨⟨hpS, hnotB⟩, hdom⟩
                have hne1 : (finProdFinEquiv.symm p).1 ≠ a := fun h => hnotB (h ▸ hmemB.1)
                have hne2 : (finProdFinEquiv.symm p).1 ≠ b := fun h => hnotB (h ▸ hmemB.2.1)
                have hne3 : (finProdFinEquiv.symm p).1 ≠ c := fun h => hnotB (h ▸ hmemB.2.2)
                exact ⟨⟨hpS, ⟨(hT_ne p a u hne1).1.symm ▸ hdom a hmemB.1,
                  (hT_ne p b v hne2).1.symm ▸ hdom b hmemB.2.1,
                  (hT_ne p c w hne3).1.symm ▸ hdom c hmemB.2.2⟩⟩, hnotB⟩
            rw [hf_eq]
            have hval : ∀ p ∈ S_ext.filter (fun p => ∀ d ∈ B, T0.adj (finProdFinEquiv.symm p).1 d = true),
                quicksortCycleProbOn T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w))
                  (S.filter fun z => T.adj p z = true) = (1 / (r : ℝ)) * quicksortCycleProbOn T0 a b c B := fun p hp => by
              obtain ⟨hpE, hdom⟩ := Finset.mem_filter.mp hp
              obtain ⟨hpS, hnotB⟩ := Finset.mem_filter.mp hpE
              have hlt : (S.filter fun z => T.adj p z = true).card < k := by
                rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.filter_subset _ _, fun heq => by
                    rw [← heq] at hpS; have := (Finset.mem_filter.mp hpS).2; rw [T.irrefl] at this; cases this⟩)
              refine ih _ hlt _ rfl B hmemB ?_ ?_
              · intro d hd t
                have hne : (finProdFinEquiv.symm p).1 ≠ d := fun h => hnotB (h ▸ hd)
                exact Finset.mem_filter.mpr ⟨hB_in d hd t, (hT_ne p d t hne).1.symm ▸ hdom d hd⟩
              · intro q hq hqnot; exact hExt q (Finset.mem_filter.mp hq).1 hqnot
            rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
        have hsum_out : (∑ p ∈ S.filter (fun p => T.adj (finProdFinEquiv (a, u)) p = true ∧
              T.adj (finProdFinEquiv (b, v)) p = true ∧ T.adj (finProdFinEquiv (c, w)) p = true),
              quicksortCycleProbOn T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w))
                (S.filter fun z => T.adj z p = true)) =
            (∑ d ∈ B.filter (fun d => T0.adj a d = true ∧ T0.adj b d = true ∧ T0.adj c d = true),
              quicksortCycleProbOn T0 a b c (B.filter fun e => T0.adj e d = true)) +
            ((S_ext.filter fun p => ∀ d ∈ B, T0.adj d (finProdFinEquiv.symm p).1 = true).card : ℝ) *
              ((1 / (r : ℝ)) * quicksortCycleProbOn T0 a b c B) := by
          rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => (finProdFinEquiv.symm p).1 ∈ B)]
          congr 1
          · set Bout := B.filter fun d => T0.adj a d = true ∧ T0.adj b d = true ∧ T0.adj c d = true
            have hset : (S.filter (fun p => T.adj (finProdFinEquiv (a, u)) p = true ∧
                  T.adj (finProdFinEquiv (b, v)) p = true ∧ T.adj (finProdFinEquiv (c, w)) p = true)).filter
                  (fun p => (finProdFinEquiv.symm p).1 ∈ B) =
                (Bout ×ˢ (Finset.univ : Finset (Fin r))).image finProdFinEquiv := by
              ext p; simp only [Bout, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
              constructor
              · rintro ⟨⟨_, hadj⟩, hpB⟩
                refine ⟨finProdFinEquiv.symm p, ⟨hpB, ?_⟩, Equiv.apply_symm_apply _ _⟩
                have hda : (finProdFinEquiv.symm p).1 ≠ a := fun h => by
                  have hb : (finProdFinEquiv.symm p).1 ≠ b := h ▸ hne_ab
                  have h2 := (hT_ne p b v hb).2 ▸ hadj.2.1
                  rw [h, T0.antisymm a b hab] at h2; cases h2
                have hdb : (finProdFinEquiv.symm p).1 ≠ b := fun h => by
                  have hc : (finProdFinEquiv.symm p).1 ≠ c := h ▸ hne_bc
                  have h3 := (hT_ne p c w hc).2 ▸ hadj.2.2
                  rw [h, T0.antisymm b c hbc] at h3; cases h3
                have hdc : (finProdFinEquiv.symm p).1 ≠ c := fun h => by
                  have ha : (finProdFinEquiv.symm p).1 ≠ a := h ▸ hne_ca
                  have h1 := (hT_ne p a u ha).2 ▸ hadj.1
                  rw [h, T0.antisymm c a hca] at h1; cases h1
                exact ⟨(hT_ne p a u hda).2 ▸ hadj.1, (hT_ne p b v hdb).2 ▸ hadj.2.1, (hT_ne p c w hdc).2 ▸ hadj.2.2⟩
              · rintro ⟨⟨d, t⟩, ⟨hdB, hda, hdb, hdc⟩, rfl⟩
                have hne1 : a ≠ d := fun h => by subst h; rw [T0.irrefl] at hda; cases hda
                have hne2 : b ≠ d := fun h => by subst h; rw [T0.irrefl] at hdb; cases hdb
                have hne3 : c ≠ d := fun h => by subst h; rw [T0.irrefl] at hdc; cases hdc
                exact ⟨⟨hB_in d hdB t, by simp [T, lexSubEqual, hne1, hne2, hne3, hda, hdb, hdc]⟩, by simpa using hdB⟩
            rw [hset, Finset.sum_image (fun _ _ _ _ h => finProdFinEquiv.injective h), Finset.sum_product]
            refine Finset.sum_congr rfl fun d hd => ?_
            have hval : ∀ t : Fin r,
                quicksortCycleProbOn T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w))
                  (S.filter fun z => T.adj z (finProdFinEquiv (d, t)) = true) =
                (1 / (r : ℝ)) * quicksortCycleProbOn T0 a b c (B.filter fun e => T0.adj e d = true) := fun t => by
              obtain ⟨hdB, hda, hdb, hdc⟩ := Finset.mem_filter.mp hd
              have hlt : (S.filter fun z => T.adj z (finProdFinEquiv (d, t)) = true).card < k := by
                rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.filter_subset _ _, fun heq => by
                    have hmemp := hB_in d hdB t; rw [← heq] at hmemp
                    have := (Finset.mem_filter.mp hmemp).2; rw [T.irrefl] at this; cases this⟩)
              refine ih _ hlt _ rfl (B.filter fun e => T0.adj e d = true)
                ⟨Finset.mem_filter.mpr ⟨hmemB.1, hda⟩, Finset.mem_filter.mpr ⟨hmemB.2.1, hdb⟩,
                  Finset.mem_filter.mpr ⟨hmemB.2.2, hdc⟩⟩ ?_ ?_
              · intro e he s
                obtain ⟨heB, hed⟩ := Finset.mem_filter.mp he
                have hne : e ≠ d := fun h => by subst h; rw [T0.irrefl] at hed; cases hed
                exact Finset.mem_filter.mpr ⟨hB_in e heB s, by simpa [T, lexSubEqual, hne] using hed⟩
              · intro q hq hqnot
                obtain ⟨hqS, hTqd⟩ := Finset.mem_filter.mp hq
                by_cases hqB : (finProdFinEquiv.symm q).1 ∈ B
                · have hqd : (finProdFinEquiv.symm q).1 = d := by
                    by_contra hne
                    have hT0qd : T0.adj (finProdFinEquiv.symm q).1 d = true := (hT_ne q d t hne).1 ▸ hTqd
                    exact hqnot (Finset.mem_filter.mpr ⟨hqB, hT0qd⟩)
                  right; intro e he; rw [hqd]; exact (Finset.mem_filter.mp he).2
                · rcases hExt q hqS hqB with h1 | h2
                  · left; intro e he; exact h1 e (Finset.mem_filter.mp he).1
                  · right; intro e he; exact h2 e (Finset.mem_filter.mp he).1
            rw [Finset.sum_congr rfl (fun t _ => hval t), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hrR]
          · have hf_eq : (S.filter (fun p => T.adj (finProdFinEquiv (a, u)) p = true ∧
                  T.adj (finProdFinEquiv (b, v)) p = true ∧ T.adj (finProdFinEquiv (c, w)) p = true)).filter
                  (fun p => ¬(finProdFinEquiv.symm p).1 ∈ B) =
                S_ext.filter (fun p => ∀ d ∈ B, T0.adj d (finProdFinEquiv.symm p).1 = true) := by
              ext p; simp only [S_ext, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hpS, hadj⟩, hnotB⟩
                refine ⟨⟨hpS, hnotB⟩, ?_⟩
                rcases hExt p hpS hnotB with hdom | hsub
                · have h1 := hdom a hmemB.1
                  have hne : (finProdFinEquiv.symm p).1 ≠ a := fun h => hnotB (h ▸ hmemB.1)
                  have h2 : T0.adj a (finProdFinEquiv.symm p).1 = true := (hT_ne p a u hne).2 ▸ hadj.1
                  rw [T0.antisymm _ _ h1] at h2; cases h2
                · exact hsub
              · rintro ⟨⟨hpS, hnotB⟩, hsub⟩
                have hne1 : (finProdFinEquiv.symm p).1 ≠ a := fun h => hnotB (h ▸ hmemB.1)
                have hne2 : (finProdFinEquiv.symm p).1 ≠ b := fun h => hnotB (h ▸ hmemB.2.1)
                have hne3 : (finProdFinEquiv.symm p).1 ≠ c := fun h => hnotB (h ▸ hmemB.2.2)
                exact ⟨⟨hpS, ⟨(hT_ne p a u hne1).2.symm ▸ hsub a hmemB.1,
                  (hT_ne p b v hne2).2.symm ▸ hsub b hmemB.2.1,
                  (hT_ne p c w hne3).2.symm ▸ hsub c hmemB.2.2⟩⟩, hnotB⟩
            rw [hf_eq]
            have hval : ∀ p ∈ S_ext.filter (fun p => ∀ d ∈ B, T0.adj d (finProdFinEquiv.symm p).1 = true),
                quicksortCycleProbOn T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w))
                  (S.filter fun z => T.adj z p = true) = (1 / (r : ℝ)) * quicksortCycleProbOn T0 a b c B := fun p hp => by
              obtain ⟨hpE, hsub⟩ := Finset.mem_filter.mp hp
              obtain ⟨hpS, hnotB⟩ := Finset.mem_filter.mp hpE
              have hlt : (S.filter fun z => T.adj z p = true).card < k := by
                rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.filter_subset _ _, fun heq => by
                    rw [← heq] at hpS; have := (Finset.mem_filter.mp hpS).2; rw [T.irrefl] at this; cases this⟩)
              refine ih _ hlt _ rfl B hmemB ?_ ?_
              · intro d hd t
                have hne : (finProdFinEquiv.symm p).1 ≠ d := fun h => hnotB (h ▸ hd)
                exact Finset.mem_filter.mpr ⟨hB_in d hd t, (hT_ne p d t hne).2.symm ▸ hsub d hd⟩
              · intro q hq hqnot; exact hExt q (Finset.mem_filter.mp hq).1 hqnot
            rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
        have hext_card : (S_ext.filter fun p => ∀ d ∈ B, T0.adj (finProdFinEquiv.symm p).1 d = true).card +
            (S_ext.filter fun p => ∀ d ∈ B, T0.adj d (finProdFinEquiv.symm p).1 = true).card = S_ext.card := by
          have hdj : Disjoint (S_ext.filter fun p => ∀ d ∈ B, T0.adj (finProdFinEquiv.symm p).1 d = true)
              (S_ext.filter fun p => ∀ d ∈ B, T0.adj d (finProdFinEquiv.symm p).1 = true) :=
            Finset.disjoint_left.mpr fun p h1 h2 => by
              have ha1 := (Finset.mem_filter.mp h1).2 a hmemB.1
              have ha2 := (Finset.mem_filter.mp h2).2 a hmemB.1
              rw [T0.antisymm _ _ ha1] at ha2; cases ha2
          rw [← Finset.card_union_of_disjoint hdj]
          congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hp
            rcases hExt p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2 with h1 | h2
            · exact Or.inl ⟨hp, h1⟩
            · exact Or.inr ⟨hp, h2⟩
        have hB_eq : (B.card : ℝ) * quicksortCycleProbOn T0 a b c B = 3 +
            (∑ d ∈ B.filter (fun d => T0.adj d a = true ∧ T0.adj d b = true ∧ T0.adj d c = true),
              quicksortCycleProbOn T0 a b c (B.filter fun e => T0.adj d e = true)) +
            (∑ d ∈ B.filter (fun d => T0.adj a d = true ∧ T0.adj b d = true ∧ T0.adj c d = true),
              quicksortCycleProbOn T0 a b c (B.filter fun e => T0.adj e d = true)) := by
          conv_lhs => rw [quicksortCycleProbOn_eq, ite_eq_left hmemB]
          have hne : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hB_pos)
          field_simp [hne]
        rw [hsum_in, hsum_out]
        have hS_pos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := Nat.mul_pos hB_pos hr; omega)
        have hSR : (S.card : ℝ) = (B.card : ℝ) * (r : ℝ) + (S_ext.card : ℝ) := by exact_mod_cast hS_card
        have hextR : ((S_ext.filter fun p => ∀ d ∈ B, T0.adj (finProdFinEquiv.symm p).1 d = true).card : ℝ) +
            ((S_ext.filter fun p => ∀ d ∈ B, T0.adj d (finProdFinEquiv.symm p).1 = true).card : ℝ) = (S_ext.card : ℝ) := by
          exact_mod_cast hext_card
        rw [div_mul_eq_mul_div, one_mul, div_eq_iff hS_pos]
        set qB := quicksortCycleProbOn T0 a b c B
        have hr_cancel : (B.card : ℝ) * (r : ℝ) * ((1 / (r : ℝ)) * qB) = (B.card : ℝ) * qB := by
          field_simp [ne_of_gt hrR]
        have hSr : (1 / (r : ℝ)) * qB * (S.card : ℝ) =
            (B.card : ℝ) * qB + (S_ext.card : ℝ) * ((1 / (r : ℝ)) * qB) := by
          rw [hSR]
          have hmul : (1 / (r : ℝ)) * qB * ((B.card : ℝ) * (r : ℝ) + (S_ext.card : ℝ)) =
              (B.card : ℝ) * (r : ℝ) * ((1 / (r : ℝ)) * qB) + (S_ext.card : ℝ) * ((1 / (r : ℝ)) * qB) := by ring
          linarith only [hmul, hr_cancel]
        have hextMul :
            ((S_ext.filter fun p => ∀ d ∈ B, T0.adj (finProdFinEquiv.symm p).1 d = true).card : ℝ) * ((1 / (r : ℝ)) * qB) +
            ((S_ext.filter fun p => ∀ d ∈ B, T0.adj d (finProdFinEquiv.symm p).1 = true).card : ℝ) * ((1 / (r : ℝ)) * qB) =
            (S_ext.card : ℝ) * ((1 / (r : ℝ)) * qB) := by rw [← add_mul, hextR]
        linarith only [hB_eq, hextMul, hSr]
    have hcross : ∀ (a b c : Fin m) (u v w : Fin r),
        T0.adj a b = true → T0.adj b c = true → T0.adj c a = true →
        quicksortCycleProb T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w)) =
        (1 / (r : ℝ)) * quicksortCycleProb T0 a b c := fun a b c u v w hab hbc hca =>
      hcross_gen a b c u v w hab hbc hca Finset.univ Finset.univ
        ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _⟩
        (fun _ _ _ => Finset.mem_univ _) (fun _ _ h => absurd (Finset.mem_univ _) h)
    -- 3. Exact arc-probability invariance on internal & cross-block arcs!
    have harc_in : ∀ (a : Fin m) (u v : Fin r), (Ts a).adj u v = true →
        quicksortArcProb T (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = quicksortArcProb (Ts a) u v := by
      intro a u v _
      unfold quicksortArcProb; congr 1
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun z _ => ?_
        have h1 : T.adj (finProdFinEquiv (a, v)) (finProdFinEquiv (a, z)) = (Ts a).adj v z := by simp [T, lexSubEqual]
        have h2 : T.adj (finProdFinEquiv (a, z)) (finProdFinEquiv (a, u)) = (Ts a).adj z u := by simp [T, lexSubEqual]
        rw [h1, h2, hin a u v z]
      · intro c _ hne; refine Finset.sum_eq_zero fun z _ => ?_
        simp only [T, lexSubEqual, Equiv.symm_apply_apply, hne, Ne.symm hne, ↓reduceIte, ite_eq_right_iff]
        rintro ⟨h1, h2⟩; rw [T0.antisymm a c h1] at h2; cases h2
      · intro h; exact absurd (Finset.mem_univ _) h
    have harc_out : ∀ (a b : Fin m) (u v : Fin r), T0.adj a b = true →
        quicksortArcProb T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = quicksortArcProb T0 a b := by
      intro a b u v hab
      have hne : a ≠ b := fun h => by subst h; rw [T0.irrefl] at hab; cases hab
      have hba : T0.adj b a = false := T0.antisymm a b hab
      unfold quicksortArcProb; congr 1
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hca : c = a
      · subst hca; simp [T, lexSubEqual, Ne.symm hne, hba, T0.irrefl]
      · by_cases hcb : c = b
        · subst hcb; simp [T, lexSubEqual, Ne.symm hne, hba, T0.irrefl]
        · have hadj1 : ∀ z : Fin r, T.adj (finProdFinEquiv (b, v)) (finProdFinEquiv (c, z)) = T0.adj b c := fun z => by
            simp [T, lexSubEqual, Ne.symm hcb]
          have hadj2 : ∀ z : Fin r, T.adj (finProdFinEquiv (c, z)) (finProdFinEquiv (a, u)) = T0.adj c a := fun z => by
            simp [T, lexSubEqual, hca]
          simp_rw [hadj1, hadj2]
          by_cases hc : T0.adj b c = true ∧ T0.adj c a = true
          · simp only [hc, and_self, ↓reduceIte]
            have hconst : ∀ z : Fin r,
                quicksortCycleProb T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) (finProdFinEquiv (c, z)) =
                (1 / (r : ℝ)) * quicksortCycleProb T0 a b c := fun z => hcross a b c u v z hab hc.1 hc.2
            rw [Finset.sum_congr rfl (fun z _ => hconst z), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hrR]
          · simp [hc]
    -- 4. Exact additivity of `quicksortSevenThirdsVal`!
    refine ⟨hin, hcross, harc_in, harc_out, ?_⟩
    unfold quicksortSevenThirdsVal
    have hcyc_sum : (∑ x : Fin (m * r), ∑ y : Fin (m * r), ∑ z : Fin (m * r),
          if T.adj x y = true ∧ T.adj y z = true ∧ T.adj z x = true then quicksortCycleProb T x y z else 0) =
        (r : ℝ) ^ 2 * (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
          if T0.adj a b = true ∧ T0.adj b c = true ∧ T0.adj c a = true then quicksortCycleProb T0 a b c else 0) +
        ∑ a : Fin m, ∑ u : Fin r, ∑ v : Fin r, ∑ w : Fin r,
          if (Ts a).adj u v = true ∧ (Ts a).adj v w = true ∧ (Ts a).adj w u = true then quicksortCycleProb (Ts a) u v w else 0 := by
      -- Reindex `(x, y, z)` through `finProdFinEquiv`: every 3-cycle in `T` has either `a = b = c` or pairwise distinct `a, b, c`!
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      have hre1 : ∀ a : Fin m, ∑ u : Fin r, ∑ y : Fin (m * r), ∑ z : Fin (m * r),
            (if T.adj (finProdFinEquiv (a, u)) y = true ∧ T.adj y z = true ∧ T.adj z (finProdFinEquiv (a, u)) = true then
              quicksortCycleProb T (finProdFinEquiv (a, u)) y z else 0) =
          ∑ b : Fin m, ∑ c : Fin m, ∑ u : Fin r, ∑ v : Fin r, ∑ w : Fin r,
            if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true ∧
              T.adj (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w)) = true ∧
              T.adj (finProdFinEquiv (c, w)) (finProdFinEquiv (a, u)) = true then
              quicksortCycleProb T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w)) else 0 := fun a => by
        have hstep1 : ∀ u : Fin r, ∑ y : Fin (m * r), ∑ z : Fin (m * r),
            (if T.adj (finProdFinEquiv (a, u)) y = true ∧ T.adj y z = true ∧ T.adj z (finProdFinEquiv (a, u)) = true then
              quicksortCycleProb T (finProdFinEquiv (a, u)) y z else 0) =
            ∑ b : Fin m, ∑ c : Fin m, ∑ v : Fin r, ∑ w : Fin r,
              if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true ∧
                T.adj (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w)) = true ∧
                T.adj (finProdFinEquiv (c, w)) (finProdFinEquiv (a, u)) = true then
                quicksortCycleProb T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w)) else 0 := fun u => by
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hinner : ∀ v : Fin r, ∑ z : Fin (m * r),
              (if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true ∧
                T.adj (finProdFinEquiv (b, v)) z = true ∧ T.adj z (finProdFinEquiv (a, u)) = true then
                quicksortCycleProb T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) z else 0) =
              ∑ c : Fin m, ∑ w : Fin r,
                if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true ∧
                  T.adj (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w)) = true ∧
                  T.adj (finProdFinEquiv (c, w)) (finProdFinEquiv (a, u)) = true then
                  quicksortCycleProb T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w)) else 0 := fun v => by
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          simp_rw [hinner]; exact Finset.sum_comm
        simp_rw [hstep1]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
      simp_rw [hre1]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      have hterm_bc : ∀ b c : Fin m,
          (∑ u : Fin r, ∑ v : Fin r, ∑ w : Fin r,
            if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true ∧
              T.adj (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w)) = true ∧
              T.adj (finProdFinEquiv (c, w)) (finProdFinEquiv (a, u)) = true then
              quicksortCycleProb T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w)) else 0) =
          (r : ℝ) ^ 2 * (if T0.adj a b = true ∧ T0.adj b c = true ∧ T0.adj c a = true then quicksortCycleProb T0 a b c else 0) +
          (if b = a ∧ c = a then ∑ u : Fin r, ∑ v : Fin r, ∑ w : Fin r,
            if (Ts a).adj u v = true ∧ (Ts a).adj v w = true ∧ (Ts a).adj w u = true then quicksortCycleProb (Ts a) u v w else 0 else 0) := by
        intro b c
        by_cases hba : b = a
        · subst hba
          by_cases hca : c = b
          · subst hca; simp only [T0.irrefl, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, and_self]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
            have h1 : T.adj (finProdFinEquiv (c, u)) (finProdFinEquiv (c, v)) = (Ts c).adj u v := by simp [T, lexSubEqual]
            have h2 : T.adj (finProdFinEquiv (c, v)) (finProdFinEquiv (c, w)) = (Ts c).adj v w := by simp [T, lexSubEqual]
            have h3 : T.adj (finProdFinEquiv (c, w)) (finProdFinEquiv (c, u)) = (Ts c).adj w u := by simp [T, lexSubEqual]
            rw [h1, h2, h3, hin c u v w]
          · simp only [T0.irrefl, Bool.false_eq_true, false_and, ↓reduceIte, mul_zero, hca, and_false, add_zero]
            refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => ?_
            simp only [T, lexSubEqual, Equiv.symm_apply_apply, ↓reduceIte, hca, Ne.symm hca, ite_eq_right_iff]
            rintro ⟨_, h1, h2⟩; rw [T0.antisymm _ _ h1] at h2; cases h2
        · by_cases hca : c = a
          · subst hca; simp only [T0.irrefl, Bool.false_eq_true, and_false, ↓reduceIte, mul_zero, hba, false_and, add_zero]
            refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => ?_
            simp only [T, lexSubEqual, Equiv.symm_apply_apply, ↓reduceIte, hba, Ne.symm hba, ite_eq_right_iff]
            rintro ⟨h1, h2, _⟩; rw [T0.antisymm _ _ h1] at h2; cases h2
          · by_cases hcb : c = b
            · subst hcb; simp only [T0.irrefl, Bool.false_eq_true, and_false, false_and, ↓reduceIte, mul_zero, hba, add_zero]
              refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => ?_
              simp only [T, lexSubEqual, Equiv.symm_apply_apply, ↓reduceIte, hba, Ne.symm hba, ite_eq_right_iff]
              rintro ⟨h1, _, h2⟩; rw [T0.antisymm _ _ h1] at h2; cases h2
            · simp only [hba, false_and, ↓reduceIte, add_zero]
              by_cases hcyc : T0.adj a b = true ∧ T0.adj b c = true ∧ T0.adj c a = true
              · simp only [hcyc, and_self, ↓reduceIte]
                have hconst : ∀ u v w : Fin r,
                    (if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true ∧
                      T.adj (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w)) = true ∧
                      T.adj (finProdFinEquiv (c, w)) (finProdFinEquiv (a, u)) = true then
                      quicksortCycleProb T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w)) else 0) =
                    (1 / (r : ℝ)) * quicksortCycleProb T0 a b c := fun u v w => by
                  have h1 : T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true := by
                    simpa [T, lexSubEqual, Ne.symm hba] using hcyc.1
                  have h2 : T.adj (finProdFinEquiv (b, v)) (finProdFinEquiv (c, w)) = true := by
                    simpa [T, lexSubEqual, Ne.symm hcb] using hcyc.2.1
                  have h3 : T.adj (finProdFinEquiv (c, w)) (finProdFinEquiv (a, u)) = true := by
                    simpa [T, lexSubEqual, hca] using hcyc.2.2
                  rw [ite_eq_left ⟨h1, h2, h3⟩]
                  exact hcross a b c u v w hcyc.1 hcyc.2.1 hcyc.2.2
                simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [ne_of_gt hrR]
              · simp only [hcyc, ↓reduceIte, mul_zero]
                refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => ?_
                simp [T, lexSubEqual, Ne.symm hba, Ne.symm hcb, hca, hcyc]
      simp_rw [hterm_bc, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hne; exact Finset.sum_eq_zero fun c _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hslack_sum : (∑ x : Fin (m * r), ∑ y : Fin (m * r),
          if T.adj x y = true then max (2 - 7 * quicksortArcProb T x y) 0 else 0) =
        (r : ℝ) ^ 2 * (∑ a : Fin m, ∑ b : Fin m, if T0.adj a b = true then max (2 - 7 * quicksortArcProb T0 a b) 0 else 0) +
        ∑ a : Fin m, ∑ u : Fin r, ∑ v : Fin r,
          if (Ts a).adj u v = true then max (2 - 7 * quicksortArcProb (Ts a) u v) 0 else 0 := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      have hre : ∀ a : Fin m, ∑ u : Fin r, ∑ y : Fin (m * r),
            (if T.adj (finProdFinEquiv (a, u)) y = true then max (2 - 7 * quicksortArcProb T (finProdFinEquiv (a, u)) y) 0 else 0) =
          ∑ b : Fin m, ∑ u : Fin r, ∑ v : Fin r,
            if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true then
              max (2 - 7 * quicksortArcProb T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v))) 0 else 0 := fun a => by
        have h1 : ∀ u : Fin r, ∑ y : Fin (m * r),
            (if T.adj (finProdFinEquiv (a, u)) y = true then max (2 - 7 * quicksortArcProb T (finProdFinEquiv (a, u)) y) 0 else 0) =
            ∑ b : Fin m, ∑ v : Fin r,
              if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true then
                max (2 - 7 * quicksortArcProb T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v))) 0 else 0 := fun u => by
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp_rw [h1]; exact Finset.sum_comm
      simp_rw [hre]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      have hterm_b : ∀ b : Fin m,
          (∑ u : Fin r, ∑ v : Fin r, if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true then
            max (2 - 7 * quicksortArcProb T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v))) 0 else 0) =
          (r : ℝ) ^ 2 * (if T0.adj a b = true then max (2 - 7 * quicksortArcProb T0 a b) 0 else 0) +
          (if b = a then ∑ u : Fin r, ∑ v : Fin r,
            if (Ts a).adj u v = true then max (2 - 7 * quicksortArcProb (Ts a) u v) 0 else 0 else 0) := fun b => by
        by_cases hba : b = a
        · subst hba; simp only [T0.irrefl, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          by_cases huv : (Ts b).adj u v = true
          · have hadj : T.adj (finProdFinEquiv (b, u)) (finProdFinEquiv (b, v)) = true := by simpa [T, lexSubEqual] using huv
            rw [ite_eq_left hadj, ite_eq_left huv, harc_in b u v huv]
          · have hadj : ¬T.adj (finProdFinEquiv (b, u)) (finProdFinEquiv (b, v)) = true := by simpa [T, lexSubEqual] using huv
            rw [ite_eq_right hadj, ite_eq_right huv]
        · simp only [hba, ↓reduceIte, add_zero]
          by_cases hab : T0.adj a b = true
          · rw [ite_eq_left hab]
            have hconst : ∀ u v : Fin r,
                (if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true then
                  max (2 - 7 * quicksortArcProb T (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v))) 0 else 0) =
                max (2 - 7 * quicksortArcProb T0 a b) 0 := fun u v => by
              have hadj : T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true := by
                simpa [T, lexSubEqual, Ne.symm hba] using hab
              rw [ite_eq_left hadj, harc_out a b u v hab]
            simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          · rw [ite_eq_right hab, mul_zero]
            refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
            have hadj : ¬T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true := by
              simpa [T, lexSubEqual, Ne.symm hba] using hab
            rw [ite_eq_right hadj]
      simp_rw [hterm_b, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a)]
    rw [hcyc_sum, hslack_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  · -- Universal weak duality for `quicksortSevenThirdsVal`: identical 15-line proof to `cyclicCoboundary_weak_duality`!
    intro n T x hx01 hEul hc3
    have hsum_cyc : ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
        (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then
          (7 / 3 : ℝ) * quicksortCycleProb T u v z * x u v else 0) ≤
        (7 / 9 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then quicksortCycleProb T u v z else 0) := by
      have hcyc1 : (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
            if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then
              (7 / 3 : ℝ) * quicksortCycleProb T u v z * x u v else 0) =
          ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
            if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then
              (7 / 3 : ℝ) * quicksortCycleProb T u v z * x v z else 0 := by
        calc ∑ u, ∑ v, ∑ z, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then (7 / 3 : ℝ) * quicksortCycleProb T u v z * x u v else 0)
            = ∑ u, ∑ z, ∑ v, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then (7 / 3 : ℝ) * quicksortCycleProb T u v z * x u v else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ z, ∑ u, ∑ v, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then (7 / 3 : ℝ) * quicksortCycleProb T u v z * x u v else 0) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
                by_cases h : T.adj z u = true ∧ T.adj u v = true ∧ T.adj v z = true
                · rw [ite_eq_left ⟨h.2.1, h.2.2, h.1⟩, ite_eq_left h]
                  unfold quicksortCycleProb; rw [hqs_cyc T z u v Finset.univ]
                · have h' : ¬(T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true) := fun hh => h ⟨hh.2.2, hh.1, hh.2.1⟩
                  simp [h, h']
      have hcyc2 : (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
            if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then
              (7 / 3 : ℝ) * quicksortCycleProb T u v z * x u v else 0) =
          ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
            if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then
              (7 / 3 : ℝ) * quicksortCycleProb T u v z * x z u else 0 := by
        calc ∑ u, ∑ v, ∑ z, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then (7 / 3 : ℝ) * quicksortCycleProb T u v z * x u v else 0)
            = ∑ v, ∑ u, ∑ z, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then (7 / 3 : ℝ) * quicksortCycleProb T u v z * x u v else 0) := Finset.sum_comm
          _ = ∑ v, ∑ z, ∑ u, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then (7 / 3 : ℝ) * quicksortCycleProb T u v z * x u v else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by
                by_cases h : T.adj v z = true ∧ T.adj z u = true ∧ T.adj u v = true
                · rw [ite_eq_left ⟨h.2.2, h.1, h.2.1⟩, ite_eq_left h]
                  unfold quicksortCycleProb; rw [hqs_cyc T v z u Finset.univ, hqs_cyc T z u v Finset.univ]
                · have h' : ¬(T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true) := fun hh => h ⟨hh.2.1, hh.2.2, hh.1⟩
                  simp [h, h']
      have h3 : 3 * ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then
            (7 / 3 : ℝ) * quicksortCycleProb T u v z * x u v else 0) =
          ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
            if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then
              (7 / 3 : ℝ) * quicksortCycleProb T u v z * (x u v + x v z + x z u) else 0 := by
        have : 3 * ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
            (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then
              (7 / 3 : ℝ) * quicksortCycleProb T u v z * x u v else 0) =
            (∑ u, ∑ v, ∑ z, if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then (7 / 3 : ℝ) * quicksortCycleProb T u v z * x u v else 0) +
            (∑ u, ∑ v, ∑ z, if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then (7 / 3 : ℝ) * quicksortCycleProb T u v z * x v z else 0) +
            (∑ u, ∑ v, ∑ z, if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then (7 / 3 : ℝ) * quicksortCycleProb T u v z * x z u else 0) := by
          linarith [hcyc1, hcyc2]
        rw [this, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      have hle : ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
            (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then
              (7 / 3 : ℝ) * quicksortCycleProb T u v z * (x u v + x v z + x z u) else 0) ≤
          (7 / 3 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
            if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then quicksortCycleProb T u v z else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z _ => ?_
        split_ifs with h
        · exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (hqs_nn T u v z Finset.univ)) (hc3 u v z h.1 h.2.1 h.2.2)
        · norm_num
      linarith
    have h7p : ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then 7 * quicksortArcProb T u v * x u v else 0) =
        ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then
            (7 / 3 : ℝ) * quicksortCycleProb T u v z * x u v else 0 := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : T.adj u v = true
      · simp only [huv, true_and, ↓reduceIte, quicksortArcProb]
        have hpull : 7 * ((1 / 3 : ℝ) * ∑ z : Fin n,
            if T.adj v z = true ∧ T.adj z u = true then quicksortCycleProb T u v z else 0) * x u v =
            ((7 / 3 : ℝ) * x u v) * ∑ z : Fin n,
              if T.adj v z = true ∧ T.adj z u = true then quicksortCycleProb T u v z else 0 := by ring
        rw [hpull, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      · simp [huv]
    have hstep : 2 * ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then x u v else 0) =
        (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (2 - 7 * quicksortArcProb T u v) * x u v else 0) +
        (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then 7 * quicksortArcProb T u v * x u v else 0) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    have hslack : ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then (2 - 7 * quicksortArcProb T u v) * x u v else 0) ≤
        ∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then max (2 - 7 * quicksortArcProb T u v) 0 else 0 := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      split_ifs with huv
      · have h01 := hx01 u v huv
        calc (2 - 7 * quicksortArcProb T u v) * x u v
            ≤ max (2 - 7 * quicksortArcProb T u v) 0 * x u v := mul_le_mul_of_nonneg_right (le_max_left _ _) h01.1
          _ ≤ max (2 - 7 * quicksortArcProb T u v) 0 * 1 := mul_le_mul_of_nonneg_left h01.2 (le_max_right _ _)
          _ = _ := mul_one _
      · exact le_rfl
    unfold quicksortSevenThirdsVal; linarith

end DATG.Capstone