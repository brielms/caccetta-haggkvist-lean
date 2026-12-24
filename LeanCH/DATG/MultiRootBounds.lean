/-
  LeanCH/DATG/MultiRootBounds.lean
  Wave 10 Strike #3 (`DATG v10-MR`, Lead `L18`) — Modular Leaf Module:
  - **`MR-1`:** All-`k` multi-radius geometric ball-expansion & return-avoidance
    (`mr1_strong_hall_circuit_upgrade`, `mr1_return_avoidance_allK`, killing the entire
    `C_{d(k-1)+1}^{1..d}` non-`QFree(k)` minimal tower!).
  - **`MR-2`:** Acyclic sink-tower floor (`mr2_acyclic_sink_tower_floor`), `m`-power digraph
    `QFree(q / m)` (`mr2_power_digraph_qfree`), all-divisor composite-ratio `m ∣ q` power-descent
    (`mr2_composite_divisor_descent`), and minimum out-degree floor (`mr2_oaiK_min_outdeg_floor`).
  - **`MR-5` (Jacobsthal & Quadratic Girth-Degree `OAI(k)` Floor):**
    Exact `r = 2` `QFree(4)` shell-Lyapunov floor (`mr5_qfree4_oai3_exact_floor`: `d_1 ≥ 9, n ≥ 39`),
    exact all-`r` Jacobsthal closed-form floor (`mr5_jacobsthal_qfree_2r_oai3_floor`),
    all-`k` quadratic girth-degree telescoping floor (`mr5_allK_quadratic_girth_degree_oaiK`),
    and crisp unconditional corollaries:
    - `qfree4_unweighted_oai3_closed_le_38` (closed for `n ≤ 38` and `Δ⁺ ≤ 8`),
    - `regular_CH4_closed_d_le_9` (unconditional Regular `CH(4)` for all `d ≤ 9`),
    - `regular_CH6_closed_d_le_4` (unconditional Regular `CH(6)` for all `d ≤ 4`),
    - `regular_CH8_closed_d_le_3` (unconditional Regular `CH(8)` for all `d ≤ 3`).
  - **`MR-6`:** Irredundant multi-root supermodular deficit (`mr6_supermodular_deficit`).

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.CayleyPBAndL03

open scoped BigOperators
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.16D. Multi-Root Return-Avoidance, Composite Power-Descent, Jacobsthal &
            Quadratic Girth-Degree `OAI(k)` Floors, and Supermodular Deficit
            (`Wave 10 Strike #3`)
    ========================================================================== -/

/-! ### Part 1 — `MR-1`: Strong-Hall Circuit Upgrade & Multi-Radius Return-Avoidance -/

/-- Closed `(r)`-ball operator `Φ_r(K) = K ∪ B_r^+(K)` (vertices reachable from `K` in `0..r` steps). -/
noncomputable def closedOutBall {n : ℕ} (D : OrientedDigraph n) (r : ℕ) (K : Finset (Fin n)) : Finset (Fin n) :=
  K ∪ relBallSet (fun a b => D.adj a b = true) r K

lemma closedOutBall_zero {n : ℕ} (D : OrientedDigraph n) (K : Finset (Fin n)) :
    closedOutBall D 0 K = K := by
  ext v; simp [closedOutBall, mem_relBallSet]

lemma closedOutBall_step_subset {n : ℕ} (D : OrientedDigraph n) (r : ℕ) (K : Finset (Fin n)) :
    closedOutBall D r K ∪ D.kOutImage (closedOutBall D r K) = closedOutBall D (r + 1) K := by
  ext v
  rw [D.kOutImage_eq_relImage]
  simp only [closedOutBall, Finset.mem_union, mem_relBallSet, mem_relImage, HasWalkRel_adj_iff]
  constructor
  · rintro ((hK | ⟨w, hw, t, h1, h2, hwk⟩) | ⟨u, (huK | ⟨w, hw, t, h1, h2, hwk⟩), huv⟩)
    · exact Or.inl hK
    · exact Or.inr ⟨w, hw, t, h1, by omega, hwk⟩
    · exact Or.inr ⟨u, huK, 1, le_rfl, by omega, ⟨v, huv, rfl⟩⟩
    · exact Or.inr ⟨w, hw, t + 1, by omega, by omega, D.hasWalk_trans hwk ⟨v, huv, rfl⟩⟩
  · rintro (hK | ⟨w, hw, t, h1, h2, hwk⟩)
    · exact Or.inl (Or.inl hK)
    · by_cases hle : t ≤ r
      · exact Or.inl (Or.inr ⟨w, hw, t, h1, hle, hwk⟩)
      · have hteq : t = r + 1 := by omega
        subst hteq
        have hsplit : ∀ (m : ℕ) (a b : Fin n), D.hasWalk (m + 1) a b →
            ∃ u : Fin n, D.hasWalk m a u ∧ D.adj u b = true := by
          intro m; induction m with
          | zero => intro a b ⟨u, hau, hub⟩; change u = b at hub; subst u; exact ⟨a, rfl, hau⟩
          | succ m ih => intro a b ⟨z, haz, hzb⟩; obtain ⟨u, hzu, hub⟩ := ih z b hzb; exact ⟨u, ⟨z, haz, hzu⟩, hub⟩
        obtain ⟨u, hwu, huv⟩ := hsplit r w v hwk
        cases r with
        | zero =>
            change w = u at hwu; subst u
            exact Or.inr ⟨w, Or.inl hw, huv⟩
        | succ r' =>
            exact Or.inr ⟨u, Or.inr ⟨w, hw, r' + 1, by omega, le_rfl, hwu⟩, huv⟩

lemma closedOutBall_outNbrs_subset {n : ℕ} (D : OrientedDigraph n) (r : ℕ) (u : Fin n)
    {K : Finset (Fin n)} (hK : K ⊆ D.outNbrs u) :
    closedOutBall D r K ⊆ D.kOutBall (r + 1) u := by
  intro v hv
  rcases Finset.mem_union.mp hv with hvK | hvb
  · have huv : D.adj u v = true := (Finset.mem_filter.mp (hK hvK)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff (r + 1) u v).mpr ⟨1, le_rfl, by omega, ⟨v, huv, rfl⟩⟩⟩
  · obtain ⟨w, hwK, t, h1, h2, hwk⟩ := mem_relBallSet.mp hvb
    have huw : D.adj u w = true := (Finset.mem_filter.mp (hK hwK)).2
    have hwk' := (HasWalkRel_adj_iff D t w v).mp hwk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff (r + 1) u v).mpr ⟨t + 1, by omega, by omega, ⟨w, huw, hwk'⟩⟩⟩

/-- **`MR-1(1)` & `MR-1(2)` (Strong-Connectivity `+2` Upgrade & Geometric Ball Expansion):**
    On a strongly connected, arc-minimal unweighted `OAI(k)` CE `D ∈ QFree(q)` (`q ≥ k ≥ 2`)
    satisfying `SubsetDeficitK k`, for every `u` and nonempty proper `K ⊂ O(u)`:
    1. `k * |N^+(K) \ K| ≥ (k - 1) * |K| + 2`;
    2. For all `t ∈ [1, k - 1]`,
       `|Φ_t(K) \ K| ≥ (1 - ((k - 1) / k)^t) * ((k - 1) * |K| + 2)`. -/
theorem mr1_strong_hall_circuit_upgrade {n q k : ℕ} (hk : 2 ≤ k) (hkq : k ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q)
    (hsc : ∀ a b : Fin n, ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t a b)
    (hce : ∀ w : Fin n, (D.kStrictBall k w).card < k * D.outDeg w)
    (hmin : ∀ D' : OrientedDigraph n, ¬D'.hasDirectedCycleLe k →
      (∀ w : Fin n, (D'.kStrictBall k w).card < k * D'.outDeg w) → arcCount D ≤ arcCount D')
    (hdef : SubsetDeficitK k D)
    (u : Fin n) (K : Finset (Fin n)) (hK_ne : K.Nonempty) (hK_ssub : K ⊂ D.outNbrs u) :
    ((k - 1 : ℕ) : ℝ) * (K.card : ℝ) + 2 ≤ (k : ℝ) * ((D.kOutImage K \ K).card : ℝ) ∧
    ∀ t : ℕ, 1 ≤ t → t ≤ k - 1 →
      (1 - (((k : ℝ) - 1) / (k : ℝ)) ^ t) * (((k : ℝ) - 1) * (K.card : ℝ) + 2) ≤
        ((closedOutBall D t K \ K).card : ℝ) := by
  have hfree_k : ¬D.hasDirectedCycleLe k := D.not_hasDirectedCycleLe_of_le hkq hfree
  have hhall := (minimal_oaiK_ce_hall_circuit hk D hfree_k hce hmin u K hK_ne hK_ssub).2.1
  have hSk_sub : closedOutBall D (k - 1) K ⊆ D.kOutBall k u := by
    have := closedOutBall_outNbrs_subset D (k - 1) u hK_ssub.1
    rwa [show k - 1 + 1 = k by omega] at this
  have hu_not_Sk : u ∉ closedOutBall D (k - 1) K := fun h =>
    D.self_not_mem_kOutBall hfree_k u (hSk_sub h)
  -- Strong connectivity forces an arc leaving `S_{k-1} = Φ_{k-1}(K)` to some `z ∉ S_{k-1}`!
  have hex_Dk : (D.kOutImage (closedOutBall D (k - 1) K) \ closedOutBall D (k - 1) K).Nonempty := by
    obtain ⟨w0, hw0⟩ := hK_ne
    obtain ⟨t, ht1, hwk⟩ := hsc w0 u
    have hexit : ∀ (m : ℕ) (a b : Fin n), a ∈ closedOutBall D (k - 1) K →
        b ∉ closedOutBall D (k - 1) K → D.hasWalk m a b →
        ∃ x ∈ closedOutBall D (k - 1) K, ∃ z ∉ closedOutBall D (k - 1) K, D.adj x z = true := by
      intro m; induction m with
      | zero => intro a b ha hb h; change a = b at h; subst h; exact False.elim (hb ha)
      | succ m ih =>
          intro a b ha hb ⟨z, haz, hzb⟩
          by_cases hz : z ∈ closedOutBall D (k - 1) K
          · exact ih z b hz hb hzb
          · exact ⟨a, ha, z, hz, haz⟩
    obtain ⟨x, hx, z, hz, hxz⟩ := hexit t w0 u (Finset.mem_union_left _ hw0) hu_not_Sk hwk
    exact ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hxz⟩, hz⟩⟩
  have hDk_pos : 1 ≤ (closedOutBall D k K \ closedOutBall D (k - 1) K).card := by
    have hsub : D.kOutImage (closedOutBall D (k - 1) K) \ closedOutBall D (k - 1) K ⊆
        closedOutBall D k K \ closedOutBall D (k - 1) K := fun z hz => by
      obtain ⟨hzI, hzN⟩ := Finset.mem_sdiff.mp hz
      refine Finset.mem_sdiff.mpr ⟨?_, hzN⟩
      rw [show k = (k - 1) + 1 by omega, ← closedOutBall_step_subset]
      exact Finset.mem_union_right _ hzI
    exact (Finset.card_pos.mpr hex_Dk).trans_le (Finset.card_le_card hsub)
  have hsub_mono : ∀ r1 r2 : ℕ, r1 ≤ r2 → closedOutBall D r1 K ⊆ closedOutBall D r2 K := by
    intro r1 r2 hle v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact Finset.mem_union_left _ h1
    · obtain ⟨w, hw, t, h1, h2', hwk⟩ := mem_relBallSet.mp h2
      exact Finset.mem_union_right _ (mem_relBallSet.mpr ⟨w, hw, t, h1, h2'.trans hle, hwk⟩)
  let b : ℕ → ℕ := fun t => (closedOutBall D t K \ K).card
  have hbk1 : (k - 1) * K.card ≤ b (k - 1) := by
    have hcard : (closedOutBall D (k - 1) K).card = K.card + b (k - 1) := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_left (s₁ := K)
        (s₂ := relBallSet (fun a b => D.adj a b = true) (k - 1) K))
      change b (k - 1) + K.card = (closedOutBall D (k - 1) K).card at h1; omega
    change k * K.card ≤ (closedOutBall D (k - 1) K).card at hhall
    have hmul : k * K.card = K.card + (k - 1) * K.card := by
      calc k * K.card = (1 + (k - 1)) * K.card := by congr 1; omega
        _ = K.card + (k - 1) * K.card := by ring
    omega
  -- Key recursion: `k * b (t + 1) - (k - 1) * b t ≥ (k - 1) * K.card + 2` for `t ≤ k - 2`!
  have hrec : ∀ t : ℕ, t ≤ k - 2 →
      (k - 1) * K.card + 2 + (k - 1) * b t ≤ k * b (t + 1) := by
    intro t ht
    let St := closedOutBall D t K
    have hSt_ne : St.Nonempty := hK_ne.mono Finset.subset_union_left
    have hSt_nu : St ≠ Finset.univ := fun heq =>
      hu_not_Sk (hsub_mono t (k - 1) (by omega) (by rw [show St = closedOutBall D t K from rfl] at heq; rw [heq]; exact Finset.mem_univ u))
    have hsd := hdef St hSt_ne hSt_nu
    have hE_eq : D.kOutImage St \ St = closedOutBall D (t + 1) K \ St := by
      ext v; rw [← closedOutBall_step_subset]
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    have hE_card : (D.kOutImage St \ St).card + b t = b (t + 1) := by
      rw [hE_eq]
      have h1 : closedOutBall D (t + 1) K \ St = (closedOutBall D (t + 1) K \ K) \ (St \ K) := by
        ext v; simp only [Finset.mem_sdiff]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun hK => h2 (Finset.mem_union_left _ hK)⟩, fun ⟨h3, _⟩ => h2 h3⟩,
          fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, fun hSt => h3 ⟨hSt, fun hK => by
            have := hSt; contradiction⟩⟩⟩
      have hsub_b : St \ K ⊆ closedOutBall D (t + 1) K \ K :=
        Finset.sdiff_subset_sdiff (hsub_mono t (t + 1) (by omega)) le_rfl
      have hcs := Finset.card_sdiff_add_card_eq_card hsub_b
      have heq_sd : (closedOutBall D (t + 1) K \ K) \ (St \ K) = closedOutBall D (t + 1) K \ St := by
        ext v; simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hv1, hvK⟩, hnot⟩
          exact ⟨hv1, fun hSt => hnot ⟨hSt, hvK⟩⟩
        · rintro ⟨hv1, hnot⟩
          exact ⟨⟨hv1, fun hK => hnot (Finset.mem_union_left _ hK)⟩, fun ⟨hSt, _⟩ => hnot hSt⟩
      rw [heq_sd] at hcs; exact hcs
    have hfar_sub : closedOutBall D k K \ closedOutBall D (t + 1) K ⊆
        D.kOutShellUnion k St \ D.kOutImage St := by
      intro v hv
      obtain ⟨hvk, hvt1⟩ := Finset.mem_sdiff.mp hv
      have hvK : v ∉ K := fun hK => hvt1 (Finset.mem_union_left _ hK)
      have hv_notI : v ∉ D.kOutImage St := fun hI =>
        hvt1 (by rw [← closedOutBall_step_subset]; exact Finset.mem_union_right _ hI)
      obtain ⟨w, hwK, len, hlen1, hlenk, hwk⟩ := mem_relBallSet.mp
        ((Finset.mem_union.mp hvk).resolve_left hvK)
      have hwk' := (HasWalkRel_adj_iff D len w v).mp hwk
      have hlen_gt : t + 1 < len := by
        by_contra hle; push Not at hle
        exact hvt1 (Finset.mem_union_right _ (mem_relBallSet.mpr ⟨w, hwK, len, hlen1, hle, hwk⟩))
      have hsplit : ∀ (a c : ℕ) (x y : Fin n), D.hasWalk (a + c) x y →
          ∃ z : Fin n, D.hasWalk a x z ∧ D.hasWalk c z y := by
        intro a; induction a with
        | zero => intro c x y h; exact ⟨x, rfl, by simpa using h⟩
        | succ a ih =>
            intro c x y h; rw [show a + 1 + c = (a + c) + 1 by omega] at h
            obtain ⟨p, hxp, hpy⟩ := h; obtain ⟨z, hpz, hzy⟩ := ih c p y hpy
            exact ⟨z, ⟨p, hxp, hpz⟩, hzy⟩
      obtain ⟨z, hwz, hzv⟩ := hsplit t (len - t) w v (by rwa [show t + (len - t) = len by omega])
      have hzSt : z ∈ St := by
        cases t with
        | zero => change w = z at hwz; subst z; exact Finset.mem_union_left _ hwK
        | succ t' => exact Finset.mem_union_right _ (mem_relBallSet.mpr
            ⟨w, hwK, t' + 1, by omega, le_rfl, (HasWalkRel_adj_iff D _ _ _).mpr hwz⟩)
      exact Finset.mem_sdiff.mpr ⟨by
        rw [D.kOutShellUnion_eq_relShellUnion]
        exact mem_relShellUnion.mpr ⟨z, hzSt, len - t, by omega, by omega,
          (HasWalkRel_adj_iff D _ _ _).mpr hzv⟩, hv_notI⟩
    have hfar_card : (closedOutBall D k K \ closedOutBall D (t + 1) K).card + b (t + 1) =
        b (k - 1) + (closedOutBall D k K \ closedOutBall D (k - 1) K).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (hsub_mono (t + 1) k (by omega) :
        closedOutBall D (t + 1) K ⊆ closedOutBall D k K)
      have h2 := Finset.card_sdiff_add_card_eq_card (hsub_mono (k - 1) k (by omega) :
        closedOutBall D (k - 1) K ⊆ closedOutBall D k K)
      have h3 := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_left (s₁ := K)
        (s₂ := relBallSet (fun a b => D.adj a b = true) (t + 1) K))
      have h4 := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_left (s₁ := K)
        (s₂ := relBallSet (fun a b => D.adj a b = true) (k - 1) K))
      change _ + (closedOutBall D (t + 1) K).card = (closedOutBall D k K).card at h1
      change _ + (closedOutBall D (k - 1) K).card = (closedOutBall D k K).card at h2
      change b (t + 1) + K.card = (closedOutBall D (t + 1) K).card at h3
      change b (k - 1) + K.card = (closedOutBall D (k - 1) K).card at h4
      omega
    have hfar_le := (Finset.card_le_card hfar_sub).trans_lt hsd
    have hmul_eq : (k - 1) * (b (t + 1) - b t) + b (t + 1) = k * b (t + 1) - (k - 1) * b t := by
      have hble : b t ≤ b (t + 1) := by omega
      have hmul_le : (k - 1) * b t ≤ k * b (t + 1) := Nat.mul_le_mul (by omega) hble
      have hsub1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have hz : (((k - 1) * (b (t + 1) - b t) + b (t + 1) : ℕ) : ℤ) =
          ((k * b (t + 1) - (k - 1) * b t : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hble, Nat.cast_sub hmul_le,
          Nat.cast_mul, Nat.cast_mul, hsub1]
        ring
      exact_mod_cast hz
    have hE_eq' : (D.kOutImage St \ St).card = b (t + 1) - b t := by omega
    rw [hE_eq'] at hfar_le
    omega
  have h1 : ((k - 1 : ℕ) : ℝ) * (K.card : ℝ) + 2 ≤ (k : ℝ) * ((D.kOutImage K \ K).card : ℝ) := by
    have hr := hrec 0 (by omega)
    have hb0 : b 0 = 0 := by dsimp [b]; rw [closedOutBall_zero]; simp
    have hb1 : b 1 = (D.kOutImage K \ K).card := by
      dsimp [b]; congr 1
      have h := closedOutBall_step_subset D 0 K
      rw [closedOutBall_zero] at h
      rw [← h]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    rw [hb0, hb1] at hr
    exact_mod_cast (by omega : (k - 1) * K.card + 2 ≤ k * (D.kOutImage K \ K).card)
  refine ⟨h1, ?_⟩
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  set C : ℝ := ((k : ℝ) - 1) * (K.card : ℝ) + 2
  have hC_nn : 0 ≤ C := by dsimp [C]; nlinarith [Nat.cast_nonneg (α := ℝ) K.card]
  have _ := hC_nn
  intro t ht1 htk
  induction t with
  | zero => omega
  | succ t ih =>
      have hr : C + ((k : ℝ) - 1) * (b t : ℝ) ≤ (k : ℝ) * (b (t + 1) : ℝ) := by
        have := hrec t (by omega)
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        have hR : ((k - 1 : ℕ) : ℝ) * (K.card : ℝ) + 2 + ((k - 1 : ℕ) : ℝ) * (b t : ℝ) ≤
            (k : ℝ) * (b (t + 1) : ℝ) := by exact_mod_cast this
        rwa [hcast] at hR
      cases t with
      | zero =>
          have hb0 : b 0 = 0 := by dsimp [b]; rw [closedOutBall_zero]; simp
          rw [hb0, Nat.cast_zero, mul_zero, add_zero] at hr
          have hgoal : (1 - (((k : ℝ) - 1) / (k : ℝ)) ^ 1) * C = C / (k : ℝ) := by
            field_simp [ne_of_gt hk_pos]; ring
          rw [hgoal]; exact (div_le_iff₀ hk_pos).mpr (by linarith)
      | succ t' =>
          have iht := ih (by omega) (by omega)
          have hdiv : C / (k : ℝ) + (((k : ℝ) - 1) / (k : ℝ)) * (b (t' + 1) : ℝ) ≤ (b (t' + 2) : ℝ) := by
            rw [div_mul_eq_mul_div, ← add_div, div_le_iff₀ hk_pos]
            linarith
          have hcalc : (1 - (((k : ℝ) - 1) / (k : ℝ)) ^ (t' + 2)) * C =
              C / (k : ℝ) + (((k : ℝ) - 1) / (k : ℝ)) *
                ((1 - (((k : ℝ) - 1) / (k : ℝ)) ^ (t' + 1)) * C) := by
            rw [pow_succ]; field_simp [ne_of_gt hk_pos]; ring
          have hcoef_nn : 0 ≤ ((k : ℝ) - 1) / (k : ℝ) := div_nonneg (by linarith) (le_of_lt hk_pos)
          calc (1 - (((k : ℝ) - 1) / (k : ℝ)) ^ (t' + 2)) * C
              = C / (k : ℝ) + (((k : ℝ) - 1) / (k : ℝ)) *
                  ((1 - (((k : ℝ) - 1) / (k : ℝ)) ^ (t' + 1)) * C) := hcalc
            _ ≤ C / (k : ℝ) + (((k : ℝ) - 1) / (k : ℝ)) * (b (t' + 1) : ℝ) := by
                  linarith [mul_le_mul_of_nonneg_left iht hcoef_nn]
            _ ≤ (b (t' + 2) : ℝ) := hdiv

/-- **`MR-1(3)` (Radius-`2` Return-Avoidance Law for All `q ≥ k ≥ 2`):**
    `(2k - 1) * d⁺(u) + k * |B_{q-2}^-(u)| ≤ k * n + k - 3` whenever `d⁺(u) ≥ 2`! -/
theorem mr1_return_avoidance_allK {n q k : ℕ} (hk : 2 ≤ k) (hkq : k ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q)
    (hsc : ∀ a b : Fin n, ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t a b)
    (hce : ∀ w : Fin n, (D.kStrictBall k w).card < k * D.outDeg w)
    (hmin : ∀ D' : OrientedDigraph n, ¬D'.hasDirectedCycleLe k →
      (∀ w : Fin n, (D'.kStrictBall k w).card < k * D'.outDeg w) → arcCount D ≤ arcCount D')
    (hdef : SubsetDeficitK k D)
    (u : Fin n) (hd2 : 2 ≤ D.outDeg u) :
    (2 * k - 1) * D.outDeg u + k * (D.kInBall (q - 2) u).card ≤ k * n + k - 3 := by
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by unfold OrientedDigraph.outDeg at hd2; omega : 0 < (D.outNbrs u).card)
  let K : Finset (Fin n) := (D.outNbrs u).erase v0
  have hK_card : K.card = D.outDeg u - 1 := Finset.card_erase_of_mem hv0
  have hK_ne : K.Nonempty := Finset.card_pos.mp (by omega)
  have hK_ssub : K ⊂ D.outNbrs u := Finset.erase_ssubset hv0
  have h1R := (mr1_strong_hall_circuit_upgrade hk hkq D hfree hsc hce hmin hdef u K hK_ne hK_ssub).1
  have h1 : (k - 1) * K.card + 2 ≤ k * (D.kOutImage K \ K).card := by exact_mod_cast h1R
  have hdisj_K : Disjoint K (D.kOutImage K \ K) := Finset.disjoint_sdiff
  have hsub_B2 : K ∪ (D.kOutImage K \ K) ⊆ D.kOutBall 2 u := by
    have h := closedOutBall_outNbrs_subset D 1 u hK_ssub.1
    rw [show (1 : ℕ) + 1 = 2 by omega] at h
    refine Finset.Subset.trans ?_ h
    intro v hv
    rcases Finset.mem_union.mp hv with hvK | hvI
    · exact Finset.mem_union_left _ hvK
    · have := (Finset.mem_sdiff.mp hvI).1
      rw [← closedOutBall_step_subset D 0 K, closedOutBall_zero]
      exact Finset.mem_union_right _ this
  have hB2_ge : K.card + (D.kOutImage K \ K).card ≤ (D.kOutBall 2 u).card := by
    rw [← Finset.card_union_of_disjoint hdisj_K]; exact Finset.card_le_card hsub_B2
  have hdisj_ret : Disjoint (insert u (D.kOutBall 2 u)) (D.kInBall (q - 2) u) :=
    Finset.disjoint_left.mpr fun w hw1 hw2 => by
      obtain ⟨t2, ht2_1, ht2_2, hwk2⟩ := (D.cumBall_eq_true_iff (q - 2) w u).mp (Finset.mem_filter.mp hw2).2
      rcases Finset.mem_insert.mp hw1 with rfl | hwb
      · exact hfree ⟨t2, ht2_1, by omega, w, hwk2⟩
      · obtain ⟨t1, ht1_1, ht1_2, hwk1⟩ := (D.cumBall_eq_true_iff 2 u w).mp (Finset.mem_filter.mp hwb).2
        exact hfree ⟨t1 + t2, by omega, by omega, u, D.hasWalk_trans hwk1 hwk2⟩
  have hu_not_B2 : u ∉ D.kOutBall 2 u := D.self_not_mem_kOutBall (D.not_hasDirectedCycleLe_of_le (by omega) hfree) u
  have htot : 1 + (D.kOutBall 2 u).card + (D.kInBall (q - 2) u).card ≤ n := by
    have hc := Finset.card_le_univ (insert u (D.kOutBall 2 u) ∪ D.kInBall (q - 2) u)
    rw [Finset.card_union_of_disjoint hdisj_ret, Finset.card_insert_of_notMem hu_not_B2,
      Fintype.card_fin] at hc
    omega
  have h2k_ineq : (2 * k - 1) * K.card + 2 ≤ k * (D.kOutBall 2 u).card := by
    have hmul : k * K.card + k * (D.kOutImage K \ K).card ≤ k * (D.kOutBall 2 u).card := by
      rw [← mul_add]; exact Nat.mul_le_mul_left k hB2_ge
    have hadd : (2 * k - 1) * K.card = k * K.card + (k - 1) * K.card := by
      rw [← add_mul]; congr 1; omega
    omega
  rw [hK_card] at h2k_ineq
  have hsub_d : (2 * k - 1) * (D.outDeg u - 1) + 2 = (2 * k - 1) * D.outDeg u + 3 - 2 * k := by
    have : (2 * k - 1) * D.outDeg u = (2 * k - 1) * (D.outDeg u - 1) + (2 * k - 1) := by
      conv_lhs => rw [show D.outDeg u = (D.outDeg u - 1) + 1 by omega, mul_add, mul_one]
    omega
  have hkn : k + k * (D.kOutBall 2 u).card + k * (D.kInBall (q - 2) u).card ≤ k * n := by
    have := Nat.mul_le_mul_left k htot
    linarith
  omega

/-- **`MR-1(4)` (Arithmetic Kill of the Minimal Non-`QFree(k)` Tower `C_{d(k-1)+1}^{1..d}`):**
    Exact violation margin `(d - 2)(k - 1) + 1 ≥ 1` at `q = k, n = d(k-1)+1, |B_{k-2}^-| = d(k-2)`. -/
lemma mr1_kills_minimal_non_qfree_tower {k d : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ d) :
    let n := d * (k - 1) + 1
    let bIn := d * (k - 2)
    ((2 * k - 1) * d + k * bIn : ℤ) - (k * n + k - 3) = ((d - 2 : ℕ) : ℤ) * (k - 1) + 1 ∧
    k * n + k - 3 < (2 * k - 1) * d + k * bIn := by
  intro n bIn
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
  have h2k1 : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
  have hd2 : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by omega
  have hid : ((2 * k - 1) * d + k * bIn : ℤ) - (k * n + k - 3) =
      ((d - 2 : ℕ) : ℤ) * (k - 1) + 1 := by
    dsimp [n, bIn]; rw [hk1, hk2, hd2]; ring
  refine ⟨hid, ?_⟩
  have hpos : (0 : ℤ) < ((d - 2 : ℕ) : ℤ) * ((k : ℤ) - 1) + 1 := by
    have : 0 ≤ ((d - 2 : ℕ) : ℤ) * ((k : ℤ) - 1) := mul_nonneg (Nat.cast_nonneg _) (by omega)
    linarith
  have hsub_kn : 3 ≤ k * n + k := by
    have : 1 ≤ n := by dsimp [n]; omega
    nlinarith
  have hz : ((k * n + k - 3 : ℕ) : ℤ) < (((2 * k - 1) * d + k * bIn : ℕ) : ℤ) := by
    rw [Nat.cast_sub hsub_kn]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2k1]
    linarith [hid, hpos]
  exact_mod_cast hz

/-! ### Part 2 — `MR-2`: Acyclic Sink-Tower Floor & All-Divisor Composite Power-Descent -/

/-- **`MR-2(1)` (Acyclic Sink-Tower Minimum-Degree Floor):**
    If `D ∈ QFree(q)`, `δ⁺(D) ≥ s ≥ 1`, `m ≥ 2`, and `(m - 1) * s ≤ q`, then
    `|B_m^+(u)| ≥ m * s` for every vertex `u`. -/
theorem mr2_acyclic_sink_tower_floor {n q s m : ℕ} (hs : 1 ≤ s) (hm : 2 ≤ m)
    (hms : (m - 1) * s ≤ q) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q)
    (hdeg : ∀ v : Fin n, s ≤ (D.outNbrs v).card) (u : Fin n) :
    m * s ≤ (D.kOutBall m u).card := by
  have hind : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      ∃ T : Finset (Fin n), T ⊆ D.kOutBall j u ∧ T.card = j * s := by
    intro j hj1 hjm
    induction j with
    | zero => omega
    | succ j ih =>
        cases j with
        | zero =>
            obtain ⟨T1, hsub, hcard⟩ := Finset.exists_subset_card_eq (hdeg u)
            refine ⟨T1, fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff 1 u w).mpr ⟨1, le_rfl, le_rfl,
                ⟨w, (Finset.mem_filter.mp (hsub hw)).2, rfl⟩⟩⟩, by simpa using hcard⟩
        | succ j' =>
            obtain ⟨T, hT_sub, hT_card⟩ := ih (by omega) (by omega)
            have hT_le_q : T.card ≤ q := by
              rw [hT_card]
              exact (Nat.mul_le_mul_right s (by omega : j' + 1 ≤ m - 1)).trans hms
            have hT_ne : T.Nonempty := Finset.card_pos.mp (by rw [hT_card]; nlinarith)
            -- `D[T]` has order `≤ q` and is `QFree(q)`, so it contains a sink `v* ∈ T`!
            have hsink : ∃ vStar ∈ T, ∀ w ∈ T, D.adj vStar w = false := by
              by_contra hno; push Not at hno
              obtain ⟨v0, hv0⟩ := hT_ne
              have hstep : ∀ t : ℕ, ∃ f : Fin (t + 1) → Fin n,
                  (∀ i, f i ∈ T) ∧ ∀ i : Fin t, D.adj (f i.castSucc) (f i.succ) = true := by
                intro t; induction t with
                | zero => exact ⟨fun _ => v0, fun _ => hv0, fun i => Fin.elim0 i⟩
                | succ t iht =>
                    obtain ⟨f, hfT, hfA⟩ := iht
                    obtain ⟨w, hwT, hfw⟩ := hno (f (Fin.last t)) (hfT _)
                    exact ⟨Fin.snoc f w,
                      fun i => Fin.lastCases (by simpa using hwT) (fun j => by simpa using hfT j) i,
                      fun i => Fin.lastCases (by
                        rw [show (Fin.last t).succ = Fin.last (t + 1) from rfl, Fin.snoc_last,
                          Fin.snoc_castSucc]; exact Bool.eq_true_of_not_eq_false hfw)
                        (fun j => by rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact hfA j) i⟩
              obtain ⟨f, hfT, hfA⟩ := hstep T.card
              have hnot_inj : ¬Function.Injective f := fun hinj => by
                have hc := Fintype.card_le_of_injective (fun i : Fin (T.card + 1) => (⟨f i, hfT i⟩ : T))
                  (fun a b h => hinj (congrArg Subtype.val h))
                simp [Fintype.card_fin] at hc
              unfold Function.Injective at hnot_inj; push Not at hnot_inj
              obtain ⟨i, j, hfij, hij⟩ := hnot_inj
              have hpath : ∀ (a b : ℕ) (hba : a ≤ b) (hb : b ≤ T.card),
                  D.hasWalk (b - a) (f ⟨a, by omega⟩) (f ⟨b, by omega⟩) := by
                intro a b hba hb
                induction hd : b - a generalizing a with
                | zero =>
                    have hba_eq : (⟨a, by omega⟩ : Fin (T.card + 1)) = ⟨b, by omega⟩ :=
                      Fin.ext (show a = b by omega)
                    rw [hba_eq]; rfl
                | succ k ihk => exact ⟨f ⟨a + 1, by omega⟩, hfA ⟨a, by omega⟩, ihk (a + 1) (by omega) (by omega)⟩
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
              · exact hfree ⟨j.val - i.val, by omega, by omega, f i, by
                  simpa [hfij] using hpath i.val j.val (by omega) (by omega)⟩
              · exact hfree ⟨i.val - j.val, by omega, by omega, f j, by
                  simpa [hfij] using hpath j.val i.val (by omega) (by omega)⟩
            obtain ⟨vStar, hvStarT, hvsink⟩ := hsink
            obtain ⟨O, hO_sub, hO_card⟩ := Finset.exists_subset_card_eq (hdeg vStar)
            have hdisj : Disjoint T O := Finset.disjoint_left.mpr fun w hwT hwO => by
              have := hvsink w hwT
              rw [(Finset.mem_filter.mp (hO_sub hwO)).2] at this; cases this
            refine ⟨T ∪ O, fun w hw => ?_, ?_⟩
            · rcases Finset.mem_union.mp hw with hwT | hwO
              · obtain ⟨t, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff (j' + 1) u w).mp
                  (Finset.mem_filter.mp (hT_sub hwT)).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (D.cumBall_eq_true_iff (j' + 2) u w).mpr ⟨t, h1, by omega, hwk⟩⟩
              · obtain ⟨t, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff (j' + 1) u vStar).mp
                  (Finset.mem_filter.mp (hT_sub hvStarT)).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (D.cumBall_eq_true_iff (j' + 2) u w).mpr
                    ⟨t + 1, by omega, by omega, D.hasWalk_trans hwk
                      ⟨w, (Finset.mem_filter.mp (hO_sub hwO)).2, rfl⟩⟩⟩
            · rw [Finset.card_union_of_disjoint hdisj, hT_card, hO_card]; ring
  obtain ⟨T, hsub, hcard⟩ := hind m (by omega) le_rfl
  rw [← hcard]; exact Finset.card_le_card hsub

/-- **`MR-2(2)` (Power Digraph `H_m(D)` Is `QFree(q / m)`):** -/
def OrientedDigraph.powerDigraph {n q m : ℕ} (D : OrientedDigraph n) (hm : 1 ≤ m) (hmq : 2 * m ≤ q)
    (hfree : ¬D.hasDirectedCycleLe q) : OrientedDigraph n where
  adj := fun u v => D.cumBall m u v
  irrefl := fun u => Bool.eq_false_iff.mpr fun hu => by
    obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff m u u).mp hu
    exact hfree ⟨t, h1, by omega, u, hw⟩
  antisymm := fun u v huv => Bool.eq_false_iff.mpr fun hvu => by
    obtain ⟨t1, h1, h2, hw1⟩ := (D.cumBall_eq_true_iff m u v).mp huv
    obtain ⟨t2, h3, h4, hw2⟩ := (D.cumBall_eq_true_iff m v u).mp hvu
    exact hfree ⟨t1 + t2, by omega, by omega, u, D.hasWalk_trans hw1 hw2⟩

theorem mr2_power_digraph_qfree {n q m : ℕ} (hm : 1 ≤ m) (hmq : 2 * m ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q) :
    ¬(D.powerDigraph hm hmq hfree).hasDirectedCycleLe (q / m) := by
  have hexpand : ∀ (L : ℕ) (u v : Fin n),
      (D.powerDigraph hm hmq hfree).hasWalk L u v →
      ∃ t : ℕ, L ≤ t ∧ t ≤ L * m ∧ D.hasWalk t u v := by
    intro L; induction L with
    | zero => intro u v h; subst h; exact ⟨0, le_rfl, by simp, rfl⟩
    | succ L ih =>
        intro u v ⟨w, huw, hwv⟩
        obtain ⟨t1, ht1_1, ht1_2, hw1⟩ := (D.cumBall_eq_true_iff m u w).mp huw
        obtain ⟨t2, ht2_1, ht2_2, hw2⟩ := ih w v hwv
        exact ⟨t1 + t2, by omega, by nlinarith, D.hasWalk_trans hw1 hw2⟩
  rintro ⟨L, hL1, hLq, u, hu⟩
  obtain ⟨t, ht1, ht2, hw⟩ := hexpand L u u hu
  have hle : L * m ≤ q := (Nat.mul_le_mul_right m hLq).trans (Nat.div_mul_le_self q m)
  exact hfree ⟨t, by omega, by omega, u, hw⟩

/-- **`MR-2(2)` (All-Divisor Composite-Ratio `m ∣ q` Power-Descent):**
    Whenever `m ∣ q`, `2 ≤ m`, `2 * m ≤ q`, and `(m - 1) * s ≤ q`, `CH(q / m)` at `(m * s, q / m)`
    implies `CH(q)` at `(s, q)` — i.e., `q * s < n`! -/
theorem mr2_composite_divisor_descent {n q s m : ℕ} (hs : 1 ≤ s) (hm : 2 ≤ m)
    (hdvd : m ∣ q) (hmq : 2 * m ≤ q) (hms : (m - 1) * s ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q)
    (hdeg : ∀ v : Fin n, s ≤ (D.outNbrs v).card)
    (hCH_sub : ∀ (E : OrientedDigraph n), (∀ v : Fin n, m * s ≤ (E.outNbrs v).card) →
      n ≤ (q / m) * (m * s) → E.hasDirectedCycleLe (q / m)) :
    q * s < n := by
  by_contra hle; push Not at hle
  have hHm_free := mr2_power_digraph_qfree (by omega) hmq D hfree
  have hHm_deg : ∀ v : Fin n, m * s ≤ ((D.powerDigraph (by omega) hmq hfree).outNbrs v).card :=
    fun v => mr2_acyclic_sink_tower_floor hs hm hms D hfree hdeg v
  have hmul_eq : (q / m) * (m * s) = q * s := by
    rw [← mul_assoc, Nat.div_mul_cancel hdvd]
  exact hHm_free (hCH_sub (D.powerDigraph (by omega) hmq hfree) hHm_deg (by omega))

/-- Clean composite-ratio descent directly from `LiteralAllQCH (q / m)`! -/
theorem mr2_composite_divisor_descent_of_literalAllQCH {q m : ℕ} (hm : 2 ≤ m)
    (hdvd : m ∣ q) (hmq : 2 * m ≤ q) (hCH : LiteralAllQCH (q / m))
    {n s : ℕ} (hn : 0 < n) (hs : 1 ≤ s) (hms : (m - 1) * s ≤ q)
    (hqs : n ≤ q * s) (D : OrientedDigraph n) (hdeg : ∀ v : Fin n, s ≤ (D.outNbrs v).card) :
    D.hasDirectedCycleLe q := by
  by_contra hfree
  let Hm := D.powerDigraph (by omega) hmq hfree
  have hHm_free := mr2_power_digraph_qfree (by omega) hmq D hfree
  have hHm_deg : ∀ v : Fin n, n ≤ (q / m) * Hm.outDeg v := fun v => by
    have hd := mr2_acyclic_sink_tower_floor hs hm hms D hfree hdeg v
    have hmul : (q / m) * (m * s) = q * s := by rw [← mul_assoc, Nat.div_mul_cancel hdvd]
    have hle1 : (q / m) * (m * s) ≤ (q / m) * Hm.outDeg v := Nat.mul_le_mul_left _ hd
    omega
  exact hHm_free (hCH n hn Hm hHm_deg)

/-- **`MR-2(3)` (Minimum Out-Degree Floor on Unweighted `OAI(k)` CEs in `QFree(q)`):**
    `q / (k - 1) + 1 ≤ d⁺(u)` for every vertex `u`. -/
theorem mr2_oaiK_min_outdeg_floor {n q k : ℕ} (hk : 2 ≤ k) (hkq : k ≤ q) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe q)
    (hce : ∀ w : Fin n, (D.kStrictBall k w).card < k * D.outDeg w)
    (u : Fin n) (hmin_deg : ∀ v : Fin n, D.outDeg u ≤ D.outDeg v) :
    q / (k - 1) + 1 ≤ D.outDeg u := by
  by_contra hlt; push Not at hlt
  have hle : (k - 1) * D.outDeg u ≤ q := by
    have h1 : D.outDeg u ≤ q / (k - 1) := by omega
    calc (k - 1) * D.outDeg u ≤ (k - 1) * (q / (k - 1)) := Nat.mul_le_mul_left _ h1
      _ ≤ q := Nat.mul_div_le q (k - 1)
  by_cases h0 : D.outDeg u = 0
  · have := hce u; rw [h0] at this; omega
  · have hfloor := mr2_acyclic_sink_tower_floor (by omega : 1 ≤ D.outDeg u) hk hle D hfree hmin_deg u
    have hfree_k : ¬D.hasDirectedCycleLe k := D.not_hasDirectedCycleLe_of_le hkq hfree
    have hbad := hce u
    rw [D.kStrictBall_eq_kOutBall hfree_k] at hbad
    omega

/-! ### Part 3 — `MR-5`: Exact Jacobsthal & All-`k` Quadratic Girth-Degree `OAI(k)` Floors -/

/-- Exact shell-size lower bound on a strongly connected `QFree(2r)` digraph:
    every shell `D_1(u), ..., D_{2r}(u)` is nonempty! -/
lemma qfree2r_shells_nonempty {n r : ℕ} (hr : 1 ≤ r) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe (2 * r))
    (hsc : ∀ a b : Fin n, ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t a b) (u : Fin n) :
    ∀ t : ℕ, 1 ≤ t → t ≤ 2 * r → (D.distOutShell t u).Nonempty := by
  have _ := hr
  obtain ⟨t0, ht0_1, hcyc⟩ := hsc u u
  -- Pick `w ∈ I(u)` (exists from `hsc u u`): `dist(u, w) ≥ 2 * r`!
  have hlast_in : ∀ (m : ℕ) (a b : Fin n), D.hasWalk (m + 1) a b →
      ∃ w : Fin n, D.hasWalk m a w ∧ D.adj w b = true := by
    intro m; induction m with
    | zero => intro a b ⟨w, haw, hwb⟩; change w = b at hwb; subst w; exact ⟨a, rfl, haw⟩
    | succ m ih => intro a b ⟨z, haz, hzb⟩; obtain ⟨w, hzw, hwb⟩ := ih z b hzb; exact ⟨w, ⟨z, haz, hzw⟩, hwb⟩
  obtain ⟨w, huw, hwu⟩ := hlast_in (t0 - 1) u u (by rwa [show t0 - 1 + 1 = t0 by omega])
  have hw_reach : ∃ t, 1 ≤ t ∧ D.hasWalk t u w := by
    cases ht0 : t0 - 1 with
    | zero => rw [ht0] at huw; change u = w at huw; subst w; rw [D.irrefl] at hwu; cases hwu
    | succ m' => rw [ht0] at huw; exact ⟨m' + 1, by omega, huw⟩
  classical
  let dw := Nat.find hw_reach
  have ⟨hdw1, hdw_walk⟩ := Nat.find_spec hw_reach
  have hdw_ge : 2 * r ≤ dw := by
    by_contra hlt; push Not at hlt
    exact hfree ⟨dw + 1, by omega, by omega, u, D.hasWalk_trans hdw_walk ⟨u, hwu, rfl⟩⟩
  -- Take a vertex at step `t` along a shortest walk of length `dw` from `u` to `w`!
  have hprefix : ∀ (a c : ℕ) (x y : Fin n), D.hasWalk (a + c) x y →
      ∃ z : Fin n, D.hasWalk a x z ∧ D.hasWalk c z y := by
    intro a; induction a with
    | zero => intro c x y h; exact ⟨x, rfl, by simpa using h⟩
    | succ a ih =>
        intro c x y h; rw [show a + 1 + c = (a + c) + 1 by omega] at h
        obtain ⟨p, hxp, hpy⟩ := h; obtain ⟨z, hpz, hzy⟩ := ih c p y hpy
        exact ⟨z, ⟨p, hxp, hpz⟩, hzy⟩
  intro t ht1 htr
  obtain ⟨z, huz, hzw⟩ := hprefix t (dw - t) u w (by rwa [show t + (dw - t) = dw by omega])
  refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (D.distStratum_eq_true_iff t u z).mpr ⟨huz, fun a ha hwa => ?_⟩⟩⟩
  cases a with
  | zero =>
      change u = z at hwa; subst z
      by_cases heq : dw = t
      · have h0 : D.hasWalk 0 u w := by simpa [heq] using hzw
        change u = w at h0; subst w; rw [D.irrefl] at hwu; cases hwu
      · exact Nat.find_min hw_reach (by omega : dw - t < dw) ⟨by omega, hzw⟩
  | succ a' =>
      exact Nat.find_min hw_reach (by omega : a' + 1 + (dw - t) < dw)
        ⟨by omega, D.hasWalk_trans hwa hzw⟩

/-- Shell-gap inequality for `QFree(2r)` minimal `OAI(k)` CEs (reusing `P30` and adding the
    `u_0`-return / `D_{2r+1}` `+1` boost on the final `k - 2` shells `t ∈ [2r - k + 2, 2r - 1]`)! -/
theorem mr5_shell_lyapunov_step_allK {n r k : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k) (hk2r : k ≤ 2 * r)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe (2 * r))
    (hsc : ∀ a b : Fin n, ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t a b)
    (hce : ∀ w : Fin n, (D.kStrictBall k w).card < k * D.outDeg w)
    (hdef : SubsetDeficitK k D) (u0 : Fin n) :
    let d : ℕ → ℤ := fun t => if t ≤ 2 * r then (D.distOutShell t u0).card else 0
    let Q : ℕ → ℤ := fun t => ∑ j ∈ Finset.range (k - 1), ((k - 1 - j : ℕ) : ℤ) * d (t + j)
    (∀ t : ℕ, 1 ≤ t → t ≤ 2 * r → 1 ≤ d t) ∧
    (∀ t : ℕ, 1 ≤ t → t ≤ 2 * r - 1 → 1 ≤ Q t - Q (t + 1)) ∧
    (∀ t : ℕ, 2 * r - k + 2 ≤ t → t ≤ 2 * r - 1 →
      1 + max 1 ((D.distOutShell (2 * r + 1) u0).card : ℤ) ≤ Q t - Q (t + 1)) ∧
    (1 + ∑ t ∈ Finset.Icc 1 (2 * r), d t ≤ (n : ℤ)) := by
  intro d Q
  have hfree_k : ¬D.hasDirectedCycleLe k := D.not_hasDirectedCycleLe_of_le hk2r hfree
  have hshells_ne : ∀ t, 1 ≤ t → t ≤ 2 * r → 1 ≤ d t := fun t ht1 htr => by
    simp only [d, htr, ↓reduceIte]
    exact_mod_cast Finset.card_pos.mpr (qfree2r_shells_nonempty (by omega) D hfree hsc u0 t ht1 htr)
  have hdisj_shells : ∀ t1 t2 : ℕ, t1 ≠ t2 → Disjoint (D.distOutShell t1 u0) (D.distOutShell t2 u0) :=
    fun t1 t2 hne => Finset.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨hw1, hm1⟩ := (D.distStratum_eq_true_iff t1 u0 v).mp (Finset.mem_filter.mp h1).2
      obtain ⟨hw2, hm2⟩ := (D.distStratum_eq_true_iff t2 u0 v).mp (Finset.mem_filter.mp h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hm2 t1 hlt hw1
      · exact hm1 t2 hgt hw2
  have hu0_not_shell : ∀ t : ℕ, 1 ≤ t → t ≤ 2 * r → u0 ∉ D.distOutShell t u0 := fun t ht1 htr h => by
    obtain ⟨hw, _⟩ := (D.distStratum_eq_true_iff t u0 u0).mp (Finset.mem_filter.mp h).2
    exact hfree ⟨t, ht1, htr, u0, hw⟩
  -- `Q t - Q (t + 1) = (k - 1) * d t - ∑_{j=1}^{k-1} d (t + j)`.
  have hQ_diff : ∀ t : ℕ,
      Q t - Q (t + 1) = ((k - 1 : ℕ) : ℤ) * d t - ∑ j ∈ Finset.Icc 1 (k - 1), d (t + j) := by
    intro t
    have hrec : ∀ m : ℕ, 1 ≤ m →
        (∑ j ∈ Finset.range m, ((m - j : ℕ) : ℤ) * d (t + j)) -
        (∑ j ∈ Finset.range m, ((m - j : ℕ) : ℤ) * d (t + 1 + j)) =
        (m : ℤ) * d t - ∑ j ∈ Finset.Icc 1 m, d (t + j) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
          cases m with
          | zero => simp
          | succ m' =>
              have hstep : ∀ s : ℕ,
                  ∑ j ∈ Finset.range (m' + 2), ((m' + 2 - j : ℕ) : ℤ) * d (s + j) =
                  (∑ j ∈ Finset.range (m' + 1), ((m' + 1 - j : ℕ) : ℤ) * d (s + j)) +
                  ∑ j ∈ Finset.range (m' + 2), d (s + j) := fun s => by
                rw [Finset.sum_range_succ, Finset.sum_range_succ _ (m' + 1)]
                have hc : ∀ j ∈ Finset.range (m' + 1),
                    ((m' + 2 - j : ℕ) : ℤ) * d (s + j) =
                    ((m' + 1 - j : ℕ) : ℤ) * d (s + j) + d (s + j) := fun j hj => by
                  have := Finset.mem_range.mp hj
                  have : ((m' + 2 - j : ℕ) : ℤ) = ((m' + 1 - j : ℕ) : ℤ) + 1 := by omega
                  rw [this]; ring
                rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib]
                simp only [show m' + 2 - (m' + 1) = 1 by omega, Nat.cast_one, one_mul]; ring
              rw [hstep t, hstep (t + 1)]
              have hih := ih (by omega)
              have htele : (∑ j ∈ Finset.range (m' + 2), d (t + j)) -
                  (∑ j ∈ Finset.range (m' + 2), d (t + 1 + j)) =
                  d t - d (t + (m' + 2)) := by
                have hshift : ∑ j ∈ Finset.range (m' + 2), d (t + 1 + j) =
                    ∑ j ∈ Finset.range (m' + 2), d (t + (j + 1)) :=
                  Finset.sum_congr rfl fun j _ => by congr 1; omega
                rw [hshift]
                have ht : ∀ N : ℕ, (∑ j ∈ Finset.range N, d (t + j)) -
                    (∑ j ∈ Finset.range N, d (t + (j + 1))) = d t - d (t + N) := fun N => by
                  induction N with
                  | zero => simp
                  | succ N ihN => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
                exact ht (m' + 2)
              have hIcc : ∑ j ∈ Finset.Icc 1 (m' + 2), d (t + j) =
                  (∑ j ∈ Finset.Icc 1 (m' + 1), d (t + j)) + d (t + (m' + 2)) := by
                rw [show Finset.Icc 1 (m' + 2) = insert (m' + 2) (Finset.Icc 1 (m' + 1)) by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                  Finset.sum_insert (by simp)]
                ring
              push_cast at hih ⊢; linarith
    exact hrec (k - 1) (by omega)
  have hprefix : ∀ (a c : ℕ) (x y : Fin n), D.hasWalk (a + c) x y →
      ∃ z : Fin n, D.hasWalk a x z ∧ D.hasWalk c z y := by
    intro a; induction a with
    | zero => intro c x y h; exact ⟨x, rfl, by simpa using h⟩
    | succ a ih =>
        intro c x y h; rw [show a + 1 + c = (a + c) + 1 by omega] at h
        obtain ⟨p, hxp, hpy⟩ := h; obtain ⟨z, hpz, hzy⟩ := ih c p y hpy
        exact ⟨z, ⟨p, hxp, hpz⟩, hzy⟩
  have hSt_diff : ∀ t : ℕ, 1 ≤ t → t ≤ 2 * r - 1 →
      let extra : ℤ := if 2 * r - k + 2 ≤ t then max 1 ((D.distOutShell (2 * r + 1) u0).card : ℤ) else 0
      1 + extra ≤ ((k - 1 : ℕ) : ℤ) * d t - ∑ j ∈ Finset.Icc 1 (k - 1), d (t + j) := by
    intro t ht1 htr extra
    have hD1_eq : D.distOutShell 1 u0 = D.outNbrs u0 := by
      ext v; simp only [OrientedDigraph.distOutShell, OrientedDigraph.outNbrs,
        Finset.mem_filter, Finset.mem_univ, true_and, D.distStratum_eq_true_iff]
      constructor
      · rintro ⟨⟨w, huw, hwv⟩, _⟩; change w = v at hwv; rwa [← hwv]
      · intro h; refine ⟨⟨v, h, rfl⟩, fun a ha hwa => ?_⟩
        cases a with
        | zero => change u0 = v at hwa; subst v; rw [D.irrefl] at h; cases h
        | succ _ => omega
    have hshell_sub_ball : ∀ (s : ℕ), 1 ≤ s → s ≤ k → D.distOutShell s u0 ⊆ D.kOutBall k u0 :=
      fun s hs1 hsk v hv => by
        obtain ⟨hw, _⟩ := (D.distStratum_eq_true_iff s u0 v).mp (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff k u0 v).mpr ⟨s, hs1, hsk, hw⟩⟩
    by_cases ht_eq1 : t = 1
    · subst ht_eq1
      have hbad := hce u0; rw [D.kStrictBall_eq_kOutBall hfree_k] at hbad
      have hbiU_card : ∑ j ∈ Finset.Icc 1 (k - 1), d (1 + j) =
          ((Finset.biUnion (Finset.Icc 1 (k - 1)) fun j => D.distOutShell (1 + j) u0).card : ℤ) := by
        rw [Finset.card_biUnion (fun i _ j _ hne => hdisj_shells _ _ (by omega)), Nat.cast_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hle : 1 + j ≤ 2 * r := by have := (Finset.mem_Icc.mp hj).2; omega
        simp [d, hle]
      have hsub1 : D.distOutShell 1 u0 ∪
          Finset.biUnion (Finset.Icc 1 (k - 1)) (fun j => D.distOutShell (1 + j) u0) ⊆ D.kOutBall k u0 := by
        intro v hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · exact hshell_sub_ball 1 le_rfl (by omega) h1
        · obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp h2
          exact hshell_sub_ball (1 + j) (by omega) (by have := (Finset.mem_Icc.mp hj).2; omega) hvj
      have hdisj1 : Disjoint (D.distOutShell 1 u0)
          (Finset.biUnion (Finset.Icc 1 (k - 1)) fun j => D.distOutShell (1 + j) u0) :=
        Finset.disjoint_left.mpr fun v hv1 hv2 => by
          obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hv2
          exact Finset.disjoint_left.mp (hdisj_shells 1 (1 + j) (by have := (Finset.mem_Icc.mp hj).1; omega)) hv1 hvj
      have hc := Finset.card_le_card hsub1
      rw [Finset.card_union_of_disjoint hdisj1, hD1_eq] at hc
      have hno_extra : ¬(2 * r - k + 2 ≤ 1) := by omega
      have hd1 : d 1 = (D.outDeg u0 : ℤ) := by simp [d, hD1_eq, OrientedDigraph.outDeg, show 1 ≤ 2 * r by omega]
      simp only [extra, hno_extra, ↓reduceIte, add_zero, hd1, hbiU_card]
      have hbadZ : ((D.kOutBall k u0).card : ℤ) ≤ (k : ℤ) * (D.outDeg u0 : ℤ) - 1 := by omega
      have hcZ : (D.outDeg u0 : ℤ) +
          ((Finset.biUnion (Finset.Icc 1 (k - 1)) fun j => D.distOutShell (1 + j) u0).card : ℤ) ≤
          ((D.kOutBall k u0).card : ℤ) := by exact_mod_cast hc
      have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      rw [hk1]; linarith
    · have ht2 : 2 ≤ t := by omega
      let S : Finset (Fin n) := insert u0 (D.kOutBall (t - 1) u0)
      have hS_ne : S.Nonempty := ⟨u0, Finset.mem_insert_self _ _⟩
      have hS_nu : S ≠ Finset.univ := fun heq => by
        obtain ⟨z, hz⟩ := qfree2r_shells_nonempty (by omega) D hfree hsc u0 (2 * r) (by omega) le_rfl
        have hzS : z ∈ S := heq ▸ Finset.mem_univ z
        rcases Finset.mem_insert.mp hzS with rfl | hzb
        · exact hu0_not_shell (2 * r) (by omega) le_rfl hz
        · obtain ⟨len, h1, h2, hw⟩ := (D.cumBall_eq_true_iff (t - 1) u0 z).mp (Finset.mem_filter.mp hzb).2
          exact (D.distStratum_eq_true_iff (2 * r) u0 z).mp (Finset.mem_filter.mp hz).2 |>.2 len (by omega) hw
      have hsd := hdef S hS_ne hS_nu
      have hE_sub : D.kOutImage S \ S ⊆ D.distOutShell t u0 := fun v hv => by
        obtain ⟨hvI, hvS⟩ := Finset.mem_sdiff.mp hv
        obtain ⟨w, hwS, hwv⟩ := (Finset.mem_filter.mp hvI).2
        have hwt : D.hasWalk t u0 v := by
          rcases Finset.mem_insert.mp hwS with rfl | hwb
          · exfalso; exact hvS (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff (t - 1) w v).mpr ⟨1, le_rfl, by omega, ⟨v, hwv, rfl⟩⟩⟩))
          · obtain ⟨len, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff (t - 1) u0 w).mp (Finset.mem_filter.mp hwb).2
            by_cases hlt : len + 1 ≤ t - 1
            · exfalso; exact hvS (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (D.cumBall_eq_true_iff (t - 1) u0 v).mpr ⟨len + 1, by omega, hlt,
                  D.hasWalk_trans hwk ⟨v, hwv, rfl⟩⟩⟩))
            · have heq : len + 1 = t := by omega
              exact heq ▸ D.hasWalk_trans hwk ⟨v, hwv, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.distStratum_eq_true_iff t u0 v).mpr
          ⟨hwt, fun a ha hwa => ?_⟩⟩
        cases a with
        | zero => change u0 = v at hwa; subst v; exact hvS (Finset.mem_insert_self _ _)
        | succ a' => exact hvS (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (D.cumBall_eq_true_iff (t - 1) u0 v).mpr ⟨a' + 1, by omega, by omega, hwa⟩⟩))
      have hfar_in : ∀ (s : ℕ), t + 1 ≤ s → s ≤ t + k - 1 →
          D.distOutShell s u0 ⊆ D.kOutShellUnion k S \ D.kOutImage S := fun s hs1 hs2 v hv => by
        obtain ⟨hws, hmin_s⟩ := (D.distStratum_eq_true_iff s u0 v).mp (Finset.mem_filter.mp hv).2
        obtain ⟨w, huw, hwv⟩ := hprefix (t - 1) (s - (t - 1)) u0 v (by rwa [show t - 1 + (s - (t - 1)) = s by omega])
        have hwS : w ∈ S := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff (t - 1) u0 w).mpr ⟨t - 1, by omega, le_rfl, huw⟩⟩)
        have hv_notI : v ∉ D.kOutImage S := fun hI => by
          obtain ⟨z, hzS, hzv⟩ := (Finset.mem_filter.mp hI).2
          rcases Finset.mem_insert.mp hzS with rfl | hzb
          · exact hmin_s 1 (by omega) ⟨v, hzv, rfl⟩
          · obtain ⟨len, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff (t - 1) u0 z).mp (Finset.mem_filter.mp hzb).2
            exact hmin_s (len + 1) (by omega) (D.hasWalk_trans hwk ⟨v, hzv, rfl⟩)
        exact Finset.mem_sdiff.mpr ⟨by
          rw [D.kOutShellUnion_eq_relShellUnion]
          exact mem_relShellUnion.mpr ⟨w, hwS, s - (t - 1), by omega, by omega,
            (HasWalkRel_adj_iff D _ _ _).mpr hwv⟩, hv_notI⟩
      let farSet := Finset.biUnion (Finset.Icc 1 (k - 1) |>.filter fun j => t + j ≤ 2 * r)
        fun j => D.distOutShell (t + j) u0
      have hfar_sub : farSet ⊆ D.kOutShellUnion k S \ D.kOutImage S := fun v hv => by
        obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hv
        have hj' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1)
        exact hfar_in (t + j) (by omega) (by omega) hvj
      have hfar_cardZ : (farSet.card : ℤ) = ∑ j ∈ Finset.Icc 1 (k - 1), d (t + j) := by
        rw [Finset.card_biUnion (fun i _ j _ hne => hdisj_shells _ _ (by omega)), Nat.cast_sum,
          Finset.sum_filter]
      have hfar_extra : (farSet.card : ℤ) + extra ≤ ((D.kOutShellUnion k S \ D.kOutImage S).card : ℤ) := by
        by_cases hex : 2 * r - k + 2 ≤ t
        · simp only [extra, hex, ↓reduceIte]
          by_cases hD2r1 : (D.distOutShell (2 * r + 1) u0).Nonempty
          · have hD2r1_sub : D.distOutShell (2 * r + 1) u0 ⊆ D.kOutShellUnion k S \ D.kOutImage S :=
              hfar_in (2 * r + 1) (by omega) (by omega)
            have hD2r1_disj : Disjoint farSet (D.distOutShell (2 * r + 1) u0) :=
              Finset.disjoint_left.mpr fun v hv1 hv2 => by
                obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hv1
                exact Finset.disjoint_left.mp
                  (hdisj_shells (t + j) (2 * r + 1) (by have := (Finset.mem_filter.mp hj).2; omega)) hvj hv2
            have hc := Finset.card_le_card (Finset.union_subset hfar_sub hD2r1_sub)
            rw [Finset.card_union_of_disjoint hD2r1_disj] at hc
            have hpos := Finset.card_pos.mpr hD2r1
            have : max (1 : ℤ) (D.distOutShell (2 * r + 1) u0).card = (D.distOutShell (2 * r + 1) u0).card :=
              max_eq_right (by omega)
            rw [this]; exact_mod_cast hc
          · rw [Finset.not_nonempty_iff_eq_empty] at hD2r1
            have hu0_far : u0 ∈ D.kOutShellUnion k S \ D.kOutImage S := by
              obtain ⟨z, hz⟩ := qfree2r_shells_nonempty (by omega) D hfree hsc u0 (2 * r) (by omega) le_rfl
              have hlast_in : ∀ (m : ℕ) (a b : Fin n), D.hasWalk (m + 1) a b →
                  ∃ p : Fin n, D.hasWalk m a p ∧ D.adj p b = true := by
                intro m; induction m with
                | zero => intro a b ⟨p, hap, hpb⟩; change p = b at hpb; subst p; exact ⟨a, rfl, hap⟩
                | succ m ih => intro a b ⟨q, haq, hqb⟩; obtain ⟨p, hqp, hpb⟩ := ih q b hqb; exact ⟨p, ⟨q, haq, hqp⟩, hpb⟩
              -- Pick `w ∈ I(u0)` (which lies in `D_{2r}(u0)` since `D_{2r+1} = ∅` and `dist(u0, w) ≥ 2r`!).
              obtain ⟨t0, ht0_1, hcyc⟩ := hsc u0 u0
              obtain ⟨w, huw, hwu⟩ := hlast_in (t0 - 1) u0 u0 (by rwa [show t0 - 1 + 1 = t0 by omega])
              have hw_reach : ∃ len, 1 ≤ len ∧ D.hasWalk len u0 w := by
                cases ht0 : t0 - 1 with
                | zero => rw [ht0] at huw; change u0 = w at huw; subst w; rw [D.irrefl] at hwu; cases hwu
                | succ m' => rw [ht0] at huw; exact ⟨m' + 1, by omega, huw⟩
              classical
              let dw := Nat.find hw_reach
              have ⟨hdw1, hdw_walk⟩ := Nat.find_spec hw_reach
              have hdw_ge : 2 * r ≤ dw := by
                by_contra hlt; push Not at hlt
                exact hfree ⟨dw + 1, by omega, by omega, u0, D.hasWalk_trans hdw_walk ⟨u0, hwu, rfl⟩⟩
              have hdw_eq : dw = 2 * r := by
                by_contra hne
                have hgt : 2 * r + 1 ≤ dw := by omega
                obtain ⟨p, hup, hpw⟩ := hprefix (2 * r + 1) (dw - (2 * r + 1)) u0 w
                  (by rwa [show 2 * r + 1 + (dw - (2 * r + 1)) = dw by omega])
                have hp_mem : p ∈ D.distOutShell (2 * r + 1) u0 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (D.distStratum_eq_true_iff (2 * r + 1) u0 p).mpr ⟨hup, fun a ha hwa => by
                      cases a with
                      | zero =>
                          change u0 = p at hwa; subst p
                          by_cases heq : dw = 2 * r + 1
                          · have hp0 : D.hasWalk 0 u0 w := by simpa [heq] using hpw
                            change u0 = w at hp0; subst w
                            rw [D.irrefl] at hwu; cases hwu
                          · exact Nat.find_min hw_reach (by omega : dw - (2 * r + 1) < dw)
                              ⟨by omega, hpw⟩
                      | succ a' =>
                          exact Nat.find_min hw_reach (by omega : a' + 1 + (dw - (2 * r + 1)) < dw)
                            ⟨by omega, D.hasWalk_trans hwa hpw⟩⟩⟩
                simp [hD2r1] at hp_mem
              obtain ⟨p, hup, hpw⟩ := hprefix (t - 1) (dw - (t - 1)) u0 w
                (by rwa [show t - 1 + (dw - (t - 1)) = dw by omega])
              have hpS : p ∈ S := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (D.cumBall_eq_true_iff (t - 1) u0 p).mpr ⟨t - 1, by omega, le_rfl, hup⟩⟩)
              have hu0_notI : u0 ∉ D.kOutImage S := fun hI => by
                obtain ⟨q, hqS, hqu⟩ := (Finset.mem_filter.mp hI).2
                rcases Finset.mem_insert.mp hqS with rfl | hqb
                · rw [D.irrefl] at hqu; cases hqu
                · obtain ⟨len, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff (t - 1) u0 q).mp (Finset.mem_filter.mp hqb).2
                  exact hfree ⟨len + 1, by omega, by omega, u0, D.hasWalk_trans hwk ⟨u0, hqu, rfl⟩⟩
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                p, hpS, dw - (t - 1) + 1, by omega, by omega, D.hasWalk_trans hpw ⟨u0, hwu, rfl⟩⟩, hu0_notI⟩
            have hu0_not_far : u0 ∉ farSet := fun h => by
              obtain ⟨j, hj, hju⟩ := Finset.mem_biUnion.mp h
              exact hu0_not_shell (t + j) (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1; omega)
                (Finset.mem_filter.mp hj).2 hju
            have hc := Finset.card_le_card (Finset.insert_subset hu0_far hfar_sub)
            rw [Finset.card_insert_of_notMem hu0_not_far] at hc
            rw [hD2r1, Finset.card_empty]
            norm_num; exact hc
        · simp only [extra, hex, ↓reduceIte, add_zero]
          exact_mod_cast Finset.card_le_card hfar_sub
      have hE_le := Finset.card_le_card hE_sub
      have hd_eq : d t = (D.distOutShell t u0).card := by simp [d, show t ≤ 2 * r by omega]
      have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have hsdZ : ((D.kOutShellUnion k S \ D.kOutImage S).card : ℤ) ≤
          ((k - 1 : ℕ) : ℤ) * ((D.kOutImage S \ S).card : ℤ) - 1 := by omega
      linarith [hfar_extra, hfar_cardZ, hsdZ, hd_eq,
        show ((k - 1 : ℕ) : ℤ) * ((D.kOutImage S \ S).card : ℤ) ≤ ((k - 1 : ℕ) : ℤ) * d t by
          rw [hd_eq]; exact_mod_cast Nat.mul_le_mul_left (k - 1) hE_le]
  refine ⟨hshells_ne, fun t ht1 htr => ?_, fun t ht1 htr => ?_, ?_⟩
  · rw [hQ_diff t]
    have h := hSt_diff t ht1 htr
    have hnn : 0 ≤ (if 2 * r - k + 2 ≤ t then max 1 ((D.distOutShell (2 * r + 1) u0).card : ℤ) else 0) := by
      split_ifs <;> positivity
    linarith
  · rw [hQ_diff t]
    have h := hSt_diff t (by omega) htr
    simpa [ht1] using h
  · have hU : (Finset.biUnion (Finset.Icc 1 (2 * r)) fun t => D.distOutShell t u0).card =
        ∑ t ∈ Finset.Icc 1 (2 * r), (D.distOutShell t u0).card :=
      Finset.card_biUnion fun i _ j _ hne => hdisj_shells i j hne
    have hu0_not : u0 ∉ Finset.biUnion (Finset.Icc 1 (2 * r)) fun t => D.distOutShell t u0 := fun h => by
      obtain ⟨t, ht, htu⟩ := Finset.mem_biUnion.mp h
      exact hu0_not_shell t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2 htu
    have hc := Finset.card_le_univ (insert u0 (Finset.biUnion (Finset.Icc 1 (2 * r)) fun t => D.distOutShell t u0))
    rw [Finset.card_insert_of_notMem hu0_not, hU, Fintype.card_fin] at hc
    have heq : ∑ t ∈ Finset.Icc 1 (2 * r), d t = ∑ t ∈ Finset.Icc 1 (2 * r), ((D.distOutShell t u0).card : ℤ) :=
      Finset.sum_congr rfl fun t ht => by simp [d, (Finset.mem_Icc.mp ht).2]
    have hcZ : 1 + ∑ t ∈ Finset.Icc 1 (2 * r), ((D.distOutShell t u0).card : ℤ) ≤ (n : ℤ) := by
      exact_mod_cast (by omega : 1 + ∑ t ∈ Finset.Icc 1 (2 * r), (D.distOutShell t u0).card ≤ n)
    linarith

/-- Helper: `OAI-Pow` witness gives `∑_{t=1}^r d_t ≤ ∑_{t=r+1}^{2r} d_t` on `QFree(2r)`. -/
lemma oaiPow_shell_sum_le {n r : ℕ} (hr : 1 ≤ r) (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe (2 * r)) :
    ∃ u0 : Fin n,
      ∑ t ∈ Finset.Icc 1 r, ((D.distOutShell t u0).card : ℤ) ≤
      ∑ t ∈ Finset.Icc (r + 1) (2 * r), ((D.distOutShell t u0).card : ℤ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨u0, hu0⟩ := dyadic_oai_pow_bound hr hn D hfree (fun _ => 1 / (n : ℝ))
    (fun _ => div_nonneg zero_le_one (le_of_lt hnR))
    (by simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hnR])
  simp only [Finset.sum_const, nsmul_eq_mul] at hu0
  have hmul := mul_le_mul_of_nonneg_right hu0 (le_of_lt hnR)
  have hne : (n : ℝ) ≠ 0 := ne_of_gt hnR
  field_simp [hne] at hmul
  have hfree_r := D.not_hasDirectedCycleLe_of_le (show r ≤ 2 * r by omega) hfree
  rw [D.kStrictBall_eq_kOutBall hfree_r, D.kStrictBall_eq_kOutBall hfree] at hmul
  have hnat : 2 * (D.kOutBall r u0).card ≤ (D.kOutBall (2 * r) u0).card := by
    exact_mod_cast (by linarith : (2 : ℝ) * (D.kOutBall r u0).card ≤ (D.kOutBall (2 * r) u0).card)
  have hdisj : ∀ t1 t2 : ℕ, t1 ≠ t2 → Disjoint (D.distOutShell t1 u0) (D.distOutShell t2 u0) :=
    fun t1 t2 hne => Finset.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨hw1, hm1⟩ := (D.distStratum_eq_true_iff t1 u0 v).mp (Finset.mem_filter.mp h1).2
      obtain ⟨hw2, hm2⟩ := (D.distStratum_eq_true_iff t2 u0 v).mp (Finset.mem_filter.mp h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hm2 t1 hlt hw1
      · exact hm1 t2 hgt hw2
  have hball_eq : ∀ m : ℕ, m ≤ 2 * r →
      (D.kOutBall m u0).card = ∑ t ∈ Finset.Icc 1 m, (D.distOutShell t u0).card := by
    intro m hm
    rw [← Finset.card_biUnion (fun i _ j _ hne => hdisj i j hne)]
    congr 1; ext v
    simp only [OrientedDigraph.kOutBall, Finset.mem_filter, Finset.mem_univ, true_and,
      D.cumBall_eq_true_iff, Finset.mem_biUnion, Finset.mem_Icc, OrientedDigraph.distOutShell,
      D.distStratum_eq_true_iff]
    constructor
    · intro hex
      classical
      let t := Nat.find hex
      have ⟨ht1, htm, hwk⟩ := Nat.find_spec hex
      refine ⟨t, ⟨ht1, htm⟩, hwk, fun a ha hwa => ?_⟩
      cases a with
      | zero =>
          change u0 = v at hwa; subst v
          exact hfree ⟨t, ht1, by omega, u0, hwk⟩
      | succ a' => exact Nat.find_min hex ha ⟨by omega, by omega, hwa⟩
    · rintro ⟨t, ⟨ht1, htm⟩, hwk, _⟩; exact ⟨t, ht1, htm, hwk⟩
  rw [hball_eq r (by omega), hball_eq (2 * r) le_rfl] at hnat
  have hsplit : ∑ t ∈ Finset.Icc 1 (2 * r), (D.distOutShell t u0).card =
      (∑ t ∈ Finset.Icc 1 r, (D.distOutShell t u0).card) +
      ∑ t ∈ Finset.Icc (r + 1) (2 * r), (D.distOutShell t u0).card := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun t h1 h2 => by
      simp only [Finset.mem_Icc] at h1 h2; omega)]
    congr 1; ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  refine ⟨u0, ?_⟩
  exact_mod_cast (by omega : ∑ t ∈ Finset.Icc 1 r, (D.distOutShell t u0).card ≤
    ∑ t ∈ Finset.Icc (r + 1) (2 * r), (D.distOutShell t u0).card)

/-- **`MR-5(2)` (`r = 2` `QFree(4)` Exact `OAI(3)` Floor: `d_1 ≥ 9` AND `n ≥ 39`!):** -/
theorem mr5_qfree4_oai3_exact_floor {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4)
    (hsc : ∀ a b : Fin n, ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t a b)
    (hce : ∀ w : Fin n, (D.kStrictBall 3 w).card < 3 * D.outDeg w)
    (hdef : SubsetDeficitK 3 D) :
    ∃ u0 : Fin n, 9 ≤ D.outDeg u0 ∧ 39 ≤ n := by
  obtain ⟨u0, hpow⟩ := oaiPow_shell_sum_le (by omega : 1 ≤ 2) hn D hfree
  obtain ⟨_, hS, hS_end, htot⟩ :=
    mr5_shell_lyapunov_step_allK (by omega : 2 ≤ 2) (by omega : 3 ≤ 3) (by omega : 3 ≤ 2 * 2)
      D hfree hsc hce hdef u0
  have hd1_eq : (D.distOutShell 1 u0).card = D.outDeg u0 := by
    congr 1; ext v
    simp only [OrientedDigraph.distOutShell, OrientedDigraph.outNbrs,
      Finset.mem_filter, Finset.mem_univ, true_and, D.distStratum_eq_true_iff]
    constructor
    · rintro ⟨⟨w, huw, hwv⟩, _⟩; change w = v at hwv; rwa [← hwv]
    · intro h; refine ⟨⟨v, h, rfl⟩, fun a ha hwa => ?_⟩
      cases a with
      | zero => change u0 = v at hwa; subst v; rw [D.irrefl] at h; cases h
      | succ _ => omega
  set d1 : ℤ := ((D.distOutShell 1 u0).card : ℤ)
  set d2 : ℤ := ((D.distOutShell 2 u0).card : ℤ)
  set d3 : ℤ := ((D.distOutShell 3 u0).card : ℤ)
  set d4 : ℤ := ((D.distOutShell 4 u0).card : ℤ)
  have h1 := hS 1 le_rfl (by omega)
  have h2 := hS 2 (by omega) (by omega)
  have h3 := hS_end 3 (by omega) (by omega)
  have hs1 : 1 ≤ 2 * d1 - d2 - d3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h1
    dsimp only [d1, d2, d3] at *; norm_num at h1; linarith
  have hs2 : 1 ≤ 2 * d2 - d3 - d4 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h2
    dsimp only [d2, d3, d4] at *; norm_num at h2; linarith
  have hs3 : 2 ≤ 2 * d3 - d4 := by
    have hmax1 : (1 : ℤ) ≤ max 1 ((D.distOutShell 5 u0).card : ℤ) := le_max_left _ _
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h3
    dsimp only [d3, d4] at *; norm_num at h3; linarith
  have hp : 0 ≤ d3 + d4 - d1 - d2 := by
    have hL : ∑ t ∈ Finset.Icc 1 2, ((D.distOutShell t u0).card : ℤ) = d1 + d2 := by
      rw [show Finset.Icc 1 2 = {1, 2} by decide]; simp [d1, d2]
    have hR : ∑ t ∈ Finset.Icc 3 4, ((D.distOutShell t u0).card : ℤ) = d3 + d4 := by
      rw [show Finset.Icc 3 4 = {3, 4} by decide]; simp [d3, d4]
    linarith
  have hsum4 : 1 + d1 + d2 + d3 + d4 ≤ (n : ℤ) := by
    have hR : ∑ t ∈ Finset.Icc 1 4, (if t ≤ 4 then ((D.distOutShell t u0).card : ℤ) else 0) =
        d1 + d2 + d3 + d4 := by
      rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]; simp [d1, d2, d3, d4]; ring
    linarith
  have hd1_ge9 : 9 ≤ d1 := by linarith
  have hn_ge39 : 39 ≤ (n : ℤ) := by linarith
  refine ⟨u0, ?_, ?_⟩
  · dsimp only [d1] at hd1_ge9; rw [hd1_eq] at hd1_ge9; exact_mod_cast hd1_ge9
  · exact_mod_cast hn_ge39

private lemma jacobsthal_weight_sum {r : ℕ} (hr : 2 ≤ r)
    (hgeom : ∀ L : ℕ, ∑ u ∈ Finset.range L, (-1 / 2 : ℝ) ^ u = 2 / 3 * (1 - (-1 / 2 : ℝ) ^ L))
    (W : ℕ → ℝ)
    (hW_val_lo : ∀ m : ℕ, 1 ≤ m → m ≤ r →
      W m = (1 - (-1 / 2 : ℝ) ^ m) / 3 +
        (3 * (1 + (-1 / 2 : ℝ) ^ r) / (1 - (-1 / 2 : ℝ) ^ r)) *
          ((m : ℝ) / 3 + (1 - (-1 / 2 : ℝ) ^ m) / 9))
    (hW_val_hi : ∀ m : ℕ, r + 1 ≤ m → m ≤ 2 * r - 1 →
      W m = (1 - (-1 / 2 : ℝ) ^ m) / 3 +
        (3 * (1 + (-1 / 2 : ℝ) ^ r) / (1 - (-1 / 2 : ℝ) ^ r)) *
          (((2 * r - m : ℕ) : ℝ) / 3 +
            (((-1 / 2 : ℝ) ^ (m - r) - (-1 / 2 : ℝ) ^ m) - (1 - (-1 / 2 : ℝ) ^ (m - r))) / 9)) :
    (∑ m ∈ Finset.Icc 1 (2 * r - 1), W m) =
      (((2 : ℝ) ^ r + (-1 : ℝ) ^ r) / ((2 : ℝ) ^ r - (-1 : ℝ) ^ r)) * (r : ℝ) ^ 2 +
        (2 / 3 : ℝ) * (r : ℝ) := by
  let α : ℝ := (-1 / 2 : ℝ) ^ r
  have hα_lt : |α| ≤ 1 / 4 := by
    dsimp [α]; rw [abs_pow]
    calc |(-1 / 2 : ℝ)| ^ r = (1 / 2 : ℝ) ^ r := by simp [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
      _ = 1 / 4 := by norm_num
  have h1α_pos : 0 < 1 - α := by linarith [(abs_le.mp hα_lt).2]
  have h1α_ne : 1 - α ≠ 0 := ne_of_gt h1α_pos
  let lam : ℝ := 3 * (1 + α) / (1 - α)
  let f : ℕ → ℝ := fun a => (1 - (-1 / 2 : ℝ) ^ a) / 3
  have hsplit : Finset.Icc 1 (2 * r - 1) = Finset.Icc 1 r ∪ Finset.Icc (r + 1) (2 * r - 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) (2 * r - 1)) :=
    Finset.disjoint_left.mpr fun m h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
  have hsum_f : ∑ m ∈ Finset.Icc 1 (2 * r - 1), f m =
      ((2 * r - 1 : ℕ) : ℝ) / 3 + (1 + 2 * α ^ 2) / 9 := by
    have hbij : ∑ m ∈ Finset.Icc 1 (2 * r - 1), f m = ∑ u ∈ Finset.range (2 * r - 1), f (u + 1) :=
      Finset.sum_bij (fun m _ => m - 1)
        (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun x hx y hy heq => by have := Finset.mem_Icc.mp hx; have := Finset.mem_Icc.mp hy; omega)
        (fun u hu => ⟨u + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hu; omega⟩, by omega⟩)
        (fun m hm => by have := (Finset.mem_Icc.mp hm).1; rw [show m - 1 + 1 = m by omega])
    rw [hbij]
    calc ∑ u ∈ Finset.range (2 * r - 1), (1 - (-1 / 2 : ℝ) ^ (u + 1)) / 3
        = (∑ _u ∈ Finset.range (2 * r - 1), (1 / 3 : ℝ)) +
          (1 / 6 : ℝ) * ∑ u ∈ Finset.range (2 * r - 1), (-1 / 2 : ℝ) ^ u := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u _ => by rw [pow_succ]; ring
      _ = ((2 * r - 1 : ℕ) : ℝ) / 3 + (1 - (-1 / 2 : ℝ) ^ (2 * r - 1)) / 9 := by
            rw [hgeom]; simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ = ((2 * r - 1 : ℕ) : ℝ) / 3 + (1 + 2 * α ^ 2) / 9 := by
            have : (-1 / 2 : ℝ) ^ (2 * r - 1) = -2 * α ^ 2 := by
              have h2r : (-1 / 2 : ℝ) ^ (2 * r) = α ^ 2 := by
                dsimp [α]; rw [show 2 * r = r + r by omega, pow_add, sq]
              rw [show 2 * r = (2 * r - 1) + 1 by omega, pow_succ] at h2r
              linarith
            rw [this]; ring
  have hgauss : ∀ k : ℕ, ∑ m ∈ Finset.Icc 1 k, (m : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih]; push_cast; ring
  have hsum_tri : ∑ m ∈ Finset.Icc 1 r, (m : ℝ) +
      ∑ m ∈ Finset.Icc (r + 1) (2 * r - 1), ((2 * r - m : ℕ) : ℝ) = (r : ℝ) ^ 2 := by
    have hbij : ∑ m ∈ Finset.Icc (r + 1) (2 * r - 1), ((2 * r - m : ℕ) : ℝ) =
        ∑ m ∈ Finset.Icc 1 (r - 1), (m : ℝ) :=
      Finset.sum_bij (fun m _ => 2 * r - m)
        (fun m hm => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun x hx y hy heq => by have := Finset.mem_Icc.mp hx; have := Finset.mem_Icc.mp hy; omega)
        (fun m hm => ⟨2 * r - m, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega),
          by have := Finset.mem_Icc.mp hm; omega⟩)
        (fun _ _ => rfl)
    rw [hbij, hgauss r, hgauss (r - 1), Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; ring
  have hg1 : ∑ m ∈ Finset.Icc 1 r, (-1 / 2 : ℝ) ^ m = -(1 - α) / 3 := by
    have hbij : ∑ m ∈ Finset.Icc 1 r, (-1 / 2 : ℝ) ^ m =
        (-1 / 2 : ℝ) * ∑ u ∈ Finset.range r, (-1 / 2 : ℝ) ^ u := by
      rw [Finset.mul_sum]
      exact Finset.sum_bij (fun m _ => m - 1)
        (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun x hx y hy heq => by have := Finset.mem_Icc.mp hx; have := Finset.mem_Icc.mp hy; omega)
        (fun u hu => ⟨u + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hu; omega⟩, by omega⟩)
        (fun m hm => by rw [← pow_succ', show m - 1 + 1 = m by have := (Finset.mem_Icc.mp hm).1; omega])
    rw [hbij, hgeom]; ring
  have hg2 : ∑ m ∈ Finset.Icc (r + 1) (2 * r - 1), (-1 / 2 : ℝ) ^ (m - r) = -(1 + 2 * α) / 3 := by
    have hbij : ∑ m ∈ Finset.Icc (r + 1) (2 * r - 1), (-1 / 2 : ℝ) ^ (m - r) =
        (-1 / 2 : ℝ) * ∑ u ∈ Finset.range (r - 1), (-1 / 2 : ℝ) ^ u := by
      rw [Finset.mul_sum]
      exact Finset.sum_bij (fun m _ => m - r - 1)
        (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun x hx y hy heq => by have := Finset.mem_Icc.mp hx; have := Finset.mem_Icc.mp hy; omega)
        (fun u hu => ⟨r + u + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hu; omega⟩, by omega⟩)
        (fun m hm => by rw [← pow_succ', show m - r - 1 + 1 = m - r by have := (Finset.mem_Icc.mp hm).1; omega])
    rw [hbij, hgeom]
    have hα1 : (-1 / 2 : ℝ) ^ (r - 1) = -2 * α := by
      have : (-1 / 2 : ℝ) ^ r = (-1 / 2 : ℝ) ^ (r - 1) * (-1 / 2) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      dsimp [α] at *; linarith
    rw [hα1]; ring
  have hg3 : ∑ m ∈ Finset.Icc (r + 1) (2 * r - 1), (-1 / 2 : ℝ) ^ m = -α * (1 + 2 * α) / 3 := by
    calc _ = α * ∑ m ∈ Finset.Icc (r + 1) (2 * r - 1), (-1 / 2 : ℝ) ^ (m - r) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
            dsimp [α]; rw [← pow_add, show r + (m - r) = m by have := (Finset.mem_Icc.mp hm).1; omega]
      _ = -α * (1 + 2 * α) / 3 := by rw [hg2]; ring
  have hcard_hi : (Finset.Icc (r + 1) (2 * r - 1)).card = r - 1 := by rw [Nat.card_Icc]; omega
  have hcard_lo : (Finset.Icc 1 r).card = r := by rw [Nat.card_Icc]; omega
  have hlo_sum : ∑ m ∈ Finset.Icc 1 r, W m =
      (∑ m ∈ Finset.Icc 1 r, f m) + lam * ((∑ m ∈ Finset.Icc 1 r, (m : ℝ)) / 3 +
        ((r : ℝ) - (-(1 - α) / 3)) / 9) := by
    have hs9 : ∑ m ∈ Finset.Icc 1 r, (1 - (-1 / 2 : ℝ) ^ m) / 9 = ((r : ℝ) - (-(1 - α) / 3)) / 9 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, hcard_lo, nsmul_eq_mul, mul_one, hg1]
    rw [Finset.sum_congr rfl fun m hm => hW_val_lo m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hs9,
      ← Finset.sum_div (f := fun m : ℕ => (m : ℝ))]
  have hhi_sum : ∑ m ∈ Finset.Icc (r + 1) (2 * r - 1), W m =
      (∑ m ∈ Finset.Icc (r + 1) (2 * r - 1), f m) +
      lam * ((∑ m ∈ Finset.Icc (r + 1) (2 * r - 1), ((2 * r - m : ℕ) : ℝ)) / 3 +
        (2 * (-(1 + 2 * α) / 3) - (-α * (1 + 2 * α) / 3) - ((r : ℝ) - 1)) / 9) := by
    have hs9 : ∑ m ∈ Finset.Icc (r + 1) (2 * r - 1),
          (((-1 / 2 : ℝ) ^ (m - r) - (-1 / 2 : ℝ) ^ m) - (1 - (-1 / 2 : ℝ) ^ (m - r))) / 9 =
        (2 * (-(1 + 2 * α) / 3) - (-α * (1 + 2 * α) / 3) - ((r : ℝ) - 1)) / 9 := by
      have hpt : ∀ m : ℕ, (((-1 / 2 : ℝ) ^ (m - r) - (-1 / 2 : ℝ) ^ m) - (1 - (-1 / 2 : ℝ) ^ (m - r))) =
          2 * (-1 / 2 : ℝ) ^ (m - r) - (-1 / 2 : ℝ) ^ m - 1 := fun _ => by ring
      rw [← Finset.sum_div]
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hg2, hg3, Finset.sum_const,
        hcard_hi, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [Finset.sum_congr rfl fun m hm => hW_val_hi m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hs9,
      ← Finset.sum_div (f := fun m : ℕ => ((2 * r - m : ℕ) : ℝ))]
  have hratio : (1 + α) / (1 - α) = ((2 : ℝ) ^ r + (-1 : ℝ) ^ r) / ((2 : ℝ) ^ r - (-1 : ℝ) ^ r) := by
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hα_mul : (2 : ℝ) ^ r * α = (-1 : ℝ) ^ r := by dsimp [α]; rw [← mul_pow]; norm_num
    have hden_ne : (2 : ℝ) ^ r - (-1 : ℝ) ^ r ≠ 0 := by rw [← hα_mul]; nlinarith [h1α_pos, h2r_pos]
    rw [div_eq_div_iff h1α_ne hden_ne, ← hα_mul]; ring
  rw [hsplit, Finset.sum_union hdisj, hlo_sum, hhi_sum]
  have hf_tot : ∑ m ∈ Finset.Icc 1 r, f m + ∑ m ∈ Finset.Icc (r + 1) (2 * r - 1), f m =
      ∑ m ∈ Finset.Icc 1 (2 * r - 1), f m := by rw [← Finset.sum_union hdisj, ← hsplit]
  have h2r1 : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; ring
  rw [← hratio]
  have hsum_err : (((r : ℝ) - (-(1 - α) / 3)) / 9) +
      (2 * (-(1 + 2 * α) / 3) - (-α * (1 + 2 * α) / 3) - ((r : ℝ) - 1)) / 9 =
      2 * (1 - α) ^ 2 / 27 := by ring
  calc _ = (∑ m ∈ Finset.Icc 1 (2 * r - 1), f m) +
          lam * ((r : ℝ) ^ 2 / 3 + 2 * (1 - α) ^ 2 / 27) := by
            linear_combination hf_tot + lam * ((1 / 3 : ℝ) * hsum_tri + hsum_err)
    _ = ((2 * (r : ℝ) - 1) / 3 + (1 + 2 * α ^ 2) / 9) +
          (3 * (1 + α) / (1 - α)) * ((r : ℝ) ^ 2 / 3 + 2 * (1 - α) ^ 2 / 27) := by rw [hsum_f, h2r1]
    _ = (1 + α) / (1 - α) * (r : ℝ) ^ 2 + (2 / 3 : ℝ) * (r : ℝ) := by field_simp [h1α_ne]; ring

/-- **Exact Closed-Form All-`r` Jacobsthal Inequality (`MR-5(2)`):**
    Pure recurrence theorem: for any `r ≥ 2` and shell sequence `d_1..d_{2r}` obeying
    `∑_{t=1}^r d_t ≤ ∑_{t=r+1}^{2r} d_t`, `s_m ≥ 1` (`1 ≤ m ≤ 2r - 2`), and `s_{2r-1} ≥ 2`,
    `((2^r + (-1)^r) / (2^r - (-1)^r)) * r^2 + (2 / 3) * r ≤ d_1`. -/
theorem mr5_jacobsthal_qfree_2r_oai3_floor {r : ℕ} (hr : 2 ≤ r)
    (d : ℕ → ℝ) (hd_zero : ∀ t, 2 * r < t → d t = 0)
    (hpow : ∑ t ∈ Finset.Icc 1 r, d t ≤ ∑ t ∈ Finset.Icc (r + 1) (2 * r), d t)
    (hS : ∀ m, 1 ≤ m → m ≤ 2 * r - 1 →
      1 ≤ (2 * d m + d (m + 1)) - (2 * d (m + 1) + d (m + 2)))
    (hSend : 2 ≤ 2 * d (2 * r - 1) + d (2 * r) - 2 * d (2 * r)) :
    (((2 : ℝ) ^ r + (-1 : ℝ) ^ r) / ((2 : ℝ) ^ r - (-1 : ℝ) ^ r)) * (r : ℝ) ^ 2 +
      (2 / 3 : ℝ) * (r : ℝ) ≤ d 1 := by
  let q : ℕ → ℝ := fun t => 2 * d t + d (t + 1)
  let s : ℕ → ℝ := fun m => q m - q (m + 1)
  have hq_end : q (2 * r) = 2 * d (2 * r) := by simp [q, hd_zero (2 * r + 1) (by omega)]
  have hq_sum : ∀ t : ℕ, 1 ≤ t → t ≤ 2 * r → q t = q (2 * r) + ∑ m ∈ Finset.Icc t (2 * r - 1), s m := by
    intro t ht1 htr
    have htele : ∀ a b : ℕ, 1 ≤ a → a ≤ b → q a - q b = ∑ m ∈ Finset.Icc a (b - 1), s m := by
      intro a b ha1 hab
      induction hd' : b - a generalizing a with
      | zero =>
          have hab_eq : a = b := by omega
          subst hab_eq; rw [Finset.Icc_eq_empty (by omega)]; simp
      | succ k ih =>
          have h1 : q a - q (a + 1) = s a := rfl
          have h2 := ih (a + 1) (by omega) (by omega) (by omega)
          have hset : Finset.Icc a (b - 1) = insert a (Finset.Icc (a + 1) (b - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hset, Finset.sum_insert (by simp)]; linarith
    have h := htele t (2 * r) ht1 htr; linarith
  -- Exact inversion: `d t = ∑_{j=0}^{2r-t} (-1/2)^j * (q (t + j) / 2)`.
  have hd_inv : ∀ t : ℕ, 1 ≤ t → t ≤ 2 * r →
      d t = (1 - (-1 / 2 : ℝ) ^ (2 * r + 1 - t)) / 3 * q (2 * r) +
        ∑ m ∈ Finset.Icc t (2 * r - 1), (1 - (-1 / 2 : ℝ) ^ (m + 1 - t)) / 3 * s m := by
    intro t ht1 htr
    induction hd' : 2 * r - t generalizing t with
    | zero =>
        have ht_eq : t = 2 * r := by omega
        subst ht_eq
        simp only [show 2 * r + 1 - 2 * r = 1 by omega, pow_one,
          show 2 * r - 1 < 2 * r by omega, Finset.Icc_eq_empty_of_lt, Finset.sum_empty, add_zero]
        linarith [hq_end]
    | succ k ih =>
        have ht_lt : t < 2 * r := by omega
        have hih := ih (t + 1) (by omega) (by omega) (by omega)
        have hstep : 2 * d t = q t - d (t + 1) := by dsimp [q]; ring
        rw [hq_sum t ht1 htr, hih] at hstep
        have hset : Finset.Icc t (2 * r - 1) = insert t (Finset.Icc (t + 1) (2 * r - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hset, Finset.sum_insert (by simp)] at hstep ⊢
        have hc_q : (1 - (1 - (-1 / 2 : ℝ) ^ (2 * r + 1 - (t + 1))) / 3) / 2 =
            (1 - (-1 / 2 : ℝ) ^ (2 * r + 1 - t)) / 3 := by
          rw [show 2 * r + 1 - t = (2 * r + 1 - (t + 1)) + 1 by omega, pow_succ]; ring
        have hc_s : ∀ m ∈ Finset.Icc (t + 1) (2 * r - 1),
            (s m - (1 - (-1 / 2 : ℝ) ^ (m + 1 - (t + 1))) / 3 * s m) / 2 =
            (1 - (-1 / 2 : ℝ) ^ (m + 1 - t)) / 3 * s m := fun m hm => by
          have := (Finset.mem_Icc.mp hm).1
          rw [show m + 1 - t = (m + 1 - (t + 1)) + 1 by omega, pow_succ]; ring
        have hc_t : s t / 2 = (1 - (-1 / 2 : ℝ) ^ (t + 1 - t)) / 3 * s t := by
          rw [show t + 1 - t = 1 by omega, pow_one]; ring
        rw [show d t = (q (2 * r) + (s t + ∑ m ∈ Finset.Icc (t + 1) (2 * r - 1), s m) -
            ((1 - (-1 / 2 : ℝ) ^ (2 * r + 1 - (t + 1))) / 3 * q (2 * r) +
              ∑ m ∈ Finset.Icc (t + 1) (2 * r - 1), (1 - (-1 / 2 : ℝ) ^ (m + 1 - (t + 1))) / 3 * s m)) / 2
            by linarith]
        have hsum_eq : ∑ m ∈ Finset.Icc (t + 1) (2 * r - 1),
            (1 - (-1 / 2 : ℝ) ^ (m + 1 - t)) / 3 * s m =
            ((∑ m ∈ Finset.Icc (t + 1) (2 * r - 1), s m) -
             ∑ m ∈ Finset.Icc (t + 1) (2 * r - 1), (1 - (-1 / 2 : ℝ) ^ (m + 1 - (t + 1))) / 3 * s m) / 2 := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun m hm => (hc_s m hm).symm
        rw [hsum_eq, ← hc_t, ← hc_q]; ring
  -- Geometric sum helper: `∑_{u=0}^{L-1} (-1/2)^u = (2/3) * (1 - (-1/2)^L)`.
  have hgeom : ∀ L : ℕ, ∑ u ∈ Finset.range L, (-1 / 2 : ℝ) ^ u = (2 / 3 : ℝ) * (1 - (-1 / 2 : ℝ) ^ L) := by
    intro L; induction L with
    | zero => simp
    | succ L ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  let α : ℝ := (-1 / 2 : ℝ) ^ r
  have hα_lt : |α| ≤ 1 / 4 := by
    have : |α| = (1 / 2 : ℝ) ^ r := by
      simp only [α, abs_pow, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
    rw [this]
    have hpow : (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
    linarith
  have h1α_pos : 0 < 1 - α := by linarith [(abs_le.mp hα_lt).2]
  have h1α_ne : 1 - α ≠ 0 := ne_of_gt h1α_pos
  -- Direct elimination: combine `d 1` with `hpow` using multiplier `λ := (1 + α) / (1 - α) > 0`!
  -- Wait: check `d 1 - λ * (∑_{t=r+1}^{2r} d t - ∑_{t=1}^r d t)`!
  -- Coefficient of `q (2r)`:
  -- In `d 1`: `(1 - α^2) / 3`.
  -- In `∑_{t=r+1}^{2r} d t - ∑_{t=1}^r d t`: `(1 - α)^2 / 9`!
  -- So `λ = 3 * (1 + α) / (1 - α)` cancels `q (2r)` IDENTICALLY!!
  -- **OH MY GOD, THAT'S A 5-LINE PROOF!!**
  -- Verify coefficient of `s m` in `d 1 - (3 * (1 + α) / (1 - α)) * (∑_{t=r+1}^{2r} d t - ∑_{t=1}^r d t)`!
  let lam : ℝ := 3 * (1 + α) / (1 - α)
  have hlam_pos : 0 < lam := div_pos (by linarith [(abs_le.mp hα_lt).1]) h1α_pos
  let f : ℕ → ℝ := fun a => (1 - (-1 / 2 : ℝ) ^ a) / 3
  -- Exact closed form for `∑_{t=a}^b f (m + 1 - t)` (`b ≤ m`).
  have hf_sum : ∀ (a b : ℕ), 1 ≤ a → a ≤ b →
      ∑ t ∈ Finset.Icc a b, f (b + 1 - t) = ((b - a + 1 : ℕ) : ℝ) / 3 + (1 - (-1 / 2 : ℝ) ^ (b - a + 1)) / 9 := by
    intro a b ha hab
    have hbij : ∑ t ∈ Finset.Icc a b, f (b + 1 - t) = ∑ u ∈ Finset.range (b - a + 1), f (u + 1) :=
      Finset.sum_bij (fun t _ => b - t)
        (fun t ht => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega))
        (fun x hx y hy heq => by have := Finset.mem_Icc.mp hx; have := Finset.mem_Icc.mp hy; omega)
        (fun u hu => ⟨b - u, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hu; omega),
          by have := Finset.mem_range.mp hu; omega⟩)
        (fun t ht => by congr 1; have := Finset.mem_Icc.mp ht; omega)
    rw [hbij]
    calc ∑ u ∈ Finset.range (b - a + 1), (1 - (-1 / 2 : ℝ) ^ (u + 1)) / 3
        = (∑ _u ∈ Finset.range (b - a + 1), (1 / 3 : ℝ)) +
          (1 / 6 : ℝ) * ∑ u ∈ Finset.range (b - a + 1), (-1 / 2 : ℝ) ^ u := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u _ => by rw [pow_succ]; ring
      _ = ((b - a + 1 : ℕ) : ℝ) / 3 + (1 - (-1 / 2 : ℝ) ^ (b - a + 1)) / 9 := by
            rw [hgeom]; simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hf_sum_shift : ∀ (a b m : ℕ), 1 ≤ a → a ≤ b → b ≤ m →
      ∑ t ∈ Finset.Icc a b, f (m + 1 - t) =
        ((b - a + 1 : ℕ) : ℝ) / 3 +
        (-1 / 2 : ℝ) ^ (m - b) * ((1 - (-1 / 2 : ℝ) ^ (b - a + 1)) / 9) := by
    intro a b m ha hab hbm
    have hbij : ∑ t ∈ Finset.Icc a b, f (m + 1 - t) = ∑ u ∈ Finset.range (b - a + 1), f (m - b + u + 1) :=
      Finset.sum_bij (fun t _ => b - t)
        (fun t ht => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega))
        (fun x hx y hy heq => by have := Finset.mem_Icc.mp hx; have := Finset.mem_Icc.mp hy; omega)
        (fun u hu => ⟨b - u, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hu; omega),
          by have := Finset.mem_range.mp hu; omega⟩)
        (fun t ht => by congr 1; have := Finset.mem_Icc.mp ht; omega)
    rw [hbij]
    calc ∑ u ∈ Finset.range (b - a + 1), (1 - (-1 / 2 : ℝ) ^ (m - b + u + 1)) / 3
        = (∑ _u ∈ Finset.range (b - a + 1), (1 / 3 : ℝ)) +
          (-1 / 2 : ℝ) ^ (m - b) * ((1 / 6 : ℝ) * ∑ u ∈ Finset.range (b - a + 1), (-1 / 2 : ℝ) ^ u) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u _ => by
              rw [show m - b + u + 1 = (m - b) + (u + 1) by omega, pow_add, pow_succ]; ring
      _ = ((b - a + 1 : ℕ) : ℝ) / 3 +
          (-1 / 2 : ℝ) ^ (m - b) * ((1 - (-1 / 2 : ℝ) ^ (b - a + 1)) / 9) := by
            rw [hgeom]; simp [Finset.sum_const, nsmul_eq_mul]; ring
  -- Expand `∑_{t=a}^b d t` in terms of `q (2r)` and `s m`.
  have hsum_d : ∀ (a b : ℕ), 1 ≤ a → a ≤ b → b ≤ 2 * r →
      ∑ t ∈ Finset.Icc a b, d t =
        (∑ t ∈ Finset.Icc a b, f (2 * r + 1 - t)) * q (2 * r) +
        ∑ m ∈ Finset.Icc a (2 * r - 1), (∑ t ∈ Finset.Icc a (min b m), f (m + 1 - t)) * s m := by
    intro a b ha hab hbr
    calc ∑ t ∈ Finset.Icc a b, d t
        = ∑ t ∈ Finset.Icc a b, (f (2 * r + 1 - t) * q (2 * r) +
            ∑ m ∈ Finset.Icc t (2 * r - 1), f (m + 1 - t) * s m) :=
            Finset.sum_congr rfl fun t ht => hd_inv t (by have := Finset.mem_Icc.mp ht; omega)
              (by have := Finset.mem_Icc.mp ht; omega)
      _ = (∑ t ∈ Finset.Icc a b, f (2 * r + 1 - t)) * q (2 * r) +
          ∑ t ∈ Finset.Icc a b, ∑ m ∈ Finset.Icc a (2 * r - 1),
            if t ≤ m then f (m + 1 - t) * s m else 0 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]; congr 1
            refine Finset.sum_congr rfl fun t ht => ?_
            have ht' := Finset.mem_Icc.mp ht
            rw [← Finset.sum_filter]; congr 1; ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      _ = (∑ t ∈ Finset.Icc a b, f (2 * r + 1 - t)) * q (2 * r) +
          ∑ m ∈ Finset.Icc a (2 * r - 1), (∑ t ∈ Finset.Icc a (min b m), f (m + 1 - t)) * s m := by
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_mul, ← Finset.sum_filter]; congr 1; ext t
            simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  have hS1 := hsum_d 1 r le_rfl (by omega) (by omega)
  have hS2 := hsum_d (r + 1) (2 * r) (by omega) (by omega) le_rfl
  have hd1_eq := hd_inv 1 le_rfl (by omega)
  -- Closed form of `q (2r)` coefficients:
  have hq1 : ∑ t ∈ Finset.Icc 1 r, f (2 * r + 1 - t) = (r : ℝ) / 3 + α * (1 - α) / 9 := by
    have h := hf_sum_shift 1 r (2 * r) le_rfl (by omega) (by omega)
    rw [show 2 * r - r = r by omega, show r - 1 + 1 = r by omega] at h
    change _ = (r : ℝ) / 3 + α * ((1 - α) / 9) at h; linarith
  have hq2 : ∑ t ∈ Finset.Icc (r + 1) (2 * r), f (2 * r + 1 - t) = (r : ℝ) / 3 + (1 - α) / 9 := by
    have h := hf_sum (r + 1) (2 * r) (by omega) (by omega)
    rw [show 2 * r - (r + 1) + 1 = r by omega] at h; exact h
  have hd1_q : f (2 * r + 1 - 1) = (1 - α ^ 2) / 3 := by
    dsimp [f, α]; rw [show 2 * r = r + r by omega, pow_add, sq]
  -- Exact identity: `d 1 - lam * (∑_{r+1..2r} d - ∑_{1..r} d) = ∑_{m=1}^{2r-1} W_m * s_m`!
  let W : ℕ → ℝ := fun m =>
    f m - lam * ((if r + 1 ≤ m then ∑ t ∈ Finset.Icc (r + 1) m, f (m + 1 - t) else 0) -
      ∑ t ∈ Finset.Icc 1 (min r m), f (m + 1 - t))
  have hcomb : d 1 - lam * ((∑ t ∈ Finset.Icc (r + 1) (2 * r), d t) - ∑ t ∈ Finset.Icc 1 r, d t) =
      ∑ m ∈ Finset.Icc 1 (2 * r - 1), W m * s m := by
    rw [hd1_eq, hS1, hS2, hq1, hq2]
    have hf1 : (1 - (-1 / 2 : ℝ) ^ (2 * r + 1 - 1)) / 3 = (1 - α ^ 2) / 3 := hd1_q
    have hq_cancel : (1 - α ^ 2) / 3 - lam * (((r : ℝ) / 3 + (1 - α) / 9) - ((r : ℝ) / 3 + α * (1 - α) / 9)) = 0 := by
      dsimp [lam]; field_simp [h1α_ne]; ring
    have hs_ext : ∑ m ∈ Finset.Icc (r + 1) (2 * r - 1), (∑ t ∈ Finset.Icc (r + 1) (min (2 * r) m), f (m + 1 - t)) * s m =
        ∑ m ∈ Finset.Icc 1 (2 * r - 1), (if r + 1 ≤ m then ∑ t ∈ Finset.Icc (r + 1) m, f (m + 1 - t) else 0) * s m := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega) fun m hm => ?_
      have hm' := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      rw [show min (2 * r) m = m by omega]
    have hd1_s : ∑ m ∈ Finset.Icc 1 (2 * r - 1), (1 - (-1 / 2 : ℝ) ^ (m + 1 - 1)) / 3 * s m =
        ∑ m ∈ Finset.Icc 1 (2 * r - 1), f m * s m :=
      Finset.sum_congr rfl fun m _ => by simp [f]
    rw [hf1, hd1_s, hs_ext]
    have hW_eq : ∑ m ∈ Finset.Icc 1 (2 * r - 1), W m * s m =
        (∑ m ∈ Finset.Icc 1 (2 * r - 1), f m * s m) -
        lam * ((∑ m ∈ Finset.Icc 1 (2 * r - 1),
          (if r + 1 ≤ m then ∑ t ∈ Finset.Icc (r + 1) m, f (m + 1 - t) else 0) * s m) -
          (∑ m ∈ Finset.Icc 1 (2 * r - 1), (∑ t ∈ Finset.Icc 1 (min r m), f (m + 1 - t)) * s m)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by dsimp [W]; ring
    rw [hW_eq]
    linear_combination q (2 * r) * hq_cancel
  -- Compute `W m` explicitly and prove `W m ≥ 0` for ALL `1 ≤ m ≤ 2r - 1`!
  have hW_val_lo : ∀ m : ℕ, 1 ≤ m → m ≤ r →
      W m = (1 - (-1 / 2 : ℝ) ^ m) / 3 + lam * ((m : ℝ) / 3 + (1 - (-1 / 2 : ℝ) ^ m) / 9) := by
    intro m hm1 hmr
    dsimp [W]
    rw [ite_eq_right (by omega), show min r m = m by omega, hf_sum 1 m le_rfl hm1,
      show m - 1 + 1 = m by omega]
    dsimp [f]; ring
  have hW_val_hi : ∀ m : ℕ, r + 1 ≤ m → m ≤ 2 * r - 1 →
      W m = (1 - (-1 / 2 : ℝ) ^ m) / 3 +
        lam * (((2 * r - m : ℕ) : ℝ) / 3 +
          (((-1 / 2 : ℝ) ^ (m - r) - (-1 / 2 : ℝ) ^ m) - (1 - (-1 / 2 : ℝ) ^ (m - r))) / 9) := by
    intro m hm1 hmr
    dsimp [W]
    rw [ite_eq_left hm1, show min r m = r by omega,
      hf_sum (r + 1) m (by omega) hm1,
      hf_sum_shift 1 r m le_rfl (by omega) (by omega),
      show m - (r + 1) + 1 = m - r by omega, show r - 1 + 1 = r by omega]
    have hsub_cast : ((r : ℝ) / 3 - ((m - r : ℕ) : ℝ) / 3) = ((2 * r - m : ℕ) : ℝ) / 3 := by
      rw [Nat.cast_sub (by omega : r ≤ m), Nat.cast_sub (by omega : m ≤ 2 * r), Nat.cast_mul, Nat.cast_ofNat]; ring
    dsimp [f]
    have hα_eq : (-1 / 2 : ℝ) ^ r = α := rfl
    rw [hα_eq]
    have heq : (-1 / 2 : ℝ) ^ (m - r) * ((1 - α) / 9) - (1 - (-1 / 2 : ℝ) ^ (m - r)) / 9 =
        (((-1 / 2 : ℝ) ^ (m - r) - (-1 / 2 : ℝ) ^ m) - (1 - (-1 / 2 : ℝ) ^ (m - r))) / 9 := by
      have : (-1 / 2 : ℝ) ^ (m - r) * α = (-1 / 2 : ℝ) ^ m := by
        dsimp [α]; rw [← pow_add, show m - r + r = m by omega]
      linarith
    have hinner : ((m - r : ℕ) : ℝ) / 3 + (1 - (-1 / 2 : ℝ) ^ (m - r)) / 9 -
        ((r : ℝ) / 3 + (-1 / 2 : ℝ) ^ (m - r) * ((1 - α) / 9)) =
        -(((2 * r - m : ℕ) : ℝ) / 3 + (((-1 / 2 : ℝ) ^ (m - r) - (-1 / 2 : ℝ) ^ m) -
          (1 - (-1 / 2 : ℝ) ^ (m - r))) / 9) := by linarith [hsub_cast, heq]
    rw [hinner]; ring
  have hW_nn : ∀ m ∈ Finset.Icc 1 (2 * r - 1), 0 ≤ W m := fun m hm => by
    have ⟨hm1, hmr⟩ := Finset.mem_Icc.mp hm
    by_cases hle : m ≤ r
    · rw [hW_val_lo m hm1 hle]
      have h1 : (-1 / 2 : ℝ) ^ m ≤ 1 := by
        have : |(-1 / 2 : ℝ) ^ m| ≤ 1 := by
          rw [abs_pow]; exact pow_le_one₀ (by norm_num) (by norm_num)
        exact (abs_le.mp this).2
      have h2 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    · rw [hW_val_hi m (by omega) hmr]
      have h1 : (2 * r - m : ℕ) ≥ 1 := by omega
      have h1R : (1 : ℝ) ≤ ((2 * r - m : ℕ) : ℝ) := by exact_mod_cast h1
      have hα1 : |(-1 / 2 : ℝ) ^ (m - r)| ≤ 1 / 2 := by
        rw [abs_pow]; simp only [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
        exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ m - r)).trans_eq (pow_one _)
      have hα2 : |(-1 / 2 : ℝ) ^ m| ≤ 1 / 8 := by
        rw [abs_pow]; simp only [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
        exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 3 ≤ m)).trans_eq (by norm_num)
      have hb1 := abs_le.mp hα1; have hb2 := abs_le.mp hα2
      nlinarith
  -- Wait: for `s_m ≥ 1` (`m ≤ 2r - 2`) and `s_{2r-1} ≥ 2`, `∑ W_m s_m ≥ (∑ W_m) + W_{2r-1}`!
  have hs_ge : ∀ m ∈ Finset.Icc 1 (2 * r - 1), 1 ≤ s m := fun m hm => by
    have ⟨hm1, hmr⟩ := Finset.mem_Icc.mp hm; exact hS m hm1 hmr
  have hs_last : 2 ≤ s (2 * r - 1) := by
    dsimp [s, q]
    rw [show 2 * r - 1 + 1 = 2 * r by omega, hd_zero (2 * r + 1) (by omega)]
    linarith [hSend]
  have hsum_W_ge : (∑ m ∈ Finset.Icc 1 (2 * r - 1), W m) + W (2 * r - 1) ≤
      ∑ m ∈ Finset.Icc 1 (2 * r - 1), W m * s m := by
    have hmem : 2 * r - 1 ∈ Finset.Icc 1 (2 * r - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase (s := Finset.Icc 1 (2 * r - 1)) (f := fun m => W m * s m) hmem]
    have h1 : 2 * W (2 * r - 1) ≤ W (2 * r - 1) * s (2 * r - 1) := by nlinarith [hW_nn _ hmem]
    have h2 : ∑ m ∈ (Finset.Icc 1 (2 * r - 1)).erase (2 * r - 1), W m ≤
        ∑ m ∈ (Finset.Icc 1 (2 * r - 1)).erase (2 * r - 1), W m * s m :=
      Finset.sum_le_sum fun m hm => by
        have hm' := Finset.mem_of_mem_erase hm
        nlinarith [hW_nn m hm', hs_ge m hm']
    linarith
  -- Evaluate `∑_{m=1}^{2r-1} W m` and `W (2r - 1)` in exact closed form!
  have hsum_W : (∑ m ∈ Finset.Icc 1 (2 * r - 1), W m) =
      (((2 : ℝ) ^ r + (-1 : ℝ) ^ r) / ((2 : ℝ) ^ r - (-1 : ℝ) ^ r)) * (r : ℝ) ^ 2 +
        (2 / 3 : ℝ) * (r : ℝ) :=
    jacobsthal_weight_sum hr hgeom W hW_val_lo hW_val_hi
  have hW_last_nn : 0 ≤ W (2 * r - 1) := hW_nn _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  linarith [hcomb, hsum_W_ge, hsum_W, hW_last_nn, mul_nonneg (le_of_lt hlam_pos) (sub_nonneg.mpr hpow)]

/-- **`MR-5B` (Exact All-`(k, r)` Telescoping Identity & Quadratic Girth-Degree Law):**
    For all `k ≥ 3` and `2 * r ≥ k`, any shell sequence `d_1..d_{2r}` obeying
    `∑_{1..r} d ≤ ∑_{r+1..2r} d`, `d_t ≥ 1`, and `Q_t - Q_{t+1} ≥ 1` forces
    `d_1 ≥ Ω_k(r^2)` explicitly! -/
theorem mr5_allK_quadratic_girth_degree_oaiK {r k : ℕ} (hk : 3 ≤ k) (hk2r : k ≤ 2 * r)
    (d : ℕ → ℝ) (hd_zero : ∀ t, 2 * r < t → d t = 0)
    (hd_pos : ∀ t, 1 ≤ t → t ≤ 2 * r → 1 ≤ d t)
    (hpow : ∑ t ∈ Finset.Icc 1 r, d t ≤ ∑ t ∈ Finset.Icc (r + 1) (2 * r), d t)
    (hS : ∀ t, 1 ≤ t → t ≤ 2 * r - 1 →
      1 ≤ (∑ j ∈ Finset.range (k - 1), ((k - 1 - j : ℕ) : ℝ) * d (t + j)) -
          (∑ j ∈ Finset.range (k - 1), ((k - 1 - j : ℕ) : ℝ) * d (t + 1 + j))) :
    let Q : ℕ → ℝ := fun t => ∑ j ∈ Finset.range (k - 1), ((k - 1 - j : ℕ) : ℝ) * d (t + j)
    let B : ℕ → ℝ := fun a => ∑ j ∈ Finset.range (k - 2), (((k - 1 - j) * (k - 2 - j) / 2 : ℕ) : ℝ) * d (a + j)
    ((k : ℝ) * ((k : ℝ) - 1) / 2) * ((∑ t ∈ Finset.Icc (r + 1) (2 * r), d t) - ∑ t ∈ Finset.Icc 1 r, d t) =
      ((∑ t ∈ Finset.Icc (r + 1) (2 * r), Q t) - ∑ t ∈ Finset.Icc 1 r, Q t) +
      2 * B (r + 1) - B 1 ∧
    (r : ℝ) ^ 2 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) * (2 * (k : ℝ) - 3) / 2 * d 1 := by
  intro Q B
  have hB_eq : ∀ s : ℕ, B s =
      ∑ j ∈ Finset.range (k - 2), (((k - 1 - j) * (k - 2 - j) : ℕ) : ℝ) / 2 * d (s + j) := fun s => by
    refine Finset.sum_congr rfl fun j _ => ?_; congr 1
    have heven : 2 ∣ (k - 1 - j) * (k - 2 - j) := by
      have : k - 2 - j = (k - 1 - j) - 1 := by omega
      rw [this]; exact (Nat.even_mul_pred_self (k - 1 - j)).two_dvd
    obtain ⟨c, hc⟩ := heven; rw [hc, Nat.mul_div_cancel_left _ (by omega)]; push_cast; ring
  have hB_diff : ∀ t : ℕ,
      Q t + B t - B (t + 1) = ((k : ℝ) * ((k : ℝ) - 1) / 2) * d t := by
    intro t
    rw [hB_eq t, hB_eq (t + 1)]
    have hB_split :
        ∑ j ∈ Finset.range (k - 2), (((k - 1 - j) * (k - 2 - j) : ℕ) : ℝ) / 2 * d (t + j) =
          (((k - 1) * (k - 2) : ℕ) : ℝ) / 2 * d t +
          ∑ j ∈ Finset.range (k - 2), (((k - 2 - j) * (k - 3 - j) : ℕ) : ℝ) / 2 * d (t + 1 + j) := by
      rw [show k - 2 = (k - 3) + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ]
      have hzero : (((k - 3 + 1 - (k - 3)) * (k - 3 - (k - 3)) : ℕ) : ℝ) / 2 * d (t + 1 + (k - 3)) = 0 := by
        simp
      rw [hzero, add_zero]
      have hsum : ∑ j ∈ Finset.range (k - 3),
          (((k - 1 - (j + 1)) * (k - 3 + 1 - (j + 1)) : ℕ) : ℝ) / 2 * d (t + (j + 1)) =
          ∑ j ∈ Finset.range (k - 3),
          (((k - 3 + 1 - j) * (k - 3 - j) : ℕ) : ℝ) / 2 * d (t + 1 + j) :=
        Finset.sum_congr rfl fun j _ => by
          rw [show k - 1 - (j + 1) = k - 3 + 1 - j by omega,
              show k - 3 + 1 - (j + 1) = k - 3 - j by omega,
              show t + (j + 1) = t + 1 + j by omega]
      rw [hsum]; simp [add_comm]
    have hQ_split : Q t = ((k - 1 : ℕ) : ℝ) * d t +
        ∑ j ∈ Finset.range (k - 2), ((k - 2 - j : ℕ) : ℝ) * d (t + 1 + j) := by
      dsimp [Q]
      rw [show k - 1 = (k - 2) + 1 by omega, Finset.sum_range_succ']
      have hsum : ∑ j ∈ Finset.range (k - 2), ((k - 2 + 1 - (j + 1) : ℕ) : ℝ) * d (t + (j + 1)) =
          ∑ j ∈ Finset.range (k - 2), ((k - 2 - j : ℕ) : ℝ) * d (t + 1 + j) :=
        Finset.sum_congr rfl fun j _ => by
          rw [show k - 2 + 1 - (j + 1) = k - 2 - j by omega, show t + (j + 1) = t + 1 + j by omega]
      rw [hsum]; simp [add_comm]
    have htail :
        (∑ j ∈ Finset.range (k - 2), ((k - 2 - j : ℕ) : ℝ) * d (t + 1 + j)) +
        (∑ j ∈ Finset.range (k - 2), (((k - 2 - j) * (k - 3 - j) : ℕ) : ℝ) / 2 * d (t + 1 + j)) -
        (∑ j ∈ Finset.range (k - 2), (((k - 1 - j) * (k - 2 - j) : ℕ) : ℝ) / 2 * d (t + 1 + j)) = 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_lt : j < k - 2 := Finset.mem_range.mp hj
      have hc1 : ((k - 1 - j : ℕ) : ℝ) = ((k - 2 - j : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : k - 1 - j = k - 2 - j + 1)
      have hc2 : ((k - 3 - j : ℕ) : ℝ) =
          if j = k - 3 then 0 else ((k - 2 - j : ℕ) : ℝ) - 1 := by
        by_cases hlast : j = k - 3
        · simp [hlast]
        · rw [ite_eq_right hlast]
          have : (k - 2 - j : ℕ) = k - 3 - j + 1 := by omega
          have hR : ((k - 2 - j : ℕ) : ℝ) = ((k - 3 - j : ℕ) : ℝ) + 1 := by exact_mod_cast this
          linarith
      push_cast; rw [hc1, hc2]
      by_cases hlast : j = k - 3
      · subst hlast
        have h1 : ((k - 2 - (k - 3) : ℕ) : ℝ) = 1 := by
          exact_mod_cast (by omega : k - 2 - (k - 3) = 1)
        simp [h1]
      · rw [ite_eq_right hlast]; ring
    have hhead : ((k - 1 : ℕ) : ℝ) + (((k - 1) * (k - 2) : ℕ) : ℝ) / 2 =
        (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)]
      push_cast; ring
    rw [hQ_split, hB_split]
    linarith [htail, congrArg (· * d t) hhead]
  have htri_sum : ∀ (a b : ℕ), a ≤ b →
      (∑ t ∈ Finset.Icc a b, Q t) + B a - B (b + 1) =
        ((k : ℝ) * ((k : ℝ) - 1) / 2) * ∑ t ∈ Finset.Icc a b, d t := by
    intro a b hab
    induction hd' : b - a generalizing b with
    | zero =>
        have hba : b = a := by omega
        subst hba
        simp only [Finset.Icc_self, Finset.sum_singleton]
        exact hB_diff b
    | succ m ih =>
        have hsplit : Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hb_not : b ∉ Finset.Icc a (b - 1) := by simp; omega
        have hih := ih (b - 1) (by omega) (by omega)
        rw [show b - 1 + 1 = b by omega] at hih
        rw [hsplit, Finset.sum_insert hb_not, Finset.sum_insert hb_not, mul_add]
        linarith [hih, hB_diff b]
  have hB_end : B (2 * r + 1) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [hd_zero (2 * r + 1 + j) (by omega)]
  have htele_id :
      ((k : ℝ) * ((k : ℝ) - 1) / 2) *
          ((∑ t ∈ Finset.Icc (r + 1) (2 * r), d t) - ∑ t ∈ Finset.Icc 1 r, d t) =
        ((∑ t ∈ Finset.Icc (r + 1) (2 * r), Q t) - ∑ t ∈ Finset.Icc 1 r, Q t) +
          2 * B (r + 1) - B 1 := by
    have h1 := htri_sum 1 r (by omega)
    have h2 := htri_sum (r + 1) (2 * r) (by omega)
    rw [hB_end, sub_zero] at h2
    linarith
  refine ⟨htele_id, ?_⟩
  have hQ_drop : ∀ (a b : ℕ), 1 ≤ a → a ≤ b → b ≤ 2 * r → ((b - a : ℕ) : ℝ) ≤ Q a - Q b := by
    intro a b ha hab hbr
    induction hd' : b - a generalizing b with
    | zero =>
        have hba : b = a := by omega
        subst hba; simp
    | succ m ih =>
        have hih := ih (b - 1) (by omega) (by omega) (by omega)
        have hs : 1 ≤ Q (b - 1) - Q b := by
          have := hS (b - 1) (by omega) (by omega)
          rwa [show b - 1 + 1 = b by omega] at this
        push_cast; linarith
  have hQ_gap : (r : ℝ) ^ 2 ≤ (∑ t ∈ Finset.Icc 1 r, Q t) - ∑ t ∈ Finset.Icc (r + 1) (2 * r), Q t := by
    have hbij : ∑ t ∈ Finset.Icc (r + 1) (2 * r), Q t = ∑ t ∈ Finset.Icc 1 r, Q (t + r) :=
      Finset.sum_bij (fun t _ => t - r)
        (fun t ht => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp ht; omega))
        (fun x hx y hy h => by have := Finset.mem_Icc.mp hx; have := Finset.mem_Icc.mp hy; omega)
        (fun t ht => ⟨t + r, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp ht; omega), by omega⟩)
        (fun t ht => by congr 1; have := Finset.mem_Icc.mp ht; omega)
    rw [hbij, ← Finset.sum_sub_distrib]
    calc (r : ℝ) ^ 2 = ∑ _t ∈ Finset.Icc 1 r, (r : ℝ) := by
            simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring
      _ ≤ ∑ t ∈ Finset.Icc 1 r, (Q t - Q (t + r)) :=
            Finset.sum_le_sum fun t ht => by
              have ⟨ht1, htr⟩ := Finset.mem_Icc.mp ht
              have := hQ_drop t (t + r) ht1 (by omega) (by omega)
              simpa [Nat.add_sub_cancel_left] using this
  have hpow_nn : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) *
      ((∑ t ∈ Finset.Icc (r + 1) (2 * r), d t) - ∑ t ∈ Finset.Icc 1 r, d t) := by
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact mul_nonneg (by nlinarith) (sub_nonneg.mpr hpow)
  have hr2_le : (r : ℝ) ^ 2 ≤ 2 * B (r + 1) - B 1 := by linarith
  have hd_nn : ∀ t : ℕ, 1 ≤ t → 0 ≤ d t := fun t ht1 => by
    by_cases h2 : t ≤ 2 * r
    · linarith [hd_pos t ht1 h2]
    · simp [hd_zero t (by omega)]
  have h2B_le : 2 * B (r + 1) ≤ ((k : ℝ) - 2) * Q (r + 1) := by
    rw [hB_eq (r + 1), Finset.mul_sum, Finset.mul_sum]
    have hQ_sub : ∑ j ∈ Finset.range (k - 2), ((k - 1 - j : ℕ) : ℝ) * d (r + 1 + j) ≤ Q (r + 1) := by
      dsimp [Q]; rw [show k - 1 = (k - 2) + 1 by omega, Finset.sum_range_succ]
      have hterm : 0 ≤ ((k - 2 + 1 - (k - 2) : ℕ) : ℝ) * d (r + 1 + (k - 2)) :=
        mul_nonneg (Nat.cast_nonneg _) (hd_nn _ (by omega))
      linarith
    have hle1 : ∑ j ∈ Finset.range (k - 2),
        2 * ((((k - 1 - j) * (k - 2 - j) : ℕ) : ℝ) / 2 * d (r + 1 + j)) ≤
        ∑ j ∈ Finset.range (k - 2), ((k : ℝ) - 2) * (((k - 1 - j : ℕ) : ℝ) * d (r + 1 + j)) :=
      Finset.sum_le_sum fun j _ => by
        have hk2_ge : ((k - 2 - j : ℕ) : ℝ) ≤ (k : ℝ) - 2 := by
          rw [show (k : ℝ) - 2 = ((k - 2 : ℕ) : ℝ) by
            rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num]
          exact_mod_cast (Nat.sub_le (k - 2) j)
        have hcoef : 0 ≤ ((k - 1 - j : ℕ) : ℝ) * d (r + 1 + j) :=
          mul_nonneg (Nat.cast_nonneg _) (hd_nn _ (by omega))
        push_cast; nlinarith
    rw [Finset.mul_sum] at *
    have hk2_nn : 0 ≤ (k : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    exact hle1.trans (by rw [← Finset.mul_sum, ← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hQ_sub hk2_nn)
  have hQ_mono : Q (r + 1) ≤ Q 1 := by
    have := hQ_drop 1 (r + 1) le_rfl (by omega) (by omega)
    have hnn : (0 : ℝ) ≤ ((r + 1 - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hk2_nn : 0 ≤ (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hdiff_le : ((k : ℝ) - 2) * Q 1 - B 1 ≤
      ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 * ∑ j ∈ Finset.range (k - 1), d (1 + j) := by
    rw [hB_eq 1, show Q 1 = ∑ j ∈ Finset.range (k - 1), ((k - 1 - j : ℕ) : ℝ) * d (1 + j) from rfl,
      show ∑ j ∈ Finset.range (k - 2), (((k - 1 - j) * (k - 2 - j) : ℕ) : ℝ) / 2 * d (1 + j) =
        ∑ j ∈ Finset.range (k - 1), (((k - 1 - j) * (k - 2 - j) : ℕ) : ℝ) / 2 * d (1 + j) by
        rw [show k - 1 = (k - 2) + 1 by omega, Finset.sum_range_succ]; simp,
      Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_lt : j < k - 1 := Finset.mem_range.mp hj
    have hd_j : 0 ≤ d (1 + j) := hd_nn (1 + j) (by omega)
    have hcoeff_le : ((k : ℝ) - 2) * ((k - 1 - j : ℕ) : ℝ) -
        (((k - 1 - j) * (k - 2 - j) : ℕ) : ℝ) / 2 ≤
        ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 := by
      have hk1 : ((k - 1 - j : ℕ) : ℝ) = (k : ℝ) - 1 - (j : ℝ) := by
        rw [Nat.cast_sub (by omega : j ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      push_cast; rw [hk1]
      by_cases hlast : j = k - 2
      · subst hlast
        have h0 : k - 2 - (k - 2) = 0 := by omega
        have hk2_eq : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
        simp only [h0, Nat.cast_zero, mul_zero, zero_div, sub_zero, hk2_eq]
        have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      · have hj_le : j ≤ k - 2 := by omega
        have hk2 : ((k - 2 - j : ℕ) : ℝ) = (k : ℝ) - 2 - (j : ℝ) := by
          rw [Nat.cast_sub hj_le, Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
        rw [hk2]
        have hjR : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        cases j with
        | zero => simp; linarith
        | succ j' =>
            have hj1 : (1 : ℝ) ≤ ((j' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j' + 1)
            nlinarith
    nlinarith
  have hsum_d_le : ∑ j ∈ Finset.range (k - 1), d (1 + j) ≤ (k : ℝ) * d 1 := by
    have hS1 : 0 ≤ Q 1 - Q 2 := by linarith [hS 1 le_rfl (by omega)]
    have hQ1_sp : Q 1 = ((k - 1 : ℕ) : ℝ) * d 1 +
        ∑ j ∈ Finset.range (k - 2), ((k - 2 - j : ℕ) : ℝ) * d (2 + j) := by
      dsimp [Q]; rw [show k - 1 = (k - 2) + 1 by omega, Finset.sum_range_succ']
      have hc : ∑ j ∈ Finset.range (k - 2), ((k - 2 + 1 - (j + 1) : ℕ) : ℝ) * d (1 + (j + 1)) =
          ∑ j ∈ Finset.range (k - 2), ((k - 2 - j : ℕ) : ℝ) * d (2 + j) :=
        Finset.sum_congr rfl fun j _ => by
          rw [show k - 2 + 1 - (j + 1) = k - 2 - j by omega, show 1 + (j + 1) = 2 + j by omega]
      rw [hc]; simp [add_comm]
    have hQ2_sp : Q 2 = (∑ j ∈ Finset.range (k - 2), ((k - 1 - j : ℕ) : ℝ) * d (2 + j)) +
        d (2 + (k - 2)) := by
      dsimp [Q]; rw [show k - 1 = (k - 2) + 1 by omega, Finset.sum_range_succ]
      have h1 : ((k - 2 + 1 - (k - 2) : ℕ) : ℝ) = 1 := by
        exact_mod_cast (by omega : k - 2 + 1 - (k - 2) = 1)
      have h2 : ∑ j ∈ Finset.range (k - 2), ((k - 2 + 1 - j : ℕ) : ℝ) * d (2 + j) =
          ∑ j ∈ Finset.range (k - 2), ((k - 1 - j : ℕ) : ℝ) * d (2 + j) :=
        Finset.sum_congr rfl fun j _ => by congr 1; congr 1; omega
      rw [h1, one_mul, h2]
    have hsub_eq : Q 2 - Q 1 = (∑ j ∈ Finset.range (k - 2), d (2 + j)) + d (2 + (k - 2)) -
        ((k - 1 : ℕ) : ℝ) * d 1 := by
      rw [hQ1_sp, hQ2_sp]
      have : (∑ j ∈ Finset.range (k - 2), ((k - 1 - j : ℕ) : ℝ) * d (2 + j)) -
          (∑ j ∈ Finset.range (k - 2), ((k - 2 - j : ℕ) : ℝ) * d (2 + j)) =
          ∑ j ∈ Finset.range (k - 2), d (2 + j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_lt : j < k - 2 := Finset.mem_range.mp hj
        have : ((k - 1 - j : ℕ) : ℝ) = ((k - 2 - j : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : k - 1 - j = k - 2 - j + 1)
        rw [this]; ring
      linarith
    have hsum_sp : ∑ j ∈ Finset.range (k - 1), d (1 + j) =
        d 1 + ∑ j ∈ Finset.range (k - 2), d (2 + j) := by
      rw [show k - 1 = (k - 2) + 1 by omega, Finset.sum_range_succ']
      have hc : ∑ j ∈ Finset.range (k - 2), d (1 + (j + 1)) =
          ∑ j ∈ Finset.range (k - 2), d (2 + j) :=
        Finset.sum_congr rfl fun j _ => by congr 1; omega
      rw [hc]; simp [add_comm]
    have hdk_nn : 0 ≤ d (2 + (k - 2)) := hd_nn _ (by omega)
    have hk1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hk1_eq] at hsub_eq
    linarith [hS1, hsub_eq, hsum_sp, hdk_nn]
  have hcoef_nn : 0 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 := by
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd1_nn : 0 ≤ d 1 := hd_nn 1 le_rfl
  calc (r : ℝ) ^ 2
      ≤ 2 * B (r + 1) - B 1 := hr2_le
    _ ≤ ((k : ℝ) - 2) * Q (r + 1) - B 1 := by linarith
    _ ≤ ((k : ℝ) - 2) * Q 1 - B 1 := by nlinarith
    _ ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 * ∑ j ∈ Finset.range (k - 1), d (1 + j) := hdiff_le
    _ ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 * ((k : ℝ) * d 1) :=
          mul_le_mul_of_nonneg_left hsum_d_le hcoef_nn
    _ ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) * (2 * (k : ℝ) - 3) / 2 * d 1 := by
          have hk_le : (k : ℝ) ≤ 2 * (k : ℝ) - 3 := by linarith
          have hf_nn : 0 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 * d 1 := mul_nonneg hcoef_nn hd1_nn
          nlinarith

/-- Helper: vertex- and arc-minimal unweighted `OAI(k)` CE in `QFree(m)` preserving `outDeg ≤ D0`. -/
lemma exists_minimal_oaiK_ce_with_max_outDeg {n k m dMax : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m)
    (D0 : OrientedDigraph n) (hfree0 : ¬D0.hasDirectedCycleLe m)
    (hce0 : ∀ u : Fin n, (D0.kStrictBall k u).card < k * D0.outDeg u)
    (hmax0 : ∀ u : Fin n, D0.outDeg u ≤ dMax) (hn : 0 < n) :
    ∃ (v0 : ℕ) (_hv0 : 0 < v0) (D : OrientedDigraph v0),
      v0 ≤ n ∧ ¬D.hasDirectedCycleLe m ∧
      (∀ u : Fin v0, D.outDeg u ≤ dMax) ∧
      (∀ a b : Fin v0, ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t a b) ∧
      (∀ u : Fin v0, (D.kStrictBall k u).card < k * D.outDeg u) ∧
      SubsetDeficitK k D := by
  classical
  let IsCE (v : ℕ) (D : OrientedDigraph v) : Prop :=
    ¬D.hasDirectedCycleLe m ∧ (∀ u : Fin v, D.outDeg u ≤ dMax) ∧
    ∀ u : Fin v, (D.kStrictBall k u).card < k * D.outDeg u
  have hex_v : ∃ v : ℕ, 0 < v ∧ ∃ D : OrientedDigraph v, IsCE v D :=
    ⟨n, hn, D0, hfree0, hmax0, hce0⟩
  let v0 : ℕ := Nat.find hex_v
  have hv0_pos : 0 < v0 := (Nat.find_spec hex_v).1
  have hv0_le : v0 ≤ n := Nat.find_min' hex_v ⟨hn, D0, hfree0, hmax0, hce0⟩
  have hex_a : ∃ c : ℕ, ∃ D : OrientedDigraph v0, IsCE v0 D ∧ arcCount D = c := by
    obtain ⟨D, hD⟩ := (Nat.find_spec hex_v).2; exact ⟨arcCount D, D, hD, rfl⟩
  obtain ⟨D, ⟨hD_free_m, hD_max, hD_ce⟩, hD_arc⟩ := Nat.find_spec hex_a
  have hD_free_k : ¬D.hasDirectedCycleLe k := D.not_hasDirectedCycleLe_of_le hkm hD_free_m
  have hnoSink : ∀ S : Finset (Fin v0), S.Nonempty → S.card < v0 →
      ∃ u ∈ S, ∃ v ∉ S, D.adj u v = true := by
    intro S hSne hSlt; by_contra hall; push Not at hall
    have hclosed : ∀ u ∈ S, ∀ v, D.adj u v = true → v ∈ S := fun u hu v huv => by
      by_contra hv; exact absurd huv (hall u hu v hv)
    let eS : Fin S.card ≃ {u : Fin v0 // u ∈ S} := S.equivFin.symm
    let DS : OrientedDigraph S.card :=
      { adj := fun a b => D.adj (eS a).1 (eS b).1
        irrefl := fun _ => D.irrefl _
        antisymm := fun _ _ hab => D.antisymm _ _ hab }
    have hproj : ∀ (s : ℕ) (p q : Fin S.card), DS.hasWalk s p q → D.hasWalk s (eS p).1 (eS q).1 := by
      intro s; induction s with
      | zero => intro p q h; change p = q at h; subst h; rfl
      | succ s ih => intro p q ⟨w, hpw, hwq⟩; exact ⟨(eS w).1, hpw, ih w q hwq⟩
    have hDS_deg : ∀ a : Fin S.card, DS.outDeg a = D.outDeg (eS a).1 := fun a =>
      Finset.card_bij (fun b _ => (eS b).1)
        (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
        (fun _ _ _ _ h => eS.injective (Subtype.ext h))
        (fun v hv => by
          have huv := (Finset.mem_filter.mp hv).2
          exact ⟨eS.symm ⟨v, hclosed (eS a).1 (eS a).2 v huv⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              show D.adj (eS a).1 (eS (eS.symm ⟨v, _⟩)).1 = true; simpa using huv⟩, by simp⟩)
    have hDS_ce : ∀ a : Fin S.card, (DS.kStrictBall k a).card < k * DS.outDeg a := fun a => by
      have hbl : (DS.kStrictBall k a).card ≤ (D.kStrictBall k (eS a).1).card :=
        Finset.card_le_card_of_injOn (fun b => (eS b).1)
          (fun b hb => by
            obtain ⟨hne, hbm⟩ := Finset.mem_erase.mp hb
            obtain ⟨t, h1, h2, hw⟩ := (DS.cumBall_eq_true_iff k a b).mp (Finset.mem_filter.mp hbm).2
            exact Finset.mem_erase.mpr ⟨fun heq => hne (eS.injective (Subtype.ext heq)),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (D.cumBall_eq_true_iff k (eS a).1 _).mpr ⟨t, h1, h2, hproj t a b hw⟩⟩⟩)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
      have := hD_ce (eS a).1; rw [hDS_deg a]; omega
    exact Nat.find_min hex_v hSlt ⟨Finset.card_pos.mpr hSne, DS,
      fun ⟨t, h1, h2, a, ha⟩ => hD_free_m ⟨t, h1, h2, (eS a).1, hproj t a a ha⟩,
      fun a => by rw [hDS_deg a]; exact hD_max (eS a).1, hDS_ce⟩
  -- Strong connectivity from `hnoSink`!
  have hsc : ∀ a b : Fin v0, ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t a b := fun a b => by
    let R : Finset (Fin v0) := Finset.univ.filter fun w => ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t a w
    have hRne : R.Nonempty := by
      have h1 : ({a} : Finset (Fin v0)).card < v0 := by
        by_contra hle; push Not at hle
        have hv1 : v0 = 1 := by simp at hle; omega
        have h0 := hD_ce a
        have hd0 : D.outDeg a = 0 := by
          unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _; rw [show j = a from Fin.ext (by omega), D.irrefl]; decide
        rw [hd0, Nat.mul_zero] at h0; omega
      obtain ⟨u, hu, v, _, huv⟩ := hnoSink {a} (Finset.singleton_nonempty a) h1
      rw [Finset.mem_singleton.mp hu] at huv
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, le_rfl, ⟨v, huv, rfl⟩⟩⟩
    by_contra hb
    have hbR : b ∉ R := fun h => hb (Finset.mem_filter.mp h).2
    have hRlt : R.card < v0 := by
      have hss : R ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun heq => hbR (by rw [heq]; exact Finset.mem_univ b)
      simpa using Finset.card_lt_card hss
    obtain ⟨u, huR, v, hvR, huv⟩ := hnoSink R hRne hRlt
    obtain ⟨t, ht1, hw⟩ := (Finset.mem_filter.mp huR).2
    exact hvR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t + 1, by omega,
      D.hasWalk_trans hw ⟨v, huv, rfl⟩⟩)
  -- `SubsetDeficitK k D` follows verbatim from `oaiK_reduction_preserves_qfree` (since `Ds` only drops arcs!).
  have hdef : SubsetDeficitK k D := by
    let r : Fin v0 → Fin v0 → Prop := fun u v => D.adj u v = true
    intro S hSne hSuniv
    have hltS : S.card < v0 := by
      simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hSuniv⟩)
    obtain ⟨u0, hu0, w0, hw0, huw0⟩ := hnoSink S hSne hltS
    rw [D.kOutShellUnion_eq_relShellUnion, D.kOutImage_eq_relImage]
    let I0 : Finset (Fin v0) := relImage r S ∩ S
    let E : Finset (Fin v0) := relImage r S \ S
    have hE' : E.Nonempty := ⟨w0, Finset.mem_sdiff.mpr
      ⟨mem_relImage.mpr ⟨u0, hu0, huw0⟩, hw0⟩⟩
    have hlt : deficitPotentialK r k S E < k * E.card := by
      refine strict_deficit_of_augmentation_mul k E hE' (deficitPotentialK r k S)
        (deficitPotentialK_empty r k S) ?_
      intro T hTE hTne
      let Ds : OrientedDigraph v0 :=
        { adj := fun x y => D.adj x y && !(decide (x ∈ S) && decide (y ∈ E \ T))
          irrefl := fun x => by simp [D.irrefl]
          antisymm := fun x y hxy => by
            simp only [Bool.and_eq_true] at hxy; simp [D.antisymm x y hxy.1] }
      let s : Fin v0 → Fin v0 → Prop := fun x y => Ds.adj x y = true
      have hs_iff : ∀ x y, s x y ↔ r x y ∧ ¬(x ∈ S ∧ y ∈ E \ T) := fun x y => by
        simp [s, Ds, r, Bool.and_eq_true, decide_eq_false_iff_not]; tauto
      have hs_sub : ∀ x y, s x y → r x y := fun x y h => ((hs_iff x y).mp h).1
      have hDs_free_m : ¬Ds.hasDirectedCycleLe m := fun ⟨t, h1, h2, v, hv⟩ =>
        hD_free_m ⟨t, h1, h2, v, (HasWalkRel_adj_iff D t v v).mp
          (((HasWalkRel_adj_iff Ds t v v).mpr hv).mono hs_sub)⟩
      have hDs_max : ∀ x : Fin v0, Ds.outDeg x ≤ dMax := fun x =>
        (Finset.card_le_card fun y hy => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hs_sub x y (Finset.mem_filter.mp hy).2⟩).trans (hD_max x)
      have hrem : (E \ T).Nonempty := by
        by_contra hempty; apply hTne
        exact Finset.Subset.antisymm hTE fun y hy => by
          by_contra hyT; exact hempty ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyT⟩⟩
      obtain ⟨b, hb⟩ := hrem
      obtain ⟨a, haS, hab⟩ := mem_relImage.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).1
      have harc_lt : arcCount Ds < arcCount D := by
        rw [arcCount_eq_sum_ite, arcCount_eq_sum_ite]
        refine Finset.sum_lt_sum (fun x _ => Finset.sum_le_sum fun y _ => by
          by_cases h : Ds.adj x y = true
          · rw [ite_eq_left h, ite_eq_left (hs_sub x y h)]
          · rw [ite_eq_right h]; exact Nat.zero_le _)
          ⟨a, Finset.mem_univ a, Finset.sum_lt_sum (fun y _ => by
            by_cases h : Ds.adj a y = true
            · rw [ite_eq_left h, ite_eq_left (hs_sub a y h)]
            · rw [ite_eq_right h]; exact Nat.zero_le _)
            ⟨b, Finset.mem_univ b, by have hDab : D.adj a b = true := hab; simp [Ds, hDab, haS, hb]⟩⟩
      have hgood : ∃ u : Fin v0, k * Ds.outDeg u ≤ (Ds.kStrictBall k u).card := by
        by_contra hall; push Not at hall
        exact (Nat.not_le_of_lt (hD_arc ▸ harc_lt))
          (Nat.find_min' hex_a ⟨Ds, ⟨hDs_free_m, hDs_max, hall⟩, rfl⟩)
      obtain ⟨u, hu⟩ := hgood
      have hDs_free_k : ¬Ds.hasDirectedCycleLe k := Ds.not_hasDirectedCycleLe_of_le hkm hDs_free_m
      rw [Ds.kStrictBall_eq_kOutBall hDs_free_k, Ds.kOutBall_eq_relBall] at hu
      change k * Ds.outDeg u ≤ (relBall s k u).card at hu
      have huS : u ∈ S := by
        by_contra hnotS
        have hOut : Ds.outDeg u = D.outDeg u := by
          unfold OrientedDigraph.outDeg; congr 1; ext y; simp [OrientedDigraph.outNbrs, Ds, hnotS]
        have hBall : (relBall s k u).card ≤ (D.kStrictBall k u).card := by
          rw [D.kStrictBall_eq_kOutBall hD_free_k, D.kOutBall_eq_relBall]
          exact Finset.card_le_card fun y hy => by
            obtain ⟨t, h1, h2, hw⟩ := mem_relBall.mp hy
            exact mem_relBall.mpr ⟨t, h1, h2, hw.mono hs_sub⟩
        rw [hOut] at hu; have := hD_ce u; omega
      let Q : Finset (Fin v0) := (relImage r {u}) \ (relImage s {u})
      have hQout : Q ⊆ relImage r {u} := Finset.sdiff_subset
      have hQsub : Q ⊆ E \ T := fun y hy => by
        obtain ⟨hr_y, hs_y⟩ := Finset.mem_sdiff.mp hy
        obtain ⟨x, hx, hxy⟩ := mem_relImage.mp hr_y
        rw [Finset.mem_singleton.mp hx] at hxy
        by_contra hnot
        exact hs_y (mem_relImage.mpr ⟨u, Finset.mem_singleton_self u, (hs_iff u y).mpr ⟨hxy, fun ⟨_, h⟩ => hnot h⟩⟩)
      have hOut_card : (relImage s {u}).card + Q.card = (relImage r {u}).card := by
        rw [add_comm]
        exact Finset.card_sdiff_add_card_eq_card fun y hy => by
          obtain ⟨x, hx, hxy⟩ := mem_relImage.mp hy
          exact mem_relImage.mpr ⟨x, hx, hs_sub x y hxy⟩
      have hQne : Q.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        have hBall : (relBall s k u).card ≤ (D.kStrictBall k u).card := by
          rw [D.kStrictBall_eq_kOutBall hD_free_k, D.kOutBall_eq_relBall]
          exact Finset.card_le_card fun y hy => by
            obtain ⟨t, h1, h2, hw⟩ := mem_relBall.mp hy
            exact mem_relBall.mpr ⟨t, h1, h2, hw.mono hs_sub⟩
        have hOut : Ds.outDeg u = D.outDeg u := by
          have hs_eq : Ds.outNbrs u = relImage s {u} := by ext v; simp [s, OrientedDigraph.outNbrs, mem_relImage]
          have hr_eq : D.outNbrs u = relImage r {u} := by ext v; simp [r, OrientedDigraph.outNbrs, mem_relImage]
          change (Ds.outNbrs u).card = (D.outNbrs u).card
          rw [hs_eq, hr_eq, ← hOut_card, he, Finset.card_empty, add_zero]
        rw [hOut] at hu; have := hD_ce u; omega
      have hreach : ∀ (t : ℕ), 1 ≤ t → ∀ (x z : Fin v0), x ∈ S → HasWalkRel s t x z →
          z ∈ I0 ∪ T ∨ ∃ y ∈ T, ∃ j : ℕ, 1 ≤ j ∧ j < t ∧ HasWalkRel r j y z := by
        intro t; induction t with
        | zero => intro h; omega
        | succ t ih =>
            intro _ x z hxS hxz
            cases t with
            | zero =>
                obtain ⟨w, hxw, hwz⟩ := hxz; change w = z at hwz; subst w
                have ⟨hrxz, hns⟩ := (hs_iff x z).mp hxw
                have hmem : z ∈ relImage r S := mem_relImage.mpr ⟨x, hxS, hrxz⟩
                by_cases hzS : z ∈ S
                · exact Or.inl (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hmem, hzS⟩))
                · by_cases hzT : z ∈ T
                  · exact Or.inl (Finset.mem_union_right _ hzT)
                  · exact False.elim (hns ⟨hxS, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hmem, hzS⟩, hzT⟩⟩)
            | succ t' =>
                have hsplit : ∀ (d : ℕ) (p : Fin v0), HasWalkRel s (d + 1) p z →
                    ∃ y : Fin v0, HasWalkRel s d p y ∧ s y z := by
                  intro d; induction d with
                  | zero => intro p ⟨w, hpw, hwz⟩; change w = z at hwz; subst hwz; exact ⟨p, rfl, hpw⟩
                  | succ d ihd => intro p ⟨w, hpw, hwz⟩; obtain ⟨y, hwy, hyz⟩ := ihd w hwz; exact ⟨y, ⟨w, hpw, hwy⟩, hyz⟩
                obtain ⟨y, hxy, hyz⟩ := hsplit (t' + 1) x hxz
                have ⟨hryz, hns⟩ := (hs_iff y z).mp hyz
                rcases ih (by omega) x y hxS hxy with hyIT | ⟨w, hwT, j, hj1, hjt, hwy⟩
                · rcases Finset.mem_union.mp hyIT with hyI | hyT
                  · have hyS : y ∈ S := (Finset.mem_inter.mp hyI).2
                    have hmem : z ∈ relImage r S := mem_relImage.mpr ⟨y, hyS, hryz⟩
                    by_cases hzS : z ∈ S
                    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hmem, hzS⟩))
                    · by_cases hzT : z ∈ T
                      · exact Or.inl (Finset.mem_union_right _ hzT)
                      · exact False.elim (hns ⟨hyS, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hmem, hzS⟩, hzT⟩⟩)
                  · exact Or.inr ⟨y, hyT, 1, le_rfl, by omega, ⟨z, hryz, rfl⟩⟩
                · exact Or.inr ⟨w, hwT, j + 1, by omega, by omega, hwy.trans ⟨z, hryz, rfl⟩⟩
      have hBall_s_sub_W : relBall s k u ⊆ deficitSetK r k S T := fun z hz => by
        obtain ⟨t, ht1, htk, hw⟩ := mem_relBall.mp hz
        rcases hreach t ht1 u z huS hw with hIT | ⟨y, hyT, j, hj1, hjt, hyz⟩
        · exact Finset.mem_union_left _ hIT
        · exact Finset.mem_union_right _ (mem_relBallSet.mpr ⟨y, hyT, j, hj1, by omega, hyz⟩)
      have hBall_sub : relBall s k u ⊆ relBall r k u := fun z hz => by
        obtain ⟨t, ht1, htk, hw⟩ := mem_relBall.mp hz
        exact mem_relBall.mpr ⟨t, ht1, htk, hw.mono hs_sub⟩
      have hW_sub : deficitSetK r k S T ⊆ deficitSetK r k S (T ∪ Q) := fun z hz => by
        simp only [deficitSetK, Finset.mem_union, mem_relBallSet] at hz ⊢
        rcases hz with (hI | hT) | ⟨y, hyT, j, hj1, hjk, hyz⟩
        · exact Or.inl (Or.inl hI)
        · exact Or.inl (Or.inr (Or.inl hT))
        · exact Or.inr ⟨y, Or.inl hyT, j, hj1, hjk, hyz⟩
      have hI0_sub_W : I0 ⊆ deficitSetK r k S T := fun z hz =>
        Finset.mem_union_left _ (Finset.mem_union_left _ hz)
      have hdiff_sub : deficitSetK r k S (T ∪ Q) \ deficitSetK r k S T ⊆
          relBall r k u \ relBall s k u := fun z hz => by
        obtain ⟨hzNew, hzOld⟩ := Finset.mem_sdiff.mp hz
        refine Finset.mem_sdiff.mpr ⟨?_, fun hzs => hzOld (hBall_s_sub_W hzs)⟩
        simp only [deficitSetK, Finset.mem_union, mem_relBallSet] at hzNew hzOld
        push Not at hzOld
        rcases hzNew with (hI | (hT | hQ)) | ⟨y, hyTQ, j, hj1, hjk, hyz⟩
        · exact False.elim (hzOld.1.1 hI)
        · exact False.elim (hzOld.1.2 hT)
        · have hruz : r u z := by
            obtain ⟨x, hx, hxz⟩ := mem_relImage.mp (hQout hQ)
            rwa [Finset.mem_singleton.mp hx] at hxz
          exact mem_relBall.mpr ⟨1, le_rfl, by omega, ⟨z, hruz, rfl⟩⟩
        · rcases hyTQ with hyT | hyQ
          · exact False.elim (hzOld.2 y hyT j hj1 hjk hyz)
          · have hruy : r u y := by
              obtain ⟨x, hx, hxy⟩ := mem_relImage.mp (hQout hyQ)
              rwa [Finset.mem_singleton.mp hx] at hxy
            exact mem_relBall.mpr ⟨1 + j, by omega, by omega, HasWalkRel.trans ⟨y, hruy, rfl⟩ hyz⟩
      have hW_gain : deficitPotentialK r k S (T ∪ Q) =
          deficitPotentialK r k S T + (deficitSetK r k S (T ∪ Q) \ deficitSetK r k S T).card := by
        unfold deficitPotentialK
        have := Finset.card_sdiff_add_card_eq_card hI0_sub_W
        have := Finset.card_sdiff_add_card_eq_card (hI0_sub_W.trans hW_sub)
        have := Finset.card_sdiff_add_card_eq_card hW_sub
        change (deficitSetK r k S (T ∪ Q) \ I0).card =
          (deficitSetK r k S T \ I0).card + (deficitSetK r k S (T ∪ Q) \ deficitSetK r k S T).card
        omega
      have hball_gain := Finset.card_sdiff_add_card_eq_card hBall_sub
      have hdiff_le := Finset.card_le_card hdiff_sub
      have hbad : (relBall r k u).card < k * (relImage r {u}).card := by
        rw [← D.kOutBall_eq_relBall, ← D.kStrictBall_eq_kOutBall hD_free_k,
          show relImage r {u} = D.outNbrs u by ext v; simp [r, OrientedDigraph.outNbrs]]
        exact hD_ce u
      have hmul_eq : k * (relImage s {u}).card + k * Q.card = k * (relImage r {u}).card := by
        rw [← Nat.mul_add, hOut_card]
      have hDs_out_eq : Ds.outDeg u = (relImage s {u}).card := by
        unfold OrientedDigraph.outDeg; congr 1; ext v; simp [s, OrientedDigraph.outNbrs, mem_relImage]
      rw [hDs_out_eq] at hu
      exact ⟨Q, hQne, hQsub, by omega⟩
    rw [deficitPotentialK_terminal r hk S] at hlt
    change E.card + (relShellUnion r k S \ relImage r S).card < k * E.card at hlt
    have hkmul : (k - 1) * E.card + E.card = k * E.card := by
      calc (k - 1) * E.card + E.card = ((k - 1) + 1) * E.card := by ring
        _ = k * E.card := by rw [show k - 1 + 1 = k by omega]
    change (relShellUnion r k S \ relImage r S).card < (k - 1) * E.card
    omega
  exact ⟨v0, hv0_pos, D, hv0_le, hD_free_m, hD_max, hsc, hD_ce, hdef⟩

/-- **Unconditional `QFree(4)` Unweighted `OAI(3)` Closure for `n ≤ 38` AND `Δ⁺ ≤ 8`!** -/
theorem qfree4_unweighted_oai3_closed_le_38 {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4)
    (hbd : n ≤ 38 ∨ ∀ u : Fin n, D.outDeg u ≤ 8) :
    ∃ w : Fin n, 3 * D.outDeg w ≤ (D.kStrictBall 3 w).card := by
  by_contra hce; push Not at hce
  obtain ⟨v0, hv0, D', hv0_le, hD'_free, hD'_max, hsc, hD'_ce, hdef⟩ :=
    exists_minimal_oaiK_ce_with_max_outDeg (k := 3) (m := 4) (dMax := if n ≤ 38 then n else 8)
      (by omega) (by omega) D hfree hce (fun u => by
        split_ifs with h
        · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        · exact hbd.resolve_left h u) hn
  obtain ⟨u0, h9, h39⟩ := mr5_qfree4_oai3_exact_floor hv0 D' hD'_free hsc hD'_ce hdef
  rcases hbd with h38 | h8
  · omega
  · have := hD'_max u0; split_ifs at this <;> omega

/-- **Unconditional Regular `CH(4)` for ALL `d ≤ 9`!** -/
theorem regular_CH4_closed_d_le_9 {n d : ℕ} (hn : 0 < n) (hd : d ≤ 9) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (hreg : D.DoublyRegular d) :
    4 * d + 1 ≤ n := by
  by_contra hlt; push Not at hlt
  have hce : ∀ u : Fin n, (D.kStrictBall 3 u).card < 3 * D.outDeg u := fun u => by
    have hfree3 := D.not_hasDirectedCycleLe_of_le (show 3 ≤ 4 by omega) hfree
    rw [D.kStrictBall_eq_kOutBall hfree3]
    have hdisj := D.inNbrs_disjoint_kOutBall hfree u
    have hnot : u ∉ D.inNbrs u ∪ D.kOutBall 3 u := fun hm => by
      rcases Finset.mem_union.mp hm with hI | hB
      · have := (Finset.mem_filter.mp hI).2; rw [D.irrefl] at this; cases this
      · exact D.self_not_mem_kOutBall hfree3 u hB
    have hc := Finset.card_le_univ (insert u (D.inNbrs u ∪ D.kOutBall 3 u))
    rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hc
    have := hreg.1 u; have := hreg.2 u; unfold OrientedDigraph.inDeg at this; omega
  obtain ⟨w, hw⟩ := qfree4_unweighted_oai3_closed_le_38 hn D hfree (Or.inl (by omega))
  exact absurd hw (Nat.not_le_of_lt (hce w))

/-- **Unconditional Regular `CH(6)` for ALL `d ≤ 4`!** -/
theorem regular_CH6_closed_d_le_4 {n d : ℕ} (hn : 0 < n) (hd : d ≤ 4) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 6) (hreg : D.DoublyRegular d) :
    6 * d + 1 ≤ n := by
  by_contra hlt; push Not at hlt
  have hce : ∀ u : Fin n, (D.kStrictBall 5 u).card < 5 * D.outDeg u := fun u => by
    have hfree5 := D.not_hasDirectedCycleLe_of_le (show 5 ≤ 6 by omega) hfree
    rw [D.kStrictBall_eq_kOutBall hfree5]
    have hdisj := D.inNbrs_disjoint_kOutBall hfree u
    have hnot : u ∉ D.inNbrs u ∪ D.kOutBall 5 u := fun hm => by
      rcases Finset.mem_union.mp hm with hI | hB
      · have := (Finset.mem_filter.mp hI).2; rw [D.irrefl] at this; cases this
      · exact D.self_not_mem_kOutBall hfree5 u hB
    have hc := Finset.card_le_univ (insert u (D.inNbrs u ∪ D.kOutBall 5 u))
    rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hc
    have := hreg.1 u; have := hreg.2 u; unfold OrientedDigraph.inDeg at this; omega
  obtain ⟨v0, hv0, D', hv0_le, hD'_free, _, hsc, hD'_ce, hdef⟩ :=
    exists_minimal_oaiK_ce_with_max_outDeg (k := 5) (m := 6) (dMax := d)
      (by omega) (by omega) D hfree hce (fun u => le_of_eq (hreg.1 u)) hn
  obtain ⟨u0, hpow⟩ := oaiPow_shell_sum_le (by omega : 1 ≤ 3) hv0 D' hD'_free
  obtain ⟨hne, hS, hSend, htot⟩ :=
    mr5_shell_lyapunov_step_allK (by omega : 2 ≤ 3) (by omega : 3 ≤ 5) (by omega : 5 ≤ 2 * 3)
      D' hD'_free hsc hD'_ce hdef u0
  set d1 : ℤ := ((D'.distOutShell 1 u0).card : ℤ)
  set d2 : ℤ := ((D'.distOutShell 2 u0).card : ℤ)
  set d3 : ℤ := ((D'.distOutShell 3 u0).card : ℤ)
  set d4 : ℤ := ((D'.distOutShell 4 u0).card : ℤ)
  set d5 : ℤ := ((D'.distOutShell 5 u0).card : ℤ)
  set d6 : ℤ := ((D'.distOutShell 6 u0).card : ℤ)
  have hge1 : 1 ≤ d1 ∧ 1 ≤ d2 ∧ 1 ≤ d3 ∧ 1 ≤ d4 ∧ 1 ≤ d5 ∧ 1 ≤ d6 :=
    ⟨by simpa [d1] using hne 1 le_rfl (by omega), by simpa [d2] using hne 2 (by omega) (by omega),
     by simpa [d3] using hne 3 (by omega) (by omega), by simpa [d4] using hne 4 (by omega) (by omega),
     by simpa [d5] using hne 5 (by omega) (by omega), by simpa [d6] using hne 6 (by omega) (by omega)⟩
  have hs1 : 1 ≤ 4 * d1 - d2 - d3 - d4 - d5 := by
    have h := hS 1 le_rfl (by omega); simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    dsimp only [d1, d2, d3, d4, d5] at *; norm_num at h; linarith
  have hs2 : 1 ≤ 4 * d2 - d3 - d4 - d5 - d6 := by
    have h := hS 2 (by omega) (by omega); simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    dsimp only [d2, d3, d4, d5, d6] at *; norm_num at h; linarith
  have hs3 : 2 ≤ 4 * d3 - d4 - d5 - d6 := by
    have h := hSend 3 (by omega) (by omega)
    have hm : (1 : ℤ) ≤ max 1 ((D'.distOutShell 7 u0).card : ℤ) := le_max_left _ _
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    dsimp only [d3, d4, d5, d6] at *; norm_num at h; linarith
  have hs4 : 2 ≤ 4 * d4 - d5 - d6 := by
    have h := hSend 4 (by omega) (by omega)
    have hm : (1 : ℤ) ≤ max 1 ((D'.distOutShell 7 u0).card : ℤ) := le_max_left _ _
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    dsimp only [d4, d5, d6] at *; norm_num at h; linarith
  have hs5 : 2 ≤ 4 * d5 - d6 := by
    have h := hSend 5 (by omega) (by omega)
    have hm : (1 : ℤ) ≤ max 1 ((D'.distOutShell 7 u0).card : ℤ) := le_max_left _ _
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    dsimp only [d5, d6] at *; norm_num at h; linarith
  have hp : d1 + d2 + d3 ≤ d4 + d5 + d6 := by
    have hL : ∑ t ∈ Finset.Icc 1 3, ((D'.distOutShell t u0).card : ℤ) = d1 + d2 + d3 := by
      rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]; simp [d1, d2, d3]; ring
    have hR : ∑ t ∈ Finset.Icc 4 6, ((D'.distOutShell t u0).card : ℤ) = d4 + d5 + d6 := by
      rw [show Finset.Icc 4 6 = {4, 5, 6} by decide]; simp [d4, d5, d6]; ring
    linarith
  have hsum : 1 + d1 + d2 + d3 + d4 + d5 + d6 ≤ (v0 : ℤ) := by
    have hR : ∑ t ∈ Finset.Icc 1 6, (if t ≤ 6 then ((D'.distOutShell t u0).card : ℤ) else 0) =
        d1 + d2 + d3 + d4 + d5 + d6 := by
      rw [show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]; simp [d1, d2, d3, d4, d5, d6]; ring
    linarith
  -- 3 rounds of exact LP ceiling tightening (LP min jumps 14.73 → 18.67 → 20.63 → 24.67 > 23):
  have hd1_3 : 3 ≤ d1 := by by_contra hc; linarith
  have hd2_3 : 3 ≤ d2 := by by_contra hc; linarith
  have hd3_3 : 3 ≤ d3 := by by_contra hc; linarith
  have hd4_2 : 2 ≤ d4 := by by_contra hc; linarith
  have hd2_4 : 4 ≤ d2 := by by_contra hc; linarith
  have hd4_3 : 3 ≤ d4 := by by_contra hc; linarith
  have hd1_4 : 4 ≤ d1 := by by_contra hc; linarith
  have hd3_4 : 4 ≤ d3 := by by_contra hc; linarith
  have hsum_le : d1 + d2 + d3 + d4 + d5 + d6 ≤ 23 := by omega
  linarith

/-- **Unconditional Regular `CH(8)` for ALL `d ≤ 3`!** -/
theorem regular_CH8_closed_d_le_3 {n d : ℕ} (hn : 0 < n) (hd : d ≤ 3) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 8) (hreg : D.DoublyRegular d) :
    8 * d + 1 ≤ n := by
  by_contra hlt; push Not at hlt
  have hce : ∀ u : Fin n, (D.kStrictBall 7 u).card < 7 * D.outDeg u := fun u => by
    have hfree7 := D.not_hasDirectedCycleLe_of_le (show 7 ≤ 8 by omega) hfree
    rw [D.kStrictBall_eq_kOutBall hfree7]
    have hdisj := D.inNbrs_disjoint_kOutBall hfree u
    have hnot : u ∉ D.inNbrs u ∪ D.kOutBall 7 u := fun hm => by
      rcases Finset.mem_union.mp hm with hI | hB
      · have := (Finset.mem_filter.mp hI).2; rw [D.irrefl] at this; cases this
      · exact D.self_not_mem_kOutBall hfree7 u hB
    have hc := Finset.card_le_univ (insert u (D.inNbrs u ∪ D.kOutBall 7 u))
    rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hc
    have := hreg.1 u; have := hreg.2 u; unfold OrientedDigraph.inDeg at this; omega
  obtain ⟨v0, hv0, D', hv0_le, hD'_free, _, hsc, hD'_ce, hdef⟩ :=
    exists_minimal_oaiK_ce_with_max_outDeg (k := 7) (m := 8) (dMax := d)
      (by omega) (by omega) D hfree hce (fun u => le_of_eq (hreg.1 u)) hn
  obtain ⟨u0, hpow⟩ := oaiPow_shell_sum_le (by omega : 1 ≤ 4) hv0 D' hD'_free
  obtain ⟨hne, hS, hSend, htot⟩ :=
    mr5_shell_lyapunov_step_allK (by omega : 2 ≤ 4) (by omega : 3 ≤ 7) (by omega : 7 ≤ 2 * 4)
      D' hD'_free hsc hD'_ce hdef u0
  set d1 : ℤ := ((D'.distOutShell 1 u0).card : ℤ)
  set d2 : ℤ := ((D'.distOutShell 2 u0).card : ℤ)
  set d3 : ℤ := ((D'.distOutShell 3 u0).card : ℤ)
  set d4 : ℤ := ((D'.distOutShell 4 u0).card : ℤ)
  set d5 : ℤ := ((D'.distOutShell 5 u0).card : ℤ)
  set d6 : ℤ := ((D'.distOutShell 6 u0).card : ℤ)
  set d7 : ℤ := ((D'.distOutShell 7 u0).card : ℤ)
  set d8 : ℤ := ((D'.distOutShell 8 u0).card : ℤ)
  have hge1 : 1 ≤ d1 ∧ 1 ≤ d2 ∧ 1 ≤ d3 ∧ 1 ≤ d4 ∧ 1 ≤ d5 ∧ 1 ≤ d6 ∧ 1 ≤ d7 ∧ 1 ≤ d8 :=
    ⟨by simpa [d1] using hne 1 le_rfl (by omega), by simpa [d2] using hne 2 (by omega) (by omega),
     by simpa [d3] using hne 3 (by omega) (by omega), by simpa [d4] using hne 4 (by omega) (by omega),
     by simpa [d5] using hne 5 (by omega) (by omega), by simpa [d6] using hne 6 (by omega) (by omega),
     by simpa [d7] using hne 7 (by omega) (by omega), by simpa [d8] using hne 8 (by omega) (by omega)⟩
  have hs1 : 1 ≤ 6 * d1 - d2 - d3 - d4 - d5 - d6 - d7 := by
    have h := hS 1 le_rfl (by omega); simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    dsimp only [d1, d2, d3, d4, d5, d6, d7] at *; norm_num at h; linarith
  have hs2 : 1 ≤ 6 * d2 - d3 - d4 - d5 - d6 - d7 - d8 := by
    have h := hS 2 (by omega) (by omega); simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    dsimp only [d2, d3, d4, d5, d6, d7, d8] at *; norm_num at h; linarith
  have hs3 : 2 ≤ 6 * d3 - d4 - d5 - d6 - d7 - d8 := by
    have h := hSend 3 (by omega) (by omega)
    have hm : (1 : ℤ) ≤ max 1 ((D'.distOutShell 9 u0).card : ℤ) := le_max_left _ _
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    dsimp only [d3, d4, d5, d6, d7, d8] at *; norm_num at h; linarith
  have hs4 : 2 ≤ 6 * d4 - d5 - d6 - d7 - d8 := by
    have h := hSend 4 (by omega) (by omega)
    have hm : (1 : ℤ) ≤ max 1 ((D'.distOutShell 9 u0).card : ℤ) := le_max_left _ _
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    dsimp only [d4, d5, d6, d7, d8] at *; norm_num at h; linarith
  have hs5 : 2 ≤ 6 * d5 - d6 - d7 - d8 := by
    have h := hSend 5 (by omega) (by omega)
    have hm : (1 : ℤ) ≤ max 1 ((D'.distOutShell 9 u0).card : ℤ) := le_max_left _ _
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    dsimp only [d5, d6, d7, d8] at *; norm_num at h; linarith
  have hs6 : 2 ≤ 6 * d6 - d7 - d8 := by
    have h := hSend 6 (by omega) (by omega)
    have hm : (1 : ℤ) ≤ max 1 ((D'.distOutShell 9 u0).card : ℤ) := le_max_left _ _
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    dsimp only [d6, d7, d8] at *; norm_num at h; linarith
  have hs7 : 2 ≤ 6 * d7 - d8 := by
    have h := hSend 7 (by omega) (by omega)
    have hm : (1 : ℤ) ≤ max 1 ((D'.distOutShell 9 u0).card : ℤ) := le_max_left _ _
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    dsimp only [d7, d8] at *; norm_num at h; linarith
  have hp : d1 + d2 + d3 + d4 ≤ d5 + d6 + d7 + d8 := by
    have hL : ∑ t ∈ Finset.Icc 1 4, ((D'.distOutShell t u0).card : ℤ) = d1 + d2 + d3 + d4 := by
      rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]; simp [d1, d2, d3, d4]; ring
    have hR : ∑ t ∈ Finset.Icc 5 8, ((D'.distOutShell t u0).card : ℤ) = d5 + d6 + d7 + d8 := by
      rw [show Finset.Icc 5 8 = {5, 6, 7, 8} by decide]; simp [d5, d6, d7, d8]; ring
    linarith
  have hsum : 1 + d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8 ≤ (v0 : ℤ) := by
    have hR : ∑ t ∈ Finset.Icc 1 8, (if t ≤ 8 then ((D'.distOutShell t u0).card : ℤ) else 0) =
        d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8 := by
      rw [show Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} by decide]
      simp [d1, d2, d3, d4, d5, d6, d7, d8]; ring
    linarith
  -- 3 rounds of exact LP ceiling tightening (LP min jumps 11.89 → 16.52 → 20.72 → 24.40 > 23):
  have hd1_2 : 2 ≤ d1 := by by_contra hc; linarith
  have hd2_2 : 2 ≤ d2 := by by_contra hc; linarith
  have hd3_2 : 2 ≤ d3 := by by_contra hc; linarith
  have hd4_2 : 2 ≤ d4 := by by_contra hc; linarith
  have hd5_2 : 2 ≤ d5 := by by_contra hc; linarith
  have hd2_3 : 3 ≤ d2 := by by_contra hc; linarith
  have hd3_3 : 3 ≤ d3 := by by_contra hc; linarith
  have hd1_3 : 3 ≤ d1 := by by_contra hc; linarith
  have hd4_3 : 3 ≤ d4 := by by_contra hc; linarith
  have hsum_le : d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8 ≤ 23 := by omega
  linarith

/-! ### Part 4 — `MR-6`: Irredundant Multi-Root Supermodular Deficit -/

/-- **`MR-6` (Supermodularity of `def(X) = k |X| - |Φ_{k-1}(X)|` & Irredundant Multi-Root Deficit):**
    For every arc-minimal unweighted `OAI(k)` CE `D ∈ QFree(k)` (`k ≥ 2`) and every irredundant
    sequence `u_1, ..., u_t` with `O(u_j) ⊄ ⋃_{i < j} O(u_i)`,
    `t ≤ k * |N^+(U)| - |Φ_{k-1}(N^+(U))|`. -/
theorem mr6_supermodular_deficit {n k : ℕ} (hk : 2 ≤ k) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe k)
    (hce : ∀ w : Fin n, (D.kStrictBall k w).card < k * D.outDeg w)
    (hmin : ∀ D' : OrientedDigraph n, ¬D'.hasDirectedCycleLe k →
      (∀ w : Fin n, (D'.kStrictBall k w).card < k * D'.outDeg w) → arcCount D ≤ arcCount D') :
    let defFn : Finset (Fin n) → ℤ := fun X => (k : ℤ) * (X.card : ℤ) - ((closedOutBall D (k - 1) X).card : ℤ)
    (∀ X Y : Finset (Fin n), defFn X + defFn Y ≤ defFn (X ∪ Y) + defFn (X ∩ Y)) ∧
    ∀ (t : ℕ) (u : Fin t → Fin n),
      (∀ j : Fin t, ¬D.outNbrs (u j) ⊆ (Finset.univ.filter fun i : Fin t => i.val < j.val).biUnion fun i => D.outNbrs (u i)) →
      (t : ℤ) ≤ defFn (Finset.univ.biUnion fun i : Fin t => D.outNbrs (u i)) := by
  intro defFn
  have hPhi_union : ∀ X Y : Finset (Fin n),
      closedOutBall D (k - 1) (X ∪ Y) = closedOutBall D (k - 1) X ∪ closedOutBall D (k - 1) Y := by
    intro X Y; ext v
    simp only [closedOutBall, Finset.mem_union, mem_relBallSet]
    constructor
    · rintro ((hX | hY) | ⟨w, hX | hY, len, h1, h2, hw⟩)
      · exact Or.inl (Or.inl hX)
      · exact Or.inr (Or.inl hY)
      · exact Or.inl (Or.inr ⟨w, hX, len, h1, h2, hw⟩)
      · exact Or.inr (Or.inr ⟨w, hY, len, h1, h2, hw⟩)
    · rintro ((hX | ⟨w, hX, len, h1, h2, hw⟩) | (hY | ⟨w, hY, len, h1, h2, hw⟩))
      · exact Or.inl (Or.inl hX)
      · exact Or.inr ⟨w, Or.inl hX, len, h1, h2, hw⟩
      · exact Or.inl (Or.inr hY)
      · exact Or.inr ⟨w, Or.inr hY, len, h1, h2, hw⟩
  have hPhi_inter : ∀ X Y : Finset (Fin n),
      closedOutBall D (k - 1) (X ∩ Y) ⊆ closedOutBall D (k - 1) X ∩ closedOutBall D (k - 1) Y := by
    intro X Y v hv
    simp only [closedOutBall, Finset.mem_inter, Finset.mem_union, mem_relBallSet] at hv ⊢
    rcases hv with ⟨hX, hY⟩ | ⟨w, ⟨hX, hY⟩, len, h1, h2, hw⟩
    · exact ⟨Or.inl hX, Or.inl hY⟩
    · exact ⟨Or.inr ⟨w, hX, len, h1, h2, hw⟩, Or.inr ⟨w, hY, len, h1, h2, hw⟩⟩
  have hsup : ∀ X Y : Finset (Fin n), defFn X + defFn Y ≤ defFn (X ∪ Y) + defFn (X ∩ Y) := by
    intro X Y
    have hcard_XY := Finset.card_union_add_card_inter X Y
    have hcard_Phi := Finset.card_union_add_card_inter (closedOutBall D (k - 1) X) (closedOutBall D (k - 1) Y)
    have hle := Finset.card_le_card (hPhi_inter X Y)
    rw [← hPhi_union] at hcard_Phi
    dsimp [defFn]
    have h1 : (k : ℤ) * ((X ∪ Y).card + (X ∩ Y).card) = (k : ℤ) * (X.card + Y.card) := by
      exact_mod_cast congrArg (k * ·) hcard_XY
    linarith [h1, show ((closedOutBall D (k - 1) (X ∪ Y)).card : ℤ) + ((closedOutBall D (k - 1) (X ∩ Y)).card : ℤ) ≤
      ((closedOutBall D (k - 1) X).card : ℤ) + ((closedOutBall D (k - 1) Y).card : ℤ) by omega]
  refine ⟨hsup, fun t u hirr => ?_⟩
  induction t with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.biUnion_empty, defFn, closedOutBall,
        Finset.empty_union, Finset.card_empty, Nat.cast_zero, mul_zero]
      have : relBallSet (fun a b => D.adj a b = true) (k - 1) ∅ = ∅ := by
        ext v; simp [mem_relBallSet]
      rw [this, Finset.card_empty]; simp
  | succ t ih =>
      let prev : Finset (Fin n) := Finset.univ.biUnion fun i : Fin t => D.outNbrs (u i.castSucc)
      have hlast_eq : (Finset.univ.biUnion fun i : Fin (t + 1) => D.outNbrs (u i)) =
          prev ∪ D.outNbrs (u (Fin.last t)) := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, prev]
        constructor
        · rintro ⟨i, hi⟩
          by_cases hlast : i = Fin.last t
          · subst hlast; exact Or.inr hi
          · exact Or.inl ⟨⟨i.val, by have := Fin.val_ne_of_ne hlast; simp [Fin.last] at this; omega⟩, hi⟩
        · rintro (⟨j, hj⟩ | hl)
          · exact ⟨j.castSucc, hj⟩
          · exact ⟨Fin.last t, hl⟩
      have hprev_eq : ((Finset.univ.filter fun i : Fin (t + 1) => i.val < (Fin.last t).val).biUnion
          fun i => D.outNbrs (u i)) = prev := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, prev]
        constructor
        · rintro ⟨i, hlt, hi⟩; exact ⟨⟨i.val, hlt⟩, by simpa using hi⟩
        · rintro ⟨j, hj⟩; exact ⟨j.castSucc, j.isLt, hj⟩
      have hnot_sub : ¬D.outNbrs (u (Fin.last t)) ⊆ prev := by
        rw [← hprev_eq]; exact hirr (Fin.last t)
      let K : Finset (Fin n) := prev ∩ D.outNbrs (u (Fin.last t))
      have hK_ssub : K ⊂ D.outNbrs (u (Fin.last t)) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq =>
          hnot_sub (heq ▸ Finset.inter_subset_left)⟩
      have hdefK_le : defFn K ≤ 0 := by
        by_cases hKne : K.Nonempty
        · have hh := (minimal_oaiK_ce_hall_circuit hk D hfree hce hmin (u (Fin.last t)) K hKne hK_ssub).2.1
          change k * K.card ≤ (closedOutBall D (k - 1) K).card at hh
          dsimp [defFn]; omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hKne]; simp [defFn, closedOutBall]
      have hdef_O : 1 ≤ defFn (D.outNbrs (u (Fin.last t))) := by
        have hbad := hce (u (Fin.last t))
        rw [D.kStrictBall_eq_kOutBall hfree] at hbad
        have hsub : closedOutBall D (k - 1) (D.outNbrs (u (Fin.last t))) ⊆ D.kOutBall k (u (Fin.last t)) := by
          have := closedOutBall_outNbrs_subset D (k - 1) (u (Fin.last t)) (subset_refl _)
          rwa [show k - 1 + 1 = k by omega] at this
        have hc := Finset.card_le_card hsub
        dsimp [defFn]; unfold OrientedDigraph.outDeg at hbad; omega
      have hih := ih (fun i => u i.castSucc) fun j hsub => hirr j.castSucc (by
        have heq : (Finset.univ.filter fun i : Fin (t + 1) => i.val < j.castSucc.val).biUnion (fun i => D.outNbrs (u i)) =
            (Finset.univ.filter fun i : Fin t => i.val < j.val).biUnion (fun i => D.outNbrs (u i.castSucc)) := by
          ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
          exact ⟨fun ⟨i, hlt, hi⟩ => ⟨⟨i.val, by omega⟩, hlt, by simpa using hi⟩,
            fun ⟨i, hlt, hi⟩ => ⟨i.castSucc, hlt, hi⟩⟩
        rw [heq]; exact hsub)
      rw [hlast_eq]
      have hs := hsup prev (D.outNbrs (u (Fin.last t)))
      change defFn prev + defFn (D.outNbrs (u (Fin.last t))) ≤
        defFn (prev ∪ D.outNbrs (u (Fin.last t))) + defFn K at hs
      push_cast; linarith

end DATG.Capstone

