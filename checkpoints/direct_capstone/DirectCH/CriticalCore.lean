import checkpoints.shen_extension.TiedDual
import checkpoints.direct_capstone.DirectCH.Primitives
import checkpoints.direct_capstone.DirectCH.Obstructions
import checkpoints.direct_capstone.DirectCH.CH3SmallR
import checkpoints.direct_capstone.DirectCH.PhiFunctional

/-! # Direct Capstone §5.6 (Core): Maximal Pure-PSD Critical Obstruction, Golden Dual, & Fractional Merge

`PurePSDCriticalCore` and `PurePSDCriticalObstruction`, reverse obstruction `.rev`,
all-`q` `GoldenDual` and Lorentz-SOS collapse, `UniformDeletion`, fractional
vertex-merge, and centered-`B` strict asymmetry.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

/-- **Non-Maximal Pure-PSD Critical Obstruction Core (`PurePSDCriticalCore q m`):**
    All analytic, hereditary-induction, KKT, and global primal/dual pure-PSD fields of a critical
    obstruction on `Fin m` (`3 ≤ q < m`), WITHOUT edge-maximality `hmax`.
    Because arc-trimming preserves `q`-freeness and `hIH_frac` on all orders `k < m`, every
    non-maximal failing `q`-free digraph on `Fin m` yields a `PurePSDCriticalCore q m` on that
    exact same adjacency relation `adj`! -/
structure PurePSDCriticalCore (q m : ℕ) where
  hq : 3 ≤ q
  hm : q < m
  adj : Fin m → Fin m → Prop
  decAdj : DecidableRel adj
  hfree : IsQFree adj q
  hIH_frac : ∀ k : ℕ, 2 ≤ k → k < m → MSubFracCopos q k
  q₀ : ℝ
  hq₀_ge : (2 : ℝ) ≤ q₀
  hq₀_lt : q₀ < (q : ℝ)
  w : Fin m → ℝ
  hw_pos : ∀ u : Fin m, 0 < w u
  hw_sum : ∑ u : Fin m, w u = 1
  t : ℝ
  ht_pos : 0 < t
  r : Fin m → ℝ
  hr_def : ∀ u : Fin m, r u = t - q₀ * matVec (adjMat adj) w u
  hr_pos : ∀ u : Fin m, 0 < r u
  hr_sum : ∑ u : Fin m, r u = t
  hKKT : ∀ v : Fin m, q₀ * (∑ u : Fin m, adjMat adj u v * r u) + w v = 1
  hPSD : ∀ (z : Fin m → ℝ) (s : ℝ), 0 ≤ normUsqShiftR q₀ adj z s
  hPSD_rev : ∀ (z : Fin m → ℝ) (s : ℝ), 0 ≤ normUsqShiftR q₀ (revAdj adj) z s
  hzero : normUsqShiftR q₀ adj w t = 0
  hzero_rev : normUsqShiftR q₀ (revAdj adj) r 1 = 0

/-- **Maximal Pure-PSD Critical Obstruction (`PurePSDCriticalObstruction q m`):**
    Extends `PurePSDCriticalCore q m` with maximal `q`-free edge-completeness `hmax`.
    Refuting `PurePSDCriticalObstruction q m` for all `q, m` proves literal
    `CH.CaccettaHaggkvistConjecture`. -/
structure PurePSDCriticalObstruction (q m : ℕ) extends PurePSDCriticalCore q m where
  hmax : ∀ u v : Fin m, u ≠ v → ¬ adj u v →
    ¬ IsQFree (fun a b => adj a b ∨ (a = u ∧ b = v)) q

/-- **Exact Contraction Inverse on `ℝ^{m+1}` at a Pure-PSD Critical Obstruction:**
    `C_{q₀}(D)` is bijective with Euclidean-contraction inverse `U = C_{q₀}(D)⁻¹`. -/
theorem PurePSDCriticalObstruction.exists_liftContraction_leftInv {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) :
    let _ := P.decAdj
    ∃ U : Option (Fin m) → Option (Fin m) → ℝ,
      (∀ y : Option (Fin m) → ℝ,
        (∑ o : Option (Fin m), (∑ p : Option (Fin m), U o p * y p) ^ 2) ≤
          ∑ p : Option (Fin m), (y p) ^ 2) ∧
      (∀ o p : Option (Fin m),
        (∑ a : Option (Fin m), U o a * liftMatR P.q₀ P.adj a p) = if o = p then 1 else 0) := by
  let _ := P.decAdj
  obtain ⟨U, hU, hUC, _⟩ := exists_liftR_contraction_inv P.q₀ P.adj P.hPSD
  exact ⟨U, hU, hUC⟩

/-- **Maximal `3`-Free Mutual Distance-2 Non-Edge Property:**
    In any `PurePSDCriticalObstruction 3 m`, every non-edge `{u, v}` (`u ≠ v`, `¬ adj u v`,
    `¬ adj v u`) has BOTH a directed 2-path `u → z₁ → v` AND a directed 2-path `v → z₂ → u`. -/
theorem PurePSDCriticalObstruction.nonedge_mutual_dist2_at_q3 {m : ℕ}
    (P : PurePSDCriticalObstruction 3 m) {u v : Fin m}
    (huv : u ≠ v) (h1 : ¬ P.adj u v) (h2 : ¬ P.adj v u) :
    (∃ z₁ : Fin m, P.adj u z₁ ∧ P.adj z₁ v) ∧ (∃ z₂ : Fin m, P.adj v z₂ ∧ P.adj z₂ u) := by
  have hwalk : ∀ a b : Fin m, a ≠ b → ¬ P.adj a b → ¬ P.adj b a →
      ∃ z : Fin m, P.adj b z ∧ P.adj z a := by
    intro a b hab hna hnb
    have hnotfree := P.hmax a b hab hna
    unfold IsQFree at hnotfree
    push Not at hnotfree
    obtain ⟨k, hk1, hk3, x, hx⟩ := hnotfree
    have hcase : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcase with rfl | rfl | rfl
    · obtain ⟨y, hxy, hyx⟩ := hx
      subst hyx
      rcases hxy with h | ⟨rfl, h⟩
      · exact (P.hfree 1 (by decide) (by decide) y ⟨y, h, rfl⟩).elim
      · exact (hab h).elim
    · obtain ⟨y, hxy, z, hyz, hzx⟩ := hx
      subst hzx
      rcases hxy with h1' | ⟨rfl, rfl⟩
      · rcases hyz with h2' | ⟨rfl, rfl⟩
        · exact (P.hfree 2 (by decide) (by decide) z ⟨y, h1', z, h2', rfl⟩).elim
        · exact (hnb h1').elim
      · rcases hyz with h2' | ⟨hEq, _⟩
        · exact (hnb h2').elim
        · exact (hab hEq.symm).elim
    · obtain ⟨y, hxy, z, hyz, w, hzw, hwx⟩ := hx
      subst hwx
      rcases hxy with h1' | ⟨rfl, rfl⟩
      · rcases hyz with h2' | ⟨rfl, rfl⟩
        · rcases hzw with h3' | ⟨rfl, rfl⟩
          · exact (P.hfree 3 (by decide) (by decide) w ⟨y, h1', z, h2', w, h3', rfl⟩).elim
          · exact ⟨y, h1', h2'⟩
        · rcases hzw with h3' | ⟨hEq, _⟩
          · exact ⟨w, h3', h1'⟩
          · exact (hab hEq.symm).elim
      · rcases hyz with h2' | ⟨hEq, _⟩
        · rcases hzw with h3' | ⟨rfl, _⟩
          · exact ⟨z, h2', h3'⟩
          · exact (hnb h2').elim
        · exact (hab hEq.symm).elim
  exact ⟨hwalk v u huv.symm h2 h1, hwalk u v huv h1 h2⟩

-- Helper lemmas for `literal_CH_of_no_purePSDCriticalObstruction`

private lemma mSubMatFormR_corner_lower_bound {m : ℕ} (hm3 : 3 ≤ m)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (hno_full_in : ∀ v : Fin m, (inN adj v).card ≤ m - 2)
    (A : Fin m → Fin m → ℝ) (hA : A ∈ matBox adj)
    (lam : ℝ) (_hlam_nn : 0 ≤ lam)
    (x : Fin m → ℝ) (hx : x ∈ simplex m) (v : Fin m) :
    2 * (1 - x v) * (1 - (lam ^ 2 + 1) * (1 - x v)) ≤ mSubMatFormR A lam x := by
  set η : ℝ := 1 - x v
  have hxv_le1 : x v ≤ 1 := by
    rw [← hx.2]; exact Finset.single_le_sum (fun u _ => hx.1 u) (Finset.mem_univ v)
  have hη_nn : 0 ≤ η := by dsimp only [η]; linarith
  have hη_le1 : η ≤ 1 := by dsimp only [η]; linarith [hx.1 v]
  -- Bound `1 - ∑ x^2 ≥ 2 η (1 - η)`
  have h1mS2 : 2 * η * (1 - η) ≤ (∑ u : Fin m, x u) ^ 2 - ∑ u : Fin m, (x u) ^ 2 := by
    rw [hx.2, one_pow]
    have hrest_sum : ∑ u ∈ Finset.univ.erase v, x u = η := by
      have hsp := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v)
      dsimp only [η]; linarith [hx.2]
    have hrest_sq : ∑ u ∈ Finset.univ.erase v, (x u) ^ 2 ≤ η ^ 2 := by
      rw [← hrest_sum, sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [sq, Finset.mul_sum]
      exact Finset.single_le_sum (fun z _ => mul_nonneg (hx.1 u) (hx.1 z)) hu
    have hsp2 := Finset.add_sum_erase Finset.univ (fun u => (x u) ^ 2) (Finset.mem_univ v)
    have hxv_eq : x v = 1 - η := by dsimp only [η]; ring
    nlinarith [hrest_sq, hsp2, hxv_eq]
  -- Bound `∑ (Ax)_u^2 - (∑ (Ax)_u)^2 / (m - 1) ≥ -2 η^2`
  let K : Finset (Fin m) := inN adj v
  let R : Finset (Fin m) := Finset.univ \ K
  have hK_sub : K ⊆ Finset.univ := Finset.subset_univ K
  have hdisj : Disjoint K R := disjoint_sdiff
  have hunion : K ∪ R = Finset.univ := Finset.union_sdiff_of_subset hK_sub
  have hcard_sum : K.card + R.card = m := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have hK_le : K.card ≤ m - 2 := hno_full_in v
  have hR_ge2 : 2 ≤ R.card := by omega
  have hR_pos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast (by omega : 0 < R.card)
  have hR1_pos : (0 : ℝ) < (R.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR_ge2
    linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    linarith
  let b : Fin m → ℝ := matVec A x
  have hb_nn : ∀ u : Fin m, 0 ≤ b u := fun u =>
    Finset.sum_nonneg fun w _ => mul_nonneg (hA u w).1 (hx.1 w)
  have hb_R : ∀ u ∈ R, b u ≤ η := fun u hu => by
    have hnot : ¬ adj u v := fun h => (Finset.mem_sdiff.mp hu).2 (mem_inN.mpr h)
    have hAuv0 : A u v = 0 := by
      have h0 : adjMat adj u v = 0 := by simp [adjMat, hnot]
      exact le_antisymm (by linarith [(hA u v).2]) (hA u v).1
    have hsp := Finset.add_sum_erase Finset.univ (fun w => A u w * x w) (Finset.mem_univ v)
    have hle : ∑ w ∈ Finset.univ.erase v, A u w * x w ≤ ∑ w ∈ Finset.univ.erase v, x w := by
      refine Finset.sum_le_sum fun w _ => ?_
      have h1 : adjMat adj u w ≤ 1 := by unfold adjMat; split_ifs <;> norm_num
      nlinarith [(hA u w).2, hx.1 w]
    have hrest : ∑ w ∈ Finset.univ.erase v, x w = η := by
      have hs := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v)
      dsimp only [η]; linarith [hx.2]
    dsimp only [b, matVec]; rw [← hsp, hAuv0, zero_mul, zero_add]; linarith
  set S1 : ℝ := ∑ u ∈ K, b u
  set S2 : ℝ := ∑ u ∈ R, b u
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun u _ => hb_nn u
  have hS2_le : S2 ≤ (R.card : ℝ) * η := by
    calc S2 = ∑ u ∈ R, b u := rfl
      _ ≤ ∑ _u ∈ R, η := Finset.sum_le_sum hb_R
      _ = (R.card : ℝ) * η := by simp
  have hsum_b : ∑ u : Fin m, b u = S1 + S2 := by
    rw [← hunion, Finset.sum_union hdisj]
  have hsum_b2 : ∑ u : Fin m, (b u) ^ 2 = (∑ u ∈ K, (b u) ^ 2) + ∑ u ∈ R, (b u) ^ 2 := by
    rw [← hunion, Finset.sum_union hdisj]
  have hcs_R : S2 ^ 2 / (R.card : ℝ) ≤ ∑ u ∈ R, (b u) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) b
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    exact (div_le_iff₀ hR_pos).mpr (by linarith)
  have hC1_ge : -(S2 ^ 2 / ((R.card : ℝ) * ((R.card : ℝ) - 1))) ≤
      (∑ u : Fin m, (b u) ^ 2) - (∑ u : Fin m, b u) ^ 2 / ((m : ℝ) - 1) := by
    rw [hsum_b, hsum_b2]
    by_cases hK0 : K.card = 0
    · have hKe : K = ∅ := Finset.card_eq_zero.mp hK0
      have hS1_0 : S1 = 0 := by dsimp only [S1]; rw [hKe]; simp
      have hRm : (R.card : ℝ) = (m : ℝ) := by exact_mod_cast (by omega : R.card = m)
      have hKb2 : (∑ u ∈ K, (b u) ^ 2) = 0 := by rw [hKe]; simp
      rw [hS1_0, hKb2, zero_add, zero_add, ← hRm]
      have hdiff : S2 ^ 2 / (R.card : ℝ) - S2 ^ 2 / ((R.card : ℝ) - 1) =
          -(S2 ^ 2 / ((R.card : ℝ) * ((R.card : ℝ) - 1))) := by
        field_simp [ne_of_gt hR_pos, ne_of_gt hR1_pos]; ring
      linarith
    · have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hK0)
      have hcs_K : S1 ^ 2 / (K.card : ℝ) ≤ ∑ u ∈ K, (b u) ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq K (fun _ => (1 : ℝ)) b
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        exact (div_le_iff₀ hK_pos).mpr (by linarith)
      have hm_eq : (m : ℝ) = (K.card : ℝ) + (R.card : ℝ) := by exact_mod_cast hcard_sum.symm
      have halg : S1 ^ 2 / (K.card : ℝ) + S2 ^ 2 / (R.card : ℝ) - (S1 + S2) ^ 2 / ((m : ℝ) - 1) +
          S2 ^ 2 / ((R.card : ℝ) * ((R.card : ℝ) - 1)) =
          (((R.card : ℝ) - 1) * S1 - (K.card : ℝ) * S2) ^ 2 /
            ((K.card : ℝ) * ((m : ℝ) - 1) * ((R.card : ℝ) - 1)) := by
        rw [hm_eq]
        have hden1 : (K.card : ℝ) + (R.card : ℝ) - 1 ≠ 0 := by linarith
        field_simp [ne_of_gt hK_pos, ne_of_gt hR_pos, ne_of_gt hR1_pos, hden1]; ring
      have hsq_nn : 0 ≤ (((R.card : ℝ) - 1) * S1 - (K.card : ℝ) * S2) ^ 2 /
          ((K.card : ℝ) * ((m : ℝ) - 1) * ((R.card : ℝ) - 1)) :=
        div_nonneg (sq_nonneg _) (mul_pos (mul_pos hK_pos hm1_pos) hR1_pos).le
      linarith
  have hS2_bound : S2 ^ 2 / ((R.card : ℝ) * ((R.card : ℝ) - 1)) ≤ 2 * η ^ 2 := by
    have hnum : S2 ^ 2 ≤ ((R.card : ℝ) * η) ^ 2 := by nlinarith
    have hR2 : (R.card : ℝ) ≤ 2 * ((R.card : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR_ge2
      linarith
    rw [div_le_iff₀ (mul_pos hR_pos hR1_pos)]
    calc S2 ^ 2 ≤ (R.card : ℝ) * ((R.card : ℝ) * η ^ 2) := by nlinarith
      _ ≤ (R.card : ℝ) * (2 * ((R.card : ℝ) - 1) * η ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR2 (sq_nonneg η)) hR_pos.le
      _ = 2 * η ^ 2 * ((R.card : ℝ) * ((R.card : ℝ) - 1)) := by ring
  have hC1_final : -2 * η ^ 2 ≤ (∑ u : Fin m, (b u) ^ 2) - (∑ u : Fin m, b u) ^ 2 / ((m : ℝ) - 1) := by
    linarith
  unfold mSubMatFormR
  rw [Fintype.card_fin]
  have hmul : lam ^ 2 * (-2 * η ^ 2) ≤
      lam ^ 2 * ((∑ u : Fin m, (b u) ^ 2) - (∑ u : Fin m, b u) ^ 2 / ((m : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hC1_final (sq_nonneg lam)
  dsimp only [b] at hmul
  nlinarith

private lemma purePSD_critical_extract {q m₀ : ℕ} (hq3 : 3 ≤ q) (hmq : q < m₀)
    (adj : Fin m₀ → Fin m₀ → Prop) [DecidableRel adj] (hfree : IsQFree adj q)
    (hIH : ∀ k : ℕ, 2 ≤ k → k < m₀ → MSubFracCopos q k)
    (q₀ : ℝ) (hq₀_ge : (2 : ℝ) ≤ q₀) (hq₀_lt : q₀ < (q : ℝ))
    (A_star : Fin m₀ → Fin m₀ → ℝ) (hA_star : A_star ∈ matBox adj)
    (w_star : Fin m₀ → ℝ) (hw_simp : w_star ∈ simplex m₀)
    (hw_lt1 : ∀ u : Fin m₀, w_star u < 1)
    (hw_1mS2 : 0 < 1 - ∑ u : Fin m₀, (w_star u) ^ 2)
    (hzero_star : mSubMatFormR A_star q₀ w_star = 0)
    (hmin_all : ∀ A ∈ matBox adj, ∀ x ∈ simplex m₀,
      mSubMatFormR A_star q₀ w_star ≤ mSubMatFormR A q₀ x) :
    let t_star : ℝ := q₀ / ((m₀ : ℝ) - 1) * ∑ u : Fin m₀, matVec (adjMat adj) w_star u
    let r_star : Fin m₀ → ℝ := fun u => t_star - q₀ * matVec (adjMat adj) w_star u
    (∀ u : Fin m₀, 0 < w_star u) ∧
    0 < t_star ∧
    (∀ u : Fin m₀, 0 < r_star u) ∧
    (∑ u : Fin m₀, r_star u = t_star) ∧
    (∀ v : Fin m₀, q₀ * (∑ u : Fin m₀, adjMat adj u v * r_star u) + w_star v = 1) ∧
    (∀ z : Fin m₀ → ℝ, 0 ≤ mSubMatFormR (adjMat adj) q₀ z) ∧
    mSubMatFormR (adjMat adj) q₀ w_star = 0 := by
  have hm3 : 3 ≤ m₀ := by omega
  have hm2₀ : 2 ≤ m₀ := by omega
  have hm1_pos : (0 : ℝ) < (m₀ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm3
    linarith
  have hm1_ne : (m₀ : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
  have hq₀_pos : 0 < q₀ := by linarith
  have hw_star_pos : ∀ u : Fin m₀, 0 < w_star u := by
    intro v; by_contra hle; push Not at hle
    have hwv0 : w_star v = 0 := le_antisymm hle (hw_simp.1 v)
    have hdrop := mSubMatForm_zero_coord_titu (fun a b => q₀ * A_star a b) 1
      (by rw [Fintype.card_fin]; exact hm3) hwv0
    rw [← mSubMatFormR_eq_mSubMatForm_one, ← mSubMatFormR_eq_mSubMatForm_one, hzero_star] at hdrop
    let Vsub := {u : Fin m₀ // u ≠ v}
    let Asub : Vsub → Vsub → ℝ := fun a b => A_star a.1 b.1
    let wsub : Vsub → ℝ := fun a => w_star a.1
    have hcard_sub : Fintype.card Vsub = m₀ - 1 := by simp [Vsub]
    have hwsub_sum : ∑ a : Vsub, wsub a = 1 := by
      have hsp := Finset.add_sum_erase Finset.univ w_star (Finset.mem_univ v)
      rw [hwv0, zero_add] at hsp
      have hsub : ∑ a : Vsub, wsub a = ∑ u ∈ Finset.univ.erase v, w_star u :=
        Finset.sum_bij (fun a _ => a.1) (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun u hu => ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [hsub, hsp, hw_simp.2]
    have hwsub_sq : ∑ a : Vsub, (wsub a) ^ 2 = ∑ u : Fin m₀, (w_star u) ^ 2 := by
      have hsp := Finset.add_sum_erase Finset.univ (fun u => (w_star u) ^ 2) (Finset.mem_univ v)
      have h0 : (w_star v) ^ 2 = 0 := by rw [hwv0]; ring
      have hsub : ∑ a : Vsub, (wsub a) ^ 2 = ∑ u ∈ Finset.univ.erase v, (w_star u) ^ 2 :=
        Finset.sum_bij (fun a _ => a.1) (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun u hu => ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [hsub]; linarith
    have hscale : mSubMatForm Asub q wsub =
        ((q : ℝ) / q₀) ^ 2 * mSubMatFormR Asub q₀ wsub -
        (((q : ℝ) / q₀) ^ 2 - 1) * (1 - ∑ a : Vsub, (wsub a) ^ 2) := by
      unfold mSubMatForm mSubMatFormR
      rw [hwsub_sum, one_pow]
      field_simp [ne_of_gt hq₀_pos]; ring
    have hq_ratio : 1 < ((q : ℝ) / q₀) ^ 2 := by
      have h1 : 1 < (q : ℝ) / q₀ := (one_lt_div hq₀_pos).mpr hq₀_lt
      nlinarith
    have hneg_sub : mSubMatForm Asub q wsub < 0 := by
      rw [hscale, hwsub_sq]
      nlinarith [sq_nonneg ((q : ℝ) / q₀)]
    have hnn := mSubFracCopos_transport (hIH (m₀ - 1) (by omega) (by omega)) hcard_sub
      (fun a b : Vsub => adj a.1 b.1) (isQFree_subtype hfree _) Asub
      (fun a b => by simpa [adjMat] using hA_star a.1 b.1) wsub
      (fun a => hw_simp.1 a.1) hwsub_sum
    linarith
  let Aq₀ : Fin m₀ → Fin m₀ → ℝ := fun u v => q₀ * A_star u v
  have hmv_Aq₀ : ∀ (z : Fin m₀ → ℝ) (u : Fin m₀), matVec Aq₀ z u = q₀ * matVec A_star z u := fun z u => by
    unfold matVec Aq₀; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
  obtain ⟨hc_val₀, hPSD₀⟩ := mSubMatForm_interior_kkt_psd hm2₀ Aq₀ w_star hw_simp hw_star_pos
    (fun x' hx' => by
      rw [← mSubMatFormR_eq_mSubMatForm_one, ← mSubMatFormR_eq_mSubMatForm_one]
      exact hmin_all A_star hA_star x' hx')
  set t_star : ℝ := q₀ / ((m₀ : ℝ) - 1) * ∑ u : Fin m₀, matVec A_star w_star u
  let r_star : Fin m₀ → ℝ := fun u => t_star - q₀ * matVec A_star w_star u
  have hG_eq_one : ((1 : ℕ) : ℝ) / ((m₀ : ℝ) - 1) * ∑ u : Fin m₀, matVec Aq₀ w_star u = t_star := by
    simp_rw [hmv_Aq₀, ← Finset.mul_sum, Nat.cast_one]
    dsimp only [t_star]; ring
  have hKKT_star : ∀ v : Fin m₀, q₀ * (∑ u : Fin m₀, A_star u v * r_star u) + w_star v = 1 := by
    intro v
    have hv := hc_val₀ v
    rw [← mSubMatFormR_eq_mSubMatForm_one, hzero_star, sub_zero] at hv
    simp_rw [hG_eq_one, hmv_Aq₀, Nat.cast_one, one_mul] at hv
    have hsum_eq : (∑ u : Fin m₀, Aq₀ u v * (t_star - q₀ * matVec A_star w_star u)) =
        q₀ * (∑ u : Fin m₀, A_star u v * r_star u) := by
      dsimp only [Aq₀, r_star]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [hsum_eq] at hv; exact hv
  have hPSD_star : ∀ z : Fin m₀ → ℝ, 0 ≤ mSubMatFormR A_star q₀ z := fun z => by
    have hz := hPSD₀ z
    rw [← mSubMatFormR_eq_mSubMatForm_one, ← mSubMatFormR_eq_mSubMatForm_one, hzero_star,
      zero_mul, sub_zero] at hz
    exact hz
  have hr_sum_star : ∑ u : Fin m₀, r_star u = t_star := by
    simp_rw [r_star, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hqY : q₀ * ∑ u : Fin m₀, matVec A_star w_star u = ((m₀ : ℝ) - 1) * t_star := by
      dsimp only [t_star]; field_simp [hm1_ne]
    linarith
  have ht_star_pos : 0 < t_star := by
    have hY_nn : 0 ≤ ∑ u : Fin m₀, matVec A_star w_star u :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (hA_star u v).1 (hw_star_pos v).le
    have hY_pos : 0 < ∑ u : Fin m₀, matVec A_star w_star u := by
      by_contra hle; push Not at hle
      have hY0 : ∑ u : Fin m₀, matVec A_star w_star u = 0 := le_antisymm hle hY_nn
      have hy0 : ∀ u : Fin m₀, matVec A_star w_star u = 0 := fun u =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun w _ =>
          Finset.sum_nonneg fun j _ => mul_nonneg (hA_star w j).1 (hw_star_pos j).le)).mp hY0 u (Finset.mem_univ u)
      have h0_eq : mSubMatFormR A_star q₀ w_star = 1 - ∑ u : Fin m₀, (w_star u) ^ 2 := by
        unfold mSubMatFormR; simp_rw [hy0]; simp [hw_simp.2]
      linarith
    exact mul_pos (div_pos hq₀_pos hm1_pos) hY_pos
  have hr_nn : ∀ v : Fin m₀, 0 ≤ r_star v := by
    intro v
    set yv : ℝ := matVec A_star w_star v
    have hyv_nn : 0 ≤ yv := Finset.sum_nonneg fun w _ => mul_nonneg (hA_star v w).1 (hw_star_pos w).le
    rcases eq_or_lt_of_le hyv_nn with hyv0 | hyv_pos
    · change 0 ≤ t_star - q₀ * yv; rw [← hyv0]; linarith
    · by_contra hrv_neg; push Not at hrv_neg
      let ε : ℝ := min 1 ((-r_star v) / (q₀ * yv))
      have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (by linarith) (mul_pos hq₀_pos hyv_pos))
      have hε_le1 : ε ≤ 1 := min_le_left _ _
      have hε_le2 : ε * (q₀ * yv) ≤ -r_star v :=
        (le_div_iff₀ (mul_pos hq₀_pos hyv_pos)).mp (min_le_right _ _)
      let A' : Fin m₀ → Fin m₀ → ℝ := fun u w => if u = v then (1 - ε) * A_star u w else A_star u w
      have hA' : A' ∈ matBox adj := fun u w => by
        dsimp only [A']; split_ifs
        · exact ⟨mul_nonneg (by linarith) (hA_star u w).1, by nlinarith [(hA_star u w).1, (hA_star u w).2]⟩
        · exact hA_star u w
      have hdiff := mSubMatForm_single_row_shift hm2₀ Aq₀ (fun u w => q₀ * A' u w) 1 w_star v
        (-(ε * (q₀ * yv))) t_star (r_star v) hG_eq_one.symm
        (by dsimp only [r_star]; rw [hmv_Aq₀, Nat.cast_one, one_mul])
        (fun u hu => by
          rw [hmv_Aq₀]; unfold matVec A'
          simp_rw [ite_eq_right hu]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring)
        (by
          rw [hmv_Aq₀]; unfold matVec A'
          simp only [↓reduceIte]
          have h1 : (∑ w : Fin m₀, q₀ * ((1 - ε) * A_star v w) * w_star w) =
              q₀ * (1 - ε) * yv := by
            dsimp only [yv, matVec]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ => by ring
          rw [h1]; dsimp only [yv, matVec]; ring)
      rw [← mSubMatFormR_eq_mSubMatForm_one, ← mSubMatFormR_eq_mSubMatForm_one] at hdiff
      have hge0 : 0 ≤ mSubMatFormR A' q₀ w_star - mSubMatFormR A_star q₀ w_star :=
        sub_nonneg.mpr (hmin_all A' hA' w_star hw_simp)
      have hfrac_le1 : ((m₀ : ℝ) - 2) / ((m₀ : ℝ) - 1) ≤ 1 := by rw [div_le_one hm1_pos]; linarith
      have hterm2 : ((1 : ℕ) : ℝ) ^ 2 * (-(ε * (q₀ * yv))) ^ 2 * (((m₀ : ℝ) - 2) / ((m₀ : ℝ) - 1)) ≤
          (ε * (q₀ * yv)) ^ 2 := by
        rw [Nat.cast_one, one_pow, one_mul, neg_sq]; nlinarith only [hfrac_le1, sq_nonneg (ε * (q₀ * yv))]
      rw [Nat.cast_one, mul_one] at hdiff
      have hpos_step : 0 < ε * (q₀ * yv) := mul_pos hε_pos (mul_pos hq₀_pos hyv_pos)
      nlinarith only [hdiff, hge0, hterm2, hε_le2, hpos_step]
  have hr_pos : ∀ v : Fin m₀, 0 < r_star v := by
    intro v; by_contra hle; push Not at hle
    have hrv0 : r_star v = 0 := le_antisymm hle (hr_nn v)
    have hdual := mSubMatForm_transpose_dual hm2₀ Aq₀ 1 w_star r_star t_star 0 hw_simp.2
      hG_eq_one.symm (ne_of_gt ht_star_pos)
      (fun u => by dsimp only [r_star]; rw [hmv_Aq₀, Nat.cast_one, one_mul])
      (fun u => by
        have hu := hKKT_star u; rw [Nat.cast_one, one_mul, sub_zero]
        have : ∑ a : Fin m₀, Aq₀ a u * r_star a = q₀ * ∑ a : Fin m₀, A_star a u * r_star a := by
          dsimp only [Aq₀]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        rw [this]; exact hu)
      (by rw [← mSubMatFormR_eq_mSubMatForm_one, hzero_star])
    rw [zero_mul] at hdual
    have hdual_zero : mSubMatFormR (fun u w => A_star w u) q₀ (fun u => r_star u / t_star) = 0 := by
      have hfac_ne : t_star ^ 2 * ((m₀ : ℝ) - 1) ≠ 0 := ne_of_gt (mul_pos (sq_pos_of_pos ht_star_pos) hm1_pos)
      have heq : mSubMatForm (fun u w => Aq₀ w u) 1 (fun u => r_star u / t_star) = 0 :=
        (mul_eq_zero.mp hdual).resolve_left hfac_ne
      rwa [← mSubMatFormR_eq_mSubMatForm_one] at heq
    have hr_1mS2_pos : 0 < 1 - ∑ u : Fin m₀, (r_star u / t_star) ^ 2 := by
      have hr_simp : (fun u => r_star u / t_star) ∈ simplex m₀ :=
        ⟨fun u => div_nonneg (hr_nn u) ht_star_pos.le, by
          rw [← Finset.sum_div, hr_sum_star, div_self (ne_of_gt ht_star_pos)]⟩
      have hnn := sum_sq_le_sq_sum_of_nonneg (fun u => r_star u / t_star) hr_simp.1
      rw [hr_simp.2, one_pow] at hnn
      by_contra hle1; push Not at hle1
      have heq1 : ∑ u : Fin m₀, (r_star u / t_star) ^ 2 = 1 := le_antisymm hnn (by linarith)
      have hmax_r : ∃ u₀ : Fin m₀, r_star u₀ / t_star = 1 := by
        by_contra hlt_all; push Not at hlt_all
        have hlt1 : ∀ u : Fin m₀, r_star u / t_star < 1 := fun u =>
          lt_of_le_of_ne (by rw [← hr_simp.2]; exact Finset.single_le_sum (fun z _ => hr_simp.1 z) (Finset.mem_univ u))
            (hlt_all u)
        obtain ⟨u₁, _, hu₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hr_simp.2]; norm_num)
        have hu₁_pos : 0 < r_star u₁ / t_star := lt_of_le_of_ne (hr_simp.1 u₁) (Ne.symm hu₁)
        have hsum_lt : ∑ u : Fin m₀, (r_star u / t_star) ^ 2 < ∑ u : Fin m₀, r_star u / t_star :=
          Finset.sum_lt_sum (fun u _ => by nlinarith [hr_simp.1 u, hlt1 u])
            ⟨u₁, Finset.mem_univ u₁, by nlinarith [hu₁_pos, hlt1 u₁]⟩
        rw [hr_simp.2] at hsum_lt; linarith
      obtain ⟨u₀, hu₀⟩ := hmax_r
      have hother0 : ∀ u : Fin m₀, u ≠ u₀ → r_star u = 0 := fun u hu => by
        have hsp := Finset.add_sum_erase Finset.univ (fun z => r_star z / t_star) (Finset.mem_univ u₀)
        rw [hu₀, hr_simp.2] at hsp
        have hsum0 : ∑ z ∈ Finset.univ.erase u₀, r_star z / t_star = 0 := by linarith
        have hz0 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hr_simp.1 z)).mp hsum0 u
          (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)
        exact (div_eq_zero_iff.mp hz0).resolve_right (ne_of_gt ht_star_pos)
      have hloop0 : A_star u₀ u₀ = 0 := by
        have hnl : ¬ adj u₀ u₀ := fun h => hfree 1 (by omega) (by omega) u₀ ⟨u₀, h, rfl⟩
        have h0 : adjMat adj u₀ u₀ = 0 := by simp [adjMat, hnl]
        exact le_antisymm (by linarith [(hA_star u₀ u₀).2]) (hA_star u₀ u₀).1
      have hsum_A : ∑ u : Fin m₀, A_star u u₀ * r_star u = 0 :=
        Finset.sum_eq_zero fun u _ => by
          by_cases hu : u = u₀
          · subst hu; rw [hloop0, zero_mul]
          · rw [hother0 u hu, mul_zero]
      have hwu₀ := hKKT_star u₀
      rw [hsum_A, mul_zero, zero_add] at hwu₀
      linarith [hw_lt1 u₀]
    have hdrop := mSubMatForm_zero_coord_titu (fun a b => q₀ * A_star b a) 1
      (by rw [Fintype.card_fin]; exact hm3) (x := fun u => r_star u / t_star) (v := v) (by simp [hrv0])
    rw [← mSubMatFormR_eq_mSubMatForm_one, ← mSubMatFormR_eq_mSubMatForm_one, hdual_zero] at hdrop
    let Vsub := {u : Fin m₀ // u ≠ v}
    let Bsub : Vsub → Vsub → ℝ := fun a b => A_star b.1 a.1
    let rsub : Vsub → ℝ := fun a => r_star a.1 / t_star
    have hcard_sub : Fintype.card Vsub = m₀ - 1 := by simp [Vsub]
    have hrsub_sum : ∑ a : Vsub, rsub a = 1 := by
      have hsp := Finset.add_sum_erase Finset.univ (fun u => r_star u / t_star) (Finset.mem_univ v)
      rw [hrv0, zero_div, zero_add] at hsp
      have hsub : ∑ a : Vsub, rsub a = ∑ u ∈ Finset.univ.erase v, r_star u / t_star :=
        Finset.sum_bij (fun a _ => a.1) (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun u hu => ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [hsub, hsp, ← Finset.sum_div, hr_sum_star, div_self (ne_of_gt ht_star_pos)]
    have hrsub_sq : ∑ a : Vsub, (rsub a) ^ 2 = ∑ u : Fin m₀, (r_star u / t_star) ^ 2 := by
      have hsp := Finset.add_sum_erase Finset.univ (fun u => (r_star u / t_star) ^ 2) (Finset.mem_univ v)
      have h0 : (r_star v / t_star) ^ 2 = 0 := by rw [hrv0, zero_div]; ring
      have hsub : ∑ a : Vsub, (rsub a) ^ 2 = ∑ u ∈ Finset.univ.erase v, (r_star u / t_star) ^ 2 :=
        Finset.sum_bij (fun a _ => a.1) (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun u hu => ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [hsub]; linarith
    have hscale : mSubMatForm Bsub q rsub =
        ((q : ℝ) / q₀) ^ 2 * mSubMatFormR Bsub q₀ rsub -
        (((q : ℝ) / q₀) ^ 2 - 1) * (1 - ∑ a : Vsub, (rsub a) ^ 2) := by
      unfold mSubMatForm mSubMatFormR
      rw [hrsub_sum, one_pow]
      field_simp [ne_of_gt hq₀_pos]; ring
    have hq_ratio : 1 < ((q : ℝ) / q₀) ^ 2 := by
      have h1 : 1 < (q : ℝ) / q₀ := (one_lt_div hq₀_pos).mpr hq₀_lt
      nlinarith
    have hneg_sub : mSubMatForm Bsub q rsub < 0 := by
      rw [hscale, hrsub_sq]; nlinarith [sq_nonneg ((q : ℝ) / q₀)]
    have hnn := mSubFracCopos_transport (hIH (m₀ - 1) (by omega) (by omega)) hcard_sub
      (fun a b : Vsub => revAdj adj a.1 b.1) (isQFree_subtype (isQFree_revAdj hfree) _) Bsub
      (fun a b => by
        have h := hA_star b.1 a.1
        dsimp [adjMat, revAdj] at h ⊢
        by_cases hab : adj b.1 a.1 <;> simp [hab] at h ⊢ <;> exact h)
      rsub (fun a => div_nonneg (hr_nn a.1) ht_star_pos.le) hrsub_sum
    linarith
  have hA_eq : A_star = adjMat adj := by
    funext u v
    by_cases huv : adj u v
    · have h1 : adjMat adj u v = 1 := by simp [adjMat, huv]
      rw [h1]; by_contra hne1
      have hlt1 : A_star u v < 1 := lt_of_le_of_ne (by linarith [(hA_star u v).2]) hne1
      let δ : ℝ := min (1 - A_star u v) (r_star u / (q₀ * w_star v))
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (hr_pos u) (mul_pos hq₀_pos (hw_star_pos v)))
      have hδ_le1 : δ ≤ 1 - A_star u v := min_le_left _ _
      have hδ_le2 : δ * (q₀ * w_star v) ≤ r_star u :=
        (le_div_iff₀ (mul_pos hq₀_pos (hw_star_pos v))).mp (min_le_right _ _)
      let A' : Fin m₀ → Fin m₀ → ℝ := fun i j => if i = u ∧ j = v then A_star i j + δ else A_star i j
      have hA' : A' ∈ matBox adj := fun i j => by
        dsimp only [A']; split_ifs with hij
        · rcases hij with ⟨rfl, rfl⟩
          exact ⟨by linarith [(hA_star i j).1], by rw [h1]; linarith⟩
        · exact hA_star i j
      have hdiff := mSubMatForm_single_row_shift hm2₀ Aq₀ (fun i j => q₀ * A' i j) 1 w_star u
        (q₀ * (δ * w_star v)) t_star (r_star u) hG_eq_one.symm
        (by dsimp only [r_star]; rw [hmv_Aq₀, Nat.cast_one, one_mul])
        (fun i hi => by
          rw [hmv_Aq₀]; unfold matVec A'
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by simp [hi]; ring)
        (by
          rw [hmv_Aq₀]; unfold matVec
          calc ∑ j : Fin m₀, q₀ * A' u j * w_star j
              = ∑ j : Fin m₀, (q₀ * (A_star u j * w_star j) + if j = v then q₀ * (δ * w_star v) else 0) :=
                Finset.sum_congr rfl fun j _ => by
                  by_cases hj : j = v
                  · subst hj; simp only [A', and_self, ↓reduceIte]; ring
                  · simp only [A', hj, and_false, ↓reduceIte, add_zero]; ring
            _ = q₀ * (∑ j : Fin m₀, A_star u j * w_star j) + q₀ * (δ * w_star v) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp)
      rw [← mSubMatFormR_eq_mSubMatForm_one, ← mSubMatFormR_eq_mSubMatForm_one] at hdiff
      have hge0 : 0 ≤ mSubMatFormR A' q₀ w_star - mSubMatFormR A_star q₀ w_star :=
        sub_nonneg.mpr (hmin_all A' hA' w_star hw_simp)
      have hfrac_le1 : ((m₀ : ℝ) - 2) / ((m₀ : ℝ) - 1) ≤ 1 := by rw [div_le_one hm1_pos]; linarith
      have hterm2 : ((1 : ℕ) : ℝ) ^ 2 * (q₀ * (δ * w_star v)) ^ 2 * (((m₀ : ℝ) - 2) / ((m₀ : ℝ) - 1)) ≤
          (δ * (q₀ * w_star v)) ^ 2 := by
        have hsq : ((1 : ℕ) : ℝ) ^ 2 * (q₀ * (δ * w_star v)) ^ 2 = (δ * (q₀ * w_star v)) ^ 2 := by
          rw [Nat.cast_one]; ring
        rw [hsq]; nlinarith only [hfrac_le1, sq_nonneg (δ * (q₀ * w_star v))]
      rw [Nat.cast_one, mul_one] at hdiff
      have hpos_step : 0 < δ * (q₀ * w_star v) := mul_pos hδ_pos (mul_pos hq₀_pos (hw_star_pos v))
      nlinarith only [hdiff, hge0, hterm2, hδ_le2, hpos_step]
    · have h0 : adjMat adj u v = 0 := by simp [adjMat, huv]
      rw [h0]; exact le_antisymm (by linarith [(hA_star u v).2]) (hA_star u v).1
  dsimp only [r_star, t_star] at hKKT_star hr_sum_star ht_star_pos hr_pos
  rw [hA_eq] at hzero_star hKKT_star hPSD_star hr_sum_star ht_star_pos hr_pos
  exact ⟨hw_star_pos, ht_star_pos, hr_pos, hr_sum_star, hKKT_star, hPSD_star, hzero_star⟩

/-- **Non-Maximal Critical Extraction (`exists_purePSDCriticalCore_of_fail`):**
    Given ANY `q`-free digraph `adj` on `Fin m₀` (`3 ≤ q < m₀`) failing `MSubFracCopos q m₀`
    while `MSubFracCopos q k` holds on all smaller orders `2 ≤ k < m₀`, there exists a
    `PurePSDCriticalCore q m₀` on the **EXACT SAME** adjacency relation `adj` (zero arcs added!). -/
theorem exists_purePSDCriticalCore_of_fail {q m₀ : ℕ} (hq3 : 3 ≤ q) (hmq : q < m₀)
    (hIH : ∀ k : ℕ, 2 ≤ k → k < m₀ → MSubFracCopos q k)
    (adj : Fin m₀ → Fin m₀ → Prop) [DecidableRel adj] (hfree : IsQFree adj q)
    (hfail_adj : ∃ A ∈ matBox adj, ∃ x ∈ simplex m₀, mSubMatForm A q x < 0) :
    ∃ P : PurePSDCriticalCore q m₀, P.adj = adj := by
  have hm3 : 3 ≤ m₀ := by omega
  have hm2₀ : 2 ≤ m₀ := by omega
  have hm1_pos : (0 : ℝ) < (m₀ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm3
    linarith
  -- Step 3: every vertex has `d⁻(v) ≤ m₀ - 2` (from `extract_fractional_minimizer`).
  have hno_full_in : ∀ v : Fin m₀, (inN adj v).card ≤ m₀ - 2 := by
    obtain ⟨x₁, hx₁, hx₁_pos, hmin₁, hneg₁, hg₁_pos, hKKT₁, hPSD₁⟩ :=
      extract_fractional_minimizer hq3 hmq hIH adj hfree hfail_adj
    have hhas_out : ∀ v : Fin m₀, ∃ w : Fin m₀, adj v w := fun v => by
      by_contra hno; push Not at hno
      have h0 : matVec (adjMat adj) x₁ v = 0 := by
        rw [matVec_adjMat_eq_outN]; exact Finset.sum_eq_zero fun w hw => (hno w (mem_outN.mp hw)).elim
      have hnn := mSubMatForm_nonneg_of_zero_row (adjMat adj) q (by rw [Fintype.card_fin]; exact hm2₀) v
        (fun w => by simp [adjMat, hno w]) hx₁.1
      linarith
    intro v
    obtain ⟨w, hvw⟩ := hhas_out v
    have hvw_ne : v ≠ w := fun h => hfree 1 (by omega) (by omega) v ⟨v, h ▸ hvw, rfl⟩
    have hnot_vv : ¬ adj v v := fun h => hfree 1 (by omega) (by omega) v ⟨v, h, rfl⟩
    have hnot_wv : ¬ adj w v := fun h => hfree 2 (by omega) (by omega) v ⟨w, hvw, v, h, rfl⟩
    have hsub : inN adj v ⊆ (Finset.univ.erase v).erase w := fun z hz => by
      have hzv : adj z v := mem_inN.mp hz
      refine Finset.mem_erase.mpr ⟨fun hzw => hnot_wv (hzw ▸ hzv),
        Finset.mem_erase.mpr ⟨fun hzv' => hnot_vv (hzv' ▸ hzv), Finset.mem_univ z⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw_ne.symm, Finset.mem_univ w⟩),
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hc
    omega
  -- Step 4: critical real threshold `q₀ = sSup S ∈ [2, q)` on `matBox adj × simplex m₀`.
  let S : Set ℝ :=
    {lam : ℝ | (2 : ℝ) ≤ lam ∧ lam ≤ (q : ℝ) ∧
      ∀ A ∈ matBox adj, ∀ x ∈ simplex m₀, 0 ≤ mSubMatFormR A lam x}
  have h2_mem : (2 : ℝ) ∈ S := by
    refine ⟨le_rfl, by exact_mod_cast (by omega : 2 ≤ q), fun A hA x hx => ?_⟩
    have hfree2 : IsQFree adj 2 := fun k hk1 hk2 => hfree k hk1 (by omega)
    have hne : Nonempty (Fin m₀) := ⟨⟨0, by omega⟩⟩
    let t0 : ℝ := 2 * (∑ u : Fin m₀, matVec A x u) / ((m₀ : ℝ) - 1)
    have hnn := normUsqShiftMat_q2_nonneg_of_matBox adj hfree2 A hA x hx.1 t0
    rw [normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; exact hm2₀)] at hnn
    have hzero_sq : (t0 - 2 * (∑ u : Fin m₀, matVec A x u) / ((Fintype.card (Fin m₀) : ℝ) - 1)) ^ 2 = 0 := by
      dsimp only [t0]; rw [Fintype.card_fin, sub_self, zero_pow (by decide)]
    rw [hzero_sq, mul_zero, add_zero] at hnn
    exact hnn
  have hS_ne : S.Nonempty := ⟨2, h2_mem⟩
  have hS_bdd : BddAbove S := ⟨(q : ℝ), fun lam hlam => hlam.2.1⟩
  let q₀ : ℝ := sSup S
  have hq₀_ge : (2 : ℝ) ≤ q₀ := le_csSup hS_bdd h2_mem
  have hq₀_le : q₀ ≤ (q : ℝ) := csSup_le hS_ne (fun lam hlam => hlam.2.1)
  have hq₀_pos : 0 < q₀ := by linarith
  -- Strict inequality `q₀ < q`
  have hq₀_lt : q₀ < (q : ℝ) := by
    obtain ⟨Af, hAf, xf, hxf, hnegf⟩ := hfail_adj
    set C1 : ℝ := (∑ u : Fin m₀, (matVec Af xf u) ^ 2) - (∑ u : Fin m₀, matVec Af xf u) ^ 2 / ((m₀ : ℝ) - 1)
    set C2 : ℝ := (∑ u : Fin m₀, xf u) ^ 2 - ∑ u : Fin m₀, (xf u) ^ 2
    have hC2_nn : 0 ≤ C2 := by
      dsimp only [C2]; linarith [sum_sq_le_sq_sum_of_nonneg xf hxf.1]
    have hneg_eq : (q : ℝ) ^ 2 * C1 + C2 < 0 := by
      dsimp only [C1, C2]; unfold mSubMatForm at hnegf; rw [Fintype.card_fin] at hnegf; exact hnegf
    have hC1_neg : C1 < 0 := by
      by_contra hge; push Not at hge
      nlinarith [sq_nonneg (q : ℝ)]
    let q₁ : ℝ := Real.sqrt (C2 / (-C1))
    have hq₁_sq : q₁ ^ 2 = C2 / (-C1) := Real.sq_sqrt (div_nonneg hC2_nn (by linarith))
    have hq₁_lt : q₁ < (q : ℝ) := by
      have hsq_lt : q₁ ^ 2 < (q : ℝ) ^ 2 := by
        rw [hq₁_sq, div_lt_iff₀ (by linarith : 0 < -C1)]; linarith
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
      nlinarith [Real.sqrt_nonneg (C2 / (-C1))]
    have hle_q₁ : q₀ ≤ q₁ := by
      refine csSup_le hS_ne fun lam hlam => ?_
      have hnn := hlam.2.2 Af hAf xf hxf
      unfold mSubMatFormR at hnn; rw [Fintype.card_fin] at hnn
      have hlam_sq : lam ^ 2 ≤ q₁ ^ 2 := by
        rw [hq₁_sq, le_div_iff₀ (by linarith : 0 < -C1)]; linarith
      have hq₁_nn : 0 ≤ q₁ := Real.sqrt_nonneg _
      nlinarith [hlam.1]
    linarith
  -- Closure `q₀ ∈ S` (pure algebra from `C1, C2`)
  have hq₀_mem : ∀ A ∈ matBox adj, ∀ x ∈ simplex m₀, 0 ≤ mSubMatFormR A q₀ x := by
    intro A hA x hx
    set C1 : ℝ := (∑ u : Fin m₀, (matVec A x u) ^ 2) - (∑ u : Fin m₀, matVec A x u) ^ 2 / ((m₀ : ℝ) - 1)
    set C2 : ℝ := (∑ u : Fin m₀, x u) ^ 2 - ∑ u : Fin m₀, (x u) ^ 2
    have hC2_nn : 0 ≤ C2 := by
      dsimp only [C2]; linarith [sum_sq_le_sq_sum_of_nonneg x hx.1]
    unfold mSubMatFormR; rw [Fintype.card_fin]
    change 0 ≤ q₀ ^ 2 * C1 + C2
    by_cases hC1_nn : 0 ≤ C1
    · nlinarith [sq_nonneg q₀]
    · push Not at hC1_nn
      by_contra hneg; push Not at hneg
      let q₁ : ℝ := Real.sqrt (C2 / (-C1))
      have hq₁_sq : q₁ ^ 2 = C2 / (-C1) := Real.sq_sqrt (div_nonneg hC2_nn (by linarith))
      have hq₁_lt : q₁ < q₀ := by
        have hsq_lt : q₁ ^ 2 < q₀ ^ 2 := by
          rw [hq₁_sq, div_lt_iff₀ (by linarith : 0 < -C1)]; linarith
        nlinarith [Real.sqrt_nonneg (C2 / (-C1)), hq₀_pos]
      have hle_q₁ : q₀ ≤ q₁ := by
        refine csSup_le hS_ne fun lam hlam => ?_
        have hnn := hlam.2.2 A hA x hx
        unfold mSubMatFormR at hnn; rw [Fintype.card_fin] at hnn
        have hlam_sq : lam ^ 2 ≤ q₁ ^ 2 := by
          rw [hq₁_sq, le_div_iff₀ (by linarith : 0 < -C1)]; linarith
        have hq₁_nn : 0 ≤ q₁ := Real.sqrt_nonneg _
        nlinarith [hlam.1, hlam_sq, hq₁_nn]
      linarith
  -- Step 5: attain `0` on the compact truncated simplex `Δ_tr` (bounded away from every corner!).
  let c_tr : ℝ := 1 - 1 / ((q : ℝ) ^ 2 + 1)
  let simTr : Set (Fin m₀ → ℝ) := {x | x ∈ simplex m₀ ∧ ∀ v : Fin m₀, x v ≤ c_tr}
  have hsimTr_compact : IsCompact simTr := by
    have hclosed : IsClosed {x : Fin m₀ → ℝ | ∀ v : Fin m₀, x v ≤ c_tr} := by
      have : {x : Fin m₀ → ℝ | ∀ v : Fin m₀, x v ≤ c_tr} = ⋂ v : Fin m₀, {x | x v ≤ c_tr} := by
        ext x; simp
      rw [this]
      exact isClosed_iInter fun v => isClosed_le (continuous_apply v) continuous_const
    exact (isCompact_simplex m₀).inter_right hclosed
  have hsimTr_unif : (fun _ : Fin m₀ => (1 : ℝ) / (m₀ : ℝ)) ∈ simTr := by
    have hm_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
    refine ⟨⟨fun _ => div_nonneg zero_le_one hm_pos.le, by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ne_of_gt hm_pos]⟩, fun _ => ?_⟩
    have hm_ge4 : (4 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (by omega : 4 ≤ m₀)
    have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hden_pos : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
    dsimp only [c_tr]
    have h1 : (1 : ℝ) / (m₀ : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hm_ge4
    have h2 : (1 : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  have hcont_q₀ : Continuous (fun p : (Fin m₀ → Fin m₀ → ℝ) × (Fin m₀ → ℝ) => mSubMatFormR p.1 q₀ p.2) := by
    have hmv : ∀ u : Fin m₀, Continuous (fun p : (Fin m₀ → Fin m₀ → ℝ) × (Fin m₀ → ℝ) => matVec p.1 p.2 u) :=
      fun u => continuous_finsetSum _ fun v _ =>
        ((continuous_apply v).comp ((continuous_apply u).comp continuous_fst)).mul
          ((continuous_apply v).comp continuous_snd)
    have h1 : Continuous (fun p : (Fin m₀ → Fin m₀ → ℝ) × (Fin m₀ → ℝ) => ∑ u : Fin m₀, (matVec p.1 p.2 u) ^ 2) :=
      continuous_finsetSum _ fun u _ => (hmv u).pow 2
    have h2 : Continuous (fun p : (Fin m₀ → Fin m₀ → ℝ) × (Fin m₀ → ℝ) => ∑ u : Fin m₀, matVec p.1 p.2 u) :=
      continuous_finsetSum _ fun u _ => hmv u
    have h3 : Continuous (fun p : (Fin m₀ → Fin m₀ → ℝ) × (Fin m₀ → ℝ) => ∑ u : Fin m₀, p.2 u) :=
      continuous_finsetSum _ fun u _ => (continuous_apply u).comp continuous_snd
    have h4 : Continuous (fun p : (Fin m₀ → Fin m₀ → ℝ) × (Fin m₀ → ℝ) => ∑ u : Fin m₀, (p.2 u) ^ 2) :=
      continuous_finsetSum _ fun u _ => ((continuous_apply u).comp continuous_snd).pow 2
    dsimp [mSubMatFormR]
    exact (continuous_const.mul (h1.sub ((h2.pow 2).div_const _))).add ((h3.pow 2).sub h4)
  obtain ⟨A_star, hA_star, w_star, hw_star_tr, hmin_tr⟩ :=
    exists_isMinOn_prod (matBox_compact adj) hsimTr_compact (adjMat_mem_matBox adj) hsimTr_unif hcont_q₀
  have hzero_star : mSubMatFormR A_star q₀ w_star = 0 := by
    have hnn := hq₀_mem A_star hA_star w_star hw_star_tr.1
    by_contra hne
    set δ : ℝ := mSubMatFormR A_star q₀ w_star
    have hδ_pos : 0 < δ := lt_of_le_of_ne hnn (Ne.symm hne)
    let lam₁ : ℝ := min (q : ℝ) (Real.sqrt (q₀ ^ 2 + δ / ((m₀ : ℝ) ^ 2 + 1)))
    have hlam₁_gt : q₀ < lam₁ := by
      refine lt_min hq₀_lt ?_
      have hsq_lt : q₀ ^ 2 < Real.sqrt (q₀ ^ 2 + δ / ((m₀ : ℝ) ^ 2 + 1)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        have : 0 < δ / ((m₀ : ℝ) ^ 2 + 1) := div_pos hδ_pos (by positivity)
        linarith
      nlinarith [Real.sqrt_nonneg (q₀ ^ 2 + δ / ((m₀ : ℝ) ^ 2 + 1)), hq₀_pos]
    have hlam₁_mem : lam₁ ∈ S := by
      refine ⟨by linarith, min_le_left _ _, fun A hA x hx => ?_⟩
      by_cases hx_tr : x ∈ simTr
      · have hge_δ : δ ≤ mSubMatFormR A q₀ x := hmin_tr A hA x hx_tr
        have hmv_le1 : ∀ u : Fin m₀, matVec A x u ≤ 1 := fun u => by
          unfold matVec
          calc ∑ v : Fin m₀, A u v * x v ≤ ∑ v : Fin m₀, 1 * x v :=
                Finset.sum_le_sum fun v _ => by
                  have h1 : adjMat adj u v ≤ 1 := by unfold adjMat; split_ifs <;> norm_num
                  nlinarith [(hA u v).2, hx.1 v]
            _ = 1 := by simp [hx.2]
        have hY_le : ∑ u : Fin m₀, matVec A x u ≤ (m₀ : ℝ) := by
          calc ∑ u : Fin m₀, matVec A x u ≤ ∑ _u : Fin m₀, (1 : ℝ) := Finset.sum_le_sum fun u _ => hmv_le1 u
            _ = (m₀ : ℝ) := by simp
        have hY_nn : 0 ≤ ∑ u : Fin m₀, matVec A x u :=
          Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (hA u v).1 (hx.1 v)
        have hC1_lb : -((m₀ : ℝ) ^ 2) ≤ (∑ u : Fin m₀, (matVec A x u) ^ 2) -
            (∑ u : Fin m₀, matVec A x u) ^ 2 / ((m₀ : ℝ) - 1) := by
          have h1 : (∑ u : Fin m₀, matVec A x u) ^ 2 / ((m₀ : ℝ) - 1) ≤ (m₀ : ℝ) ^ 2 := by
            rw [div_le_iff₀ hm1_pos]
            have hm_ge2 : (1 : ℝ) ≤ (m₀ : ℝ) - 1 := by
              have : (3 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm3
              linarith
            nlinarith
          have h2 : 0 ≤ ∑ u : Fin m₀, (matVec A x u) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith
        have hlam_sq_le : lam₁ ^ 2 - q₀ ^ 2 ≤ δ / ((m₀ : ℝ) ^ 2 + 1) := by
          have hle_sqrt : lam₁ ≤ Real.sqrt (q₀ ^ 2 + δ / ((m₀ : ℝ) ^ 2 + 1)) := min_le_right _ _
          have hsq : lam₁ ^ 2 ≤ q₀ ^ 2 + δ / ((m₀ : ℝ) ^ 2 + 1) := by
            have h1 : lam₁ ^ 2 ≤ Real.sqrt (q₀ ^ 2 + δ / ((m₀ : ℝ) ^ 2 + 1)) ^ 2 := by
              nlinarith [hq₀_pos, hlam₁_gt]
            rw [Real.sq_sqrt (by positivity)] at h1; exact h1
          linarith
        have hdiff_eq : mSubMatFormR A lam₁ x - mSubMatFormR A q₀ x =
            (lam₁ ^ 2 - q₀ ^ 2) * ((∑ u : Fin m₀, (matVec A x u) ^ 2) -
              (∑ u : Fin m₀, matVec A x u) ^ 2 / ((m₀ : ℝ) - 1)) := by
          unfold mSubMatFormR; rw [Fintype.card_fin]; ring
        have hdiff_lb : -((lam₁ ^ 2 - q₀ ^ 2) * (m₀ : ℝ) ^ 2) ≤ mSubMatFormR A lam₁ x - mSubMatFormR A q₀ x := by
          rw [hdiff_eq]
          have hpos_d : 0 ≤ lam₁ ^ 2 - q₀ ^ 2 := by nlinarith [hq₀_pos, hlam₁_gt]
          nlinarith [mul_le_mul_of_nonneg_left hC1_lb hpos_d]
        have hprod_le : (lam₁ ^ 2 - q₀ ^ 2) * (m₀ : ℝ) ^ 2 ≤ δ := by
          calc (lam₁ ^ 2 - q₀ ^ 2) * (m₀ : ℝ) ^ 2
              ≤ (δ / ((m₀ : ℝ) ^ 2 + 1)) * (m₀ : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right hlam_sq_le (sq_nonneg _)
            _ ≤ δ := by
                rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (m₀ : ℝ) ^ 2 + 1)]
                nlinarith
        linarith
      · have hnot_tr : ¬ (∀ v : Fin m₀, x v ≤ c_tr) := fun h => hx_tr ⟨hx, h⟩
        push Not at hnot_tr
        obtain ⟨v, hv_gt⟩ := hnot_tr
        have hlb := mSubMatFormR_corner_lower_bound hm3 adj hno_full_in A hA lam₁ (by linarith) x hx v
        have hη_nn : 0 ≤ 1 - x v := by
          have : x v ≤ 1 := by rw [← hx.2]; exact Finset.single_le_sum (fun u _ => hx.1 u) (Finset.mem_univ v)
          linarith
        have hη_lt : 1 - x v < 1 / ((q : ℝ) ^ 2 + 1) := by dsimp only [c_tr] at hv_gt; linarith
        have hlam_le_q : lam₁ ≤ (q : ℝ) := min_le_left _ _
        have hfac_nn : 0 ≤ 1 - (lam₁ ^ 2 + 1) * (1 - x v) := by
          have h1 : lam₁ ^ 2 + 1 ≤ (q : ℝ) ^ 2 + 1 := by nlinarith [hq₀_pos, hlam₁_gt]
          have h2 : (1 - x v) * ((q : ℝ) ^ 2 + 1) ≤ 1 :=
            (le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ 2 + 1)).mp hη_lt.le
          nlinarith
        linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη_nn) hfac_nn]
    exact (not_lt_of_ge (le_csSup hS_bdd hlam₁_mem)) hlam₁_gt
  -- Step 6: extract strictly positive primal/dual pair & pure PSD via `purePSD_critical_extract`!
  have hmin_all : ∀ A ∈ matBox adj, ∀ x ∈ simplex m₀,
      mSubMatFormR A_star q₀ w_star ≤ mSubMatFormR A q₀ x := fun A hA x hx => by
    rw [hzero_star]; exact hq₀_mem A hA x hx
  have hc_lt1 : c_tr < 1 := by
    dsimp only [c_tr]; have : 0 < 1 / ((q : ℝ) ^ 2 + 1) := div_pos one_pos (by positivity); linarith
  have hw_lt1 : ∀ u : Fin m₀, w_star u < 1 := fun u => lt_of_le_of_lt (hw_star_tr.2 u) hc_lt1
  have hw_star_1mS2_pos : 0 < 1 - ∑ u : Fin m₀, (w_star u) ^ 2 := by
    have hsq : ∑ u : Fin m₀, (w_star u) ^ 2 ≤ c_tr * ∑ u : Fin m₀, w_star u := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun u _ => by
        have := hw_star_tr.2 u; nlinarith [hw_star_tr.1.1 u]
    rw [hw_star_tr.1.2, mul_one] at hsq
    linarith
  obtain ⟨hw_star_pos, ht_star_pos, hr_pos, hr_sum_star, hKKT_star, hPSD_star, hzero_adj⟩ :=
    purePSD_critical_extract hq3 hmq adj hfree hIH q₀ hq₀_ge hq₀_lt A_star hA_star w_star
      hw_star_tr.1 hw_lt1 hw_star_1mS2_pos hzero_star hmin_all
  let t_star : ℝ := q₀ / ((m₀ : ℝ) - 1) * ∑ u : Fin m₀, matVec (adjMat adj) w_star u
  let r_star : Fin m₀ → ℝ := fun u => t_star - q₀ * matVec (adjMat adj) w_star u
  have hr_def' : ∀ u : Fin m₀, r_star u = t_star - q₀ * matVec (adjMat adj) w_star u := fun _ => rfl
  have hPSD_all : ∀ (z : Fin m₀ → ℝ) (s : ℝ), 0 ≤ normUsqShiftR q₀ adj z s := fun z s => by
    rw [normUsqShiftR_eq_normUsqShiftMat]
    exact (hPSD_star z).trans (mSubMatFormR_le_normUsqShiftMat (by rw [Fintype.card_fin]; exact hm2₀) q₀ _ z s)
  have hPSD_rev_all : ∀ (z : Fin m₀ → ℝ) (s : ℝ), 0 ≤ normUsqShiftR q₀ (revAdj adj) z s :=
    (normUsqShiftR_psd_iff_revAdj q₀ adj).mp hPSD_all
  have hzero_primal : normUsqShiftR q₀ adj w_star t_star = 0 := by
    rw [normUsqShiftR_eq_normUsqShiftMat,
      normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; exact hm2₀),
      hzero_adj, zero_add]
    have hts : t_star = q₀ * (∑ u : Fin m₀, matVec (adjMat adj) w_star u) / ((Fintype.card (Fin m₀) : ℝ) - 1) := by
      dsimp only [t_star]; rw [Fintype.card_fin]; ring
    rw [hts, sub_self, zero_pow (by decide), mul_zero]
  have hzero_dual : normUsqShiftR q₀ (revAdj adj) r_star 1 = 0 := by
    have hr_pos_eq : ∀ u : Fin m₀, max (t_star - q₀ * ∑ v ∈ outN adj u, w_star v) 0 = r_star u := fun u => by
      rw [← matVec_adjMat_eq_outN, ← hr_def' u, max_eq_left (hr_pos u).le]
    have hpos_val : normUsqShiftPos q₀ adj w_star t_star = -0 := by
      rw [neg_zero, ← hzero_primal]
      unfold normUsqShiftPos normUsqShiftR
      congr 3
      exact Finset.sum_congr rfl fun u _ => by rw [hr_pos_eq u, hr_def' u, matVec_adjMat_eq_outN]
    have hrev_pos := normUsqShiftPos_reverse_duality q₀ adj w_star (fun v => (hw_star_pos v).le)
      hw_star_tr.1.2 t_star 0
      (by simp_rw [hr_pos_eq]; exact hr_sum_star)
      (fun v => by
        simp_rw [hr_pos_eq]
        rw [add_zero, ← hKKT_star v]
        congr 2
        rw [sum_outN_eq (revAdj adj) v r_star]
        exact Finset.sum_congr rfl fun u _ => by
          by_cases huv : adj u v <;> simp [adjMat, revAdj, huv]; rfl)
      hpos_val
    have hrev_eq : normUsqShiftPos q₀ (revAdj adj) r_star 1 = normUsqShiftR q₀ (revAdj adj) r_star 1 := by
      unfold normUsqShiftPos normUsqShiftR
      congr 3
      refine Finset.sum_congr rfl fun v _ => ?_
      have hv : 1 - q₀ * ∑ u ∈ outN (revAdj adj) v, r_star u = w_star v := by
        have h1 : (∑ u ∈ outN (revAdj adj) v, r_star u) = ∑ u : Fin m₀, adjMat adj u v * r_star u := by
          rw [sum_outN_eq (revAdj adj) v r_star]
          exact Finset.sum_congr rfl fun u _ => by
            by_cases huv : adj u v <;> simp [adjMat, revAdj, huv]
        rw [h1]; linarith [hKKT_star v]
      rw [hv, max_eq_left (hw_star_pos v).le]
    rw [← hrev_eq]
    simpa only [hr_pos_eq, add_zero, neg_zero, zero_mul] using hrev_pos
  refine ⟨{
    hq := hq3
    hm := hmq
    adj := adj
    decAdj := inferInstance
    hfree := hfree
    hIH_frac := hIH
    q₀ := q₀
    hq₀_ge := hq₀_ge
    hq₀_lt := hq₀_lt
    w := w_star
    hw_pos := hw_star_pos
    hw_sum := hw_star_tr.1.2
    t := t_star
    ht_pos := ht_star_pos
    r := r_star
    hr_def := hr_def'
    hr_pos := hr_pos
    hr_sum := hr_sum_star
    hKKT := hKKT_star
    hPSD := hPSD_all
    hPSD_rev := hPSD_rev_all
    hzero := hzero_primal
    hzero_rev := hzero_dual
  }, rfl⟩

/-- **MASTER DIRECT CAPSTONE THEOREM (Maximal Pure-PSD Critical Reduction of Literal `CH`):**
    Refuting `PurePSDCriticalObstruction q m` for all `q, m` proves literal
    `CH.CaccettaHaggkvistConjecture` for ALL `q ≥ 2` and ALL `r ≥ 1`!
    This eliminates SPN / non-PSD matrices `N`, non-maximal supports, and the negative defect `μ`. -/
theorem literal_CH_of_no_purePSDCriticalObstruction
    (hNoPure : ∀ q m : ℕ, ¬ Nonempty (PurePSDCriticalObstruction q m)) :
    CH.CaccettaHaggkvistConjecture := by
  refine full_ch_of_mSubFracCopos (fun q m hq3 hm2 => ?_)
  by_contra hnot
  classical
  have hfail_ord : ∃ k : ℕ, 2 ≤ k ∧ ¬ MSubFracCopos q k := ⟨m, hm2, hnot⟩
  let m₀ := Nat.find hfail_ord
  have hm_spec : 2 ≤ m₀ ∧ ¬ MSubFracCopos q m₀ := Nat.find_spec hfail_ord
  have hIH : ∀ k : ℕ, 2 ≤ k → k < m₀ → MSubFracCopos q k := fun k hk2 hkm => by
    by_contra hnot'; exact Nat.find_min hfail_ord hkm ⟨hk2, hnot'⟩
  have hmq : q < m₀ := by
    by_contra hle; push Not at hle
    exact hm_spec.2 (mSubFracCopos_base_le_q hm_spec.1 hle)
  let failEdgeSet : Finset (Finset (Fin m₀ × Fin m₀)) :=
    Finset.univ.filter fun E =>
      IsQFree (fun u v => (u, v) ∈ E) q ∧
      ∃ A ∈ matBox (fun u v => (u, v) ∈ E), ∃ x ∈ simplex m₀, mSubMatForm A q x < 0
  have hfail_ne : failEdgeSet.Nonempty := by
    have h := hm_spec.2; dsimp [MSubFracCopos] at h; push Not at h
    obtain ⟨adj₀, _, hfree₀, A₀, hA₀, x₀, hx₀, hneg₀⟩ := h
    let E₀ : Finset (Fin m₀ × Fin m₀) := Finset.univ.filter fun p => adj₀ p.1 p.2
    have hiff : ∀ u v : Fin m₀, ((u, v) ∈ E₀) ↔ adj₀ u v := fun u v => by simp [E₀]
    have hfreeE : IsQFree (fun u v => (u, v) ∈ E₀) q := by
      have heq : (fun u v => (u, v) ∈ E₀) = adj₀ := funext fun u => funext fun v => propext (hiff u v)
      rwa [heq]
    have hA₀' : A₀ ∈ matBox (fun u v => (u, v) ∈ E₀) := fun u v => by
      have heq : adjMat (fun a b => (a, b) ∈ E₀) u v = adjMat adj₀ u v := by
        unfold adjMat; simp [hiff u v]
      rw [heq]; exact hA₀ u v
    exact ⟨E₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfreeE, A₀, hA₀', x₀, hx₀, hneg₀⟩⟩
  obtain ⟨E, hE_mem, hE_max⟩ := Finset.exists_max_image failEdgeSet Finset.card hfail_ne
  let adj : Fin m₀ → Fin m₀ → Prop := fun u v => (u, v) ∈ E
  have hfree : IsQFree adj q := (Finset.mem_filter.mp hE_mem).2.1
  have hfail_adj : ∃ A ∈ matBox adj, ∃ x ∈ simplex m₀, mSubMatForm A q x < 0 :=
    (Finset.mem_filter.mp hE_mem).2.2
  have hmax : ∀ u v : Fin m₀, u ≠ v → ¬ adj u v →
      ¬ IsQFree (fun a b => adj a b ∨ (a = u ∧ b = v)) q := by
    intro u v _ hnuv hfree_add
    let E' : Finset (Fin m₀ × Fin m₀) := insert (u, v) E
    have hiff' : ∀ a b : Fin m₀, ((a, b) ∈ E') ↔ (adj a b ∨ (a = u ∧ b = v)) := fun a b => by
      simp [E', adj, Prod.mk.injEq, or_comm]
    have hfreeE' : IsQFree (fun a b => (a, b) ∈ E') q := by
      have heq : (fun a b => (a, b) ∈ E') = (fun a b => adj a b ∨ (a = u ∧ b = v)) :=
        funext fun a => funext fun b => propext (hiff' a b)
      rwa [heq]
    obtain ⟨A₀, hA₀, x₀, hx₀, hneg₀⟩ := hfail_adj
    have hA₀' : A₀ ∈ matBox (fun a b => (a, b) ∈ E') := fun a b => by
      refine ⟨(hA₀ a b).1, (hA₀ a b).2.trans ?_⟩
      unfold adjMat
      by_cases hab : adj a b
      · have hmem' : (a, b) ∈ E' := (hiff' a b).mpr (Or.inl hab)
        simp [hab, hmem']
      · simp only [hab, ↓reduceIte]; split_ifs <;> norm_num
    have hE'_mem : E' ∈ failEdgeSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfreeE', A₀, hA₀', x₀, hx₀, hneg₀⟩
    have hle := hE_max E' hE'_mem
    have hcard_lt : E.card < E'.card := by
      dsimp only [E']; rw [Finset.card_insert_of_notMem hnuv]; omega
    omega
  obtain ⟨Pcore, hP_adj⟩ := exists_purePSDCriticalCore_of_fail hq3 hmq hIH adj hfree hfail_adj
  exact hNoPure q m₀ ⟨{ Pcore with
    hmax := fun u v huv hna => by rw [hP_adj] at hna ⊢; exact hmax u v huv hna }⟩


/-! ### Part 24: All-`q` Golden Dual, Lorentz-SOS Collapse, Spectral-Threshold Bound `1/q₀² - 1/q² ≤ 1/(4(m-2))`, and Uniform Deletion -/

namespace GoldenDual

/-- **Exact 4-Line Golden Dual (ALL `λ > 0`, ALL digraphs `D`, ALL `w ∈ Δ(V)`):**
    `Φ_λ⁺(D, w, t) ≥ 0` for all `t ≥ 0` if and only if there exists `r ∈ Δ(V)` with
    `λ · rᵀ A w ≤ √((1 - ‖w‖₂²)(1 - ‖r‖₂²))`. -/
theorem normUsqShiftPos_iff_exists_simplex {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (lam : ℝ) (hlam : 0 < lam) (D : V → V → Prop) [DecidableRel D]
    (w : V → ℝ) (hw0 : ∀ u, 0 ≤ w u) (hw1 : ∑ u : V, w u = 1)
    (hS : 0 < 1 - ∑ u : V, (w u) ^ 2) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ normUsqShiftPos lam D w t) ↔
      ∃ r : V → ℝ, (∀ u, 0 ≤ r u) ∧ (∑ u : V, r u = 1) ∧
        lam * (∑ u : V, r u * ∑ v ∈ outN D u, w v) ≤
          Real.sqrt ((1 - ∑ u : V, (w u) ^ 2) * (1 - ∑ u : V, (r u) ^ 2)) := by
  set S : ℝ := 1 - ∑ u : V, (w u) ^ 2
  set d : V → ℝ := fun u => lam * ∑ v ∈ outN D u, w v
  have hd0 : ∀ u, 0 ≤ d u := fun u =>
    mul_nonneg hlam.le (Finset.sum_nonneg fun v _ => hw0 v)
  have hphi_eq : ∀ t : ℝ,
      normUsqShiftPos lam D w t = (∑ u : V, (max (t - d u) 0) ^ 2) - t ^ 2 + S := by
    intro t; unfold normUsqShiftPos; rw [hw1]; simp [S, d]; ring
  constructor
  · -- (⇒) Construct r from the unique positive zero t* of h(t) = ∑ max(t - d_u, 0) - t (or e_{u₀} if d_{u₀} = 0).
    intro hphi
    obtain ⟨u₀, _, hu₀min⟩ := Finset.exists_min_image (Finset.univ : Finset V) d Finset.univ_nonempty
    by_cases hzero : d u₀ = 0
    · refine ⟨fun u => if u = u₀ then 1 else 0, fun u => by dsimp; split_ifs <;> norm_num, by simp, ?_⟩
      have h1 : lam * ∑ u : V, (if u = u₀ then (1 : ℝ) else 0) * ∑ v ∈ outN D u, w v = d u₀ := by
        simp [d]
      rw [h1, hzero]
      exact Real.sqrt_nonneg _
    · have hdmin_pos : 0 < d u₀ := lt_of_le_of_ne (hd0 u₀) (Ne.symm hzero)
      have hcard2 : 2 ≤ Fintype.card V := by
        by_contra hlt
        have hcard1 : Fintype.card V = 1 := by
          have := Fintype.card_pos (α := V); omega
        obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp hcard1
        have hwx : w x = 1 := by
          have : ∑ u : V, w u = w x := by
            rw [Finset.sum_eq_single x]
            · intro u _ hux; exact absurd (hx u) hux
            · intro h; exact absurd (Finset.mem_univ x) h
          linarith
        have hsq : ∑ u : V, (w u) ^ 2 = 1 := by
          rw [Finset.sum_eq_single x]
          · rw [hwx]; norm_num
          · intro u _ hux; exact absurd (hx u) hux
          · intro h; exact absurd (Finset.mem_univ x) h
        linarith
      let h : ℝ → ℝ := fun t => (∑ u : V, max (t - d u) 0) - t
      have hcont : Continuous h := by
        refine (continuous_finsetSum _ fun u _ => ?_).sub continuous_id
        exact (continuous_id.sub continuous_const).max continuous_const
      set T : ℝ := 2 * (∑ u : V, d u) + 1
      have hd_le_sum : ∀ u : V, d u ≤ ∑ x : V, d x := fun u =>
        Finset.single_le_sum (fun x _ => hd0 x) (Finset.mem_univ u)
      have hleT : d u₀ ≤ T := by
        have := hd_le_sum u₀
        have : 0 ≤ ∑ x : V, d x := Finset.sum_nonneg fun x _ => hd0 x
        linarith
      have h_lo : h (d u₀) ≤ 0 := by
        have hzero_sum : ∑ u : V, max (d u₀ - d u) 0 = 0 := by
          refine Finset.sum_eq_zero fun u _ => ?_
          have := hu₀min u (Finset.mem_univ u)
          exact max_eq_right (by linarith)
        simp [h, hzero_sum]; linarith
      have h_hi : 0 ≤ h T := by
        have hpos_terms : ∑ u : V, max (T - d u) 0 = ∑ u : V, (T - d u) := by
          refine Finset.sum_congr rfl fun u _ => max_eq_left ?_
          have := hd_le_sum u
          have : 0 ≤ ∑ x : V, d x := Finset.sum_nonneg fun x _ => hd0 x
          linarith
        have hsum_T : ∑ u : V, (T - d u) = (Fintype.card V : ℝ) * T - ∑ u : V, d u := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcardR : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard2
        have hTpos : 0 ≤ T := by
          have : 0 ≤ ∑ x : V, d x := Finset.sum_nonneg fun x _ => hd0 x
          linarith
        have h1 : (Fintype.card V : ℝ) * T ≥ 2 * T := by nlinarith
        dsimp [h]; rw [hpos_terms, hsum_T]; linarith
      obtain ⟨t, ⟨ht_lo, _⟩, ht_zero⟩ := intermediate_value_Icc hleT hcont.continuousOn ⟨h_lo, h_hi⟩
      have ht_pos : 0 < t := lt_of_lt_of_le hdmin_pos ht_lo
      have ht_sum : ∑ u : V, max (t - d u) 0 = t := sub_eq_zero.mp ht_zero
      let r : V → ℝ := fun u => max (t - d u) 0 / t
      have hr0 : ∀ u, 0 ≤ r u := fun u => div_nonneg (le_max_right _ _) ht_pos.le
      have hr1 : ∑ u : V, r u = 1 := by
        dsimp [r]; rw [← Finset.sum_div, ht_sum, div_self ht_pos.ne']
      refine ⟨r, hr0, hr1, ?_⟩
      set R : ℝ := ∑ u : V, (r u) ^ 2
      have hR_le1 : R ≤ 1 := by
        have hle : ∀ u, (r u) ^ 2 ≤ r u := fun u => by
          have h1 : r u ≤ 1 := by
            have := Finset.single_le_sum (fun x _ => hr0 x) (Finset.mem_univ u)
            linarith [hr1]
          nlinarith [hr0 u]
        calc R = ∑ u : V, (r u) ^ 2 := rfl
          _ ≤ ∑ u : V, r u := Finset.sum_le_sum fun u _ => hle u
          _ = 1 := hr1
      have hterm : ∀ u, r u * (t - d u) = t * (r u) ^ 2 := by
        intro u
        dsimp [r]
        by_cases htu : 0 ≤ t - d u
        · rw [max_eq_left htu]; field_simp [ht_pos.ne']
        · rw [max_eq_right (le_of_not_ge htu)]; simp
      have hdot : ∑ u : V, r u * d u = t * (1 - R) := by
        have h1 : ∑ u : V, r u * (t - d u) = t * R := by
          simp_rw [hterm, ← Finset.mul_sum]; rfl
        have h2 : ∑ u : V, r u * (t - d u) = t - ∑ u : V, r u * d u := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hr1, one_mul]
        linarith
      have hphit := hphi t ht_pos.le
      rw [hphi_eq t] at hphit
      have hsq_eq : ∑ u : V, (max (t - d u) 0) ^ 2 = t ^ 2 * R := by
        have : ∀ u, (max (t - d u) 0) ^ 2 = t ^ 2 * (r u) ^ 2 := fun u => by
          dsimp [r]; field_simp [ht_pos.ne']
        simp_rw [this, ← Finset.mul_sum]; rfl
      rw [hsq_eq] at hphit
      have htR_le_S : t ^ 2 * (1 - R) ≤ S := by linarith
      have hdot_eq : lam * (∑ u : V, r u * ∑ v ∈ outN D u, w v) = ∑ u : V, r u * d u := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by dsimp [d]; ring
      rw [hdot_eq, hdot]
      have hsq_le : (t * (1 - R)) ^ 2 ≤ S * (1 - R) := by
        have h1R : 0 ≤ 1 - R := by linarith
        nlinarith
      have hnn : 0 ≤ t * (1 - R) := mul_nonneg ht_pos.le (by linarith)
      calc
        t * (1 - R) = Real.sqrt ((t * (1 - R)) ^ 2) := (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt (S * (1 - R)) := Real.sqrt_le_sqrt hsq_le
  · -- (⇐) Exact 5-line Cauchy–Schwarz + completing-the-square identity.
    rintro ⟨r, hr0, hr1, hbound⟩ t ht
    rw [hphi_eq t]
    set R : ℝ := ∑ u : V, (r u) ^ 2
    have h1R : 0 ≤ 1 - R := by
      have hle : ∀ u, (r u) ^ 2 ≤ r u := fun u => by
        have h1 : r u ≤ 1 := by
          have := Finset.single_le_sum (fun x _ => hr0 x) (Finset.mem_univ u)
          linarith [hr1]
        nlinarith [hr0 u]
      have : R ≤ 1 := (Finset.sum_le_sum fun u _ => hle u).trans_eq hr1
      linarith
    have hR_pos : 0 < R := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ => (1 : ℝ)) r
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hr1] at hcs
      have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
      nlinarith
    by_cases htS : t ^ 2 ≤ S
    · have hsum_nn : 0 ≤ ∑ u : V, (max (t - d u) 0) ^ 2 :=
        Finset.sum_nonneg fun u _ => sq_nonneg _
      linarith
    · push Not at htS
      set a : V → ℝ := fun u => max (t - d u) 0
      have hdot_ge : t - Real.sqrt (S * (1 - R)) ≤ ∑ u : V, r u * a u := by
        have h1 : ∑ u : V, r u * (t - d u) ≤ ∑ u : V, r u * a u :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hr0 u)
        have h2 : ∑ u : V, r u * (t - d u) = t - lam * (∑ u : V, r u * ∑ v ∈ outN D u, w v) := by
          have hsub : ∑ u : V, r u * (t - d u) = t - ∑ u : V, r u * d u := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hr1, one_mul]
          have hmul : lam * (∑ u : V, r u * ∑ v ∈ outN D u, w v) = ∑ u : V, r u * d u := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => by dsimp [d]; ring
          linarith
        linarith
      have hsqrt_le : Real.sqrt (S * (1 - R)) ≤ t := by
        have h1 : S * (1 - R) ≤ t ^ 2 := by
          have : 0 ≤ R := hR_pos.le
          nlinarith
        calc Real.sqrt (S * (1 - R)) ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt h1
          _ = t := Real.sqrt_sq ht
      have hcs : (∑ u : V, r u * a u) ^ 2 ≤ R * ∑ u : V, (a u) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ r a
      have hsq_ge : (t - Real.sqrt (S * (1 - R))) ^ 2 ≤ R * ∑ u : V, (a u) ^ 2 := by
        have hnn : 0 ≤ t - Real.sqrt (S * (1 - R)) := by linarith
        nlinarith
      -- Exact square identity: (t - √(S(1-R)))² - R(t² - S) = (t√(1-R) - √S)² ≥ 0!
      have hident : (t - Real.sqrt (S * (1 - R))) ^ 2 - R * (t ^ 2 - S) =
          (t * Real.sqrt (1 - R) - Real.sqrt S) ^ 2 := by
        rw [Real.sqrt_mul hS.le (1 - R)]
        have hsqS : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt hS.le
        have hsq1R : (Real.sqrt (1 - R)) ^ 2 = 1 - R := Real.sq_sqrt h1R
        nlinarith
      have hRt : R * (t ^ 2 - S) ≤ R * ∑ u : V, (a u) ^ 2 := by
        have hsq0 : 0 ≤ (t * Real.sqrt (1 - R) - Real.sqrt S) ^ 2 := sq_nonneg _
        linarith
      have : t ^ 2 - S ≤ ∑ u : V, (a u) ^ 2 := le_of_mul_le_mul_left hRt hR_pos
      linarith

/-- **Exact Lorentz Sum-of-Squares Collapse:**
    For any `w, z : V → ℝ` with `∑ w_u² ≤ 1`:
    `(1 - ∑ w²) ((∑ z)² - ∑ z²) ≤ (∑ (1 - w_u) z_u)²`. -/
theorem lorentz_sos_collapse {V : Type*} [Fintype V] (w z : V → ℝ)
    (hw2 : ∑ u : V, (w u) ^ 2 ≤ 1) :
    (1 - ∑ u : V, (w u) ^ 2) * ((∑ u : V, z u) ^ 2 - ∑ u : V, (z u) ^ 2) ≤
      (∑ u : V, (1 - w u) * z u) ^ 2 := by
  set W2 : ℝ := ∑ u : V, (w u) ^ 2
  set Z1 : ℝ := ∑ u : V, z u
  set Z2 : ℝ := ∑ u : V, (z u) ^ 2
  set WZ : ℝ := ∑ u : V, w u * z u
  have hlin : ∑ u : V, (1 - w u) * z u = Z1 - WZ := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]; rfl
  rw [hlin]
  have hW2_nn : 0 ≤ W2 := Finset.sum_nonneg fun u _ => sq_nonneg _
  by_cases hW0 : W2 = 0
  · have hw0 : ∀ u, w u = 0 := fun u => by
      have hle : (w u) ^ 2 ≤ 0 := hW0 ▸ Finset.single_le_sum (fun x _ => sq_nonneg (w x)) (Finset.mem_univ u)
      nlinarith [sq_nonneg (w u)]
    have hWZ0 : WZ = 0 := Finset.sum_eq_zero fun u _ => by simp [hw0 u]
    have hZ2_nn : 0 ≤ Z2 := Finset.sum_nonneg fun u _ => sq_nonneg _
    rw [hW0, hWZ0]; nlinarith
  · have hW_pos : 0 < W2 := lt_of_le_of_ne hW2_nn (Ne.symm hW0)
    have hcs : WZ ^ 2 ≤ W2 * Z2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w z
    have hident : W2 * ((Z1 - WZ) ^ 2 - (1 - W2) * (Z1 ^ 2 - Z2)) =
        (W2 * Z1 - WZ) ^ 2 + (1 - W2) * (W2 * Z2 - WZ ^ 2) := by ring
    have hrhs_nn : 0 ≤ (W2 * Z1 - WZ) ^ 2 + (1 - W2) * (W2 * Z2 - WZ ^ 2) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
    nlinarith

/-- **5-Line Algebraic Core of the Unconditional All-`q` Lower Bound on `PurePSDCriticalObstruction q m`:**
    Given `q₀ ∈ (0, q)`, `m ≥ 3`, `¬ adj v v`, `w`, `r`, `t`, `q₀ A w + r = t 1`,
    `q₀ Aᵀ r + w = 1`, `∑ r² + 1 = ∑ w² + t²`, and `Φ_q(D - v, w|_{S_v}, s) ≥ 0` for all `s`:
    `(1/q₀² - 1/q²) S_v' + (r_v/q₀ - w_v/2)² + (w_v d⁻(v) - r_v/q₀ - (m-2)/2 w_v)²/(m-2) ≤ (m-1)/4 w_v²`. -/
theorem oneVertexDeletion_exact_identity {m : ℕ} (hm : 3 ≤ m)
    (q q₀ t : ℝ) (hq : 0 < q) (hq₀ : 0 < q₀)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (w r : Fin m → ℝ)
    (hr_def : ∀ u : Fin m, r u = t - q₀ * ∑ z ∈ outN adj u, w z)
    (hKKT : ∀ v : Fin m, q₀ * (∑ u : Fin m, (if adj u v then (1 : ℝ) else 0) * r u) + w v = 1)
    (hr_sum : ∑ u : Fin m, r u = t)
    (hnorm : (∑ u : Fin m, (r u) ^ 2) + 1 = (∑ u : Fin m, (w u) ^ 2) + t ^ 2)
    (hw1 : ∑ u : Fin m, w u = 1)
    (v : Fin m) (hirrefl : ¬ adj v v)
    (hdel_min : ∀ s : ℝ, 0 ≤
      (∑ u ∈ Finset.univ.erase v, (s - q * ∑ z ∈ outN adj u ∩ Finset.univ.erase v, w z) ^ 2) -
      s ^ 2 + (∑ u ∈ Finset.univ.erase v, w u) ^ 2 - ∑ u ∈ Finset.univ.erase v, (w u) ^ 2) :
    let Sv' : ℝ := (∑ u ∈ Finset.univ.erase v, w u) ^ 2 - ∑ u ∈ Finset.univ.erase v, (w u) ^ 2
    let din : ℝ := ((Finset.univ.filter (fun u => adj u v)).card : ℝ)
    (1 / q₀ ^ 2 - 1 / q ^ 2) * Sv' + (r v / q₀ - w v / 2) ^ 2 +
      (w v * din - r v / q₀ - ((m : ℝ) - 2) / 2 * w v) ^ 2 / ((m : ℝ) - 2) ≤
      ((m : ℝ) - 1) / 4 * (w v) ^ 2 := by
  dsimp only
  set E : Finset (Fin m) := Finset.univ.erase v
  set Sv' : ℝ := (∑ u ∈ E, w u) ^ 2 - ∑ u ∈ E, (w u) ^ 2
  set din : ℝ := ((Finset.univ.filter (fun u => adj u v)).card : ℝ)
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hE_card : (E.card : ℝ) = (m : ℝ) - 1 := by
    have h1 : E.card = m - 1 := by simp [E, Finset.card_erase_of_mem (Finset.mem_univ v)]
    rw [h1]
    have hm1 : 1 ≤ m := by omega
    simpa using (Nat.cast_sub (R := ℝ) hm1)
  set δ : ℝ := -(q * (w v * din - r v / q₀)) / ((m : ℝ) - 2)
  set s : ℝ := (q / q₀) * t + δ
  have h0 := hdel_min s
  have hirrefl_term : ∀ u ∈ E,
      s - q * ∑ z ∈ outN adj u ∩ E, w z =
        ((q / q₀) * r u + q * (if adj u v then (1 : ℝ) else 0) * w v) + δ := by
    intro u _
    have hsplit : ∑ z ∈ outN adj u, w z =
        (∑ z ∈ outN adj u ∩ E, w z) + (if adj u v then (1 : ℝ) else 0) * w v := by
      by_cases huv : adj u v
      · have hmem : v ∈ outN adj u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
        have heq : outN adj u ∩ E = (outN adj u).erase v := by
          ext z; simp [E, Finset.mem_inter, Finset.mem_erase, and_comm]
        rw [heq, ite_eq_left_iff.mpr (fun h => absurd huv h), one_mul, Finset.sum_erase_add _ _ hmem]
      · have hnot : v ∉ outN adj u := by simp [outN, huv]
        have heq : outN adj u ∩ E = outN adj u := by
          ext z; simp only [E, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨And.left, fun hz => ⟨hz, fun h => hnot (h ▸ hz)⟩⟩
        rw [heq, ite_eq_right_iff.mpr (fun h => absurd h huv), zero_mul, add_zero]
    have hru := hr_def u
    rw [hsplit] at hru
    dsimp only [s]
    have hq₀ne : q₀ ≠ 0 := hq₀.ne'
    field_simp [hq₀ne] at hru ⊢
    nlinarith
  have hsum_r : ∑ u ∈ E, r u = t - r v := by
    have := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin m))) r (Finset.mem_univ v)
    linarith [hr_sum]
  have hsum_r2 : ∑ u ∈ E, (r u) ^ 2 = t ^ 2 - (1 - ∑ u : Fin m, (w u) ^ 2) - (r v) ^ 2 := by
    have := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin m))) (fun u => (r u) ^ 2) (Finset.mem_univ v)
    linarith [hnorm]
  have hsum_a : ∑ u ∈ E, (if adj u v then (1 : ℝ) else 0) = din := by
    have h1 := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin m)))
      (fun u => if adj u v then (1 : ℝ) else 0) (Finset.mem_univ v)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hirrefl), add_zero] at h1
    rw [h1, Finset.sum_boole]
  have hsum_a2 : ∑ u ∈ E, (if adj u v then (1 : ℝ) else 0) ^ 2 = din := by
    rw [← hsum_a]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> norm_num
  have hsum_ar : ∑ u ∈ E, (if adj u v then (1 : ℝ) else 0) * r u = (1 - w v) / q₀ := by
    have h1 := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin m)))
      (fun u => (if adj u v then (1 : ℝ) else 0) * r u) (Finset.mem_univ v)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hirrefl), zero_mul, add_zero] at h1
    have hk := hKKT v
    rw [← h1] at hk
    have hq₀ne : q₀ ≠ 0 := hq₀.ne'
    field_simp [hq₀ne]; linarith
  have hSv'_eq : Sv' = (1 - ∑ u : Fin m, (w u) ^ 2) - 2 * w v * (1 - w v) := by
    have h1 : ∑ u ∈ E, w u = 1 - w v := by
      have := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin m))) w (Finset.mem_univ v)
      linarith [hw1]
    have h2 : ∑ u ∈ E, (w u) ^ 2 = (∑ u : Fin m, (w u) ^ 2) - (w v) ^ 2 := by
      have := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin m))) (fun u => (w u) ^ 2) (Finset.mem_univ v)
      linarith
    dsimp only [Sv']
    rw [h1, h2]; ring
  -- Expand ∑_{u ∈ E} (s - q * ...)^2 directly!
  have hexpand : ∑ u ∈ E, (s - q * ∑ z ∈ outN adj u ∩ E, w z) ^ 2 =
      (q / q₀) ^ 2 * (∑ u ∈ E, (r u) ^ 2) +
      2 * (q ^ 2 / q₀) * w v * (∑ u ∈ E, (if adj u v then (1 : ℝ) else 0) * r u) +
      q ^ 2 * (w v) ^ 2 * (∑ u ∈ E, (if adj u v then (1 : ℝ) else 0) ^ 2) +
      2 * δ * ((q / q₀) * (∑ u ∈ E, r u) + q * w v * (∑ u ∈ E, if adj u v then (1 : ℝ) else 0)) +
      (E.card : ℝ) * δ ^ 2 := by
    calc
      ∑ u ∈ E, (s - q * ∑ z ∈ outN adj u ∩ E, w z) ^ 2
        = ∑ u ∈ E, (((q / q₀) * r u + q * (if adj u v then (1 : ℝ) else 0) * w v) + δ) ^ 2 :=
          Finset.sum_congr rfl fun u hu => by rw [hirrefl_term u hu]
      _ = ∑ u ∈ E, ((q / q₀) ^ 2 * (r u) ^ 2 +
            2 * (q ^ 2 / q₀) * w v * ((if adj u v then (1 : ℝ) else 0) * r u) +
            q ^ 2 * (w v) ^ 2 * (if adj u v then (1 : ℝ) else 0) ^ 2 +
            (2 * δ * (q / q₀) * r u + 2 * δ * q * w v * (if adj u v then (1 : ℝ) else 0)) +
            δ ^ 2) := by
          refine Finset.sum_congr rfl fun u _ => by ring
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
  rw [hexpand, hsum_r, hsum_r2, hsum_a, hsum_a2, hsum_ar, hE_card] at h0
  -- Substitute s = (q/q₀)t + δ, Sv', δ and clear denominators!
  have hS_eq : 1 - ∑ u : Fin m, (w u) ^ 2 = Sv' + 2 * w v * (1 - w v) := by linarith [hSv'_eq]
  have h0' : 0 ≤ (q / q₀) ^ 2 * (t ^ 2 - (1 - ∑ u : Fin m, (w u) ^ 2) - (r v) ^ 2) +
      2 * (q ^ 2 / q₀) * w v * ((1 - w v) / q₀) +
      q ^ 2 * (w v) ^ 2 * din +
      2 * δ * ((q / q₀) * (t - r v) + q * w v * din) +
      ((m : ℝ) - 1) * δ ^ 2 - s ^ 2 + Sv' := by
    dsimp only [Sv']; linarith
  rw [hS_eq] at h0'
  have hqne : q ≠ 0 := hq.ne'
  have hq₀ne : q₀ ≠ 0 := hq₀.ne'
  have hm2ne : (m : ℝ) - 2 ≠ 0 := hm2_pos.ne'
  -- Exact polynomial identity: dividing h0 by q^2 yields our desired inequality!
  have hkey : (0 : ℝ) ≤ q ^ 2 * (((m : ℝ) - 1) / 4 * (w v) ^ 2 -
      ((1 / q₀ ^ 2 - 1 / q ^ 2) * Sv' + (r v / q₀ - w v / 2) ^ 2 +
        (w v * din - r v / q₀ - ((m : ℝ) - 2) / 2 * w v) ^ 2 / ((m : ℝ) - 2))) := by
    have heq : q ^ 2 * (((m : ℝ) - 1) / 4 * (w v) ^ 2 -
        ((1 / q₀ ^ 2 - 1 / q ^ 2) * Sv' + (r v / q₀ - w v / 2) ^ 2 +
          (w v * din - r v / q₀ - ((m : ℝ) - 2) / 2 * w v) ^ 2 / ((m : ℝ) - 2))) =
      (q / q₀) ^ 2 * (t ^ 2 - (Sv' + 2 * w v * (1 - w v)) - (r v) ^ 2) +
      2 * (q ^ 2 / q₀) * w v * ((1 - w v) / q₀) +
      q ^ 2 * (w v) ^ 2 * din +
      2 * δ * ((q / q₀) * (t - r v) + q * w v * din) +
      ((m : ℝ) - 1) * δ ^ 2 - s ^ 2 + Sv' := by
      dsimp only [s, δ]
      field_simp [hqne, hq₀ne, hm2ne]
      ring
    linarith
  have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq
  have hnonneg : 0 ≤ ((m : ℝ) - 1) / 4 * (w v) ^ 2 -
      ((1 / q₀ ^ 2 - 1 / q ^ 2) * Sv' + (r v / q₀ - w v / 2) ^ 2 +
        (w v * din - r v / q₀ - ((m : ℝ) - 2) / 2 * w v) ^ 2 / ((m : ℝ) - 2)) :=
    nonneg_of_mul_nonneg_right hkey hq2_pos
  linarith

/-- **5-Line Unconditional All-`q` Spectral-Threshold Lower Bound:**
    Under the hypotheses of `oneVertexDeletion_exact_identity` at the minimum-weight vertex `v₀`,
    `1/q₀² - 1/q² ≤ 1 / (4(m - 2))` unconditionally for ALL `q > 0` and ALL `m ≥ 3`! -/
theorem inv_q0_sq_sub_inv_q_sq_le {m : ℕ} (hm : 3 ≤ m)
    (q q₀ t : ℝ) (hq : 0 < q) (hq₀ : 0 < q₀) (hq₀q : q₀ ≤ q)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj] (hirrefl : ∀ v, ¬ adj v v)
    (w r : Fin m → ℝ) (hw_pos : ∀ u : Fin m, 0 < w u)
    (hr_def : ∀ u : Fin m, r u = t - q₀ * ∑ z ∈ outN adj u, w z)
    (hKKT : ∀ v : Fin m, q₀ * (∑ u : Fin m, (if adj u v then (1 : ℝ) else 0) * r u) + w v = 1)
    (hr_sum : ∑ u : Fin m, r u = t)
    (hnorm : (∑ u : Fin m, (r u) ^ 2) + 1 = (∑ u : Fin m, (w u) ^ 2) + t ^ 2)
    (hw1 : ∑ u : Fin m, w u = 1)
    (hdel_min : ∀ v : Fin m, ∀ s : ℝ, 0 ≤
      (∑ u ∈ Finset.univ.erase v, (s - q * ∑ z ∈ outN adj u ∩ Finset.univ.erase v, w z) ^ 2) -
      s ^ 2 + (∑ u ∈ Finset.univ.erase v, w u) ^ 2 - ∑ u ∈ Finset.univ.erase v, (w u) ^ 2) :
    1 / q₀ ^ 2 - 1 / q ^ 2 ≤ 1 / (4 * ((m : ℝ) - 2)) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v₀, _, hv₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m)) w Finset.univ_nonempty
  set E : Finset (Fin m) := Finset.univ.erase v₀
  set Sv' : ℝ := (∑ u ∈ E, w u) ^ 2 - ∑ u ∈ E, (w u) ^ 2
  have h1 := oneVertexDeletion_exact_identity hm q q₀ t hq hq₀ adj w r hr_def hKKT hr_sum hnorm
    hw1 v₀ (hirrefl v₀) (hdel_min v₀)
  dsimp only at h1
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hdrop : (1 / q₀ ^ 2 - 1 / q ^ 2) * Sv' ≤ ((m : ℝ) - 1) / 4 * (w v₀) ^ 2 := by
    have hs1 : 0 ≤ (r v₀ / q₀ - w v₀ / 2) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (w v₀ * ((Finset.univ.filter (fun u => adj u v₀)).card : ℝ) -
        r v₀ / q₀ - ((m : ℝ) - 2) / 2 * w v₀) ^ 2 / ((m : ℝ) - 2) :=
      div_nonneg (sq_nonneg _) hm2_pos.le
    linarith
  -- Key 3-line bound: Sv' = ∑_{u ∈ E} ∑_{z ∈ E \ {u}} w u * w z ≥ (m-1)(m-2) * (w v₀)^2!
  have hSv'_lb : ((m : ℝ) - 1) * ((m : ℝ) - 2) * (w v₀) ^ 2 ≤ Sv' := by
    have hsum_prod : Sv' = ∑ u ∈ E, ∑ z ∈ E.erase u, w u * w z := by
      have hsq : (∑ u ∈ E, w u) ^ 2 = ∑ u ∈ E, ∑ z ∈ E, w u * w z := by
        rw [sq, Finset.sum_mul_sum]
      have hsplit : ∀ u ∈ E, ∑ z ∈ E, w u * w z = w u * w u + ∑ z ∈ E.erase u, w u * w z :=
        fun u hu => (Finset.add_sum_erase E (fun z => w u * w z) hu).symm
      have hsum2 : ∑ u ∈ E, ∑ z ∈ E, w u * w z =
          (∑ u ∈ E, (w u) ^ 2) + ∑ u ∈ E, ∑ z ∈ E.erase u, w u * w z := by
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun u _ => by ring
      dsimp only [Sv']; linarith
    rw [hsum_prod]
    have hE_card : E.card = m - 1 := by simp [E, Finset.card_erase_of_mem (Finset.mem_univ v₀)]
    have hge : ∑ u ∈ E, ∑ _z ∈ E.erase u, (w v₀) ^ 2 ≤ ∑ u ∈ E, ∑ z ∈ E.erase u, w u * w z := by
      refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun z hz => ?_
      have h1 : w v₀ ≤ w u := hv₀_min u (Finset.mem_univ u)
      have h2 : w v₀ ≤ w z := hv₀_min z (Finset.mem_univ z)
      have hpos : 0 ≤ w v₀ := (hw_pos v₀).le
      nlinarith
    have hconst : ∑ u ∈ E, ∑ _z ∈ E.erase u, (w v₀) ^ 2 = ((m : ℝ) - 1) * ((m : ℝ) - 2) * (w v₀) ^ 2 := by
      have hinner : ∀ u ∈ E, ∑ _z ∈ E.erase u, (w v₀) ^ 2 = ((m : ℝ) - 2) * (w v₀) ^ 2 := by
        intro u hu
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hu, hE_card]
        have hm2 : 2 ≤ m := by omega
        have : ((m - 1 - 1 : ℕ) : ℝ) = (m : ℝ) - 2 := by
          have : m - 1 - 1 = m - 2 := by omega
          rw [this]; simpa using (Nat.cast_sub (R := ℝ) hm2)
        rw [this]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hE_card]
      have hm1 : 1 ≤ m := by omega
      have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using (Nat.cast_sub (R := ℝ) hm1)
      rw [this]; ring
    linarith
  have hdiff_nn : 0 ≤ 1 / q₀ ^ 2 - 1 / q ^ 2 := by
    have h1 : q₀ ^ 2 ≤ q ^ 2 := by nlinarith
    have h2 : 1 / q ^ 2 ≤ 1 / q₀ ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hq₀) h1
    linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hw2_pos : (0 : ℝ) < (w v₀) ^ 2 := sq_pos_of_pos (hw_pos v₀)
  have hmul : (1 / q₀ ^ 2 - 1 / q ^ 2) * (((m : ℝ) - 1) * ((m : ℝ) - 2) * (w v₀) ^ 2) ≤
      ((m : ℝ) - 1) / 4 * (w v₀) ^ 2 :=
    (mul_le_mul_of_nonneg_left hSv'_lb hdiff_nn).trans hdrop
  have hdiv : (1 / q₀ ^ 2 - 1 / q ^ 2) * (4 * ((m : ℝ) - 2)) ≤ 1 := by
    nlinarith [mul_pos hm1_pos hw2_pos]
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 4 * ((m : ℝ) - 2))]
  exact hdiv

end GoldenDual

private lemma PurePSDCriticalCore.hdel_min_of_IH {q m : ℕ}
    (P : PurePSDCriticalCore q m) (v : Fin m) (s : ℝ) :
    let _ := P.decAdj
    0 ≤ (∑ u ∈ Finset.univ.erase v,
          (s - (q : ℝ) * ∑ z ∈ outN P.adj u ∩ Finset.univ.erase v, P.w z) ^ 2) -
        s ^ 2 + (∑ u ∈ Finset.univ.erase v, P.w u) ^ 2 -
        ∑ u ∈ Finset.univ.erase v, (P.w u) ^ 2 := by
  let _ := P.decAdj
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  let Vsub := {u : Fin m // u ≠ v}
  have hcard_sub : Fintype.card Vsub = m - 1 := by simp [Vsub]
  let adjSub : Vsub → Vsub → Prop := fun a b => P.adj a.1 b.1
  let _ : DecidableRel adjSub := fun a b => P.decAdj a.1 b.1
  set W : ℝ := ∑ u ∈ Finset.univ.erase v, P.w u
  have hW_pos : 0 < W := by
    have hcardE : (Finset.univ.erase v : Finset (Fin m)).card = m - 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ v)]
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase v : Finset (Fin m)).card)
    exact lt_of_lt_of_le (P.hw_pos u₀)
      (Finset.single_le_sum (fun u _ => (P.hw_pos u).le) hu₀)
  let xsub : Vsub → ℝ := fun a => P.w a.1 / W
  have hsum_bij : ∀ f : Fin m → ℝ, ∑ a : Vsub, f a.1 = ∑ u ∈ Finset.univ.erase v, f u := fun f =>
    Finset.sum_bij (fun a _ => a.1)
      (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun u hu => ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hxsub_nn : ∀ a : Vsub, 0 ≤ xsub a := fun a => div_nonneg (P.hw_pos a.1).le hW_pos.le
  have hxsub_sum : ∑ a : Vsub, xsub a = 1 := by
    dsimp only [xsub]
    rw [← Finset.sum_div, hsum_bij P.w, div_self hW_pos.ne']
  have hnn_sub : 0 ≤ mSubMatForm (adjMat adjSub) q xsub :=
    mSubFracCopos_transport (P.hIH_frac (m - 1) (by omega) (by omega)) hcard_sub
      adjSub (isQFree_subtype P.hfree _) (adjMat adjSub)
      (fun a b => ⟨by unfold adjMat; split_ifs <;> norm_num, le_rfl⟩)
      xsub hxsub_nn hxsub_sum
  have hle_shift : mSubMatFormR (adjMat adjSub) (q : ℝ) xsub ≤
      normUsqShiftMat (q : ℝ) (adjMat adjSub) xsub (s / W) :=
    mSubMatFormR_le_normUsqShiftMat (by omega) (q : ℝ) (adjMat adjSub) xsub (s / W)
  have hshift_nn : 0 ≤ normUsqShiftR (q : ℝ) adjSub xsub (s / W) := by
    rw [normUsqShiftR_eq_normUsqShiftMat]
    rw [← mSubMatFormR_eq_mSubMatForm] at hnn_sub
    linarith
  have hscale_nn : 0 ≤ W ^ 2 * normUsqShiftR (q : ℝ) adjSub xsub (s / W) :=
    mul_nonneg (sq_nonneg W) hshift_nn
  have hWne : W ≠ 0 := hW_pos.ne'
  have hout_eq : ∀ a : Vsub, ∑ b ∈ outN adjSub a, P.w b.1 =
      ∑ z ∈ outN P.adj a.1 ∩ Finset.univ.erase v, P.w z := fun a =>
    Finset.sum_bij (fun b _ => b.1)
      (fun b hb => by
        have hab : P.adj a.1 b.1 := (mem_outN (adj := adjSub)).mp hb
        exact Finset.mem_inter.mpr ⟨mem_outN.mpr hab,
          Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun z hz => by
        obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
        have haz : P.adj a.1 z := mem_outN.mp hz1
        exact ⟨⟨z, (Finset.mem_erase.mp hz2).1⟩, (mem_outN (adj := adjSub)).mpr haz, rfl⟩)
      (fun _ _ => rfl)
  have heq : W ^ 2 * normUsqShiftR (q : ℝ) adjSub xsub (s / W) =
      (∑ u ∈ Finset.univ.erase v,
        (s - (q : ℝ) * ∑ z ∈ outN P.adj u ∩ Finset.univ.erase v, P.w z) ^ 2) -
      s ^ 2 + (∑ u ∈ Finset.univ.erase v, P.w u) ^ 2 -
      ∑ u ∈ Finset.univ.erase v, (P.w u) ^ 2 := by
    unfold normUsqShiftR
    have h1 : W ^ 2 * ∑ a : Vsub, (s / W - (q : ℝ) * ∑ b ∈ outN adjSub a, xsub b) ^ 2 =
        ∑ a : Vsub, (s - (q : ℝ) * ∑ z ∈ outN P.adj a.1 ∩ Finset.univ.erase v, P.w z) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hdiv : ∑ b ∈ outN adjSub a, xsub b = (∑ b ∈ outN adjSub a, P.w b.1) / W := by
        dsimp only [xsub]; rw [← Finset.sum_div]
      rw [hdiv, hout_eq a]
      field_simp [hWne]
    have h2 : W ^ 2 * ∑ a : Vsub, (xsub a) ^ 2 = ∑ a : Vsub, (P.w a.1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [xsub]; field_simp [hWne]
    rw [hxsub_sum, one_pow, mul_sub, mul_add, mul_sub, h1, h2,
      hsum_bij (fun u => (s - (q : ℝ) * ∑ z ∈ outN P.adj u ∩ Finset.univ.erase v, P.w z) ^ 2),
      hsum_bij (fun u => (P.w u) ^ 2)]
    have hW_sq : W ^ 2 * (s / W) ^ 2 = s ^ 2 := by field_simp [hWne]
    rw [hW_sq]
    dsimp only [W]; ring
  linarith

/-- **Unconditional All-`q` 1-Vertex Deletion Exact Identity on Every `PurePSDCriticalCore q m`:** -/
theorem PurePSDCriticalCore.oneVertexDeletion_exact_identity {q m : ℕ}
    (P : PurePSDCriticalCore q m) (v : Fin m) :
    let _ := P.decAdj
    let Sv' : ℝ := (∑ u ∈ Finset.univ.erase v, P.w u) ^ 2 - ∑ u ∈ Finset.univ.erase v, (P.w u) ^ 2
    let din : ℝ := ((inN P.adj v).card : ℝ)
    (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * Sv' + (P.r v / P.q₀ - P.w v / 2) ^ 2 +
      (P.w v * din - P.r v / P.q₀ - ((m : ℝ) - 2) / 2 * P.w v) ^ 2 / ((m : ℝ) - 2) ≤
      ((m : ℝ) - 1) / 4 * (P.w v) ^ 2 := by
  let _ := P.decAdj
  have hm3 : 3 ≤ m := by have := P.hq; have := P.hm; omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < q)
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have hr_def' : ∀ u : Fin m, P.r u = P.t - P.q₀ * ∑ z ∈ outN P.adj u, P.w z := fun u => by
    have := P.hr_def u; rw [matVec_adjMat_eq_outN] at this; exact this
  have hKKT' : ∀ u : Fin m, P.q₀ * (∑ x : Fin m, (if P.adj x u then (1 : ℝ) else 0) * P.r x) + P.w u = 1 :=
    fun u => by simpa [adjMat] using P.hKKT u
  have hnorm : (∑ u : Fin m, (P.r u) ^ 2) + 1 = (∑ u : Fin m, (P.w u) ^ 2) + P.t ^ 2 := by
    have hz := P.hzero
    unfold normUsqShiftR at hz
    have hsum_eq : ∑ u : Fin m, (P.t - P.q₀ * ∑ z ∈ outN P.adj u, P.w z) ^ 2 =
        ∑ u : Fin m, (P.r u) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [hr_def' u]
    rw [hsum_eq, P.hw_sum, one_pow] at hz
    linarith
  have hirrefl : ¬ P.adj v v := isQFree_irrefl (by have := P.hq; omega) P.hfree v
  exact GoldenDual.oneVertexDeletion_exact_identity hm3 (q : ℝ) P.q₀ P.t hq_pos hq₀_pos
    P.adj P.w P.r hr_def' hKKT' P.hr_sum hnorm P.hw_sum v hirrefl (P.hdel_min_of_IH v)

/-- **Unconditional All-`q` 1-Vertex Deletion Exact Identity on Every `PurePSDCriticalObstruction q m`:** -/
theorem PurePSDCriticalObstruction.oneVertexDeletion_exact_identity {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (v : Fin m) :
    let _ := P.decAdj
    let Sv' : ℝ := (∑ u ∈ Finset.univ.erase v, P.w u) ^ 2 - ∑ u ∈ Finset.univ.erase v, (P.w u) ^ 2
    let din : ℝ := ((inN P.adj v).card : ℝ)
    (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * Sv' + (P.r v / P.q₀ - P.w v / 2) ^ 2 +
      (P.w v * din - P.r v / P.q₀ - ((m : ℝ) - 2) / 2 * P.w v) ^ 2 / ((m : ℝ) - 2) ≤
      ((m : ℝ) - 1) / 4 * (P.w v) ^ 2 :=
  P.toPurePSDCriticalCore.oneVertexDeletion_exact_identity v

/-- **5-Line Unconditional All-`q` Spectral-Threshold Lower Bound on Every `PurePSDCriticalObstruction q m`:**
    `1/q₀² - 1/q² ≤ 1 / (4(m - 2))` for ALL `q ≥ 3` and ALL `m > q`. -/
theorem PurePSDCriticalObstruction.inv_q0_sq_sub_inv_q_sq_le {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) :
    1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2 ≤ 1 / (4 * ((m : ℝ) - 2)) := by
  let _ := P.decAdj
  have hm3 : 3 ≤ m := by have := P.hq; have := P.hm; omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < q)
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have hr_def' : ∀ u : Fin m, P.r u = P.t - P.q₀ * ∑ z ∈ outN P.adj u, P.w z := fun u => by
    have := P.hr_def u; rw [matVec_adjMat_eq_outN] at this; exact this
  have hKKT' : ∀ u : Fin m, P.q₀ * (∑ x : Fin m, (if P.adj x u then (1 : ℝ) else 0) * P.r x) + P.w u = 1 :=
    fun u => by simpa [adjMat] using P.hKKT u
  have hnorm : (∑ u : Fin m, (P.r u) ^ 2) + 1 = (∑ u : Fin m, (P.w u) ^ 2) + P.t ^ 2 := by
    have hz := P.hzero
    unfold normUsqShiftR at hz
    have hsum_eq : ∑ u : Fin m, (P.t - P.q₀ * ∑ z ∈ outN P.adj u, P.w z) ^ 2 =
        ∑ u : Fin m, (P.r u) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [hr_def' u]
    rw [hsum_eq, P.hw_sum, one_pow] at hz
    linarith
  have hirrefl : ∀ v : Fin m, ¬ P.adj v v := isQFree_irrefl (by have := P.hq; omega) P.hfree
  exact GoldenDual.inv_q0_sq_sub_inv_q_sq_le hm3 (q : ℝ) P.q₀ P.t hq_pos hq₀_pos P.hq₀_lt.le
    P.adj hirrefl P.w P.r P.hw_pos hr_def' hKKT' P.hr_sum hnorm P.hw_sum P.hdel_min_of_IH

namespace UniformDeletion

/-- **Uniform-Weight 1-Vertex Deletion Reduction of `CH(3)`:**
    On any `r`-out-regular digraph of order `n = 3r`, deleting ANY vertex `v` with `d⁻(v) ≤ r - 1`
    already forces `Φ_3(D - v, 1, 3r) = 9 (d⁻(v) - r) + 2 ≤ -7 < 0`! -/
theorem phi3_delete_low_indegree_neg {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] {r : ℕ}
    (ho : ∀ u : V, (outN D u).card = r) (hn : Fintype.card V = 3 * r)
    (v : V) (hirrefl : ¬ D v v) (hv : (Finset.univ.filter (fun u => D u v)).card + 1 ≤ r) :
    let E := Finset.univ.erase v
    (∑ u ∈ E, ((3 * (r : ℝ)) - 3 * ((outN D u ∩ E).card : ℝ)) ^ 2) - (3 * (r : ℝ)) ^ 2 +
      (E.card : ℝ) ^ 2 - (E.card : ℝ) ≤ -7 := by
  dsimp only
  set E := Finset.univ.erase v
  set d : ℕ := (Finset.univ.filter (fun u => D u v)).card
  have hr1 : 1 ≤ r := by omega
  have hE_card : (E.card : ℝ) = 3 * (r : ℝ) - 1 := by
    have h1 : E.card = 3 * r - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hn]
    rw [h1]
    have h3r : 1 ≤ 3 * r := by omega
    have h2 : ((3 * r - 1 : ℕ) : ℝ) = ((3 * r : ℕ) : ℝ) - 1 := by simpa using (Nat.cast_sub (R := ℝ) h3r)
    rw [h2]; push_cast; ring
  have hterm : ∀ u ∈ E,
      ((3 * (r : ℝ)) - 3 * ((outN D u ∩ E).card : ℝ)) ^ 2 = if D u v then (9 : ℝ) else 0 := by
    intro u _
    by_cases huv : D u v
    · have hmem : v ∈ outN D u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
      have heq : outN D u ∩ E = (outN D u).erase v := by
        ext z; simp [E, Finset.mem_inter, Finset.mem_erase, and_comm]
      have hcard : (outN D u ∩ E).card = r - 1 := by
        rw [heq, Finset.card_erase_of_mem hmem, ho u]
      rw [hcard, ite_eq_left_iff.mpr (fun h => absurd huv h)]
      have : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simpa using (Nat.cast_sub (R := ℝ) hr1)
      rw [this]; ring
    · have hnot : v ∉ outN D u := by simp [outN, huv]
      have heq : outN D u ∩ E = outN D u := by
        ext z; simp only [E, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨And.left, fun hz => ⟨hz, fun h => hnot (h ▸ hz)⟩⟩
      rw [heq, ho u, ite_eq_right_iff.mpr (fun h => absurd h huv)]
      ring
  have hsum : ∑ u ∈ E, ((3 * (r : ℝ)) - 3 * ((outN D u ∩ E).card : ℝ)) ^ 2 = 9 * (d : ℝ) := by
    rw [Finset.sum_congr rfl hterm]
    have h1 := Finset.sum_erase_add (s := (Finset.univ : Finset V))
      (fun u => if D u v then (9 : ℝ) else 0) (Finset.mem_univ v)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hirrefl), add_zero] at h1
    rw [h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    dsimp only [d]; ring
  rw [hsum, hE_card]
  have hd_le : (d : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hv
  linarith

/-- **Uniform-Weight 1-Vertex Deletion Reduction of `CH(3)`:**
    Every `r`-out-regular `3`-free digraph of order `n = 3r` (`r ≥ 1`) contains a vertex `v`
    whose deletion already gives `Φ₃(D - v, 1, 3r) ≤ -7 < 0`. -/
theorem exists_delete_phi3_neg_of_outReg_3r {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3) {r : ℕ} (hr : 1 ≤ r)
    (ho : ∀ u : V, (outN D u).card = r) (hn : Fintype.card V = 3 * r) :
    ∃ v : V, normUsqShift 3 (fun a b : {u : V // u ≠ v} => D a.1 b.1) (fun _ => 1) (3 * r) ≤ -7 := by
  have hlow : ∃ v : V, (inN D v).card + 1 ≤ r := by
    classical
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hor : OAI.SeymourSecondNeighborhood.IsOriented D :=
      ⟨isQFree_irrefl (by decide) hf, isQFree_asym (by decide) hf⟩
    obtain ⟨v, hv⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex D hor
    have h1 : (OAI.SeymourSecondNeighborhood.firstNeighbors D v).card = (outN D v).card := by
      congr 1; ext u; simp [OAI.SeymourSecondNeighborhood.mem_firstNeighbors, mem_outN]
    have h2 : (outN D v).card ≤ (OAI.SeymourSecondNeighborhood.secondNeighbors D v).card := h1 ▸ hv
    have h4 := CH3SmallR.card_four_layers_le D hf v
    have ho_v := ho v
    exact ⟨v, by omega⟩
  obtain ⟨v, hdin⟩ := hlow
  have hneg := phi3_delete_low_indegree_neg D ho hn v (isQFree_irrefl (by decide) hf v) hdin
  dsimp only at hneg
  refine ⟨v, ?_⟩
  let Vsub := {u : V // u ≠ v}
  let Dsub : Vsub → Vsub → Prop := fun a b => D a.1 b.1
  have hbij : ∀ f : V → ℝ, ∑ a : Vsub, f a.1 = ∑ u ∈ Finset.univ.erase v, f u := fun f =>
    Finset.sum_bij (fun a _ => a.1)
      (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun u hu => ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hout_card : ∀ a : Vsub, (outN Dsub a).card = (outN D a.1 ∩ Finset.univ.erase v).card := fun a =>
    Finset.card_bij (fun b _ => b.1)
      (fun b hb => by
        have hab : D a.1 b.1 := (mem_outN (adj := Dsub)).mp hb
        exact Finset.mem_inter.mpr ⟨mem_outN.mpr hab,
          Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun z hz => by
        obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
        have haz : D a.1 z := mem_outN.mp hz1
        exact ⟨⟨z, (Finset.mem_erase.mp hz2).1⟩, (mem_outN (adj := Dsub)).mpr haz, rfl⟩)
  have hcardE : (Fintype.card Vsub : ℝ) = ((Finset.univ.erase v : Finset V).card : ℝ) := by
    have : Fintype.card Vsub = (Finset.univ.erase v : Finset V).card := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    exact_mod_cast this
  have heq : normUsqShift 3 Dsub (fun _ => 1) (3 * r) =
      (∑ u ∈ Finset.univ.erase v, ((3 * (r : ℝ)) - 3 * ((outN D u ∩ Finset.univ.erase v).card : ℝ)) ^ 2) -
        (3 * (r : ℝ)) ^ 2 + ((Finset.univ.erase v : Finset V).card : ℝ) ^ 2 -
        ((Finset.univ.erase v : Finset V).card : ℝ) := by
    unfold normUsqShift
    have hsum1 : ∑ a : Vsub, ((3 * (r : ℝ)) - ((3 : ℕ) : ℝ) * ∑ _b ∈ outN Dsub a, (1 : ℝ)) ^ 2 =
        ∑ u ∈ Finset.univ.erase v, ((3 * (r : ℝ)) - 3 * ((outN D u ∩ Finset.univ.erase v).card : ℝ)) ^ 2 := by
      have hterm : ∀ a : Vsub,
          ((3 * (r : ℝ)) - ((3 : ℕ) : ℝ) * ∑ _b ∈ outN Dsub a, (1 : ℝ)) ^ 2 =
            ((3 * (r : ℝ)) - 3 * ((outN D a.1 ∩ Finset.univ.erase v).card : ℝ)) ^ 2 := by
        intro a; simp [hout_card a]
      simp_rw [hterm]
      exact hbij (fun u => ((3 * (r : ℝ)) - 3 * ((outN D u ∩ Finset.univ.erase v).card : ℝ)) ^ 2)
    rw [hsum1]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_pow]
    rw [hcardE]
  linarith

end UniformDeletion

/-! ### Part 25: Track B — Fractional Vertex-Merge, Centered-`B` Strict Asymmetry, and One-Negative-Eigenvalue `SPN` (`M̃_{Φ_2}(T) ∈ SPN`) -/

lemma normUsqShiftR_smul {V : Type*} [Fintype V] (lam : ℝ)
    (D : V → V → Prop) [DecidableRel D] (c : ℝ) (w : V → ℝ) (t : ℝ) :
    normUsqShiftR lam D (fun u => c * w u) (c * t) = c ^ 2 * normUsqShiftR lam D w t := by
  unfold normUsqShiftR
  have h1 : ∑ u : V, (c * t - lam * ∑ v ∈ outN D u, c * w v) ^ 2 =
      c ^ 2 * ∑ u : V, (t - lam * ∑ v ∈ outN D u, w v) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum]; ring
  have h2 : (∑ u : V, c * w u) ^ 2 = c ^ 2 * (∑ u : V, w u) ^ 2 := by
    rw [← Finset.mul_sum, mul_pow]
  have h3 : ∑ u : V, (c * w u) ^ 2 = c ^ 2 * ∑ u : V, (w u) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
  rw [h1, h2, h3]; ring

/-- **Exact Orientation-Reversal Involution on `PurePSDCriticalCore q m`:** -/
def PurePSDCriticalCore.rev {q m : ℕ} (P : PurePSDCriticalCore q m) :
    PurePSDCriticalCore q m :=
  let _ := P.decAdj
  { hq := P.hq
    hm := P.hm
    adj := revAdj P.adj
    decAdj := instDecRevAdj P.adj
    hfree := isQFree_revAdj P.hfree
    hIH_frac := P.hIH_frac
    q₀ := P.q₀
    hq₀_ge := P.hq₀_ge
    hq₀_lt := P.hq₀_lt
    w := fun u => P.r u / P.t
    hw_pos := fun u => div_pos (P.hr_pos u) P.ht_pos
    hw_sum := by rw [← Finset.sum_div, P.hr_sum, div_self P.ht_pos.ne']
    t := 1 / P.t
    ht_pos := one_div_pos.mpr P.ht_pos
    r := fun u => P.w u / P.t
    hr_def := fun u => by
      have hmv : matVec (adjMat (revAdj P.adj)) (fun z => P.r z / P.t) u =
          (∑ z : Fin m, adjMat P.adj z u * P.r z) / P.t := by
        unfold matVec
        have ht : ∀ z : Fin m, adjMat (revAdj P.adj) u z * (P.r z / P.t) =
            (adjMat P.adj z u * P.r z) / P.t := fun z => by
          by_cases h : P.adj z u
          · simp [adjMat, revAdj, h]
          · simp [adjMat, revAdj, h]
        simp_rw [ht, ← Finset.sum_div]
      rw [hmv]
      have hk := P.hKKT u
      have htne : P.t ≠ 0 := P.ht_pos.ne'
      field_simp [htne]; linarith
    hr_pos := fun u => div_pos (P.hw_pos u) P.ht_pos
    hr_sum := by rw [← Finset.sum_div, P.hw_sum]
    hKKT := fun v => by
      have hsum : ∑ u : Fin m, adjMat (revAdj P.adj) u v * (P.w u / P.t) =
          matVec (adjMat P.adj) P.w v / P.t := by
        unfold matVec
        have ht : ∀ u : Fin m, adjMat (revAdj P.adj) u v * (P.w u / P.t) =
            (adjMat P.adj v u * P.w u) / P.t := fun u => by
          by_cases h : P.adj v u
          · simp [adjMat, revAdj, h]
          · simp [adjMat, revAdj, h]
        simp_rw [ht, ← Finset.sum_div]
      rw [hsum]
      have hr := P.hr_def v
      have htne : P.t ≠ 0 := P.ht_pos.ne'
      field_simp [htne]; linarith
    hPSD := P.hPSD_rev
    hPSD_rev := P.hPSD
    hzero := by
      have h := normUsqShiftR_smul P.q₀ (revAdj P.adj) (1 / P.t) P.r 1
      rw [P.hzero_rev, mul_zero] at h
      simpa [div_eq_mul_inv, mul_comm] using h
    hzero_rev := by
      change normUsqShiftR P.q₀ P.adj (fun u => P.w u / P.t) 1 = 0
      have h := normUsqShiftR_smul P.q₀ P.adj (1 / P.t) P.w P.t
      rw [P.hzero, mul_zero] at h
      have ht : 1 / P.t * P.t = 1 := by field_simp [P.ht_pos.ne']
      rw [ht] at h
      simpa [div_eq_mul_inv, mul_comm] using h }

/-- **Exact Orientation-Reversal Involution on `PurePSDCriticalObstruction q m`:**
    Swapping `(D, w, r, t)` with `(Dᵀ, r / t, w / t, 1 / t)` produces a valid
    `PurePSDCriticalObstruction q m`. -/
def PurePSDCriticalObstruction.rev {q m : ℕ} (P : PurePSDCriticalObstruction q m) :
    PurePSDCriticalObstruction q m :=
  { P.toPurePSDCriticalCore.rev with
    hmax := fun u v huv hna hqfree => by
      have hrev := isQFree_revAdj hqfree
      have hmono : IsQFree (fun a b => P.adj a b ∨ (a = v ∧ b = u)) q :=
        isQFree_mono (fun a b hab => by
          rcases hab with h | ⟨rfl, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨rfl, rfl⟩) hrev
      exact P.hmax v u huv.symm hna hmono }

/-- **Theorem B1 (All-`q` Fractional Vertex-Merge & Multi-Target Split on `PurePSDCriticalObstruction q m`):**
    Uses the full fractional matrix box `0 ≤ B ≤ A_{D-v}` of `P.hIH_frac (m - 1)` to transfer
    mass `w_v` onto `V \ {v}` according to any probability split `μ`, keeping every non-in-neighbor
    row of `v` matched identically (`(B w')_u = (A w)_u`). -/
theorem PurePSDCriticalObstruction.fractionalVertexMerge_ineq {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (v : Fin m)
    (μ : Fin m → ℝ) (hμ_nn : ∀ x, 0 ≤ μ x) (hμ_v : μ v = 0) (hμ_sum : ∑ x : Fin m, μ x = 1) :
    let _ := P.decAdj
    let η : Fin m → ℝ := fun u => P.w v * (1 - ∑ z ∈ outN P.adj u, μ z)
    (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * (1 - ∑ u : Fin m, (P.w u) ^ 2) +
      (P.r v) ^ 2 / P.q₀ ^ 2 +
      (2 * P.w v * (∑ u ∈ Finset.univ.erase v, P.w u * μ u) -
        (P.w v) ^ 2 * (1 - ∑ u : Fin m, (μ u) ^ 2)) / (q : ℝ) ^ 2 +
      ((∑ u ∈ inN P.adj v, η u) - P.r v / P.q₀) ^ 2 / ((m : ℝ) - 2) ≤
    (2 / P.q₀) * (∑ u ∈ inN P.adj v, P.r u * η u) + ∑ u ∈ inN P.adj v, (η u) ^ 2 := by
  let _ := P.decAdj
  dsimp only
  have hq3 : 3 ≤ q := P.hq
  have hm4 : 4 ≤ m := by have := P.hm; omega
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have hirrefl : ¬ P.adj v v := isQFree_irrefl (by omega) P.hfree v
  set E : Finset (Fin m) := Finset.univ.erase v
  let Vsub := {u : Fin m // u ≠ v}
  have hcard_sub : Fintype.card Vsub = m - 1 := by simp [Vsub]
  let adjSub : Vsub → Vsub → Prop := fun a b => P.adj a.1 b.1
  let _ : DecidableRel adjSub := fun a b => P.decAdj a.1 b.1
  let w' : Vsub → ℝ := fun a => P.w a.1 + P.w v * μ a.1
  have hw'_pos : ∀ a : Vsub, 0 < w' a := fun a =>
    add_pos_of_pos_of_nonneg (P.hw_pos a.1) (mul_nonneg (P.hw_pos v).le (hμ_nn a.1))
  have hsum_bij : ∀ f : Fin m → ℝ, ∑ a : Vsub, f a.1 = ∑ u ∈ E, f u := fun f =>
    Finset.sum_bij (fun a _ => a.1)
      (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun u hu => ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hμ_E_sum : ∑ u ∈ E, μ u = 1 := by
    have hsp := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ v)
    linarith [hμ_v, hμ_sum]
  have hμ_E_sq : ∑ u ∈ E, (μ u) ^ 2 = ∑ u : Fin m, (μ u) ^ 2 := by
    have hsp := Finset.add_sum_erase Finset.univ (fun u => (μ u) ^ 2) (Finset.mem_univ v)
    have h0 : (μ v) ^ 2 = 0 := by rw [hμ_v]; ring
    linarith
  have hw'_sum : ∑ a : Vsub, w' a = 1 := by
    have h1 : ∑ a : Vsub, w' a = ∑ u ∈ E, (P.w u + P.w v * μ u) := hsum_bij (fun u => P.w u + P.w v * μ u)
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hμ_E_sum]
    have hsp := Finset.add_sum_erase Finset.univ P.w (Finset.mem_univ v)
    linarith [P.hw_sum]
  let B : Vsub → Vsub → ℝ := fun a b =>
    if ¬ P.adj a.1 b.1 then 0 else if P.adj a.1 v then 1 else P.w b.1 / w' b
  have hB_box : ∀ a b : Vsub, 0 ≤ B a b ∧ B a b ≤ adjMat adjSub a b := fun a b => by
    dsimp only [B, adjMat, adjSub]
    by_cases hab : P.adj a.1 b.1
    · simp only [hab, not_true_eq_false, ↓reduceIte]
      split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · refine ⟨div_nonneg (P.hw_pos b.1).le (hw'_pos b).le, (div_le_one (hw'_pos b)).mpr ?_⟩
        dsimp only [w']; linarith [mul_nonneg (P.hw_pos v).le (hμ_nn b.1)]
    · simp [hab]
  set η : Fin m → ℝ := fun u => P.w v * (1 - ∑ z ∈ outN P.adj u, μ z)
  set ηind : Fin m → ℝ := fun u => if P.adj u v then η u else 0
  have hmv_B : ∀ a : Vsub, matVec B w' a = matVec (adjMat P.adj) P.w a.1 - ηind a.1 := by
    intro a
    rw [matVec_adjMat_eq_outN]
    by_cases hav : P.adj a.1 v
    · have hterm : ∀ b : Vsub, B a b * w' b = if P.adj a.1 b.1 then P.w b.1 + P.w v * μ b.1 else 0 := fun b => by
        dsimp only [B, w']
        by_cases hab : P.adj a.1 b.1 <;> simp [hab, hav]
      unfold matVec
      simp_rw [hterm]
      rw [hsum_bij (fun z => if P.adj a.1 z then P.w z + P.w v * μ z else 0)]
      have hsp := Finset.add_sum_erase Finset.univ (fun z => if P.adj a.1 z then P.w z + P.w v * μ z else 0)
        (Finset.mem_univ v)
      have hv_term : (if P.adj a.1 v then P.w v + P.w v * μ v else 0) = P.w v := by
        simp [hav, hμ_v]
      have hfull : ∑ z : Fin m, (if P.adj a.1 z then P.w z + P.w v * μ z else 0) =
          (∑ z ∈ outN P.adj a.1, P.w z) + P.w v * (∑ z ∈ outN P.adj a.1, μ z) := by
        rw [← Finset.sum_filter]
        change ∑ z ∈ outN P.adj a.1, (P.w z + P.w v * μ z) = _
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [ηind, η]
      simp only [hav, ↓reduceIte]
      linarith
    · have hterm : ∀ b : Vsub, B a b * w' b = if P.adj a.1 b.1 then P.w b.1 else 0 := fun b => by
        dsimp only [B]
        by_cases hab : P.adj a.1 b.1
        · simp only [hab, not_true_eq_false, ↓reduceIte, hav]
          exact div_mul_cancel₀ (P.w b.1) (hw'_pos b).ne'
        · simp [hab]
      unfold matVec
      simp_rw [hterm]
      rw [hsum_bij (fun z => if P.adj a.1 z then P.w z else 0)]
      have hsp := Finset.add_sum_erase Finset.univ (fun z => if P.adj a.1 z then P.w z else 0) (Finset.mem_univ v)
      have hv_term : (if P.adj a.1 v then P.w v else 0) = 0 := by simp [hav]
      have hfull : ∑ z : Fin m, (if P.adj a.1 z then P.w z else 0) = ∑ z ∈ outN P.adj a.1, P.w z := by
        rw [← Finset.sum_filter]; rfl
      dsimp only [ηind]; simp only [hav, ↓reduceIte]; linarith
  set H1 : ℝ := ∑ u ∈ inN P.adj v, η u
  set HR : ℝ := ∑ u ∈ inN P.adj v, P.r u * η u
  set H2 : ℝ := ∑ u ∈ inN P.adj v, (η u) ^ 2
  have hsum_ηE : ∀ g : Fin m → ℝ, ∑ u ∈ E, (if P.adj u v then g u else 0) = ∑ u ∈ inN P.adj v, g u := fun g => by
    have hsp := Finset.add_sum_erase Finset.univ (fun u => if P.adj u v then g u else 0) (Finset.mem_univ v)
    simp only [hirrefl, ↓reduceIte, zero_add] at hsp
    rw [hsp, ← Finset.sum_filter]; rfl
  have hH1_E : ∑ u ∈ E, ηind u = H1 := hsum_ηE η
  have hHR_E : ∑ u ∈ E, P.r u * ηind u = HR := by
    have ht : ∀ u : Fin m, P.r u * ηind u = if P.adj u v then P.r u * η u else 0 := fun u => by
      dsimp only [ηind]; split_ifs <;> ring
    simp_rw [ht]; exact hsum_ηE (fun u => P.r u * η u)
  have hH2_E : ∑ u ∈ E, (ηind u) ^ 2 = H2 := by
    have ht : ∀ u : Fin m, (ηind u) ^ 2 = if P.adj u v then (η u) ^ 2 else 0 := fun u => by
      dsimp only [ηind]; split_ifs <;> ring
    simp_rw [ht]; exact hsum_ηE (fun u => (η u) ^ 2)
  set δ : ℝ := -((q : ℝ) * (H1 - P.r v / P.q₀)) / ((m : ℝ) - 2)
  set s : ℝ := ((q : ℝ) / P.q₀) * P.t + δ
  have hnn_sub : 0 ≤ mSubMatForm B q w' :=
    mSubFracCopos_transport (P.hIH_frac (m - 1) (by omega) (by omega)) hcard_sub
      adjSub (isQFree_subtype P.hfree _) B hB_box w' (fun a => (hw'_pos a).le) hw'_sum
  have hshift_nn : 0 ≤ normUsqShiftMat (q : ℝ) B w' s := by
    have hle := mSubMatFormR_le_normUsqShiftMat (by omega) (q : ℝ) B w' s
    rw [← mSubMatFormR_eq_mSubMatForm] at hnn_sub
    linarith
  have hnorm : (∑ u : Fin m, (P.r u) ^ 2) + 1 = (∑ u : Fin m, (P.w u) ^ 2) + P.t ^ 2 := by
    have hz := P.hzero
    unfold normUsqShiftR at hz
    have hsum_eq : ∑ u : Fin m, (P.t - P.q₀ * ∑ z ∈ outN P.adj u, P.w z) ^ 2 =
        ∑ u : Fin m, (P.r u) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [P.hr_def u, matVec_adjMat_eq_outN]
    rw [hsum_eq, P.hw_sum, one_pow] at hz; linarith
  have hsum_rE : ∑ u ∈ E, P.r u = P.t - P.r v := by
    have hsp := Finset.add_sum_erase Finset.univ P.r (Finset.mem_univ v)
    linarith [P.hr_sum]
  have hsum_r2E : ∑ u ∈ E, (P.r u) ^ 2 = P.t ^ 2 - (1 - ∑ u : Fin m, (P.w u) ^ 2) - (P.r v) ^ 2 := by
    have hsp := Finset.add_sum_erase Finset.univ (fun u => (P.r u) ^ 2) (Finset.mem_univ v)
    linarith [hnorm]
  have hE_card : (E.card : ℝ) = (m : ℝ) - 1 := by
    have h1 : E.card = m - 1 := by simp [E, Finset.card_erase_of_mem (Finset.mem_univ v)]
    rw [h1]; simpa using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m))
  have hterm_s : ∀ a : Vsub, s - (q : ℝ) * matVec B w' a =
      ((q : ℝ) / P.q₀) * P.r a.1 + (q : ℝ) * ηind a.1 + δ := fun a => by
    rw [hmv_B a]
    have hr := P.hr_def a.1
    dsimp only [s]
    field_simp [hq₀_pos.ne'] at hr ⊢
    nlinarith
  have hsum_sq_B : ∑ a : Vsub, (s - (q : ℝ) * matVec B w' a) ^ 2 =
      ((q : ℝ) / P.q₀) ^ 2 * (P.t ^ 2 - (1 - ∑ u : Fin m, (P.w u) ^ 2) - (P.r v) ^ 2) +
      2 * ((q : ℝ) ^ 2 / P.q₀) * HR + (q : ℝ) ^ 2 * H2 +
      2 * δ * (((q : ℝ) / P.q₀) * (P.t - P.r v) + (q : ℝ) * H1) + ((m : ℝ) - 1) * δ ^ 2 := by
    simp_rw [hterm_s]
    rw [hsum_bij (fun u => (((q : ℝ) / P.q₀) * P.r u + (q : ℝ) * ηind u + δ) ^ 2)]
    have hexp : ∀ u : Fin m, (((q : ℝ) / P.q₀) * P.r u + (q : ℝ) * ηind u + δ) ^ 2 =
        ((q : ℝ) / P.q₀) ^ 2 * (P.r u) ^ 2 + 2 * ((q : ℝ) ^ 2 / P.q₀) * (P.r u * ηind u) +
        (q : ℝ) ^ 2 * (ηind u) ^ 2 + (2 * δ * ((q : ℝ) / P.q₀)) * P.r u +
        (2 * δ * (q : ℝ)) * ηind u + δ ^ 2 := fun u => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_rE, hsum_r2E, hH1_E, hHR_E, hH2_E, hE_card]
    ring
  have hsum_w'2 : ∑ a : Vsub, (w' a) ^ 2 =
      (∑ u : Fin m, (P.w u) ^ 2) - (P.w v) ^ 2 +
      2 * P.w v * (∑ u ∈ E, P.w u * μ u) + (P.w v) ^ 2 * (∑ u : Fin m, (μ u) ^ 2) := by
    rw [hsum_bij (fun u => (P.w u + P.w v * μ u) ^ 2)]
    have hexp : ∀ u : Fin m, (P.w u + P.w v * μ u) ^ 2 =
        (P.w u) ^ 2 + (2 * P.w v) * (P.w u * μ u) + (P.w v) ^ 2 * (μ u) ^ 2 := fun u => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsp := Finset.add_sum_erase Finset.univ (fun u => (P.w u) ^ 2) (Finset.mem_univ v)
    rw [hμ_E_sq]; linarith
  unfold normUsqShiftMat at hshift_nn
  rw [hsum_sq_B, hw'_sum, one_pow, hsum_w'2] at hshift_nn
  have hkey : 0 ≤ (q : ℝ) ^ 2 *
      (((2 / P.q₀) * HR + H2) -
        ((1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * (1 - ∑ u : Fin m, (P.w u) ^ 2) +
          (P.r v) ^ 2 / P.q₀ ^ 2 +
          (2 * P.w v * (∑ u ∈ E, P.w u * μ u) -
            (P.w v) ^ 2 * (1 - ∑ u : Fin m, (μ u) ^ 2)) / (q : ℝ) ^ 2 +
          (H1 - P.r v / P.q₀) ^ 2 / ((m : ℝ) - 2))) := by
    have heq : (q : ℝ) ^ 2 *
        (((2 / P.q₀) * HR + H2) -
          ((1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * (1 - ∑ u : Fin m, (P.w u) ^ 2) +
            (P.r v) ^ 2 / P.q₀ ^ 2 +
            (2 * P.w v * (∑ u ∈ E, P.w u * μ u) -
              (P.w v) ^ 2 * (1 - ∑ u : Fin m, (μ u) ^ 2)) / (q : ℝ) ^ 2 +
            (H1 - P.r v / P.q₀) ^ 2 / ((m : ℝ) - 2))) =
        ((q : ℝ) / P.q₀) ^ 2 * (P.t ^ 2 - (1 - ∑ u : Fin m, (P.w u) ^ 2) - (P.r v) ^ 2) +
        2 * ((q : ℝ) ^ 2 / P.q₀) * HR + (q : ℝ) ^ 2 * H2 +
        2 * δ * (((q : ℝ) / P.q₀) * (P.t - P.r v) + (q : ℝ) * H1) + ((m : ℝ) - 1) * δ ^ 2 -
        s ^ 2 + 1 -
        ((∑ u : Fin m, (P.w u) ^ 2) - (P.w v) ^ 2 +
          2 * P.w v * (∑ u ∈ E, P.w u * μ u) + (P.w v) ^ 2 * (∑ u : Fin m, (μ u) ^ 2)) := by
      dsimp only [s, δ]
      field_simp [hq_pos.ne', hq₀_pos.ne', hm2_pos.ne']
      ring
    linarith
  have hnonneg := nonneg_of_mul_nonneg_right hkey (sq_pos_of_pos hq_pos)
  linarith

/-- **Pair-Merge Inequality (`μ = e_x`) on Every `PurePSDCriticalObstruction q m`:**
    For any distinct `v ≠ x` with `L := N⁻(v) \ N⁻(x)`, merges `w_v` into `x` and sharpens
    the spectral-threshold pinch to `O(|L| / m²)` on small-difference pairs. -/
theorem PurePSDCriticalObstruction.pairMerge_ineq {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) {v x : Fin m} (hvx : v ≠ x) :
    let _ := P.decAdj
    let L : Finset (Fin m) := inN P.adj v \ inN P.adj x
    (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * (1 - ∑ u : Fin m, (P.w u) ^ 2) +
      (P.r v) ^ 2 / P.q₀ ^ 2 + 2 * P.w v * P.w x / (q : ℝ) ^ 2 +
      ((L.card : ℝ) * P.w v - P.r v / P.q₀) ^ 2 / ((m : ℝ) - 2) ≤
    (2 * P.w v / P.q₀) * (∑ u ∈ L, P.r u) + (L.card : ℝ) * (P.w v) ^ 2 := by
  let _ := P.decAdj
  dsimp only
  let μ : Fin m → ℝ := fun z => if z = x then 1 else 0
  have hμ_nn : ∀ z, 0 ≤ μ z := fun z => by dsimp [μ]; split_ifs <;> norm_num
  have hμ_v : μ v = 0 := by simp [μ, hvx]
  have hμ_sum : ∑ z : Fin m, μ z = 1 := by simp [μ]
  have hmain := P.fractionalVertexMerge_ineq v μ hμ_nn hμ_v hμ_sum
  dsimp only at hmain
  have hμ_sq : ∑ z : Fin m, (μ z) ^ 2 = 1 := by
    have : ∀ z : Fin m, (μ z) ^ 2 = if z = x then (1 : ℝ) else 0 := fun z => by
      dsimp [μ]; split_ifs <;> norm_num
    simp_rw [this]; simp
  have hwx : ∑ u ∈ Finset.univ.erase v, P.w u * μ u = P.w x := by
    rw [Finset.sum_eq_single x]
    · simp [μ]
    · intro u _ hux; simp [μ, hux]
    · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hvx.symm, Finset.mem_univ x⟩) hnot
  set L : Finset (Fin m) := inN P.adj v \ inN P.adj x
  have hη_val : ∀ u : Fin m, P.w v * (1 - ∑ z ∈ outN P.adj u, μ z) = if P.adj u x then 0 else P.w v := by
    intro u
    by_cases hux : P.adj u x
    · have hmem : x ∈ outN P.adj u := mem_outN.mpr hux
      have h1 : ∑ z ∈ outN P.adj u, μ z = 1 := by
        rw [Finset.sum_eq_single x]
        · simp [μ]
        · intro z _ hzx; simp [μ, hzx]
        · intro h; exact absurd hmem h
      rw [h1]; simp [hux]
    · have hnot : x ∉ outN P.adj u := fun h => hux (mem_outN.mp h)
      have h0 : ∑ z ∈ outN P.adj u, μ z = 0 :=
        Finset.sum_eq_zero fun z hz => by
          have hzx : z ≠ x := fun h => hnot (h ▸ hz)
          simp [μ, hzx]
      rw [h0]; simp [hux]
  have hL_filter : L = (inN P.adj v).filter (fun u => ¬ P.adj u x) := by
    ext u; simp [L, Finset.mem_sdiff, Finset.mem_filter, mem_inN]
  have hH1 : ∑ u ∈ inN P.adj v, P.w v * (1 - ∑ z ∈ outN P.adj u, μ z) = (L.card : ℝ) * P.w v := by
    simp_rw [hη_val]
    have hite : ∀ u : Fin m, (if P.adj u x then (0 : ℝ) else P.w v) = if ¬ P.adj u x then P.w v else 0 :=
      fun u => by by_cases h : P.adj u x <;> simp [h]
    simp_rw [hite, ← Finset.sum_filter, ← hL_filter, Finset.sum_const, nsmul_eq_mul]
  have hHR : ∑ u ∈ inN P.adj v, P.r u * (P.w v * (1 - ∑ z ∈ outN P.adj u, μ z)) =
      P.w v * ∑ u ∈ L, P.r u := by
    simp_rw [hη_val]
    have hite : ∀ u : Fin m, P.r u * (if P.adj u x then (0 : ℝ) else P.w v) =
        if ¬ P.adj u x then P.w v * P.r u else 0 := fun u => by by_cases h : P.adj u x <;> simp [h, mul_comm]
    simp_rw [hite, ← Finset.sum_filter, ← hL_filter, ← Finset.mul_sum]
  have hH2 : ∑ u ∈ inN P.adj v, (P.w v * (1 - ∑ z ∈ outN P.adj u, μ z)) ^ 2 = (L.card : ℝ) * (P.w v) ^ 2 := by
    simp_rw [hη_val]
    have hite : ∀ u : Fin m, (if P.adj u x then (0 : ℝ) else P.w v) ^ 2 =
        if ¬ P.adj u x then (P.w v) ^ 2 else 0 := fun u => by by_cases h : P.adj u x <;> simp [h]
    simp_rw [hite, ← Finset.sum_filter, ← hL_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hμ_sq, hwx, hH1, hHR, hH2] at hmain
  have h1 : (2 * P.w v * P.w x - (P.w v) ^ 2 * (1 - 1)) / (q : ℝ) ^ 2 = 2 * P.w v * P.w x / (q : ℝ) ^ 2 := by ring
  have h2 : (2 / P.q₀) * (P.w v * ∑ u ∈ L, P.r u) = (2 * P.w v / P.q₀) * ∑ u ∈ L, P.r u := by ring
  linarith

/-- **Unconditional All-`q` No In-Domination on `PurePSDCriticalObstruction q m`:**
    No distinct vertices satisfy `N⁻(v) ⊆ N⁻(x)`. -/
theorem PurePSDCriticalObstruction.not_inN_subset {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) {v x : Fin m} (hvx : v ≠ x) :
    let _ := P.decAdj
    ¬ (inN P.adj v ⊆ inN P.adj x) := by
  let _ := P.decAdj
  dsimp only
  intro hsub
  have hpm := P.pairMerge_ineq hvx
  dsimp only at hpm
  have hL_empty : inN P.adj v \ inN P.adj x = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
  rw [hL_empty] at hpm
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, Finset.sum_empty, mul_zero, add_zero] at hpm
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < q)
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have hdiff_nn : 0 ≤ 1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2 := by
    have h1 : P.q₀ ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith [P.hq₀_lt]
    have h2 : 1 / (q : ℝ) ^ 2 ≤ 1 / P.q₀ ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hq₀_pos) h1
    linarith
  have h1mS2_nn : 0 ≤ 1 - ∑ u : Fin m, (P.w u) ^ 2 := by
    have h := sum_sq_le_sq_sum_of_nonneg P.w (fun u => (P.hw_pos u).le)
    rw [P.hw_sum, one_pow] at h; linarith
  have ht1 : 0 ≤ (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * (1 - ∑ u : Fin m, (P.w u) ^ 2) :=
    mul_nonneg hdiff_nn h1mS2_nn
  have ht2 : 0 < (P.r v) ^ 2 / P.q₀ ^ 2 := div_pos (sq_pos_of_pos (P.hr_pos v)) (sq_pos_of_pos hq₀_pos)
  have ht3 : 0 < 2 * P.w v * P.w x / (q : ℝ) ^ 2 :=
    div_pos (by nlinarith [P.hw_pos v, P.hw_pos x]) (sq_pos_of_pos hq_pos)
  have ht4 : 0 ≤ (0 - P.r v / P.q₀) ^ 2 / ((m : ℝ) - 2) := div_nonneg (sq_nonneg _) hm2_pos.le
  linarith

/-- **Unconditional All-`q` No Out-Domination on `PurePSDCriticalObstruction q m`:**
    No distinct vertices satisfy `N⁺(v) ⊆ N⁺(x)` (2-line dual via `P.rev`). -/
theorem PurePSDCriticalObstruction.not_outN_subset {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) {v x : Fin m} (hvx : v ≠ x) :
    let _ := P.decAdj
    ¬ (outN P.adj v ⊆ outN P.adj x) := by
  let _ := P.decAdj
  dsimp only
  intro hsub
  have hrev := P.rev.not_inN_subset hvx
  dsimp only at hrev
  let _ := P.rev.decAdj
  refine hrev ?_
  intro u hu
  have huv : P.adj v u := (mem_inN (adj := P.rev.adj)).mp hu
  have hxu : P.adj x u := mem_outN.mp (hsub (mem_outN.mpr huv))
  exact (mem_inN (adj := P.rev.adj)).mpr hxu

private lemma exists_short_walk_of_addArc_not_isQFree {V : Type*} {adj : V → V → Prop} {q : ℕ}
    (hfree : IsQFree adj q) {u x : V} (hux : u ≠ x)
    (hnot : ¬ IsQFree (fun a b => adj a b ∨ (a = u ∧ b = x)) q) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ q - 1 ∧ hasWalk adj l x u := by
  let adj' : V → V → Prop := fun a b => adj a b ∨ (a = u ∧ b = x)
  have hsplit : ∀ (k : ℕ) (a b : V), hasWalk adj' k a b →
      hasWalk adj k a b ∨ ∃ j₁ j₂ : ℕ, j₁ + 1 + j₂ ≤ k ∧ hasWalk adj j₁ a u ∧ hasWalk adj j₂ x b := by
    intro k; induction k with
    | zero => intro a b h; exact Or.inl h
    | succ k ih =>
      intro a b ⟨c, hac, hcb⟩
      rcases ih c b hcb with hcb_old | ⟨j₁, j₂, hlen, hcu, hxb⟩
      · rcases hac with h | ⟨rfl, rfl⟩
        · exact Or.inl ⟨c, h, hcb_old⟩
        · exact Or.inr ⟨0, k, by omega, rfl, hcb_old⟩
      · rcases hac with h | ⟨rfl, rfl⟩
        · exact Or.inr ⟨j₁ + 1, j₂, by omega, ⟨c, h, hcu⟩, hxb⟩
        · exact Or.inr ⟨0, j₂, by omega, rfl, hxb⟩
  unfold IsQFree at hnot; push Not at hnot
  obtain ⟨k, hk1, hkq, a, hwa⟩ := hnot
  rcases hsplit k a a hwa with hold | ⟨j₁, j₂, hlen, hau, hxa⟩
  · exact (hfree k hk1 hkq a hold).elim
  · have hwalk_xu : hasWalk adj (j₂ + j₁) x u := hasWalk_append hxa hau
    have hpos : 1 ≤ j₂ + j₁ := by
      by_contra h0; push Not at h0
      have hj1 : j₁ = 0 := by omega
      have hj2 : j₂ = 0 := by omega
      subst hj1; subst hj2
      exact hux ((show x = a from hxa).trans (show a = u from hau)).symm
    exact ⟨j₂ + j₁, hpos, by omega, hwalk_xu⟩

/-- **Unconditional All-`q` Chordless `(q + 1)`-Cycle Coverage of Every Arc:**
    In every `PurePSDCriticalObstruction q m` (`q ≥ 3`), every arc `v → x` lies on a
    directed `(q + 1)`-cycle `v → x →^{q-1} u → v` with `u ∈ N⁻(v) \ N⁻(x)` and no shorter
    directed walk from `x` to `u` (at `q = 3`, every arc lies on an induced directed `C₄`). -/
theorem PurePSDCriticalObstruction.exists_chordless_q_add_one_cycle_of_arc {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) {v x : Fin m} (hvx : P.adj v x) :
    ∃ u : Fin m, P.adj u v ∧ ¬ P.adj u x ∧ hasWalk P.adj (q - 1) x u ∧
      ∀ l : ℕ, 1 ≤ l → l ≤ q - 2 → ¬ hasWalk P.adj l x u := by
  let _ := P.decAdj
  have hq3 : 3 ≤ q := P.hq
  have hvx_ne : v ≠ x := fun h => isQFree_irrefl (by omega) P.hfree v (h ▸ hvx)
  have hnsub := P.not_inN_subset hvx_ne
  have hex : ∃ u : Fin m, P.adj u v ∧ ¬ P.adj u x := by
    by_contra hall; push Not at hall
    exact hnsub fun u hu => mem_inN.mpr (hall u (mem_inN.mp hu))
  obtain ⟨u, huv, hnot_ux⟩ := hex
  have hux_ne : u ≠ x := fun h =>
    isQFree_asym (by omega) P.hfree hvx (h ▸ huv)
  obtain ⟨l, hl1, hlq, hwalk⟩ := exists_short_walk_of_addArc_not_isQFree P.hfree hux_ne
    (P.hmax u x hux_ne hnot_ux)
  have hno_short : ∀ k : ℕ, 1 ≤ k → k ≤ q - 2 → ¬ hasWalk P.adj k x u := fun k hk1 hkq hw => by
    have hcyc : hasWalk P.adj (k + 2) x x :=
      hasWalk_append hw ⟨v, huv, ⟨x, hvx, rfl⟩⟩
    exact P.hfree (k + 2) (by omega) (by omega) x hcyc
  have hl_eq : l = q - 1 := by
    by_contra hne
    exact hno_short l hl1 (by omega) hwalk
  subst hl_eq
  exact ⟨u, huv, hnot_ux, hwalk, hno_short⟩

/-- **Theorem B2 (Exact Centered-`B` Identity for `M̃_{Φ_λ}(A)` — ALL `λ : ℝ`, ALL Digraphs):**
    Putting `B := λ A - (J - I)`, for every `n ≥ 2` and every `w : V → ℝ`:
    `wᵀ M̃_{Φ_λ}(A) w = ‖B w‖₂² - (1ᵀ B w)² / (n - 1) - 2 wᵀ B w`. -/
theorem mSubMatFormR_eq_centered_B {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (A : V → V → ℝ) (lam : ℝ) (w : V → ℝ) :
    let B : V → V → ℝ := fun u v => lam * A u v - (if u = v then 0 else 1)
    mSubMatFormR A lam w =
      (∑ u : V, (matVec B w u) ^ 2) -
        (∑ u : V, matVec B w u) ^ 2 / ((Fintype.card V : ℝ) - 1) -
        2 * ∑ u : V, w u * matVec B w u := by
  dsimp only
  set n : ℝ := (Fintype.card V : ℝ)
  have hn1_ne : n - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    dsimp only [n]; linarith
  let B : V → V → ℝ := fun u v => lam * A u v - (if u = v then 0 else 1)
  set W : ℝ := ∑ u : V, w u
  set S2 : ℝ := ∑ u : V, (w u) ^ 2
  set a : V → ℝ := fun u => lam * matVec A w u
  set Y : ℝ := ∑ u : V, a u
  set Y2 : ℝ := ∑ u : V, (a u) ^ 2
  set Z : ℝ := ∑ u : V, w u * a u
  have hb_eq : ∀ u : V, matVec B w u = a u - W + w u := fun u => by
    unfold matVec B
    have h1 : ∀ v : V, (lam * A u v - (if u = v then (0 : ℝ) else 1)) * w v =
        lam * (A u v * w v) - w v + (if u = v then w v else 0) := fun v => by
      by_cases huv : u = v
      · simp [huv]; ring
      · simp [huv]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hself : ∑ v : V, (if u = v then w v else 0) = w u := by
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; simp [hvu.symm]
      · intro h; exact absurd (Finset.mem_univ u) h
    rw [hself]; rfl
  have hsum_b : ∑ u : V, matVec B w u = Y - (n - 1) * W := by
    simp_rw [hb_eq]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    change Y - n * W + W = Y - (n - 1) * W; ring
  have hsum_wb : ∑ u : V, w u * matVec B w u = Z - W ^ 2 + S2 := by
    have ht : ∀ u : V, w u * matVec B w u = w u * a u - W * w u + (w u) ^ 2 := fun u => by
      rw [hb_eq u]; ring
    simp_rw [ht]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change Z - W * W + S2 = Z - W ^ 2 + S2; ring
  have hsum_b2 : ∑ u : V, (matVec B w u) ^ 2 = Y2 + (n - 2) * W ^ 2 + S2 - 2 * W * Y + 2 * Z := by
    have ht : ∀ u : V, (matVec B w u) ^ 2 =
        (a u) ^ 2 + W ^ 2 + (w u) ^ 2 - (2 * W) * a u + 2 * (w u * a u) - (2 * W) * w u := fun u => by
      rw [hb_eq u]; ring
    simp_rw [ht]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change Y2 + n * W ^ 2 + S2 - 2 * W * Y + 2 * Z - 2 * W * W = _
    ring
  rw [hsum_b, hsum_wb, hsum_b2]
  unfold mSubMatFormR
  have hY2_eq : Y2 = lam ^ 2 * ∑ u : V, (matVec A w u) ^ 2 := by
    dsimp only [Y2, a]; simp_rw [mul_pow, ← Finset.mul_sum]
  have hY_eq : Y = lam * ∑ u : V, matVec A w u := by
    dsimp only [Y, a]; rw [← Finset.mul_sum]
  rw [hY2_eq, hY_eq]
  change lam ^ 2 * ((∑ u, (matVec A w u) ^ 2) - (∑ u, matVec A w u) ^ 2 / (n - 1)) + (W ^ 2 - S2) = _
  field_simp [hn1_ne]; ring

/-- **All-`q` Exact Quadratic Arc Identities on `PurePSDCriticalObstruction q m`:** -/
theorem PurePSDCriticalObstruction.quad_arc_identities {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) :
    let _ := P.decAdj
    (P.q₀ * ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u = P.t - ∑ u : Fin m, P.r u * P.w u) ∧
    (P.q₀ * ∑ u : Fin m, P.r u * matVec (adjMat P.adj) P.r u = P.t - ∑ u : Fin m, P.r u * P.w u) ∧
    (P.q₀ * ∑ u : Fin m, P.r u * matVec (adjMat P.adj) P.w u = 1 - ∑ u : Fin m, (P.w u) ^ 2) ∧
    (P.q₀ * ∑ u : Fin m, P.r u * matVec (adjMat P.adj) P.w u = P.t ^ 2 - ∑ u : Fin m, (P.r u) ^ 2) ∧
    (2 * (P.q₀ * (∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u) - (1 - ∑ u : Fin m, (P.w u) ^ 2)) =
      (∑ u : Fin m, (P.r u - P.w u) ^ 2) - (P.t - 1) ^ 2) := by
  let _ := P.decAdj
  have h1 : P.q₀ * ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u = P.t - ∑ u : Fin m, P.r u * P.w u := by
    rw [Finset.mul_sum]
    have ht : ∀ u : Fin m, P.q₀ * (P.w u * matVec (adjMat P.adj) P.w u) = P.t * P.w u - P.r u * P.w u := fun u => by
      have hq : P.q₀ * matVec (adjMat P.adj) P.w u = P.t - P.r u := by linarith [P.hr_def u]
      calc P.q₀ * (P.w u * matVec (adjMat P.adj) P.w u)
          = P.w u * (P.q₀ * matVec (adjMat P.adj) P.w u) := by ring
        _ = P.w u * (P.t - P.r u) := by rw [hq]
        _ = P.t * P.w u - P.r u * P.w u := by ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, P.hw_sum, mul_one]
  have h2 : P.q₀ * ∑ u : Fin m, P.r u * matVec (adjMat P.adj) P.r u = P.t - ∑ u : Fin m, P.r u * P.w u := by
    have hswap : ∑ u : Fin m, P.r u * matVec (adjMat P.adj) P.r u =
        ∑ v : Fin m, P.r v * ∑ u : Fin m, adjMat P.adj u v * P.r u := by
      unfold matVec
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring
    rw [hswap, Finset.mul_sum]
    have ht : ∀ v : Fin m, P.q₀ * (P.r v * ∑ u : Fin m, adjMat P.adj u v * P.r u) = P.r v - P.r v * P.w v := fun v => by
      have hq : P.q₀ * ∑ u : Fin m, adjMat P.adj u v * P.r u = 1 - P.w v := by linarith [P.hKKT v]
      calc P.q₀ * (P.r v * ∑ u : Fin m, adjMat P.adj u v * P.r u)
          = P.r v * (P.q₀ * ∑ u : Fin m, adjMat P.adj u v * P.r u) := by ring
        _ = P.r v * (1 - P.w v) := by rw [hq]
        _ = P.r v - P.r v * P.w v := by ring
    simp_rw [ht, Finset.sum_sub_distrib, P.hr_sum]
  have h3 : P.q₀ * ∑ u : Fin m, P.r u * matVec (adjMat P.adj) P.w u = 1 - ∑ u : Fin m, (P.w u) ^ 2 := by
    have hswap : ∑ u : Fin m, P.r u * matVec (adjMat P.adj) P.w u =
        ∑ v : Fin m, P.w v * ∑ u : Fin m, adjMat P.adj u v * P.r u := by
      unfold matVec
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring
    rw [hswap, Finset.mul_sum]
    have ht : ∀ v : Fin m, P.q₀ * (P.w v * ∑ u : Fin m, adjMat P.adj u v * P.r u) = P.w v - (P.w v) ^ 2 := fun v => by
      have hq : P.q₀ * ∑ u : Fin m, adjMat P.adj u v * P.r u = 1 - P.w v := by linarith [P.hKKT v]
      calc P.q₀ * (P.w v * ∑ u : Fin m, adjMat P.adj u v * P.r u)
          = P.w v * (P.q₀ * ∑ u : Fin m, adjMat P.adj u v * P.r u) := by ring
        _ = P.w v * (1 - P.w v) := by rw [hq]
        _ = P.w v - (P.w v) ^ 2 := by ring
    simp_rw [ht, Finset.sum_sub_distrib, P.hw_sum]
  have h4 : P.q₀ * ∑ u : Fin m, P.r u * matVec (adjMat P.adj) P.w u = P.t ^ 2 - ∑ u : Fin m, (P.r u) ^ 2 := by
    rw [Finset.mul_sum]
    have ht : ∀ u : Fin m, P.q₀ * (P.r u * matVec (adjMat P.adj) P.w u) = P.t * P.r u - (P.r u) ^ 2 := fun u => by
      have hq : P.q₀ * matVec (adjMat P.adj) P.w u = P.t - P.r u := by linarith [P.hr_def u]
      calc P.q₀ * (P.r u * matVec (adjMat P.adj) P.w u)
          = P.r u * (P.q₀ * matVec (adjMat P.adj) P.w u) := by ring
        _ = P.r u * (P.t - P.r u) := by rw [hq]
        _ = P.t * P.r u - (P.r u) ^ 2 := by ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, P.hr_sum]; ring
  have h5 : 2 * (P.q₀ * (∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u) - (1 - ∑ u : Fin m, (P.w u) ^ 2)) =
      (∑ u : Fin m, (P.r u - P.w u) ^ 2) - (P.t - 1) ^ 2 := by
    have hexp : ∑ u : Fin m, (P.r u - P.w u) ^ 2 =
        (∑ u : Fin m, (P.r u) ^ 2) - 2 * (∑ u : Fin m, P.r u * P.w u) + ∑ u : Fin m, (P.w u) ^ 2 := by
      have : ∀ u, (P.r u - P.w u) ^ 2 = (P.r u) ^ 2 - 2 * (P.r u * P.w u) + (P.w u) ^ 2 := fun u => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **All-`q` Strict Turán Violation or Exact Self-Dual Dichotomy on `PurePSDCriticalObstruction q m`:**
    Pure-SOS identity on `M̃_{Φ_{q₀}}(D)` forces either `1 - ‖w‖² < q₀ wᵀ A w` (strict asymmetry)
    or exact self-dual balance `t = 1` and `r = w` identically. -/
theorem PurePSDCriticalObstruction.turan_strict_or_selfDual {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) :
    let _ := P.decAdj
    (1 - ∑ u : Fin m, (P.w u) ^ 2 < P.q₀ * ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u) ∨
      (P.t = 1 ∧ ∀ u : Fin m, P.r u = P.w u) := by
  let _ := P.decAdj
  by_cases hlt : 1 - ∑ u : Fin m, (P.w u) ^ 2 < P.q₀ * ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u
  · exact Or.inl hlt
  · right
    push Not at hlt
    have hm2 : 2 ≤ m := by have := P.hq; have := P.hm; omega
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
    set α : ℝ := ∑ u : Fin m, (P.w u) ^ 2
    have h1mα_pos : 0 < 1 - α := by
      have hsq : (∑ u : Fin m, P.w u) ^ 2 = α + ∑ u : Fin m, ∑ v ∈ Finset.univ.erase u, P.w u * P.w v := by
        rw [sq, Finset.sum_mul]
        have h1 : ∀ u : Fin m, P.w u * ∑ v : Fin m, P.w v = (P.w u) ^ 2 + ∑ v ∈ Finset.univ.erase u, P.w u * P.w v := fun u => by
          rw [Finset.mul_sum]
          have hsp := Finset.add_sum_erase Finset.univ (fun v : Fin m => P.w u * P.w v) (Finset.mem_univ u)
          linarith [sq (P.w u)]
        simp_rw [h1, Finset.sum_add_distrib]; rfl
      have hpair_pos : 0 < ∑ u : Fin m, ∑ v ∈ Finset.univ.erase u, P.w u * P.w v := by
        have h0 : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
        have h1 : (⟨1, by omega⟩ : Fin m) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m) :=
          Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
        have hle1 : P.w ⟨0, by omega⟩ * P.w ⟨1, by omega⟩ ≤
            ∑ v ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), P.w ⟨0, by omega⟩ * P.w v :=
          Finset.single_le_sum (f := fun v : Fin m => P.w ⟨0, by omega⟩ * P.w v)
            (fun v _ => mul_nonneg (P.hw_pos _).le (P.hw_pos _).le) h1
        have hle2 : (∑ v ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), P.w ⟨0, by omega⟩ * P.w v) ≤
            ∑ u : Fin m, ∑ v ∈ Finset.univ.erase u, P.w u * P.w v :=
          Finset.single_le_sum (f := fun u : Fin m => ∑ v ∈ Finset.univ.erase u, P.w u * P.w v)
            (fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (P.hw_pos _).le (P.hw_pos _).le) h0
        linarith [mul_pos (P.hw_pos ⟨0, by omega⟩) (P.hw_pos ⟨1, by omega⟩)]
      rw [P.hw_sum, one_pow] at hsq; linarith
    set η : ℝ := 1 - α - P.q₀ * ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u
    have hη_nn : 0 ≤ η := by dsimp [η, α]; linarith
    have hη_le : η ≤ 1 - α := by
      have hnn : 0 ≤ P.q₀ * ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u :=
        mul_nonneg (by linarith [P.hq₀_ge]) (Finset.sum_nonneg fun u _ =>
          mul_nonneg (P.hw_pos u).le (Finset.sum_nonneg fun v _ =>
            mul_nonneg (by unfold adjMat; split_ifs <;> norm_num) (P.hw_pos v).le))
      dsimp [η]; linarith
    let e : Fin m → ℝ := fun u => 1 - P.q₀ * matVec (adjMat P.adj) P.w u - P.w u
    set S : ℝ := ∑ u : Fin m, e u
    have hS_eq : S = ((m : ℝ) - 1) - P.q₀ * ∑ u : Fin m, matVec (adjMat P.adj) P.w u := by
      dsimp [S, e]; simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, P.hw_sum]; ring
    have hxe : ∑ u : Fin m, P.w u * e u = η := by
      have ht : ∀ u, P.w u * e u = P.w u - P.q₀ * (P.w u * matVec (adjMat P.adj) P.w u) - (P.w u) ^ 2 :=
        fun u => by dsimp [e]; ring
      simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, P.hw_sum]
      dsimp [η, α]; ring
    have he2 : ∑ u : Fin m, (e u) ^ 2 = P.q₀ ^ 2 * (∑ u : Fin m, (matVec (adjMat P.adj) P.w u) ^ 2) -
        2 * P.q₀ * (∑ u : Fin m, matVec (adjMat P.adj) P.w u) + (m : ℝ) - α - 2 * η := by
      have ht : ∀ u, (e u) ^ 2 = 1 - (2 * P.q₀) * matVec (adjMat P.adj) P.w u +
          P.q₀ ^ 2 * (matVec (adjMat P.adj) P.w u) ^ 2 - 2 * P.w u +
          (2 * P.q₀) * (P.w u * matVec (adjMat P.adj) P.w u) + (P.w u) ^ 2 := fun u => by dsimp [e]; ring
      simp_rw [ht]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, P.hw_sum]
      dsimp [η, α]; ring
    have hsq1_exp : ∑ u : Fin m, (e u - (S / ((m : ℝ) - 1)) * (1 - P.w u)) ^ 2 =
        (∑ u : Fin m, (e u) ^ 2) - 2 * (S / ((m : ℝ) - 1)) * (S - η) +
        (S / ((m : ℝ) - 1)) ^ 2 * ((m : ℝ) - 2 + α) := by
      have ht : ∀ u, (e u - (S / ((m : ℝ) - 1)) * (1 - P.w u)) ^ 2 =
          (e u) ^ 2 - (2 * (S / ((m : ℝ) - 1))) * (e u - P.w u * e u) +
          (S / ((m : ℝ) - 1)) ^ 2 * (1 - 2 * P.w u + (P.w u) ^ 2) := fun u => by ring
      simp_rw [ht]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, P.hw_sum, hxe]
      change (∑ u, (e u) ^ 2) - 2 * (S / ((m : ℝ) - 1)) * (S - η) +
        (S / ((m : ℝ) - 1)) ^ 2 * ((m : ℝ) * 1 - 2 * 1 + α) = _
      ring
    have hmSub_zero : mSubMatFormR (adjMat P.adj) P.q₀ P.w = 0 := by
      have hz := P.hzero
      rw [normUsqShiftR_eq_normUsqShiftMat,
        normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; exact hm2)] at hz
      have htsum : P.t = P.q₀ * (∑ u : Fin m, matVec (adjMat P.adj) P.w u) / ((m : ℝ) - 1) := by
        have hsum_r : ∑ u : Fin m, P.r u = (m : ℝ) * P.t - P.q₀ * ∑ u : Fin m, matVec (adjMat P.adj) P.w u := by
          simp_rw [P.hr_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        have h1 : ((m : ℝ) - 1) * P.t = P.q₀ * ∑ u : Fin m, matVec (adjMat P.adj) P.w u := by
          linarith [P.hr_sum]
        rw [eq_div_iff hm1_ne]; linarith
      rw [Fintype.card_fin] at hz
      rw [htsum, sub_self, zero_pow (by decide), mul_zero, add_zero] at hz
      exact hz
    have hSOS : mSubMatFormR (adjMat P.adj) P.q₀ P.w =
        (∑ u : Fin m, (e u - (S / ((m : ℝ) - 1)) * (1 - P.w u)) ^ 2) +
        (1 - α) * (S / ((m : ℝ) - 1) - η / (1 - α)) ^ 2 +
        η * (2 * (1 - α) - η) / (1 - α) := by
      rw [hsq1_exp, he2]
      unfold mSubMatFormR; rw [Fintype.card_fin, P.hw_sum, one_pow, hS_eq]
      change P.q₀ ^ 2 * ((∑ u, (matVec (adjMat P.adj) P.w u) ^ 2) -
        (∑ u, matVec (adjMat P.adj) P.w u) ^ 2 / ((m : ℝ) - 1)) + (1 - α) = _
      field_simp [hm1_ne, h1mα_pos.ne']; ring
    have hterm1_nn : 0 ≤ ∑ u : Fin m, (e u - (S / ((m : ℝ) - 1)) * (1 - P.w u)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hterm2_nn : 0 ≤ (1 - α) * (S / ((m : ℝ) - 1) - η / (1 - α)) ^ 2 :=
      mul_nonneg h1mα_pos.le (sq_nonneg _)
    have hterm3_nn : 0 ≤ η * (2 * (1 - α) - η) / (1 - α) :=
      div_nonneg (mul_nonneg hη_nn (by linarith)) h1mα_pos.le
    have h3_zero : η * (2 * (1 - α) - η) / (1 - α) = 0 := by linarith
    have hη_zero : η = 0 := by
      have hmul0 : η * (2 * (1 - α) - η) = 0 := (div_eq_zero_iff.mp h3_zero).resolve_right h1mα_pos.ne'
      exact (mul_eq_zero.mp hmul0).resolve_right (by linarith)
    have h2_zero : (1 - α) * (S / ((m : ℝ) - 1) - η / (1 - α)) ^ 2 = 0 := by linarith
    have hS_zero : S = 0 := by
      rw [hη_zero, zero_div, sub_zero] at h2_zero
      have hsq0 : (S / ((m : ℝ) - 1)) ^ 2 = 0 := (mul_eq_zero.mp h2_zero).resolve_left h1mα_pos.ne'
      exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq0)).resolve_right hm1_ne
    have h1_zero : ∑ u : Fin m, (e u - (S / ((m : ℝ) - 1)) * (1 - P.w u)) ^ 2 = 0 := by linarith
    simp only [hS_zero, zero_div, zero_mul, sub_zero] at h1_zero
    have he_zero : ∀ u : Fin m, e u = 0 := fun u =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h1_zero u (Finset.mem_univ u))
    have ht1 : P.t = 1 := by
      have hsum_r : ∑ u : Fin m, P.r u = (m : ℝ) * P.t - P.q₀ * ∑ u : Fin m, matVec (adjMat P.adj) P.w u := by
        simp_rw [P.hr_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have : ((m : ℝ) - 1) * P.t = (m : ℝ) - 1 := by linarith [P.hr_sum, hS_eq, hS_zero]
      nlinarith
    refine ⟨ht1, fun u => ?_⟩
    have hr := P.hr_def u
    have heu : 1 - P.q₀ * matVec (adjMat P.adj) P.w u - P.w u = 0 := he_zero u
    linarith

/-- **Theorem B3 (Unconditional `q = 3` Strict Asymmetry & Weighted Conjecture-E Violation):**
    On EVERY `PurePSDCriticalObstruction 3 m`, weighted Seymour rules out the self-dual branch
    `r = w`, forcing unconditionally:
    (1) `1 - ‖w‖² < q₀ wᵀ A w`,
    (2) `rᵀ A w < wᵀ A w = rᵀ A r` (strict primal/dual asymmetry),
    (3) `(t - 1)² < ‖r - w‖²` (hence `r ≠ w`),
    (4) `wᵀ N₂ w < (q₀ - 2) wᵀ A w < wᵀ A w` (strict violation of weighted Conjecture E). -/
theorem PurePSDCriticalObstruction.strict_asymmetry_and_conjE_violation_q3 {m : ℕ}
    (P : PurePSDCriticalObstruction 3 m) :
    let _ := P.decAdj
    (1 - ∑ u : Fin m, (P.w u) ^ 2 < P.q₀ * ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u) ∧
    (∑ u : Fin m, P.r u * matVec (adjMat P.adj) P.w u < ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u) ∧
    ((P.t - 1) ^ 2 < ∑ u : Fin m, (P.r u - P.w u) ^ 2) ∧
    (∑ u : Fin m, P.w u * (∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u, P.w z) <
      (P.q₀ - 2) * ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u) := by
  let _ := P.decAdj
  classical
  have hm4 : 4 ≤ m := by have := P.hm; omega
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have hdisj_sum : ∀ u : Fin m,
      P.w u + matVec (adjMat P.adj) P.w u + (∑ z : Fin m, adjMat P.adj z u * P.w z) +
        (∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u, P.w z) ≤ 1 := by
    intro u
    have hpt : ∀ z : Fin m,
        ((if z = u then (1 : ℝ) else 0) + adjMat P.adj u z + adjMat P.adj z u +
          (if z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u then (1 : ℝ) else 0)) * P.w z ≤ P.w z := by
      intro z
      suffices h1 : (if z = u then (1 : ℝ) else 0) + adjMat P.adj u z + adjMat P.adj z u +
          (if z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u then (1 : ℝ) else 0) ≤ 1 by
        nlinarith [P.hw_pos z]
      unfold adjMat
      by_cases hzu : z = u
      · subst hzu
        have hirr : ¬ P.adj z z := isQFree_irrefl (by decide : 1 ≤ 3) P.hfree z
        have hnot2 : z ∉ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj z := fun h =>
          (OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp h).1 rfl
        simp [hirr, hnot2]
      · by_cases huz : P.adj u z
        · have hnot_zu : ¬ P.adj z u := isQFree_asym (by decide : 2 ≤ 3) P.hfree huz
          have hnot2 : z ∉ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u := fun h =>
            (OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp h).2.1 huz
          simp [hzu, huz, hnot_zu, hnot2]
        · by_cases hzu_adj : P.adj z u
          · have hnot2 : z ∉ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u := fun h => by
              obtain ⟨_, _, k, huk, hkz⟩ := OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp h
              exact isQFree_no_tri (le_refl 3) P.hfree huk hkz hzu_adj
            simp [hzu, huz, hzu_adj, hnot2]
          · by_cases h2 : z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u <;>
              simp [hzu, huz, hzu_adj, h2]
    have hsum_le := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hpt z
    rw [P.hw_sum] at hsum_le
    have hlhs : ∑ z : Fin m,
        ((if z = u then (1 : ℝ) else 0) + adjMat P.adj u z + adjMat P.adj z u +
          (if z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u then (1 : ℝ) else 0)) * P.w z =
        P.w u + matVec (adjMat P.adj) P.w u + (∑ z : Fin m, adjMat P.adj z u * P.w z) +
          (∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u, P.w z) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hself : ∑ z : Fin m, (if z = u then (1 : ℝ) else 0) * P.w z = P.w u := by
        rw [Finset.sum_eq_single u]
        · simp
        · intro z _ hzu; simp [hzu]
        · intro h; exact absurd (Finset.mem_univ u) h
      have hsec : ∑ z : Fin m, (if z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u then (1 : ℝ) else 0) * P.w z =
          ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u, P.w z := by
        have ht : ∀ z : Fin m,
            (if z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u then (1 : ℝ) else 0) * P.w z =
              if z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u then P.w z else 0 := fun z => by
          split_ifs <;> ring
        simp_rw [ht, ← Finset.sum_filter]
        congr 1; ext z; simp
      rw [hself, hsec]; rfl
    linarith
  have hturan : 1 - ∑ u : Fin m, (P.w u) ^ 2 < P.q₀ * ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u := by
    rcases P.turan_strict_or_selfDual with hstrict | ⟨ht1, hrw⟩
    · exact hstrict
    · exfalso
      have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
      have hor : OAI.SeymourSecondNeighborhood.IsOriented P.adj :=
        ⟨isQFree_irrefl (by decide : 1 ≤ 3) P.hfree, isQFree_asym (by decide : 2 ≤ 3) P.hfree⟩
      obtain ⟨v, hv⟩ := BR.TwoSeymour.weighted_good_real P.adj hor P.w P.hw_pos
      have hfirst : ∑ z ∈ OAI.SeymourSecondNeighborhood.firstNeighbors P.adj v, P.w z = matVec (adjMat P.adj) P.w v := by
        rw [matVec_adjMat_eq_outN]
        congr 1; ext z; simp [OAI.SeymourSecondNeighborhood.mem_firstNeighbors, mem_outN]
      rw [hfirst] at hv
      have hrow := hdisj_sum v
      have hfwd : P.q₀ * matVec (adjMat P.adj) P.w v = 1 - P.w v := by
        have := P.hr_def v; rw [ht1, hrw v] at this; linarith
      have hbwd : P.q₀ * (∑ z : Fin m, adjMat P.adj z v * P.w z) = 1 - P.w v := by
        have hk := P.hKKT v
        have hrew : ∑ u : Fin m, adjMat P.adj u v * P.r u = ∑ z : Fin m, adjMat P.adj z v * P.w z :=
          Finset.sum_congr rfl fun u _ => by rw [hrw u]
        rw [hrew] at hk; linarith
      have hwv_lt1 : P.w v < 1 := by
        have hother : ∃ u : Fin m, u ≠ v := by
          by_cases hv0 : v = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, by rw [hv0]; simp [Fin.ext_iff]⟩
          · exact ⟨⟨0, by omega⟩, Ne.symm hv0⟩
        obtain ⟨u, huv⟩ := hother
        have hsp := Finset.add_sum_erase Finset.univ P.w (Finset.mem_univ v)
        have hle : P.w u ≤ ∑ z ∈ Finset.univ.erase v, P.w z :=
          Finset.single_le_sum (fun z _ => (P.hw_pos z).le) (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)
        linarith [P.hw_pos u, P.hw_sum]
      have hq₀_lt3 : P.q₀ < 3 := by exact_mod_cast P.hq₀_lt
      have hmul : P.q₀ * (P.w v + 2 * matVec (adjMat P.adj) P.w v + ∑ z : Fin m, adjMat P.adj z v * P.w z) ≤ P.q₀ := by
        nlinarith
      nlinarith
  obtain ⟨_, _, h3, _, h5⟩ := P.quad_arc_identities
  have hasym : ∑ u : Fin m, P.r u * matVec (adjMat P.adj) P.w u <
      ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u := by
    have : P.q₀ * ∑ u : Fin m, P.r u * matVec (adjMat P.adj) P.w u <
        P.q₀ * ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u := by linarith
    exact lt_of_mul_lt_mul_left this hq₀_pos.le
  have hdiff_sq : (P.t - 1) ^ 2 < ∑ u : Fin m, (P.r u - P.w u) ^ 2 := by linarith
  have hconjE : ∑ u : Fin m, P.w u * (∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u, P.w z) <
      (P.q₀ - 2) * ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u := by
    have hsum_w := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hdisj_sum u) (P.hw_pos u).le
    simp_rw [mul_one, P.hw_sum, mul_add, Finset.sum_add_distrib] at hsum_w
    have hsq : ∑ u : Fin m, P.w u * P.w u = ∑ u : Fin m, (P.w u) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by ring
    have hbwd_eq : ∑ u : Fin m, P.w u * ∑ z : Fin m, adjMat P.adj z u * P.w z =
        ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u := by
      unfold matVec
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by ring
    rw [hsq, hbwd_eq] at hsum_w
    linarith
  exact ⟨hturan, hasym, hdiff_sq, hconjE⟩


end

end LeanCH.DirectCapstone
