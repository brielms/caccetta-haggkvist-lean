import checkpoints.direct_capstone.DirectCH.Primitives
import checkpoints.direct_capstone.DirectCH.Obstructions
import checkpoints.direct_capstone.DirectCH.PhiFunctional
import checkpoints.direct_capstone.DirectCH.CriticalCore
import checkpoints.direct_capstone.DirectCH.SpectralEngine

/-! # Direct Capstone §5.6 (Bounds): Sign-Change PSD, Vector-Deletion, & Subset-Boundary Bounds

Structural, universal sign-change PSD, generalized vector-deletion, spectral-gap,
all-`K` deletion, and all-`q` subset-boundary theorems on `PurePSDCriticalCore`
and `PurePSDCriticalObstruction`.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

/-! #### Part 26B: Structural, Sign-Change PSD, Generalized Vector-Deletion, Spectral-Gap, All-`K` Deletion, & Subset-Boundary Theorems on `PurePSDCriticalObstruction q m` -/

lemma PurePSDCriticalCore.inN_nonempty {q m : ℕ}
    (P : PurePSDCriticalCore q m) (v : Fin m) :
    let _ := P.decAdj
    (inN P.adj v).Nonempty := by
  let _ := P.decAdj
  dsimp only
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsum0 : ∑ u : Fin m, adjMat P.adj u v * P.r u = 0 :=
    Finset.sum_eq_zero fun u _ => by
      have hnot : ¬ P.adj u v := fun h => by
        have hmem : u ∈ inN P.adj v := mem_inN.mpr h
        rw [hemp] at hmem; exact Finset.notMem_empty u hmem
      simp [adjMat, hnot]
  have hwv1 : P.w v = 1 := by have h := P.hKKT v; rw [hsum0, mul_zero, zero_add] at h; exact h
  have hex : ∃ x : Fin m, x ≠ v := by
    by_cases hv0 : v = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [hv0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm hv0⟩
  obtain ⟨x, hxv⟩ := hex
  have hle : P.w x + P.w v ≤ 1 := by
    have h1 : P.w x + P.w v = ∑ z ∈ ({x, v} : Finset (Fin m)), P.w z := by rw [Finset.sum_pair hxv]
    rw [h1, ← P.hw_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => (P.hw_pos z).le)
  linarith [P.hw_pos x]

lemma PurePSDCriticalCore.outN_nonempty {q m : ℕ}
    (P : PurePSDCriticalCore q m) (v : Fin m) :
    let _ := P.decAdj
    (outN P.adj v).Nonempty := by
  let _ := P.decAdj
  dsimp only
  have hrev := P.rev.inN_nonempty v
  dsimp only at hrev
  let _ := P.rev.decAdj
  obtain ⟨u, hu⟩ := hrev
  exact ⟨u, mem_outN.mpr ((mem_inN (adj := P.rev.adj)).mp hu)⟩

lemma PurePSDCriticalObstruction.inN_nonempty {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (v : Fin m) :
    let _ := P.decAdj
    (inN P.adj v).Nonempty :=
  P.toPurePSDCriticalCore.inN_nonempty v

lemma PurePSDCriticalObstruction.outN_nonempty {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (v : Fin m) :
    let _ := P.decAdj
    (outN P.adj v).Nonempty :=
  P.toPurePSDCriticalCore.outN_nonempty v

/-- **Exact All-`q` Pointwise Weight & Residual Ceilings and Universal `t`-Pinch:**
    On every `PurePSDCriticalObstruction q m`, `w_v < t / q₀`, `r_v < 1 / q₀`, and
    `1 < t² + t / q₀` and `t² - t / q₀ < 1`. -/
theorem PurePSDCriticalObstruction.pointwise_ceilings_and_t_pinch {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) :
    (∀ v : Fin m, P.w v < P.t / P.q₀) ∧
    (∀ v : Fin m, P.r v < 1 / P.q₀) ∧
    (1 < P.t ^ 2 + P.t / P.q₀) ∧
    (P.t ^ 2 - P.t / P.q₀ < 1) := by
  let _ := P.decAdj
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have hw_lt : ∀ v : Fin m, P.w v < P.t / P.q₀ := fun v => by
    obtain ⟨u, hu⟩ := P.inN_nonempty v
    have hv_out : v ∈ outN P.adj u := mem_outN.mpr (mem_inN.mp hu)
    have hle : P.w v ≤ ∑ z ∈ outN P.adj u, P.w z :=
      Finset.single_le_sum (fun z _ => (P.hw_pos z).le) hv_out
    have hru := P.hr_def u
    rw [matVec_adjMat_eq_outN] at hru
    have hlt : P.q₀ * P.w v < P.t := by nlinarith [P.hr_pos u]
    exact (lt_div_iff₀ hq₀_pos).mpr (by linarith)
  have hr_lt : ∀ v : Fin m, P.r v < 1 / P.q₀ := fun v => by
    obtain ⟨u, hu⟩ := P.outN_nonempty v
    have hvu : P.adj v u := mem_outN.mp hu
    have hle : P.r v ≤ ∑ x : Fin m, adjMat P.adj x u * P.r x := by
      have h1 : adjMat P.adj v u * P.r v ≤ ∑ x : Fin m, adjMat P.adj x u * P.r x :=
        Finset.single_le_sum (f := fun x : Fin m => adjMat P.adj x u * P.r x)
          (fun x _ => mul_nonneg (by unfold adjMat; split_ifs <;> norm_num) (P.hr_pos x).le)
          (Finset.mem_univ v)
      have h2 : adjMat P.adj v u = 1 := by simp [adjMat, hvu]
      rw [h2, one_mul] at h1; exact h1
    have hku := P.hKKT u
    have hlt : P.q₀ * P.r v < 1 := by nlinarith [P.hw_pos u]
    exact (lt_div_iff₀ hq₀_pos).mpr (by linarith)
  have hnorm : (∑ u : Fin m, (P.r u) ^ 2) + 1 = (∑ u : Fin m, (P.w u) ^ 2) + P.t ^ 2 := by
    have hz := P.hzero
    unfold normUsqShiftR at hz
    have hsum_eq : ∑ u : Fin m, (P.t - P.q₀ * ∑ z ∈ outN P.adj u, P.w z) ^ 2 =
        ∑ u : Fin m, (P.r u) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [P.hr_def u, matVec_adjMat_eq_outN]
    rw [hsum_eq, P.hw_sum, one_pow] at hz; linarith
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hw2_lt : ∑ u : Fin m, (P.w u) ^ 2 < P.t / P.q₀ := by
    calc ∑ u : Fin m, (P.w u) ^ 2
        < ∑ u : Fin m, (P.t / P.q₀) * P.w u :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ => by
            have := hw_lt u; have := P.hw_pos u; nlinarith
      _ = P.t / P.q₀ := by rw [← Finset.mul_sum, P.hw_sum, mul_one]
  have hr2_lt : ∑ u : Fin m, (P.r u) ^ 2 < P.t / P.q₀ := by
    calc ∑ u : Fin m, (P.r u) ^ 2
        < ∑ u : Fin m, (1 / P.q₀) * P.r u :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ => by
            have := hr_lt u; have := P.hr_pos u; nlinarith
      _ = P.t / P.q₀ := by rw [← Finset.mul_sum, P.hr_sum]; ring
  have hw2_pos : 0 < ∑ u : Fin m, (P.w u) ^ 2 :=
    Finset.sum_pos (fun u _ => sq_pos_of_pos (P.hw_pos u)) Finset.univ_nonempty
  have hr2_pos : 0 < ∑ u : Fin m, (P.r u) ^ 2 :=
    Finset.sum_pos (fun u _ => sq_pos_of_pos (P.hr_pos u)) Finset.univ_nonempty
  exact ⟨hw_lt, hr_lt, by linarith, by linarith⟩

/-- **Strict `2 < q₀` on Every `PurePSDCriticalObstruction 3 m`:** -/
theorem PurePSDCriticalObstruction.q0_gt_two_at_q3 {m : ℕ}
    (P : PurePSDCriticalObstruction 3 m) : (2 : ℝ) < P.q₀ := by
  let _ := P.decAdj
  obtain ⟨hturan, _, _, _⟩ := P.strict_asymmetry_and_conjE_violation_q3
  have h2aw : 2 * ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u ≤ 1 - ∑ u : Fin m, (P.w u) ^ 2 := by
    have hpair : ∀ u v : Fin m,
        (adjMat P.adj u v + adjMat P.adj v u) * (P.w u * P.w v) ≤
          (if u = v then 0 else P.w u * P.w v) := fun u v => by
      by_cases huv : u = v
      · subst huv; simp [adjMat, isQFree_irrefl (by decide : 1 ≤ 3) P.hfree u]
      · simp only [huv, ↓reduceIte]
        have hsum_le : adjMat P.adj u v + adjMat P.adj v u ≤ 1 := by
          unfold adjMat
          by_cases h1 : P.adj u v
          · simp [h1, isQFree_asym (by decide : 2 ≤ 3) P.hfree h1]
          · by_cases h2 : P.adj v u <;> simp [h1, h2]
        nlinarith [mul_nonneg (P.hw_pos u).le (P.hw_pos v).le]
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
      Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpair u v
    have hlhs : ∑ u : Fin m, ∑ v : Fin m, (adjMat P.adj u v + adjMat P.adj v u) * (P.w u * P.w v) =
        2 * ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u := by
      have h1 : ∀ u v, (adjMat P.adj u v + adjMat P.adj v u) * (P.w u * P.w v) =
          P.w u * (adjMat P.adj u v * P.w v) + P.w v * (adjMat P.adj v u * P.w u) := fun u v => by ring
      simp_rw [h1, Finset.sum_add_distrib]
      have hswap : ∑ u : Fin m, ∑ v : Fin m, P.w v * (adjMat P.adj v u * P.w u) =
          ∑ u : Fin m, ∑ v : Fin m, P.w u * (adjMat P.adj u v * P.w v) := Finset.sum_comm
      rw [hswap, ← two_mul]
      congr 1; refine Finset.sum_congr rfl fun u _ => by unfold matVec; rw [Finset.mul_sum]
    have hrhs : ∑ u : Fin m, ∑ v : Fin m, (if u = v then (0 : ℝ) else P.w u * P.w v) =
        1 - ∑ u : Fin m, (P.w u) ^ 2 := by
      have hsq : (∑ u : Fin m, P.w u) ^ 2 = ∑ u : Fin m, ∑ v : Fin m, P.w u * P.w v := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
      have hdiag : ∑ u : Fin m, (P.w u) ^ 2 = ∑ u : Fin m, ∑ v : Fin m, if u = v then P.w u * P.w v else 0 := by
        refine Finset.sum_congr rfl fun u _ => by simp [sq]
      have h1 : (∑ u : Fin m, P.w u) ^ 2 = 1 := by rw [P.hw_sum, one_pow]
      have hsub : ∑ u : Fin m, ∑ v : Fin m, P.w u * P.w v -
          ∑ u : Fin m, ∑ v : Fin m, (if u = v then P.w u * P.w v else 0) =
          ∑ u : Fin m, ∑ v : Fin m, (if u = v then (0 : ℝ) else P.w u * P.w v) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      linarith
    rw [hlhs, hrhs] at hsum; exact hsum
  have haw_pos : 0 < ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u := by
    have h1 : 0 < 1 - ∑ u : Fin m, (P.w u) ^ 2 :=
      EllipsoidSpectral.one_sub_sum_sq_pos (by have := P.hm; omega) P.w P.hw_pos P.hw_sum
    have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
    nlinarith
  nlinarith

/-- **Unconditional All-`q` Rank-1 Decomposition of `M̃_{Φ_q}(D)` on `PurePSDCriticalCore`:** -/
theorem PurePSDCriticalCore.mSubMatFormR_q_eq_decomp {q m : ℕ}
    (P : PurePSDCriticalCore q m) (x : Fin m → ℝ) :
    let _ := P.decAdj
    mSubMatFormR (adjMat P.adj) (q : ℝ) x =
      ((q : ℝ) ^ 2 / P.q₀ ^ 2) * mSubMatFormR (adjMat P.adj) P.q₀ x -
      ((q : ℝ) ^ 2 / P.q₀ ^ 2 - 1) * ((∑ u : Fin m, x u) ^ 2 - ∑ u : Fin m, (x u) ^ 2) := by
  let _ := P.decAdj
  have hq₀_ne : P.q₀ ≠ 0 := (by linarith [P.hq₀_ge] : 0 < P.q₀).ne'
  unfold mSubMatFormR
  field_simp [hq₀_ne]; ring

/-- **Unconditional All-`q` Rank-1 Decomposition of `M̃_{Φ_q}(D)`:** -/
theorem PurePSDCriticalObstruction.mSubMatFormR_q_eq_decomp {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (x : Fin m → ℝ) :
    let _ := P.decAdj
    mSubMatFormR (adjMat P.adj) (q : ℝ) x =
      ((q : ℝ) ^ 2 / P.q₀ ^ 2) * mSubMatFormR (adjMat P.adj) P.q₀ x -
      ((q : ℝ) ^ 2 / P.q₀ ^ 2 - 1) * ((∑ u : Fin m, x u) ^ 2 - ∑ u : Fin m, (x u) ^ 2) :=
  P.toPurePSDCriticalCore.mSubMatFormR_q_eq_decomp x

private lemma hasWalk_to_path {V : Type*} {adj : V → V → Prop} :
    ∀ (k : ℕ) (u v : V), hasWalk adj k u v →
      ∃ p : Fin (k + 1) → V, p ⟨0, by omega⟩ = u ∧ p ⟨k, by omega⟩ = v ∧
        ∀ i : Fin k, adj (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)
  | 0, u, v, h => by
    subst h
    exact ⟨fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩
  | k + 1, u, v, ⟨w, huw, hwk⟩ => by
    obtain ⟨p, hp0, hpk, hsteps⟩ := hasWalk_to_path k w v hwk
    refine ⟨fun i => if h : i.val = 0 then u else p ⟨i.val - 1, by omega⟩, by simp, ?_, ?_⟩
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
      have hidx : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (Nat.add_sub_cancel k 1)
      rw [hidx, hpk]
    · intro i
      by_cases hi : i.val = 0
      · simp only [hi, Nat.zero_add, one_ne_zero, ↓reduceDIte]
        have hidx : (⟨1 - 1, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ := rfl
        rw [hidx, hp0]; exact huw
      · have hne : i.val + 1 ≠ 0 := by omega
        simp only [hi, ↓reduceDIte, hne]
        have hst := hsteps ⟨i.val - 1, by omega⟩
        have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin (k + 1)) = ⟨i.val - 1 + 1, by omega⟩ :=
          Fin.ext (by change i.val + 1 - 1 = i.val - 1 + 1; omega)
        rw [hidx]; exact hst

/-- **Unconditional All-`q` Order Lower Bound (`q + 2 ≤ m`):**
    On `m = q + 1`, chordless `(q + 1)`-cycle coverage forces `D ≅ C_{q+1}`, contradicting `q₀ < q`. -/
theorem PurePSDCriticalObstruction.m_ge_q_add_two {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) : q + 2 ≤ m := by
  let _ := P.decAdj
  have hq3 : 3 ≤ q := P.hq
  have hm_gt : q < m := P.hm
  by_contra hlt
  have hm_eq : m = q + 1 := by omega
  subst hm_eq
  have v0 : Fin (q + 1) := ⟨0, by omega⟩
  obtain ⟨x0, hx0_mem⟩ := P.outN_nonempty v0
  have hv0x0 : P.adj v0 x0 := mem_outN.mp hx0_mem
  obtain ⟨u0, hu0v0, _, hwalk, _⟩ := P.exists_chordless_q_add_one_cycle_of_arc hv0x0
  obtain ⟨p, hp0, hpq, hsteps⟩ := hasWalk_to_path (q - 1) x0 u0 hwalk
  -- Build the directed (q+1)-cycle f : Fin (q + 1) → Fin (q + 1) with f 0 = v0, f (k+1) = p k.
  let f : Fin (q + 1) → Fin (q + 1) := fun i =>
    if h : i.val = 0 then v0 else p ⟨i.val - 1, by omega⟩
  let succF : Fin (q + 1) → Fin (q + 1) := fun i => ⟨(i.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩
  have hf_adj : ∀ i : Fin (q + 1), P.adj (f i) (f (succF i)) := fun i => by
    by_cases hi0 : i.val = 0
    · have hs : (succF i).val = 1 := by dsimp [succF]; rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
      have hf0 : f i = v0 := by simp only [f, hi0, ↓reduceDIte]
      have hf1 : f (succF i) = x0 := by
        have hne : (succF i).val ≠ 0 := by omega
        simp only [f, hne, ↓reduceDIte]
        have hidx : (⟨(succF i).val - 1, by omega⟩ : Fin (q - 1 + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, hp0]
      rw [hf0, hf1]; exact hv0x0
    · by_cases hiq : i.val = q
      · have hs : (succF i).val = 0 := by dsimp [succF]; rw [hiq]; exact Nat.mod_self _
        have hfq : f i = u0 := by
          simp only [f, hi0, ↓reduceDIte]
          have hidx : (⟨i.val - 1, by omega⟩ : Fin (q - 1 + 1)) = ⟨q - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx, hpq]
        have hf0 : f (succF i) = v0 := by simp only [f, hs, ↓reduceDIte]
        rw [hfq, hf0]; exact hu0v0
      · have hne1 : (succF i).val ≠ 0 := by
          dsimp [succF]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hsval : (succF i).val = i.val + 1 := by
          dsimp [succF]; exact Nat.mod_eq_of_lt (by omega)
        simp only [f, hi0, hne1, ↓reduceDIte]
        have hst := hsteps ⟨i.val - 1, by omega⟩
        have hidx : (⟨(succF i).val - 1, by omega⟩ : Fin (q - 1 + 1)) = ⟨i.val - 1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact hst
  -- Walk along the cycle f for any length k!
  have hf_walk : ∀ (k : ℕ) (i : Fin (q + 1)),
      hasWalk P.adj k (f i) (f ⟨(i.val + k) % (q + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro k; induction k with
    | zero =>
      intro i
      have hfin : (⟨(i.val + 0) % (q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (q + 1)) = i := by
        apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
      rw [hfin]; rfl
    | succ k ih =>
      intro i
      refine ⟨f (succF i), hf_adj i, ?_⟩
      have h := ih (succF i)
      have hfin : (⟨((succF i).val + k) % (q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (q + 1)) =
          ⟨(i.val + (k + 1)) % (q + 1), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [succF]
        rw [Nat.mod_add_mod]; congr 1; omega
      rwa [hfin] at h
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
    by_cases hlt' : i.val < j.val
    · have hw := hf_walk (j.val - i.val) i
      have hfin : (⟨(i.val + (j.val - i.val)) % (q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (q + 1)) = j := by
        apply Fin.ext; dsimp; rw [Nat.add_sub_of_le (by omega), Nat.mod_eq_of_lt j.isLt]
      rw [hfin, ← hij] at hw
      exact P.hfree (j.val - i.val) (by omega) (by omega) (f i) hw
    · have hw := hf_walk (i.val - j.val) j
      have hfin : (⟨(j.val + (i.val - j.val)) % (q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (q + 1)) = i := by
        apply Fin.ext; dsimp; rw [Nat.add_sub_of_le (by omega), Nat.mod_eq_of_lt i.isLt]
      rw [hfin, hij] at hw
      exact P.hfree (i.val - j.val) (by omega) (by omega) (f j) hw
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  have hf_iff : ∀ i j : Fin (q + 1), P.adj (f i) (f j) ↔ j = succF i := fun i j => by
    constructor
    · intro hadj
      by_contra hne
      set d : ℕ := (i.val + (q + 1) - j.val) % (q + 1)
      have hd_val : (j.val ≤ i.val → d = i.val - j.val) ∧ (i.val < j.val → d = i.val + (q + 1) - j.val) := by
        constructor
        · intro hji
          have heq : i.val + (q + 1) - j.val = (i.val - j.val) + (q + 1) := by omega
          dsimp only [d]; rw [heq, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
        · intro hij
          dsimp only [d]; exact Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega)
      have hd_pos : 1 ≤ d := by
        by_contra h0; push Not at h0
        have hd0 : d = 0 := by omega
        have hij : i = j := by
          apply Fin.ext
          by_cases hji : j.val ≤ i.val
          · have := hd_val.1 hji; omega
          · have := hd_val.2 (by omega); have := i.isLt; have := j.isLt; omega
        exact isQFree_irrefl (by omega) P.hfree (f i) (hij ▸ hadj)
      have hd_le : d ≤ q - 1 := by
        have hltq : d < q + 1 := Nat.mod_lt _ (by omega)
        by_contra hgt; push Not at hgt
        have hdq : d = q := by omega
        apply hne; apply Fin.ext; dsimp [succF]
        by_cases hji : j.val ≤ i.val
        · have h1 := hd_val.1 hji
          have hiq : i.val = q := by have := i.isLt; omega
          have hj0 : j.val = 0 := by omega
          rw [hiq, hj0, Nat.mod_self]
        · have h2 := hd_val.2 (by omega)
          have hj_eq : j.val = i.val + 1 := by have := i.isLt; have := j.isLt; omega
          rw [← hj_eq]; exact (Nat.mod_eq_of_lt j.isLt).symm
      have hw := hf_walk d j
      have hfin : (⟨(j.val + d) % (q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (q + 1)) = i := by
        apply Fin.ext; dsimp [d]
        have := i.isLt; have := j.isLt
        rw [Nat.add_mod_mod]
        have heq : j.val + (i.val + (q + 1) - j.val) = i.val + (q + 1) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [hfin] at hw
      exact P.hfree (d + 1) (by omega) (by omega) (f i) ⟨f j, hadj, hw⟩
    · intro h; rw [h]; exact hf_adj i
  -- Pull back w along f and apply normUsqShift_cycle_q_plus_one!
  let C : Fin (q + 1) → Fin (q + 1) → Prop := fun i j => j = succF i
  let wf : Fin (q + 1) → ℝ := fun i => P.w (f i)
  set s : ℝ := (q : ℝ) * (∑ u : Fin (q + 1), matVec (adjMat P.adj) P.w u) / (((q + 1 : ℕ) : ℝ) - 1)
  have hcyc_nn : 0 ≤ normUsqShift q C wf s := normUsqShift_cycle_q_plus_one (by omega) wf s
  have hout_eq : ∀ i : Fin (q + 1), (∑ j ∈ outN C i, wf j) = ∑ v ∈ outN P.adj (f i), P.w v := fun i => by
    refine Finset.sum_bij (fun j _ => f j)
      (fun j hj => (mem_outN (adj := P.adj)).mpr ((hf_iff i j).mpr ((mem_outN (adj := C)).mp hj)))
      (fun _ _ _ _ h => hf_inj h)
      (fun v hv => by
        obtain ⟨j, rfl⟩ := hf_bij.2 v
        exact ⟨j, (mem_outN (adj := C)).mpr ((hf_iff i j).mp ((mem_outN (adj := P.adj)).mp hv)), rfl⟩)
      (fun _ _ => rfl)
  have hnorm_eq : normUsqShift q C wf s = normUsqShift q P.adj P.w s := by
    unfold normUsqShift
    have h1 : ∑ i : Fin (q + 1), (s - (q : ℝ) * ∑ j ∈ outN C i, wf j) ^ 2 =
        ∑ u : Fin (q + 1), (s - (q : ℝ) * ∑ v ∈ outN P.adj u, P.w v) ^ 2 := by
      simp_rw [hout_eq]
      exact Fintype.sum_bijective f hf_bij _ _ (fun _ => rfl)
    have h2 : ∑ i : Fin (q + 1), wf i = ∑ u : Fin (q + 1), P.w u :=
      Fintype.sum_bijective f hf_bij _ _ (fun _ => rfl)
    have h3 : ∑ i : Fin (q + 1), (wf i) ^ 2 = ∑ u : Fin (q + 1), (P.w u) ^ 2 :=
      Fintype.sum_bijective f hf_bij _ _ (fun _ => rfl)
    rw [h1, h2, h3]
  have hmSub_nn : 0 ≤ mSubMatFormR (adjMat P.adj) (q : ℝ) P.w := by
    have h1 : normUsqShift q P.adj P.w s = mSubMatFormR (adjMat P.adj) (q : ℝ) P.w := by
      rw [normUsqShift_eq_normUsqShiftR, normUsqShiftR_eq_normUsqShiftMat,
        normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; omega)]
      rw [Fintype.card_fin]; simp [s]
    linarith
  have hmSub_q0_zero : mSubMatFormR (adjMat P.adj) P.q₀ P.w = 0 := by
    have hz := P.hzero
    rw [normUsqShiftR_eq_normUsqShiftMat,
      normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; omega)] at hz
    have hq_sum : ((q + 1 : ℕ) : ℝ) - 1 ≠ 0 := by
      have : (4 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ q + 1)
      linarith
    have htsum : P.t = P.q₀ * (∑ u : Fin (q + 1), matVec (adjMat P.adj) P.w u) / (((q + 1 : ℕ) : ℝ) - 1) := by
      have hsr : ∑ u : Fin (q + 1), P.r u =
          ((q + 1 : ℕ) : ℝ) * P.t - P.q₀ * ∑ u : Fin (q + 1), matVec (adjMat P.adj) P.w u := by
        simp_rw [P.hr_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      rw [eq_div_iff hq_sum]; linarith [P.hr_sum]
    rw [Fintype.card_fin, htsum, sub_self, zero_pow (by decide), mul_zero, add_zero] at hz
    exact hz
  have hdec := P.mSubMatFormR_q_eq_decomp P.w
  dsimp only at hdec
  rw [hmSub_q0_zero, mul_zero, zero_sub, P.hw_sum, one_pow] at hdec
  have h1mw2 : 0 < 1 - ∑ u : Fin (q + 1), (P.w u) ^ 2 :=
    EllipsoidSpectral.one_sub_sum_sq_pos (by omega) P.w P.hw_pos P.hw_sum
  have hγ_pos : 0 < (q : ℝ) ^ 2 / P.q₀ ^ 2 - 1 := by
    have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
    have hlt : P.q₀ ^ 2 < (q : ℝ) ^ 2 := by nlinarith [P.hq₀_lt]
    rw [sub_pos, one_lt_div (sq_pos_of_pos hq₀_pos)]; exact hlt
  nlinarith

/-- **Theorem C1 (Universal Sign-Change PSD Theorem on Every `PurePSDCriticalCore q m`):**
    Any vector `x : Fin m → ℝ` with `xᵀ M̃_{Φ_q}(D) x < 0` has strictly constant sign
    (`(∀ u, 0 < x u) ∨ (∀ u, x u < 0)`). -/
theorem PurePSDCriticalCore.neg_quad_strict_sign {q m : ℕ}
    (P : PurePSDCriticalCore q m) (x : Fin m → ℝ)
    (hx_neg : let _ := P.decAdj; mSubMatFormR (adjMat P.adj) (q : ℝ) x < 0) :
    (∀ u : Fin m, 0 < x u) ∨ (∀ u : Fin m, x u < 0) := by
  let _ := P.decAdj
  dsimp only at hx_neg
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < q)
  set c : ℝ := (q : ℝ) ^ 2 / P.q₀ ^ 2
  set γ : ℝ := c - 1
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos hq_pos) (sq_pos_of_pos hq₀_pos)
  have hγ_pos : 0 < γ := by
    dsimp [γ, c]; rw [sub_pos, one_lt_div (sq_pos_of_pos hq₀_pos)]; nlinarith [P.hq₀_lt]
  have hMq0_nn : ∀ z : Fin m → ℝ, 0 ≤ mSubMatFormR (adjMat P.adj) P.q₀ z := fun z => by
    set s : ℝ := P.q₀ * (∑ u : Fin m, matVec (adjMat P.adj) z u) / ((m : ℝ) - 1)
    have h1 := P.hPSD z s
    rw [normUsqShiftR_eq_normUsqShiftMat,
      normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; omega)] at h1
    rw [Fintype.card_fin] at h1; simp only [s, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h1
    exact h1
  -- Homogeneity of mSubMatFormR
  have hhom : ∀ (a : ℝ) (z : Fin m → ℝ),
      mSubMatFormR (adjMat P.adj) (q : ℝ) (fun u => a * z u) = a ^ 2 * mSubMatFormR (adjMat P.adj) (q : ℝ) z := fun a z => by
    unfold mSubMatFormR
    have hmv : ∀ u, matVec (adjMat P.adj) (fun v => a * z v) u = a * matVec (adjMat P.adj) z u := fun u => by
      unfold matVec; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    simp_rw [hmv, mul_pow, ← Finset.mul_sum]; ring
  -- Step 1: ∑ x ≠ 0!
  have hsum_ne : ∑ u : Fin m, x u ≠ 0 := by
    intro h0
    have hdec := P.mSubMatFormR_q_eq_decomp x
    dsimp only at hdec
    rw [h0, zero_pow (by decide), zero_sub, mul_neg, sub_neg_eq_add] at hdec
    have h1 : 0 ≤ c * mSubMatFormR (adjMat P.adj) P.q₀ x := mul_nonneg hc_pos.le (hMq0_nn x)
    have h2 : 0 ≤ γ * ∑ u : Fin m, (x u) ^ 2 := mul_nonneg hγ_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  -- Helper: if ∑ z = 1 and M̃_q[z] < 0, then ∀ u, 0 < z u!
  have hmain : ∀ z : Fin m → ℝ, (∑ u : Fin m, z u = 1) → mSubMatFormR (adjMat P.adj) (q : ℝ) z < 0 →
      ∀ u : Fin m, 0 < z u := by
    intro z hz1 hz_neg
    by_contra hnot; push Not at hnot
    obtain ⟨v_bad, hv_bad⟩ := hnot
    -- Convex segment y(θ) = (1 - θ) w + θ z hits boundary at θ* ∈ (0, 1]!
    let S : Finset (Fin m) := Finset.univ.filter (fun u => z u < P.w u)
    have hS_ne : S.Nonempty := ⟨v_bad, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [P.hw_pos v_bad]⟩⟩
    let θf : Fin m → ℝ := fun u => P.w u / (P.w u - z u)
    obtain ⟨v₀, hv₀_S, hv₀_min⟩ := Finset.exists_min_image S θf hS_ne
    have hv₀_lt : z v₀ < P.w v₀ := (Finset.mem_filter.mp hv₀_S).2
    set θ₀ : ℝ := θf v₀
    have hθ₀_pos : 0 < θ₀ := div_pos (P.hw_pos v₀) (by linarith)
    have hθ₀_le1 : θ₀ ≤ 1 := by
      have hvbad_S : v_bad ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [P.hw_pos v_bad]⟩
      have h1 : θ₀ ≤ θf v_bad := hv₀_min v_bad hvbad_S
      have h2 : θf v_bad ≤ 1 := (div_le_one (by linarith [P.hw_pos v_bad])).mpr (by linarith)
      linarith
    let y : Fin m → ℝ := fun u => (1 - θ₀) * P.w u + θ₀ * z u
    have hy_sum : ∑ u : Fin m, y u = 1 := by
      dsimp only [y]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.hw_sum, hz1]; ring
    have hy_v0 : y v₀ = 0 := by
      dsimp only [y, θ₀, θf]; have hne : P.w v₀ - z v₀ ≠ 0 := by linarith
      field_simp [hne]; ring
    have hy_nn : ∀ u : Fin m, 0 ≤ y u := fun u => by
      dsimp only [y]
      by_cases hu : z u < P.w u
      · have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        have hle : θ₀ ≤ P.w u / (P.w u - z u) := hv₀_min u huS
        have hmul := (le_div_iff₀ (by linarith : 0 < P.w u - z u)).mp hle
        linarith
      · push Not at hu; nlinarith [P.hw_pos u]
    -- Exact convexity of P_quad(u) = c * M̃_{q₀}[u] + γ * ‖u‖²!
    let Pq : (Fin m → ℝ) → ℝ := fun u => c * mSubMatFormR (adjMat P.adj) P.q₀ u + γ * ∑ i : Fin m, (u i) ^ 2
    have hPq_conv : Pq y ≤ (1 - θ₀) * Pq P.w + θ₀ * Pq z := by
      have hident : (1 - θ₀) * Pq P.w + θ₀ * Pq z - Pq y = θ₀ * (1 - θ₀) * Pq (fun u => z u - P.w u) := by
        dsimp only [Pq, y]; unfold mSubMatFormR
        have hmv_y : ∀ u, matVec (adjMat P.adj) (fun v => (1 - θ₀) * P.w v + θ₀ * z v) u =
            (1 - θ₀) * matVec (adjMat P.adj) P.w u + θ₀ * matVec (adjMat P.adj) z u := fun u => by
          unfold matVec
          have ht : ∀ v, adjMat P.adj u v * ((1 - θ₀) * P.w v + θ₀ * z v) =
              (1 - θ₀) * (adjMat P.adj u v * P.w v) + θ₀ * (adjMat P.adj u v * z v) := fun v => by ring
          simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hmv_d : ∀ u, matVec (adjMat P.adj) (fun v => z v - P.w v) u =
            matVec (adjMat P.adj) z u - matVec (adjMat P.adj) P.w u := fun u => by
          unfold matVec; simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hsq_lin : ∀ a b : ℝ, (1 - θ₀) * a ^ 2 + θ₀ * b ^ 2 - ((1 - θ₀) * a + θ₀ * b) ^ 2 =
            θ₀ * (1 - θ₀) * (b - a) ^ 2 := fun a b => by ring
        have h1 : (1 - θ₀) * (∑ u, (matVec (adjMat P.adj) P.w u) ^ 2) +
            θ₀ * (∑ u, (matVec (adjMat P.adj) z u) ^ 2) -
            ∑ u, (matVec (adjMat P.adj) (fun v => (1 - θ₀) * P.w v + θ₀ * z v) u) ^ 2 =
            θ₀ * (1 - θ₀) * ∑ u, (matVec (adjMat P.adj) (fun v => z v - P.w v) u) ^ 2 := by
          simp_rw [hmv_y, hmv_d, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => by ring
        have h2 : (1 - θ₀) * (∑ u, (P.w u) ^ 2) + θ₀ * (∑ u, (z u) ^ 2) -
            ∑ u, ((1 - θ₀) * P.w u + θ₀ * z u) ^ 2 =
            θ₀ * (1 - θ₀) * ∑ u, (z u - P.w u) ^ 2 := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => by ring
        have h3 : ∑ u, matVec (adjMat P.adj) (fun v => (1 - θ₀) * P.w v + θ₀ * z v) u =
            (1 - θ₀) * (∑ u, matVec (adjMat P.adj) P.w u) + θ₀ * (∑ u, matVec (adjMat P.adj) z u) := by
          simp_rw [hmv_y, Finset.sum_add_distrib, ← Finset.mul_sum]
        have h4 : ∑ u, matVec (adjMat P.adj) (fun v => z v - P.w v) u =
            (∑ u, matVec (adjMat P.adj) z u) - (∑ u, matVec (adjMat P.adj) P.w u) := by
          simp_rw [hmv_d, Finset.sum_sub_distrib]
        have h5 : ∑ u, (z u - P.w u) = 0 := by rw [Finset.sum_sub_distrib, hz1, P.hw_sum, sub_self]
        rw [h3, h4, h5, P.hw_sum, hz1, hy_sum]
        have hhm1 : ((Fintype.card (Fin m) : ℝ) - 1) ≠ 0 := by
          rw [Fintype.card_fin]; have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
          linarith
        have hsqA := hsq_lin (∑ u, matVec (adjMat P.adj) P.w u) (∑ u, matVec (adjMat P.adj) z u)
        -- Combine h1, h2, hsqA linearly!
        linear_combination
          c * P.q₀ ^ 2 * h1 -
          (c * P.q₀ ^ 2 / ((Fintype.card (Fin m) : ℝ) - 1)) * hsqA +
          (γ - c) * h2
      have hPq_nn : 0 ≤ Pq (fun u => z u - P.w u) :=
        add_nonneg (mul_nonneg hc_pos.le (hMq0_nn _)) (mul_nonneg hγ_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hprod_nn : 0 ≤ θ₀ * (1 - θ₀) * Pq (fun u => z u - P.w u) :=
        mul_nonneg (mul_nonneg hθ₀_pos.le (by linarith)) hPq_nn
      linarith
    have hMq_y_eq : mSubMatFormR (adjMat P.adj) (q : ℝ) y = Pq y - γ := by
      have h := P.mSubMatFormR_q_eq_decomp y; dsimp only at h; rw [hy_sum, one_pow] at h; dsimp [Pq, c, γ] at h ⊢; linarith
    have hMq_w_eq : mSubMatFormR (adjMat P.adj) (q : ℝ) P.w = Pq P.w - γ := by
      have h := P.mSubMatFormR_q_eq_decomp P.w; dsimp only at h; rw [P.hw_sum, one_pow] at h; dsimp [Pq, c, γ] at h ⊢; linarith
    have hMq_z_eq : mSubMatFormR (adjMat P.adj) (q : ℝ) z = Pq z - γ := by
      have h := P.mSubMatFormR_q_eq_decomp z; dsimp only at h; rw [hz1, one_pow] at h; dsimp [Pq, c, γ] at h ⊢; linarith
    have hMq_w_neg : mSubMatFormR (adjMat P.adj) (q : ℝ) P.w < 0 := by
      have hdec := P.mSubMatFormR_q_eq_decomp P.w
      dsimp only at hdec
      have hmSub_q0 : mSubMatFormR (adjMat P.adj) P.q₀ P.w = 0 := by
        have hz := P.hzero
        rw [normUsqShiftR_eq_normUsqShiftMat,
          normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; omega)] at hz
        have hm1_ne : (m : ℝ) - 1 ≠ 0 := by have : (4 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hm4); linarith
        have htsum : P.t = P.q₀ * (∑ u : Fin m, matVec (adjMat P.adj) P.w u) / ((m : ℝ) - 1) := by
          have hsr : ∑ u : Fin m, P.r u = (m : ℝ) * P.t - P.q₀ * ∑ u : Fin m, matVec (adjMat P.adj) P.w u := by
            simp_rw [P.hr_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          rw [eq_div_iff hm1_ne]; linarith [P.hr_sum]
        rw [Fintype.card_fin, htsum, sub_self, zero_pow (by decide), mul_zero, add_zero] at hz
        exact hz
      rw [hmSub_q0, mul_zero, zero_sub, P.hw_sum, one_pow] at hdec
      have h1mw2 := EllipsoidSpectral.one_sub_sum_sq_pos (by omega) P.w P.hw_pos P.hw_sum
      nlinarith
    have hy_neg : mSubMatFormR (adjMat P.adj) (q : ℝ) y < 0 := by nlinarith
    -- Contradict P.hIH_frac (m - 1) on D - v₀!
    let Vsub := {u : Fin m // u ≠ v₀}
    have hcard_sub : Fintype.card Vsub = m - 1 := by simp [Vsub]
    let adjSub : Vsub → Vsub → Prop := fun a b => P.adj a.1 b.1
    let _ : DecidableRel adjSub := fun a b => P.decAdj a.1 b.1
    let ysub : Vsub → ℝ := fun a => y a.1
    have hsum_bij : ∀ f : Fin m → ℝ, ∑ a : Vsub, f a.1 = ∑ u ∈ Finset.univ.erase v₀, f u := fun f =>
      Finset.sum_bij (fun a _ => a.1)
        (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun u hu => ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hysub_sum : ∑ a : Vsub, ysub a = 1 := by
      rw [hsum_bij y]
      have hsp := Finset.add_sum_erase Finset.univ y (Finset.mem_univ v₀)
      linarith [hy_v0, hy_sum]
    have hnn_sub : 0 ≤ mSubMatForm (adjMat adjSub) q ysub :=
      mSubFracCopos_transport (P.hIH_frac (m - 1) (by omega) (by omega)) hcard_sub
        adjSub (isQFree_subtype P.hfree _) (adjMat adjSub)
        (fun a b => ⟨by unfold adjMat; split_ifs <;> norm_num, le_rfl⟩)
        ysub (fun a => hy_nn a.1) hysub_sum
    set sstar : ℝ := (q : ℝ) * (∑ u : Fin m, matVec (adjMat P.adj) y u) / ((m : ℝ) - 1)
    have hshift_nn : 0 ≤ normUsqShiftR (q : ℝ) adjSub ysub sstar := by
      rw [normUsqShiftR_eq_normUsqShiftMat]
      have hle := mSubMatFormR_le_normUsqShiftMat (by omega) (q : ℝ) (adjMat adjSub) ysub sstar
      rw [← mSubMatFormR_eq_mSubMatForm] at hnn_sub
      linarith
    -- Compare normUsqShiftR q adjSub ysub sstar ≤ normUsqShiftR q P.adj y sstar = mSubMatFormR q y!
    have hle_full : normUsqShiftR (q : ℝ) adjSub ysub sstar ≤ normUsqShiftR (q : ℝ) P.adj y sstar := by
      unfold normUsqShiftR
      have hout_y : ∀ a : Vsub, ∑ b ∈ outN adjSub a, ysub b = ∑ z ∈ outN P.adj a.1, y z := fun a => by
        rw [sum_outN_eq adjSub a ysub, sum_outN_eq P.adj a.1 y]
        rw [hsum_bij (fun z => if P.adj a.1 z then y z else 0)]
        have hsp := Finset.add_sum_erase Finset.univ (fun z => if P.adj a.1 z then y z else 0) (Finset.mem_univ v₀)
        have hv0_term : (if P.adj a.1 v₀ then y v₀ else 0) = 0 := by simp [hy_v0]
        linarith
      have hsq_le : ∑ a : Vsub, (sstar - (q : ℝ) * ∑ b ∈ outN adjSub a, ysub b) ^ 2 ≤
          ∑ u : Fin m, (sstar - (q : ℝ) * ∑ z ∈ outN P.adj u, y z) ^ 2 := by
        simp_rw [hout_y]
        rw [hsum_bij (fun u => (sstar - (q : ℝ) * ∑ z ∈ outN P.adj u, y z) ^ 2)]
        have hsp := Finset.add_sum_erase Finset.univ
          (fun u => (sstar - (q : ℝ) * ∑ z ∈ outN P.adj u, y z) ^ 2) (Finset.mem_univ v₀)
        linarith [sq_nonneg (sstar - (q : ℝ) * ∑ z ∈ outN P.adj v₀, y z)]
      have hy2_eq : ∑ a : Vsub, (ysub a) ^ 2 = ∑ u : Fin m, (y u) ^ 2 := by
        rw [hsum_bij (fun u => (y u) ^ 2)]
        have hsp := Finset.add_sum_erase Finset.univ (fun u => (y u) ^ 2) (Finset.mem_univ v₀)
        have h0 : (y v₀) ^ 2 = 0 := by rw [hy_v0]; ring
        linarith
      rw [hysub_sum, hy_sum, hy2_eq]; linarith
    have hfull_eq : normUsqShiftR (q : ℝ) P.adj y sstar = mSubMatFormR (adjMat P.adj) (q : ℝ) y := by
      rw [normUsqShiftR_eq_normUsqShiftMat,
        normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; omega)]
      rw [Fintype.card_fin]; simp [sstar]
    linarith
  rcases lt_or_gt_of_ne hsum_ne with hlt | hgt
  · right; intro u
    set S : ℝ := ∑ i : Fin m, x i
    let z : Fin m → ℝ := fun i => x i / S
    have hz1 : ∑ i : Fin m, z i = 1 := by dsimp [z]; rw [← Finset.sum_div, div_self hsum_ne]
    have hz_neg : mSubMatFormR (adjMat P.adj) (q : ℝ) z < 0 := by
      have h1 : z = fun i => (1 / S) * x i := funext fun i => by dsimp [z]; ring
      rw [h1, hhom]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (one_div_ne_zero hsum_ne)) hx_neg
    have hzu : 0 < x u / S := hmain z hz1 hz_neg u
    have hmul := mul_neg_of_pos_of_neg hzu hlt
    rw [div_mul_cancel₀ _ hsum_ne] at hmul; exact hmul
  · left; intro u
    set S : ℝ := ∑ i : Fin m, x i
    let z : Fin m → ℝ := fun i => x i / S
    have hz1 : ∑ i : Fin m, z i = 1 := by dsimp [z]; rw [← Finset.sum_div, div_self hsum_ne]
    have hz_neg : mSubMatFormR (adjMat P.adj) (q : ℝ) z < 0 := by
      have h1 : z = fun i => (1 / S) * x i := funext fun i => by dsimp [z]; ring
      rw [h1, hhom]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos (one_div_pos.mpr hgt)) hx_neg
    have hzu : 0 < x u / S := hmain z hz1 hz_neg u
    have hmul := mul_pos hzu hgt
    rw [div_mul_cancel₀ _ hsum_ne] at hmul; exact hmul

/-- **Theorem C1 (Universal Sign-Change PSD Theorem on Every `PurePSDCriticalObstruction q m`):** -/
theorem PurePSDCriticalObstruction.neg_quad_strict_sign {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (x : Fin m → ℝ)
    (hx_neg : let _ := P.decAdj; mSubMatFormR (adjMat P.adj) (q : ℝ) x < 0) :
    (∀ u : Fin m, 0 < x u) ∨ (∀ u : Fin m, x u < 0) :=
  P.toPurePSDCriticalCore.neg_quad_strict_sign x hx_neg

/-- **Corollary C1a (Pure-PSD Proper Principal Submatrices of `M̃_{Φ_q}(D)` on `PurePSDCriticalCore`):** -/
theorem PurePSDCriticalCore.proper_submatrix_PSD {q m : ℕ}
    (P : PurePSDCriticalCore q m) (v : Fin m) (x : Fin m → ℝ) (hxv : x v = 0) :
    let _ := P.decAdj
    0 ≤ mSubMatFormR (adjMat P.adj) (q : ℝ) x := by
  let _ := P.decAdj
  dsimp only
  by_contra hlt; push Not at hlt
  rcases P.neg_quad_strict_sign x hlt with hpos | hneg
  · linarith [hpos v]
  · linarith [hneg v]

/-- **Corollary C1a (Pure-PSD Proper Principal Submatrices of `M̃_{Φ_q}(D)` — ALL `q ≥ 3`):**
    On every `PurePSDCriticalObstruction q m`, EVERY `(m - 1) × (m - 1)` principal submatrix of
    `M̃_{Φ_q}(D)` (not just copositive or SPN!) is PURELY positive semidefinite on all of `ℝ^{m-1}`! -/
theorem PurePSDCriticalObstruction.proper_submatrix_PSD {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (v : Fin m) (x : Fin m → ℝ) (hxv : x v = 0) :
    let _ := P.decAdj
    0 ≤ mSubMatFormR (adjMat P.adj) (q : ℝ) x :=
  P.toPurePSDCriticalCore.proper_submatrix_PSD v x hxv

/-- **Corollary C1b (Reverse Pure-PSD Proper Principal Submatrices via `P.rev`):** -/
theorem PurePSDCriticalObstruction.proper_submatrix_PSD_rev {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (v : Fin m) (x : Fin m → ℝ) (hxv : x v = 0) :
    let _ := P.decAdj
    0 ≤ mSubMatFormR (adjMat (revAdj P.adj)) (q : ℝ) x :=
  P.rev.proper_submatrix_PSD v x hxv

/-- **Corollary C1c (Exact `2 × 2` Principal-Minor Bound on Common In-Neighborhoods, ALL `q ≥ 3`):** -/
theorem PurePSDCriticalObstruction.pair_minor_nonneg {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) {u v : Fin m} (huv : u ≠ v) :
    let _ := P.decAdj
    let du : ℝ := ((inN P.adj u).card : ℝ)
    let dv : ℝ := ((inN P.adj v).card : ℝ)
    let cuv : ℝ := (((inN P.adj u ∩ inN P.adj v).card : ℝ))
    ((q : ℝ) ^ 2 * (cuv - du * dv / ((m : ℝ) - 1)) + 1) ^ 2 ≤
      (q : ℝ) ^ 4 * (du * ((m : ℝ) - 1 - du) * dv * ((m : ℝ) - 1 - dv)) / ((m : ℝ) - 1) ^ 2 := by
  let _ := P.decAdj
  dsimp only
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    linarith
  -- Pick a third vertex z ∉ {u, v} (exists since m ≥ 4)!
  have hex_z : ∃ z : Fin m, z ≠ u ∧ z ≠ v := by
    have hc : ({u, v} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
    have hne : (Finset.univ \ ({u, v} : Finset (Fin m))).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨z, hz⟩ := hne
    have hnot := (Finset.mem_sdiff.mp hz).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact ⟨z, hnot.1, hnot.2⟩
  obtain ⟨z, hzu, hzv⟩ := hex_z
  set du : ℝ := ((inN P.adj u).card : ℝ)
  set dv : ℝ := ((inN P.adj v).card : ℝ)
  set cuv : ℝ := ((inN P.adj u ∩ inN P.adj v).card : ℝ)
  set A_uu : ℝ := (q : ℝ) ^ 2 * (du - du ^ 2 / ((m : ℝ) - 1))
  set A_vv : ℝ := (q : ℝ) ^ 2 * (dv - dv ^ 2 / ((m : ℝ) - 1))
  set A_uv : ℝ := (q : ℝ) ^ 2 * (cuv - du * dv / ((m : ℝ) - 1)) + 1
  have hquad_ab : ∀ a b : ℝ, 0 ≤ A_uu * a ^ 2 + 2 * A_uv * a * b + A_vv * b ^ 2 := by
    intro a b
    let x : Fin m → ℝ := fun k => (if k = u then a else 0) + (if k = v then b else 0)
    have hxz : x z = 0 := by simp [x, hzu, hzv]
    have hpsd := P.proper_submatrix_PSD z x hxz
    dsimp only at hpsd
    have hmv : ∀ k : Fin m, matVec (adjMat P.adj) x k =
        a * adjMat P.adj k u + b * adjMat P.adj k v := fun k => by
      unfold matVec
      have h1 : ∀ j, adjMat P.adj k j * x j =
          (if j = u then a * adjMat P.adj k u else 0) + (if j = v then b * adjMat P.adj k v else 0) := fun j => by
        dsimp [x]
        by_cases hju : j = u
        · subst hju; simp [huv]; ring
        · by_cases hjv : j = v
          · subst hjv; simp [huv.symm]; ring
          · simp [hju, hjv]
      simp_rw [h1, Finset.sum_add_distrib]; simp
    have hsum_A : ∑ k : Fin m, matVec (adjMat P.adj) x k = a * du + b * dv := by
      simp_rw [hmv, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hdu : ∑ k : Fin m, adjMat P.adj k u = du := by
        dsimp [du, inN, adjMat]; rw [Finset.sum_boole]
      have hdv : ∑ k : Fin m, adjMat P.adj k v = dv := by
        dsimp [dv, inN, adjMat]; rw [Finset.sum_boole]
      rw [hdu, hdv]
    have hsum_A2 : ∑ k : Fin m, (matVec (adjMat P.adj) x k) ^ 2 =
        a ^ 2 * du + 2 * a * b * cuv + b ^ 2 * dv := by
      have ht : ∀ k : Fin m, (matVec (adjMat P.adj) x k) ^ 2 =
          a ^ 2 * (adjMat P.adj k u) ^ 2 + (2 * a * b) * (adjMat P.adj k u * adjMat P.adj k v) +
          b ^ 2 * (adjMat P.adj k v) ^ 2 := fun k => by rw [hmv k]; ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hdu2 : ∑ k : Fin m, (adjMat P.adj k u) ^ 2 = du := by
        have h1 : ∀ k, (adjMat P.adj k u) ^ 2 = if P.adj k u then (1 : ℝ) else 0 := fun k => by
          unfold adjMat; split_ifs <;> norm_num
        simp_rw [h1, Finset.sum_boole]; rfl
      have hdv2 : ∑ k : Fin m, (adjMat P.adj k v) ^ 2 = dv := by
        have h1 : ∀ k, (adjMat P.adj k v) ^ 2 = if P.adj k v then (1 : ℝ) else 0 := fun k => by
          unfold adjMat; split_ifs <;> norm_num
        simp_rw [h1, Finset.sum_boole]; rfl
      have hcuv_eq : ∑ k : Fin m, adjMat P.adj k u * adjMat P.adj k v = cuv := by
        have h1 : ∀ k, adjMat P.adj k u * adjMat P.adj k v =
            if k ∈ inN P.adj u ∩ inN P.adj v then (1 : ℝ) else 0 := fun k => by
          unfold adjMat; simp only [Finset.mem_inter, mem_inN]
          by_cases h1 : P.adj k u <;> by_cases h2 : P.adj k v <;> simp [h1, h2]
        simp_rw [h1, Finset.sum_boole]; dsimp only [cuv]; congr 2; ext k; simp
      rw [hdu2, hdv2, hcuv_eq]
    have hsum_x : ∑ k : Fin m, x k = a + b := by
      dsimp [x]; rw [Finset.sum_add_distrib]; simp
    have hsum_x2 : ∑ k : Fin m, (x k) ^ 2 = a ^ 2 + b ^ 2 := by
      have ht : ∀ k : Fin m, (x k) ^ 2 = (if k = u then a ^ 2 else 0) + (if k = v then b ^ 2 else 0) := fun k => by
        dsimp [x]
        by_cases hku : k = u
        · subst hku; simp [huv]
        · by_cases hkv : k = v
          · subst hkv; simp [huv.symm]
          · simp [hku, hkv]
      simp_rw [ht, Finset.sum_add_distrib]; simp
    unfold mSubMatFormR at hpsd
    rw [Fintype.card_fin, hsum_A, hsum_A2, hsum_x, hsum_x2] at hpsd
    have heq : (q : ℝ) ^ 2 * ((a ^ 2 * du + 2 * a * b * cuv + b ^ 2 * dv) -
        (a * du + b * dv) ^ 2 / ((m : ℝ) - 1)) + ((a + b) ^ 2 - (a ^ 2 + b ^ 2)) =
        A_uu * a ^ 2 + 2 * A_uv * a * b + A_vv * b ^ 2 := by
      dsimp only [A_uu, A_vv, A_uv]; field_simp [hm1_pos.ne']; ring
    linarith
  have hdisc : A_uv ^ 2 ≤ A_uu * A_vv := by
    by_cases hu0 : A_uu = 0
    · have hlin : ∀ a : ℝ, 0 ≤ 2 * A_uv * a + A_vv := fun a => by
        have := hquad_ab a 1; rw [hu0] at this; linarith
      have huv0 : A_uv = 0 := by
        by_contra hne
        have h := hlin (-(A_vv + 1) / (2 * A_uv))
        have hmul : 2 * A_uv * (-(A_vv + 1) / (2 * A_uv)) = -(A_vv + 1) := by field_simp [hne]
        linarith
      rw [hu0, huv0]; norm_num
    · have hu_nn : 0 ≤ A_uu := by have := hquad_ab 1 0; linarith
      have hu_pos : 0 < A_uu := lt_of_le_of_ne hu_nn (Ne.symm hu0)
      have h := hquad_ab (-A_uv) A_uu
      have hfac : A_uu * (-A_uv) ^ 2 + 2 * A_uv * (-A_uv) * A_uu + A_vv * A_uu ^ 2 =
          A_uu * (A_uu * A_vv - A_uv ^ 2) := by ring
      rw [hfac] at h; nlinarith
  have hrhs_eq : A_uu * A_vv =
      (q : ℝ) ^ 4 * (du * ((m : ℝ) - 1 - du) * dv * ((m : ℝ) - 1 - dv)) / ((m : ℝ) - 1) ^ 2 := by
    dsimp only [A_uu, A_vv]; field_simp [hm1_pos.ne']
  linarith

/-- **Nullspace Shift Invariance of `Φ_{q₀}(D, ·, ·)` at `(w, t)`:** -/
private lemma PurePSDCriticalCore.normUsqShiftR_shift_w {q m : ℕ}
    (P : PurePSDCriticalCore q m) (lam : ℝ) (z : Fin m → ℝ) (s : ℝ) :
    let _ := P.decAdj
    normUsqShiftR P.q₀ P.adj (fun u => lam * P.w u - z u) (lam * P.t - s) =
      normUsqShiftR P.q₀ P.adj z s := by
  let _ := P.decAdj
  -- Expand Φ_{q₀}(a w + z, a t + s) = a² Φ(w, t) + 2 a B(w,t; z,s) + Φ(z, s) ≥ 0!
  let B : ℝ := (∑ u : Fin m, (P.t - P.q₀ * ∑ v ∈ outN P.adj u, P.w v) *
      (s - P.q₀ * ∑ v ∈ outN P.adj u, z v)) - P.t * s +
      (∑ u : Fin m, P.w u) * (∑ u : Fin m, z u) - ∑ u : Fin m, P.w u * z u
  have hexp : ∀ a : ℝ, normUsqShiftR P.q₀ P.adj (fun u => a * P.w u + z u) (a * P.t + s) =
      a ^ 2 * normUsqShiftR P.q₀ P.adj P.w P.t + 2 * a * B + normUsqShiftR P.q₀ P.adj z s := fun a => by
    unfold normUsqShiftR
    have h1 : ∀ u : Fin m, (a * P.t + s - P.q₀ * ∑ v ∈ outN P.adj u, (a * P.w v + z v)) ^ 2 =
        a ^ 2 * (P.t - P.q₀ * ∑ v ∈ outN P.adj u, P.w v) ^ 2 +
        (2 * a) * ((P.t - P.q₀ * ∑ v ∈ outN P.adj u, P.w v) * (s - P.q₀ * ∑ v ∈ outN P.adj u, z v)) +
        (s - P.q₀ * ∑ v ∈ outN P.adj u, z v) ^ 2 := fun u => by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h3 : ∑ u : Fin m, (a * P.w u + z u) ^ 2 =
        a ^ 2 * (∑ u : Fin m, (P.w u) ^ 2) + 2 * a * (∑ u : Fin m, P.w u * z u) +
        ∑ u : Fin m, (z u) ^ 2 := by
      have ht : ∀ u, (a * P.w u + z u) ^ 2 = a ^ 2 * (P.w u) ^ 2 + (2 * a) * (P.w u * z u) + (z u) ^ 2 :=
        fun u => by ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h3]; dsimp only [B]; ring
  have hB0 : B = 0 := by
    by_contra hne
    have h := P.hPSD (fun u => (-(normUsqShiftR P.q₀ P.adj z s + 1) / (2 * B)) * P.w u + z u)
      ((-(normUsqShiftR P.q₀ P.adj z s + 1) / (2 * B)) * P.t + s)
    rw [hexp, P.hzero, mul_zero, zero_add] at h
    have hmul : 2 * (-(normUsqShiftR P.q₀ P.adj z s + 1) / (2 * B)) * B =
        -(normUsqShiftR P.q₀ P.adj z s + 1) := by field_simp [hne]
    linarith
  have h1 := hexp (-lam)
  rw [P.hzero, hB0] at h1
  have hneg : normUsqShiftR P.q₀ P.adj (fun u => lam * P.w u - z u) (lam * P.t - s) =
      normUsqShiftR P.q₀ P.adj (fun u => (-lam) * P.w u + z u) ((-lam) * P.t + s) := by
    have hsm := normUsqShiftR_smul P.q₀ P.adj (-1) (fun u => (-lam) * P.w u + z u) ((-lam) * P.t + s)
    have hf : (fun u => (-1 : ℝ) * ((-lam) * P.w u + z u)) = fun u => lam * P.w u - z u := funext fun u => by ring
    have ht : (-1 : ℝ) * ((-lam) * P.t + s) = lam * P.t - s := by ring
    rw [hf, ht] at hsm; linarith
  linarith

/-- **Theorem C3 (Generalized All-Vector One-Vertex Deletion Master Inequality — ALL `q ≥ 3`, ALL `z ∈ ℝ^m`):**
    For EVERY vector `z : Fin m → ℝ` with `v* ∈ argmax_u (z u / w u)`, `λ = z v* / w v*`,
    `x = λ w - z ≥ 0`, and EVERY `s : ℝ`:
    `(1/q₀² - 1/q²) ((∑ x)² - ∑ x²) + (λ r_{v*} - s + q₀ (A z)_{v*})² / q₀² ≤ Φ_{q₀}(D, z, s) / q₀²`. -/
theorem PurePSDCriticalCore.vectorDeletion_master_ineq {q m : ℕ}
    (P : PurePSDCriticalCore q m) (z : Fin m → ℝ) (vstar : Fin m)
    (hvstar : ∀ u : Fin m, z u / P.w u ≤ z vstar / P.w vstar) (s : ℝ) :
    let _ := P.decAdj
    let lam : ℝ := z vstar / P.w vstar
    let x : Fin m → ℝ := fun u => lam * P.w u - z u
    (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * ((∑ u : Fin m, x u) ^ 2 - ∑ u : Fin m, (x u) ^ 2) +
      (lam * P.r vstar - s + P.q₀ * matVec (adjMat P.adj) z vstar) ^ 2 / P.q₀ ^ 2 ≤
    normUsqShiftR P.q₀ P.adj z s / P.q₀ ^ 2 := by
  let _ := P.decAdj
  dsimp only
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < q)
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  set lam : ℝ := z vstar / P.w vstar
  let x : Fin m → ℝ := fun u => lam * P.w u - z u
  have hx_nn : ∀ u : Fin m, 0 ≤ x u := fun u => by
    dsimp only [x, lam]
    have h1 := hvstar u
    have hmul := (div_le_iff₀ (P.hw_pos u)).mp h1
    linarith
  have hx_vstar : x vstar = 0 := by
    dsimp only [x, lam]; rw [div_mul_cancel₀ _ (P.hw_pos vstar).ne', sub_self]
  let Vsub := {u : Fin m // u ≠ vstar}
  have hcard_sub : Fintype.card Vsub = m - 1 := by simp [Vsub]
  let adjSub : Vsub → Vsub → Prop := fun a b => P.adj a.1 b.1
  let _ : DecidableRel adjSub := fun a b => P.decAdj a.1 b.1
  let xsub : Vsub → ℝ := fun a => x a.1
  have hsum_bij : ∀ f : Fin m → ℝ, ∑ a : Vsub, f a.1 = ∑ u ∈ Finset.univ.erase vstar, f u := fun f =>
    Finset.sum_bij (fun a _ => a.1)
      (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun u hu => ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  set sx : ℝ := ((q : ℝ) / P.q₀) * (lam * P.t - s)
  -- Show 0 ≤ normUsqShiftR q adjSub xsub sx from P.hIH_frac (m - 1) (trivially 0 if ∑ x = 0)!
  have hsub_nn : 0 ≤ normUsqShiftR (q : ℝ) adjSub xsub sx := by
    set X : ℝ := ∑ a : Vsub, xsub a
    by_cases hX0 : X = 0
    · have hx0 : ∀ a : Vsub, xsub a = 0 := fun a =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hx_nn b.1)).mp hX0 a (Finset.mem_univ a)
      unfold normUsqShiftR
      have h1 : ∑ a : Vsub, (sx - (q : ℝ) * ∑ b ∈ outN adjSub a, xsub b) ^ 2 = ((m : ℝ) - 1) * sx ^ 2 := by
        have ht : ∀ a : Vsub, (sx - (q : ℝ) * ∑ b ∈ outN adjSub a, xsub b) ^ 2 = sx ^ 2 := fun a => by
          have : ∑ b ∈ outN adjSub a, xsub b = 0 := Finset.sum_eq_zero fun b _ => hx0 b
          rw [this]; ring
        simp_rw [ht, Finset.sum_const, Finset.card_univ, hcard_sub, nsmul_eq_mul]
        have hm1 : 1 ≤ m := by omega
        rw [Nat.cast_sub hm1, Nat.cast_one]
      have h2 : ∑ a : Vsub, (xsub a) ^ 2 = 0 := Finset.sum_eq_zero fun a _ => by rw [hx0 a]; ring
      have hsum0 : ∑ u : Vsub, xsub u = 0 := hX0
      rw [h1, h2, hsum0]
      have hm2 : (2 : ℝ) ≤ (m : ℝ) - 1 := by have : (4 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hm4); linarith
      nlinarith [sq_nonneg sx]
    · have hX_pos : 0 < X := lt_of_le_of_ne (Finset.sum_nonneg fun a _ => hx_nn a.1) (Ne.symm hX0)
      let xhat : Vsub → ℝ := fun a => xsub a / X
      have hhat_nn : ∀ a, 0 ≤ xhat a := fun a => div_nonneg (hx_nn a.1) hX_pos.le
      have hhat_sum : ∑ a : Vsub, xhat a = 1 := by dsimp [xhat]; rw [← Finset.sum_div, div_self hX_pos.ne']
      have hnn := mSubFracCopos_transport (P.hIH_frac (m - 1) (by omega) (by omega)) hcard_sub
        adjSub (isQFree_subtype P.hfree _) (adjMat adjSub)
        (fun a b => ⟨by unfold adjMat; split_ifs <;> norm_num, le_rfl⟩)
        xhat hhat_nn hhat_sum
      have hshift_hat : 0 ≤ normUsqShiftR (q : ℝ) adjSub xhat (sx / X) := by
        rw [normUsqShiftR_eq_normUsqShiftMat]
        have hle := mSubMatFormR_le_normUsqShiftMat (by omega) (q : ℝ) (adjMat adjSub) xhat (sx / X)
        rw [← mSubMatFormR_eq_mSubMatForm] at hnn; linarith
      have hsc := normUsqShiftR_smul (q : ℝ) adjSub X xhat (sx / X)
      have hf : (fun a => X * xhat a) = xsub := funext fun a => mul_div_cancel₀ _ hX_pos.ne'
      have ht : X * (sx / X) = sx := mul_div_cancel₀ _ hX_pos.ne'
      rw [hf, ht] at hsc; rw [hsc]; exact mul_nonneg (sq_nonneg X) hshift_hat
  -- Exact identity relating normUsqShiftR q adjSub xsub sx to normUsqShiftR q₀ P.adj x (lam*t - s)!
  have hout_x : ∀ a : Vsub, ∑ b ∈ outN adjSub a, xsub b = ∑ u ∈ outN P.adj a.1, x u := fun a => by
    rw [sum_outN_eq adjSub a xsub, sum_outN_eq P.adj a.1 x]
    rw [hsum_bij (fun u => if P.adj a.1 u then x u else 0)]
    have hsp := Finset.add_sum_erase Finset.univ (fun u => if P.adj a.1 u then x u else 0) (Finset.mem_univ vstar)
    have h0 : (if P.adj a.1 vstar then x vstar else 0) = 0 := by simp [hx_vstar]
    linarith
  have hsum_x_sub : ∑ a : Vsub, xsub a = ∑ u : Fin m, x u := by
    rw [hsum_bij x]; have hsp := Finset.add_sum_erase Finset.univ x (Finset.mem_univ vstar); linarith [hx_vstar]
  have hsum_x2_sub : ∑ a : Vsub, (xsub a) ^ 2 = ∑ u : Fin m, (x u) ^ 2 := by
    rw [hsum_bij (fun u => (x u) ^ 2)]
    have hsp := Finset.add_sum_erase Finset.univ (fun u => (x u) ^ 2) (Finset.mem_univ vstar)
    have h0 : (x vstar) ^ 2 = 0 := by rw [hx_vstar]; ring
    linarith
  have hrow_vstar : (lam * P.t - s) - P.q₀ * ∑ u ∈ outN P.adj vstar, x u =
      lam * P.r vstar - s + P.q₀ * matVec (adjMat P.adj) z vstar := by
    have h1 : ∑ u ∈ outN P.adj vstar, x u =
        lam * matVec (adjMat P.adj) P.w vstar - matVec (adjMat P.adj) z vstar := by
      dsimp only [x]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← matVec_adjMat_eq_outN, ← matVec_adjMat_eq_outN]
    rw [h1]
    have hr := P.hr_def vstar; rw [hr]; ring
  have hexact : normUsqShiftR (q : ℝ) adjSub xsub sx =
      ((q : ℝ) ^ 2 / P.q₀ ^ 2) * (normUsqShiftR P.q₀ P.adj x (lam * P.t - s) -
        (lam * P.r vstar - s + P.q₀ * matVec (adjMat P.adj) z vstar) ^ 2) -
      ((q : ℝ) ^ 2 / P.q₀ ^ 2 - 1) * ((∑ u : Fin m, x u) ^ 2 - ∑ u : Fin m, (x u) ^ 2) := by
    unfold normUsqShiftR
    have hsq_sub : ∑ a : Vsub, (sx - (q : ℝ) * ∑ b ∈ outN adjSub a, xsub b) ^ 2 =
        ((q : ℝ) ^ 2 / P.q₀ ^ 2) * ((∑ u : Fin m, (lam * P.t - s - P.q₀ * ∑ v ∈ outN P.adj u, x v) ^ 2) -
          (lam * P.t - s - P.q₀ * ∑ v ∈ outN P.adj vstar, x v) ^ 2) := by
      have ht : ∀ a : Vsub, (sx - (q : ℝ) * ∑ b ∈ outN adjSub a, xsub b) ^ 2 =
          ((q : ℝ) ^ 2 / P.q₀ ^ 2) * (lam * P.t - s - P.q₀ * ∑ v ∈ outN P.adj a.1, x v) ^ 2 := fun a => by
        rw [hout_x a]; dsimp only [sx]; field_simp [hq₀_pos.ne']
      simp_rw [ht, ← Finset.mul_sum]
      congr 1
      rw [hsum_bij (fun u => (lam * P.t - s - P.q₀ * ∑ v ∈ outN P.adj u, x v) ^ 2)]
      have hsp := Finset.add_sum_erase Finset.univ
        (fun u => (lam * P.t - s - P.q₀ * ∑ v ∈ outN P.adj u, x v) ^ 2) (Finset.mem_univ vstar)
      linarith
    rw [hsq_sub, hrow_vstar, hsum_x_sub, hsum_x2_sub]
    dsimp only [sx]; field_simp [hq₀_pos.ne']; ring
  rw [hexact, P.normUsqShiftR_shift_w lam z s] at hsub_nn
  have hdiv : 0 ≤ (normUsqShiftR P.q₀ P.adj z s / P.q₀ ^ 2) -
      ((1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * ((∑ u : Fin m, x u) ^ 2 - ∑ u : Fin m, (x u) ^ 2) +
        (lam * P.r vstar - s + P.q₀ * matVec (adjMat P.adj) z vstar) ^ 2 / P.q₀ ^ 2) := by
    have hmul : (q : ℝ) ^ 2 * ((normUsqShiftR P.q₀ P.adj z s / P.q₀ ^ 2) -
        ((1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * ((∑ u : Fin m, x u) ^ 2 - ∑ u : Fin m, (x u) ^ 2) +
          (lam * P.r vstar - s + P.q₀ * matVec (adjMat P.adj) z vstar) ^ 2 / P.q₀ ^ 2)) =
        ((q : ℝ) ^ 2 / P.q₀ ^ 2) * (normUsqShiftR P.q₀ P.adj z s -
          (lam * P.r vstar - s + P.q₀ * matVec (adjMat P.adj) z vstar) ^ 2) -
        ((q : ℝ) ^ 2 / P.q₀ ^ 2 - 1) * ((∑ u : Fin m, x u) ^ 2 - ∑ u : Fin m, (x u) ^ 2) := by
      field_simp [hq_pos.ne', hq₀_pos.ne']; ring
    exact nonneg_of_mul_nonneg_right (hmul.symm ▸ hsub_nn) (sq_pos_of_pos hq_pos)
  linarith

/-- **Theorem C3 (Generalized All-Vector One-Vertex Deletion Master Inequality on `PurePSDCriticalObstruction`):** -/
theorem PurePSDCriticalObstruction.vectorDeletion_master_ineq {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (z : Fin m → ℝ) (vstar : Fin m)
    (hvstar : ∀ u : Fin m, z u / P.w u ≤ z vstar / P.w vstar) (s : ℝ) :
    let _ := P.decAdj
    let lam : ℝ := z vstar / P.w vstar
    let x : Fin m → ℝ := fun u => lam * P.w u - z u
    (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * ((∑ u : Fin m, x u) ^ 2 - ∑ u : Fin m, (x u) ^ 2) +
      (lam * P.r vstar - s + P.q₀ * matVec (adjMat P.adj) z vstar) ^ 2 / P.q₀ ^ 2 ≤
    normUsqShiftR P.q₀ P.adj z s / P.q₀ ^ 2 :=
  P.toPurePSDCriticalCore.vectorDeletion_master_ineq z vstar hvstar s

/-- **Minimized All-Vector Spectral-Gap Inequality on `PurePSDCriticalCore`:** -/
theorem PurePSDCriticalCore.vectorDeletion_mSub_ineq {q m : ℕ}
    (P : PurePSDCriticalCore q m) (z : Fin m → ℝ) (vstar : Fin m)
    (hvstar : ∀ u : Fin m, z u / P.w u ≤ z vstar / P.w vstar) :
    let _ := P.decAdj
    let lam : ℝ := z vstar / P.w vstar
    let x : Fin m → ℝ := fun u => lam * P.w u - z u
    (1 - P.q₀ ^ 2 / (q : ℝ) ^ 2) * ((∑ u : Fin m, x u) ^ 2 - ∑ u : Fin m, (x u) ^ 2) ≤
      mSubMatFormR (adjMat P.adj) P.q₀ z := by
  let _ := P.decAdj
  dsimp only
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < q)
  set s : ℝ := P.q₀ * (∑ u : Fin m, matVec (adjMat P.adj) z u) / ((m : ℝ) - 1)
  have h := P.vectorDeletion_master_ineq z vstar hvstar s
  dsimp only at h
  have hs_eq : normUsqShiftR P.q₀ P.adj z s = mSubMatFormR (adjMat P.adj) P.q₀ z := by
    rw [normUsqShiftR_eq_normUsqShiftMat,
      normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; omega)]
    rw [Fintype.card_fin]; simp [s]
  rw [hs_eq] at h
  have hsq_nn : 0 ≤ (z vstar / P.w vstar * P.r vstar - s + P.q₀ * matVec (adjMat P.adj) z vstar) ^ 2 / P.q₀ ^ 2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  have h1 : (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) *
      ((∑ u : Fin m, (z vstar / P.w vstar * P.w u - z u)) ^ 2 -
        ∑ u : Fin m, (z vstar / P.w vstar * P.w u - z u) ^ 2) ≤
      mSubMatFormR (adjMat P.adj) P.q₀ z / P.q₀ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg P.q₀)
  have hlhs : P.q₀ ^ 2 * ((1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) *
      ((∑ u : Fin m, (z vstar / P.w vstar * P.w u - z u)) ^ 2 -
        ∑ u : Fin m, (z vstar / P.w vstar * P.w u - z u) ^ 2)) =
      (1 - P.q₀ ^ 2 / (q : ℝ) ^ 2) *
      ((∑ u : Fin m, (z vstar / P.w vstar * P.w u - z u)) ^ 2 -
        ∑ u : Fin m, (z vstar / P.w vstar * P.w u - z u) ^ 2) := by
    field_simp [hq₀_pos.ne', hq_pos.ne']
  have hrhs : P.q₀ ^ 2 * (mSubMatFormR (adjMat P.adj) P.q₀ z / P.q₀ ^ 2) =
      mSubMatFormR (adjMat P.adj) P.q₀ z := by field_simp [hq₀_pos.ne']
  linarith

/-- **Minimized All-Vector Spectral-Gap Inequality (`(1 - q₀²/q²) S'(λ w - z) ≤ M̃_{Φ_{q₀}}[z]`):** -/
theorem PurePSDCriticalObstruction.vectorDeletion_mSub_ineq {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (z : Fin m → ℝ) (vstar : Fin m)
    (hvstar : ∀ u : Fin m, z u / P.w u ≤ z vstar / P.w vstar) :
    let _ := P.decAdj
    let lam : ℝ := z vstar / P.w vstar
    let x : Fin m → ℝ := fun u => lam * P.w u - z u
    (1 - P.q₀ ^ 2 / (q : ℝ) ^ 2) * ((∑ u : Fin m, x u) ^ 2 - ∑ u : Fin m, (x u) ^ 2) ≤
      mSubMatFormR (adjMat P.adj) P.q₀ z :=
  P.toPurePSDCriticalCore.vectorDeletion_mSub_ineq z vstar hvstar

/-- **Corollary C3a (Simple 1-Dimensional Nullspace of `M̃_{Φ_{q₀}}(D)` on `PurePSDCriticalCore`):** -/
theorem PurePSDCriticalCore.ker_eq_span_w {q m : ℕ}
    (P : PurePSDCriticalCore q m) (z : Fin m → ℝ) :
    let _ := P.decAdj
    mSubMatFormR (adjMat P.adj) P.q₀ z = 0 ↔ ∃ c : ℝ, ∀ u : Fin m, z u = c * P.w u := by
  let _ := P.decAdj
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < q)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by have : (4 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hm4); linarith
  constructor
  · intro hz0
    by_contra hnot
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    obtain ⟨vstar, _, hvstar⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
      (fun u => z u / P.w u) Finset.univ_nonempty
    set lam : ℝ := z vstar / P.w vstar
    let x : Fin m → ℝ := fun u => lam * P.w u - z u
    have hx_nn : ∀ u, 0 ≤ x u := fun u => by
      dsimp [x, lam]; have := (div_le_iff₀ (P.hw_pos u)).mp (hvstar u (Finset.mem_univ u)); linarith
    have hx_pos_ex : ∃ u₁ : Fin m, 0 < x u₁ := by
      by_contra hall; push Not at hall
      apply hnot; refine ⟨lam, fun u => ?_⟩
      have h1 := hall u; have h2 := hx_nn u; dsimp [x] at h1 h2; linarith
    obtain ⟨u₁, hu₁⟩ := hx_pos_ex
    have hbd := P.vectorDeletion_mSub_ineq z vstar (fun u => hvstar u (Finset.mem_univ u))
    dsimp only at hbd; rw [hz0] at hbd
    have hfac_pos : 0 < 1 - P.q₀ ^ 2 / (q : ℝ) ^ 2 := by
      rw [sub_pos, div_lt_one (sq_pos_of_pos hq_pos)]; nlinarith [P.hq₀_lt]
    have hS'_le : (∑ u : Fin m, x u) ^ 2 - ∑ u : Fin m, (x u) ^ 2 ≤ 0 := by nlinarith
    -- Since x ≥ 0 and x u₁ > 0, S'(x) ≤ 0 forces x to be supported ONLY on u₁!
    have hother : ∀ u₂ : Fin m, u₂ ≠ u₁ → x u₂ = 0 := by
      intro u₂ hu₂ne
      by_contra hne
      have hu₂_pos : 0 < x u₂ := lt_of_le_of_ne (hx_nn u₂) (Ne.symm hne)
      have hsq : (∑ i : Fin m, x i) ^ 2 = (∑ i : Fin m, (x i) ^ 2) +
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, x i * x j := by
        rw [sq, Finset.sum_mul]
        have h1 : ∀ i, x i * ∑ j, x j = (x i) ^ 2 + ∑ j ∈ Finset.univ.erase i, x i * x j := fun i => by
          rw [Finset.mul_sum]
          have hsp := Finset.add_sum_erase Finset.univ (fun j : Fin m => x i * x j) (Finset.mem_univ i)
          linarith [sq (x i)]
        simp_rw [h1, Finset.sum_add_distrib]
      have hle1 : x u₁ * x u₂ ≤ ∑ j ∈ Finset.univ.erase u₁, x u₁ * x j :=
        Finset.single_le_sum (f := fun j : Fin m => x u₁ * x j)
          (fun j _ => mul_nonneg (hx_nn u₁) (hx_nn j))
          (Finset.mem_erase.mpr ⟨hu₂ne, Finset.mem_univ u₂⟩)
      have hle2 : (∑ j ∈ Finset.univ.erase u₁, x u₁ * x j) ≤
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, x i * x j :=
        Finset.single_le_sum (f := fun i : Fin m => ∑ j ∈ Finset.univ.erase i, x i * x j)
          (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hx_nn i) (hx_nn j))
          (Finset.mem_univ u₁)
      linarith [mul_pos hu₁ hu₂_pos]
    -- But M̃_{q₀}[x] = M̃_{q₀}[z] = 0, while x = x u₁ • e_{u₁} has M̃_{q₀}[x] > 0!
    have hx_quad0 : mSubMatFormR (adjMat P.adj) P.q₀ x = 0 := by
      set s_z : ℝ := P.q₀ * (∑ u : Fin m, matVec (adjMat P.adj) z u) / ((m : ℝ) - 1)
      have h1 := P.normUsqShiftR_shift_w lam z s_z
      dsimp only at h1
      have hs_z : normUsqShiftR P.q₀ P.adj z s_z = 0 := by
        rw [normUsqShiftR_eq_normUsqShiftMat,
          normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; omega)]
        rw [Fintype.card_fin, hz0]; simp [s_z]
      rw [hs_z] at h1
      have hle := mSubMatFormR_le_normUsqShiftMat (by rw [Fintype.card_fin]; omega)
        P.q₀ (adjMat P.adj) x (lam * P.t - s_z)
      rw [← normUsqShiftR_eq_normUsqShiftMat] at hle
      have hnn : 0 ≤ mSubMatFormR (adjMat P.adj) P.q₀ x := by
        set sx : ℝ := P.q₀ * (∑ u : Fin m, matVec (adjMat P.adj) x u) / ((m : ℝ) - 1)
        have hp := P.hPSD x sx
        rw [normUsqShiftR_eq_normUsqShiftMat,
          normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; omega)] at hp
        rw [Fintype.card_fin] at hp; simp only [sx, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hp
        exact hp
      linarith
    -- Compute M̃_{q₀}[x u₁ • e_{u₁}] = q₀² d⁻(u₁) (m - 1 - d⁻(u₁)) / (m - 1) * (x u₁)² > 0!
    have hdin_ge1 : 1 ≤ (inN P.adj u₁).card := Finset.card_pos.mpr (P.inN_nonempty u₁)
    have hdin_le : (inN P.adj u₁).card ≤ m - 2 := by
      obtain ⟨y, hy⟩ := P.outN_nonempty u₁
      have hu1y : P.adj u₁ y := mem_outN.mp hy
      have hyne : y ≠ u₁ := fun h => isQFree_irrefl (by have := P.hq; omega) P.hfree u₁ (h ▸ hu1y)
      have hsub : inN P.adj u₁ ⊆ (Finset.univ.erase u₁).erase y := by
        intro k hk
        have hku1 : P.adj k u₁ := mem_inN.mp hk
        refine Finset.mem_erase.mpr ⟨fun hky => isQFree_asym (by have := P.hq; omega) P.hfree hu1y (hky ▸ hku1),
          Finset.mem_erase.mpr ⟨fun hku => isQFree_irrefl (by have := P.hq; omega) P.hfree u₁ (hku ▸ hku1),
            Finset.mem_univ k⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyne, Finset.mem_univ y⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u₁), Finset.card_univ, Fintype.card_fin] at hc
      omega
    have hmv : ∀ k : Fin m, matVec (adjMat P.adj) x k = adjMat P.adj k u₁ * x u₁ := fun k => by
      unfold matVec
      rw [Finset.sum_eq_single u₁]
      · intro j _ hju; rw [hother j hju, mul_zero]
      · intro h; exact absurd (Finset.mem_univ u₁) h
    have hx_quad_val : mSubMatFormR (adjMat P.adj) P.q₀ x =
        P.q₀ ^ 2 * (((inN P.adj u₁).card : ℝ) * ((m : ℝ) - 1 - ((inN P.adj u₁).card : ℝ)) / ((m : ℝ) - 1)) * (x u₁) ^ 2 := by
      unfold mSubMatFormR
      rw [Fintype.card_fin]
      have hA2 : ∑ k : Fin m, (matVec (adjMat P.adj) x k) ^ 2 = ((inN P.adj u₁).card : ℝ) * (x u₁) ^ 2 := by
        simp_rw [hmv, mul_pow, ← Finset.sum_mul]
        have h1 : ∀ k, (adjMat P.adj k u₁) ^ 2 = if P.adj k u₁ then (1 : ℝ) else 0 := fun k => by
          unfold adjMat; split_ifs <;> norm_num
        simp_rw [h1, Finset.sum_boole]; rfl
      have hA1 : ∑ k : Fin m, matVec (adjMat P.adj) x k = ((inN P.adj u₁).card : ℝ) * x u₁ := by
        simp_rw [hmv, ← Finset.sum_mul]
        have h1 : ∑ k : Fin m, adjMat P.adj k u₁ = ((inN P.adj u₁).card : ℝ) := by
          unfold adjMat inN; rw [Finset.sum_boole]
        rw [h1]
      have hs1 : ∑ u : Fin m, x u = x u₁ := by
        rw [Finset.sum_eq_single u₁]
        · intro j _ hju; exact hother j hju
        · intro h; exact absurd (Finset.mem_univ u₁) h
      have hs2 : ∑ u : Fin m, (x u) ^ 2 = (x u₁) ^ 2 := by
        rw [Finset.sum_eq_single u₁]
        · intro j _ hju; rw [hother j hju]; ring
        · intro h; exact absurd (Finset.mem_univ u₁) h
      rw [hA2, hA1, hs1, hs2]; field_simp [hm1_pos.ne']; ring
    have hd1 : (1 : ℝ) ≤ ((inN P.adj u₁).card : ℝ) := by exact_mod_cast hdin_ge1
    have hd2 : ((inN P.adj u₁).card : ℝ) ≤ (m : ℝ) - 2 := by
      have h1 : (inN P.adj u₁).card + 2 ≤ m := by omega
      have h2 : ((inN P.adj u₁).card : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith
    have hpos : 0 < mSubMatFormR (adjMat P.adj) P.q₀ x := by
      rw [hx_quad_val]
      exact mul_pos (mul_pos (sq_pos_of_pos hq₀_pos)
        (div_pos (mul_pos (by linarith) (by linarith)) hm1_pos)) (sq_pos_of_pos hu₁)
    linarith
  · rintro ⟨c, hc⟩
    have hzw : z = fun u => c * P.w u := funext hc
    rw [hzw]
    have hhom : mSubMatFormR (adjMat P.adj) P.q₀ (fun u => c * P.w u) =
        c ^ 2 * mSubMatFormR (adjMat P.adj) P.q₀ P.w := by
      unfold mSubMatFormR
      have hmv : ∀ u, matVec (adjMat P.adj) (fun v => c * P.w v) u = c * matVec (adjMat P.adj) P.w u := fun u => by
        unfold matVec; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      simp_rw [hmv, mul_pow, ← Finset.mul_sum]; ring
    rw [hhom]
    have hmSub_q0 : mSubMatFormR (adjMat P.adj) P.q₀ P.w = 0 := by
      have hz := P.hzero
      rw [normUsqShiftR_eq_normUsqShiftMat,
        normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; omega)] at hz
      have htsum : P.t = P.q₀ * (∑ u : Fin m, matVec (adjMat P.adj) P.w u) / ((m : ℝ) - 1) := by
        have hsr : ∑ u : Fin m, P.r u = (m : ℝ) * P.t - P.q₀ * ∑ u : Fin m, matVec (adjMat P.adj) P.w u := by
          simp_rw [P.hr_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        rw [eq_div_iff hm1_pos.ne']; linarith [P.hr_sum]
      rw [Fintype.card_fin, htsum, sub_self, zero_pow (by decide), mul_zero, add_zero] at hz
      exact hz
    rw [hmSub_q0, mul_zero]

/-- **Corollary C3a (Simple 1-Dimensional Nullspace of `M̃_{Φ_{q₀}}(D)` — ALL `q ≥ 3`):** -/
theorem PurePSDCriticalObstruction.ker_eq_span_w {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (z : Fin m → ℝ) :
    let _ := P.decAdj
    mSubMatFormR (adjMat P.adj) P.q₀ z = 0 ↔ ∃ c : ℝ, ∀ u : Fin m, z u = c * P.w u :=
  P.toPurePSDCriticalCore.ker_eq_span_w z

/-- **Corollary C3b (Degree-Tightened 1-Vertex Deletion Identity on `PurePSDCriticalCore`):** -/
theorem PurePSDCriticalCore.oneVertexDeletion_degree_tightened {q m : ℕ}
    (P : PurePSDCriticalCore q m) (v : Fin m) :
    let _ := P.decAdj
    let Sv' : ℝ := (∑ u ∈ Finset.univ.erase v, P.w u) ^ 2 - ∑ u ∈ Finset.univ.erase v, (P.w u) ^ 2
    let din : ℝ := ((inN P.adj v).card : ℝ)
    (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * Sv' +
      (((m : ℝ) - 1) * (P.r v / P.q₀) - din * P.w v) ^ 2 / (((m : ℝ) - 1) * ((m : ℝ) - 2)) ≤
    (din * ((m : ℝ) - 1 - din) / ((m : ℝ) - 1)) * (P.w v) ^ 2 := by
  let _ := P.decAdj
  dsimp only
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by have : (4 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hm4); linarith
  have hm2_ne : (m : ℝ) - 2 ≠ 0 := by have : (4 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hm4); linarith
  have h1 := P.oneVertexDeletion_exact_identity v
  dsimp only at h1
  set din : ℝ := ((inN P.adj v).card : ℝ)
  have hident : (P.r v / P.q₀ - P.w v / 2) ^ 2 +
      (P.w v * din - P.r v / P.q₀ - ((m : ℝ) - 2) / 2 * P.w v) ^ 2 / ((m : ℝ) - 2) -
      ((m : ℝ) - 1) / 4 * (P.w v) ^ 2 =
      (((m : ℝ) - 1) * (P.r v / P.q₀) - din * P.w v) ^ 2 / (((m : ℝ) - 1) * ((m : ℝ) - 2)) -
      (din * ((m : ℝ) - 1 - din) / ((m : ℝ) - 1)) * (P.w v) ^ 2 := by
    field_simp [hm1_ne, hm2_ne]; ring
  linarith

/-- **Corollary C3b (Degree-Tightened 1-Vertex Deletion Identity — Replaces `(m - 1)/4` by `d⁻(m - 1 - d⁻)/(m - 1)`):** -/
theorem PurePSDCriticalObstruction.oneVertexDeletion_degree_tightened {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (v : Fin m) :
    let _ := P.decAdj
    let Sv' : ℝ := (∑ u ∈ Finset.univ.erase v, P.w u) ^ 2 - ∑ u ∈ Finset.univ.erase v, (P.w u) ^ 2
    let din : ℝ := ((inN P.adj v).card : ℝ)
    (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * Sv' +
      (((m : ℝ) - 1) * (P.r v / P.q₀) - din * P.w v) ^ 2 / (((m : ℝ) - 1) * ((m : ℝ) - 2)) ≤
    (din * ((m : ℝ) - 1 - din) / ((m : ℝ) - 1)) * (P.w v) ^ 2 :=
  P.toPurePSDCriticalCore.oneVertexDeletion_degree_tightened v

/-- **Corollary C3c (Degree-1 Ratio Bounds: `d⁻(v) = 1 → r_v < q₀ w_v` and `d⁺(v) = 1 → w_v < q₀ r_v`):** -/
theorem PurePSDCriticalObstruction.ratio_bounds_of_deg_one {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (v : Fin m) :
    let _ := P.decAdj
    ((inN P.adj v).card = 1 → P.r v < P.q₀ * P.w v) ∧
    ((outN P.adj v).card = 1 → P.w v < P.q₀ * P.r v) := by
  let _ := P.decAdj
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by have : (4 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hm4); linarith
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by have : (4 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hm4); linarith
  have hfwd : ∀ (Q : PurePSDCriticalObstruction q m), let _ := Q.decAdj;
      (inN Q.adj v).card = 1 → Q.r v < Q.q₀ * Q.w v := fun Q hdin1 => by
    let _ := Q.decAdj
    have hq₀' : 0 < Q.q₀ := by linarith [Q.hq₀_ge]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := Q.hq; omega : 0 < q)
    have h1 := Q.oneVertexDeletion_degree_tightened v
    dsimp only at h1; rw [hdin1, Nat.cast_one] at h1
    have hdiff_pos : 0 < 1 / Q.q₀ ^ 2 - 1 / (q : ℝ) ^ 2 := by
      have hlt : Q.q₀ ^ 2 < (q : ℝ) ^ 2 := by nlinarith [Q.hq₀_lt]
      have := one_div_lt_one_div_of_lt (sq_pos_of_pos hq₀') hlt; linarith
    have hSv'_pos : 0 < (∑ u ∈ Finset.univ.erase v, Q.w u) ^ 2 - ∑ u ∈ Finset.univ.erase v, (Q.w u) ^ 2 := by
      set E := Finset.univ.erase v
      have hsq : (∑ u ∈ E, Q.w u) ^ 2 = (∑ u ∈ E, (Q.w u) ^ 2) + ∑ u ∈ E, ∑ z ∈ E.erase u, Q.w u * Q.w z := by
        rw [sq, Finset.sum_mul]
        have h2 : ∀ u ∈ E, Q.w u * ∑ z ∈ E, Q.w z = (Q.w u) ^ 2 + ∑ z ∈ E.erase u, Q.w u * Q.w z := fun u hu => by
          rw [Finset.mul_sum]; have hsp := Finset.add_sum_erase E (fun z => Q.w u * Q.w z) hu; linarith [sq (Q.w u)]
        rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib]
      have hEc : E.card = m - 1 := by simp [E, Finset.card_erase_of_mem (Finset.mem_univ v)]
      obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
      have hEc2 : (E.erase u₁).card = m - 2 := by rw [Finset.card_erase_of_mem hu₁, hEc]; omega
      obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by omega : 0 < (E.erase u₁).card)
      have hle1 : Q.w u₁ * Q.w u₂ ≤ ∑ z ∈ E.erase u₁, Q.w u₁ * Q.w z :=
        Finset.single_le_sum (f := fun z => Q.w u₁ * Q.w z) (fun z _ => mul_nonneg (Q.hw_pos u₁).le (Q.hw_pos z).le) hu₂
      have hle2 : (∑ z ∈ E.erase u₁, Q.w u₁ * Q.w z) ≤ ∑ u ∈ E, ∑ z ∈ E.erase u, Q.w u * Q.w z :=
        Finset.single_le_sum (f := fun u => ∑ z ∈ E.erase u, Q.w u * Q.w z)
          (fun u _ => Finset.sum_nonneg fun z _ => mul_nonneg (Q.hw_pos u).le (Q.hw_pos z).le) hu₁
      linarith [mul_pos (Q.hw_pos u₁) (Q.hw_pos u₂)]
    have hlt_sq : (((m : ℝ) - 1) * (Q.r v / Q.q₀) - 1 * Q.w v) ^ 2 / (((m : ℝ) - 1) * ((m : ℝ) - 2)) <
        (1 * ((m : ℝ) - 1 - 1) / ((m : ℝ) - 1)) * (Q.w v) ^ 2 := by nlinarith
    have hmul := mul_lt_mul_of_pos_right hlt_sq (mul_pos hm1_pos hm2_pos)
    have hlhs : (((m : ℝ) - 1) * (Q.r v / Q.q₀) - 1 * Q.w v) ^ 2 / (((m : ℝ) - 1) * ((m : ℝ) - 2)) *
        (((m : ℝ) - 1) * ((m : ℝ) - 2)) = (((m : ℝ) - 1) * (Q.r v / Q.q₀) - Q.w v) ^ 2 := by
      field_simp [hm1_pos.ne', hm2_pos.ne']
    have hrhs : (1 * ((m : ℝ) - 1 - 1) / ((m : ℝ) - 1)) * (Q.w v) ^ 2 * (((m : ℝ) - 1) * ((m : ℝ) - 2)) =
        (((m : ℝ) - 2) * Q.w v) ^ 2 := by
      field_simp [hm1_pos.ne']; ring
    rw [hlhs, hrhs] at hmul
    have hdiff_lt : ((m : ℝ) - 1) * (Q.r v / Q.q₀) - Q.w v < ((m : ℝ) - 2) * Q.w v := by
      nlinarith [mul_pos hm2_pos (Q.hw_pos v)]
    have hdiv_lt : Q.r v / Q.q₀ < Q.w v := by nlinarith [hm1_pos]
    linarith [(div_lt_iff₀ hq₀').mp hdiv_lt]
  refine ⟨hfwd P, fun hout1 => ?_⟩
  let _ := P.rev.decAdj
  have hrev_card : (inN P.rev.adj v).card = 1 := by
    have heq : inN P.rev.adj v = outN P.adj v := by ext u; simp [inN, outN, PurePSDCriticalObstruction.rev, PurePSDCriticalCore.rev, revAdj]
    rw [heq]; exact hout1
  have hrev := hfwd P.rev hrev_card
  change P.w v / P.t < P.q₀ * (P.r v / P.t) at hrev
  have ht := P.ht_pos
  have hmul := mul_lt_mul_of_pos_right hrev ht
  rw [div_mul_cancel₀ _ ht.ne', mul_div_assoc', div_mul_cancel₀ _ ht.ne'] at hmul
  exact hmul

/-- **Corollary C3d (All-`q` Symmetric-Difference `O(1/m²)` Pair-Separation Theorem):**
    For EVERY pair of distinct vertices `u ≠ v`, testing `z = e_u - e_v` in `vectorDeletion_mSub_ineq` yields:
    `(1/q₀² - 1/q²)(1 - ‖w‖² - 2 w_u w_v) ≤ (|N⁻(u) Δ N⁻(v)| - (d⁻(u) - d⁻(v))²/(m-1) - 2/q₀²) w_u²`. -/
theorem PurePSDCriticalObstruction.pair_symmDiff_separation {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) {u v : Fin m} (huv : u ≠ v) :
    let _ := P.decAdj
    let du : ℝ := ((inN P.adj u).card : ℝ)
    let dv : ℝ := ((inN P.adj v).card : ℝ)
    let symm : ℝ := (((inN P.adj u \ inN P.adj v) ∪ (inN P.adj v \ inN P.adj u)).card : ℝ)
    (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * (1 - ∑ k : Fin m, (P.w k) ^ 2 - 2 * P.w u * P.w v) ≤
      (symm - (du - dv) ^ 2 / ((m : ℝ) - 1) - 2 / P.q₀ ^ 2) * (P.w u) ^ 2 := by
  let _ := P.decAdj
  dsimp only
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < q)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by have : (4 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hm4); linarith
  let z : Fin m → ℝ := fun k => (if k = u then 1 else 0) - (if k = v then 1 else 0)
  have hzu : z u = 1 := by simp [z, huv]
  have hzv : z v = -1 := by simp [z, huv.symm]
  have hvstar : ∀ k : Fin m, z k / P.w k ≤ z u / P.w u := fun k => by
    rw [hzu]
    by_cases hku : k = u
    · rw [hku, hzu]
    · by_cases hkv : k = v
      · rw [hkv, hzv]
        have h1 : -1 / P.w v ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (P.hw_pos v).le
        have h2 : 0 ≤ 1 / P.w u := div_nonneg zero_le_one (P.hw_pos u).le
        linarith
      · have hzk : z k = 0 := by simp [z, hku, hkv]
        rw [hzk, zero_div]; exact div_nonneg zero_le_one (P.hw_pos u).le
  have hbd := P.vectorDeletion_mSub_ineq z u hvstar
  dsimp only at hbd; rw [hzu] at hbd
  -- Compute S'((1/w_u) w - z) = (1 / w_u²) * (1 - ∑ w² - 2 w_u w_v)!
  have hsum_x : ∑ k : Fin m, (1 / P.w u * P.w k - z k) = 1 / P.w u := by
    have hsz : ∑ k : Fin m, z k = 0 := by dsimp [z]; rw [Finset.sum_sub_distrib]; simp
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, P.hw_sum, hsz]; ring
  have hsum_x2 : ∑ k : Fin m, (1 / P.w u * P.w k - z k) ^ 2 =
      (1 / (P.w u) ^ 2) * (∑ k : Fin m, (P.w k) ^ 2) - 2 / P.w u * (P.w u - P.w v) + 2 := by
    have h1 : ∀ k, (1 / P.w u * P.w k - z k) ^ 2 =
        (1 / (P.w u) ^ 2) * (P.w k) ^ 2 - (2 / P.w u) * (P.w k * z k) + (z k) ^ 2 := fun k => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hzw : ∑ k : Fin m, P.w k * z k = P.w u - P.w v := by
      have : ∀ k, P.w k * z k = (if k = u then P.w u else 0) - (if k = v then P.w v else 0) := fun k => by
        dsimp [z]
        by_cases hku : k = u
        · subst hku; simp [huv]
        · by_cases hkv : k = v
          · subst hkv; simp [huv.symm]
          · simp [hku, hkv]
      simp_rw [this, Finset.sum_sub_distrib]; simp
    have hz2 : ∑ k : Fin m, (z k) ^ 2 = 2 := by
      have : ∀ k, (z k) ^ 2 = (if k = u then (1 : ℝ) else 0) + (if k = v then (1 : ℝ) else 0) := fun k => by
        dsimp [z]
        by_cases hku : k = u
        · subst hku; simp [huv]
        · by_cases hkv : k = v
          · subst hkv; simp [huv.symm]
          · simp [hku, hkv]
      simp_rw [this, Finset.sum_add_distrib]; simp; norm_num
    rw [hzw, hz2]
  have hS'_eq : (∑ k : Fin m, (1 / P.w u * P.w k - z k)) ^ 2 -
      ∑ k : Fin m, (1 / P.w u * P.w k - z k) ^ 2 =
      (1 - ∑ k : Fin m, (P.w k) ^ 2 - 2 * P.w u * P.w v) / (P.w u) ^ 2 := by
    rw [hsum_x, hsum_x2]; field_simp [(P.hw_pos u).ne']; ring
  -- Compute M̃_{q₀}[z] = q₀² (symm - (du - dv)²/(m - 1)) - 2!
  have hmv : ∀ k : Fin m, matVec (adjMat P.adj) z k = adjMat P.adj k u - adjMat P.adj k v := fun k => by
    unfold matVec
    have : ∀ j, adjMat P.adj k j * z j =
        (if j = u then adjMat P.adj k u else 0) - (if j = v then adjMat P.adj k v else 0) := fun j => by
      dsimp [z]
      by_cases hju : j = u
      · subst hju; simp [huv]
      · by_cases hjv : j = v
        · subst hjv; simp [huv.symm]
        · simp [hju, hjv]
    simp_rw [this, Finset.sum_sub_distrib]; simp
  have hMz : mSubMatFormR (adjMat P.adj) P.q₀ z =
      P.q₀ ^ 2 * ((((inN P.adj u \ inN P.adj v) ∪ (inN P.adj v \ inN P.adj u)).card : ℝ) -
        (((inN P.adj u).card : ℝ) - ((inN P.adj v).card : ℝ)) ^ 2 / ((m : ℝ) - 1)) - 2 := by
    unfold mSubMatFormR; rw [Fintype.card_fin]
    have hA1 : ∑ k : Fin m, matVec (adjMat P.adj) z k = ((inN P.adj u).card : ℝ) - ((inN P.adj v).card : ℝ) := by
      simp_rw [hmv, Finset.sum_sub_distrib]
      have hdu : ∑ k : Fin m, adjMat P.adj k u = ((inN P.adj u).card : ℝ) := by unfold adjMat inN; rw [Finset.sum_boole]
      have hdv : ∑ k : Fin m, adjMat P.adj k v = ((inN P.adj v).card : ℝ) := by unfold adjMat inN; rw [Finset.sum_boole]
      rw [hdu, hdv]
    have hA2 : ∑ k : Fin m, (matVec (adjMat P.adj) z k) ^ 2 =
        (((inN P.adj u \ inN P.adj v) ∪ (inN P.adj v \ inN P.adj u)).card : ℝ) := by
      have ht : ∀ k : Fin m, (matVec (adjMat P.adj) z k) ^ 2 =
          if k ∈ (inN P.adj u \ inN P.adj v) ∪ (inN P.adj v \ inN P.adj u) then (1 : ℝ) else 0 := fun k => by
        rw [hmv k]; unfold adjMat
        simp only [Finset.mem_union, Finset.mem_sdiff, mem_inN]
        by_cases h1 : P.adj k u <;> by_cases h2 : P.adj k v <;> simp [h1, h2]
      simp_rw [ht, Finset.sum_boole]; congr 2; ext k; simp
    have hs1 : ∑ k : Fin m, z k = 0 := by dsimp [z]; rw [Finset.sum_sub_distrib]; simp
    have hs2 : ∑ k : Fin m, (z k) ^ 2 = 2 := by
      have : ∀ k, (z k) ^ 2 = (if k = u then (1 : ℝ) else 0) + (if k = v then (1 : ℝ) else 0) := fun k => by
        dsimp [z]
        by_cases hku : k = u
        · subst hku; simp [huv]
        · by_cases hkv : k = v
          · subst hkv; simp [huv.symm]
          · simp [hku, hkv]
      simp_rw [this, Finset.sum_add_distrib]; simp; norm_num
    rw [hA1, hA2, hs1, hs2]; ring
  rw [hS'_eq, hMz] at hbd
  have hmul := mul_le_mul_of_nonneg_right hbd (div_nonneg (sq_nonneg (P.w u)) (sq_nonneg P.q₀))
  have hlhs : (1 - P.q₀ ^ 2 / (q : ℝ) ^ 2) *
      ((1 - ∑ k : Fin m, (P.w k) ^ 2 - 2 * P.w u * P.w v) / (P.w u) ^ 2) *
      ((P.w u) ^ 2 / P.q₀ ^ 2) =
      (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * (1 - ∑ k : Fin m, (P.w k) ^ 2 - 2 * P.w u * P.w v) := by
    field_simp [hq₀_pos.ne', hq_pos.ne', (P.hw_pos u).ne']
  have hrhs : (P.q₀ ^ 2 * ((((inN P.adj u \ inN P.adj v) ∪ (inN P.adj v \ inN P.adj u)).card : ℝ) -
        (((inN P.adj u).card : ℝ) - ((inN P.adj v).card : ℝ)) ^ 2 / ((m : ℝ) - 1)) - 2) *
      ((P.w u) ^ 2 / P.q₀ ^ 2) =
      ((((inN P.adj u \ inN P.adj v) ∪ (inN P.adj v \ inN P.adj u)).card : ℝ) -
        (((inN P.adj u).card : ℝ) - ((inN P.adj v).card : ℝ)) ^ 2 / ((m : ℝ) - 1) - 2 / P.q₀ ^ 2) * (P.w u) ^ 2 := by
    field_simp [hq₀_pos.ne']
  linarith

/-- **Corollary C3e (Exact Bridge Rigidity for Degree-1 Vertices, ALL `q ≥ 3`):**
    If `d⁺(v) = 1`, then its unique out-neighbor `u` has `N⁻(u) = {v}`, with exact closed-form
    weights `w_u = (q₀ t - 1) / (q₀² - 1)` and `r_v = (q₀ - t) / (q₀² - 1)`. -/
theorem PurePSDCriticalObstruction.bridge_of_outdeg_eq_one {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (v : Fin m)
    (hout1 : let _ := P.decAdj; (outN P.adj v).card = 1) :
    let _ := P.decAdj
    ∃ u : Fin m, outN P.adj v = {u} ∧ inN P.adj u = {v} ∧
      P.w u = (P.q₀ * P.t - 1) / (P.q₀ ^ 2 - 1) ∧
      P.r v = (P.q₀ - P.t) / (P.q₀ ^ 2 - 1) := by
  let _ := P.decAdj
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hout1
  have hvu : P.adj v u := mem_outN.mp (hu_eq ▸ Finset.mem_singleton_self u)
  have hinu_eq : inN P.adj u = {v} := by
    ext x
    simp only [mem_inN, Finset.mem_singleton]
    constructor
    · intro hxu
      by_contra hxv
      have hsub : outN P.adj v ⊆ outN P.adj x := by
        rw [hu_eq]; intro z hz
        rw [Finset.mem_singleton.mp hz]; exact mem_outN.mpr hxu
      exact P.not_outN_subset (Ne.symm hxv) hsub
    · intro h; rw [h]; exact hvu
  have hrv_eq : P.r v = P.t - P.q₀ * P.w u := by
    have h := P.hr_def v; rw [matVec_adjMat_eq_outN, hu_eq, Finset.sum_singleton] at h; exact h
  have hwu_eq : P.q₀ * P.r v + P.w u = 1 := by
    have h := P.hKKT u
    have hsum : ∑ x : Fin m, adjMat P.adj x u * P.r x = P.r v := by
      rw [Finset.sum_eq_single v]
      · simp [adjMat, hvu]
      · intro x _ hxv
        have hnot : ¬ P.adj x u := fun hxu => hxv (Finset.mem_singleton.mp (hinu_eq ▸ mem_inN.mpr hxu))
        simp [adjMat, hnot]
      · intro h; exact absurd (Finset.mem_univ v) h
    rw [hsum] at h; exact h
  have hden_ne : P.q₀ ^ 2 - 1 ≠ 0 := by nlinarith [P.hq₀_ge]
  refine ⟨u, hu_eq, hinu_eq, ?_, ?_⟩
  · rw [eq_div_iff hden_ne]; linear_combination P.q₀ * hrv_eq - hwu_eq
  · rw [eq_div_iff hden_ne]; linear_combination P.q₀ * hwu_eq - hrv_eq

/-- **Symmetric Matrix Realization of `M̃_{Φ_{q₀}}(D)` on `PurePSDCriticalCore q m`:** -/
def PurePSDCriticalCore.mSubMat {q m : ℕ} (P : PurePSDCriticalCore q m) :
    Matrix (Fin m) (Fin m) ℝ :=
  let _ := P.decAdj
  Matrix.of fun i j =>
    P.q₀ ^ 2 * ((∑ k : Fin m, adjMat P.adj k i * adjMat P.adj k j) -
      (((inN P.adj i).card : ℝ) * ((inN P.adj j).card : ℝ)) / ((m : ℝ) - 1)) +
    (1 - if i = j then (1 : ℝ) else 0)

lemma PurePSDCriticalCore.mSubMat_isHermitian {q m : ℕ}
    (P : PurePSDCriticalCore q m) : P.mSubMat.IsHermitian := by
  let _ := P.decAdj
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, PurePSDCriticalCore.mSubMat, Matrix.of_apply]
  have h1 : ∑ k : Fin m, adjMat P.adj k j * adjMat P.adj k i =
      ∑ k : Fin m, adjMat P.adj k i * adjMat P.adj k j :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h1, mul_comm ((inN P.adj j).card : ℝ)]
  by_cases hij : i = j <;> simp [hij, eq_comm]

lemma PurePSDCriticalCore.mSubMat_quad_eq {q m : ℕ}
    (P : PurePSDCriticalCore q m) (x : Fin m → ℝ) :
    let _ := P.decAdj
    ∑ i : Fin m, ∑ j : Fin m, x i * P.mSubMat i j * x j = mSubMatFormR (adjMat P.adj) P.q₀ x := by
  let _ := P.decAdj
  have hdi : ∀ i : Fin m, ∑ k : Fin m, adjMat P.adj k i = ((inN P.adj i).card : ℝ) := fun i => by
    unfold adjMat inN; rw [Finset.sum_boole]
  have hterm : ∀ i j : Fin m, x i * P.mSubMat i j * x j =
      P.q₀ ^ 2 * (∑ k : Fin m, (adjMat P.adj k i * x i) * (adjMat P.adj k j * x j)) -
      (P.q₀ ^ 2 / ((m : ℝ) - 1)) * ((((inN P.adj i).card : ℝ) * x i) * (((inN P.adj j).card : ℝ) * x j)) +
      x i * x j - (if i = j then (x i) ^ 2 else 0) := fun i j => by
    simp only [PurePSDCriticalCore.mSubMat, Matrix.of_apply]
    have hsum : x i * (∑ k, adjMat P.adj k i * adjMat P.adj k j) * x j =
        ∑ k, (adjMat P.adj k i * x i) * (adjMat P.adj k j * x j) := by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have : x i * (P.q₀ ^ 2 * ((∑ k, adjMat P.adj k i * adjMat P.adj k i) -
          (((inN P.adj i).card : ℝ) * ((inN P.adj i).card : ℝ)) / ((m : ℝ) - 1)) + (1 - 1)) * x i =
          P.q₀ ^ 2 * (x i * (∑ k, adjMat P.adj k i * adjMat P.adj k i) * x i) -
          (P.q₀ ^ 2 / ((m : ℝ) - 1)) * ((((inN P.adj i).card : ℝ) * x i) * (((inN P.adj i).card : ℝ) * x i)) := by ring
      rw [this, hsum]; ring
    · simp only [hij, ↓reduceIte]
      have : x i * (P.q₀ ^ 2 * ((∑ k, adjMat P.adj k i * adjMat P.adj k j) -
          (((inN P.adj i).card : ℝ) * ((inN P.adj j).card : ℝ)) / ((m : ℝ) - 1)) + (1 - 0)) * x j =
          P.q₀ ^ 2 * (x i * (∑ k, adjMat P.adj k i * adjMat P.adj k j) * x j) -
          (P.q₀ ^ 2 / ((m : ℝ) - 1)) * ((((inN P.adj i).card : ℝ) * x i) * (((inN P.adj j).card : ℝ) * x j)) +
          x i * x j := by ring
      rw [this, hsum]; ring
  simp_rw [hterm]
  have hsplit : ∑ i : Fin m, ∑ j : Fin m,
      (P.q₀ ^ 2 * (∑ k : Fin m, (adjMat P.adj k i * x i) * (adjMat P.adj k j * x j)) -
        (P.q₀ ^ 2 / ((m : ℝ) - 1)) * ((((inN P.adj i).card : ℝ) * x i) * (((inN P.adj j).card : ℝ) * x j)) +
        x i * x j - (if i = j then (x i) ^ 2 else 0)) =
      P.q₀ ^ 2 * (∑ i, ∑ j, ∑ k, (adjMat P.adj k i * x i) * (adjMat P.adj k j * x j)) -
      (P.q₀ ^ 2 / ((m : ℝ) - 1)) * (∑ i, ∑ j, (((inN P.adj i).card : ℝ) * x i) * (((inN P.adj j).card : ℝ) * x j)) +
      (∑ i, ∑ j, x i * x j) - (∑ i, ∑ j, if i = j then (x i) ^ 2 else 0) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit]
  have hS1 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (adjMat P.adj k i * x i) * (adjMat P.adj k j * x j) =
      ∑ k : Fin m, (matVec (adjMat P.adj) x k) ^ 2 := by
    calc ∑ i, ∑ j, ∑ k, (adjMat P.adj k i * x i) * (adjMat P.adj k j * x j)
        = ∑ i, ∑ k, ∑ j, (adjMat P.adj k i * x i) * (adjMat P.adj k j * x j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, (adjMat P.adj k i * x i) * (adjMat P.adj k j * x j) := Finset.sum_comm
      _ = ∑ k, (matVec (adjMat P.adj) x k) ^ 2 := Finset.sum_congr rfl fun k _ => by
            unfold matVec; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hS2 : ∑ i : Fin m, ∑ j : Fin m, (((inN P.adj i).card : ℝ) * x i) * (((inN P.adj j).card : ℝ) * x j) =
      (∑ k : Fin m, matVec (adjMat P.adj) x k) ^ 2 := by
    have hsum : ∑ i : Fin m, ((inN P.adj i).card : ℝ) * x i = ∑ k : Fin m, matVec (adjMat P.adj) x k := by
      unfold matVec; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hdi i]
    rw [← hsum, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hS3 : ∑ i : Fin m, ∑ j : Fin m, x i * x j = (∑ i : Fin m, x i) ^ 2 := by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hS4 : ∑ i : Fin m, ∑ j : Fin m, (if i = j then (x i) ^ 2 else 0) = ∑ i : Fin m, (x i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  unfold mSubMatFormR; rw [Fintype.card_fin, hS1, hS2, hS3, hS4]; ring

/-- **Symmetric Matrix Realization of `M̃_{Φ_{q₀}}(D)` on `PurePSDCriticalObstruction q m`:** -/
def PurePSDCriticalObstruction.mSubMat {q m : ℕ} (P : PurePSDCriticalObstruction q m) :
    Matrix (Fin m) (Fin m) ℝ :=
  P.toPurePSDCriticalCore.mSubMat

lemma PurePSDCriticalObstruction.mSubMat_isHermitian {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) : P.mSubMat.IsHermitian :=
  P.toPurePSDCriticalCore.mSubMat_isHermitian

lemma PurePSDCriticalObstruction.mSubMat_quad_eq {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (x : Fin m → ℝ) :
    let _ := P.decAdj
    ∑ i : Fin m, ∑ j : Fin m, x i * P.mSubMat i j * x j = mSubMatFormR (adjMat P.adj) P.q₀ x :=
  P.toPurePSDCriticalCore.mSubMat_quad_eq x

/-- **Theorem C2 Wired Directly to Every `PurePSDCriticalCore q m` (Harmonic-Spectrum & Spectral-Gap Lower Bound):** -/
theorem PurePSDCriticalCore.harmonic_eig_and_gap_bound {q m : ℕ}
    (P : PurePSDCriticalCore q m) :
    let hM := P.mSubMat_isHermitian
    let c : ℝ := (q : ℝ) ^ 2 / P.q₀ ^ 2
    let γ : ℝ := c - 1
    ∃ k₀ : Fin m, hM.eigenvalues k₀ = 0 ∧ (∀ k, k ≠ k₀ → 0 < hM.eigenvalues k) ∧
      (∑ k ∈ Finset.univ.erase k₀, 1 / (c * hM.eigenvalues k + γ)) ≤
        (∑ u : Fin m, (P.w u) ^ 2) / (γ * (1 - ∑ u : Fin m, (P.w u) ^ 2)) ∧
      (∀ k : Fin m, k ≠ k₀ →
        (1 - P.q₀ ^ 2 / (q : ℝ) ^ 2) * (1 / (∑ u : Fin m, (P.w u) ^ 2) - 2) ≤ hM.eigenvalues k) := by
  let _ := P.decAdj
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < q)
  set c : ℝ := (q : ℝ) ^ 2 / P.q₀ ^ 2
  set γ : ℝ := c - 1
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos hq_pos) (sq_pos_of_pos hq₀_pos)
  have hγ_pos : 0 < γ := by
    dsimp [γ, c]; rw [sub_pos, one_lt_div (sq_pos_of_pos hq₀_pos)]; nlinarith [P.hq₀_lt]
  have hM_psd : ∀ x : Fin m → ℝ, 0 ≤ ∑ i, ∑ j, x i * P.mSubMat i j * x j := fun x => by
    rw [P.mSubMat_quad_eq x]
    set s : ℝ := P.q₀ * (∑ u : Fin m, matVec (adjMat P.adj) x u) / ((m : ℝ) - 1)
    have h1 := P.hPSD x s
    rw [normUsqShiftR_eq_normUsqShiftMat,
      normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; omega)] at h1
    rw [Fintype.card_fin] at h1; simp only [s, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h1
    exact h1
  have hker : ∀ x : Fin m → ℝ,
      (∑ i, ∑ j, x i * P.mSubMat i j * x j = 0) ↔ ∃ a : ℝ, ∀ u, x u = a * P.w u := fun x => by
    rw [P.mSubMat_quad_eq x]; exact P.ker_eq_span_w x
  have hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ c * (∑ i, ∑ j, y i * P.mSubMat i j * y j) + γ * ((∑ u, (y u) ^ 2) - (∑ u, y u) ^ 2) := fun v y hyv => by
    rw [P.mSubMat_quad_eq y]
    have hdec := P.mSubMatFormR_q_eq_decomp y
    have hp := P.proper_submatrix_PSD v y hyv
    dsimp only at hdec hp; dsimp only [c, γ] at *; linarith
  obtain ⟨k₀, hk₀, hk_pos, hharm⟩ :=
    EllipsoidSpectral.ellipsoid_harmonic_spectrum_bound (by omega) P.mSubMat P.mSubMat_isHermitian
      hM_psd P.w P.hw_pos P.hw_sum hker hc_pos hγ_pos hsub_psd
  refine ⟨k₀, hk₀, hk_pos, hharm, fun k hkk0 => ?_⟩
  set W2 : ℝ := ∑ u : Fin m, (P.w u) ^ 2
  have hW2_pos : 0 < W2 :=
    Finset.sum_pos (fun u _ => sq_pos_of_pos (P.hw_pos u)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have h1mW2_pos : 0 < 1 - W2 := EllipsoidSpectral.one_sub_sum_sq_pos (by omega) P.w P.hw_pos P.hw_sum
  have hlam_pos : 0 < c * P.mSubMat_isHermitian.eigenvalues k + γ := by
    linarith [mul_pos hc_pos (hk_pos k hkk0)]
  have hsingle : 1 / (c * P.mSubMat_isHermitian.eigenvalues k + γ) ≤ W2 / (γ * (1 - W2)) := by
    have hle : 1 / (c * P.mSubMat_isHermitian.eigenvalues k + γ) ≤
        ∑ j ∈ Finset.univ.erase k₀, 1 / (c * P.mSubMat_isHermitian.eigenvalues j + γ) :=
      Finset.single_le_sum (f := fun j => 1 / (c * P.mSubMat_isHermitian.eigenvalues j + γ))
        (fun j hj => one_div_nonneg.mpr (by
          have := hk_pos j (Finset.mem_erase.mp hj).1; linarith [mul_pos hc_pos this]))
        (Finset.mem_erase.mpr ⟨hkk0, Finset.mem_univ k⟩)
    exact hle.trans hharm
  have hcross : γ * (1 - W2) ≤ W2 * (c * P.mSubMat_isHermitian.eigenvalues k + γ) := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsingle (mul_pos hγ_pos h1mW2_pos).le) hlam_pos.le
    have h1 : γ * (1 - W2) * (1 / (c * P.mSubMat_isHermitian.eigenvalues k + γ)) *
        (c * P.mSubMat_isHermitian.eigenvalues k + γ) = γ * (1 - W2) := by field_simp [hlam_pos.ne']
    have h2 : γ * (1 - W2) * (W2 / (γ * (1 - W2))) * (c * P.mSubMat_isHermitian.eigenvalues k + γ) =
        W2 * (c * P.mSubMat_isHermitian.eigenvalues k + γ) := by
      field_simp [(mul_pos hγ_pos h1mW2_pos).ne']
    linarith
  have h2 : γ * (1 - 2 * W2) ≤ W2 * c * P.mSubMat_isHermitian.eigenvalues k := by linarith
  have hdiv := (div_le_iff₀ (mul_pos hW2_pos hc_pos)).mpr (by linarith : γ * (1 - 2 * W2) ≤ P.mSubMat_isHermitian.eigenvalues k * (W2 * c))
  have heq : γ * (1 - 2 * W2) / (W2 * c) = (1 - P.q₀ ^ 2 / (q : ℝ) ^ 2) * (1 / W2 - 2) := by
    dsimp only [γ, c]; field_simp [hq₀_pos.ne', hq_pos.ne', hW2_pos.ne']
  linarith

/-- **Theorem C2 Wired Directly to Every `PurePSDCriticalObstruction q m`:** -/
theorem PurePSDCriticalObstruction.harmonic_eig_and_gap_bound {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) :
    let hM := P.mSubMat_isHermitian
    let c : ℝ := (q : ℝ) ^ 2 / P.q₀ ^ 2
    let γ : ℝ := c - 1
    ∃ k₀ : Fin m, hM.eigenvalues k₀ = 0 ∧ (∀ k, k ≠ k₀ → 0 < hM.eigenvalues k) ∧
      (∑ k ∈ Finset.univ.erase k₀, 1 / (c * hM.eigenvalues k + γ)) ≤
        (∑ u : Fin m, (P.w u) ^ 2) / (γ * (1 - ∑ u : Fin m, (P.w u) ^ 2)) ∧
      (∀ k : Fin m, k ≠ k₀ →
        (1 - P.q₀ ^ 2 / (q : ℝ) ^ 2) * (1 / (∑ u : Fin m, (P.w u) ^ 2) - 2) ≤ hM.eigenvalues k) :=
  P.toPurePSDCriticalCore.harmonic_eig_and_gap_bound

/-- **Corollary C2c (Zero-Eigenvalue Closed-Form HM-AM Trace Bound on Every `PurePSDCriticalObstruction q m`):**
    Directly sharpens Part 24's `1/(4(m-2))` using `∑_u d⁻(u)(m - 1 - d⁻(u))` and `‖w‖²` with ZERO
    eigenvalues in the statement! -/
theorem PurePSDCriticalObstruction.hmam_inv_q0_sq_bound {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) :
    let _ := P.decAdj
    let W2 : ℝ := ∑ u : Fin m, (P.w u) ^ 2
    (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * (((m : ℝ) - 1) ^ 2 * (1 - W2) - ((m : ℝ) - 1) * W2) ≤
      W2 * (∑ u : Fin m, ((inN P.adj u).card : ℝ) * ((m : ℝ) - 1 - ((inN P.adj u).card : ℝ)) / ((m : ℝ) - 1)) := by
  let _ := P.decAdj
  dsimp only
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < q)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by have : (4 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hm4); linarith
  set c : ℝ := (q : ℝ) ^ 2 / P.q₀ ^ 2
  set γ : ℝ := c - 1
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos hq_pos) (sq_pos_of_pos hq₀_pos)
  have hγ_pos : 0 < γ := by
    dsimp [γ, c]; rw [sub_pos, one_lt_div (sq_pos_of_pos hq₀_pos)]; nlinarith [P.hq₀_lt]
  have hM_psd : ∀ x : Fin m → ℝ, 0 ≤ ∑ i, ∑ j, x i * P.mSubMat i j * x j := fun x => by
    rw [P.mSubMat_quad_eq x]
    set s : ℝ := P.q₀ * (∑ u : Fin m, matVec (adjMat P.adj) x u) / ((m : ℝ) - 1)
    have h1 := P.hPSD x s
    rw [normUsqShiftR_eq_normUsqShiftMat,
      normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; omega)] at h1
    rw [Fintype.card_fin] at h1; simp only [s, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h1
    exact h1
  have hker : ∀ x : Fin m → ℝ,
      (∑ i, ∑ j, x i * P.mSubMat i j * x j = 0) ↔ ∃ a : ℝ, ∀ u, x u = a * P.w u := fun x => by
    rw [P.mSubMat_quad_eq x]; exact P.ker_eq_span_w x
  have hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ c * (∑ i, ∑ j, y i * P.mSubMat i j * y j) + γ * ((∑ u, (y u) ^ 2) - (∑ u, y u) ^ 2) := fun v y hyv => by
    rw [P.mSubMat_quad_eq y]
    have hdec := P.mSubMatFormR_q_eq_decomp y
    have hp := P.proper_submatrix_PSD v y hyv
    dsimp only at hdec hp; dsimp only [c, γ] at *; linarith
  have htr_bd := EllipsoidSpectral.ellipsoid_hmam_trace_bound (by omega) P.mSubMat P.mSubMat_isHermitian
    hM_psd P.w P.hw_pos P.hw_sum hker hc_pos hγ_pos hsub_psd
  have htrace : P.mSubMat.trace = P.q₀ ^ 2 *
      ∑ u : Fin m, ((inN P.adj u).card : ℝ) * ((m : ℝ) - 1 - ((inN P.adj u).card : ℝ)) / ((m : ℝ) - 1) := by
    simp only [Matrix.trace, Matrix.diag, PurePSDCriticalObstruction.mSubMat, PurePSDCriticalCore.mSubMat,
      Matrix.of_apply, ↓reduceIte, sub_self, add_zero, ← Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun u _ => ?_
    have hA2 : ∑ k : Fin m, adjMat P.adj k u * adjMat P.adj k u = ((inN P.adj u).card : ℝ) := by
      have h1 : ∀ k, adjMat P.adj k u * adjMat P.adj k u = if P.adj k u then (1 : ℝ) else 0 := fun k => by
        unfold adjMat; split_ifs <;> norm_num
      simp_rw [h1, Finset.sum_boole]; rfl
    rw [hA2]; field_simp [hm1_pos.ne']
  rw [htrace] at htr_bd
  set W2 : ℝ := ∑ u : Fin m, (P.w u) ^ 2
  set T : ℝ := ∑ u : Fin m, ((inN P.adj u).card : ℝ) * ((m : ℝ) - 1 - ((inN P.adj u).card : ℝ)) / ((m : ℝ) - 1)
  have hdiv := mul_le_mul_of_nonneg_left htr_bd (one_div_nonneg.mpr (sq_nonneg (q : ℝ)))
  have hlhs : 1 / (q : ℝ) ^ 2 * (γ * (((m : ℝ) - 1) ^ 2 * (1 - W2) - ((m : ℝ) - 1) * W2)) =
      (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * (((m : ℝ) - 1) ^ 2 * (1 - W2) - ((m : ℝ) - 1) * W2) := by
    dsimp only [γ, c]; field_simp [hq₀_pos.ne', hq_pos.ne']
  have hrhs : 1 / (q : ℝ) ^ 2 * (c * W2 * (P.q₀ ^ 2 * T)) = W2 * T := by
    dsimp only [c]; field_simp [hq₀_pos.ne', hq_pos.ne']
  linarith

/-- **Theorem C4 (Exact All-`K` Multi-Vertex Deletion Master Identity — ALL `q ≥ 3`, ALL `1 ≤ |K| ≤ m - 2`):**
    Deleting ANY proper nonempty set `K` (`|K| ≤ m - 2`, `E = V \ K`, `a_u = ∑_{v ∈ N⁺(u) ∩ K} w_v`)
    cancels all cross-terms `∑_{u ∈ E} r_u a_u` via `hKKT`, unifying 1-vertex deletion (`|K| = 1`)
    with exact zero-slack chordless-`C_{q+1}` restriction (`K = V \ C_{q+1}`). -/
theorem PurePSDCriticalObstruction.kVertexDeletion_exact_identity {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (K : Finset (Fin m))
    (hKne : K.Nonempty) (hKle : K.card ≤ m - 2) :
    let _ := P.decAdj
    let E : Finset (Fin m) := Finset.univ \ K
    let WK : ℝ := ∑ v ∈ K, P.w v
    let RK : ℝ := ∑ v ∈ K, P.r v
    let SK : ℝ := WK ^ 2 - ∑ v ∈ K, (P.w v) ^ 2
    let SE : ℝ := (∑ u ∈ E, P.w u) ^ 2 - ∑ u ∈ E, (P.w u) ^ 2
    let a : Fin m → ℝ := fun u => ∑ v ∈ outN P.adj u ∩ K, P.w v
    (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * SE +
      ((∑ u ∈ E, a u) - RK / P.q₀) ^ 2 / ((E.card : ℝ) - 1) +
      (2 / P.q₀) * (∑ u ∈ K, ∑ v ∈ K, adjMat P.adj u v * P.r u * P.w v) +
      (∑ v ∈ K, (P.r v) ^ 2) / P.q₀ ^ 2 ≤
    SK / P.q₀ ^ 2 + ∑ u ∈ E, (a u) ^ 2 := by
  let _ := P.decAdj
  dsimp only
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < q)
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  set E : Finset (Fin m) := Finset.univ \ K
  have hE_card_nat : E.card = m - K.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin]
  have hE_ge2 : 2 ≤ E.card := by omega
  have hE_lt : E.card < m := by have := Finset.card_pos.mpr hKne; omega
  have hE1_pos : (0 : ℝ) < (E.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hE_ge2
    linarith
  set WK : ℝ := ∑ v ∈ K, P.w v
  set RK : ℝ := ∑ v ∈ K, P.r v
  set SK : ℝ := WK ^ 2 - ∑ v ∈ K, (P.w v) ^ 2
  set SE : ℝ := (∑ u ∈ E, P.w u) ^ 2 - ∑ u ∈ E, (P.w u) ^ 2
  set a : Fin m → ℝ := fun u => ∑ v ∈ outN P.adj u ∩ K, P.w v
  let Vsub := {u : Fin m // u ∈ E}
  have hcard_sub : Fintype.card Vsub = E.card := Fintype.card_coe E
  let adjSub : Vsub → Vsub → Prop := fun x y => P.adj x.1 y.1
  let _ : DecidableRel adjSub := fun x y => P.decAdj x.1 y.1
  have hsum_bij : ∀ f : Fin m → ℝ, ∑ x : Vsub, f x.1 = ∑ u ∈ E, f u := fun f =>
    Finset.sum_coe_sort E f
  set WE : ℝ := ∑ u ∈ E, P.w u
  have hWE_pos : 0 < WE := Finset.sum_pos (fun u _ => P.hw_pos u) (Finset.card_pos.mp (by omega))
  set δ : ℝ := -((q : ℝ) * ((∑ u ∈ E, a u) - RK / P.q₀)) / ((E.card : ℝ) - 1)
  set s : ℝ := ((q : ℝ) / P.q₀) * P.t + δ
  -- By P.hIH_frac E.card on D[E] with w|_E: 0 ≤ normUsqShiftR q adjSub (w|_E) s!
  have hdel_nn : 0 ≤ (∑ u ∈ E, (s - (q : ℝ) * ∑ z ∈ outN P.adj u ∩ E, P.w z) ^ 2) - s ^ 2 + SE := by
    let xhat : Vsub → ℝ := fun x => P.w x.1 / WE
    have hxhat_nn : ∀ x, 0 ≤ xhat x := fun x => div_nonneg (P.hw_pos x.1).le hWE_pos.le
    have hxhat_sum : ∑ x : Vsub, xhat x = 1 := by
      dsimp [xhat]; rw [← Finset.sum_div, hsum_bij P.w, div_self hWE_pos.ne']
    have hnn := mSubFracCopos_transport (P.hIH_frac E.card hE_ge2 hE_lt) hcard_sub
      adjSub (isQFree_subtype P.hfree _) (adjMat adjSub)
      (fun x y => ⟨by unfold adjMat; split_ifs <;> norm_num, le_rfl⟩)
      xhat hxhat_nn hxhat_sum
    have hshift_hat : 0 ≤ normUsqShiftR (q : ℝ) adjSub xhat (s / WE) := by
      rw [normUsqShiftR_eq_normUsqShiftMat]
      have hle := mSubMatFormR_le_normUsqShiftMat (by rw [hcard_sub]; exact hE_ge2) (q : ℝ) (adjMat adjSub) xhat (s / WE)
      rw [← mSubMatFormR_eq_mSubMatForm] at hnn; linarith
    have hsc := normUsqShiftR_smul (q : ℝ) adjSub WE xhat (s / WE)
    have hf : (fun x : Vsub => WE * xhat x) = fun x => P.w x.1 := funext fun x => mul_div_cancel₀ _ hWE_pos.ne'
    have ht : WE * (s / WE) = s := mul_div_cancel₀ _ hWE_pos.ne'
    rw [hf, ht] at hsc
    have hsub_nn : 0 ≤ normUsqShiftR (q : ℝ) adjSub (fun x => P.w x.1) s := by
      rw [hsc]; exact mul_nonneg (sq_nonneg WE) hshift_hat
    have hout_E : ∀ x : Vsub, ∑ y ∈ outN adjSub x, P.w y.1 = ∑ z ∈ outN P.adj x.1 ∩ E, P.w z := fun x =>
      Finset.sum_bij (fun y _ => y.1)
        (fun y hy => Finset.mem_inter.mpr ⟨mem_outN.mpr ((mem_outN (adj := adjSub)).mp hy), y.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun z hz => ⟨⟨z, (Finset.mem_inter.mp hz).2⟩, (mem_outN (adj := adjSub)).mpr ((mem_outN (adj := P.adj)).mp (Finset.mem_inter.mp hz).1), rfl⟩)
        (fun _ _ => rfl)
    unfold normUsqShiftR at hsub_nn
    simp_rw [hout_E] at hsub_nn
    rw [hsum_bij (fun u => (s - (q : ℝ) * ∑ z ∈ outN P.adj u ∩ E, P.w z) ^ 2),
      hsum_bij P.w, hsum_bij (fun u => (P.w u) ^ 2)] at hsub_nn
    dsimp only [SE]; linarith
  -- Partition univ = E ∪ K (disjoint)!
  have hEK_disj : Disjoint E K := Finset.sdiff_disjoint
  have hEK_union : E ∪ K = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ K)
  have hsplit_univ : ∀ f : Fin m → ℝ, (∑ u ∈ E, f u) + (∑ v ∈ K, f v) = ∑ u : Fin m, f u := fun f => by
    rw [← Finset.sum_union hEK_disj, hEK_union]
  have hnorm : (∑ u : Fin m, (P.r u) ^ 2) + 1 = (∑ u : Fin m, (P.w u) ^ 2) + P.t ^ 2 := by
    have hz := P.hzero
    unfold normUsqShiftR at hz
    have hsum_eq : ∑ u : Fin m, (P.t - P.q₀ * ∑ z ∈ outN P.adj u, P.w z) ^ 2 = ∑ u : Fin m, (P.r u) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [P.hr_def u, matVec_adjMat_eq_outN]
    rw [hsum_eq, P.hw_sum, one_pow] at hz; linarith
  have hWE_eq : WE = 1 - WK := by linarith [hsplit_univ P.w, P.hw_sum]
  have hS_split : 1 - ∑ u : Fin m, (P.w u) ^ 2 = SE + 2 * (∑ v ∈ K, P.w v * (1 - P.w v)) - SK := by
    have h1 := hsplit_univ (fun u => (P.w u) ^ 2)
    have h2 : ∑ v ∈ K, P.w v * (1 - P.w v) = WK - ∑ v ∈ K, (P.w v) ^ 2 := by
      have ht : ∀ v, P.w v * (1 - P.w v) = P.w v - (P.w v) ^ 2 := fun v => by ring
      simp_rw [ht, Finset.sum_sub_distrib]; rfl
    have hSE_eq : SE = (1 - WK) ^ 2 - ∑ u ∈ E, (P.w u) ^ 2 := by
      dsimp only [SE]; rw [show ∑ u ∈ E, P.w u = WE from rfl, hWE_eq]
    rw [hSE_eq, h2]; dsimp only [SK]; linear_combination h1
  have hsum_rE : ∑ u ∈ E, P.r u = P.t - RK := by linarith [hsplit_univ P.r, P.hr_sum]
  have hsum_r2E : ∑ u ∈ E, (P.r u) ^ 2 = P.t ^ 2 - (1 - ∑ u : Fin m, (P.w u) ^ 2) - ∑ v ∈ K, (P.r v) ^ 2 := by
    linarith [hsplit_univ (fun u => (P.r u) ^ 2), hnorm]
  -- Exact cross term ∑_{u ∈ E} r_u a_u via hKKT!
  have hcross : ∑ u ∈ E, P.r u * a u =
      (1 / P.q₀) * (∑ v ∈ K, P.w v * (1 - P.w v)) - ∑ u ∈ K, ∑ v ∈ K, adjMat P.adj u v * P.r u * P.w v := by
    have h1 : ∑ u ∈ E, P.r u * a u = ∑ v ∈ K, P.w v * ∑ u ∈ E, adjMat P.adj u v * P.r u := by
      have ht : ∀ u ∈ E, P.r u * a u = ∑ v ∈ K, adjMat P.adj u v * P.r u * P.w v := fun u _ => by
        dsimp only [a]
        have hfilt : ∑ v ∈ outN P.adj u ∩ K, P.w v = ∑ v ∈ K, adjMat P.adj u v * P.w v := by
          have hsub : outN P.adj u ∩ K = K.filter (fun v => P.adj u v) := by
            ext v; simp [Finset.mem_inter, mem_outN, and_comm]
          rw [hsub, Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => by unfold adjMat; split_ifs <;> ring
        rw [hfilt, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      rw [Finset.sum_congr rfl ht, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
    have h2 : ∀ v ∈ K, ∑ u ∈ E, adjMat P.adj u v * P.r u =
        (1 - P.w v) / P.q₀ - ∑ u ∈ K, adjMat P.adj u v * P.r u := fun v _ => by
      have hsp := hsplit_univ (fun u => adjMat P.adj u v * P.r u)
      have hk := P.hKKT v
      have hdiv : ∑ u : Fin m, adjMat P.adj u v * P.r u = (1 - P.w v) / P.q₀ := by
        rw [eq_div_iff hq₀_pos.ne']; linarith
      linarith
    rw [h1, Finset.sum_congr rfl fun v hv => by rw [h2 v hv]]
    have ht : ∀ v ∈ K, P.w v * ((1 - P.w v) / P.q₀ - ∑ u ∈ K, adjMat P.adj u v * P.r u) =
        (1 / P.q₀) * (P.w v * (1 - P.w v)) - ∑ u ∈ K, adjMat P.adj u v * P.r u * P.w v := fun v _ => by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun u _ => by ring
    rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
  -- Rewrite each term s - q * (A_{D[E]} w|_E)_u = (q/q₀) r_u + q a_u + δ!
  have hterm_E : ∀ u ∈ E, s - (q : ℝ) * ∑ z ∈ outN P.adj u ∩ E, P.w z =
      ((q : ℝ) / P.q₀) * P.r u + (q : ℝ) * a u + δ := fun u _ => by
    have hsplit_out : ∑ z ∈ outN P.adj u, P.w z = (∑ z ∈ outN P.adj u ∩ E, P.w z) + a u := by
      have hd : Disjoint (outN P.adj u ∩ E) (outN P.adj u ∩ K) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hEK_disj
      have hu : (outN P.adj u ∩ E) ∪ (outN P.adj u ∩ K) = outN P.adj u := by
        rw [← Finset.inter_union_distrib_left, hEK_union, Finset.inter_univ]
      dsimp only [a]; rw [← Finset.sum_union hd, hu]
    have hru := P.hr_def u; rw [matVec_adjMat_eq_outN, hsplit_out] at hru
    dsimp only [s]; field_simp [hq₀_pos.ne'] at hru ⊢; nlinarith
  have hexpand : ∑ u ∈ E, (s - (q : ℝ) * ∑ z ∈ outN P.adj u ∩ E, P.w z) ^ 2 =
      ((q : ℝ) / P.q₀) ^ 2 * (∑ u ∈ E, (P.r u) ^ 2) +
      2 * ((q : ℝ) ^ 2 / P.q₀) * (∑ u ∈ E, P.r u * a u) +
      (q : ℝ) ^ 2 * (∑ u ∈ E, (a u) ^ 2) +
      2 * δ * (((q : ℝ) / P.q₀) * (∑ u ∈ E, P.r u) + (q : ℝ) * (∑ u ∈ E, a u)) +
      (E.card : ℝ) * δ ^ 2 := by
    rw [Finset.sum_congr rfl fun u hu => by rw [hterm_E u hu]]
    have ht : ∀ u, (((q : ℝ) / P.q₀) * P.r u + (q : ℝ) * a u + δ) ^ 2 =
        ((q : ℝ) / P.q₀) ^ 2 * (P.r u) ^ 2 + (2 * ((q : ℝ) ^ 2 / P.q₀)) * (P.r u * a u) +
        (q : ℝ) ^ 2 * (a u) ^ 2 + (2 * δ * ((q : ℝ) / P.q₀)) * P.r u +
        (2 * δ * (q : ℝ)) * a u + δ ^ 2 := fun u => by ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hexpand, hsum_rE, hsum_r2E, hS_split, hcross] at hdel_nn
  have hkey : 0 ≤ (q : ℝ) ^ 2 * ((SK / P.q₀ ^ 2 + ∑ u ∈ E, (a u) ^ 2) -
      ((1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * SE +
        ((∑ u ∈ E, a u) - RK / P.q₀) ^ 2 / ((E.card : ℝ) - 1) +
        (2 / P.q₀) * (∑ u ∈ K, ∑ v ∈ K, adjMat P.adj u v * P.r u * P.w v) +
        (∑ v ∈ K, (P.r v) ^ 2) / P.q₀ ^ 2)) := by
    have heq : (q : ℝ) ^ 2 * ((SK / P.q₀ ^ 2 + ∑ u ∈ E, (a u) ^ 2) -
        ((1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * SE +
          ((∑ u ∈ E, a u) - RK / P.q₀) ^ 2 / ((E.card : ℝ) - 1) +
          (2 / P.q₀) * (∑ u ∈ K, ∑ v ∈ K, adjMat P.adj u v * P.r u * P.w v) +
          (∑ v ∈ K, (P.r v) ^ 2) / P.q₀ ^ 2)) =
        ((q : ℝ) / P.q₀) ^ 2 * (P.t ^ 2 - (SE + 2 * (∑ v ∈ K, P.w v * (1 - P.w v)) - SK) - ∑ v ∈ K, (P.r v) ^ 2) +
        2 * ((q : ℝ) ^ 2 / P.q₀) * ((1 / P.q₀) * (∑ v ∈ K, P.w v * (1 - P.w v)) -
          ∑ u ∈ K, ∑ v ∈ K, adjMat P.adj u v * P.r u * P.w v) +
        (q : ℝ) ^ 2 * (∑ u ∈ E, (a u) ^ 2) +
        2 * δ * (((q : ℝ) / P.q₀) * (P.t - RK) + (q : ℝ) * (∑ u ∈ E, a u)) +
        (E.card : ℝ) * δ ^ 2 - s ^ 2 + SE := by
      dsimp only [s, δ]; field_simp [hq_pos.ne', hq₀_pos.ne', hE1_pos.ne']; ring
    linarith
  have hnn := nonneg_of_mul_nonneg_right hkey (sq_pos_of_pos hq_pos)
  linarith

/-- **Theorem C5 (Exact All-`q` Subset-Boundary Inequality — ALL Nonempty Proper `S ⊂neq V`):**
    For every nonempty proper `S ⊂neq V` with exterior boundary `B_S := ∑_{z ∈ N⁺(S) \ S} w_z`:
    `(max ((q / q₀) * t - q * B_S) 0)² ≤ ((∑_{x ∈ S} w_x)² - ∑_{x ∈ S} w_x²) + (q² / q₀²) ∑_{x ∈ S} r_x²`. -/
theorem PurePSDCriticalObstruction.subsetBoundary_ineq {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (S : Finset (Fin m))
    (hSne : S.Nonempty) (hSlt : S.card < m) :
    let _ := P.decAdj
    let B : Finset (Fin m) := (S.biUnion (outN P.adj)) \ S
    (max (((q : ℝ) / P.q₀) * P.t - (q : ℝ) * ∑ z ∈ B, P.w z) 0) ^ 2 ≤
      ((∑ x ∈ S, P.w x) ^ 2 - ∑ x ∈ S, (P.w x) ^ 2) +
        ((q : ℝ) ^ 2 / P.q₀ ^ 2) * ∑ x ∈ S, (P.r x) ^ 2 := by
  let _ := P.decAdj
  dsimp only
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < q)
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  set B : Finset (Fin m) := (S.biUnion (outN P.adj)) \ S
  set s : ℝ := ((q : ℝ) / P.q₀) * P.t - (q : ℝ) * ∑ z ∈ B, P.w z
  by_cases hs_nn : s ≤ 0
  · rw [max_eq_right hs_nn, zero_pow (by decide)]
    have h1 : 0 ≤ (∑ x ∈ S, P.w x) ^ 2 - ∑ x ∈ S, (P.w x) ^ 2 := by
      have hle := sum_sq_le_sq_sum_of_nonneg (fun x : {u // u ∈ S} => P.w x.1) (fun x => (P.hw_pos x.1).le)
      rw [Finset.sum_coe_sort S P.w, Finset.sum_coe_sort S (fun x => (P.w x) ^ 2)] at hle; linarith
    have h2 : 0 ≤ ((q : ℝ) ^ 2 / P.q₀ ^ 2) * ∑ x ∈ S, (P.r x) ^ 2 :=
      mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  · push Not at hs_nn
    rw [max_eq_left hs_nn.le]
    -- Every x ∈ S has (A_{D[S]} w|_S)_x ≥ (t - r_x)/q₀ - w(B), so s - q (A_{D[S]} w|_S)_x ≤ (q/q₀) r_x!
    have hpt : ∀ x ∈ S, max (s - (q : ℝ) * ∑ z ∈ outN P.adj x ∩ S, P.w z) 0 ≤ ((q : ℝ) / P.q₀) * P.r x := by
      intro x hxS
      have hsub_B : outN P.adj x \ S ⊆ B := fun z hz => by
        obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hxS, hz1⟩, hz2⟩
      have hout_split : ∑ z ∈ outN P.adj x, P.w z =
          (∑ z ∈ outN P.adj x ∩ S, P.w z) + ∑ z ∈ outN P.adj x \ S, P.w z := by
        have hd : Disjoint (outN P.adj x ∩ S) (outN P.adj x \ S) := Finset.disjoint_left.mpr fun z h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hu : (outN P.adj x ∩ S) ∪ (outN P.adj x \ S) = outN P.adj x := by
          ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        rw [← Finset.sum_union hd, hu]
      have hle_B : ∑ z ∈ outN P.adj x \ S, P.w z ≤ ∑ z ∈ B, P.w z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_B fun z _ _ => (P.hw_pos z).le
      have hru := P.hr_def x; rw [matVec_adjMat_eq_outN, hout_split] at hru
      have harg : s - (q : ℝ) * ∑ z ∈ outN P.adj x ∩ S, P.w z ≤ ((q : ℝ) / P.q₀) * P.r x := by
        dsimp only [s]
        have hq₀_ne : P.q₀ ≠ 0 := hq₀_pos.ne'
        have hmul : (q : ℝ) * ((P.t - P.r x) / P.q₀) = ((q : ℝ) / P.q₀) * P.t - ((q : ℝ) / P.q₀) * P.r x := by
          field_simp [hq₀_ne]
        have hdiv : (∑ z ∈ outN P.adj x ∩ S, P.w z) + ∑ z ∈ outN P.adj x \ S, P.w z = (P.t - P.r x) / P.q₀ := by
          rw [eq_div_iff hq₀_ne]; linarith
        nlinarith
      exact max_le harg (mul_nonneg (div_nonneg hq_pos.le hq₀_pos.le) (P.hr_pos x).le)
    -- Case |S| = 1 vs |S| ≥ 2!
    by_cases hS1 : S.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS1
      have hnot : x ∉ outN P.adj x := fun h => isQFree_irrefl (by have := P.hq; omega) P.hfree x (mem_outN.mp h)
      have hinter : outN P.adj x ∩ {x} = ∅ := by ext z; simp [hnot]
      have hp := hpt x (Finset.mem_singleton_self x)
      rw [hinter, Finset.sum_empty, mul_zero, sub_zero, max_eq_left hs_nn.le] at hp
      simp only [Finset.sum_singleton, sub_self, zero_add]
      have hsq : s ^ 2 ≤ (((q : ℝ) / P.q₀) * P.r x) ^ 2 := by nlinarith [hs_nn]
      have hr : (((q : ℝ) / P.q₀) * P.r x) ^ 2 = ((q : ℝ) ^ 2 / P.q₀ ^ 2) * (P.r x) ^ 2 := by ring
      linarith
    · have hS2 : 2 ≤ S.card := by have := Finset.card_pos.mpr hSne; omega
      let Vsub := {u : Fin m // u ∈ S}
      have hcard_sub : Fintype.card Vsub = S.card := Fintype.card_coe S
      let adjSub : Vsub → Vsub → Prop := fun a b => P.adj a.1 b.1
      let _ : DecidableRel adjSub := fun a b => P.decAdj a.1 b.1
      set WS : ℝ := ∑ x ∈ S, P.w x
      have hWS_pos : 0 < WS := Finset.sum_pos (fun x _ => P.hw_pos x) hSne
      let xhat : Vsub → ℝ := fun a => P.w a.1 / WS
      have hxhat_nn : ∀ a, 0 ≤ xhat a := fun a => div_nonneg (P.hw_pos a.1).le hWS_pos.le
      have hxhat_sum : ∑ a : Vsub, xhat a = 1 := by
        dsimp [xhat]; rw [← Finset.sum_div, Finset.sum_coe_sort S P.w, div_self hWS_pos.ne']
      obtain ⟨Bmat, hBbox, hBeq⟩ := normUsqShiftPos_eq_matBox_attained (q : ℝ) hq_pos adjSub xhat hxhat_nn
        (s / WS) (div_nonneg hs_nn.le hWS_pos.le)
      have hnn := mSubFracCopos_transport (P.hIH_frac S.card hS2 hSlt) hcard_sub
        adjSub (isQFree_subtype P.hfree _) Bmat hBbox xhat hxhat_nn hxhat_sum
      have hpos_nn : 0 ≤ normUsqShiftPos (q : ℝ) adjSub xhat (s / WS) := by
        rw [← hBeq]
        have hle := mSubMatFormR_le_normUsqShiftMat (by rw [hcard_sub]; exact hS2) (q : ℝ) Bmat xhat (s / WS)
        rw [← mSubMatFormR_eq_mSubMatForm] at hnn; linarith
      have hscale : 0 ≤ WS ^ 2 * normUsqShiftPos (q : ℝ) adjSub xhat (s / WS) :=
        mul_nonneg (sq_nonneg WS) hpos_nn
      have hout_S : ∀ a : Vsub, ∑ b ∈ outN adjSub a, P.w b.1 = ∑ z ∈ outN P.adj a.1 ∩ S, P.w z := fun a =>
        Finset.sum_bij (fun b _ => b.1)
          (fun b hb => Finset.mem_inter.mpr ⟨mem_outN.mpr ((mem_outN (adj := adjSub)).mp hb), b.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun z hz => ⟨⟨z, (Finset.mem_inter.mp hz).2⟩, (mem_outN (adj := adjSub)).mpr ((mem_outN (adj := P.adj)).mp (Finset.mem_inter.mp hz).1), rfl⟩)
          (fun _ _ => rfl)
      have heq_scale : WS ^ 2 * normUsqShiftPos (q : ℝ) adjSub xhat (s / WS) =
          (∑ x ∈ S, (max (s - (q : ℝ) * ∑ z ∈ outN P.adj x ∩ S, P.w z) 0) ^ 2) - s ^ 2 +
            (WS ^ 2 - ∑ x ∈ S, (P.w x) ^ 2) := by
        unfold normUsqShiftPos
        have h1 : WS ^ 2 * ∑ a : Vsub, (max (s / WS - (q : ℝ) * ∑ b ∈ outN adjSub a, xhat b) 0) ^ 2 =
            ∑ x ∈ S, (max (s - (q : ℝ) * ∑ z ∈ outN P.adj x ∩ S, P.w z) 0) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hd : ∑ b ∈ outN adjSub a, xhat b = (∑ z ∈ outN P.adj a.1 ∩ S, P.w z) / WS := by
            dsimp [xhat]; rw [← Finset.sum_div, hout_S a]
          rw [hd]
          have hWSne : WS ≠ 0 := hWS_pos.ne'
          have harg : s / WS - (q : ℝ) * ((∑ z ∈ outN P.adj a.1 ∩ S, P.w z) / WS) =
              (s - (q : ℝ) * ∑ z ∈ outN P.adj a.1 ∩ S, P.w z) / WS := by field_simp [hWSne]
          rw [harg]
          by_cases hpos : 0 ≤ s - (q : ℝ) * ∑ z ∈ outN P.adj a.1 ∩ S, P.w z
          · rw [max_eq_left (div_nonneg hpos hWS_pos.le), max_eq_left hpos]; field_simp [hWSne]
          · push Not at hpos
            rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hpos.le hWS_pos.le), max_eq_right hpos.le]; ring
        have h2 : WS ^ 2 * ∑ a : Vsub, (xhat a) ^ 2 = ∑ x ∈ S, (P.w x) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun a _ => by dsimp [xhat]; field_simp [hWS_pos.ne']
        have h3 : WS ^ 2 * (s / WS) ^ 2 = s ^ 2 := by field_simp [hWS_pos.ne']
        rw [hxhat_sum, one_pow, mul_sub, mul_add, mul_sub, h1, h2, h3]; ring
      have hsum_bd : ∑ x ∈ S, (max (s - (q : ℝ) * ∑ z ∈ outN P.adj x ∩ S, P.w z) 0) ^ 2 ≤
          ((q : ℝ) ^ 2 / P.q₀ ^ 2) * ∑ x ∈ S, (P.r x) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x hx => ?_
        have h1 := hpt x hx
        have hnn_m : 0 ≤ max (s - (q : ℝ) * ∑ z ∈ outN P.adj x ∩ S, P.w z) 0 := le_max_right _ _
        have hsq : (max (s - (q : ℝ) * ∑ z ∈ outN P.adj x ∩ S, P.w z) 0) ^ 2 ≤
            (((q : ℝ) / P.q₀) * P.r x) ^ 2 := by nlinarith
        have hr : (((q : ℝ) / P.q₀) * P.r x) ^ 2 = ((q : ℝ) ^ 2 / P.q₀ ^ 2) * (P.r x) ^ 2 := by ring
        linarith
      linarith

/-- **Corollary C5a (All-`q` Pointwise Second-Neighborhood Floor at EVERY Vertex `v`):** -/
theorem PurePSDCriticalObstruction.secondNeighborhood_floor_allq {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (v : Fin m) :
    let _ := P.decAdj
    (max (((q : ℝ) / P.q₀) * P.t - (q : ℝ) * ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj v, P.w z) 0) ^ 2 ≤
      ((matVec (adjMat P.adj) P.w v) ^ 2 - ∑ x ∈ outN P.adj v, (P.w x) ^ 2) +
        ((q : ℝ) ^ 2 / P.q₀ ^ 2) * ∑ x ∈ outN P.adj v, (P.r x) ^ 2 := by
  let _ := P.decAdj
  classical
  have hq3 : 3 ≤ q := P.hq
  have hS_ne : (outN P.adj v).Nonempty := P.outN_nonempty v
  have hS_lt : (outN P.adj v).card < m := by
    have hnot : v ∉ outN P.adj v := fun h => isQFree_irrefl (by omega) P.hfree v (mem_outN.mp h)
    have hsub : outN P.adj v ⊆ Finset.univ.erase v := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hx), Finset.mem_univ x⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hc
    have : 1 ≤ m := by have := P.hm; omega
    omega
  have hbd := P.subsetBoundary_ineq (outN P.adj v) hS_ne hS_lt
  dsimp only at hbd
  -- Every z ∈ (outN v).biUnion outN \ outN v is in secondNeighbors P.adj v!
  have hB_sub : (outN P.adj v).biUnion (outN P.adj) \ outN P.adj v ⊆
      OAI.SeymourSecondNeighborhood.secondNeighbors P.adj v := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨x, hx, hxz⟩ := Finset.mem_biUnion.mp hz1
    have hvx : P.adj v x := mem_outN.mp hx
    have hxz' : P.adj x z := mem_outN.mp hxz
    have hzv : z ≠ v := fun h => isQFree_asym (by omega) P.hfree hvx (h ▸ hxz')
    have hnot_vz : ¬ P.adj v z := fun h => hz2 (mem_outN.mpr h)
    exact OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mpr ⟨hzv, hnot_vz, x, hvx, hxz'⟩
  have hsum_le : ∑ z ∈ (outN P.adj v).biUnion (outN P.adj) \ outN P.adj v, P.w z ≤
      ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj v, P.w z :=
    Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun z _ _ => (P.hw_pos z).le
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.zero_le q
  have harg_le : ((q : ℝ) / P.q₀) * P.t - (q : ℝ) * ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj v, P.w z ≤
      ((q : ℝ) / P.q₀) * P.t - (q : ℝ) * ∑ z ∈ (outN P.adj v).biUnion (outN P.adj) \ outN P.adj v, P.w z := by
    nlinarith
  have hm_le : max (((q : ℝ) / P.q₀) * P.t - (q : ℝ) * ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj v, P.w z) 0 ≤
      max (((q : ℝ) / P.q₀) * P.t - (q : ℝ) * ∑ z ∈ (outN P.adj v).biUnion (outN P.adj) \ outN P.adj v, P.w z) 0 :=
    max_le_max harg_le le_rfl
  have hsq_le : (max (((q : ℝ) / P.q₀) * P.t - (q : ℝ) * ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj v, P.w z) 0) ^ 2 ≤
      (max (((q : ℝ) / P.q₀) * P.t - (q : ℝ) * ∑ z ∈ (outN P.adj v).biUnion (outN P.adj) \ outN P.adj v, P.w z) 0) ^ 2 := by
    have hnn := le_max_right (((q : ℝ) / P.q₀) * P.t - (q : ℝ) * ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj v, P.w z) 0
    nlinarith
  dsimp only; rw [matVec_adjMat_eq_outN]
  linarith

private lemma q0_poly_contradiction (q₀ t : ℝ) (hq2 : 2 ≤ q₀) (hq11 : q₀ ≤ 11 / 5)
    (ht : 0 < t) (ht_lo : 1 < t ^ 2 + t / q₀)
    (hpoly : t * ((9 * (3 - q₀) ^ 2 - 1) * q₀ ^ 3 + 9 * q₀) < 9 * (q₀ ^ 2 + 1)) : False := by
  have ht_gt : (39 / 50 : ℝ) < t := by
    by_contra ht_le; push Not at ht_le
    have hdiv : t / q₀ ≤ t / 2 := div_le_div_of_nonneg_left ht.le (by norm_num) hq2
    nlinarith
  set d : ℝ := 11 / 5 - q₀
  have hd_nn : 0 ≤ d := by dsimp [d]; linarith
  have hd_le : d ≤ 1 / 5 := by dsimp [d]; linarith
  have hcoeff_pos : 0 < (9 * (3 - q₀) ^ 2 - 1) * q₀ ^ 3 + 9 * q₀ := by
    have h1 : (4 / 5 : ℝ) ≤ 3 - q₀ := by linarith
    have h1' : (1 : ℝ) < 9 * (3 - q₀) ^ 2 - 1 := by nlinarith
    have hsq : (4 : ℝ) ≤ q₀ ^ 2 := by nlinarith
    have h2 : (8 : ℝ) ≤ q₀ ^ 3 := by nlinarith
    have h3 : (8 : ℝ) < (9 * (3 - q₀) ^ 2 - 1) * q₀ ^ 3 := by nlinarith
    linarith
  have hlow : (39 / 50 : ℝ) * ((9 * (3 - q₀) ^ 2 - 1) * q₀ ^ 3 + 9 * q₀) < 9 * (q₀ ^ 2 + 1) := by
    have hmul := mul_lt_mul_of_pos_right ht_gt hcoeff_pos
    linarith
  have hgap : (39 / 50 : ℝ) * ((9 * (3 - q₀) ^ 2 - 1) * q₀ ^ 3 + 9 * q₀) - 9 * (q₀ ^ 2 + 1) > 0 := by
    have hq_eq : q₀ = 11 / 5 - d := by dsimp [d]; ring
    rw [hq_eq]
    have hexact : (39 / 50 : ℝ) * ((9 * (3 - (11 / 5 - d)) ^ 2 - 1) * (11 / 5 - d) ^ 3 + 9 * (11 / 5 - d)) -
        9 * ((11 / 5 - d) ^ 2 + 1) =
        (188898 / 78125 : ℝ) + d * ((307089 / 3125 : ℝ) - (45522 / 625 : ℝ) * d -
          (3939 / 125 : ℝ) * d ^ 2 + (351 / 10 : ℝ) * d ^ 3 - (351 / 50 : ℝ) * d ^ 4) := by ring
    have hd2 : d ^ 2 ≤ 1 / 25 := by nlinarith
    have hd3 : 0 ≤ d ^ 3 := pow_nonneg hd_nn 3
    have hd4 : d ^ 4 ≤ 1 / 625 := by nlinarith
    have hbr_pos : 0 ≤ (307089 / 3125 : ℝ) - (45522 / 625 : ℝ) * d -
        (3939 / 125 : ℝ) * d ^ 2 + (351 / 10 : ℝ) * d ^ 3 - (351 / 50 : ℝ) * d ^ 4 := by
      linarith
    rw [hexact]; linarith [mul_nonneg hd_nn hbr_pos]
  linarith

/-- **Corollary C5b (Unconditional `m`-Independent Lower Bound `11 / 5 < q₀` on Every `PurePSDCriticalObstruction 3 m`):**
    Combines `secondNeighborhood_floor_allq` (Jensen over `w_v`), `strict_asymmetry_and_conjE_violation_q3`
    (`wᵀ N₂ w < (q₀ - 2) wᵀ A w`), and `pointwise_ceilings_and_t_pinch` to force `2.2 < q₀`
    completely independently of `m`! -/
theorem PurePSDCriticalObstruction.q0_gt_eleven_fifths_at_q3 {m : ℕ}
    (P : PurePSDCriticalObstruction 3 m) : (11 / 5 : ℝ) < P.q₀ := by
  let _ := P.decAdj
  classical
  have hm4 : 4 ≤ m := by have := P.hm; omega
  have hq₀_ge2 : (2 : ℝ) ≤ P.q₀ := P.hq₀_ge
  have hq₀_lt3 : P.q₀ < 3 := by exact_mod_cast P.hq₀_lt
  have hq₀_pos : 0 < P.q₀ := by linarith
  have ht_pos : 0 < P.t := P.ht_pos
  obtain ⟨hw_lt, hr_lt, ht_lo, _⟩ := P.pointwise_ceilings_and_t_pinch
  obtain ⟨_, _, _, hconjE⟩ := P.strict_asymmetry_and_conjE_violation_q3
  -- Set y_v = max(3 t / q₀ - 3 (N₂ w)_v, 0) ≥ 0.
  let y : Fin m → ℝ := fun v =>
    max ((3 / P.q₀) * P.t - 3 * ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj v, P.w z) 0
  have hy_nn : ∀ v, 0 ≤ y v := fun v => le_max_right _ _
  -- Jensen: (∑ w_v y_v)² ≤ ∑ w_v y_v²!
  have hjensen : (∑ v : Fin m, P.w v * y v) ^ 2 ≤ ∑ v : Fin m, P.w v * (y v) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun v => Real.sqrt (P.w v)) (fun v => Real.sqrt (P.w v) * y v)
    have h1 : ∀ v, Real.sqrt (P.w v) * (Real.sqrt (P.w v) * y v) = P.w v * y v := fun v => by
      rw [← mul_assoc, Real.mul_self_sqrt (P.hw_pos v).le]
    have h2 : ∀ v, (Real.sqrt (P.w v)) ^ 2 = P.w v := fun v => Real.sq_sqrt (P.hw_pos v).le
    have h3 : ∀ v, (Real.sqrt (P.w v) * y v) ^ 2 = P.w v * (y v) ^ 2 := fun v => by
      rw [mul_pow, Real.sq_sqrt (P.hw_pos v).le]
    simp_rw [h1, h2, h3, P.hw_sum, one_mul] at hcs; exact hcs
  -- Lower bound on ∑ w_v y_v > 3 (3 - q₀) t / q₀ > 0!
  have hAw_lt : ∀ v : Fin m, matVec (adjMat P.adj) P.w v < P.t / P.q₀ := fun v => by
    have hr := P.hr_def v; have hrp := P.hr_pos v
    rw [lt_div_iff₀ hq₀_pos]; linarith
  have hWA_lt : ∑ v : Fin m, P.w v * matVec (adjMat P.adj) P.w v < P.t / P.q₀ := by
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    calc ∑ v : Fin m, P.w v * matVec (adjMat P.adj) P.w v
        < ∑ v : Fin m, P.w v * (P.t / P.q₀) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ => mul_lt_mul_of_pos_left (hAw_lt v) (P.hw_pos v)
      _ = P.t / P.q₀ := by rw [← Finset.sum_mul, P.hw_sum, one_mul]
  have hsum_y_gt : 3 * (3 - P.q₀) * P.t / P.q₀ < ∑ v : Fin m, P.w v * y v := by
    have h1 : ∑ v : Fin m, P.w v * ((3 / P.q₀) * P.t - 3 * ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj v, P.w z) ≤
        ∑ v : Fin m, P.w v * y v :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (P.hw_pos v).le
    have h2 : ∑ v : Fin m, P.w v * ((3 / P.q₀) * P.t - 3 * ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj v, P.w z) =
        (3 / P.q₀) * P.t - 3 * ∑ v : Fin m, P.w v * ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj v, P.w z := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.hw_sum, one_mul]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    have hq₀_sub2 : 0 ≤ P.q₀ - 2 := by linarith
    have h3 : 3 * (P.q₀ - 2) * (∑ v : Fin m, P.w v * matVec (adjMat P.adj) P.w v) ≤
        3 * (P.q₀ - 2) * (P.t / P.q₀) := by nlinarith
    have h4 : (3 / P.q₀) * P.t - 3 * (P.q₀ - 2) * (P.t / P.q₀) = 3 * (3 - P.q₀) * P.t / P.q₀ := by ring
    linarith
  have hlhs_gt : (3 * (3 - P.q₀) * P.t / P.q₀) ^ 2 < ∑ v : Fin m, P.w v * (y v) ^ 2 := by
    have hpos : 0 < 3 * (3 - P.q₀) * P.t / P.q₀ := by
      exact div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) ht_pos) hq₀_pos
    nlinarith
  -- Upper bound on ∑ w_v y_v² via secondNeighborhood_floor_allq!
  have hrhs_le : ∑ v : Fin m, P.w v * (y v) ^ 2 ≤
      (∑ v : Fin m, P.w v * (matVec (adjMat P.adj) P.w v) ^ 2) +
      (9 / P.q₀ ^ 2) * ∑ x : Fin m, (P.r x) ^ 2 * ∑ v : Fin m, adjMat P.adj v x * P.w v := by
    have hpt : ∀ v : Fin m, P.w v * (y v) ^ 2 ≤
        P.w v * (matVec (adjMat P.adj) P.w v) ^ 2 +
        (9 / P.q₀ ^ 2) * (P.w v * ∑ x ∈ outN P.adj v, (P.r x) ^ 2) := fun v => by
      have hf := P.secondNeighborhood_floor_allq v
      dsimp only at hf; norm_num at hf
      have hdrop : 0 ≤ ∑ x ∈ outN P.adj v, (P.w x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hle1 : (y v) ^ 2 ≤ (matVec (adjMat P.adj) P.w v) ^ 2 + (9 / P.q₀ ^ 2) * ∑ x ∈ outN P.adj v, (P.r x) ^ 2 := by
        dsimp only [y]; linarith
      have hmul := mul_le_mul_of_nonneg_left hle1 (P.hw_pos v).le
      linarith
    have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hswap : ∑ v : Fin m, P.w v * ∑ x ∈ outN P.adj v, (P.r x) ^ 2 =
        ∑ x : Fin m, (P.r x) ^ 2 * ∑ v : Fin m, adjMat P.adj v x * P.w v := by
      have h1 : ∀ v : Fin m, P.w v * ∑ x ∈ outN P.adj v, (P.r x) ^ 2 =
          ∑ x : Fin m, (P.r x) ^ 2 * (adjMat P.adj v x * P.w v) := fun v => by
        rw [sum_outN_eq P.adj v (fun x => (P.r x) ^ 2), Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by unfold adjMat; split_ifs <;> ring
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    rw [hswap] at hsum; exact hsum
  -- Term 1: ∑ w_v (Aw)_v² < (t / q₀)²!
  have ht1_lt : ∑ v : Fin m, P.w v * (matVec (adjMat P.adj) P.w v) ^ 2 < (P.t / P.q₀) ^ 2 := by
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    calc ∑ v : Fin m, P.w v * (matVec (adjMat P.adj) P.w v) ^ 2
        < ∑ v : Fin m, P.w v * (P.t / P.q₀) ^ 2 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ => by
            have hnn : 0 ≤ matVec (adjMat P.adj) P.w v :=
              Finset.sum_nonneg fun z _ => mul_nonneg (by unfold adjMat; split_ifs <;> norm_num) (P.hw_pos z).le
            have hsq : (matVec (adjMat P.adj) P.w v) ^ 2 < (P.t / P.q₀) ^ 2 := by nlinarith [hAw_lt v]
            exact mul_lt_mul_of_pos_left hsq (P.hw_pos v)
      _ = (P.t / P.q₀) ^ 2 := by rw [← Finset.sum_mul, P.hw_sum, one_mul]
  -- Term 2: for every x, (Aᵀ w)_x < 1 - (t - 1/q₀)/q₀ = (q₀² - q₀ t + 1) / q₀², and ∑ r_x² < t / q₀!
  have hATw_lt : ∀ x : Fin m, ∑ v : Fin m, adjMat P.adj v x * P.w v < (P.q₀ ^ 2 - P.q₀ * P.t + 1) / P.q₀ ^ 2 := fun x => by
    have hdisj : P.w x + matVec (adjMat P.adj) P.w x + ∑ v : Fin m, adjMat P.adj v x * P.w v ≤ 1 := by
      have hpt : ∀ z : Fin m, ((if z = x then (1 : ℝ) else 0) + adjMat P.adj x z + adjMat P.adj z x) * P.w z ≤ P.w z := fun z => by
        suffices h1 : (if z = x then (1 : ℝ) else 0) + adjMat P.adj x z + adjMat P.adj z x ≤ 1 by nlinarith [P.hw_pos z]
        unfold adjMat
        by_cases hzx : z = x
        · subst hzx; simp [isQFree_irrefl (by decide : 1 ≤ 3) P.hfree z]
        · by_cases hxz : P.adj x z
          · simp [hzx, hxz, isQFree_asym (by decide : 2 ≤ 3) P.hfree hxz]
          · by_cases hzx' : P.adj z x <;> simp [hzx, hxz, hzx']
      have hs := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hpt z
      rw [P.hw_sum] at hs
      have hl : ∑ z : Fin m, ((if z = x then (1 : ℝ) else 0) + adjMat P.adj x z + adjMat P.adj z x) * P.w z =
          P.w x + matVec (adjMat P.adj) P.w x + ∑ z : Fin m, adjMat P.adj z x * P.w z := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        have hself : ∑ z : Fin m, (if z = x then (1 : ℝ) else 0) * P.w z = P.w x := by
          rw [Finset.sum_eq_single x]
          · simp
          · intro z _ hzx; simp [hzx]
          · intro h; exact absurd (Finset.mem_univ x) h
        rw [hself]; rfl
      linarith
    have hrx := P.hr_def x
    have hrlt := hr_lt x
    have hwx := P.hw_pos x
    have hq₀_ne : P.q₀ ≠ 0 := hq₀_pos.ne'
    have hAw_lb : (P.q₀ * P.t - 1) / P.q₀ ^ 2 < matVec (adjMat P.adj) P.w x := by
      rw [div_lt_iff₀ (sq_pos_of_pos hq₀_pos)]
      have h1 : P.q₀ * P.r x < 1 := by exact (lt_div_iff₀ hq₀_pos).mp hrlt |> fun h => by linarith
      nlinarith
    have hbound : 1 - (P.q₀ * P.t - 1) / P.q₀ ^ 2 = (P.q₀ ^ 2 - P.q₀ * P.t + 1) / P.q₀ ^ 2 := by
      field_simp [hq₀_ne]; ring
    linarith
  have hr2_lt : ∑ x : Fin m, (P.r x) ^ 2 < P.t / P.q₀ := by
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    calc ∑ x : Fin m, (P.r x) ^ 2
        < ∑ x : Fin m, (1 / P.q₀) * P.r x :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => by
            have := hr_lt x; have := P.hr_pos x; nlinarith
      _ = P.t / P.q₀ := by rw [← Finset.mul_sum, P.hr_sum]; ring
  have hATw_bound : ∑ x : Fin m, (P.r x) ^ 2 * ∑ v : Fin m, adjMat P.adj v x * P.w v ≤
      ((P.q₀ ^ 2 - P.q₀ * P.t + 1) / P.q₀ ^ 2) * (P.t / P.q₀) := by
    have hpos_coeff : 0 ≤ (P.q₀ ^ 2 - P.q₀ * P.t + 1) / P.q₀ ^ 2 := by
      have h1 := hATw_lt ⟨0, by omega⟩
      have hnn : 0 ≤ ∑ v : Fin m, adjMat P.adj v ⟨0, by omega⟩ * P.w v :=
        Finset.sum_nonneg fun v _ => mul_nonneg (by unfold adjMat; split_ifs <;> norm_num) (P.hw_pos v).le
      linarith
    calc ∑ x : Fin m, (P.r x) ^ 2 * ∑ v : Fin m, adjMat P.adj v x * P.w v
        ≤ ∑ x : Fin m, (P.r x) ^ 2 * ((P.q₀ ^ 2 - P.q₀ * P.t + 1) / P.q₀ ^ 2) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hATw_lt x).le (sq_nonneg _)
      _ = ((P.q₀ ^ 2 - P.q₀ * P.t + 1) / P.q₀ ^ 2) * ∑ x : Fin m, (P.r x) ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ ((P.q₀ ^ 2 - P.q₀ * P.t + 1) / P.q₀ ^ 2) * (P.t / P.q₀) :=
          mul_le_mul_of_nonneg_left hr2_lt.le hpos_coeff
  -- Combined strict inequality: (3(3 - q₀) t / q₀)² < (t/q₀)² + (9/q₀²)((q₀² - q₀ t + 1)/q₀²)(t/q₀)!
  have hmain : (3 * (3 - P.q₀) * P.t / P.q₀) ^ 2 <
      (P.t / P.q₀) ^ 2 + (9 / P.q₀ ^ 2) * (((P.q₀ ^ 2 - P.q₀ * P.t + 1) / P.q₀ ^ 2) * (P.t / P.q₀)) := by
    have h9nn : 0 ≤ 9 / P.q₀ ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hATw_bound h9nn]
  -- Clear denominators (multiply by q₀⁵ / t > 0):
  have hpoly : P.t * ((9 * (3 - P.q₀) ^ 2 - 1) * P.q₀ ^ 3 + 9 * P.q₀) < 9 * (P.q₀ ^ 2 + 1) := by
    have hmul := mul_lt_mul_of_pos_right hmain (div_pos (pow_pos hq₀_pos 5) ht_pos)
    have hl : (3 * (3 - P.q₀) * P.t / P.q₀) ^ 2 * (P.q₀ ^ 5 / P.t) =
        9 * (3 - P.q₀) ^ 2 * P.q₀ ^ 3 * P.t := by field_simp [hq₀_pos.ne', ht_pos.ne']; ring
    have hr : ((P.t / P.q₀) ^ 2 + (9 / P.q₀ ^ 2) * (((P.q₀ ^ 2 - P.q₀ * P.t + 1) / P.q₀ ^ 2) * (P.t / P.q₀))) *
        (P.q₀ ^ 5 / P.t) = P.q₀ ^ 3 * P.t + 9 * (P.q₀ ^ 2 - P.q₀ * P.t + 1) := by
      field_simp [hq₀_pos.ne', ht_pos.ne']
    rw [hl, hr] at hmul; linarith
  -- Now prove contradiction if q₀ ≤ 11/5!
  by_contra hle; push Not at hle
  exact q0_poly_contradiction P.q₀ P.t hq₀_ge2 hle ht_pos ht_lo hpoly


end

end LeanCH.DirectCapstone
