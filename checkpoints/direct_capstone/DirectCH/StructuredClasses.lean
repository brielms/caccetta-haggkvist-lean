import Mathlib.Combinatorics.Additive.CauchyDavenport
import OAI.Combinatorics.SecondNeighborhood.Main
import checkpoints.shen_extension.TiedDual
import LeanCH.BR.BRFiniteDual
import checkpoints.direct_capstone.DirectCH.Primitives
import checkpoints.direct_capstone.DirectCH.Obstructions
import checkpoints.direct_capstone.DirectCH.PruningBlowup

/-! # Direct Capstone §4: Unconditional Class Closures for All Out-Degrees

Master quadratic form `Mquad`, digraphs without transitive triangles (weighted
Conjecture E, `BCW(4)`, Sullivan-2 without 3-freeness, `CH(3)`), prime-order
Abelian Cayley digraphs via Cauchy–Davenport + Hall matching, degree-imbalance
theorems, and `SeymourDeletion` (two distinct low-indegree vertices).
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

/-! ### Part 12: Master Quadratic Form `Mquad`, Weighted Conjecture E,
    Behzad–Chartrand–Wall at `q = 4`, and Tournament Fisher-Lottery Unification -/

lemma mem_exactSecondN {V : Type*} [Fintype V] {D : V → V → Prop} {i k : V} :
    k ∈ exactSecondN D i ↔ k ≠ i ∧ ¬ D i k ∧ ∃ j, D i j ∧ D j k := by
  classical
  simp [exactSecondN]

lemma exactSecondN_revAdj_iff {V : Type*} [Fintype V] (D : V → V → Prop) (u v : V) :
    u ∈ exactSecondN (revAdj D) v ↔ v ∈ exactSecondN D u := by
  simp only [mem_exactSecondN, revAdj]
  constructor
  · rintro ⟨huv, hnot, w, hwv, huw⟩
    exact ⟨huv.symm, hnot, w, huw, hwv⟩
  · rintro ⟨hvu, hnot, w, huw, hwv⟩
    exact ⟨hvu.symm, hnot, w, hwv, huw⟩

private lemma sum_card_exactSecondN_revAdj {V : Type*} [Fintype V] (D : V → V → Prop) :
    (∑ v : V, (exactSecondN (revAdj D) v).card) = ∑ u : V, (exactSecondN D u).card := by
  classical
  have h1 : ∀ v : V, (exactSecondN (revAdj D) v).card =
      ∑ u : V, if u ∈ exactSecondN (revAdj D) v then 1 else 0 := fun v => by
    simp
  have h2 : ∀ u : V, (exactSecondN D u).card =
      ∑ v : V, if v ∈ exactSecondN D u then 1 else 0 := fun u => by
    simp
  simp_rw [h1, h2, exactSecondN_revAdj_iff]
  exact Finset.sum_comm

private lemma outN_card_add_exactSecondN_le_outBall2 {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (v : V) :
    (outN D v).card + (exactSecondN D v).card ≤ (outBall D 2 v).card := by
  classical
  have hdisj : Disjoint (outN D v) (exactSecondN D v) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (mem_exactSecondN.mp hu2).2.1 (mem_outN.mp hu1)
  have hsub : outN D v ∪ exactSecondN D v ⊆ outBall D 2 v := by
    intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, by decide, by decide, ⟨u, mem_outN.mp h, rfl⟩⟩
    · obtain ⟨_, _, w, hvw, hwu⟩ := mem_exactSecondN.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 2, by decide, by decide, ⟨w, hvw, u, hwu, rfl⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card hsub

/-- **Exact Behzad–Chartrand–Wall `q = 4` Bridge from Conjecture E (`∑ |N^{++}(v)| ≥ |E|`):**
    Every `r`-regular `4`-free digraph on `n ≤ 4r` vertices satisfying Conjecture E
    immediately yields `False` (hence `n ≥ 4r + 1` for all `r ≥ 1`). -/
theorem regular4Free_false_of_conjectureE {r n : ℕ} (hn : 0 < n) (hnq : n ≤ 4 * r)
    (D : Fin n → Fin n → Prop) [DecidableRel D] (hfree : IsQFree D 4)
    (hreg : ∀ v : Fin n, (outN D v).card = r ∧ (inN D v).card = r)
    (hconjE : n * r ≤ ∑ v : Fin n, (exactSecondN D v).card) :
    False := by
  classical
  have hpack : ∀ v : Fin n,
      (outBall D 2 v).card + (outBall (revAdj D) 2 v).card ≤ n - 1 := by
    intro v
    have hdisj := disjoint_outBall_revOutBall (a := 2) (b := 2) hfree v
    have hsub : outBall D 2 v ∪ outBall (revAdj D) 2 v ⊆ Finset.univ.erase v := by
      intro u hu
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      rcases Finset.mem_union.mp hu with h | h
      · exact not_mem_outBall_self (by decide : 2 ≤ 4) hfree u h
      · exact not_mem_outBall_self (by decide : 2 ≤ 4) (isQFree_revAdj hfree) u h
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hin_eq : ∀ v : Fin n, (outN (revAdj D) v).card = (inN D v).card := by
    intro v; congr 1
  have hpoint : ∀ v : Fin n,
      2 * r + (exactSecondN D v).card + (exactSecondN (revAdj D) v).card ≤ n - 1 := by
    intro v
    have h1 := outN_card_add_exactSecondN_le_outBall2 D v
    have h2 := outN_card_add_exactSecondN_le_outBall2 (revAdj D) v
    rw [hin_eq v] at h2
    have hr1 := (hreg v).1
    have hr2 := (hreg v).2
    have hp := hpack v
    omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun v _ => hpoint v)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  rw [sum_card_exactSecondN_revAdj D] at hsum
  have hlt : n * (n - 1) < n * (4 * r) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hn
  have h4 : n * (4 * r) = 2 * (n * r) + 2 * (n * r) := by ring
  have h2 : n * (2 * r) = 2 * (n * r) := by ring
  omega

/-- **Exact Behzad–Chartrand–Wall `q = 4` Bridge from Master Conjecture Q (`Mquad`):**
    On any `r`-regular `4`-free digraph, the imbalance term `∑ (d⁺ - d⁻)²` vanishes, so
    unweighted `Mquad` (`2 ∑ |N^{++}| + ∑ (d⁺ - d⁻)² ≥ 2|E|`) directly forces `n ≥ 4r + 1`. -/
theorem regular4Free_false_of_Mquad {r n : ℕ} (hn : 0 < n) (hnq : n ≤ 4 * r)
    (D : Fin n → Fin n → Prop) [DecidableRel D] (hfree : IsQFree D 4)
    (hreg : ∀ v : Fin n, (outN D v).card = r ∧ (inN D v).card = r)
    (hmquad : (2 : ℝ) * (n * r : ℕ) ≤
      2 * (∑ v : Fin n, ((exactSecondN D v).card : ℝ)) +
      ∑ v : Fin n, (((outN D v).card : ℝ) - ((inN D v).card : ℝ)) ^ 2) :
    False := by
  have hzero : (∑ v : Fin n, (((outN D v).card : ℝ) - ((inN D v).card : ℝ)) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    rw [(hreg v).1, (hreg v).2, sub_self, zero_pow (by decide)]
  rw [hzero, add_zero] at hmquad
  have hcast : ((n * r : ℕ) : ℝ) ≤ ((∑ v : Fin n, (exactSecondN D v).card : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    linarith
  exact regular4Free_false_of_conjectureE hn hnq D hfree hreg (Nat.cast_le.mp hcast)

/-- **Weighted Conjecture E for All Undirected-Triangle-Free (e.g. Bipartite) Eulerian Digraphs:**
    For every oriented graph `D` with no transitive triangles (`D u v → D v z → ¬ D u z`) and
    every nonnegative Eulerian weight vector `w ≥ 0` (`A w = Aᵀ w`),
    `wᵀ N₂ w ≥ wᵀ A w`. Proof via Gibbs' inequality `log x ≤ x - 1` on the conserved
    circulation `F(u, v) = w u * w v * 1_{D u v}`. -/
theorem conjectureE_of_no_transitive_triangle_eulerian {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (heul : ∀ v, (∑ y ∈ outN D v, w y) = ∑ x ∈ inN D v, w x) :
    (∑ u : V, ∑ v ∈ outN D u, w u * w v) ≤ ∑ u : V, ∑ z ∈ exactSecondN D u, w u * w z := by
  classical
  let d : V → ℝ := fun u => ∑ y ∈ outN D u, w y
  let F : V → V → ℝ := fun u v => if D u v then w u * w v else 0
  let L : V → ℝ := fun u => if 0 < d u then Real.log (d u) else 0
  have hd_nonneg : ∀ u, 0 ≤ d u := fun u => Finset.sum_nonneg (fun y _ => hw y)
  have hF_nonneg : ∀ u v, 0 ≤ F u v := fun u v => by
    dsimp [F]; split_ifs
    · exact mul_nonneg (hw u) (hw v)
    · exact le_rfl
  have hF_zero_of_du : ∀ u v, d u = 0 → F u v = 0 := by
    intro u v hdu
    dsimp [F]
    split_ifs with huv
    · have hv0 : w v = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hw y)).mp hdu v (mem_outN.mpr huv)
      rw [hv0, mul_zero]
    · rfl
  have hF_zero_of_dv : ∀ u v, d v = 0 → F u v = 0 := by
    intro u v hdv
    dsimp [F]
    split_ifs with huv
    · dsimp only [d] at hdv
      rw [heul v] at hdv
      have hu0 : w u = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hw x)).mp hdv u (mem_inN.mpr huv)
      rw [hu0, zero_mul]
    · rfl
  have hpoint : ∀ u v : V,
      F u v * (1 + L v - L u) ≤ if 0 < d u then F u v * (d v / d u) else 0 := by
    intro u v
    by_cases hdu : 0 < d u
    · by_cases hdv : 0 < d v
      · have hlog := Real.log_le_sub_one_of_pos (div_pos hdv hdu)
        rw [Real.log_div hdv.ne' hdu.ne'] at hlog
        have hineq : 1 + L v - L u ≤ d v / d u := by
          dsimp [L]; simp only [hdv, hdu, ↓reduceIte]; linarith
        simpa only [hdu, ↓reduceIte] using mul_le_mul_of_nonneg_left hineq (hF_nonneg u v)
      · have hdv0 : d v = 0 := le_antisymm (not_lt.mp hdv) (hd_nonneg v)
        simp [hF_zero_of_dv u v hdv0]
    · have hdu0 : d u = 0 := le_antisymm (not_lt.mp hdu) (hd_nonneg u)
      simp [hF_zero_of_du u v hdu0]
  have hrow_step : ∀ u : V,
      (∑ v : V, if 0 < d u then F u v * (d v / d u) else 0) ≤
        ∑ z ∈ exactSecondN D u, w u * w z := by
    intro u
    by_cases hdu : 0 < d u
    · simp only [hdu, ↓reduceIte]
      have hsub_le : ∀ v : V, F u v * (d v / d u) ≤
          F u v * ((∑ z ∈ exactSecondN D u, w z) / d u) := by
        intro v
        by_cases huv : D u v
        · have hsub : outN D v ⊆ exactSecondN D u := by
            intro z hz
            have hvz : D v z := mem_outN.mp hz
            refine mem_exactSecondN.mpr ⟨?_, ht u v z huv hvz, v, huv, hvz⟩
            rintro rfl
            exact hf 2 (by decide) (by decide) z ⟨v, huv, z, hvz, rfl⟩
          have hdv_le : d v ≤ ∑ z ∈ exactSecondN D u, w z :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hw z)
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdv_le hdu.le) (hF_nonneg u v)
        · simp [F, huv]
      calc (∑ v : V, F u v * (d v / d u))
          ≤ ∑ v : V, F u v * ((∑ z ∈ exactSecondN D u, w z) / d u) :=
            Finset.sum_le_sum (fun v _ => hsub_le v)
        _ = (∑ v : V, F u v) * ((∑ z ∈ exactSecondN D u, w z) / d u) := by
            rw [← Finset.sum_mul]
        _ = (w u * d u) * ((∑ z ∈ exactSecondN D u, w z) / d u) := by
            congr 1
            simp only [F, d, outN, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
        _ = w u * (∑ z ∈ exactSecondN D u, w z) := by
            field_simp [hdu.ne']
        _ = ∑ z ∈ exactSecondN D u, w u * w z := by
            rw [Finset.mul_sum]
    · simp only [hdu, ↓reduceIte, Finset.sum_const_zero]
      exact Finset.sum_nonneg (fun z _ => mul_nonneg (hw u) (hw z))
  have hsum_all : (∑ u : V, ∑ v : V, F u v * (1 + L v - L u)) ≤
      ∑ u : V, ∑ z ∈ exactSecondN D u, w u * w z :=
    (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpoint u v).trans
      (Finset.sum_le_sum fun u _ => hrow_step u)
  have hbal : (∑ u : V, ∑ v : V, F u v * L v) = ∑ u : V, ∑ v : V, F u v * L u := by
    rw [Finset.sum_comm (f := fun u v => F u v * L v)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 1
    have h1 : (∑ u : V, F u v) = w v * (∑ u ∈ inN D v, w u) := by
      simp only [F, inN, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero, mul_comm]
    have h2 : (∑ u : V, F v u) = w v * d v := by
      simp only [F, d, outN, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    rw [h1, h2]
    dsimp only [d]
    rw [heul v]
  have hsplit : (∑ u : V, ∑ v : V, F u v * (1 + L v - L u)) =
      (∑ u : V, ∑ v : V, F u v) + (∑ u : V, ∑ v : V, F u v * L v) -
        ∑ u : V, ∑ v : V, F u v * L u := by
    have hterm : ∀ u v : V, F u v * (1 + L v - L u) = F u v + F u v * L v - F u v * L u :=
      fun u v => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hE_eq : (∑ u : V, ∑ v : V, F u v) = ∑ u : V, ∑ v ∈ outN D u, w u * w v := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [F, outN, Finset.sum_filter]
  rw [hsplit, hbal, add_sub_cancel_right, hE_eq] at hsum_all
  exact hsum_all

/-- **Unconditional Behzad–Chartrand–Wall at `q = 4` for Every Undirected-Triangle-Free
    (in particular, Every Bipartite) Regular Digraph (All `r ≥ 1`):** -/
theorem bcw_q4_of_no_transitive_triangle {r n : ℕ} (hn : 0 < n)
    (D : Fin n → Fin n → Prop) [DecidableRel D] (hfree : IsQFree D 4)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z)
    (hreg : ∀ v : Fin n, (outN D v).card = r ∧ (inN D v).card = r) :
    4 * r < n := by
  by_contra hle
  push Not at hle
  have hfree2 : IsQFree D 2 := fun k hk1 hk2 => hfree k hk1 (by omega)
  have heul : ∀ v : Fin n, (∑ y ∈ outN D v, (1 : ℝ)) = ∑ x ∈ inN D v, (1 : ℝ) := by
    intro v
    simp [(hreg v).1, (hreg v).2]
  have hE := conjectureE_of_no_transitive_triangle_eulerian D hfree2 ht
    (fun _ => (1 : ℝ)) (fun _ => zero_le_one) heul
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hE
  have hsum_out : (∑ u : Fin n, ((outN D u).card : ℝ)) = (n * r : ℕ) := by
    simp_rw [fun u => (hreg u).1]
    simp
  rw [hsum_out, ← Nat.cast_sum] at hE
  exact regular4Free_false_of_conjectureE hn hle D hfree hreg (Nat.cast_le.mp hE)

/-- Master quadratic form `Q(D, w) = 2 wᵀ (N₂ - A) w + ‖(A - Aᵀ) w‖₂²`. -/
noncomputable def mquad {V : Type*} [Fintype V] (D : V → V → Prop) [DecidableRel D]
    (w : V → ℝ) : ℝ :=
  2 * (∑ u : V, ∑ v ∈ exactSecondN D u, w u * w v) -
  2 * (∑ u : V, ∑ v ∈ outN D u, w u * w v) +
  ∑ v : V, ((∑ y ∈ outN D v, w y) - (∑ x ∈ inN D v, w x)) ^ 2

/-- **Exact Sum-of-Squares Identity for Master Conjecture Q on Every Transitive Tournament `T_k`:**
    For every `k : ℕ` and every signed weight vector `w : Fin k → ℝ`,
    `mquad (· < ·) w = ∑ r : Fin (k - 1), (∑ a ≤ r, w a - ∑ b > r, w b)² ≥ 0`. -/
theorem Mquad_transitive_tournament (k : ℕ) (w : Fin k → ℝ) :
    (∑ i : Fin k, ((∑ j : Fin k, if i < j then w j else 0) -
                   (∑ j : Fin k, if j < i then w j else 0)) ^ 2) -
      2 * (∑ a : Fin k, ∑ b : Fin k, if a < b then w a * w b else 0) =
    ∑ r : Fin (k - 1), ((∑ a : Fin k, if a.val ≤ r.val then w a else 0) -
                        (∑ b : Fin k, if r.val < b.val then w b else 0)) ^ 2 := by
  let sgn : ℕ → ℕ → ℝ := fun i a => if i < a then 1 else if a < i then -1 else 0
  let chi : ℕ → ℕ → ℝ := fun r a => if a ≤ r then 1 else -1
  have h1var : ∀ (m a : ℕ), a < m + 1 →
      (∑ i ∈ Finset.range (m + 1), sgn i a) = -(∑ r ∈ Finset.range m, chi r a) := by
    intro m
    induction m with
    | zero =>
      intro a ha
      have ha0 : a = 0 := by omega
      subst ha0
      simp [sgn]
    | succ m ih =>
      intro a ha
      rw [Finset.sum_range_succ (f := fun i => sgn i a),
          Finset.sum_range_succ (f := fun r => chi r a)]
      by_cases ham : a = m + 1
      · subst ham
        have hL : (∑ i ∈ Finset.range (m + 1), sgn i (m + 1)) = ((m + 1 : ℕ) : ℝ) := by
          have : ∀ i ∈ Finset.range (m + 1), sgn i (m + 1) = 1 := fun i hi => by
            have hlt : i < m + 1 := Finset.mem_range.mp hi
            simp [sgn, hlt]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        have hR : (∑ r ∈ Finset.range m, chi r (m + 1)) = -((m : ℕ) : ℝ) := by
          have : ∀ r ∈ Finset.range m, chi r (m + 1) = -1 := fun r hr => by
            have hlt : r < m := Finset.mem_range.mp hr
            dsimp [chi]; split_ifs <;> first | rfl | omega
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        have hsL : sgn (m + 1) (m + 1) = 0 := by simp [sgn]
        have hcL : chi m (m + 1) = -1 := by dsimp [chi]; split_ifs <;> first | rfl | omega
        rw [hL, hR, hsL, hcL]
        push_cast; ring
      · have ha' : a < m + 1 := by omega
        have hsL : sgn (m + 1) a = -1 := by dsimp [sgn]; split_ifs <;> first | rfl | omega
        have hcL : chi m a = 1 := by dsimp [chi]; split_ifs <;> first | rfl | omega
        rw [hsL, hcL, ih a ha']; ring
  have hcoeff_nat : ∀ (m a b : ℕ), a < m → b < m →
      (∑ i ∈ Finset.range m, sgn i a * sgn i b) - (if a ≠ b then (1 : ℝ) else 0) =
        ∑ r ∈ Finset.range (m - 1), chi r a * chi r b := by
    intro m
    induction m with
    | zero => intro a _ ha; omega
    | succ m ih =>
      cases m with
      | zero =>
        intro a b ha hb
        have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        subst ha0; subst hb0
        simp [sgn]
      | succ m =>
        intro a b ha hb
        change (∑ i ∈ Finset.range (m + 1 + 1), sgn i a * sgn i b) - (if a ≠ b then (1 : ℝ) else 0) =
          ∑ r ∈ Finset.range (m + 1), chi r a * chi r b
        rw [Finset.sum_range_succ (f := fun i => sgn i a * sgn i b),
            Finset.sum_range_succ (f := fun r => chi r a * chi r b)]
        by_cases ham : a = m + 1
        · subst ham
          by_cases hbm : b = m + 1
          · subst hbm
            have hL : (∑ i ∈ Finset.range (m + 1), sgn i (m + 1) * sgn i (m + 1)) =
                ((m + 1 : ℕ) : ℝ) := by
              have : ∀ i ∈ Finset.range (m + 1), sgn i (m + 1) * sgn i (m + 1) = 1 := fun i hi => by
                have hlt : i < m + 1 := Finset.mem_range.mp hi
                simp [sgn, hlt]
              rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            have hR : (∑ r ∈ Finset.range m, chi r (m + 1) * chi r (m + 1)) = ((m : ℕ) : ℝ) := by
              have : ∀ r ∈ Finset.range m, chi r (m + 1) * chi r (m + 1) = 1 := fun r hr => by
                have hlt : r < m := Finset.mem_range.mp hr
                dsimp [chi]; split_ifs <;> first | omega | ring
              rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            have hsL : sgn (m + 1) (m + 1) * sgn (m + 1) (m + 1) = 0 := by simp [sgn]
            have hcL : chi m (m + 1) * chi m (m + 1) = 1 := by
              dsimp [chi]; split_ifs <;> first | omega | ring
            rw [hL, hR, hsL, hcL]
            simp only [ne_eq, not_true_eq_false, ↓reduceIte]
            push_cast; ring
          · have hb' : b < m + 1 := by omega
            have hL : (∑ i ∈ Finset.range (m + 1), sgn i (m + 1) * sgn i b) =
                ∑ i ∈ Finset.range (m + 1), sgn i b := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hlt : i < m + 1 := Finset.mem_range.mp hi
              have h1 : sgn i (m + 1) = 1 := by simp [sgn, hlt]
              rw [h1, one_mul]
            have hR : (∑ r ∈ Finset.range m, chi r (m + 1) * chi r b) =
                -(∑ r ∈ Finset.range m, chi r b) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun r hr => ?_
              have hlt : r < m := Finset.mem_range.mp hr
              have h1 : chi r (m + 1) = -1 := by dsimp [chi]; split_ifs <;> first | rfl | omega
              rw [h1]; ring
            have hsL : sgn (m + 1) (m + 1) * sgn (m + 1) b = 0 := by simp [sgn]
            have hcL : chi m (m + 1) * chi m b = -1 := by
              dsimp [chi]; split_ifs <;> first | omega | ring
            rw [hL, hR, hsL, hcL, h1var m b hb']
            split_ifs with hne
            · ring
            · exact absurd (Ne.symm hbm) hne
        · have ha' : a < m + 1 := by omega
          by_cases hbm : b = m + 1
          · subst hbm
            have hL : (∑ i ∈ Finset.range (m + 1), sgn i a * sgn i (m + 1)) =
                ∑ i ∈ Finset.range (m + 1), sgn i a := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hlt : i < m + 1 := Finset.mem_range.mp hi
              have h1 : sgn i (m + 1) = 1 := by simp [sgn, hlt]
              rw [h1, mul_one]
            have hR : (∑ r ∈ Finset.range m, chi r a * chi r (m + 1)) =
                -(∑ r ∈ Finset.range m, chi r a) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun r hr => ?_
              have hlt : r < m := Finset.mem_range.mp hr
              have h1 : chi r (m + 1) = -1 := by dsimp [chi]; split_ifs <;> first | rfl | omega
              rw [h1]; ring
            have hsL : sgn (m + 1) a * sgn (m + 1) (m + 1) = 0 := by simp [sgn]
            have hcL : chi m a * chi m (m + 1) = -1 := by
              dsimp [chi]; split_ifs <;> first | omega | ring
            rw [hL, hR, hsL, hcL, h1var m a ha']
            split_ifs with hne
            · ring
            · exact absurd ham hne
          · have hb' : b < m + 1 := by omega
            have hsL : sgn (m + 1) a * sgn (m + 1) b = 1 := by
              dsimp [sgn]; split_ifs <;> first | omega | ring
            have hcL : chi m a * chi m b = 1 := by
              dsimp [chi]; split_ifs <;> first | omega | ring
            have hih := ih a b ha' hb'
            simp only [Nat.add_sub_cancel] at hih
            rw [hsL, hcL]
            linarith
  have hcoeff : ∀ (a b : Fin k),
      (∑ i : Fin k, sgn i.val a.val * sgn i.val b.val) - (if a ≠ b then (1 : ℝ) else 0) =
        ∑ r : Fin (k - 1), chi r.val a.val * chi r.val b.val := by
    intro a b
    rw [Fin.sum_univ_eq_sum_range (fun i => sgn i a.val * sgn i b.val),
        Fin.sum_univ_eq_sum_range (fun r => chi r a.val * chi r b.val)]
    have hne : (a ≠ b) ↔ (a.val ≠ b.val) := by simp [Fin.ext_iff]
    simp only [hne]
    exact hcoeff_nat k a.val b.val a.isLt b.isLt
  have hlhs_lin : ∀ i : Fin k,
      (∑ j : Fin k, if i < j then w j else 0) - (∑ j : Fin k, if j < i then w j else 0) =
        ∑ a : Fin k, sgn i.val a.val * w a := by
    intro i
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp [sgn]
    rcases lt_trichotomy i a with h | rfl | h
    · have h1 : i.val < a.val := h
      have h2 : ¬ a < i := not_lt.mpr h.le
      simp only [h, h1, h2, ↓reduceIte]; ring
    · have h1 : ¬ i < i := lt_irrefl i
      have h2 : ¬ i.val < i.val := lt_irrefl _
      simp only [h1, h2, ↓reduceIte]; ring
    · have h1 : ¬ i < a := not_lt.mpr h.le
      have h2 : ¬ i.val < a.val := h1
      have h3 : a.val < i.val := h
      simp only [h, h1, h2, h3, ↓reduceIte]; ring
  have hrhs_lin : ∀ r : Fin (k - 1),
      (∑ a : Fin k, if a.val ≤ r.val then w a else 0) -
      (∑ b : Fin k, if r.val < b.val then w b else 0) =
        ∑ a : Fin k, chi r.val a.val * w a := by
    intro r
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp [chi]
    by_cases h : a.val ≤ r.val
    · have h' : ¬ r.val < a.val := not_lt.mpr h
      simp only [h, h', ↓reduceIte]; ring
    · have h' : r.val < a.val := lt_of_not_ge h
      simp only [h, h', ↓reduceIte]; ring
  have h2ab : 2 * (∑ a : Fin k, ∑ b : Fin k, if a < b then w a * w b else 0) =
      ∑ a : Fin k, ∑ b : Fin k, (if a ≠ b then (1 : ℝ) else 0) * (w a * w b) := by
    have hsym : (∑ a : Fin k, ∑ b : Fin k, if a < b then w a * w b else 0) =
        ∑ a : Fin k, ∑ b : Fin k, if b < a then w a * w b else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    have hadd : 2 * (∑ a : Fin k, ∑ b : Fin k, if a < b then w a * w b else 0) =
        (∑ a : Fin k, ∑ b : Fin k, if a < b then w a * w b else 0) +
        (∑ a : Fin k, ∑ b : Fin k, if b < a then w a * w b else 0) := by linarith
    rw [hadd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, not_lt.mpr h.le, h.ne]
    · simp
    · simp [h, not_lt.mpr h.le, h.ne']
  simp_rw [hlhs_lin, hrhs_lin]
  rw [h2ab]
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  have hswapL : (∑ i : Fin k, ∑ a : Fin k, ∑ b : Fin k, sgn i.val a.val * w a * (sgn i.val b.val * w b)) =
      ∑ a : Fin k, ∑ b : Fin k, (∑ i : Fin k, sgn i.val a.val * sgn i.val b.val) * (w a * w b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hswapR : (∑ r : Fin (k - 1), ∑ a : Fin k, ∑ b : Fin k, chi r.val a.val * w a * (chi r.val b.val * w b)) =
      ∑ a : Fin k, ∑ b : Fin k, (∑ r : Fin (k - 1), chi r.val a.val * chi r.val b.val) * (w a * w b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hswapL, hswapR, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← sub_mul, hcoeff a b]

/-- **Exact Laplacian + Common-Neighbor Decomposition of Master Conjecture Q (`A² = N₂`):**
    For every oriented graph `D` with no transitive triangles and at most one directed 2-path
    between any pair of vertices (e.g. undirected girth ≥ 5), and every `w ≥ 0`,
    `mquad D w ≥ 0` via an explicit sum of squared arc differences plus nonnegative common-neighbor
    products. -/
theorem Mquad_of_no_triangle_diamond {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z)
    (hdiam : ∀ u z v₁ v₂, D u v₁ → D v₁ z → D u v₂ → D v₂ z → v₁ = v₂)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    0 ≤ mquad D w := by
  classical
  have hcross : (∑ v : V, (∑ y ∈ outN D v, w y) * (∑ x ∈ inN D v, w x)) =
      ∑ u : V, ∑ z ∈ exactSecondN D u, w u * w z := by
    have h1 : (∑ v : V, (∑ y ∈ outN D v, w y) * (∑ x ∈ inN D v, w x)) =
        ∑ u : V, ∑ z : V, ∑ v : V, if D u v ∧ D v z then w u * w z else 0 := by
      trans (∑ v : V, ∑ u : V, ∑ z : V, if D u v ∧ D v z then w u * w z else 0)
      · refine Finset.sum_congr rfl fun v _ => ?_
        simp only [outN, inN, Finset.sum_filter]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
        by_cases h1 : D u v <;> by_cases h2 : D v z <;> simp [h1, h2, mul_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hfilt : (∑ z ∈ exactSecondN D u, w u * w z) =
        ∑ z : V, if z ∈ exactSecondN D u then w u * w z else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext z; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ exactSecondN D u
    · simp only [hz, ↓reduceIte]
      obtain ⟨_, _, v0, huv0, hv0z⟩ := mem_exactSecondN.mp hz
      rw [Finset.sum_eq_single v0]
      · simp only [huv0, hv0z, and_self, ↓reduceIte]
      · intro v _ hvne
        have hnot : ¬ (D u v ∧ D v z) := fun ⟨huv, hvz⟩ =>
          hvne (hdiam u z v v0 huv hvz huv0 hv0z)
        simp only [hnot, ↓reduceIte]
      · intro hv0; exact absurd (Finset.mem_univ v0) hv0
    · simp only [hz, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro v _
      have hnot : ¬ (D u v ∧ D v z) := by
        rintro ⟨huv, hvz⟩
        apply hz
        refine mem_exactSecondN.mpr ⟨?_, ht u v z huv hvz, v, huv, hvz⟩
        rintro rfl
        exact hf 2 (by decide) (by decide) z ⟨v, huv, z, hvz, rfl⟩
      simp only [hnot, ↓reduceIte]
  have hsq_split : ∀ (S : Finset V),
      (∑ x ∈ S, w x) ^ 2 =
        (∑ x ∈ S, (w x) ^ 2) + ∑ x ∈ S, ∑ y ∈ S, if x ≠ y then w x * w y else 0 := by
    intro S
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsplit : (∑ y ∈ S, w x * w y) =
        (w x * w x) + ∑ y ∈ S, if x ≠ y then w x * w y else 0 := by
      have : (∑ y ∈ S, w x * w y) =
          (∑ y ∈ S, if x = y then w x * w y else 0) +
          (∑ y ∈ S, if x ≠ y then w x * w y else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by by_cases h : x = y <;> simp [h]
      rw [this]
      congr 1
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [Ne.symm hyx]
      · intro hx'; exact absurd hx hx'
    rw [hsplit, sq]
  have hdiag_out : (∑ v : V, ∑ y ∈ outN D v, (w y) ^ 2) =
      ∑ u : V, ∑ v ∈ outN D u, (w v) ^ 2 := rfl
  have hdiag_in : (∑ v : V, ∑ x ∈ inN D v, (w x) ^ 2) =
      ∑ u : V, ∑ v ∈ outN D u, (w u) ^ 2 := by
    simp only [inN, outN, Finset.sum_filter]
    exact Finset.sum_comm
  have hexpand : mquad D w =
      (∑ u : V, ∑ v ∈ outN D u, (w u - w v) ^ 2) +
      (∑ v : V, ∑ y1 ∈ outN D v, ∑ y2 ∈ outN D v, if y1 ≠ y2 then w y1 * w y2 else 0) +
      (∑ v : V, ∑ x1 ∈ inN D v, ∑ x2 ∈ inN D v, if x1 ≠ x2 then w x1 * w x2 else 0) := by
    unfold mquad
    have hsub_sq : (∑ v : V, ((∑ y ∈ outN D v, w y) - (∑ x ∈ inN D v, w x)) ^ 2) =
        (∑ v : V, (∑ y ∈ outN D v, w y) ^ 2) +
        (∑ v : V, (∑ x ∈ inN D v, w x) ^ 2) -
        2 * (∑ v : V, (∑ y ∈ outN D v, w y) * (∑ x ∈ inN D v, w x)) := by
      have hterm : ∀ v : V, ((∑ y ∈ outN D v, w y) - (∑ x ∈ inN D v, w x)) ^ 2 =
          (∑ y ∈ outN D v, w y) ^ 2 + (∑ x ∈ inN D v, w x) ^ 2 -
            2 * ((∑ y ∈ outN D v, w y) * (∑ x ∈ inN D v, w x)) := fun v => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsub_sq, hcross]
    simp_rw [hsq_split, Finset.sum_add_distrib]
    rw [hdiag_out, hdiag_in]
    have hlap : (∑ u : V, ∑ v ∈ outN D u, (w u - w v) ^ 2) =
        (∑ u : V, ∑ v ∈ outN D u, (w u) ^ 2) +
        (∑ u : V, ∑ v ∈ outN D u, (w v) ^ 2) -
        2 * (∑ u : V, ∑ v ∈ outN D u, w u * w v) := by
      have hterm : ∀ u v : V, (w u - w v) ^ 2 = (w u) ^ 2 + (w v) ^ 2 - 2 * (w u * w v) :=
        fun u v => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  rw [hexpand]
  have h1 : 0 ≤ ∑ u : V, ∑ v ∈ outN D u, (w u - w v) ^ 2 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
  have h2 : 0 ≤ ∑ v : V, ∑ y1 ∈ outN D v, ∑ y2 ∈ outN D v, if y1 ≠ y2 then w y1 * w y2 else 0 :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun y1 _ => Finset.sum_nonneg fun y2 _ => by
      split_ifs
      · exact mul_nonneg (hw y1) (hw y2)
      · exact le_rfl
  have h3 : 0 ≤ ∑ v : V, ∑ x1 ∈ inN D v, ∑ x2 ∈ inN D v, if x1 ≠ x2 then w x1 * w x2 else 0 :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun x1 _ => Finset.sum_nonneg fun x2 _ => by
      split_ifs
      · exact mul_nonneg (hw x1) (hw x2)
      · exact le_rfl
  linarith

/-- **Fisher-Lottery Unification on All Finite Tournaments:**
    On any finite tournament `T`, any skew-symmetric Fisher equilibrium `p ≥ 0`
    (`p(N⁻(j)) ≤ p(N⁺(j))` for all `j`, with equality whenever `p j > 0`) simultaneously
    certifies dual Sullivan-1 (`p(N⁻(j)) ≤ p(N^{++}(j))`), dual SNC (`p(N⁻(j)) ≤ p(N^{--}(j))`),
    dual Sullivan-2 (`2 p(N⁻(j)) ≤ p(B₂⁺(j))`), and dual `M(c)` for every `c ≥ 1`
    (including `M4_sym` at `c = 2` and `M3_sym` at `c = 3`). -/
theorem sullivan_and_sym_of_fisher_tournament {V : Type*} [Fintype V] [DecidableEq V]
    (T : V → V → Prop) [DecidableRel T]
    (hori : OAI.SeymourSecondNeighborhood.IsOriented T)
    (htourn : ∀ u v : V, u ≠ v → T u v ∨ T v u)
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v)
    (hfish : ∀ j, (∑ i ∈ inN T j, p i) ≤ ∑ i ∈ outN T j, p i)
    (heq : ∀ j, 0 < p j → (∑ i ∈ inN T j, p i) = ∑ i ∈ outN T j, p i)
    (j : V) :
    (∑ i ∈ inN T j, p i) ≤ (∑ i ∈ exactSecondN T j, p i) ∧
    (∑ i ∈ inN T j, p i) ≤ (∑ i ∈ exactSecondN (revAdj T) j, p i) ∧
    2 * (∑ i ∈ inN T j, p i) ≤ (∑ i ∈ outBall T 2 j, p i) ∧
    ∀ c : ℝ, 1 ≤ c →
      (c + 1) * (∑ i ∈ inN T j, p i) ≤
        (∑ i ∈ exactSecondN T j, p i) + (∑ i ∈ exactSecondN (revAdj T) j, p i) +
          (c - 1) * (∑ i ∈ outN T j, p i) := by
  classical
  have hbal_mul : ∀ v : V,
      p v * (∑ u ∈ outN T v, p u) = p v * (∑ u ∈ inN T v, p u) := by
    intro v
    rcases eq_or_lt_of_le (hp v) with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · rw [heq v hpos]
  have hcancel : ∀ (S : Finset V),
      (∑ x ∈ S, ∑ y ∈ S, if T x y then p x * p y else 0) =
        ∑ x ∈ S, ∑ y ∈ S, if T y x then p x * p y else 0 := by
    intro S
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      split_ifs <;> ring
  have hsull1 : (∑ i ∈ inN T j, p i) ≤ ∑ i ∈ exactSecondN T j, p i := by
    let Y := inN T j
    let Y1 := Y ∩ exactSecondN T j
    let Y0 := Y \ exactSecondN T j
    have hY_split : (∑ i ∈ Y, p i) = (∑ i ∈ Y1, p i) + ∑ i ∈ Y0, p i := by
      have hdisj : Disjoint Y1 Y0 := Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hun : Y1 ∪ Y0 = Y := by
        ext x; simp only [Y1, Y0, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.sum_union hdisj, hun]
    have hY1_le : (∑ i ∈ Y1, p i) ≤ ∑ i ∈ exactSecondN T j, p i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun x _ _ => hp x)
    rcases eq_or_lt_of_le (Finset.sum_nonneg (s := Y0) (fun x _ => hp x)) with h0 | hpos
    · rw [hY_split, ← h0, add_zero]; exact hY1_le
    · have hsum_eq : (∑ y ∈ Y0, p y * ∑ u ∈ outN T y, p u) =
          ∑ y ∈ Y0, p y * ∑ u ∈ inN T y, p u :=
        Finset.sum_congr rfl fun y _ => hbal_mul y
      have hout_lb : ∀ y ∈ Y0,
          (∑ u ∈ outN T y, p u) ≥ (∑ z ∈ Y0, if T y z then p z else 0) +
            (p j + ∑ x ∈ outN T j, p x) := by
        intro y hy
        have hy_in : T y j := mem_inN.mp (Finset.mem_sdiff.mp hy).1
        have hy_not2 : y ∉ exactSecondN T j := (Finset.mem_sdiff.mp hy).2
        have hY0_sub : Y0.filter (T y) ⊆ outN T y := fun z hz =>
          mem_outN.mpr (Finset.mem_filter.mp hz).2
        have hj_mem : j ∈ outN T y := mem_outN.mpr hy_in
        have hX_sub : outN T j ⊆ outN T y := by
          intro x hx
          have hjx : T j x := mem_outN.mp hx
          have hxy : x ≠ y := by
            rintro rfl; exact hori.asymmetric hjx hy_in
          rcases htourn y x hxy.symm with hyx | hxy'
          · exact mem_outN.mpr hyx
          · exfalso; apply hy_not2
            refine mem_exactSecondN.mpr ⟨?_, ?_, x, hjx, hxy'⟩
            · rintro rfl; exact hori.loopless y hy_in
            · intro hjy; exact hori.asymmetric hy_in hjy
        have hd1 : Disjoint (Y0.filter (T y)) (insert j (outN T j)) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have hz_in : T z j := mem_inN.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz1).1).1
          rcases Finset.mem_insert.mp hz2 with rfl | hzx
          · exact hori.loopless z hz_in
          · exact hori.asymmetric hz_in (mem_outN.mp hzx)
        have hj_notX : j ∉ outN T j := fun h => hori.loopless j (mem_outN.mp h)
        have hun_sub : Y0.filter (T y) ∪ insert j (outN T j) ⊆ outN T y :=
          Finset.union_subset hY0_sub (Finset.insert_subset_iff.mpr ⟨hj_mem, hX_sub⟩)
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hun_sub (fun u _ _ => hp u)
        rw [Finset.sum_union hd1, Finset.sum_insert hj_notX, Finset.sum_filter] at hle
        exact hle
      have hin_ub : ∀ y ∈ Y0,
          (∑ u ∈ inN T y, p u) ≤ (∑ z ∈ Y0, if T z y then p z else 0) + ∑ u ∈ Y1, p u := by
        intro y hy
        have hy_in : T y j := mem_inN.mp (Finset.mem_sdiff.mp hy).1
        have hy_not2 : y ∉ exactSecondN T j := (Finset.mem_sdiff.mp hy).2
        have hsub : inN T y ⊆ Y0.filter (fun z => T z y) ∪ Y1 := by
          intro u hu
          have huy : T u y := mem_inN.mp hu
          by_cases huY0 : u ∈ Y0
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨huY0, huy⟩))
          · have huj : u ≠ j := by rintro rfl; exact hori.asymmetric huy hy_in
            have huY : u ∈ Y := by
              rcases htourn u j huj with h1 | h2
              · exact mem_inN.mpr h1
              · exfalso; apply hy_not2
                refine mem_exactSecondN.mpr ⟨?_, ?_, u, h2, huy⟩
                · rintro rfl; exact hori.loopless y hy_in
                · intro hjy; exact hori.asymmetric hy_in hjy
            refine Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨huY, ?_⟩))
            by_contra hu_not2
            exact huY0 (Finset.mem_sdiff.mpr ⟨huY, hu_not2⟩)
        have hdisj : Disjoint (Y0.filter (fun z => T z y)) Y1 := by
          rw [Finset.disjoint_left]
          intro z h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_inter.mp h2).2
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hp u)
        rw [Finset.sum_union hdisj, Finset.sum_filter] at hle
        exact hle
      have hLHS : (∑ y ∈ Y0, ∑ z ∈ Y0, if T y z then p y * p z else 0) +
          (∑ y ∈ Y0, p y) * (p j + ∑ x ∈ outN T j, p x) ≤
            ∑ y ∈ Y0, p y * ∑ u ∈ outN T y, p u := by
        calc (∑ y ∈ Y0, ∑ z ∈ Y0, if T y z then p y * p z else 0) +
              (∑ y ∈ Y0, p y) * (p j + ∑ x ∈ outN T j, p x)
            = ∑ y ∈ Y0, p y * ((∑ z ∈ Y0, if T y z then p z else 0) +
                (p j + ∑ x ∈ outN T j, p x)) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => ?_
              symm; rw [mul_add, Finset.mul_sum]; simp [mul_ite]
          _ ≤ ∑ y ∈ Y0, p y * ∑ u ∈ outN T y, p u :=
              Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hout_lb y hy) (hp y)
      have hRHS : (∑ y ∈ Y0, p y * ∑ u ∈ inN T y, p u) ≤
          (∑ y ∈ Y0, ∑ z ∈ Y0, if T z y then p y * p z else 0) +
          (∑ y ∈ Y0, p y) * (∑ u ∈ Y1, p u) := by
        calc (∑ y ∈ Y0, p y * ∑ u ∈ inN T y, p u)
            ≤ ∑ y ∈ Y0, p y * ((∑ z ∈ Y0, if T z y then p z else 0) + ∑ u ∈ Y1, p u) :=
              Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hin_ub y hy) (hp y)
          _ = (∑ y ∈ Y0, ∑ z ∈ Y0, if T z y then p y * p z else 0) +
              (∑ y ∈ Y0, p y) * (∑ u ∈ Y1, p u) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [mul_add, Finset.mul_sum]; simp [mul_ite]
      have hmid : (∑ y ∈ Y0, p y) * (p j + ∑ x ∈ outN T j, p x) ≤
          (∑ y ∈ Y0, p y) * (∑ u ∈ Y1, p u) := by
        have hc := hcancel Y0
        linarith
      have hdiv := le_of_mul_le_mul_left hmid hpos
      have hf := hfish j
      have hpj := hp j
      linarith
  have hsnc : (∑ i ∈ inN T j, p i) ≤ ∑ i ∈ exactSecondN (revAdj T) j, p i := by
    let X := outN T j
    let X1 := X ∩ exactSecondN (revAdj T) j
    let X0 := X \ exactSecondN (revAdj T) j
    have hX_split : (∑ i ∈ X, p i) = (∑ i ∈ X1, p i) + ∑ i ∈ X0, p i := by
      have hdisj : Disjoint X1 X0 := Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hun : X1 ∪ X0 = X := by
        ext x; simp only [X1, X0, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.sum_union hdisj, hun]
    have hX1_le : (∑ i ∈ X1, p i) ≤ ∑ i ∈ exactSecondN (revAdj T) j, p i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun x _ _ => hp x)
    rcases eq_or_lt_of_le (Finset.sum_nonneg (s := X0) (fun x _ => hp x)) with h0 | hpos
    · have hf := hfish j
      rw [hX_split, ← h0, add_zero] at hf
      exact hf.trans hX1_le
    · have hsum_eq : (∑ x ∈ X0, p x * ∑ u ∈ inN T x, p u) =
          ∑ x ∈ X0, p x * ∑ u ∈ outN T x, p u :=
        Finset.sum_congr rfl fun x _ => (hbal_mul x).symm
      have hin_lb : ∀ x ∈ X0,
          (∑ u ∈ inN T x, p u) ≥ (∑ z ∈ X0, if T z x then p z else 0) +
            (p j + ∑ y ∈ inN T j, p y) := by
        intro x hx
        have hjx : T j x := mem_outN.mp (Finset.mem_sdiff.mp hx).1
        have hx_not2 : x ∉ exactSecondN (revAdj T) j := (Finset.mem_sdiff.mp hx).2
        have hX0_sub : X0.filter (fun z => T z x) ⊆ inN T x := fun z hz =>
          mem_inN.mpr (Finset.mem_filter.mp hz).2
        have hj_mem : j ∈ inN T x := mem_inN.mpr hjx
        have hY_sub : inN T j ⊆ inN T x := by
          intro y hy
          have hyj : T y j := mem_inN.mp hy
          have hyx : y ≠ x := by rintro rfl; exact hori.asymmetric hjx hyj
          rcases htourn y x hyx with h1 | h2
          · exact mem_inN.mpr h1
          · exfalso; apply hx_not2
            refine mem_exactSecondN.mpr ⟨?_, ?_, y, hyj, h2⟩
            · rintro rfl; exact hori.loopless x hjx
            · intro hxj; exact hori.asymmetric hjx hxj
        have hd1 : Disjoint (X0.filter (fun z => T z x)) (insert j (inN T j)) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have hjz : T j z := mem_outN.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz1).1).1
          rcases Finset.mem_insert.mp hz2 with rfl | hzy
          · exact hori.loopless z hjz
          · exact hori.asymmetric hjz (mem_inN.mp hzy)
        have hj_notY : j ∉ inN T j := fun h => hori.loopless j (mem_inN.mp h)
        have hun_sub : X0.filter (fun z => T z x) ∪ insert j (inN T j) ⊆ inN T x :=
          Finset.union_subset hX0_sub (Finset.insert_subset_iff.mpr ⟨hj_mem, hY_sub⟩)
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hun_sub (fun u _ _ => hp u)
        rw [Finset.sum_union hd1, Finset.sum_insert hj_notY, Finset.sum_filter] at hle
        exact hle
      have hout_ub : ∀ x ∈ X0,
          (∑ u ∈ outN T x, p u) ≤ (∑ z ∈ X0, if T x z then p z else 0) + ∑ u ∈ X1, p u := by
        intro x hx
        have hjx : T j x := mem_outN.mp (Finset.mem_sdiff.mp hx).1
        have hx_not2 : x ∉ exactSecondN (revAdj T) j := (Finset.mem_sdiff.mp hx).2
        have hsub : outN T x ⊆ X0.filter (T x) ∪ X1 := by
          intro u hu
          have hxu : T x u := mem_outN.mp hu
          by_cases huX0 : u ∈ X0
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨huX0, hxu⟩))
          · have hju : j ≠ u := by rintro rfl; exact hori.asymmetric hjx hxu
            have huX : u ∈ X := by
              rcases htourn j u hju with h1 | h2
              · exact mem_outN.mpr h1
              · exfalso; apply hx_not2
                refine mem_exactSecondN.mpr ⟨?_, ?_, u, h2, hxu⟩
                · rintro rfl; exact hori.loopless x hjx
                · intro hxj; exact hori.asymmetric hjx hxj
            refine Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨huX, ?_⟩))
            by_contra hu_not2
            exact huX0 (Finset.mem_sdiff.mpr ⟨huX, hu_not2⟩)
        have hdisj : Disjoint (X0.filter (T x)) X1 := by
          rw [Finset.disjoint_left]
          intro z h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_inter.mp h2).2
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hp u)
        rw [Finset.sum_union hdisj, Finset.sum_filter] at hle
        exact hle
      have hLHS : (∑ x ∈ X0, ∑ z ∈ X0, if T z x then p x * p z else 0) +
          (∑ x ∈ X0, p x) * (p j + ∑ y ∈ inN T j, p y) ≤
            ∑ x ∈ X0, p x * ∑ u ∈ inN T x, p u := by
        calc (∑ x ∈ X0, ∑ z ∈ X0, if T z x then p x * p z else 0) +
              (∑ x ∈ X0, p x) * (p j + ∑ y ∈ inN T j, p y)
            = ∑ x ∈ X0, p x * ((∑ z ∈ X0, if T z x then p z else 0) +
                (p j + ∑ y ∈ inN T j, p y)) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              symm; rw [mul_add, Finset.mul_sum]; simp [mul_ite]
          _ ≤ ∑ x ∈ X0, p x * ∑ u ∈ inN T x, p u :=
              Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hin_lb x hx) (hp x)
      have hRHS : (∑ x ∈ X0, p x * ∑ u ∈ outN T x, p u) ≤
          (∑ x ∈ X0, ∑ z ∈ X0, if T x z then p x * p z else 0) +
          (∑ x ∈ X0, p x) * (∑ u ∈ X1, p u) := by
        calc (∑ x ∈ X0, p x * ∑ u ∈ outN T x, p u)
            ≤ ∑ x ∈ X0, p x * ((∑ z ∈ X0, if T x z then p z else 0) + ∑ u ∈ X1, p u) :=
              Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hout_ub x hx) (hp x)
          _ = (∑ x ∈ X0, ∑ z ∈ X0, if T x z then p x * p z else 0) +
              (∑ x ∈ X0, p x) * (∑ u ∈ X1, p u) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [mul_add, Finset.mul_sum]; simp [mul_ite]
      have hmid : (∑ x ∈ X0, p x) * (p j + ∑ y ∈ inN T j, p y) ≤
          (∑ x ∈ X0, p x) * (∑ u ∈ X1, p u) := by
        have hc := hcancel X0
        linarith
      have hdiv := le_of_mul_le_mul_left hmid hpos
      have hpj := hp j
      linarith
  have hsull2 : 2 * (∑ i ∈ inN T j, p i) ≤ ∑ i ∈ outBall T 2 j, p i := by
    have hdisj : Disjoint (outN T j) (exactSecondN T j) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (mem_exactSecondN.mp hu2).2.1 (mem_outN.mp hu1)
    have hsub : outN T j ∪ exactSecondN T j ⊆ outBall T 2 j := by
      intro u hu
      rcases Finset.mem_union.mp hu with h | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, by decide, by decide, ⟨u, mem_outN.mp h, rfl⟩⟩
      · obtain ⟨_, _, w, hjw, hwu⟩ := mem_exactSecondN.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 2, by decide, by decide, ⟨w, hjw, u, hwu, rfl⟩⟩
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hp u)
    rw [Finset.sum_union hdisj] at hsum_le
    have hf := hfish j
    linarith
  refine ⟨hsull1, hsnc, hsull2, ?_⟩
  intro c hc
  have hcm1 : 0 ≤ c - 1 := by linarith
  have hf := mul_le_mul_of_nonneg_left (hfish j) hcm1
  linarith

/-! ### Part 13: Prime Cayley Hall Matching & All-`q` CH, Degree-Imbalance Proofs of
    Sullivan-2 / `CH(3)` without Transitive Triangles, Weak-Order Tournament `Mquad`,
    and Support Monotonicity -/

section Part13

open scoped Pointwise

/-- **Prime-Order Abelian Cayley Hall Matching Theorem:**
    For every prime `p`, every asymmetric subset `S ⊆ ZMod p` (`0 ∉ S` and `S ∩ (-S) = ∅`),
    and every `T ⊆ S`, `|T| ≤ |(T + S) \ S|`.
    In particular (`T = S`), every prime-order Cayley oriented graph satisfies both
    Seymour's Second Neighborhood Conjecture and Conjecture E. -/
theorem abelian_cayley_hall_prime {p : ℕ} (hp : p.Prime)
    (S T : Finset (ZMod p)) (h0 : (0 : ZMod p) ∉ S)
    (hasym : ∀ x ∈ S, -x ∉ S) (hTS : T ⊆ S) :
    T.card ≤ ((T + S) \ S).card := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hTe : T = ∅
  · subst hTe; simp
  have hT : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
  have hS : S.Nonempty := hT.mono hTS
  have h0TS : (0 : ZMod p) ∉ T + S := by
    intro hmem
    obtain ⟨t, ht, s, hs, hts⟩ := Finset.mem_add.mp hmem
    have hseq : s = -t := eq_neg_of_add_eq_zero_right hts
    rw [hseq] at hs
    exact hasym t (hTS ht) hs
  have hlt : (T + S).card < p := by
    have hss : T + S ⊂ (Finset.univ : Finset (ZMod p)) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
      intro heq
      exact h0TS (heq ▸ Finset.mem_univ (0 : ZMod p))
    have hc := Finset.card_lt_card hss
    simpa [ZMod.card p] using hc
  by_cases hsub : S ⊆ T + S
  · let T0 : Finset (ZMod p) := insert 0 T
    have h0T : (0 : ZMod p) ∉ T := fun h => h0 (hTS h)
    have hT0_card : T0.card = T.card + 1 := Finset.card_insert_of_notMem h0T
    have hT0_eq : T0 + S = T + S := by
      apply Finset.Subset.antisymm
      · intro x hx
        obtain ⟨a, ha, s, hs, rfl⟩ := Finset.mem_add.mp hx
        rcases Finset.mem_insert.mp ha with rfl | haT
        · rw [zero_add]; exact hsub hs
        · exact Finset.add_mem_add haT hs
      · exact Finset.add_subset_add_right (Finset.subset_insert 0 T)
    have hcd := ZMod.cauchy_davenport hp (Finset.insert_nonempty (0 : ZMod p) T) hS
    rw [hT0_eq, hT0_card] at hcd
    have hcd' : T.card + 1 + S.card - 1 ≤ (T + S).card := by
      rcases min_le_iff.mp hcd with hp_le | hle
      · omega
      · exact hle
    have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
    omega
  · obtain ⟨s0, hs0S, hs0not⟩ := Finset.not_subset.mp hsub
    have hinter_lt : ((T + S) ∩ S).card < S.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, ?_⟩)
      intro heq
      have : s0 ∈ (T + S) ∩ S := heq.symm ▸ hs0S
      exact hs0not (Finset.mem_inter.mp this).1
    have hcd := ZMod.cauchy_davenport hp hT hS
    have hcd' : T.card + S.card - 1 ≤ (T + S).card := by
      rcases min_le_iff.mp hcd with hp_le | hle
      · omega
      · exact hle
    have hsdiff := Finset.card_sdiff_add_card_inter (T + S) S
    omega

private lemma hasWalk_snoc {V : Type*} {D : V → V → Prop} {l : ℕ} {u v w : V}
    (hw : hasWalk D l u v) (hvw : D v w) :
    hasWalk D (l + 1) u w := by
  induction l generalizing u with
  | zero =>
    subst hw
    exact ⟨w, hvw, rfl⟩
  | succ l ih =>
    obtain ⟨x, hux, hxv⟩ := hw
    exact ⟨x, hux, ih hxv⟩

/-- **Unconditional All-`q` Caccetta–Häggkvist / Behzad–Chartrand–Wall for Prime-Order Cayley Digraphs:**
    For every prime `p`, every `q ≥ 1`, and every `S ⊆ ZMod p` whose Cayley digraph
    `u → v ↔ v - u ∈ S` has no directed cycle of length `1 ≤ l ≤ q`, we have `q * |S| < p`. -/
theorem abelian_cayley_CH_allq_prime {p q : ℕ} (hp : p.Prime) (hq : 1 ≤ q)
    (S : Finset (ZMod p))
    (hfree : IsQFree (fun u v : ZMod p => v - u ∈ S) q) :
    q * S.card < p := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hSe : S = ∅
  · subst hSe; simpa using hp.pos
  have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
  let D : ZMod p → ZMod p → Prop := fun u v => v - u ∈ S
  let S0 : Finset (ZMod p) := insert 0 S
  let A : ℕ → Finset (ZMod p) := Nat.rec S (fun _ prev => prev + S0)
  have hwalk : ∀ (k : ℕ) (x : ZMod p), x ∈ A k →
      ∃ l, 1 ≤ l ∧ l ≤ k + 1 ∧ hasWalk D l 0 x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      refine ⟨1, le_rfl, le_rfl, x, ?_, rfl⟩
      simpa [D, A] using hx
    | succ k ih =>
      intro x hx
      obtain ⟨a, ha, s, hs, rfl⟩ := Finset.mem_add.mp hx
      obtain ⟨l, hl1, hl2, hwa⟩ := ih a ha
      rcases Finset.mem_insert.mp hs with rfl | hsS
      · exact ⟨l, hl1, by omega, by simpa using hwa⟩
      · refine ⟨l + 1, by omega, by omega, hasWalk_snoc hwa ?_⟩
        simpa [D] using hsS
  have h0A : ∀ k : ℕ, k + 1 ≤ q → (0 : ZMod p) ∉ A k := by
    intro k hk hmem
    obtain ⟨l, hl1, hl2, hwl⟩ := hwalk k 0 hmem
    exact hfree l hl1 (by omega) 0 hwl
  have h0S : (0 : ZMod p) ∉ S := h0A 0 hq
  have hS0_card : S0.card = S.card + 1 := Finset.card_insert_of_notMem h0S
  have hgrow : ∀ k : ℕ, k + 1 ≤ q → (k + 1) * S.card ≤ (A k).card ∧ (A k).Nonempty := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨by simp [A], hS⟩
    | succ k ih =>
      intro hk
      obtain ⟨hcard_prev, hne_prev⟩ := ih (by omega)
      have h0next : (0 : ZMod p) ∉ A (k + 1) := h0A (k + 1) hk
      have hlt : (A (k + 1)).card < p := by
        have hss : A (k + 1) ⊂ (Finset.univ : Finset (ZMod p)) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
          intro heq
          exact h0next (heq ▸ Finset.mem_univ (0 : ZMod p))
        have hc := Finset.card_lt_card hss
        simpa [ZMod.card p] using hc
      have hcd := ZMod.cauchy_davenport hp hne_prev (Finset.insert_nonempty (0 : ZMod p) S)
      change min p ((A k).card + S0.card - 1) ≤ (A (k + 1)).card at hcd
      rw [hS0_card] at hcd
      have hcd' : (A k).card + (S.card + 1) - 1 ≤ (A (k + 1)).card := by
        rcases min_le_iff.mp hcd with hp_le | hle
        · omega
        · exact hle
      have hne_next : (A (k + 1)).Nonempty :=
        hne_prev.add (Finset.insert_nonempty (0 : ZMod p) S)
      refine ⟨?_, hne_next⟩
      have hmul : (k + 1 + 1) * S.card = (k + 1) * S.card + S.card := by ring
      omega
  have hfinal := (hgrow (q - 1) (by omega)).1
  have h0last : (0 : ZMod p) ∉ A (q - 1) := h0A (q - 1) (by omega)
  have hlt : (A (q - 1)).card < p := by
    have hss : A (q - 1) ⊂ (Finset.univ : Finset (ZMod p)) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
      intro heq
      exact h0last (heq ▸ Finset.mem_univ (0 : ZMod p))
    have hc := Finset.card_lt_card hss
    simpa [ZMod.card p] using hc
  have hqeq : q - 1 + 1 = q := by omega
  rw [hqeq] at hfinal
  omega

end Part13

private lemma inN_subset_exactSecondN_revAdj_of_no_trans {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z) {u v : V} (huv : D u v) :
    inN D u ⊆ exactSecondN (revAdj D) v := by
  intro x hx
  have hxu : D x u := mem_inN.mp hx
  refine mem_exactSecondN.mpr ⟨?_, ?_, u, huv, hxu⟩
  · rintro rfl
    exact hf 2 (by decide) (by decide) u ⟨x, huv, u, hxu, rfl⟩
  · exact ht x u v hxu huv

private lemma sum_inN_card_eq_sum_outN_card {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] :
    (∑ v : V, (inN D v).card) = ∑ u : V, (outN D u).card := by
  have h1 : ∀ v : V, (inN D v).card = ∑ u : V, if D u v then 1 else 0 := fun v => by
    simp [inN]
  have h2 : ∀ u : V, (outN D u).card = ∑ v : V, if D u v then 1 else 0 := fun u => by
    simp [outN]
  simp_rw [h1, h2]
  exact Finset.sum_comm

/-- **Exact Quadratic Degree-Imbalance Inequality (`β = 1`) for Sullivan-2 without Transitive Triangles:**
    On every `r`-out-regular oriented graph `D` with no transitive triangles,
    `∑ v, (d⁻(v) - r)² ≤ ∑ v, d⁻(v) * (|N^{--}(v)| + d⁻(v) - 2r)`. -/
theorem sullivan2_beta1_outRegular_no_transitive_triangle {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z)
    {r : ℕ} (hreg : ∀ u : V, (outN D u).card = r) :
    (∑ v : V, (((inN D v).card : ℝ) - (r : ℝ)) ^ 2) ≤
      ∑ v : V, ((inN D v).card : ℝ) *
        (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ)) := by
  have hstep : ∀ v : V,
      (∑ u ∈ inN D v, ((inN D u).card : ℝ)) ≤
        ((inN D v).card : ℝ) * ((exactSecondN (revAdj D) v).card : ℝ) := by
    intro v
    calc (∑ u ∈ inN D v, ((inN D u).card : ℝ))
        ≤ ∑ _u ∈ inN D v, ((exactSecondN (revAdj D) v).card : ℝ) := by
          refine Finset.sum_le_sum fun u hu => ?_
          exact Nat.cast_le.mpr (Finset.card_le_card
            (inN_subset_exactSecondN_revAdj_of_no_trans D hf ht (mem_inN.mp hu)))
      _ = ((inN D v).card : ℝ) * ((exactSecondN (revAdj D) v).card : ℝ) := by
          simp
  have hsum_step : (∑ v : V, ∑ u ∈ inN D v, ((inN D u).card : ℝ)) ≤
      ∑ v : V, ((inN D v).card : ℝ) * ((exactSecondN (revAdj D) v).card : ℝ) :=
    Finset.sum_le_sum fun v _ => hstep v
  have hswap : (∑ v : V, ∑ u ∈ inN D v, ((inN D u).card : ℝ)) =
      (r : ℝ) * ∑ u : V, ((inN D u).card : ℝ) := by
    have h1 : (∑ v : V, ∑ u ∈ inN D v, ((inN D u).card : ℝ)) =
        ∑ u : V, ∑ v : V, if D u v then ((inN D u).card : ℝ) else 0 := by
      simp_rw [inN, Finset.sum_filter]
      exact Finset.sum_comm
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter]
    change (∑ _v ∈ outN D u, ((inN D u).card : ℝ)) = (r : ℝ) * ((inN D u).card : ℝ)
    rw [Finset.sum_const, nsmul_eq_mul, hreg u]
  have htot : (∑ v : V, ((inN D v).card : ℝ)) = (Fintype.card V : ℝ) * (r : ℝ) := by
    have hnat : (∑ v : V, (inN D v).card) = Fintype.card V * r := by
      rw [sum_inN_card_eq_sum_outN_card]
      simp_rw [hreg]
      simp
    exact_mod_cast hnat
  have hlhs : (∑ v : V, (((inN D v).card : ℝ) - (r : ℝ)) ^ 2) =
      (∑ v : V, ((inN D v).card : ℝ) ^ 2) - 2 * (r : ℝ) * (∑ v : V, ((inN D v).card : ℝ)) +
        (Fintype.card V : ℝ) * (r : ℝ) ^ 2 := by
    have hterm : ∀ v : V, (((inN D v).card : ℝ) - (r : ℝ)) ^ 2 =
        ((inN D v).card : ℝ) ^ 2 - 2 * (r : ℝ) * ((inN D v).card : ℝ) + (r : ℝ) ^ 2 :=
      fun v => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  have hrhs : (∑ v : V, ((inN D v).card : ℝ) *
      (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ))) =
      (∑ v : V, ((inN D v).card : ℝ) * ((exactSecondN (revAdj D) v).card : ℝ)) +
      (∑ v : V, ((inN D v).card : ℝ) ^ 2) -
      2 * (r : ℝ) * (∑ v : V, ((inN D v).card : ℝ)) := by
    have hterm : ∀ v : V, ((inN D v).card : ℝ) *
        (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ)) =
        ((inN D v).card : ℝ) * ((exactSecondN (revAdj D) v).card : ℝ) +
          ((inN D v).card : ℝ) ^ 2 - 2 * (r : ℝ) * ((inN D v).card : ℝ) :=
      fun v => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlhs, hrhs]
  rw [hswap] at hsum_step
  have hrr : (r : ℝ) * (∑ v : V, ((inN D v).card : ℝ)) = (Fintype.card V : ℝ) * (r : ℝ) ^ 2 := by
    rw [htot]; ring
  linarith

/-- **Exact Cubic Degree-Imbalance Identity (`β = 2`) for Sullivan-2 without Transitive Triangles:**
    On every `r`-out-regular oriented graph `D` with no transitive triangles, letting `δ(v) = d⁻(v) - r`,
    `(1/2) ∑_{u→v} (δ(u) + δ(v))² + (1/2) ∑ v, (r + d⁻(v)) δ(v)² ≤ ∑ v, d⁻(v)² (|N^{--}(v)| + d⁻(v) - 2r)`. -/
theorem sullivan2_beta2_outRegular_no_transitive_triangle {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z)
    {r : ℕ} (hreg : ∀ u : V, (outN D u).card = r) :
    (1 / 2 : ℝ) * (∑ u : V, ∑ v ∈ outN D u,
        ((((inN D u).card : ℝ) - (r : ℝ)) + (((inN D v).card : ℝ) - (r : ℝ))) ^ 2) +
    (1 / 2 : ℝ) * (∑ v : V, ((r : ℝ) + ((inN D v).card : ℝ)) *
        (((inN D v).card : ℝ) - (r : ℝ)) ^ 2) ≤
      ∑ v : V, ((inN D v).card : ℝ) ^ 2 *
        (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ)) := by
  let d : V → ℝ := fun v => ((inN D v).card : ℝ)
  let δ : V → ℝ := fun v => d v - (r : ℝ)
  have hd_eq : ∀ v : V, d v = (r : ℝ) + δ v := fun v => by dsimp [δ]; ring
  have hsum_δ : (∑ v : V, δ v) = 0 := by
    have htot : (∑ v : V, d v) = (Fintype.card V : ℝ) * (r : ℝ) := by
      have hnat : (∑ v : V, (inN D v).card) = Fintype.card V * r := by
        rw [sum_inN_card_eq_sum_outN_card]
        simp_rw [hreg]; simp
      dsimp only [d]
      exact_mod_cast hnat
    dsimp [δ]
    rw [Finset.sum_sub_distrib, htot]
    simp
  have hstep : ∀ v : V,
      (∑ u ∈ inN D v, d v * d u) ≤
        (d v) ^ 2 * ((exactSecondN (revAdj D) v).card : ℝ) := by
    intro v
    calc (∑ u ∈ inN D v, d v * d u)
        = d v * (∑ u ∈ inN D v, d u) := by rw [Finset.mul_sum]
      _ ≤ d v * (d v * ((exactSecondN (revAdj D) v).card : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc (∑ u ∈ inN D v, d u)
              ≤ ∑ _u ∈ inN D v, ((exactSecondN (revAdj D) v).card : ℝ) := by
                refine Finset.sum_le_sum fun u hu => ?_
                exact Nat.cast_le.mpr (Finset.card_le_card
                  (inN_subset_exactSecondN_revAdj_of_no_trans D hf ht (mem_inN.mp hu)))
            _ = d v * ((exactSecondN (revAdj D) v).card : ℝ) := by simp [d]
      _ = (d v) ^ 2 * ((exactSecondN (revAdj D) v).card : ℝ) := by ring
  have hsum_edge : (∑ v : V, ∑ u ∈ inN D v, d v * d u) =
      ∑ u : V, ∑ v ∈ outN D u, d u * d v := by
    simp only [inN, outN, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have hsum_step : (∑ u : V, ∑ v ∈ outN D u, d u * d v) ≤
      ∑ v : V, (d v) ^ 2 * ((exactSecondN (revAdj D) v).card : ℝ) := by
    rw [← hsum_edge]
    exact Finset.sum_le_sum fun v _ => hstep v
  have hedge_f : ∀ f : V → ℝ, (∑ u : V, ∑ _v ∈ outN D u, f u) = (r : ℝ) * ∑ u : V, f u := by
    intro f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, hreg u]
  have hedge_g : ∀ g : V → ℝ, (∑ u : V, ∑ v ∈ outN D u, g v) = ∑ v : V, d v * g v := by
    intro g
    trans (∑ v : V, ∑ _u ∈ inN D v, g v)
    · simp only [outN, inN, Finset.sum_filter]
      exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
  have hsq_edge : (∑ u : V, ∑ v ∈ outN D u, (δ u + δ v) ^ 2) =
      (∑ v : V, ((r : ℝ) + d v) * (δ v) ^ 2) + 2 * (∑ u : V, ∑ v ∈ outN D u, δ u * δ v) := by
    have hterm : ∀ u v : V, (δ u + δ v) ^ 2 = (δ u) ^ 2 + (δ v) ^ 2 + 2 * (δ u * δ v) :=
      fun u v => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hedge_f (fun u => (δ u) ^ 2), hedge_g (fun v => (δ v) ^ 2), Finset.mul_sum,
        ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun v _ => by ring
  have hdu_dv : (∑ u : V, ∑ v ∈ outN D u, d u * d v) =
      (Fintype.card V : ℝ) * (r : ℝ) ^ 3 + (r : ℝ) * (∑ v : V, (δ v) ^ 2) +
        (∑ u : V, ∑ v ∈ outN D u, δ u * δ v) := by
    have hterm : ∀ u v : V, d u * d v = (r : ℝ) ^ 2 + (r : ℝ) * δ u + (r : ℝ) * δ v + δ u * δ v := by
      intro u v; rw [hd_eq u, hd_eq v]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : (∑ u : V, ∑ _v ∈ outN D u, (r : ℝ) ^ 2) = (Fintype.card V : ℝ) * (r : ℝ) ^ 3 := by
      rw [hedge_f (fun _ => (r : ℝ) ^ 2)]; simp; ring
    have h2 : (∑ u : V, ∑ _v ∈ outN D u, (r : ℝ) * δ u) = 0 := by
      rw [hedge_f (fun u => (r : ℝ) * δ u), ← Finset.mul_sum, hsum_δ, mul_zero, mul_zero]
    have h3 : (∑ u : V, ∑ v ∈ outN D u, (r : ℝ) * δ v) = (r : ℝ) * (∑ v : V, (δ v) ^ 2) := by
      rw [hedge_g (fun v => (r : ℝ) * δ v)]
      have hterm2 : ∀ v : V, d v * ((r : ℝ) * δ v) = (r : ℝ) ^ 2 * δ v + (r : ℝ) * (δ v) ^ 2 := by
        intro v; rw [hd_eq v]; ring
      simp_rw [hterm2, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_δ, mul_zero, zero_add]
    rw [h1, h2, h3]; ring
  have hcube : (∑ v : V, (d v) ^ 2 * (d v - 2 * (r : ℝ))) =
      -(Fintype.card V : ℝ) * (r : ℝ) ^ 3 + (r : ℝ) * (∑ v : V, (δ v) ^ 2) +
        (∑ v : V, (δ v) ^ 3) := by
    have hterm : ∀ v : V, (d v) ^ 2 * (d v - 2 * (r : ℝ)) =
        -(r : ℝ) ^ 3 - (r : ℝ) ^ 2 * δ v + (r : ℝ) * (δ v) ^ 2 + (δ v) ^ 3 := by
      intro v; rw [hd_eq v]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_δ]
    simp
  have hcomb : (∑ v : V, ((r : ℝ) + d v) * (δ v) ^ 2) =
      2 * (r : ℝ) * (∑ v : V, (δ v) ^ 2) + (∑ v : V, (δ v) ^ 3) := by
    have hterm : ∀ v : V, ((r : ℝ) + d v) * (δ v) ^ 2 =
        2 * (r : ℝ) * (δ v) ^ 2 + (δ v) ^ 3 := by
      intro v; rw [hd_eq v]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrhs_split : (∑ v : V, (d v) ^ 2 *
      (((exactSecondN (revAdj D) v).card : ℝ) + d v - 2 * (r : ℝ))) =
      (∑ v : V, (d v) ^ 2 * ((exactSecondN (revAdj D) v).card : ℝ)) +
      (∑ v : V, (d v) ^ 2 * (d v - 2 * (r : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  change (1 / 2 : ℝ) * (∑ u : V, ∑ v ∈ outN D u, (δ u + δ v) ^ 2) +
      (1 / 2 : ℝ) * (∑ v : V, ((r : ℝ) + d v) * (δ v) ^ 2) ≤
      ∑ v : V, (d v) ^ 2 * (((exactSecondN (revAdj D) v).card : ℝ) + d v - 2 * (r : ℝ))
  rw [hrhs_split, hsq_edge, hcube]
  linarith

/-- **Unconditional Sullivan-2 and Literal `CH(3)` for Every `r`-Out-Regular Digraph without
    Transitive Triangles (in particular, Every Bipartite / Undirected-Triangle-Free Digraph):** -/
theorem ch3_outRegular_no_transitive_triangle {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    (D : Fin n → Fin n → Prop) [DecidableRel D] (hfree : IsQFree D 3)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z)
    (hreg : ∀ u : Fin n, (outN D u).card = r) :
    (∃ v : Fin n, 2 * r ≤ (outBall (revAdj D) 2 v).card) ∧ 3 * r < n := by
  classical
  have hfree2 : IsQFree D 2 := fun k hk1 hk2 => hfree k hk1 (by omega)
  have hineq := sullivan2_beta1_outRegular_no_transitive_triangle D hfree2 ht hreg
  have hnonneg : 0 ≤ ∑ v : Fin n, (((inN D v).card : ℝ) - (r : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun v _ => sq_nonneg _
  have hsum_ge : (0 : ℝ) ≤ ∑ v : Fin n, ((inN D v).card : ℝ) *
      (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ)) :=
    hnonneg.trans hineq
  have hex_v : ∃ v : Fin n, 2 * r ≤ (exactSecondN (revAdj D) v).card + (inN D v).card := by
    by_contra hall
    push Not at hall
    have hlt_all : ∀ v : Fin n,
        (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ)) < 0 := by
      intro v
      have hv := hall v
      have hcast : (((exactSecondN (revAdj D) v).card + (inN D v).card : ℕ) : ℝ) <
          ((2 * r : ℕ) : ℝ) := Nat.cast_lt.mpr hv
      push_cast at hcast
      linarith
    have hsum_pos : (0 : ℕ) < ∑ v : Fin n, (inN D v).card := by
      rw [sum_inN_card_eq_sum_outN_card]
      simp_rw [hreg]
      simp [Nat.mul_pos hn hr]
    obtain ⟨v0, _, hv0_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
    have hsum_lt : (∑ v : Fin n, ((inN D v).card : ℝ) *
        (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ))) < 0 := by
      refine (Finset.sum_lt_sum (s := Finset.univ)
          (f := fun v => ((inN D v).card : ℝ) *
            (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ)))
          (g := fun _ => (0 : ℝ))
          (fun v _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hlt_all v).le)
          ⟨v0, Finset.mem_univ v0, mul_neg_of_pos_of_neg
            (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv0_pos)) (hlt_all v0)⟩).trans_eq (by simp)
    linarith
  obtain ⟨v, hv⟩ := hex_v
  have hin_eq : (outN (revAdj D) v).card = (inN D v).card := by congr 1
  have hb2 := outN_card_add_exactSecondN_le_outBall2 (revAdj D) v
  rw [hin_eq] at hb2
  have hsull : 2 * r ≤ (outBall (revAdj D) 2 v).card := by omega
  refine ⟨⟨v, hsull⟩, ?_⟩
  have h1out : outN D v ⊆ outBall D 1 v := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, le_rfl, le_rfl, ⟨u, mem_outN.mp hu, rfl⟩⟩
  have hfree12 : IsQFree D (1 + 2) := hfree
  have hdisj := disjoint_outBall_revOutBall (a := 1) (b := 2) hfree12 v
  have hsub : outBall D 1 v ∪ outBall (revAdj D) 2 v ⊆ Finset.univ.erase v := by
    intro u hu
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    rcases Finset.mem_union.mp hu with h | h
    · exact not_mem_outBall_self (by decide : 1 ≤ 3) hfree u h
    · exact not_mem_outBall_self (by decide : 2 ≤ 3) (isQFree_revAdj hfree) u h
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin] at hc
  have h1c := Finset.card_le_card h1out
  rw [hreg v] at h1c
  omega

/-- **Master Conjecture Q (`mquad ≥ 0`) on Every Weak-Order Tournament:**
    For every finite tournament `T` partitioned into a transitive ordering of nonempty
    3-cycle-covered strong components `comp : V → Fin m`, and every nonnegative weight `w ≥ 0`,
    `0 ≤ mquad T w` via Cauchy–Schwarz + skew-symmetry reduction to `Mquad_transitive_tournament`. -/
theorem Mquad_weak_order_tournament {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (T : V → V → Prop) [DecidableRel T]
    (hori : OAI.SeymourSecondNeighborhood.IsOriented T)
    (htourn : ∀ u v : V, u ≠ v → T u v ∨ T v u)
    (comp : V → Fin m) (hsurj : Function.Surjective comp)
    (hord : ∀ u v : V, comp u < comp v → T u v)
    (htri : ∀ u v : V, comp u = comp v → T u v → ∃ z : V, T v z ∧ T z u)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    0 ≤ mquad T w := by
  classical
  let C : Fin m → Finset V := fun a => Finset.univ.filter (fun v => comp v = a)
  let W : Fin m → ℝ := fun a => ∑ v ∈ C a, w v
  have hW_nonneg : ∀ a, 0 ≤ W a := fun a => Finset.sum_nonneg fun v _ => hw v
  have hcomp_le_of_T : ∀ {u v : V}, T u v → comp u ≤ comp v := by
    intro u v huv
    by_contra hlt
    exact hori.asymmetric huv (hord v u (lt_of_not_ge hlt))
  -- Step 1: exact cross-block reduction of `2 wᵀ(N₂ - A) w`.
  have hpair : ∀ u v : V,
      ((if v ∈ exactSecondN T u then (1 : ℝ) else 0) +
       (if u ∈ exactSecondN T v then (1 : ℝ) else 0) -
       (if T u v then (1 : ℝ) else 0) -
       (if T v u then (1 : ℝ) else 0)) =
      if comp u < comp v then (-1 : ℝ) else if comp v < comp u then (-1 : ℝ) else 0 := by
    intro u v
    rcases lt_trichotomy (comp u) (comp v) with hlt | heq | hgt
    · have huv : T u v := hord u v hlt
      have hvu : ¬ T v u := fun h => hori.asymmetric huv h
      have hnot1 : v ∉ exactSecondN T u := fun h => (mem_exactSecondN.mp h).2.1 huv
      have hnot2 : u ∉ exactSecondN T v := by
        intro h
        obtain ⟨_, _, z, hvz, hzu⟩ := mem_exactSecondN.mp h
        have h1 := hcomp_le_of_T hvz
        have h2 := hcomp_le_of_T hzu
        exact absurd (lt_of_lt_of_le hlt h1) (not_lt.mpr h2)
      simp only [hlt, huv, hvu, hnot1, hnot2, ↓reduceIte]; ring
    · have h1 : ¬ comp u < comp v := by rw [heq]; exact lt_irrefl _
      have h2 : ¬ comp v < comp u := by rw [heq]; exact lt_irrefl _
      by_cases huv_eq : u = v
      · subst huv_eq
        have hnoT : ¬ T u u := hori.loopless u
        have hnoN2 : u ∉ exactSecondN T u := fun h => (mem_exactSecondN.mp h).1 rfl
        simp only [h1, hnoT, hnoN2, ↓reduceIte]; ring
      · rcases htourn u v huv_eq with huv | hvu
        · have hnotvu : ¬ T v u := fun h => hori.asymmetric huv h
          have hnot1 : v ∉ exactSecondN T u := fun h => (mem_exactSecondN.mp h).2.1 huv
          obtain ⟨z, hvz, hzu⟩ := htri u v heq huv
          have hmem2 : u ∈ exactSecondN T v := mem_exactSecondN.mpr ⟨huv_eq, hnotvu, z, hvz, hzu⟩
          simp only [h1, h2, huv, hnotvu, hnot1, hmem2, ↓reduceIte]; ring
        · have hnotuv : ¬ T u v := fun h => hori.asymmetric hvu h
          have hnot2 : u ∉ exactSecondN T v := fun h => (mem_exactSecondN.mp h).2.1 hvu
          obtain ⟨z, huz, hzv⟩ := htri v u heq.symm hvu
          have hmem1 : v ∈ exactSecondN T u :=
            mem_exactSecondN.mpr ⟨Ne.symm huv_eq, hnotuv, z, huz, hzv⟩
          simp only [h1, h2, hvu, hnotuv, hnot2, hmem1, ↓reduceIte]; ring
    · have hvu : T v u := hord v u hgt
      have huv : ¬ T u v := fun h => hori.asymmetric hvu h
      have hnot2 : u ∉ exactSecondN T v := fun h => (mem_exactSecondN.mp h).2.1 hvu
      have hnot1 : v ∉ exactSecondN T u := by
        intro h
        obtain ⟨_, _, z, huz, hzv⟩ := mem_exactSecondN.mp h
        have h1 := hcomp_le_of_T huz
        have h2 := hcomp_le_of_T hzv
        exact absurd (lt_of_lt_of_le hgt h1) (not_lt.mpr h2)
      have hnotlt : ¬ comp u < comp v := not_lt.mpr hgt.le
      simp only [hnotlt, hgt, hvu, huv, hnot1, hnot2, ↓reduceIte]; ring
  have hlin_part :
      2 * (∑ u : V, ∑ v ∈ exactSecondN T u, w u * w v) -
      2 * (∑ u : V, ∑ v ∈ outN T u, w u * w v) =
      -(2 * ∑ a : Fin m, ∑ b : Fin m, if a < b then W a * W b else 0) := by
    have hN2_sym : 2 * (∑ u : V, ∑ v ∈ exactSecondN T u, w u * w v) =
        ∑ u : V, ∑ v : V,
          ((if v ∈ exactSecondN T u then (1 : ℝ) else 0) +
           (if u ∈ exactSecondN T v then (1 : ℝ) else 0)) * (w u * w v) := by
      have h1 : (∑ u : V, ∑ v ∈ exactSecondN T u, w u * w v) =
          ∑ u : V, ∑ v : V, (if v ∈ exactSecondN T u then (1 : ℝ) else 0) * (w u * w v) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hf : (∑ v ∈ exactSecondN T u, w u * w v) =
            ∑ v : V, if v ∈ exactSecondN T u then w u * w v else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl); ext x; simp
        rw [hf]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      have h2 : (∑ u : V, ∑ v : V, (if v ∈ exactSecondN T u then (1 : ℝ) else 0) * (w u * w v)) =
          ∑ u : V, ∑ v : V, (if u ∈ exactSecondN T v then (1 : ℝ) else 0) * (w u * w v) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      rw [h1, two_mul]; conv_lhs => arg 2; rw [h2]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    have hA_sym : 2 * (∑ u : V, ∑ v ∈ outN T u, w u * w v) =
        ∑ u : V, ∑ v : V,
          ((if T u v then (1 : ℝ) else 0) + (if T v u then (1 : ℝ) else 0)) * (w u * w v) := by
      have h1 : (∑ u : V, ∑ v ∈ outN T u, w u * w v) =
          ∑ u : V, ∑ v : V, (if T u v then (1 : ℝ) else 0) * (w u * w v) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [outN, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      have h2 : (∑ u : V, ∑ v : V, (if T u v then (1 : ℝ) else 0) * (w u * w v)) =
          ∑ u : V, ∑ v : V, (if T v u then (1 : ℝ) else 0) * (w u * w v) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      rw [h1, two_mul]; conv_lhs => arg 2; rw [h2]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    have hcomb : 2 * (∑ u : V, ∑ v ∈ exactSecondN T u, w u * w v) -
        2 * (∑ u : V, ∑ v ∈ outN T u, w u * w v) =
        ∑ u : V, ∑ v : V,
          (if comp u < comp v then (-1 : ℝ) else if comp v < comp u then (-1 : ℝ) else 0) *
            (w u * w v) := by
      rw [hN2_sym, hA_sym, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← sub_mul, ← hpair u v]; ring
    rw [hcomb]
    have hfib : (∑ u : V, ∑ v : V,
        (if comp u < comp v then (-1 : ℝ) else if comp v < comp u then (-1 : ℝ) else 0) *
          (w u * w v)) =
        ∑ a : Fin m, ∑ b : Fin m,
          (if a < b then (-1 : ℝ) else if b < a then (-1 : ℝ) else 0) * (W a * W b) := by
      have houter : ∀ f : V → ℝ, (∑ u : V, f u) = ∑ a : Fin m, ∑ u ∈ C a, f u := fun f =>
        (Finset.sum_fiberwise_of_maps_to (g := comp) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _) f).symm
      rw [houter]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [houter (f := fun v => _)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hinner : ∀ u ∈ C a, ∀ v ∈ C b,
          (if comp u < comp v then (-1 : ℝ) else if comp v < comp u then (-1 : ℝ) else 0) *
            (w u * w v) =
          (if a < b then (-1 : ℝ) else if b < a then (-1 : ℝ) else 0) * (w u * w v) := by
        intro u hu v hv
        rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
      calc (∑ u ∈ C a, ∑ v ∈ C b,
              (if comp u < comp v then (-1 : ℝ) else if comp v < comp u then (-1 : ℝ) else 0) *
                (w u * w v))
          = ∑ u ∈ C a, ∑ v ∈ C b,
              (if a < b then (-1 : ℝ) else if b < a then (-1 : ℝ) else 0) * (w u * w v) :=
            Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hinner u hu v hv
        _ = (if a < b then (-1 : ℝ) else if b < a then (-1 : ℝ) else 0) * (W a * W b) := by
            dsimp [W]
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
    rw [hfib]
    have hsym : (∑ a : Fin m, ∑ b : Fin m, if a < b then W a * W b else 0) =
        ∑ a : Fin m, ∑ b : Fin m, if b < a then W a * W b else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    have h2W : -(2 * ∑ a : Fin m, ∑ b : Fin m, if a < b then W a * W b else 0) =
        -(∑ a : Fin m, ∑ b : Fin m, if a < b then W a * W b else 0) -
         (∑ a : Fin m, ∑ b : Fin m, if b < a then W a * W b else 0) := by linarith
    rw [h2W, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp
    · simp [h, not_lt.mpr h.le]
  -- Step 2: per-component Cauchy–Schwarz lower bound `T_a² ≤ ∑_{v ∈ C a} s(v)²`.
  let s : V → ℝ := fun v => (∑ y ∈ outN T v, w y) - (∑ x ∈ inN T v, w x)
  let Tscore : Fin m → ℝ := fun a =>
    (∑ b : Fin m, if a < b then W b else 0) - (∑ b : Fin m, if b < a then W b else 0)
  have hcomp_sq : ∀ a : Fin m, (Tscore a) ^ 2 ≤ ∑ v ∈ C a, (s v) ^ 2 := by
    intro a
    have hs_decomp : ∀ v ∈ C a,
        s v = Tscore a +
          ((∑ y ∈ C a, if T v y then w y else 0) - (∑ x ∈ C a, if T x v then w x else 0)) := by
      intro v hv
      have hva : comp v = a := (Finset.mem_filter.mp hv).2
      have hfibV : ∀ f : V → ℝ, (∑ y : V, f y) = ∑ b : Fin m, ∑ y ∈ C b, f y := fun f =>
        (Finset.sum_fiberwise_of_maps_to (g := comp) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _) f).symm
      have hout : (∑ y ∈ outN T v, w y) =
          (∑ b : Fin m, if a < b then W b else 0) + (∑ y ∈ C a, if T v y then w y else 0) := by
        simp only [outN, Finset.sum_filter]
        rw [hfibV]
        have hpart : ∀ b : Fin m, (∑ y ∈ C b, if T v y then w y else 0) =
            (if a < b then W b else 0) +
              (if b = a then ∑ y ∈ C a, if T v y then w y else 0 else 0) := by
          intro b
          rcases lt_trichotomy a b with hab | rfl | hba
          · have hne : b ≠ a := hab.ne'
            simp only [hab, hne, ↓reduceIte, add_zero]
            refine Finset.sum_congr rfl fun y hy => ?_
            have hyv : T v y := hord v y (by rw [hva, (Finset.mem_filter.mp hy).2]; exact hab)
            simp [hyv]
          · simp
          · have hnot : ¬ a < b := not_lt.mpr hba.le
            have hne : b ≠ a := hba.ne
            simp only [hnot, hne, ↓reduceIte, add_zero]
            apply Finset.sum_eq_zero
            intro y hy
            have hyT : ¬ T v y := fun h =>
              hori.asymmetric h (hord y v (by rw [hva, (Finset.mem_filter.mp hy).2]; exact hba))
            simp [hyT]
        rw [Finset.sum_congr rfl (fun b _ => hpart b), Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have hin : (∑ x ∈ inN T v, w x) =
          (∑ b : Fin m, if b < a then W b else 0) + (∑ x ∈ C a, if T x v then w x else 0) := by
        simp only [inN, Finset.sum_filter]
        rw [hfibV]
        have hpart : ∀ b : Fin m, (∑ x ∈ C b, if T x v then w x else 0) =
            (if b < a then W b else 0) +
              (if b = a then ∑ x ∈ C a, if T x v then w x else 0 else 0) := by
          intro b
          rcases lt_trichotomy b a with hba | rfl | hab
          · have hne : b ≠ a := hba.ne
            simp only [hba, hne, ↓reduceIte, add_zero]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxv : T x v := hord x v (by rw [hva, (Finset.mem_filter.mp hx).2]; exact hba)
            simp [hxv]
          · simp
          · have hnot : ¬ b < a := not_lt.mpr hab.le
            have hne : b ≠ a := hab.ne'
            simp only [hnot, hne, ↓reduceIte, add_zero]
            apply Finset.sum_eq_zero
            intro x hx
            have hxT : ¬ T x v := fun h =>
              hori.asymmetric h (hord v x (by rw [hva, (Finset.mem_filter.mp hx).2]; exact hab))
            simp [hxT]
        rw [Finset.sum_congr rfl (fun b _ => hpart b), Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      dsimp [s, Tscore]
      linarith
    rcases eq_or_lt_of_le (hW_nonneg a) with hW0 | hWpos
    · obtain ⟨v0, hv0⟩ := hsurj a
      have hv0C : v0 ∈ C a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩
      have hw0 : ∀ y ∈ C a, w y = 0 := fun y hy =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hw z)).mp hW0.symm y hy
      have hsv0 : s v0 = Tscore a := by
        rw [hs_decomp v0 hv0C]
        have hz1 : (∑ y ∈ C a, if T v0 y then w y else 0) = 0 :=
          Finset.sum_eq_zero fun y hy => by simp [hw0 y hy]
        have hz2 : (∑ x ∈ C a, if T x v0 then w x else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [hw0 x hx]
        rw [hz1, hz2]; ring
      rw [← hsv0]
      exact Finset.single_le_sum (fun v _ => sq_nonneg (s v)) hv0C
    · have hskew : (∑ v ∈ C a, w v *
          ((∑ y ∈ C a, if T v y then w y else 0) - (∑ x ∈ C a, if T x v then w x else 0))) = 0 := by
        have h1 : (∑ v ∈ C a, ∑ y ∈ C a, if T v y then w v * w y else 0) =
            ∑ v ∈ C a, ∑ x ∈ C a, if T x v then w v * w x else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => by
            split_ifs <;> ring
        have h2 : (∑ v ∈ C a, w v * ((∑ y ∈ C a, if T v y then w y else 0) -
            (∑ x ∈ C a, if T x v then w x else 0))) =
            (∑ v ∈ C a, ∑ y ∈ C a, if T v y then w v * w y else 0) -
            (∑ v ∈ C a, ∑ x ∈ C a, if T x v then w v * w x else 0) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_zero]
        rw [h2, h1, sub_self]
      have hws : (∑ v ∈ C a, w v * s v) = W a * Tscore a := by
        calc (∑ v ∈ C a, w v * s v)
            = ∑ v ∈ C a, (w v * Tscore a + w v *
                ((∑ y ∈ C a, if T v y then w y else 0) -
                 (∑ x ∈ C a, if T x v then w x else 0))) := by
              refine Finset.sum_congr rfl fun v hv => by rw [hs_decomp v hv, mul_add]
          _ = (∑ v ∈ C a, w v * Tscore a) + 0 := by rw [Finset.sum_add_distrib, hskew]
          _ = W a * Tscore a := by rw [add_zero, ← Finset.sum_mul]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (C a) w s
      rw [hws] at hcs
      have hsq_le : (∑ v ∈ C a, (w v) ^ 2) ≤ (W a) ^ 2 := by
        dsimp [W]
        rw [sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun v hv => ?_
        rw [sq, Finset.mul_sum]
        exact Finset.single_le_sum (fun y _ => mul_nonneg (hw v) (hw y)) hv
      have hmul_le : (W a) ^ 2 * (Tscore a) ^ 2 ≤ (W a) ^ 2 * ∑ v ∈ C a, (s v) ^ 2 := by
        calc (W a) ^ 2 * (Tscore a) ^ 2
            = (W a * Tscore a) ^ 2 := by ring
          _ ≤ (∑ v ∈ C a, (w v) ^ 2) * (∑ v ∈ C a, (s v) ^ 2) := hcs
          _ ≤ (W a) ^ 2 * (∑ v ∈ C a, (s v) ^ 2) :=
              mul_le_mul_of_nonneg_right hsq_le (Finset.sum_nonneg fun v _ => sq_nonneg _)
      exact le_of_mul_le_mul_left hmul_le (sq_pos_of_pos hWpos)
  -- Step 3: combine with `Mquad_transitive_tournament`.
  have hsum_sq : (∑ a : Fin m, (Tscore a) ^ 2) ≤ ∑ v : V, (s v) ^ 2 := by
    calc (∑ a : Fin m, (Tscore a) ^ 2)
        ≤ ∑ a : Fin m, ∑ v ∈ C a, (s v) ^ 2 := Finset.sum_le_sum fun a _ => hcomp_sq a
      _ = ∑ v : V, (s v) ^ 2 :=
          Finset.sum_fiberwise_of_maps_to (g := comp) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _) (fun v => (s v) ^ 2)
  have htrans := Mquad_transitive_tournament m W
  have htrans_nonneg : 0 ≤ (∑ a : Fin m, (Tscore a) ^ 2) -
      2 * (∑ a : Fin m, ∑ b : Fin m, if a < b then W a * W b else 0) := by
    rw [htrans]
    exact Finset.sum_nonneg fun r _ => sq_nonneg _
  unfold mquad
  change 0 ≤ (2 * (∑ u : V, ∑ v ∈ exactSecondN T u, w u * w v) -
      2 * (∑ u : V, ∑ v ∈ outN T u, w u * w v)) + ∑ v : V, (s v) ^ 2
  rw [hlin_part]
  linarith

/-- **Exact Hereditarity / Support Monotonicity of Master Conjecture Q (`mquad`):**
    If `w ≥ 0` vanishes outside `S`, then `mquad` on the induced digraph `D[S]` is `≤ mquad D w`.
    Hence any minimum-order counterexample to `mquad ≥ 0` has strictly positive weights everywhere. -/
theorem Mquad_support_monotone {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D]
    (S : Finset V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hsupp : ∀ v, v ∉ S → w v = 0) :
    mquad (fun u v : {x // x ∈ S} => D u.1 v.1) (fun u => w u.1) ≤ mquad D w := by
  classical
  let Ds : {x // x ∈ S} → {x // x ∈ S} → Prop := fun u v => D u.1 v.1
  let ws : {x // x ∈ S} → ℝ := fun u => w u.1
  have hsum_sub : ∀ f : V → ℝ, (∀ v, v ∉ S → f v = 0) →
      (∑ u : {x // x ∈ S}, f u.1) = ∑ v : V, f v := by
    intro f hf
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := S) (f := f)]
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro v _ hvS
    exact hf v hvS
  have hA_eq : (∑ u : {x // x ∈ S}, ∑ v ∈ outN Ds u, ws u * ws v) =
      ∑ u : V, ∑ v ∈ outN D u, w u * w v := by
    simp only [outN, Finset.sum_filter, Ds, ws]
    calc (∑ u : {x // x ∈ S}, ∑ v : {x // x ∈ S}, if D u.1 v.1 then w u.1 * w v.1 else 0)
        = ∑ u : {x // x ∈ S}, ∑ v : V, if D u.1 v then w u.1 * w v else 0 :=
          Finset.sum_congr rfl fun u _ =>
            hsum_sub (fun v => if D u.1 v then w u.1 * w v else 0) (fun v hv => by simp [hsupp v hv])
      _ = ∑ u : V, ∑ v : V, if D u v then w u * w v else 0 :=
          hsum_sub (fun u => ∑ v : V, if D u v then w u * w v else 0) (fun u hu =>
            Finset.sum_eq_zero fun v _ => by simp [hsupp u hu])
  have hN2_le : (∑ u : {x // x ∈ S}, ∑ z ∈ exactSecondN Ds u, ws u * ws z) ≤
      ∑ u : V, ∑ z ∈ exactSecondN D u, w u * w z := by
    have h1 : ∀ u : {x // x ∈ S},
        (∑ z ∈ exactSecondN Ds u, ws u * ws z) ≤ ∑ z ∈ exactSecondN D u.1, w u.1 * w z := by
      intro u
      have hfilt1 : (∑ z ∈ exactSecondN Ds u, ws u * ws z) =
          ∑ z : {x // x ∈ S}, if z ∈ exactSecondN Ds u then w u.1 * w z.1 else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl); ext z; simp
      have hfilt2 : (∑ z ∈ exactSecondN D u.1, w u.1 * w z) =
          ∑ z : V, if z ∈ exactSecondN D u.1 then w u.1 * w z else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl); ext z; simp
      rw [hfilt1, hfilt2, ← hsum_sub (fun z => if z ∈ exactSecondN D u.1 then w u.1 * w z else 0)
          (fun z hz => by simp [hsupp z hz])]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hzs : z ∈ exactSecondN Ds u
      · obtain ⟨hne, hnot, m, hum, hmz⟩ := mem_exactSecondN.mp hzs
        have hzd : z.1 ∈ exactSecondN D u.1 :=
          mem_exactSecondN.mpr ⟨fun h => hne (Subtype.ext h), hnot, m.1, hum, hmz⟩
        simp [hzs, hzd]
      · simp only [hzs, ↓reduceIte]
        split_ifs
        · exact mul_nonneg (hw u.1) (hw z.1)
        · exact le_rfl
    calc (∑ u : {x // x ∈ S}, ∑ z ∈ exactSecondN Ds u, ws u * ws z)
        ≤ ∑ u : {x // x ∈ S}, ∑ z ∈ exactSecondN D u.1, w u.1 * w z :=
          Finset.sum_le_sum fun u _ => h1 u
      _ = ∑ u : V, ∑ z ∈ exactSecondN D u, w u * w z :=
          hsum_sub (fun u => ∑ z ∈ exactSecondN D u, w u * w z) (fun u hu =>
            Finset.sum_eq_zero fun z _ => by simp [hsupp u hu])
  have hsq_le : (∑ v : {x // x ∈ S}, ((∑ y ∈ outN Ds v, ws y) - (∑ x ∈ inN Ds v, ws x)) ^ 2) ≤
      ∑ v : V, ((∑ y ∈ outN D v, w y) - (∑ x ∈ inN D v, w x)) ^ 2 := by
    have hdeg_eq : ∀ v : {x // x ∈ S},
        ((∑ y ∈ outN Ds v, ws y) - (∑ x ∈ inN Ds v, ws x)) ^ 2 =
          ((∑ y ∈ outN D v.1, w y) - (∑ x ∈ inN D v.1, w x)) ^ 2 := by
      intro v
      have hout : (∑ y ∈ outN Ds v, ws y) = ∑ y ∈ outN D v.1, w y := by
        simp only [outN, Finset.sum_filter, Ds, ws]
        exact hsum_sub (fun y => if D v.1 y then w y else 0) (fun y hy => by simp [hsupp y hy])
      have hin : (∑ x ∈ inN Ds v, ws x) = ∑ x ∈ inN D v.1, w x := by
        simp only [inN, Finset.sum_filter, Ds, ws]
        exact hsum_sub (fun x => if D x v.1 then w x else 0) (fun x hx => by simp [hsupp x hx])
      rw [hout, hin]
    simp_rw [hdeg_eq]
    rw [Finset.univ_eq_attach,
        Finset.sum_attach (s := S) (f := fun v => ((∑ y ∈ outN D v, w y) - (∑ x ∈ inN D v, w x)) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)
  unfold mquad
  change 2 * (∑ u : {x // x ∈ S}, ∑ v ∈ exactSecondN Ds u, ws u * ws v) -
      2 * (∑ u : {x // x ∈ S}, ∑ v ∈ outN Ds u, ws u * ws v) +
      (∑ v : {x // x ∈ S}, ((∑ y ∈ outN Ds v, ws y) - (∑ x ∈ inN Ds v, ws x)) ^ 2) ≤ _
  linarith

/-- **Exact Literal `CH(3)` Bridge from Scale-Invariant Ratio-Tilt Sullivan-2 (`sup_β`):**
    If any nonnegative weighting `p ≥ 0` (not identically zero — e.g. `p v = (d⁻(v)/d⁺(v))^β`)
    gives nonnegative average of `|B₂⁻(v)| - 2|N⁺(v)|` on a least literal `CH(3)` counterexample,
    then `False`. -/
theorem LeastLiteralCHCounterexample.false_of_weighted_sullivan2_q3 {r n : ℕ}
    (O : LeastLiteralCHCounterexample 3 r n)
    (p : Fin n → ℝ) (hp : ∀ v, 0 ≤ p v) (hp_pos : 0 < ∑ v : Fin n, p v)
    (havg : 0 ≤ ∑ v : Fin n, p v *
      (((outBall (revAdj O.adj) 2 v).card : ℝ) - 2 * ((outN O.adj v).card : ℝ))) :
    False := by
  refine O.false_of_sullivan2_q3 ?_
  by_contra hall
  push Not at hall
  have hlt_all : ∀ v : Fin n,
      (((outBall (revAdj O.adj) 2 v).card : ℝ) - 2 * ((outN O.adj v).card : ℝ)) < 0 := by
    intro v
    have hc : ((outBall (revAdj O.adj) 2 v).card : ℝ) < ((2 * (outN O.adj v).card : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (hall v)
    push_cast at hc
    linarith
  obtain ⟨v0, _, hv0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hp_pos)
  have hlt_sum : (∑ v : Fin n, p v *
      (((outBall (revAdj O.adj) 2 v).card : ℝ) - 2 * ((outN O.adj v).card : ℝ))) < 0 := by
    refine (Finset.sum_lt_sum (s := Finset.univ)
      (f := fun v => p v *
        (((outBall (revAdj O.adj) 2 v).card : ℝ) - 2 * ((outN O.adj v).card : ℝ)))
      (g := fun _ => (0 : ℝ))
      (fun v _ => mul_nonpos_of_nonneg_of_nonpos (hp v) (hlt_all v).le)
      ⟨v0, Finset.mem_univ v0, mul_neg_of_pos_of_neg
        (lt_of_le_of_ne (hp v0) (Ne.symm hv0)) (hlt_all v0)⟩).trans_eq (by simp)
  linarith

/-- **Exact Literal `CH(3)` Bridge from Scale-Invariant Ratio-Tilt `M3_sym` (`sup_β`):** -/
theorem LeastLiteralCHCounterexample.false_of_weighted_sym3_q3 {r n : ℕ}
    (O : LeastLiteralCHCounterexample 3 r n)
    (p : Fin n → ℝ) (hp : ∀ v, 0 ≤ p v) (hp_pos : 0 < ∑ v : Fin n, p v)
    (havg : 0 ≤ ∑ v : Fin n, p v *
      (((outBall O.adj 2 v).card : ℝ) + ((outBall (revAdj O.adj) 2 v).card : ℝ) +
       ((outN O.adj v).card : ℝ) + ((inN O.adj v).card : ℝ) - 6 * ((outN O.adj v).card : ℝ))) :
    False := by
  refine O.false_of_sym3_q3 ?_
  by_contra hall
  push Not at hall
  have hlt_all : ∀ v : Fin n,
      (((outBall O.adj 2 v).card : ℝ) + ((outBall (revAdj O.adj) 2 v).card : ℝ) +
       ((outN O.adj v).card : ℝ) + ((inN O.adj v).card : ℝ) - 6 * ((outN O.adj v).card : ℝ)) < 0 := by
    intro v
    have hc : (((outBall O.adj 2 v).card + (outBall (revAdj O.adj) 2 v).card +
        (outN O.adj v).card + (inN O.adj v).card : ℕ) : ℝ) < ((6 * (outN O.adj v).card : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (hall v)
    push_cast at hc
    linarith
  obtain ⟨v0, _, hv0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hp_pos)
  have hlt_sum : (∑ v : Fin n, p v *
      (((outBall O.adj 2 v).card : ℝ) + ((outBall (revAdj O.adj) 2 v).card : ℝ) +
       ((outN O.adj v).card : ℝ) + ((inN O.adj v).card : ℝ) - 6 * ((outN O.adj v).card : ℝ))) < 0 := by
    refine (Finset.sum_lt_sum (s := Finset.univ)
      (f := fun v => p v *
        (((outBall O.adj 2 v).card : ℝ) + ((outBall (revAdj O.adj) 2 v).card : ℝ) +
         ((outN O.adj v).card : ℝ) + ((inN O.adj v).card : ℝ) - 6 * ((outN O.adj v).card : ℝ)))
      (g := fun _ => (0 : ℝ))
      (fun v _ => mul_nonpos_of_nonneg_of_nonpos (hp v) (hlt_all v).le)
      ⟨v0, Finset.mem_univ v0, mul_neg_of_pos_of_neg
        (lt_of_le_of_ne (hp v0) (Ne.symm hv0)) (hlt_all v0)⟩).trans_eq (by simp)
  linarith

/-- **Exact Literal `CH(4)` Bridge from Scale-Invariant Ratio-Tilt `M4_sym` (`sup_β`):** -/
theorem LeastLiteralCHCounterexample.false_of_weighted_sym4_q4 {r n : ℕ}
    (O : LeastLiteralCHCounterexample 4 r n)
    (p : Fin n → ℝ) (hp : ∀ v, 0 ≤ p v) (hp_pos : 0 < ∑ v : Fin n, p v)
    (havg : 0 ≤ ∑ v : Fin n, p v *
      (((outBall O.adj 2 v).card : ℝ) + ((outBall (revAdj O.adj) 2 v).card : ℝ) -
       4 * ((outN O.adj v).card : ℝ))) :
    False := by
  refine O.false_of_sym4_q4 ?_
  by_contra hall
  push Not at hall
  have hlt_all : ∀ v : Fin n,
      (((outBall O.adj 2 v).card : ℝ) + ((outBall (revAdj O.adj) 2 v).card : ℝ) -
       4 * ((outN O.adj v).card : ℝ)) < 0 := by
    intro v
    have hc : (((outBall O.adj 2 v).card + (outBall (revAdj O.adj) 2 v).card : ℕ) : ℝ) <
        ((4 * (outN O.adj v).card : ℕ) : ℝ) := Nat.cast_lt.mpr (hall v)
    push_cast at hc
    linarith
  obtain ⟨v0, _, hv0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hp_pos)
  have hlt_sum : (∑ v : Fin n, p v *
      (((outBall O.adj 2 v).card : ℝ) + ((outBall (revAdj O.adj) 2 v).card : ℝ) -
       4 * ((outN O.adj v).card : ℝ))) < 0 := by
    refine (Finset.sum_lt_sum (s := Finset.univ)
      (f := fun v => p v *
        (((outBall O.adj 2 v).card : ℝ) + ((outBall (revAdj O.adj) 2 v).card : ℝ) -
         4 * ((outN O.adj v).card : ℝ)))
      (g := fun _ => (0 : ℝ))
      (fun v _ => mul_nonpos_of_nonneg_of_nonpos (hp v) (hlt_all v).le)
      ⟨v0, Finset.mem_univ v0, mul_neg_of_pos_of_neg
        (lt_of_le_of_ne (hp v0) (Ne.symm hv0)) (hlt_all v0)⟩).trans_eq (by simp)
  linarith


/-- **Sullivan-2 Without `3`-Freeness for Out-Regular Oriented Graphs Without Transitive Triangles:**
    Requires ONLY `IsQFree D 2` (oriented) + no transitive triangles + `r`-out-regular (`r ≥ 1`),
    holding even on dense blowups of directed 3-cycles where Mantel's theorem fails. -/
theorem sullivan2_outRegular_no_transitive_triangle {V : Type*} [Fintype V] [Nonempty V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z)
    {r : ℕ} (hr : 0 < r) (hreg : ∀ u : V, (outN D u).card = r) :
    ∃ v : V, 2 * r ≤ (outBall (revAdj D) 2 v).card := by
  classical
  have hineq := sullivan2_beta1_outRegular_no_transitive_triangle D hf ht hreg
  have hnonneg : 0 ≤ ∑ v : V, (((inN D v).card : ℝ) - (r : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun v _ => sq_nonneg _
  have hsum_ge : (0 : ℝ) ≤ ∑ v : V, ((inN D v).card : ℝ) *
      (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ)) :=
    hnonneg.trans hineq
  have hex_v : ∃ v : V, 2 * r ≤ (exactSecondN (revAdj D) v).card + (inN D v).card := by
    by_contra hall
    push Not at hall
    have hlt_all : ∀ v : V,
        (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ)) < 0 := by
      intro v
      have hcast : (((exactSecondN (revAdj D) v).card + (inN D v).card : ℕ) : ℝ) <
          ((2 * r : ℕ) : ℝ) := Nat.cast_lt.mpr (hall v)
      push_cast at hcast; linarith
    have hsum_pos : (0 : ℕ) < ∑ v : V, (inN D v).card := by
      rw [sum_inN_card_eq_sum_outN_card]
      simp_rw [hreg]
      simp [Nat.mul_pos Fintype.card_pos hr]
    obtain ⟨v0, _, hv0_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
    have hsum_lt : (∑ v : V, ((inN D v).card : ℝ) *
        (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ))) < 0 := by
      refine (Finset.sum_lt_sum (s := Finset.univ)
          (f := fun v => ((inN D v).card : ℝ) *
            (((exactSecondN (revAdj D) v).card : ℝ) + ((inN D v).card : ℝ) - 2 * (r : ℝ)))
          (g := fun _ => (0 : ℝ))
          (fun v _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hlt_all v).le)
          ⟨v0, Finset.mem_univ v0, mul_neg_of_pos_of_neg
            (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv0_pos)) (hlt_all v0)⟩).trans_eq (by simp)
    linarith
  obtain ⟨v, hv⟩ := hex_v
  have hin_eq : (outN (revAdj D) v).card = (inN D v).card := by congr 1
  have hb2 := outN_card_add_exactSecondN_le_outBall2 (revAdj D) v
  rw [hin_eq] at hb2
  exact ⟨v, by omega⟩

/-- **Unconditional `BCW(3)` and Min-In/Out-Degree `CH(3)` Directly from SNC (No Minimality):**
    Every `3`-free digraph on `n` vertices with `δ⁺ ≥ r` and `δ⁻ ≥ r` (in particular every
    `r`-diregular or Eulerian `3`-free digraph) satisfies `3 * r < n`. -/
theorem ch3_of_minOut_minIn_snc {r n : ℕ} (hn : 0 < n)
    (D : Fin n → Fin n → Prop) [DecidableRel D] (hfree : IsQFree D 3)
    (hdeg : ∀ v : Fin n, r ≤ (outN D v).card ∧ r ≤ (inN D v).card) :
    3 * r < n := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hori : OAI.SeymourSecondNeighborhood.IsOriented D :=
    ⟨fun v => isQFree_irrefl (by omega) hfree v, fun huv => isQFree_asym (by omega) hfree huv⟩
  obtain ⟨v, hv⟩ := weighted_secondNeighborhood_nat D hori (fun _ => 1) (fun _ => Nat.zero_lt_one)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hv
  have h1_eq : (OAI.SeymourSecondNeighborhood.firstNeighbors D v).card = (outN D v).card := by
    congr 1; ext u; simp [OAI.SeymourSecondNeighborhood.mem_firstNeighbors, mem_outN]
  have h2_sub : OAI.SeymourSecondNeighborhood.firstNeighbors D v ∪
      OAI.SeymourSecondNeighborhood.secondNeighbors D v ⊆ outBall D 2 v := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, 1, le_rfl, by decide,
        ⟨u, OAI.SeymourSecondNeighborhood.mem_firstNeighbors.mp h1, rfl⟩⟩
    · obtain ⟨_, _, z, hvz, hzu⟩ := OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, 2, by decide, le_rfl, ⟨z, hvz, u, hzu, rfl⟩⟩
  have hdisj12 := OAI.SeymourSecondNeighborhood.first_second_disjoint D v
  have hball2_ge : 2 * r ≤ (outBall D 2 v).card := by
    have hcard := Finset.card_le_card h2_sub
    rw [Finset.card_union_of_disjoint hdisj12, h1_eq] at hcard
    have := (hdeg v).1
    omega
  have hdisj : Disjoint (outBall D 2 v) (inN D v) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨_, k, hk1, hk2, hw⟩ := Finset.mem_filter.mp hu1
    exact hfree (k + 1) (by omega) (by omega) v (hasWalk_append (j := k) (k := 1) hw ⟨v, mem_inN.mp hu2, rfl⟩)
  have hsub : outBall D 2 v ∪ inN D v ⊆ Finset.univ.erase v := by
    intro u hu
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
    rintro rfl
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact not_mem_outBall_self (by decide : 2 ≤ 3) hfree u h1
    · exact isQFree_irrefl (by decide : 1 ≤ 3) hfree u (mem_inN.mp h2)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin] at hc
  have := (hdeg v).2
  omega


/-! ### Part 22: Weighted Seymour deletion and two distinct low-indegree vertices -/

namespace SeymourDeletion

open OAI.SeymourSecondNeighborhood

variable {V : Type*} [DecidableEq V]

/-- The centered weighted Seymour degree row. -/
def score (D : V → V → Prop) [DecidableRel D] (i j : V) : ℝ :=
  (if i = j then 1 else 0) + 2 * (if D i j then 1 else 0) +
    (if D j i then 1 else 0) - 1

private lemma score_rev (D : V → V → Prop) [DecidableRel D] (i j : V) :
    score (revAdj D) i j = score D j i := by
  by_cases h : i = j <;> by_cases a : D j i <;> by_cases b : D i j <;>
    simp [score, revAdj, h, eq_comm, a, b]

private lemma score_le_one (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    (i j : V) : score D i j ≤ 1 := by
  by_cases h : i = j
  · subst j
    simp [score, isQFree_irrefl (by decide : 1 ≤ 3) hf i]
  · by_cases a : D i j
    · norm_num [score, h, a, isQFree_asym (by decide : 2 ≤ 3) hf a]
    · by_cases b : D j i <;> simp [score, h, a, b]

variable [Fintype V]

private lemma score_row_sum (D : V → V → Prop) [DecidableRel D] (v : V) :
    (∑ j, score D v j) =
      1 + 2 * ((outN D v).card : ℝ) + ((inN D v).card : ℝ) - Fintype.card V := by
  classical
  simp only [score, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [Finset.sum_boole, outN, inN]

/-- Three-freeness makes the exact second out-neighborhood a subset of the nonneighbors. -/
private lemma score_le_second_gap (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    (i j : V) :
    score D i j ≤ (if j ∈ firstNeighbors D i then (1 : ℝ) else 0) -
      (if j ∈ secondNeighbors D i then 1 else 0) := by
  classical
  by_cases hs : j ∈ secondNeighbors D i
  · obtain ⟨hne, hno, k, hik, hkj⟩ := mem_secondNeighbors.mp hs
    have hback : ¬D j i := isQFree_no_tri le_rfl hf hik hkj
    simp [score, hs, mem_firstNeighbors, hne.symm, hno, hback]
  · by_cases hfwd : D i j
    · simpa [hs, mem_firstNeighbors, hfwd] using score_le_one D hf i j
    · by_cases he : i = j
      · subst j
        simp [score, hs, mem_firstNeighbors, hfwd]
      · by_cases hb : D j i <;> simp [score, he, hs, mem_firstNeighbors, hfwd, hb]

private lemma score_row_le_gap (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    (w : V → ℝ) (hw : ∀ j, 0 ≤ w j) (i : V) :
    (∑ j, score D i j * w j) ≤
      (∑ j ∈ firstNeighbors D i, w j) - ∑ j ∈ secondNeighbors D i, w j := by
  classical
  have h := Finset.sum_le_sum (s := (univ : Finset V)) (fun j _ =>
    mul_le_mul_of_nonneg_right (score_le_second_gap D hf i j) (hw j))
  simpa only [sub_mul, Finset.sum_sub_distrib, BR.TwoSeymour.sum_indicator_mul] using h

private lemma weighted_witness [Nonempty V] (D : V → V → Prop) [DecidableRel D]
    (hf : IsQFree D 3) (w : V → ℝ) (hw : ∀ j, 0 < w j) :
    ∃ v, (∑ j, score D v j * w j) ≤ 0 := by
  have orient : IsOriented D := ⟨isQFree_irrefl (by decide : 1 ≤ 3) hf,
    isQFree_asym (by decide : 2 ≤ 3) hf⟩
  obtain ⟨v, hv⟩ := BR.TwoSeymour.weighted_good_real D orient w hw
  exact ⟨v, (score_row_le_gap D hf w (fun j => (hw j).le) v).trans (sub_nonpos.mpr hv)⟩

/-- Both vertices satisfy the forward degree bound when the graph is sinkless. -/
theorem two_forward_degree_witnesses [Nonempty V] (D : V → V → Prop) [DecidableRel D]
    (hf : IsQFree D 3) (hs : ∀ v, ∃ j, D v j) :
    ∃ a b : V, a ≠ b ∧
      1 + 2 * (outN D a).card + (inN D a).card ≤ Fintype.card V ∧
      1 + 2 * (outN D b).card + (inN D b).card ≤ Fintype.card V := by
  classical
  have orient : IsOriented D := ⟨isQFree_irrefl (by decide : 1 ≤ 3) hf,
    isQFree_asym (by decide : 2 ≤ 3) hf⟩
  obtain ⟨a, b, hab, ha, hb⟩ := BR.TwoSeymour.exists_two_goodVertices D orient hs
  have good (v : V) (hv : GoodVertex D v) :
      1 + 2 * (outN D v).card + (inN D v).card ≤ Fintype.card V := by
    have h := score_row_le_gap D hf (fun _ => 1) (fun _ => zero_le_one) v
    simp only [mul_one, sum_const, nsmul_eq_mul, mul_one, score_row_sum] at h
    have hg : ((firstNeighbors D v).card : ℝ) ≤ (secondNeighbors D v).card := by
      exact_mod_cast (show (firstNeighbors D v).card ≤ _ from hv)
    have hh : (1 : ℝ) + 2 * (outN D v).card + (inN D v).card ≤ Fintype.card V := by linarith
    exact_mod_cast hh
  exact ⟨a, b, hab, good a ha, good b hb⟩

/-- At most one low indegree suffices for literal CH(3), for every positive degree. -/
theorem order_of_at_most_one_low_indegree [Nonempty V] (D : V → V → Prop) [DecidableRel D]
    (hf : IsQFree D 3) {r : ℕ} (hr : 0 < r) (ho : ∀ v, r ≤ (outN D v).card)
    (u : V) (hi : ∀ v ≠ u, r ≤ (inN D v).card) : 3 * r + 1 ≤ Fintype.card V := by
  have hs (v : V) : ∃ j, D v j := by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (hr.trans_le (ho v))
    exact ⟨j, mem_outN.mp hj⟩
  obtain ⟨a, b, hab, ha, hb⟩ := two_forward_degree_witnesses D hf hs
  by_cases h : a = u
  · subst a
    have := hi b hab.symm
    have := ho b
    omega
  · have := hi a h
    have := ho a
    omega

omit [Fintype V] in
private lemma score_subtype (D : V → V → Prop) [DecidableRel D] {P : V → Prop}
    [DecidablePred P] (i j : Subtype P) :
    score (fun a b : Subtype P => D a.1 b.1) i j = score D i.1 j.1 := by
  simp only [score, Subtype.ext_iff]

/-- The reverse weighted Seymour theorem gives a probability with nonpositive forward
loads on every nonempty 3-free graph. Restriction to the positive support allows
zero coordinates in the prices used by finite minimax. -/
private lemma reverse_dual [Nonempty V] (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3) :
    ∃ z : V → ℝ, (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1 ∧ ∀ i, ∑ j, score D i j * z j ≤ 0 := by
  classical
  let M := fun i j => -score D j i
  have hno : ¬ ∃ w ∈ BR.FiniteDual.simplex, ∀ i, BR.FiniteDual.row M w i < 0 := by
    rintro ⟨w, hw, hbad⟩
    let T := univ.filter (fun j => 0 < w j)
    have hT : T.Nonempty := by
      by_contra he
      have hz (j : V) : w j = 0 := le_antisymm
        (le_of_not_gt (fun hj => he ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩)) (hw.1 j)
      simpa [hz] using hw.2
    let : Nonempty T := ⟨⟨hT.choose, hT.choose_spec⟩⟩
    let E := fun i j : T => D i.1 j.1
    obtain ⟨i, hi⟩ := weighted_witness (revAdj E)
      (isQFree_revAdj (isQFree_subtype hf (fun j => j ∈ T)))
      (fun j : T => w j.1) (fun j => (mem_filter.mp j.2).2)
    have he (j : T) : score (revAdj E) i j = score D j.1 i.1 :=
      (score_rev E i j).trans (score_subtype D j i)
    have hfull : (∑ j, score D j i.1 * w j) = ∑ j : T, score D j.1 i.1 * w j.1 := by
      rw [Finset.sum_coe_sort T (fun j => score D j i.1 * w j)]
      apply (Finset.sum_subset (subset_univ T) _).symm
      intro j _ hj
      have hz : w j = 0 := le_antisymm (le_of_not_gt (fun h => hj (mem_filter.mpr
        ⟨mem_univ j, h⟩))) (hw.1 j)
      simp [hz]
    simp_rw [he] at hi
    have hb := hbad i.1
    simp only [BR.FiniteDual.row, M, neg_mul, Finset.sum_neg_distrib] at hb
    linarith
  obtain ⟨z, hz, hdual⟩ := BR.FiniteDual.fair_of_no_bad M hno
  refine ⟨z, hz.1, hz.2, fun i => ?_⟩
  simpa only [BR.FiniteDual.col, M, mul_neg, Finset.sum_neg_distrib, neg_nonneg,
    mul_comm] using hdual i

/-- If every retained column margin covers the reverse price of the deleted set,
one probability on the retained vertices has centered load one on the deleted set
and zero on every retained vertex. -/
theorem subset_deletion_direction (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    (H : Finset V) (hH : H.Nonempty) (b : V → ℝ) (hb : ∀ i, 0 < b i)
    (hcol : ∀ j ∈ H, (∑ k ∈ Hᶜ, b k) ≤ ∑ i, b i * score D i j) :
    ∃ z : V → ℝ, (∀ j, 0 ≤ z j) ∧ ∑ j, z j = 1 ∧ (∀ j ∉ H, z j = 0) ∧
      ∀ i, ∑ j, score D i j * z j = if i ∈ H then 0 else 1 := by
  classical
  let : Nonempty H := ⟨⟨hH.choose, hH.choose_spec⟩⟩
  let E := fun i j : H => D i.1 j.1
  obtain ⟨a, ha, ha1, haRow⟩ := reverse_dual E (isQFree_subtype hf (fun j => j ∈ H))
  let z := fun j : V => if hj : j ∈ H then a ⟨j, hj⟩ else 0
  have hz (j : V) : 0 ≤ z j := by dsimp [z]; split <;> first | exact ha _ | exact le_rfl
  have hsum (f : V → ℝ) : (∑ j, f j * z j) = ∑ j : H, f j.1 * a j := by
    calc
      _ = ∑ j ∈ H, f j * z j := (Finset.sum_subset (subset_univ H)
        (fun j _ hj => by simp [z, hj])).symm
      _ = _ := by
        rw [← Finset.sum_coe_sort]
        exact Finset.sum_congr rfl fun j _ => by simp [z, j.2]
  have hz1 : ∑ j, z j = 1 := by
    simpa only [one_mul, ha1] using hsum (fun _ => 1)
  let target := fun i : V => if i ∈ H then (0 : ℝ) else 1
  let load := fun i => ∑ j, score D i j * z j
  have upper (i : V) : load i ≤ target i := by
    by_cases hi : i ∈ H
    · have he (j : H) : score E ⟨i, hi⟩ j = score D i j.1 := score_subtype D _ _
      simpa only [load, hsum, target, hi, ↓reduceIte, he] using haRow ⟨i, hi⟩
    · change (∑ j, score D i j * z j) ≤ _
      calc
        _ ≤ ∑ j, 1 * z j := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (score_le_one D hf i j) (hz j)
        _ = target i := by simp [target, hi, hz1]
  have totalTarget : (∑ i, b i * target i) = ∑ k ∈ Hᶜ, b k := by
    rw [show Hᶜ = univ.filter (fun i => i ∉ H) by ext i; simp, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ H <;> simp [target, hi]
  have totalLoad : (∑ i, b i * load i) = ∑ j : H, (∑ i, b i * score D i j.1) * a j := by
    calc
      _ = ∑ i, ∑ j, (b i * score D i j) * z j := by
        simp only [load, Finset.mul_sum, mul_assoc]
      _ = ∑ j, (∑ i, b i * score D i j) * z j := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
      _ = _ := hsum _
  have lower : (∑ i, b i * target i) ≤ ∑ i, b i * load i := by
    rw [totalTarget, totalLoad]
    calc
      _ = ∑ j : H, (∑ k ∈ Hᶜ, b k) * a j := by rw [← Finset.mul_sum, ha1, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j.1 j.2) (ha j)
  have hzsum : (∑ i, b i * (target i - load i)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (le_antisymm lower (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (upper i) (hb i).le))
  refine ⟨z, hz, hz1, (fun j hj => by simp [z, hj]), fun i => ?_⟩
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hb j).le (sub_nonneg.mpr (upper j)))).mp hzsum i (mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hb i).ne')).symm

/-- Any positive price has a forward degree witness in the retained set when its
complement fits in every retained reverse column margin. -/
theorem weighted_witness_in_retained (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    (H : Finset V) (hH : H.Nonempty) (b : V → ℝ) (hb : ∀ i, 0 < b i)
    (hc : ∀ j ∈ H, (∑ k ∈ Hᶜ, b k) ≤ ∑ i, b i * score D i j)
    (w : V → ℝ) (hw : ∀ j, 0 < w j) : ∃ v ∈ H, ∑ j, score D v j * w j ≤ 0 := by
  classical
  let : Nonempty V := ⟨hH.choose⟩
  obtain ⟨z, hz, _, _, hdir⟩ := subset_deletion_direction D hf H hH b hb hc
  let load := fun i => ∑ j, score D i j * w j
  obtain ⟨v₀, _, hmin⟩ := Finset.exists_min_image univ load univ_nonempty
  let c := |load v₀| + 1
  have hcp : 0 < c := by dsimp [c]; positivity
  obtain ⟨v, hv⟩ := weighted_witness D hf (fun j => w j + c * z j) (fun j =>
    add_pos_of_pos_of_nonneg (hw j) (mul_nonneg hcp.le (hz j)))
  have hp : (∑ j, score D v j * (w j + c * z j)) =
      load v + c * (if v ∈ H then 0 else 1) := by
    rw [← hdir v, Finset.mul_sum]
    unfold load
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hp] at hv
  by_cases hvm : v ∈ H
  · exact ⟨v, hvm, by simpa [hvm, load] using hv⟩
  · simp only [hvm, ↓reduceIte, mul_one] at hv
    have := hmin v (mem_univ v)
    have hab := neg_abs_le (load v₀)
    dsimp only [c] at hv
    linarith

private lemma score_column_sum (D : V → V → Prop) [DecidableRel D] (v : V) :
    (∑ i, score D i v) =
      1 + 2 * ((inN D v).card : ℝ) + ((outN D v).card : ℝ) - Fintype.card V := by
  have h := score_row_sum (revAdj D) v
  have ho : outN (revAdj D) v = inN D v := rfl
  have hi : inN (revAdj D) v = outN D v := rfl
  simpa only [score_rev, ho, hi] using h

/-- A positive forward price and the uniform reverse price have distinct witnesses,
including in graphs with sinks. -/
theorem distinct_weighted_reverse_witnesses [Nontrivial V] (D : V → V → Prop) [DecidableRel D]
    (hf : IsQFree D 3) (w : V → ℝ) (hw : ∀ j, 0 < w j) :
    ∃ v u : V, v ≠ u ∧ (∑ j, score D v j * w j) ≤ 0 ∧
      1 + 2 * (inN D u).card + (outN D u).card ≤ Fintype.card V := by
  classical
  obtain ⟨a, ha⟩ := weighted_witness D hf w hw
  obtain ⟨b, hb⟩ := weighted_witness (revAdj D) (isQFree_revAdj hf) (fun _ => 1) (fun _ => zero_lt_one)
  simp only [mul_one, score_rev, score_column_sum] at hb
  have hrb : 1 + 2 * (inN D b).card + (outN D b).card ≤ Fintype.card V := by
    exact_mod_cast (sub_nonpos.mp hb)
  by_cases h : ∃ j, a ≠ j ∧ 1 + 2 * (inN D j).card + (outN D j).card ≤ Fintype.card V
  · obtain ⟨j, haj, hj⟩ := h
    exact ⟨a, j, haj, ha, hj⟩
  have hab : a = b := by by_contra hn; exact h ⟨b, hn, hrb⟩
  subst b
  let H : Finset V := univ.erase a
  obtain ⟨v₀, hv₀⟩ := exists_ne a
  have hH : H.Nonempty := ⟨v₀, mem_erase.mpr ⟨hv₀, mem_univ _⟩⟩
  have hcompl : Hᶜ = {a} := by ext i; simp [H]
  have hc (j : V) (hj : j ∈ H) : (∑ _k ∈ Hᶜ, (1 : ℝ)) ≤ ∑ i, 1 * score D i j := by
    have hja := (mem_erase.mp hj).1
    have hlt : Fintype.card V < 1 + 2 * (inN D j).card + (outN D j).card :=
      lt_of_not_ge fun hj' => h ⟨j, hja.symm, hj'⟩
    rw [hcompl]
    simp only [sum_singleton, one_mul, score_column_sum, le_sub_iff_add_le]
    exact_mod_cast (by omega : 1 + Fintype.card V ≤ 1 + 2 * (inN D j).card + (outN D j).card)
  obtain ⟨i, hi, hrow⟩ := weighted_witness_in_retained D hf H hH (fun _ => 1)
    (fun _ => zero_lt_one) hc w hw
  exact ⟨i, a, (mem_erase.mp hi).1, hrow, hrb⟩

end SeymourDeletion

/-- Every least literal CH(3) counterexample has two distinct low-indegree vertices. -/
theorem LeastLiteralCHCounterexample.exists_two_low_indegree_q3 {r n : ℕ}
    (O : LeastLiteralCHCounterexample 3 r n) :
    ∃ a b : Fin n, a ≠ b ∧ (inN O.adj a).card < r ∧ (inN O.adj b).card < r := by
  have : Nonempty (Fin n) := ⟨⟨0, O.hn⟩⟩
  have hs (v : Fin n) : ∃ j, O.adj v j := by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (O.hr.trans_le (O.hdeg v))
    exact ⟨j, mem_outN.mp hj⟩
  obtain ⟨a, b, hab, ha, hb⟩ := SeymourDeletion.two_forward_degree_witnesses O.adj O.hfree hs
  rw [Fintype.card_fin] at ha hb
  have := O.hnq
  have := O.hdeg a
  have := O.hdeg b
  exact ⟨a, b, hab, by omega, by omega⟩



end

end LeanCH.DirectCapstone
