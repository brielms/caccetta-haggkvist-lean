/-
  LeanCH/DATG/SinkhornPFAndAllGroupCayley.lean
  Stage `§5.28A` Modular Leaf Module (Module 40, `V58` / `V59` / `W52`):

  Canonical Gibbs–Perron Sinkhorn Repair (`Conj B6-PF`), Universal Fixed-Marginal No-Go,
  All Finite Group (Abelian & Non-Abelian) Cayley Closure, All `δ⁺ ≥ 2` Closure,
  Bilateral Half-Girth Entropic TT-Free `CH(3)` & `CH(4)`, and Non-Stationary
  `q`-Permutation-Transportable Variational Mixing:

  1. **Canonical Gibbs–Perron Free Energy (`gibbsPerronFreeEnergy`, `Conj B6-PF`) & Bridge:**
     - `gibbsKernel`, `gibbsPerronFreeEnergy`, `sinkhornFreeEnergy_le_gibbsPerronFreeEnergy`
     - `gibbsPerron_collatz_wielandt_lower` (unconditional Collatz–Wielandt lower bound for any `u > 0`)
     - `gibbsPerron_variational_kl_identity` (exact KL identity + Parry-Gibbs Sinkhorn scaling)
     - `constantRowColSum_sinkhorn_eq_gibbsPerron` (exact equality on constant-sum distance kernels)
     - `gibbsPerronFreeEnergy_zero_eq_log_card` (`Φ_max(D; 0) = log n`)
     - `gibbsPerron_majorization_implies_literalAllQCH` (exact repaired Capstone bridge to `LiteralAllQCH q`)
  2. **Universal Fixed-Marginal No-Go (`W52` / Thm 1B):**
     - `osborne_outregular_unique_max_pi` (6-line Dirichlet-energy uniqueness of `π` at large `β`)
     - `sinkhornFreeEnergy_le_log_osborne` (Gurvits–Sinkhorn minimax upper bound)
     - `universal_fixed_marginal_nogo` (if `π` fails at any `β₀ ≥ 0`, NO `β`-independent positive
       marginal `x` can satisfy `B_{q, d}(β) ≤ Φ_Sink(D, x; β)` for all `β ≥ 0`!)
  3. **ALL Finite Cayley Digraphs (Abelian & Non-Abelian!) All-`q` All-`β` Closure (Thm 2A):**
     - `cayleyDigraph`, `nonabelian_cayley_ball_growth_hamidoune` (Hamidoune atom subgroup +
       submodularity + non-Abelian pigeonhole coset filling + Lagrange divisibility)
     - `sinkhorn_nonabelian_cayley_all_beta` (unconditional all-`q ≥ 2`, all-`β ≥ 0` closure of
       BOTH `sinkhornFreeEnergy` and `gibbsPerronFreeEnergy` for every finite group `G`!)
  4. **Out-Clone Homomorphism Deficit Lemma & ALL `δ⁺ ≥ 2` `QFree(q)` Closure (Thm 2B):**
     - `out_clone_homomorphism_deficit` (5-line homomorphism preserving `QFree(m)` with `|V| + Δ_d`)
     - `deltaOutGe2_allQ_pointwise_ball_growth` (self-contained simultaneous induction proving
       `|V| ≥ 2q + 1` and `|B_m^+(v)| ≥ 2 min m q + 1` on arbitrarily irregular `δ⁺ ≥ 2` digraphs)
     - `deltaOutGe2_allQ_gibbsPerron_closure` (all-`q ≥ 1`, all-`β ≥ 0` Gibbs–Perron closure!)
  5. **Universal Stationary In-Degree Law & Bilateral Half-Girth Entropic `CH(3)` / `CH(4)` (Thm T4):**
     - `stationary_log_inDeg_ge_log_outDeg` (`∑ π_i log d⁻(i) ≥ ∑ π_i log d⁺(i)` on ALL SC digraphs!)
     - `bilateral_halfGirth_entropy_ge_log_q_dgeom` (`⌈q/2⌉`-shortcut-free ⇒ `H(π) ≥ log(q d_geom + 1)`)
     - `ttFree_unrestricted_ch3_entropic` & `ttFree_unrestricted_ch4_entropic` (5-line entropic
       proof of unrestricted non-Eulerian TT-free `CH(3)` and `CH(4)`!)
  6. **Non-Stationary Disjoint-Support & `q`-Permutation-Transportable Closure (Thms 3A–3B):**
     - `nonstationary_disjoint_variational_closure` & `qPermutation_transportable_sinkhorn_closure`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.SinkhornMetricScalingAndRHP

open scoped BigOperators Classical Matrix Pointwise
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.28A.1. Shared Private Helpers (Row Gibbs, Abel Summation, Markov Entropy)
    ========================================================================== -/

private lemma row_gibbs_le {n : ℕ} (hn : 0 < n) {q : Fin n → ℝ} (hq : IsProbVec q)
    (β : ℝ) (d : Fin n → ℝ) :
    shannonEntropy q - β * (∑ j : Fin n, q j * d j) ≤
      Real.log (∑ j : Fin n, Real.exp (-β * d j)) := by
  let Z : ℝ := ∑ j : Fin n, Real.exp (-β * d j)
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let g : Fin n → ℝ := fun j => Real.exp (-β * d j) / Z
  have hg_pos : ∀ j : Fin n, 0 < g j := fun j => div_pos (Real.exp_pos _) hZ_pos
  have hg_sum : ∑ j : Fin n, g j = 1 := by
    dsimp [g]; rw [← Finset.sum_div]; exact div_self hZ_pos.ne'
  have hkl := klDiv_nonneg hq hg_pos hg_sum
  have heq : klDiv q g = Real.log Z - (shannonEntropy q - β * ∑ j : Fin n, q j * d j) := by
    unfold klDiv shannonEntropy
    have hpt : ∀ j : Fin n, q j * Real.log (q j / g j) =
        q j * Real.log (q j) + β * (q j * d j) + q j * Real.log Z := fun j => by
      by_cases hqj : q j = 0
      · simp [hqj]
      · have hpos : 0 < q j := lt_of_le_of_ne (hq.1 j) (Ne.symm hqj)
        rw [Real.log_div hpos.ne' (hg_pos j).ne', Real.log_div (Real.exp_pos _).ne' hZ_pos.ne',
          Real.log_exp]
        ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hq.2, one_mul]
    ring
  linarith

private lemma abel_sum_id (B : ℕ → ℝ) (u : ℝ) :
    ∀ M : ℕ,
      B 0 + ∑ m ∈ Finset.Icc 1 M, (B m - B (m - 1)) * u ^ m =
        (1 - u) * (∑ m ∈ Finset.range M, B m * u ^ m) + B M * u ^ M
  | 0 => by simp
  | M + 1 => by
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
      rw [hIcc, Finset.sum_insert hnot, Finset.sum_range_succ, Nat.add_sub_cancel]
      have ih := abel_sum_id B u M
      have hpow : u ^ (M + 1) = u ^ M * u := pow_succ u M
      rw [add_left_comm, ih, hpow]; ring

private lemma row_gibbs_sum_ge_of_ball_growth {n q : ℕ} (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) (v : Fin n) (d : ℕ)
    (hball : ∀ m : ℕ, min m q * d + 1 ≤ (Finset.univ.filter fun w : Fin n => dirDist D hsc v w ≤ m).card)
    {β : ℝ} (hβ : 0 ≤ β) :
    1 + (d : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) ≤
      ∑ w : Fin n, Real.exp (-β * (dirDist D hsc v w : ℝ)) := by
  let dv : Fin n → ℕ := fun w => dirDist D hsc v w
  let B : ℕ → ℕ := fun m => (Finset.univ.filter fun w : Fin n => dv w ≤ m).card
  let M : ℕ := max q (Finset.univ.sup dv)
  have hMq : q ≤ M := le_max_left _ _
  have hMd : ∀ w : Fin n, dv w ≤ M := fun w =>
    (Finset.le_sup (Finset.mem_univ w)).trans (le_max_right _ _)
  let u : ℝ := Real.exp (-β)
  have hu_le : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hu_nn : 0 ≤ u := (Real.exp_pos _).le
  have hZ_abel : ∑ w : Fin n, Real.exp (-β * (dv w : ℝ)) =
      (1 - u) * (∑ m ∈ Finset.range M, (B m : ℝ) * u ^ m) + (B M : ℝ) * u ^ M := by
    rw [← abel_sum_id (fun m => (B m : ℝ)) u M]
    have hdiff : ∀ m ∈ Finset.Icc 1 M, ((B m : ℝ) - (B (m - 1) : ℝ)) =
        ((Finset.univ.filter fun w : Fin n => dv w = m).card : ℝ) := fun m hm => by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hpart : (Finset.univ.filter fun w : Fin n => dv w ≤ m) =
          (Finset.univ.filter fun w : Fin n => dv w ≤ m - 1) ∪
            (Finset.univ.filter fun w : Fin n => dv w = m) := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hdisj : Disjoint (Finset.univ.filter fun w : Fin n => dv w ≤ m - 1)
          (Finset.univ.filter fun w : Fin n => dv w = m) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hcard : B m = B (m - 1) + (Finset.univ.filter fun w : Fin n => dv w = m).card := by
        dsimp [B]; rw [hpart, Finset.card_union_of_disjoint hdisj]
      have hR : (B m : ℝ) = (B (m - 1) : ℝ) +
          ((Finset.univ.filter fun w : Fin n => dv w = m).card : ℝ) := by exact_mod_cast hcard
      linarith
    have hsum_m : (B 0 : ℝ) + ∑ m ∈ Finset.Icc 1 M, ((B m : ℝ) - (B (m - 1) : ℝ)) * u ^ m =
        ∑ m ∈ Finset.range (M + 1),
          ((Finset.univ.filter fun w : Fin n => dv w = m).card : ℝ) * u ^ m := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
      congr 1
      · have hbij : ∑ m ∈ Finset.Icc 1 M, ((B m : ℝ) - (B (m - 1) : ℝ)) * u ^ m =
            ∑ m ∈ Finset.Icc 1 M,
              ((Finset.univ.filter fun w : Fin n => dv w = m).card : ℝ) * u ^ m :=
          Finset.sum_congr rfl fun m hm => by rw [hdiff m hm]
        rw [hbij]
        refine Finset.sum_bij (fun m _ => m - 1)
          (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
          (fun m1 hm1 m2 hm2 heq => by
            have h1 := (Finset.mem_Icc.mp hm1).1; have h2 := (Finset.mem_Icc.mp hm2).1; omega)
          (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr
            ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
          (fun m hm => by have h1 := (Finset.mem_Icc.mp hm).1; rw [Nat.sub_add_cancel h1])
      · have hfilt0 : (Finset.univ.filter fun w : Fin n => dv w = 0) =
            (Finset.univ.filter fun w : Fin n => dv w ≤ 0) := by ext w; simp
        dsimp [B]; rw [hfilt0]
    rw [hsum_m]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
      (t := Finset.range (M + 1)) (g := dv)
      (fun w _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hMd w))) (fun w => u ^ (dv w))
    have hZ_eq : ∑ w : Fin n, Real.exp (-β * (dv w : ℝ)) = ∑ w : Fin n, u ^ (dv w) :=
      Finset.sum_congr rfl fun w _ => by dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hZ_eq, ← hfib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : ∑ w ∈ Finset.univ.filter (fun w : Fin n => dv w = m), u ^ (dv w) =
        ∑ _w ∈ Finset.univ.filter (fun w : Fin n => dv w = m), u ^ m :=
      Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  let A : ℕ → ℝ := fun m => ((min m q * d + 1 : ℕ) : ℝ)
  have hBench_abel : 1 + (d : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) =
      (1 - u) * (∑ m ∈ Finset.range M, A m * u ^ m) + A M * u ^ M := by
    rw [← abel_sum_id A u M]
    have hA0 : A 0 = 1 := by simp [A]
    rw [hA0]; congr 1
    have hsub : Finset.Icc 1 q ⊆ Finset.Icc 1 M := fun m hm =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hMq⟩
    rw [Finset.mul_sum, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hmq := (Finset.mem_Icc.mp hm).2
      have hAm : A m - A (m - 1) = (d : ℝ) := by
        dsimp [A]; rw [min_eq_left hmq, min_eq_left (by omega : m - 1 ≤ q)]
        push_cast; rw [Nat.cast_sub hm1, Nat.cast_one]; ring
      rw [hAm]; dsimp [u]; rw [← Real.exp_nat_mul]; congr 2; ring
    · intro m hm hnot
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hgt : q < m := by simp only [Finset.mem_Icc] at hnot; omega
      have hAm : A m - A (m - 1) = 0 := by
        dsimp [A]; rw [min_eq_right (by omega : q ≤ m), min_eq_right (by omega : q ≤ m - 1)]; ring
      rw [hAm, zero_mul]
  rw [hBench_abel, hZ_abel]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ =>
      mul_le_mul_of_nonneg_right (by dsimp [A]; exact_mod_cast hball m) (pow_nonneg hu_nn m))
      (by linarith))
    (mul_le_mul_of_nonneg_right (by dsimp [A]; exact_mod_cast hball M) (pow_nonneg hu_nn M))

private lemma exists_sink_scc_local {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) :
    ∃ C : Finset (Fin n), C.Nonempty ∧
      (∀ u ∈ C, ∀ v : Fin n, D.adj u v = true → v ∈ C) ∧
      (∀ u ∈ C, ∀ v ∈ C, ∃ k : ℕ, D.hasWalk k u v) := by
  let reach : Fin n → Fin n → Prop := fun u v => ∃ k : ℕ, D.hasWalk k u v
  let R : Fin n → Finset (Fin n) := fun u => Finset.univ.filter fun v => reach u v
  have hu_in_R : ∀ u : Fin n, u ∈ R u := fun u => Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨0, rfl⟩⟩
  have hR_sub : ∀ u v : Fin n, reach u v → R v ⊆ R u := fun u v ⟨k1, h1⟩ w hw =>
    let ⟨k2, h2⟩ := (Finset.mem_filter.mp hw).2
    Finset.mem_filter.mpr ⟨Finset.mem_univ w, ⟨k1 + k2, D.hasWalk_trans h1 h2⟩⟩
  obtain ⟨u0, _, hu0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
    (fun u => (R u).card) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨R u0, ⟨u0, hu_in_R u0⟩, ?_, ?_⟩
  · intro u hu v huv
    obtain ⟨k1, h1⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨k1 + 1, D.hasWalk_trans h1 ⟨v, huv, rfl⟩⟩⟩
  · intro u hu v hv
    have hsub : R u ⊆ R u0 := hR_sub u0 u (Finset.mem_filter.mp hu).2
    have heq : R u = R u0 := Finset.eq_of_subset_of_card_le hsub (hu0_min u (Finset.mem_univ u))
    rw [← heq] at hv
    exact (Finset.mem_filter.mp hv).2

private lemma shannonEntropy_rwMat_row_local {n : ℕ} (D : OrientedDigraph n)
    (hdeg : ∀ i : Fin n, 1 ≤ D.outDeg i) (i : Fin n) :
    shannonEntropy (rwMat D i) = Real.log (D.outDeg i : ℝ) := by
  have hd_pos : (0 : ℝ) < (D.outDeg i : ℝ) := by exact_mod_cast (by have := hdeg i; omega : 0 < D.outDeg i)
  unfold shannonEntropy
  have hpt : ∀ j : Fin n, rwMat D i j * Real.log (rwMat D i j) =
      if D.adj i j = true then -(Real.log (D.outDeg i : ℝ) / (D.outDeg i : ℝ)) else 0 := fun j => by
    simp only [rwMat, OrientedDigraph.adjMat, Matrix.of_apply]
    split_ifs with h
    · rw [Real.log_div one_ne_zero hd_pos.ne', Real.log_one, zero_sub]; ring
    · simp
  simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  change -((D.outDeg i : ℝ) * -(Real.log (D.outDeg i : ℝ) / (D.outDeg i : ℝ))) = _
  field_simp [hd_pos.ne']

private lemma rowStoch_pow_local {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsRowStochastic P)
    {π : Fin n → ℝ} (hstat : IsStationaryFor π P) :
    ∀ m : ℕ, IsRowStochastic (P ^ m) ∧ IsStationaryFor π (P ^ m) := by
  intro m; induction m with
  | zero =>
      refine ⟨⟨fun i j => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num,
        fun i => by simp [pow_zero, Matrix.one_apply]⟩,
        fun j => by simp [pow_zero, Matrix.one_apply]⟩
  | succ m ih =>
      refine ⟨⟨fun i j => ?_, fun i => ?_⟩, fun j => ?_⟩
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (ih.1.1 i k) (hP.1 k j)
      · simp_rw [pow_succ, Matrix.mul_apply]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hP.2, mul_one]; exact ih.1.2 i
      · simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        have h1 : ∀ k : Fin n, ∑ i : Fin n, π i * ((P ^ m) i k * P k j) =
            (∑ i : Fin n, π i * (P ^ m) i k) * P k j := fun k => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [Finset.sum_congr rfl fun k _ => by rw [h1 k, ih.2 k]]; exact hstat j

private lemma markov_pow_entropy_ge_one_step_local {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsRowStochastic P) {π : Fin n → ℝ} (hπ : IsProbVec π) (hstat : IsStationaryFor π P)
    {m : ℕ} (hm : 1 ≤ m) :
    ∑ i : Fin n, π i * shannonEntropy (P i) ≤ ∑ i : Fin n, π i * shannonEntropy ((P ^ m) i) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
  have hPr := rowStoch_pow_local P hP hstat r
  have hPm := rowStoch_pow_local P hP hstat (r + 1)
  have hstep : ∀ i j : Fin n,
      (∑ k : Fin n, (P ^ r) i k * P k j * Real.log (P k j)) ≥
        (P ^ (r + 1)) i j * Real.log ((P ^ (r + 1)) i j) := fun i j => by
    by_cases h0 : (P ^ (r + 1)) i j = 0
    · rw [h0, zero_mul]
      have hterm0 : ∀ k : Fin n, (P ^ r) i k * P k j = 0 := fun k => by
        have hsum0 : ∑ u : Fin n, (P ^ r) i u * P u j = 0 := by
          simpa [pow_succ, Matrix.mul_apply] using h0
        exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg (hPr.1.1 i u) (hP.1 u j)).mp
          hsum0 k (Finset.mem_univ k)
      have : ∑ k : Fin n, (P ^ r) i k * P k j * Real.log (P k j) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hterm0 k, zero_mul]
      linarith
    · have hpos : 0 < (P ^ (r + 1)) i j := lt_of_le_of_ne (hPm.1.1 i j) (Ne.symm h0)
      have hpt : ∀ k : Fin n,
          (P ^ r) i k * (P k j - (P ^ (r + 1)) i j) ≤
            (P ^ r) i k * P k j * (Real.log (P k j) - Real.log ((P ^ (r + 1)) i j)) := fun k => by
        by_cases hpk : P k j = 0
        · simp only [hpk, zero_sub, mul_zero, zero_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (hPr.1.1 i k) (by linarith)
        · have hpk_pos : 0 < P k j := lt_of_le_of_ne (hP.1 k j) (Ne.symm hpk)
          have hlog := Real.log_le_sub_one_of_pos (div_pos hpos hpk_pos)
          rw [Real.log_div hpos.ne' hpk_pos.ne'] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg (hPr.1.1 i k) hpk_pos.le)
          have hsimp : (P ^ r) i k * P k j * ((P ^ (r + 1)) i j / P k j - 1) =
              (P ^ r) i k * ((P ^ (r + 1)) i j - P k j) := by field_simp [hpk_pos.ne']
          rw [hsimp] at hmul; linarith
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
      have hlhs : ∑ k : Fin n, (P ^ r) i k * (P k j - (P ^ (r + 1)) i j) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hPr.1.2 i, one_mul]
        have : ∑ k : Fin n, (P ^ r) i k * P k j = (P ^ (r + 1)) i j := by rw [pow_succ, Matrix.mul_apply]
        linarith
      have hrhs : ∑ k : Fin n, (P ^ r) i k * P k j * (Real.log (P k j) - Real.log ((P ^ (r + 1)) i j)) =
          (∑ k : Fin n, (P ^ r) i k * P k j * Real.log (P k j)) -
            (P ^ (r + 1)) i j * Real.log ((P ^ (r + 1)) i j) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        have : ∑ k : Fin n, (P ^ r) i k * P k j = (P ^ (r + 1)) i j := by rw [pow_succ, Matrix.mul_apply]
        rw [this]
      linarith
  have hrow : ∀ i : Fin n,
      ∑ k : Fin n, (P ^ r) i k * shannonEntropy (P k) ≤ shannonEntropy ((P ^ (r + 1)) i) := fun i => by
    unfold shannonEntropy
    simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hstep i j
    have hrew : ∑ j : Fin n, ∑ k : Fin n, (P ^ r) i k * (P k j * Real.log (P k j)) =
        ∑ j : Fin n, ∑ k : Fin n, (P ^ r) i k * P k j * Real.log (P k j) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    linarith
  calc ∑ i : Fin n, π i * shannonEntropy (P i)
      = ∑ k : Fin n, (∑ i : Fin n, π i * (P ^ r) i k) * shannonEntropy (P k) :=
          Finset.sum_congr rfl fun k _ => by rw [hPr.2 k]
    _ = ∑ i : Fin n, π i * (∑ k : Fin n, (P ^ r) i k * shannonEntropy (P k)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i : Fin n, π i * shannonEntropy ((P ^ (r + 1)) i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hπ.1 i)

private lemma stationary_pos_of_sc {n : ℕ} (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    (hdeg : ∀ i : Fin n, 1 ≤ D.outDeg i) {π : Fin n → ℝ} (hπ : IsProbVec π)
    (hstat : IsStationaryFor π (rwMat D)) : ∀ i : Fin n, 0 < π i := by
  have hP_st := rwMat_isRowStochastic D hdeg
  obtain ⟨u0, hu0⟩ : ∃ u0 : Fin n, 0 < π u0 := by
    by_contra h0; push Not at h0
    have : ∑ i : Fin n, π i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (hπ.1 i)
    linarith [hπ.2]
  have hprop : ∀ (k : ℕ) (a b : Fin n), 0 < π a → D.hasWalk k a b → 0 < π b := by
    intro k; induction k with
    | zero => intro a b ha h; change a = b at h; subst h; exact ha
    | succ k ih =>
        intro a b ha ⟨w, haw, hwb⟩
        have hw_pos : 0 < π w := by
          have hterm : 0 < π a * rwMat D a w := by
            have hd_pos_a : (0 : ℝ) < (D.outDeg a : ℝ) := by
              exact_mod_cast (by have := hdeg a; omega : 0 < D.outDeg a)
            simp only [rwMat, OrientedDigraph.adjMat, Matrix.of_apply, haw, ↓reduceIte]
            exact mul_pos ha (div_pos one_pos hd_pos_a)
          have hle : π a * rwMat D a w ≤ ∑ u : Fin n, π u * rwMat D u w :=
            Finset.single_le_sum (fun u _ => mul_nonneg (hπ.1 u) (hP_st.1 u w)) (Finset.mem_univ a)
          linarith [hstat w]
        exact ih w b hw_pos hwb
  intro i
  obtain ⟨k, hw⟩ := hsc u0 i
  exact hprop k u0 i hu0 hw

/-! ==========================================================================
    §5.28A.2. Canonical Gibbs–Perron Free Energy (`Conj B6-PF`) & Bridge
    ========================================================================== -/

/-- The Gibbs shortest-path kernel `K_{ij}(β) = exp(-β d_D(i, j))`. -/
noncomputable def gibbsKernel {n : ℕ} (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    (β : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Real.exp (-β * (dirDist D hsc i j : ℝ))

/-- Canonical Gibbs–Perron max-marginal variational free energy:
    `Φ_max(D; β) = sup { ∑_i x_i H(Q_{i,·}) - β ∑_{i,j} x_i Q_{ij} d_D(i, j) | x ∈ Δ_n, Q stoch., xᵀ Q = xᵀ }`.
    On every strongly connected digraph this equals `log ρ(K(β))` (Theorem 1C). -/
noncomputable def gibbsPerronFreeEnergy {n : ℕ} (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) (β : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ (x : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ),
    IsProbVec x ∧ IsRowStochastic Q ∧ IsStationaryFor x Q ∧ v = sinkhornPrimalObj D hsc x β Q }

private lemma gibbsPerron_feasible_bddAbove {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) (β : ℝ) :
    BddAbove { v : ℝ | ∃ (x : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ),
      IsProbVec x ∧ IsRowStochastic Q ∧ IsStationaryFor x Q ∧ v = sinkhornPrimalObj D hsc x β Q } := by
  let rowBound : Fin n → ℝ := fun i =>
    Real.log (∑ j : Fin n, Real.exp (-β * (dirDist D hsc i j : ℝ)))
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) rowBound
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨rowBound i0, ?_⟩
  rintro v ⟨x, Q, hx, hQ, _, rfl⟩
  unfold sinkhornPrimalObj
  have hrew : (∑ i : Fin n, x i * shannonEntropy (Q i)) -
        β * (∑ i : Fin n, ∑ j : Fin n, x i * Q i j * (dirDist D hsc i j : ℝ)) =
      ∑ i : Fin n, x i * (shannonEntropy (Q i) - β * ∑ j : Fin n, Q i j * (dirDist D hsc i j : ℝ)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  calc ∑ i : Fin n, x i * (shannonEntropy (Q i) - β * ∑ j : Fin n, Q i j * (dirDist D hsc i j : ℝ))
      ≤ ∑ i : Fin n, x i * rowBound i0 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left
            ((row_gibbs_le hn ⟨hQ.1 i, hQ.2 i⟩ β (fun j => (dirDist D hsc i j : ℝ))).trans
              (hi0_max i (Finset.mem_univ i))) (hx.1 i)
    _ = rowBound i0 := by rw [← Finset.sum_mul, hx.2, one_mul]

/-- Any fixed-marginal Sinkhorn free energy is bounded above by the Gibbs–Perron max-marginal free energy. -/
theorem sinkhornFreeEnergy_le_gibbsPerronFreeEnergy {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) {x : Fin n → ℝ} (hx : IsProbVec x) (β : ℝ) :
    sinkhornFreeEnergy D hsc x β ≤ gibbsPerronFreeEnergy D hsc β := by
  have hne : { v : ℝ | ∃ Q : Matrix (Fin n) (Fin n) ℝ,
      IsRowStochastic Q ∧ IsStationaryFor x Q ∧ v = sinkhornPrimalObj D hsc x β Q }.Nonempty :=
    ⟨sinkhornPrimalObj D hsc x β 1, 1,
      ⟨fun i j => by simp only [Matrix.one_apply]; split_ifs <;> norm_num,
       fun i => by simp [Matrix.one_apply]⟩,
      fun j => by simp [Matrix.one_apply], rfl⟩
  exact csSup_le_csSup (gibbsPerron_feasible_bddAbove hn D hsc β) hne
    fun v ⟨Q, hQ, hstat, hv⟩ => ⟨x, Q, hx, hQ, hstat, hv⟩

/-- **Collatz–Wielandt Variational Lower Bound (Unconditional, Zero PF-Existence Needed!):**
    For ANY strictly positive test vector `u > 0` and scalar `M > 0` satisfying
    `M * u_i ≤ (K(β) u)_i` for every vertex `i`, we have `log M ≤ Φ_max(D; β)`. -/
theorem gibbsPerron_collatz_wielandt_lower {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) (β : ℝ) {u : Fin n → ℝ} (hu : ∀ i : Fin n, 0 < u i)
    {M : ℝ} (hM_pos : 0 < M)
    (hMu : ∀ i : Fin n, M * u i ≤ ∑ j : Fin n, gibbsKernel D hsc β i j * u j) :
    Real.log M ≤ gibbsPerronFreeEnergy D hsc β := by
  let Z : Fin n → ℝ := fun i => ∑ j : Fin n, gibbsKernel D hsc β i j * u j
  have hZ_pos : ∀ i : Fin n, 0 < Z i := fun i =>
    lt_of_lt_of_le (mul_pos hM_pos (hu i)) (hMu i)
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => gibbsKernel D hsc β i j * u j / Z i
  have hQ_pos : ∀ i j : Fin n, 0 < Q i j := fun i j =>
    div_pos (mul_pos (Real.exp_pos _) (hu j)) (hZ_pos i)
  have hQ_st : IsRowStochastic Q :=
    ⟨fun i j => (hQ_pos i j).le, fun i => by
      simp only [Q, Matrix.of_apply, ← Finset.sum_div]; exact div_self (hZ_pos i).ne'⟩
  obtain ⟨x, hx_nn, hx_sum, hstat⟩ := exists_stationary_dist hn Q hQ_st.1 hQ_st.2
  have hx : IsProbVec x := ⟨hx_nn, hx_sum⟩
  have hobj : sinkhornPrimalObj D hsc x β Q = ∑ i : Fin n, x i * Real.log (Z i / u i) := by
    unfold sinkhornPrimalObj shannonEntropy
    have hpt : ∀ i j : Fin n,
        x i * (Q i j * Real.log (Q i j)) =
          x i * Q i j * (-β * (dirDist D hsc i j : ℝ)) +
          x i * Q i j * Real.log (u j) - x i * Q i j * Real.log (Z i) := fun i j => by
      have hlog : Real.log (Q i j) =
          -β * (dirDist D hsc i j : ℝ) + Real.log (u j) - Real.log (Z i) := by
        simp only [Q, Matrix.of_apply, gibbsKernel]
        rw [Real.log_div (mul_pos (Real.exp_pos _) (hu j)).ne' (hZ_pos i).ne',
          Real.log_mul (Real.exp_pos _).ne' (hu j).ne', Real.log_exp]
      rw [hlog]; ring
    have hsum1 : ∑ i : Fin n, x i * (-∑ j : Fin n, Q i j * Real.log (Q i j)) =
        β * (∑ i : Fin n, ∑ j : Fin n, x i * Q i j * (dirDist D hsc i j : ℝ)) -
        (∑ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log (u j)) +
        (∑ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log (Z i)) := by
      have h1 : ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * (-β * (dirDist D hsc i j : ℝ)) =
          -(β * ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * (dirDist D hsc i j : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ i : Fin n, x i * (-∑ j : Fin n, Q i j * Real.log (Q i j)) =
          -(∑ i : Fin n, ∑ j : Fin n, x i * Q i j * (-β * (dirDist D hsc i j : ℝ)) +
            ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log (u j) -
            ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log (Z i)) := by
        simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, hpt,
          Finset.sum_sub_distrib, Finset.sum_add_distrib]
      linarith
    have hu_cancel : ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log (u j) =
        ∑ j : Fin n, x j * Real.log (u j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hstat j]
    have hZ_eval : ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log (Z i) =
        ∑ i : Fin n, x i * Real.log (Z i) :=
      Finset.sum_congr rfl fun i _ => by
        calc ∑ j : Fin n, x i * Q i j * Real.log (Z i)
            = (x i * Real.log (Z i)) * ∑ j : Fin n, Q i j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = x i * Real.log (Z i) := by rw [hQ_st.2 i, mul_one]
    rw [hsum1, hu_cancel, hZ_eval]
    have hlog_div : ∑ i : Fin n, x i * Real.log (Z i / u i) =
        (∑ i : Fin n, x i * Real.log (Z i)) - (∑ i : Fin n, x i * Real.log (u i)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.log_div (hZ_pos i).ne' (hu i).ne']; ring
    linarith
  have hge : Real.log M ≤ sinkhornPrimalObj D hsc x β Q := by
    rw [hobj]
    calc Real.log M = ∑ i : Fin n, x i * Real.log M := by rw [← Finset.sum_mul, hx_sum, one_mul]
      _ ≤ ∑ i : Fin n, x i * Real.log (Z i / u i) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Real.log_le_log hM_pos ((le_div_iff₀ (hu i)).mpr (hMu i)))
            (hx_nn i)
  exact hge.trans (le_csSup (gibbsPerron_feasible_bddAbove hn D hsc β) ⟨x, Q, hx, hQ_st, hstat, rfl⟩)

/-- **Theorem 1C (Exact Gibbs–Perron Sinkhorn Variational & KL Identity):**
    Given positive Perron eigenvectors `K(β) b = ρ b`, `K(β)ᵀ a = ρ a` (`aᵀ b = 1`, `ρ > 0`),
    with Gibbs–Parry marginal `x*_i = a_i b_i`, kernel `Q*_{ij} = K_{ij} b_j / (ρ b_i)`,
    and coupling `S*_{ij} = x*_i Q*_{ij}`:
    1. Exact KL identity: `log ρ - sinkhornPrimalObj D hsc x β Q = ∑_i x_i D_KL(Q_i ‖ Q*_i) ≥ 0`
       for every `x ∈ Δ_n` and `x`-stationary stochastic `Q`.
    2. `S*` is an exact Sinkhorn scaling of `K(β)` with marginals `x*`.
    3. `gibbsPerronFreeEnergy D hsc β = log ρ = sinkhornFreeEnergy D hsc x* β`. -/
theorem gibbsPerron_variational_kl_identity {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) (β : ℝ)
    {a b : Fin n → ℝ} (ha : ∀ i : Fin n, 0 < a i) (hb : ∀ i : Fin n, 0 < b i)
    {ρ : ℝ} (hρ : 0 < ρ) (hab : ∑ i : Fin n, a i * b i = 1)
    (hKb : ∀ i : Fin n, ∑ j : Fin n, gibbsKernel D hsc β i j * b j = ρ * b i)
    (hKa : ∀ j : Fin n, ∑ i : Fin n, a i * gibbsKernel D hsc β i j = ρ * a j) :
    let xStar : Fin n → ℝ := fun i => a i * b i
    let QStar : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => gibbsKernel D hsc β i j * b j / (ρ * b i)
    let SStar : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => xStar i * QStar i j
    (∀ (x : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ),
      IsProbVec x → IsRowStochastic Q → IsStationaryFor x Q →
      Real.log ρ - sinkhornPrimalObj D hsc x β Q = ∑ i : Fin n, x i * klDiv (Q i) (QStar i)) ∧
    IsSinkhornScaling D hsc xStar β SStar
      (fun i => Real.sqrt (a i * b i / ρ)) (fun i => Real.sqrt (a i / b i)) ∧
    gibbsPerronFreeEnergy D hsc β = Real.log ρ ∧
    sinkhornFreeEnergy D hsc xStar β = Real.log ρ := by
  intro xStar QStar SStar
  have hxStar_pos : ∀ i : Fin n, 0 < xStar i := fun i => mul_pos (ha i) (hb i)
  have hxStar : IsProbVec xStar := ⟨fun i => (hxStar_pos i).le, hab⟩
  have hQStar_pos : ∀ i j : Fin n, 0 < QStar i j := fun i j =>
    div_pos (mul_pos (Real.exp_pos _) (hb j)) (mul_pos hρ (hb i))
  have hQStar_st : IsRowStochastic QStar :=
    ⟨fun i j => (hQStar_pos i j).le, fun i => by
      simp only [QStar, Matrix.of_apply, ← Finset.sum_div, hKb i]
      exact div_self (mul_pos hρ (hb i)).ne'⟩
  have hQStar_stat : IsStationaryFor xStar QStar := fun j => by
    simp only [xStar, QStar, Matrix.of_apply]
    have hpt : ∀ i : Fin n, a i * b i * (gibbsKernel D hsc β i j * b j / (ρ * b i)) =
        (b j / ρ) * (a i * gibbsKernel D hsc β i j) := fun i => by
      field_simp [hρ.ne', (hb i).ne']
    simp_rw [hpt, ← Finset.mul_sum, hKa j]
    field_simp [hρ.ne']
  have hKL : ∀ (x : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ),
      IsProbVec x → IsRowStochastic Q → IsStationaryFor x Q →
      Real.log ρ - sinkhornPrimalObj D hsc x β Q = ∑ i : Fin n, x i * klDiv (Q i) (QStar i) := by
    intro x Q hx hQ hstat
    unfold sinkhornPrimalObj shannonEntropy klDiv
    have hpt : ∀ i j : Fin n,
        x i * (Q i j * Real.log (Q i j / QStar i j)) =
          x i * Q i j * Real.log (Q i j) + β * (x i * Q i j * (dirDist D hsc i j : ℝ)) +
          x i * Q i j * Real.log ρ + x i * Q i j * Real.log (b i) -
          x i * Q i j * Real.log (b j) := fun i j => by
      by_cases hq0 : Q i j = 0
      · simp [hq0]
      · have hq_pos : 0 < Q i j := lt_of_le_of_ne (hQ.1 i j) (Ne.symm hq0)
        have hlogQ : Real.log (QStar i j) =
            -β * (dirDist D hsc i j : ℝ) + Real.log (b j) - Real.log ρ - Real.log (b i) := by
          simp only [QStar, Matrix.of_apply, gibbsKernel]
          rw [Real.log_div (mul_pos (Real.exp_pos _) (hb j)).ne' (mul_pos hρ (hb i)).ne',
            Real.log_mul (Real.exp_pos _).ne' (hb j).ne', Real.log_exp,
            Real.log_mul hρ.ne' (hb i).ne']
          ring
        rw [Real.log_div hq_pos.ne' (hQStar_pos i j).ne', hlogQ]; ring
    simp_rw [Finset.mul_sum, hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hb_cancel :
        (∑ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log (b i)) =
        (∑ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log (b j)) := by
      have hl : ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log (b i) =
          ∑ i : Fin n, x i * Real.log (b i) := Finset.sum_congr rfl fun i _ => by
        calc ∑ j : Fin n, x i * Q i j * Real.log (b i)
            = (x i * Real.log (b i)) * ∑ j : Fin n, Q i j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = x i * Real.log (b i) := by rw [hQ.2 i, mul_one]
      have hr : ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log (b j) =
          ∑ j : Fin n, x j * Real.log (b j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hstat j]
      rw [hl, hr]
    have hρ_sum : ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log ρ = Real.log ρ := by
      have h1 : ∀ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log ρ = x i * Real.log ρ := fun i => by
        calc ∑ j : Fin n, x i * Q i j * Real.log ρ
            = (x i * Real.log ρ) * ∑ j : Fin n, Q i j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = x i * Real.log ρ := by rw [hQ.2 i, mul_one]
      simp_rw [h1, ← Finset.sum_mul, hx.2, one_mul]
    have hH_rew : ∑ i : Fin n, x i * (-∑ j : Fin n, Q i j * Real.log (Q i j)) =
        -(∑ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log (Q i j)) := by
      simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hB_rew : ∑ i : Fin n, ∑ j : Fin n, β * (x i * Q i j * (dirDist D hsc i j : ℝ)) =
        β * ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * (dirDist D hsc i j : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    linarith
  have hScaling : IsSinkhornScaling D hsc xStar β SStar
      (fun i => Real.sqrt (a i * b i / ρ)) (fun i => Real.sqrt (a i / b i)) := by
    refine ⟨fun i => Real.sqrt_pos.mpr (div_pos (mul_pos (ha i) (hb i)) hρ),
      fun i => Real.sqrt_pos.mpr (div_pos (ha i) (hb i)), ?_, ?_, ?_⟩
    · intro i j
      simp only [SStar, xStar, QStar, gibbsKernel, Matrix.of_apply]
      have hprod : Real.sqrt (a i * b i / ρ) * Real.sqrt (a j * b j / ρ) *
          (Real.sqrt (a i / b i) / Real.sqrt (a j / b j)) = a i * b j / ρ := by
        have h1 : Real.sqrt (a i * b i / ρ) * Real.sqrt (a i / b i) = a i / Real.sqrt ρ := by
          rw [← Real.sqrt_mul (div_pos (mul_pos (ha i) (hb i)) hρ).le]
          have hrew : a i * b i / ρ * (a i / b i) = (a i) ^ 2 / ρ := by field_simp [(hb i).ne', hρ.ne']
          rw [hrew, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (ha i).le]
        have h2 : Real.sqrt (a j * b j / ρ) / Real.sqrt (a j / b j) = b j / Real.sqrt ρ := by
          rw [← Real.sqrt_div (div_pos (mul_pos (ha j) (hb j)) hρ).le]
          have hrew : (a j * b j / ρ) / (a j / b j) = (b j) ^ 2 / ρ := by field_simp [(ha j).ne', (hb j).ne', hρ.ne']
          rw [hrew, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hb j).le]
        calc Real.sqrt (a i * b i / ρ) * Real.sqrt (a j * b j / ρ) *
              (Real.sqrt (a i / b i) / Real.sqrt (a j / b j))
            = (Real.sqrt (a i * b i / ρ) * Real.sqrt (a i / b i)) *
                (Real.sqrt (a j * b j / ρ) / Real.sqrt (a j / b j)) := by ring
          _ = (a i / Real.sqrt ρ) * (b j / Real.sqrt ρ) := by rw [h1, h2]
          _ = a i * b j / (Real.sqrt ρ * Real.sqrt ρ) := by ring
          _ = a i * b j / ρ := by rw [Real.mul_self_sqrt hρ.le]
      rw [hprod]; field_simp [(hb i).ne', hρ.ne']
    · intro i
      simp only [SStar, Matrix.of_apply, ← Finset.mul_sum, hQStar_st.2 i, mul_one]
    · intro j
      simpa only [SStar, Matrix.of_apply] using hQStar_stat j
  have hobj_star : sinkhornPrimalObj D hsc xStar β QStar = Real.log ρ := by
    have h0 := hKL xStar QStar hxStar hQStar_st hQStar_stat
    have hkl0 : ∑ i : Fin n, xStar i * klDiv (QStar i) (QStar i) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have : klDiv (QStar i) (QStar i) = 0 := Finset.sum_eq_zero fun j _ => by
          rw [div_self (hQStar_pos i j).ne', Real.log_one, mul_zero]
        rw [this, mul_zero]
    linarith
  have hPhiMax : gibbsPerronFreeEnergy D hsc β = Real.log ρ := by
    apply le_antisymm
    · refine csSup_le ⟨Real.log ρ, xStar, QStar, hxStar, hQStar_st, hQStar_stat, hobj_star.symm⟩ ?_
      rintro v ⟨x, Q, hx, hQ, hstat, rfl⟩
      have hkl_nn : 0 ≤ ∑ i : Fin n, x i * klDiv (Q i) (QStar i) :=
        Finset.sum_nonneg fun i _ =>
          mul_nonneg (hx.1 i) (klDiv_nonneg ⟨hQ.1 i, hQ.2 i⟩ (hQStar_pos i) (hQStar_st.2 i))
      linarith [hKL x Q hx hQ hstat]
    · rw [← hobj_star]
      exact le_csSup (gibbsPerron_feasible_bddAbove hn D hsc β) ⟨xStar, QStar, hxStar, hQStar_st, hQStar_stat, rfl⟩
  have hPhiStar : sinkhornFreeEnergy D hsc xStar β = Real.log ρ := by
    apply le_antisymm
    · rw [← hPhiMax]; exact sinkhornFreeEnergy_le_gibbsPerronFreeEnergy hn D hsc hxStar β
    · rw [← hobj_star]; exact sinkhornFreeEnergy_ge_of_feasible hn D hsc hxStar β QStar hQStar_st hQStar_stat
  exact ⟨hKL, hScaling, hPhiMax, hPhiStar⟩

/-- Whenever `K(β)` has constant row and column sums equal to `Z > 0`, BOTH the uniform Sinkhorn
    free energy and the Gibbs–Perron free energy equal `log Z` identically. -/
theorem constantRowColSum_sinkhorn_eq_gibbsPerron {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) (β : ℝ) {Z : ℝ} (hZ : 0 < Z)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, gibbsKernel D hsc β i j = Z)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, gibbsKernel D hsc β i j = Z) :
    let unif : Fin n → ℝ := fun _ => 1 / (n : ℝ)
    gibbsPerronFreeEnergy D hsc β = Real.log Z ∧
    sinkhornFreeEnergy D hsc unif β = Real.log Z := by
  intro unif
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h := gibbsPerron_variational_kl_identity hn D hsc β
    (a := unif) (b := fun _ => (1 : ℝ)) (ρ := Z)
    (fun _ => by positivity) (fun _ => zero_lt_one) hZ
    (by simp [unif, Finset.sum_const, hn_pos.ne'])
    (fun i => by simpa [mul_one] using hrow i)
    (fun j => by
      simp only [unif, ← Finset.mul_sum, hcol j]; ring)
  refine ⟨h.2.2.1, ?_⟩
  have hxeq : (fun i : Fin n => unif i * (1 : ℝ)) = unif := funext fun _ => mul_one _
  simpa [hxeq] using h.2.2.2

/-- Exact boundary value at `β = 0`: `Φ_max(D; 0) = log n` on every strongly connected digraph! -/
theorem gibbsPerronFreeEnergy_zero_eq_log_card {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) :
    gibbsPerronFreeEnergy D hsc 0 = Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum : ∀ i : Fin n, ∑ j : Fin n, gibbsKernel D hsc 0 i j = (n : ℝ) := fun i => by
    simp [gibbsKernel]
  have hcol : ∀ j : Fin n, ∑ i : Fin n, gibbsKernel D hsc 0 i j = (n : ℝ) := fun j => by
    simp [gibbsKernel]
  exact (constantRowColSum_sinkhorn_eq_gibbsPerron hn D hsc 0 hn_pos hsum hcol).1

/-- **Repaired Capstone Bridge (`Conj B6-PF` → `LiteralAllQCH q`):**
    If every nonempty strongly connected `QFree(q)` digraph `D` of minimum out-degree `≥ d` (`d ≥ 1`)
    satisfies `sinkhornBenchmark q d β ≤ gibbsPerronFreeEnergy D hsc β` (for all `β ≥ 0`, or even
    just at `β = 0`), then `LiteralAllQCH q` holds unconditionally! -/
theorem gibbsPerron_majorization_implies_literalAllQCH {q : ℕ} (hq : 1 ≤ q)
    (hGP : ∀ (m d : ℕ) (_hm : 0 < m) (_hd : 1 ≤ d) (D : OrientedDigraph m)
      (hsc : IsStronglyConnected D), ¬D.hasDirectedCycleLe q →
      (∀ i : Fin m, d ≤ D.outDeg i) →
      ∀ β : ℝ, 0 ≤ β → sinkhornBenchmark q (d : ℝ) β ≤ gibbsPerronFreeEnergy D hsc β) :
    LiteralAllQCH q := by
  intro n hn D hdeg
  by_contra hfree
  obtain ⟨C, hC_ne, hC_closed, hC_sc⟩ := exists_sink_scc_local hn D
  let m : ℕ := C.card
  have hm : 0 < m := Finset.card_pos.mpr hC_ne
  let e : Fin m ≃ C := C.equivFin.symm
  let DC : OrientedDigraph m :=
    { adj := fun i j => D.adj (e i).1 (e j).1
      irrefl := fun i => D.irrefl (e i).1
      antisymm := fun i j hij => D.antisymm (e i).1 (e j).1 hij }
  have hDC_walk : ∀ (k : ℕ) (i j : Fin m), DC.hasWalk k i j ↔ D.hasWalk k (e i).1 (e j).1 := by
    intro k; induction k with
    | zero =>
        intro i j; constructor
        · intro h; change i = j at h; subst h; rfl
        · intro h; exact e.injective (Subtype.ext h)
    | succ k ih =>
        intro i j; constructor
        · rintro ⟨w, hiw, hwj⟩; exact ⟨(e w).1, hiw, (ih w j).mp hwj⟩
        · rintro ⟨w, hiw, hwj⟩
          have hwC : w ∈ C := hC_closed (e i).1 (e i).2 w hiw
          refine ⟨e.symm ⟨w, hwC⟩, ?_, (ih _ j).mpr ?_⟩
          · change D.adj (e i).1 (e (e.symm ⟨w, hwC⟩)).1 = true
            simpa [e.apply_symm_apply] using hiw
          · simpa [e.apply_symm_apply] using hwj
  have hDC_sc : IsStronglyConnected DC := fun i j => by
    obtain ⟨k, hw⟩ := hC_sc (e i).1 (e i).2 (e j).1 (e j).2
    exact ⟨k, (hDC_walk k i j).mpr hw⟩
  have hDC_free : ¬DC.hasDirectedCycleLe q := fun ⟨k, hk1, hkq, i, hw⟩ =>
    hfree ⟨k, hk1, hkq, (e i).1, (hDC_walk k i i).mp hw⟩
  have hDC_deg : ∀ i : Fin m, DC.outDeg i = D.outDeg (e i).1 := fun i =>
    Finset.card_bij (fun j _ => (e j).1)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => e.injective (Subtype.ext h))
      (fun v hv =>
        let hvC := hC_closed (e i).1 (e i).2 v (Finset.mem_filter.mp hv).2
        ⟨e.symm ⟨v, hvC⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
           change D.adj (e i).1 (e (e.symm ⟨v, hvC⟩)).1 = true
           simpa [e.apply_symm_apply] using (Finset.mem_filter.mp hv).2⟩,
         by simp [e.apply_symm_apply]⟩)
  obtain ⟨i0, _, hi0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m))
    DC.outDeg ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let d : ℕ := DC.outDeg i0
  have hd_le : ∀ i : Fin m, d ≤ DC.outDeg i := fun i => hi0_min i (Finset.mem_univ i)
  have hqd_ge : n ≤ q * d := by
    have h1 := hdeg (e i0).1
    dsimp [d]; rw [hDC_deg i0]; exact h1
  have hd_pos : 1 ≤ d := by
    by_contra h0; have : d = 0 := by omega
    rw [this, mul_zero] at hqd_ge; omega
  have h0 := hGP m d hm hd_pos DC hDC_sc hDC_free hd_le 0 le_rfl
  rw [gibbsPerronFreeEnergy_zero_eq_log_card hm DC hDC_sc] at h0
  have hbench0 : sinkhornBenchmark q (d : ℝ) 0 = Real.log (1 + (d : ℝ) * (q : ℝ)) := by
    unfold sinkhornBenchmark
    simp [Finset.sum_const, Nat.card_Icc]
  rw [hbench0] at h0
  have hpos1 : (0 : ℝ) < 1 + (d : ℝ) * (q : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hle_real : 1 + (d : ℝ) * (q : ℝ) ≤ (m : ℝ) := (Real.log_le_log_iff hpos1 hm_pos).mp h0
  have hle_nat : 1 + d * q ≤ m := by exact_mod_cast hle_real
  have hm_le_n : m ≤ n := by
    calc m = C.card := rfl
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ C
      _ = n := by simp
  have hmul_comm : d * q = q * d := Nat.mul_comm d q
  omega

/-! ==========================================================================
    §5.28A.3. Universal Fixed-Marginal No-Go (`W52` / Thm 1B)
    ========================================================================== -/

/-- **Theorem 1B(1) — Osborne Large-`β` Uniqueness of `π` on `d`-Out-Regular Digraphs (6-Line Proof):**
    On any strongly connected `d`-out-regular digraph (`d ≥ 1`) with stationary law `π > 0`,
    evaluating the Osborne gauge at `θ_i = (1/2) log π_i` yields for every strictly positive `x ∈ Δ_n`:
    `∑_{i→j} √(x_i x_j) exp(θ_i - θ_j) = d - (d/2) ∑_{i,j} π_i P_{ij} (√(x_i/π_i) - √(x_j/π_j))² ≤ d`,
    with equality **if and only if** `x = π`! -/
theorem osborne_outregular_unique_max_pi {n d : ℕ} (hd : 1 ≤ d) (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) (hreg : D.Outregular d)
    {π : Fin n → ℝ} (hπ_pos : ∀ i : Fin n, 0 < π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hstat : IsStationaryFor π (rwMat D))
    {x : Fin n → ℝ} (hx_pos : ∀ i : Fin n, 0 < x i) (hx_sum : ∑ i : Fin n, x i = 1) :
    let θ : Fin n → ℝ := fun i => (1 / 2 : ℝ) * Real.log (π i)
    let c1 : ℝ := ∑ i : Fin n, ∑ j : Fin n,
      D.adjMat i j * Real.sqrt (x i * x j) * Real.exp (θ i - θ j)
    c1 = (d : ℝ) - ((d : ℝ) / 2) * ∑ i : Fin n, ∑ j : Fin n,
      π i * rwMat D i j * (Real.sqrt (x i / π i) - Real.sqrt (x j / π j)) ^ 2 ∧
    c1 ≤ (d : ℝ) ∧
    (c1 = (d : ℝ) ↔ x = π) := by
  intro θ c1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hP_st := rwMat_isRowStochastic D (fun i => by rw [hreg i]; exact hd)
  let y : Fin n → ℝ := fun i => Real.sqrt (x i / π i)
  have hy_sq : ∀ i : Fin n, π i * (y i) ^ 2 = x i := fun i => by
    dsimp [y]; rw [Real.sq_sqrt (div_pos (hx_pos i) (hπ_pos i)).le]; field_simp [(hπ_pos i).ne']
  have hpt : ∀ i j : Fin n,
      D.adjMat i j * Real.sqrt (x i * x j) * Real.exp (θ i - θ j) =
        ((d : ℝ) / 2) * (π i * rwMat D i j * (y i) ^ 2 + π i * rwMat D i j * (y j) ^ 2 -
          π i * rwMat D i j * (y i - y j) ^ 2) := fun i j => by
    have hexp : Real.exp (θ i - θ j) = Real.sqrt (π i) / Real.sqrt (π j) := by
      dsimp [θ]
      have h1 : (1 / 2 : ℝ) * Real.log (π i) - (1 / 2 : ℝ) * Real.log (π j) =
          Real.log (Real.sqrt (π i) / Real.sqrt (π j)) := by
        rw [Real.log_div (Real.sqrt_pos.mpr (hπ_pos i)).ne' (Real.sqrt_pos.mpr (hπ_pos j)).ne',
          Real.log_sqrt (hπ_pos i).le, Real.log_sqrt (hπ_pos j).le]; ring
      rw [h1, Real.exp_log (div_pos (Real.sqrt_pos.mpr (hπ_pos i)) (Real.sqrt_pos.mpr (hπ_pos j)))]
    have hprod : Real.sqrt (x i * x j) * (Real.sqrt (π i) / Real.sqrt (π j)) = π i * y i * y j := by
      dsimp [y]
      rw [Real.sqrt_mul (hx_pos i).le, Real.sqrt_div (hx_pos i).le, Real.sqrt_div (hx_pos j).le]
      have hsq : Real.sqrt (π i) * Real.sqrt (π i) = π i := Real.mul_self_sqrt (hπ_pos i).le
      field_simp [(Real.sqrt_pos.mpr (hπ_pos i)).ne', (Real.sqrt_pos.mpr (hπ_pos j)).ne']
      rw [sq, hsq]
    have hA : D.adjMat i j = (d : ℝ) * rwMat D i j := by
      simp only [rwMat, Matrix.of_apply, hreg i]; field_simp [hd_pos.ne']
    rw [hexp, mul_assoc, hprod, hA]; ring
  have hsum_yi : ∑ i : Fin n, ∑ j : Fin n, π i * rwMat D i j * (y i) ^ 2 = 1 := by
    have h1 : ∀ i : Fin n, ∑ j : Fin n, π i * rwMat D i j * (y i) ^ 2 = x i := fun i => by
      calc ∑ j : Fin n, π i * rwMat D i j * (y i) ^ 2
          = (π i * (y i) ^ 2) * ∑ j : Fin n, rwMat D i j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = x i := by rw [hP_st.2 i, mul_one, hy_sq i]
    simp_rw [h1]; exact hx_sum
  have hsum_yj : ∑ i : Fin n, ∑ j : Fin n, π i * rwMat D i j * (y j) ^ 2 = 1 := by
    rw [Finset.sum_comm]
    have h1 : ∀ j : Fin n, ∑ i : Fin n, π i * rwMat D i j * (y j) ^ 2 = x j := fun j => by
      rw [← Finset.sum_mul, hstat j, hy_sq j]
    simp_rw [h1]; exact hx_sum
  have hid : c1 = (d : ℝ) - ((d : ℝ) / 2) * ∑ i : Fin n, ∑ j : Fin n,
      π i * rwMat D i j * (y i - y j) ^ 2 := by
    dsimp [c1]
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hsum_yi, hsum_yj]
    ring
  have hdir_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, π i * rwMat D i j * (y i - y j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hπ_pos i).le (hP_st.1 i j)) (sq_nonneg _)
  refine ⟨hid, by nlinarith, ?_⟩
  constructor
  · intro heq
    have hdir0 : ∑ i : Fin n, ∑ j : Fin n, π i * rwMat D i j * (y i - y j) ^ 2 = 0 := by
      nlinarith
    have hterm0 : ∀ i j : Fin n, π i * rwMat D i j * (y i - y j) ^ 2 = 0 := fun i j => by
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
        Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg (hπ_pos u).le (hP_st.1 u v)) (sq_nonneg _)).mp
        hdir0 i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
        mul_nonneg (mul_nonneg (hπ_pos i).le (hP_st.1 i v)) (sq_nonneg _)).mp hi0 j (Finset.mem_univ j)
    have hedge : ∀ i j : Fin n, D.adj i j = true → y i = y j := fun i j hij => by
      have h0 := hterm0 i j
      have hp_pos : 0 < π i * rwMat D i j := by
        simp only [rwMat, OrientedDigraph.adjMat, Matrix.of_apply, hij, ↓reduceIte, hreg i]
        exact mul_pos (hπ_pos i) (div_pos one_pos hd_pos)
      have hsq0 : (y i - y j) ^ 2 = 0 := by
        rcases mul_eq_zero.mp h0 with h1 | h2
        · linarith
        · exact h2
      linarith [sq_eq_zero_iff.mp hsq0]
    have hwalk : ∀ (k : ℕ) (a b : Fin n), D.hasWalk k a b → y a = y b := by
      intro k; induction k with
      | zero => intro a b h; change a = b at h; subst h; rfl
      | succ k ih => rintro a b ⟨w, haw, hwb⟩; exact (hedge a w haw).trans (ih w b hwb)
    have hconst : ∀ a b : Fin n, y a = y b := fun a b => by
      obtain ⟨k, hw⟩ := hsc a b; exact hwalk k a b hw
    funext i
    have h1 : (y i) ^ 2 = 1 := by
      have hsum : ∑ j : Fin n, π j * (y j) ^ 2 = (y i) ^ 2 := by
        calc ∑ j : Fin n, π j * (y j) ^ 2 = ∑ j : Fin n, π j * (y i) ^ 2 :=
              Finset.sum_congr rfl fun j _ => by rw [hconst j i]
          _ = (y i) ^ 2 := by rw [← Finset.sum_mul, hπ_sum, one_mul]
      have hsum' : ∑ j : Fin n, π j * (y j) ^ 2 = 1 := by
        simp_rw [hy_sq]; exact hx_sum
      linarith
    have := hy_sq i; rw [h1, mul_one] at this; exact this.symm
  · rintro rfl
    have hy1 : ∀ i : Fin n, y i = 1 := fun i => by
      dsimp [y]; rw [div_self (hπ_pos i).ne', Real.sqrt_one]
    have h0 : ∑ i : Fin n, ∑ j : Fin n, x i * rwMat D i j * (y i - y j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hy1 i, hy1 j, sub_self]; simp
    rw [hid, h0]; ring

/-- **Gurvits–Sinkhorn Upper Bound (15-Line Minimax Ceiling):**
    For any strictly positive `x ∈ Δ_n`, any gauge `θ : Fin n → ℝ`, and any `β : ℝ`,
    `Φ_Sink(D, x; β) ≤ log (∑_{i,j} √(x_i x_j) exp(θ_i - θ_j - β d_D(i, j)))`. -/
theorem sinkhornFreeEnergy_le_log_osborne {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) {x : Fin n → ℝ} (hx_pos : ∀ i : Fin n, 0 < x i)
    (hx_sum : ∑ i : Fin n, x i = 1) (θ : Fin n → ℝ) (β : ℝ) :
    sinkhornFreeEnergy D hsc x β ≤
      Real.log (∑ i : Fin n, ∑ j : Fin n,
        Real.sqrt (x i * x j) * Real.exp (θ i - θ j - β * (dirDist D hsc i j : ℝ))) := by
  let W : Fin n → Fin n → ℝ := fun i j =>
    Real.sqrt (x i * x j) * Real.exp (θ i - θ j - β * (dirDist D hsc i j : ℝ))
  have hW_pos : ∀ i j : Fin n, 0 < W i j := fun i j =>
    mul_pos (Real.sqrt_pos.mpr (mul_pos (hx_pos i) (hx_pos j))) (Real.exp_pos _)
  let M : ℝ := ∑ i : Fin n, ∑ j : Fin n, W i j
  have hM_pos : 0 < M :=
    Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => hW_pos i j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hne : { v : ℝ | ∃ Q : Matrix (Fin n) (Fin n) ℝ,
      IsRowStochastic Q ∧ IsStationaryFor x Q ∧ v = sinkhornPrimalObj D hsc x β Q }.Nonempty :=
    ⟨sinkhornPrimalObj D hsc x β 1, 1,
      ⟨fun i j => by simp only [Matrix.one_apply]; split_ifs <;> norm_num,
       fun i => by simp [Matrix.one_apply]⟩,
      fun j => by simp [Matrix.one_apply], rfl⟩
  refine csSup_le hne ?_
  rintro v ⟨Q, hQ, hstat, rfl⟩
  have hpt : ∀ i j : Fin n,
      x i * Q i j - W i j / M ≤ x i * Q i j * Real.log ((x i * Q i j) / (W i j / M)) := fun i j => by
    by_cases hq0 : Q i j = 0
    · simp only [hq0, mul_zero, zero_sub, zero_mul]
      linarith [div_pos (hW_pos i j) hM_pos]
    · have hp_pos : 0 < x i * Q i j := mul_pos (hx_pos i) (lt_of_le_of_ne (hQ.1 i j) (Ne.symm hq0))
      have hq_pos : 0 < W i j / M := div_pos (hW_pos i j) hM_pos
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      have hinv : Real.log (W i j / M / (x i * Q i j)) = -Real.log (x i * Q i j / (W i j / M)) := by
        rw [Real.log_div hq_pos.ne' hp_pos.ne', Real.log_div hp_pos.ne' hq_pos.ne']; ring
      rw [hinv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hsimp : x i * Q i j * (W i j / M / (x i * Q i j) - 1) = W i j / M - x i * Q i j := by
        field_simp [(hx_pos i).ne', hq0, hM_pos.ne']
      rw [hsimp] at hmul; linarith
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt i j
  have hlhs : ∑ i : Fin n, ∑ j : Fin n, (x i * Q i j - W i j / M) = 0 := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hQ.2, mul_one, hx_sum, ← Finset.sum_div]
    rw [div_self hM_pos.ne', sub_self]
  have hrhs_pt : ∀ i j : Fin n,
      x i * Q i j * Real.log ((x i * Q i j) / (W i j / M)) =
        x i * Q i j * Real.log (Q i j) + β * (x i * Q i j * (dirDist D hsc i j : ℝ)) +
        x i * Q i j * Real.log M +
        (1 / 2 : ℝ) * (x i * Q i j * Real.log (x i) - x i * Q i j * Real.log (x j)) +
        (x i * Q i j * θ j - x i * Q i j * θ i) := fun i j => by
    by_cases hq0 : Q i j = 0
    · simp [hq0]
    · have hq_pos : 0 < Q i j := lt_of_le_of_ne (hQ.1 i j) (Ne.symm hq0)
      have hlogW : Real.log (W i j) =
          (1 / 2 : ℝ) * (Real.log (x i) + Real.log (x j)) +
            (θ i - θ j - β * (dirDist D hsc i j : ℝ)) := by
        dsimp [W]
        rw [Real.log_mul (Real.sqrt_pos.mpr (mul_pos (hx_pos i) (hx_pos j))).ne' (Real.exp_pos _).ne',
          Real.log_sqrt (mul_pos (hx_pos i) (hx_pos j)).le, Real.log_mul (hx_pos i).ne' (hx_pos j).ne',
          Real.log_exp]; ring
      rw [Real.log_div (mul_pos (hx_pos i) hq_pos).ne' (div_pos (hW_pos i j) hM_pos).ne',
        Real.log_mul (hx_pos i).ne' hq_pos.ne', Real.log_div (hW_pos i j).ne' hM_pos.ne', hlogW]
      ring
  have hcancel : ∀ f : Fin n → ℝ,
      ∑ i : Fin n, ∑ j : Fin n, (x i * Q i j * f i - x i * Q i j * f j) = 0 := fun f => by
    simp_rw [Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * f i = ∑ i : Fin n, x i * f i :=
      Finset.sum_congr rfl fun i _ => by
        calc ∑ j : Fin n, x i * Q i j * f i = (x i * f i) * ∑ j : Fin n, Q i j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = x i * f i := by rw [hQ.2 i, mul_one]
    have h2 : ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * f j = ∑ j : Fin n, x j * f j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hstat j]
    linarith
  have hM_sum : ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log M = Real.log M := by
    have h1 : ∀ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log M = x i * Real.log M := fun i => by
      calc ∑ j : Fin n, x i * Q i j * Real.log M = (x i * Real.log M) * ∑ j : Fin n, Q i j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = x i * Real.log M := by rw [hQ.2 i, mul_one]
    simp_rw [h1, ← Finset.sum_mul, hx_sum, one_mul]
  have hrhs : ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log ((x i * Q i j) / (W i j / M)) =
      -sinkhornPrimalObj D hsc x β Q + Real.log M := by
    simp_rw [hrhs_pt, Finset.sum_add_distrib, ← Finset.mul_sum, hM_sum]
    have hc1 := hcancel (fun i => Real.log (x i))
    have hc2 : ∑ i : Fin n, ∑ j : Fin n, (x i * Q i j * θ j - x i * Q i j * θ i) = 0 := by
      have := hcancel θ
      have hneg : ∑ i : Fin n, ∑ j : Fin n, (x i * Q i j * θ j - x i * Q i j * θ i) =
          -(∑ i : Fin n, ∑ j : Fin n, (x i * Q i j * θ i - x i * Q i j * θ j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hrew : -sinkhornPrimalObj D hsc x β Q =
        (∑ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log (Q i j)) +
          β * ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * (dirDist D hsc i j : ℝ) := by
      unfold sinkhornPrimalObj shannonEntropy
      simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      have : ∑ i : Fin n, ∑ j : Fin n, x i * (Q i j * Real.log (Q i j)) =
          ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log (Q i j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      linarith
    linarith
  linarith

/-- **Theorem 1B(2) / `W52` — Universal Fixed-Marginal No-Go Theorem:**
    Let `D` be any strongly connected `d`-out-regular (`d ≥ 1`) `QFree(q)` (`q ≥ 1`) digraph
    with positive stationary distribution `π`. If `π` violates `B_{q, d}(β₀) ≤ Φ_Sink(D, π; β₀)`
    at ANY `β₀ ≥ 0`, then **NO `β`-independent strictly positive marginal `x ∈ Δ_n`** satisfies
    `B_{q, d}(β) ≤ Φ_Sink(D, x; β)` for all `β ≥ 0`! -/
theorem universal_fixed_marginal_nogo {n q d : ℕ} (hn : 0 < n) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (D : OrientedDigraph n) (hsc : IsStronglyConnected D) (hreg : D.Outregular d)
    {π : Fin n → ℝ} (hπ_pos : ∀ i : Fin n, 0 < π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hstat : IsStationaryFor π (rwMat D))
    (hfail : ∃ β0 : ℝ, 0 ≤ β0 ∧ sinkhornFreeEnergy D hsc π β0 < sinkhornBenchmark q (d : ℝ) β0) :
    ∀ x : Fin n → ℝ, (∀ i : Fin n, 0 < x i) → ∑ i : Fin n, x i = 1 →
      ∃ β : ℝ, 0 ≤ β ∧ sinkhornFreeEnergy D hsc x β < sinkhornBenchmark q (d : ℝ) β := by
  intro x hx_pos hx_sum
  by_cases hxπ : x = π
  · rwa [hxπ]
  · let θ : Fin n → ℝ := fun i => (1 / 2 : ℝ) * Real.log (π i)
    let c1 : ℝ := ∑ i : Fin n, ∑ j : Fin n,
      D.adjMat i j * Real.sqrt (x i * x j) * Real.exp (θ i - θ j)
    have hosb := osborne_outregular_unique_max_pi hd D hsc hreg hπ_pos hπ_sum hstat hx_pos hx_sum
    have hc1_lt : c1 < (d : ℝ) := lt_of_le_of_ne hosb.2.1 (fun h => hxπ (hosb.2.2.mp h))
    let C2 : ℝ := ∑ i : Fin n, ∑ j : Fin n, Real.sqrt (x i * x j) * Real.exp (θ i - θ j)
    have hC2_nn : 0 ≤ C2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    have hgap : 0 < (d : ℝ) - c1 := by linarith
    let β : ℝ := max 0 (Real.log ((C2 + 1) / ((d : ℝ) - c1)))
    have hβ_nn : 0 ≤ β := le_max_left _ _
    refine ⟨β, hβ_nn, ?_⟩
    have hup := sinkhornFreeEnergy_le_log_osborne hn D hsc hx_pos hx_sum θ β
    let M : ℝ := ∑ i : Fin n, ∑ j : Fin n,
      Real.sqrt (x i * x j) * Real.exp (θ i - θ j - β * (dirDist D hsc i j : ℝ))
    have hM_pos : 0 < M :=
      Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ =>
        mul_pos (Real.sqrt_pos.mpr (mul_pos (hx_pos i) (hx_pos j))) (Real.exp_pos _))
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hpt_le : ∀ i j : Fin n,
        Real.sqrt (x i * x j) * Real.exp (θ i - θ j - β * (dirDist D hsc i j : ℝ)) ≤
          (if i = j then x i else 0) +
          D.adjMat i j * Real.sqrt (x i * x j) * Real.exp (θ i - θ j) * Real.exp (-β) +
          Real.sqrt (x i * x j) * Real.exp (θ i - θ j) * Real.exp (-2 * β) := fun i j => by
      have hterm_nn : 0 ≤ Real.sqrt (x i * x j) * Real.exp (θ i - θ j) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
      have hexp_split : Real.exp (θ i - θ j - β * (dirDist D hsc i j : ℝ)) =
          Real.exp (θ i - θ j) * Real.exp (-β * (dirDist D hsc i j : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, dirDist_self, Nat.cast_zero, mul_zero, sub_self,
          Real.exp_zero, mul_one, Real.sqrt_mul_self (hx_pos i).le,
          OrientedDigraph.adjMat, Matrix.of_apply, D.irrefl, Bool.false_eq_true, zero_mul, add_zero]
        have : 0 ≤ x i * Real.exp (-2 * β) := mul_nonneg (hx_pos i).le (Real.exp_pos _).le
        linarith
      · simp only [hij, ↓reduceIte, zero_add]
        by_cases hadj : D.adj i j = true
        · rw [hexp_split, dirDist_eq_one_of_adj D hsc hadj]
          simp only [OrientedDigraph.adjMat, Matrix.of_apply, hadj, ↓reduceIte, one_mul,
            Nat.cast_one, mul_one]
          have h1 : Real.sqrt (x i * x j) * (Real.exp (θ i - θ j) * Real.exp (-β)) =
              Real.sqrt (x i * x j) * Real.exp (θ i - θ j) * Real.exp (-β) := by ring
          have h2 : 0 ≤ Real.sqrt (x i * x j) * Real.exp (θ i - θ j) * Real.exp (-2 * β) :=
            mul_nonneg hterm_nn (Real.exp_pos _).le
          linarith
        · have hnot : D.adjMat i j = 0 := by
            simp [OrientedDigraph.adjMat, hadj]
          rw [hnot, zero_mul, zero_mul, zero_mul, zero_add]
          have hd2 : 2 ≤ dirDist D hsc i j := by
            have h1 := dirDist_pos_of_ne D hsc hij
            by_contra hlt
            have heq1 : dirDist D hsc i j = 1 := by omega
            have hw := dirDist_hasWalk D hsc i j
            rw [heq1] at hw
            obtain ⟨w, hiw, hwj⟩ := hw
            change w = j at hwj; subst hwj; exact hadj hiw
          have hd2R : (2 : ℝ) ≤ (dirDist D hsc i j : ℝ) := by exact_mod_cast hd2
          have hle_exp : -β * (dirDist D hsc i j : ℝ) ≤ -2 * β := by nlinarith
          rw [hexp_split, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle_exp) hterm_nn
    have hM_le : M ≤ 1 + c1 * Real.exp (-β) + C2 * Real.exp (-2 * β) := by
      calc M ≤ ∑ i : Fin n, ∑ j : Fin n,
              ((if i = j then x i else 0) +
               D.adjMat i j * Real.sqrt (x i * x j) * Real.exp (θ i - θ j) * Real.exp (-β) +
               Real.sqrt (x i * x j) * Real.exp (θ i - θ j) * Real.exp (-2 * β)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt_le i j
        _ = 1 + c1 * Real.exp (-β) + C2 * Real.exp (-2 * β) := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
              ← Finset.sum_mul, hx_sum, c1, C2]
    have hexp_ge : (C2 + 1) / ((d : ℝ) - c1) ≤ Real.exp β := by
      have hlog_le : Real.log ((C2 + 1) / ((d : ℝ) - c1)) ≤ β := le_max_right _ _
      calc (C2 + 1) / ((d : ℝ) - c1) = Real.exp (Real.log ((C2 + 1) / ((d : ℝ) - c1))) :=
            (Real.exp_log (div_pos (by linarith) hgap)).symm
        _ ≤ Real.exp β := Real.exp_le_exp.mpr hlog_le
    have hC2_lt : C2 * Real.exp (-β) < (d : ℝ) - c1 := by
      have h1 : (C2 + 1) * Real.exp (-β) ≤ (d : ℝ) - c1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos β)]
        have := (div_le_iff₀ hgap).mp hexp_ge; linarith
      have hpos : 0 < Real.exp (-β) := Real.exp_pos _
      linarith
    have hM_lt_1d : M < 1 + (d : ℝ) * Real.exp (-β) := by
      have hexp2 : Real.exp (-2 * β) = Real.exp (-β) * Real.exp (-β) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmul : C2 * Real.exp (-2 * β) < ((d : ℝ) - c1) * Real.exp (-β) := by
        rw [hexp2, ← mul_assoc]
        exact mul_lt_mul_of_pos_right hC2_lt (Real.exp_pos _)
      linarith
    have hbench_ge : 1 + (d : ℝ) * Real.exp (-β) ≤
        1 + (d : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) := by
      have h1mem : (1 : ℕ) ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨le_rfl, hq⟩
      have hterm : Real.exp (-β) ≤ ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) := by
        simpa using Finset.single_le_sum (f := fun m : ℕ => Real.exp (-(m : ℝ) * β))
          (fun m _ => (Real.exp_pos _).le) h1mem
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
    have hlog_lt : Real.log M < sinkhornBenchmark q (d : ℝ) β := by
      unfold sinkhornBenchmark
      exact Real.log_lt_log hM_pos (lt_of_lt_of_le hM_lt_1d hbench_ge)
    exact lt_of_le_of_lt hup hlog_lt

/-! ==========================================================================
    §5.28A.4. ALL Finite Cayley Digraphs (Abelian & Non-Abelian!) Closure (Thm 2A)
    ========================================================================== -/

/-- Multiplicative `k`-fold product set `S^k` (strictly `k` factors from `S`) in any group `G`. -/
def iterProdSet {G : Type} [Group G] [DecidableEq G] (S : Finset G) : ℕ → Finset G
  | 0 => {1}
  | k + 1 => iterProdSet S k * S

/-- Closed multiplicative ball `A^m = ({1} ∪ S)^m` in any group `G`. -/
def closedCayleyBall {G : Type} [Group G] [DecidableEq G] (S : Finset G) : ℕ → Finset G
  | 0 => {1}
  | m + 1 => closedCayleyBall S m * insert 1 S

private lemma mem_iterProdSet_succ {G : Type} [Group G] [DecidableEq G] {S : Finset G} {k : ℕ} {g : G} :
    g ∈ iterProdSet S (k + 1) ↔ ∃ a ∈ iterProdSet S k, ∃ s ∈ S, a * s = g :=
  Finset.mem_mul

private lemma closedCayleyBall_mono {G : Type} [Group G] [DecidableEq G] (S : Finset G)
    {m : ℕ} : closedCayleyBall S m ⊆ closedCayleyBall S (m + 1) := fun x hx =>
  Finset.mem_mul.mpr ⟨x, hx, 1, Finset.mem_insert_self 1 S, mul_one x⟩

private lemma closedCayleyBall_mono_le {G : Type} [Group G] [DecidableEq G] (S : Finset G)
    {m1 m2 : ℕ} (h : m1 ≤ m2) : closedCayleyBall S m1 ⊆ closedCayleyBall S m2 := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (closedCayleyBall_mono S)

private lemma one_mem_closedCayleyBall {G : Type} [Group G] [DecidableEq G] (S : Finset G) (m : ℕ) :
    (1 : G) ∈ closedCayleyBall S m := by
  induction m with
  | zero => exact Finset.mem_singleton_self 1
  | succ m ih => exact closedCayleyBall_mono S ih

private lemma closedCayleyBall_mem_exists_iterProdSet {G : Type} [Group G] [DecidableEq G]
    (S : Finset G) : ∀ (m : ℕ) (g : G), g ∈ closedCayleyBall S m →
      ∃ k : ℕ, k ≤ m ∧ g ∈ iterProdSet S k := by
  intro m; induction m with
  | zero => intro g hg; exact ⟨0, le_rfl, hg⟩
  | succ m ih =>
      intro g hg
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hg
      obtain ⟨k, hkm, hak⟩ := ih a ha
      rcases Finset.mem_insert.mp hb with rfl | hbS
      · exact ⟨k, by omega, by simpa using hak⟩
      · exact ⟨k + 1, by omega, Finset.mem_mul.mpr ⟨a, hak, b, hbS, rfl⟩⟩

private lemma iterProdSet_subset_closedCayleyBall {G : Type} [Group G] [DecidableEq G]
    (S : Finset G) : ∀ k : ℕ, iterProdSet S k ⊆ closedCayleyBall S k := by
  intro k; induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
      intro g hg
      obtain ⟨a, ha, s, hs, rfl⟩ := Finset.mem_mul.mp hg
      exact Finset.mem_mul.mpr ⟨a, ih ha, s, Finset.mem_insert_of_mem hs, rfl⟩

private lemma closedCayleyBall_inv {G : Type} [Group G] [DecidableEq G] (S : Finset G) :
    ∀ m : ℕ, closedCayleyBall S⁻¹ m = (closedCayleyBall S m)⁻¹ := by
  intro m; induction m with
  | zero => simp [closedCayleyBall]
  | succ m ih =>
      have hAinv : insert (1 : G) S⁻¹ = (insert 1 S)⁻¹ := by
        ext g; simp [Finset.mem_inv']
      ext g
      simp only [closedCayleyBall, ih, hAinv, Finset.mem_mul, Finset.mem_inv']
      constructor
      · rintro ⟨a, ha, b, hb, hab⟩
        have hcomm : ∀ (r : ℕ) (x : G), x ∈ closedCayleyBall S r →
            ∀ y ∈ insert (1 : G) S, y * x ∈ closedCayleyBall S (r + 1) := by
          intro r; induction r with
          | zero =>
              intro x hx y hy
              rw [Finset.mem_singleton.mp hx, mul_one]
              exact Finset.mem_mul.mpr ⟨1, Finset.mem_singleton_self 1, y, hy, one_mul y⟩
          | succ r ihr =>
              intro x hx y hy
              obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hx
              have h1 := ihr u hu y hy
              exact Finset.mem_mul.mpr ⟨y * u, h1, v, hv, mul_assoc y u v⟩
        have hginv : g⁻¹ = b⁻¹ * a⁻¹ := by rw [← hab, mul_inv_rev]
        rw [hginv]
        exact Finset.mem_mul.mp (hcomm m a⁻¹ ha b⁻¹ hb)
      · intro hginv
        have hsplit : ∀ (r : ℕ) (x : G), x ∈ closedCayleyBall S (r + 1) →
            ∃ b ∈ insert (1 : G) S, ∃ a ∈ closedCayleyBall S r, b * a = x := by
          intro r; induction r with
          | zero =>
              intro x hx
              obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hx
              rw [Finset.mem_singleton.mp hu, one_mul]
              exact ⟨v, hv, 1, Finset.mem_singleton_self 1, mul_one v⟩
          | succ r ihr =>
              intro x hx
              obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hx
              obtain ⟨b, hb, a, ha, rfl⟩ := ihr u hu
              exact ⟨b, hb, a * v, Finset.mem_mul.mpr ⟨a, ha, v, hv, rfl⟩, (mul_assoc b a v).symm⟩
        obtain ⟨b, hb, a, ha, hba⟩ := hsplit m g⁻¹ (Finset.mem_mul.mpr hginv)
        refine ⟨a⁻¹, by simpa using ha, b⁻¹, by simpa using hb, ?_⟩
        have : (b * a)⁻¹ = g := by rw [hba, inv_inv]
        simpa [mul_inv_rev] using this

private lemma iterProdSet_inv_qfree {G : Type} [Group G] [DecidableEq G] {S : Finset G} {q : ℕ}
    (hfree : ∀ k : ℕ, 1 ≤ k → k ≤ q → (1 : G) ∉ iterProdSet S k) :
    ∀ k : ℕ, 1 ≤ k → k ≤ q → (1 : G) ∉ iterProdSet S⁻¹ k := by
  have hinv_eq : ∀ k : ℕ, iterProdSet S⁻¹ k = (iterProdSet S k)⁻¹ := by
    intro k; induction k with
    | zero => simp [iterProdSet]
    | succ k ih =>
        ext g; simp only [iterProdSet, ih, Finset.mem_mul, Finset.mem_inv']
        constructor
        · rintro ⟨a, ha, b, hb, hab⟩
          have hleft : ∀ (r : ℕ) (x : G), x ∈ iterProdSet S r → ∀ y ∈ S, y * x ∈ iterProdSet S (r + 1) := by
            intro r; induction r with
            | zero =>
                intro x hx y hy
                rw [Finset.mem_singleton.mp hx, mul_one]
                exact Finset.mem_mul.mpr ⟨1, Finset.mem_singleton_self 1, y, hy, one_mul y⟩
            | succ r ihr =>
                intro x hx y hy
                obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hx
                exact Finset.mem_mul.mpr ⟨y * u, ihr u hu y hy, v, hv, mul_assoc y u v⟩
          rw [← hab, mul_inv_rev]; exact Finset.mem_mul.mp (hleft k a⁻¹ ha b⁻¹ hb)
        · intro hginv
          have hsplit : ∀ (r : ℕ) (x : G), x ∈ iterProdSet S (r + 1) →
              ∃ b ∈ S, ∃ a ∈ iterProdSet S r, b * a = x := by
            intro r; induction r with
            | zero =>
                intro x hx
                obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hx
                rw [Finset.mem_singleton.mp hu, one_mul]
                exact ⟨v, hv, 1, Finset.mem_singleton_self 1, mul_one v⟩
            | succ r ihr =>
                intro x hx
                obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hx
                obtain ⟨b, hb, a, ha, rfl⟩ := ihr u hu
                exact ⟨b, hb, a * v, Finset.mem_mul.mpr ⟨a, ha, v, hv, rfl⟩, (mul_assoc b a v).symm⟩
          obtain ⟨b, hb, a, ha, hba⟩ := hsplit k g⁻¹ (Finset.mem_mul.mpr hginv)
          refine ⟨a⁻¹, by simpa using ha, b⁻¹, by simpa using hb, ?_⟩
          have : (b * a)⁻¹ = g := by rw [hba, inv_inv]
          simpa [mul_inv_rev] using this
  intro k hk1 hkq h1
  rw [hinv_eq k, Finset.mem_inv', inv_one] at h1
  exact hfree k hk1 hkq h1

private lemma outBdryG_submod_clean {G : Type} [Group G] [DecidableEq G] (A X Y : Finset G)
    (h1A : (1 : G) ∈ A) :
    (((X ∩ Y) * A) \ (X ∩ Y)).card + (((X ∪ Y) * A) \ (X ∪ Y)).card ≤
      ((X * A) \ X).card + ((Y * A) \ Y).card := by
  have hsub : ∀ W : Finset G, W ⊆ W * A := fun W w hw =>
    Finset.mem_mul.mpr ⟨w, hw, 1, h1A, mul_one w⟩
  have hU : (X ∪ Y) * A = (X * A) ∪ (Y * A) := by
    ext g; simp only [Finset.mem_mul, Finset.mem_union]
    constructor
    · rintro ⟨a, haX | haY, b, hb, rfl⟩
      · exact Or.inl ⟨a, haX, b, hb, rfl⟩
      · exact Or.inr ⟨a, haY, b, hb, rfl⟩
    · rintro (⟨a, haX, b, hb, rfl⟩ | ⟨a, haY, b, hb, rfl⟩)
      · exact ⟨a, Or.inl haX, b, hb, rfl⟩
      · exact ⟨a, Or.inr haY, b, hb, rfl⟩
  have hI : (X ∩ Y) * A ⊆ (X * A) ∩ (Y * A) := fun g hg => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hg
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_mul.mpr ⟨a, (Finset.mem_inter.mp ha).1, b, hb, rfl⟩,
       Finset.mem_mul.mpr ⟨a, (Finset.mem_inter.mp ha).2, b, hb, rfl⟩⟩
  have h1 := Finset.card_sdiff_add_card_eq_card (hsub (X ∩ Y))
  have h2 := Finset.card_sdiff_add_card_eq_card (hsub (X ∪ Y))
  have h3 := Finset.card_sdiff_add_card_eq_card (hsub X)
  have h4 := Finset.card_sdiff_add_card_eq_card (hsub Y)
  have hS := Finset.card_union_add_card_inter X Y
  have hG := Finset.card_union_add_card_inter (X * A) (Y * A)
  have hIcard := Finset.card_le_card hI
  have hUcard : ((X ∪ Y) * A).card = ((X * A) ∪ (Y * A)).card := congrArg Finset.card hU
  omega

private lemma nonabelian_cayley_ball_growth_aux :
    ∀ (n : ℕ) (G : Type) [Group G] [Fintype G] [DecidableEq G],
      Fintype.card G = n →
      ∀ (q : ℕ), 2 ≤ q → ∀ (S : Finset G),
        (∀ k : ℕ, 1 ≤ k → k ≤ q → (1 : G) ∉ iterProdSet S k) →
        (∀ m : ℕ, min m q * S.card + 1 ≤ (closedCayleyBall S m).card) ∧
        q * S.card + 1 ≤ Fintype.card G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ hcardG q hq S hfree
    by_cases hS0 : S.card = 0
    · refine ⟨fun m => by
        rw [hS0, mul_zero, zero_add]
        exact Finset.card_pos.mpr ⟨1, one_mem_closedCayleyBall S m⟩, ?_⟩
      rw [hS0, mul_zero, zero_add]
      exact Fintype.card_pos_iff.mpr ⟨1⟩
    have hd_pos : 1 ≤ S.card := Nat.pos_of_ne_zero hS0
    -- Reduce to `Subgroup.closure (S : Set G) = ⊤` via IH on the subgroup generated by `S`!
    let K : Subgroup G := Subgroup.closure (S : Set G)
    by_cases hKtop : K ≠ ⊤
    · have hKlt : Fintype.card K < n := by
        rw [← hcardG, Fintype.card_subtype]
        have hss : (Finset.univ.filter fun g : G => g ∈ K) ⊂ Finset.univ := by
          refine Finset.ssubset_univ_iff.mpr fun h => hKtop (Subgroup.ext fun g => ?_)
          simp only [Subgroup.mem_top, iff_true]
          have hg : g ∈ Finset.univ.filter (fun g : G => g ∈ K) := by rw [h]; exact Finset.mem_univ g
          exact (Finset.mem_filter.mp hg).2
        simpa [Finset.card_univ] using Finset.card_lt_card hss
      let SK : Finset K := Finset.univ.filter fun x : K => (x : G) ∈ S
      have hSK_card : SK.card = S.card := by
        refine Finset.card_bij (fun x _ => (x : G))
          (fun x hx => (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun s hs => ⟨⟨s, Subgroup.subset_closure hs⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)
      have hval_iter : ∀ (k : ℕ) (x : K), x ∈ iterProdSet SK k → (x : G) ∈ iterProdSet S k := by
        intro k; induction k with
        | zero => intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_singleton_self 1
        | succ k ihk =>
            intro x hx
            obtain ⟨a, ha, s, hs, rfl⟩ := Finset.mem_mul.mp hx
            exact Finset.mem_mul.mpr ⟨(a : G), ihk a ha, (s : G), (Finset.mem_filter.mp hs).2, rfl⟩
      have hSK_free : ∀ k : ℕ, 1 ≤ k → k ≤ q → (1 : K) ∉ iterProdSet SK k := fun k hk1 hkq h1 =>
        hfree k hk1 hkq (hval_iter k 1 h1)
      have hval_ball : ∀ (m : ℕ) (x : K), x ∈ closedCayleyBall SK m → (x : G) ∈ closedCayleyBall S m := by
        intro m; induction m with
        | zero => intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_singleton_self 1
        | succ m ihm =>
            intro x hx
            obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
            have hb' : (b : G) ∈ insert (1 : G) S := by
              rcases Finset.mem_insert.mp hb with rfl | hbS
              · exact Finset.mem_insert_self 1 S
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hbS).2
            exact Finset.mem_mul.mpr ⟨(a : G), ihm a ha, (b : G), hb', rfl⟩
      have hIH := ih (Fintype.card K) hKlt K rfl q hq SK hSK_free
      refine ⟨fun m => ?_, ?_⟩
      · have hle : (closedCayleyBall SK m).card ≤ (closedCayleyBall S m).card := by
          calc (closedCayleyBall SK m).card
              = ((closedCayleyBall SK m).image (fun x : K => (x : G))).card :=
                  (Finset.card_image_of_injective _ Subtype.val_injective).symm
            _ ≤ (closedCayleyBall S m).card := Finset.card_le_card fun g hg => by
                  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
                  exact hval_ball m x hx
        have := hIH.1 m; rw [hSK_card] at this; omega
      · have := hIH.2; rw [hSK_card] at this; omega
    push Not at hKtop
    -- Now `Subgroup.closure (S : Set G) = ⊤`!
    -- Helper: `S` and `S⁻¹` are disjoint, and `1 ∉ S`.
    have h1_not_S : (1 : G) ∉ S := fun h => hfree 1 le_rfl (by omega)
      (Finset.mem_mul.mpr ⟨1, Finset.mem_singleton_self 1, 1, h, one_mul 1⟩)
    have hdisj_S_inv : Disjoint S S⁻¹ := Finset.disjoint_left.mpr fun s hs hsinv => by
      have hs' : s⁻¹ ∈ S := Finset.mem_inv'.mp hsinv
      have h1 : (1 : G) ∈ iterProdSet S 2 :=
        Finset.mem_mul.mpr ⟨s, Finset.mem_mul.mpr ⟨1, Finset.mem_singleton_self 1, s, hs, one_mul s⟩,
          s⁻¹, hs', mul_inv_cancel s⟩
      exact hfree 2 (by omega) hq h1
    have hball_disj_Sinv : ∀ m : ℕ, m ≤ q - 1 → Disjoint (closedCayleyBall S m) S⁻¹ := fun m hm =>
      Finset.disjoint_left.mpr fun g hg hginv => by
        obtain ⟨k, hkm, hgk⟩ := closedCayleyBall_mem_exists_iterProdSet S m g hg
        have h1 : (1 : G) ∈ iterProdSet S (k + 1) :=
          Finset.mem_mul.mpr ⟨g, hgk, g⁻¹, Finset.mem_inv'.mp hginv, mul_inv_cancel g⟩
        exact hfree (k + 1) (by omega) (by omega) h1
    -- Define `A := insert 1 S`, boundary `f(T, X) = ((X * insert 1 T) \ X).card`, fragments `ℱ(T)`.
    let f : Finset G → Finset G → ℕ := fun T X => ((X * insert 1 T) \ X).card
    let Frags : Finset G → Finset (Finset G) := fun T =>
      Finset.univ.filter fun X : Finset G => X.Nonempty ∧ X * insert 1 T ≠ Finset.univ
    have hA_card : ∀ T : Finset G, (1 : G) ∉ T → (insert 1 T).card = T.card + 1 := fun T h1 =>
      Finset.card_insert_of_notMem h1
    have h1_not_Sinv : (1 : G) ∉ S⁻¹ := by simp [Finset.mem_inv', h1_not_S]
    have hsing_mem : ∀ T : Finset G, (1 : G) ∉ T → Disjoint T T⁻¹ → T.card = S.card →
        ({1} : Finset G) ∈ Frags T := fun T h1T hdisjT hcardT => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty 1, ?_⟩
      intro heq
      have h1 : (insert (1 : G) T).card = Fintype.card G := by
        have : ({1} : Finset G) * insert 1 T = insert 1 T := by ext g; simp [Finset.mem_mul, eq_comm]
        rw [← this, heq, Finset.card_univ]
      have hle : (insert (1 : G) T).card + T⁻¹.card ≤ Fintype.card G := by
        have hdisj' : Disjoint (insert (1 : G) T) T⁻¹ := by
          rw [Finset.disjoint_insert_left]
          exact ⟨by simp [Finset.mem_inv', h1T], hdisjT⟩
        rw [← Finset.card_union_of_disjoint hdisj']
        exact Finset.card_le_univ _
      have hTinv : T⁻¹.card = S.card := by rw [Finset.card_inv, hcardT]
      omega
    have hFrags_ne : (Frags S).Nonempty := ⟨{1}, hsing_mem S h1_not_S hdisj_S_inv rfl⟩
    have hFrags_inv_ne : (Frags S⁻¹).Nonempty :=
      ⟨{1}, hsing_mem S⁻¹ h1_not_Sinv (by simpa [inv_inv] using hdisj_S_inv.symm) (Finset.card_inv S)⟩
    -- Prove a helper that works for ANY `T` with `Subgroup.closure T = ⊤` and `QFree(q)` once `κ(T)` is given:
    have hdual : ∀ (T : Finset G) (X : Finset G), X ∈ Frags T →
        (Finset.univ \ (X * insert 1 T)) ∈ Frags T⁻¹ ∧
        f T⁻¹ (Finset.univ \ (X * insert 1 T)) ≤ f T X := fun T X hX => by
      obtain ⟨hXne, hXAne⟩ := (Finset.mem_filter.mp hX).2
      let X' : Finset G := Finset.univ \ (X * insert 1 T)
      have hX'ne : X'.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hXAne
        ext g; simp only [Finset.mem_univ, iff_true]
        by_contra hnot
        have : g ∈ X' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hnot⟩
        rw [hemp] at this; exact Finset.notMem_empty g this
      have hX'_disj : Disjoint (X' * insert 1 T⁻¹) X := Finset.disjoint_left.mpr fun g hg hgX => by
        obtain ⟨x', hx', b, hb, rfl⟩ := Finset.mem_mul.mp hg
        have hb' : b⁻¹ ∈ insert (1 : G) T := by
          rcases Finset.mem_insert.mp hb with rfl | hbT
          · simp
          · exact Finset.mem_insert_of_mem (Finset.mem_inv'.mp hbT)
        have : x' ∈ X * insert 1 T :=
          Finset.mem_mul.mpr ⟨x' * b, hgX, b⁻¹, hb', by simp [mul_assoc]⟩
        exact (Finset.mem_sdiff.mp hx').2 this
      have hX'A_ne : X' * insert 1 T⁻¹ ≠ Finset.univ := fun heq => by
        obtain ⟨x0, hx0⟩ := hXne
        exact Finset.disjoint_left.mp hX'_disj (by rw [heq]; exact Finset.mem_univ x0) hx0
      have hsub_bdry : (X' * insert 1 T⁻¹) \ X' ⊆ (X * insert 1 T) \ X := fun g hg => by
        obtain ⟨hg1, hg2⟩ := Finset.mem_sdiff.mp hg
        refine Finset.mem_sdiff.mpr ⟨?_, Finset.disjoint_left.mp hX'_disj hg1⟩
        by_contra hnot
        exact hg2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hnot⟩)
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX'ne, hX'A_ne⟩, Finset.card_le_card hsub_bdry⟩
    -- Define `κ := min_{X ∈ Frags S} f S X`.
    obtain ⟨X0, hX0_mem, hX0_min⟩ := Finset.exists_min_image (Frags S) (f S) hFrags_ne
    let κ : ℕ := f S X0
    have hκ_le : ∀ X ∈ Frags S, κ ≤ f S X := fun X hX => hX0_min X hX
    have hκ_le_inv : ∀ Y ∈ Frags S⁻¹, κ ≤ f S⁻¹ Y := fun Y hY => by
      have hd := hdual S⁻¹ Y hY
      rw [inv_inv] at hd
      exact (hκ_le _ hd.1).trans hd.2
    have hκ_le_d : κ ≤ S.card := by
      have h1 := hκ_le {1} (hsing_mem S h1_not_S hdisj_S_inv rfl)
      have heq : f S {1} = S.card := by
        dsimp [f]
        have : (({1} : Finset G) * insert 1 S) \ {1} = S := by
          ext g; simp only [Finset.mem_sdiff, Finset.mem_mul, Finset.mem_singleton,
            Finset.mem_insert, exists_eq_left, one_mul, exists_eq_right]
          constructor
          · rintro ⟨rfl | hg, hne⟩; exact absurd rfl hne; exact hg
          · intro hg; exact ⟨Or.inr hg, fun h => h1_not_S (h ▸ hg)⟩
        rw [this]
      omega
    -- Also `1 ≤ κ` because `Subgroup.closure S = ⊤`!
    have hf_pos : ∀ (T : Finset G), Subgroup.closure (T : Set G) = ⊤ →
        ∀ X ∈ Frags T, 1 ≤ f T X := fun T hTtop X hX => by
      obtain ⟨⟨x0, hx0⟩, hXAne⟩ := (Finset.mem_filter.mp hX).2
      by_contra h0
      dsimp [f] at h0
      have hzero : (X * insert 1 T) \ X = ∅ := Finset.card_eq_zero.mp (by omega)
      have hclosed : ∀ x ∈ X, ∀ t ∈ T, x * t ∈ X := fun x hx t ht => by
        by_contra hnot
        have : x * t ∈ (X * insert 1 T) \ X :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_mul.mpr ⟨x, hx, t, Finset.mem_insert_of_mem ht, rfl⟩, hnot⟩
        rw [hzero] at this; exact Finset.notMem_empty _ this
      have hclosed_inv : ∀ x ∈ X, ∀ t ∈ T, x * t⁻¹ ∈ X := fun x hx t ht => by
        have hord : 0 < orderOf t := orderOf_pos t
        have hpow : ∀ r : ℕ, x * t ^ r ∈ X := fun r => by
          induction r with
          | zero => simpa using hx
          | succ r ihr => rw [pow_succ, ← mul_assoc]; exact hclosed _ ihr t ht
        have heq : t⁻¹ = t ^ (orderOf t - 1) := by
          have := pow_orderOf_eq_one t
          have h1 : t * t ^ (orderOf t - 1) = 1 := by
            rw [← pow_succ', Nat.sub_add_cancel hord, this]
          exact eq_inv_of_mul_eq_one_right h1 |>.symm
        rw [heq]; exact hpow (orderOf t - 1)
      have hsub_K : ∀ g : G, g ∈ Subgroup.closure (T : Set G) → ∀ x ∈ X, x * g ∈ X := fun g hg => by
        induction hg using Subgroup.closure_induction with
        | mem t ht => exact fun x hx => hclosed x hx t ht
        | one => exact fun x hx => by simpa using hx
        | mul a b _ _ iha ihb => exact fun x hx => by rw [← mul_assoc]; exact ihb _ (iha x hx)
        | inv a ha iha =>
            -- Use finite order again: `a⁻¹ = a ^ (orderOf a - 1)`!
            intro x hx
            have hord : 0 < orderOf a := orderOf_pos a
            have hpow : ∀ r : ℕ, x * a ^ r ∈ X := fun r => by
              induction r with
              | zero => simpa using hx
              | succ r ihr => rw [pow_succ, ← mul_assoc]; exact iha _ ihr
            have heq : a⁻¹ = a ^ (orderOf a - 1) := by
              have h1 : a * a ^ (orderOf a - 1) = 1 := by
                rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one a]
              exact (eq_inv_of_mul_eq_one_right h1).symm
            rw [heq]; exact hpow (orderOf a - 1)
      have hXuniv : X = Finset.univ := by
        ext g; simp only [Finset.mem_univ, iff_true]
        have hg : x0⁻¹ * g ∈ Subgroup.closure (T : Set G) := by rw [hTtop]; trivial
        simpa [mul_assoc] using hsub_K (x0⁻¹ * g) hg x0 hx0
      apply hXAne
      ext g; simp only [Finset.mem_univ, iff_true]
      exact Finset.mem_mul.mpr ⟨g, by rw [hXuniv]; exact Finset.mem_univ g, 1, Finset.mem_insert_self 1 T, mul_one g⟩
    have hκ_pos : 1 ≤ κ := hf_pos S hKtop X0 hX0_mem
    -- Case 1: `κ = S.card`!
    by_cases hκ_eq : κ = S.card
    · have hstep_grow : ∀ X : Finset G, X.Nonempty → X * insert 1 S ≠ Finset.univ →
          X.card + S.card ≤ (X * insert 1 S).card := fun X hXne hXAne => by
        have hmem : X ∈ Frags S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXne, hXAne⟩
        have hsub : X ⊆ X * insert 1 S := fun x hx =>
          Finset.mem_mul.mpr ⟨x, hx, 1, Finset.mem_insert_self 1 S, mul_one x⟩
        have hcard := Finset.card_sdiff_add_card_eq_card hsub
        have hfk := hκ_le X hmem
        dsimp [f] at hfk; omega
      have hgrow_le : ∀ m : ℕ, m ≤ q - 1 → m * S.card + 1 ≤ (closedCayleyBall S m).card := by
        intro m; induction m with
        | zero => intro _; simp [closedCayleyBall]
        | succ m ihm =>
            intro hm
            have hne : (closedCayleyBall S m).Nonempty := ⟨1, one_mem_closedCayleyBall S m⟩
            have hnot_univ : closedCayleyBall S (m + 1) ≠ Finset.univ := fun heq => by
              obtain ⟨s, hs⟩ := Finset.card_pos.mp hd_pos
              have hsinv : s⁻¹ ∈ S⁻¹ := Finset.mem_inv'.mpr (by simpa using hs)
              exact Finset.disjoint_left.mp (hball_disj_Sinv (m + 1) hm)
                (by rw [heq]; exact Finset.mem_univ _) hsinv
            have h1 := hstep_grow (closedCayleyBall S m) hne hnot_univ
            have h2 := ihm (by omega)
            change (closedCayleyBall S m).card + S.card ≤ (closedCayleyBall S (m + 1)).card at h1
            have : (m + 1) * S.card = m * S.card + S.card := by ring
            omega
      have hG_ge : q * S.card + 1 ≤ Fintype.card G := by
        have hdisj := hball_disj_Sinv (q - 1) le_rfl
        have hle := Finset.card_le_univ (closedCayleyBall S (q - 1) ∪ S⁻¹)
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_inv] at hle
        have hqm1 := hgrow_le (q - 1) le_rfl
        have : (q - 1) * S.card + S.card = q * S.card := by
          calc (q - 1) * S.card + S.card = ((q - 1) + 1) * S.card := by ring
            _ = q * S.card := by rw [Nat.sub_add_cancel (by omega)]
        omega
      refine ⟨fun m => ?_, hG_ge⟩
      by_cases hmq : m ≤ q - 1
      · rw [min_eq_left (by omega : m ≤ q)]; exact hgrow_le m hmq
      · have hq_ball : q * S.card + 1 ≤ (closedCayleyBall S q).card := by
          have hballq : closedCayleyBall S q = closedCayleyBall S (q - 1) * insert 1 S := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega]
            rfl
          by_cases huniv : closedCayleyBall S (q - 1) * insert 1 S = Finset.univ
          · rw [hballq, huniv, Finset.card_univ]; exact hG_ge
          · have h1 := hstep_grow (closedCayleyBall S (q - 1)) ⟨1, one_mem_closedCayleyBall S (q - 1)⟩ huniv
            rw [← hballq] at h1
            have hqm1 := hgrow_le (q - 1) le_rfl
            have : (q - 1) * S.card + S.card = q * S.card := by
              calc (q - 1) * S.card + S.card = ((q - 1) + 1) * S.card := by ring
                _ = q * S.card := by rw [Nat.sub_add_cancel (by omega)]
            omega
        rw [min_eq_right (by omega : q ≤ m)]
        exact hq_ball.trans (Finset.card_le_card (closedCayleyBall_mono_le S (by omega : q ≤ m)))
    -- Case 2: `κ ≤ S.card - 1`!
    have hκ_lt : κ < S.card := Nat.lt_of_le_of_ne hκ_le_d hκ_eq
    -- Prove Case 2 given ANY `T` (either `S` or `S⁻¹`) that owns a minimum-size boundary-`κ` fragment!
    have hcase2 : ∀ (T : Finset G),
        T.card = S.card →
        (∀ k : ℕ, 1 ≤ k → k ≤ q → (1 : G) ∉ iterProdSet T k) →
        Subgroup.closure (T : Set G) = ⊤ →
        (∀ X ∈ Frags T, κ ≤ f T X) →
        (∃ H ∈ Frags T, f T H = κ ∧
          (∀ X ∈ Frags T, f T X = κ → H.card ≤ X.card) ∧
          2 * H.card + κ ≤ Fintype.card G) →
        (∀ m : ℕ, min m q * T.card + 1 ≤ (closedCayleyBall T m).card) ∧
        q * T.card + 1 ≤ Fintype.card G := by
      intro T hTcard hTfree hTtop hTκ ⟨H0, hH0_mem, hH0_f, hH0_min, hH0_half⟩
      have h1T : (1 : G) ∉ T := fun h => hTfree 1 le_rfl (by omega)
        (Finset.mem_mul.mpr ⟨1, Finset.mem_singleton_self 1, 1, h, one_mul 1⟩)
      have hTball_disj : ∀ m : ℕ, m ≤ q - 1 → Disjoint (closedCayleyBall T m) T⁻¹ := fun m hm =>
        Finset.disjoint_left.mpr fun g hg hginv => by
          obtain ⟨k, hkm, hgk⟩ := closedCayleyBall_mem_exists_iterProdSet T m g hg
          exact hTfree (k + 1) (by omega) (by omega)
            (Finset.mem_mul.mpr ⟨g, hgk, g⁻¹, Finset.mem_inv'.mp hginv, mul_inv_cancel g⟩)
      -- Translate `H0` on the left so `1 ∈ H`.
      obtain ⟨h0, hh0⟩ := (Finset.mem_filter.mp hH0_mem).2.1
      let H : Finset G := H0.image (h0⁻¹ * ·)
      have hmul_left_comm : ∀ (a : G) (X U : Finset G),
          (X.image (a * ·)) * U = (X * U).image (a * ·) := fun a X U => by
        ext g; simp only [Finset.mem_mul, Finset.mem_image]
        constructor
        · rintro ⟨x, ⟨x0, hx0, rfl⟩, u, hu, rfl⟩
          exact ⟨x0 * u, ⟨x0, hx0, u, hu, rfl⟩, (mul_assoc a x0 u).symm⟩
        · rintro ⟨y, ⟨x0, hx0, u, hu, rfl⟩, rfl⟩
          exact ⟨a * x0, ⟨x0, hx0, rfl⟩, u, hu, mul_assoc a x0 u⟩
      have hleft_card : ∀ (a : G) (X : Finset G), (X.image (a * ·)).card = X.card := fun a X =>
        Finset.card_image_of_injective X (mul_right_injective a)
      have hleft_f : ∀ (a : G) (X : Finset G), f T (X.image (a * ·)) = f T X := fun a X => by
        dsimp [f]
        have heq : ((X.image (a * ·)) * insert 1 T) \ X.image (a * ·) =
            ((X * insert 1 T) \ X).image (a * ·) := by
          rw [hmul_left_comm]
          ext g; simp only [Finset.mem_sdiff, Finset.mem_image]
          constructor
          · rintro ⟨⟨x, hx, rfl⟩, hnot⟩
            exact ⟨x, ⟨hx, fun hxX => hnot ⟨x, hxX, rfl⟩⟩, rfl⟩
          · rintro ⟨x, ⟨hx, hxnot⟩, rfl⟩
            exact ⟨⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => hxnot ((mul_right_injective a hyx) ▸ hy)⟩
        rw [heq, hleft_card]
      have hleft_mem : ∀ (a : G) (X : Finset G), X ∈ Frags T → X.image (a * ·) ∈ Frags T := fun a X hX => by
        obtain ⟨hXne, hXAne⟩ := (Finset.mem_filter.mp hX).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXne.image _, ?_⟩
        rw [hmul_left_comm]
        intro heq
        apply hXAne
        have h1 : (X * insert 1 T).card = Fintype.card G := by
          rw [← hleft_card a, heq, Finset.card_univ]
        exact Finset.eq_univ_of_card _ h1
      have h1_in_H : (1 : G) ∈ H := Finset.mem_image.mpr ⟨h0, hh0, inv_mul_cancel h0⟩
      have hH_mem : H ∈ Frags T := hleft_mem h0⁻¹ H0 hH0_mem
      have hH_f : f T H = κ := by rw [hleft_f, hH0_f]
      have hH_card : H.card = H0.card := hleft_card h0⁻¹ H0
      have hH_min : ∀ X ∈ Frags T, f T X = κ → H.card ≤ X.card := fun X hX hfX => by
        rw [hH_card]; exact hH0_min X hX hfX
      have hH_half : 2 * H.card + κ ≤ Fintype.card G := by rw [hH_card]; exact hH0_half
      -- Submodularity proves `h • H = H` for every `h ∈ H`, hence `H` is a subgroup!
      have hH_mul_closed : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H := by
        intro a ha b hb
        let Ha : Finset G := H.image (a * ·)
        have hHa_eq : Ha = H := by
          by_contra hne
          have hI_ne : (Ha ∩ H).Nonempty := ⟨a, Finset.mem_inter.mpr
            ⟨Finset.mem_image.mpr ⟨1, h1_in_H, mul_one a⟩, ha⟩⟩
          have hI_lt : (Ha ∩ H).card < H.card := by
            have hle : (Ha ∩ H).card ≤ H.card := Finset.card_le_card Finset.inter_subset_right
            refine Nat.lt_of_le_of_ne hle fun heq => hne ?_
            have hsub1 : H ⊆ Ha := by
              have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right heq.ge
              rw [← h1]; exact Finset.inter_subset_left
            exact (Finset.eq_of_subset_of_card_le hsub1 (hleft_card a H).le).symm
          have hI_mem : Ha ∩ H ∈ Frags T := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI_ne, ?_⟩
            intro heq
            have hsub : (Ha ∩ H) * insert 1 T ⊆ H * insert 1 T := fun g hg => by
              obtain ⟨x, hx, u, hu, rfl⟩ := Finset.mem_mul.mp hg
              exact Finset.mem_mul.mpr ⟨x, (Finset.mem_inter.mp hx).2, u, hu, rfl⟩
            exact (Finset.mem_filter.mp hH_mem).2.2
              (Finset.eq_univ_iff_forall.mpr fun g => hsub (by rw [heq]; exact Finset.mem_univ g))
          have hI_f_gt : κ + 1 ≤ f T (Ha ∩ H) := by
            have hge := hTκ (Ha ∩ H) hI_mem
            by_contra hlt
            have heq : f T (Ha ∩ H) = κ := by omega
            have := hH_min (Ha ∩ H) hI_mem heq; omega
          have hsubmod := outBdryG_submod_clean (insert 1 T) Ha H (Finset.mem_insert_self 1 T)
          have hHa_f : f T Ha = κ := by rw [hleft_f, hH_f]
          have hU_f_lt : f T (Ha ∪ H) ≤ κ - 1 := by dsimp [f] at hI_f_gt hHa_f hH_f ⊢; omega
          have hU_card : (Ha ∪ H).card ≤ 2 * H.card - 1 := by
            have h1 := Finset.card_union_add_card_inter Ha H
            have h2 : Ha.card = H.card := hleft_card a H
            have h3 : 1 ≤ (Ha ∩ H).card := Finset.card_pos.mpr hI_ne
            omega
          have hU_sub : Ha ∪ H ⊆ (Ha ∪ H) * insert 1 T := fun x hx =>
            Finset.mem_mul.mpr ⟨x, hx, 1, Finset.mem_insert_self 1 T, mul_one x⟩
          have hUA_card : ((Ha ∪ H) * insert 1 T).card = (Ha ∪ H).card + f T (Ha ∪ H) := by
            have := Finset.card_sdiff_add_card_eq_card hU_sub; dsimp [f]; omega
          have hU_mem : Ha ∪ H ∈ Frags T := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI_ne.mono Finset.inter_subset_union, ?_⟩
            intro heq
            have : ((Ha ∪ H) * insert 1 T).card = Fintype.card G := by rw [heq, Finset.card_univ]
            omega
          have := hTκ (Ha ∪ H) hU_mem; omega
        rw [← hHa_eq]
        exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
      have hH_inv_closed : ∀ a ∈ H, a⁻¹ ∈ H := fun a ha => by
        have hord : 0 < orderOf a := orderOf_pos a
        have hpow : ∀ r : ℕ, a ^ r ∈ H := fun r => by
          induction r with
          | zero => simpa using h1_in_H
          | succ r ihr => rw [pow_succ]; exact hH_mul_closed _ ihr a ha
        have heq : a⁻¹ = a ^ (orderOf a - 1) := by
          have h1 : a * a ^ (orderOf a - 1) = 1 := by
            rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one a]
          exact (eq_inv_of_mul_eq_one_right h1).symm
        rw [heq]; exact hpow (orderOf a - 1)
      let Hsub : Subgroup G :=
        { carrier := (H : Set G)
          one_mem' := h1_in_H
          mul_mem' := fun ha hb => hH_mul_closed _ ha _ hb
          inv_mem' := fun ha => hH_inv_closed _ ha }
      have hHsub_card : Fintype.card Hsub = H.card := by
        rw [Fintype.card_subtype]
        have heq : (Finset.univ.filter fun g : G => g ∈ Hsub) = H := by
          ext g; simp [Hsub]
        rw [heq]
      have hH_lt_G : H.card < Fintype.card G := by omega
      -- Split `T` into `TH = T ∩ H` (`d0`) and `T1 = T \ H`.
      let TH : Finset G := T ∩ H
      let T1 : Finset G := T \ H
      let d0 : ℕ := TH.card
      have hT_split : T.card = d0 + T1.card := by
        have hsp := Finset.card_sdiff_add_card_inter T H
        dsimp [d0, TH, T1]; omega
      have hT1_ne : T1.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hTsubH : (T : Set G) ⊆ Hsub := fun t ht => by
          by_contra hnot
          have : t ∈ T1 := Finset.mem_sdiff.mpr ⟨ht, hnot⟩
          rw [hemp] at this; exact Finset.notMem_empty t this
        have htop_le : (⊤ : Subgroup G) ≤ Hsub := by
          rw [← hTtop]; exact (Subgroup.closure_le Hsub).mpr hTsubH
        have hHun : H = Finset.univ := by
          ext g; simp only [Finset.mem_univ, iff_true]; exact htop_le trivial
        rw [hHun, Finset.card_univ] at hH_lt_G; omega
      -- Coset decomposition of `H * T1 = H * insert 1 T \ H`:
      have hHT_eq : (H * insert 1 T) \ H = H * T1 := by
        ext g; simp only [Finset.mem_sdiff, Finset.mem_mul, Finset.mem_insert]
        constructor
        · rintro ⟨⟨h, hh, a, rfl | haT, rfl⟩, hgnot⟩
          · exact absurd (by simpa using hh) hgnot
          · refine ⟨h, hh, a, Finset.mem_sdiff.mpr ⟨haT, fun haH => hgnot (hH_mul_closed h hh a haH)⟩, rfl⟩
        · rintro ⟨h, hh, s, hs, rfl⟩
          obtain ⟨hsT, hsnotH⟩ := Finset.mem_sdiff.mp hs
          refine ⟨⟨h, hh, s, Or.inr hsT, rfl⟩, fun hmul => hsnotH ?_⟩
          have : h⁻¹ * (h * s) ∈ H := hH_mul_closed h⁻¹ (hH_inv_closed h hh) (h * s) hmul
          simpa using this
      let Cosets : Finset (Finset G) := T1.image fun s => H.image (· * s)
      have hcos_card : ∀ c ∈ Cosets, c.card = H.card := fun c hc => by
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
        exact Finset.card_image_of_injective H (mul_left_injective s)
      have hcos_disj : (Cosets : Set (Finset G)).PairwiseDisjoint id := by
        intro c1 hc1 c2 hc2 hne
        obtain ⟨s1, _, rfl⟩ := Finset.mem_image.mp hc1
        obtain ⟨s2, _, rfl⟩ := Finset.mem_image.mp hc2
        refine Finset.disjoint_left.mpr fun g hg1 hg2 => hne ?_
        obtain ⟨h1, hh1, rfl⟩ := Finset.mem_image.mp hg1
        obtain ⟨h2, hh2, heq⟩ := Finset.mem_image.mp hg2
        ext x; simp only [Finset.mem_image]
        constructor
        · rintro ⟨h, hh, rfl⟩
          refine ⟨h * h1⁻¹ * h2, hH_mul_closed _ (hH_mul_closed h hh h1⁻¹ (hH_inv_closed h1 hh1)) h2 hh2, ?_⟩
          calc (h * h1⁻¹ * h2) * s2 = h * h1⁻¹ * (h2 * s2) := by group
            _ = h * h1⁻¹ * (h1 * s1) := by rw [heq]
            _ = h * s1 := by group
        · rintro ⟨h, hh, rfl⟩
          refine ⟨h * h2⁻¹ * h1, hH_mul_closed _ (hH_mul_closed h hh h2⁻¹ (hH_inv_closed h2 hh2)) h1 hh1, ?_⟩
          calc (h * h2⁻¹ * h1) * s1 = h * h2⁻¹ * (h1 * s1) := by group
            _ = h * h2⁻¹ * (h2 * s2) := by rw [← heq]
            _ = h * s2 := by group
      have hbiU : Cosets.biUnion id = H * T1 := by
        ext g; simp only [Finset.mem_biUnion, id_eq, Finset.mem_mul]
        constructor
        · rintro ⟨c, hc, hgc⟩
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hgc
          exact ⟨h, hh, s, hs, rfl⟩
        · rintro ⟨h, hh, s, hs, rfl⟩
          exact ⟨H.image (· * s), Finset.mem_image.mpr ⟨s, hs, rfl⟩, Finset.mem_image.mpr ⟨h, hh, rfl⟩⟩
      let t : ℕ := Cosets.card
      have ht_pos : 1 ≤ t := Finset.card_pos.mpr (hT1_ne.image _)
      have hκ_eq_tH : κ = t * H.card := by
        have h1 : κ = (H * T1).card := by rw [← hH_f]; dsimp [f]; rw [hHT_eq]
        rw [h1, ← hbiU, Finset.card_biUnion hcos_disj]
        calc ∑ c ∈ Cosets, c.card = ∑ _c ∈ Cosets, H.card := Finset.sum_congr rfl hcos_card
          _ = t * H.card := by simp [t]
      -- Non-Abelian Pigeonhole Coset Filling: `H * T1 ⊆ (insert 1 TH) * T1 ⊆ (insert 1 T)^2`!
      have hfill : H * T1 ⊆ closedCayleyBall T 2 := by
        intro g hg
        obtain ⟨h, hh, s, hs, rfl⟩ := Finset.mem_mul.mp hg
        let cs : Finset G := H.image (· * s)
        have hcs_mem : cs ∈ Cosets := Finset.mem_image.mpr ⟨s, hs, rfl⟩
        have hT1_sub : T1 ⊆ Cosets.biUnion id := fun r hr => by
          rw [hbiU]; exact Finset.mem_mul.mpr ⟨1, h1_in_H, r, hr, one_mul r⟩
        have hT1_sum : T1.card = ∑ c ∈ Cosets, (T1 ∩ c).card := by
          have h1 : T1 = Cosets.biUnion (fun c => T1 ∩ c) := by
            ext r; simp only [Finset.mem_biUnion, Finset.mem_inter]
            constructor
            · intro hr
              obtain ⟨c, hc, hrc⟩ := Finset.mem_biUnion.mp (hT1_sub hr)
              exact ⟨c, hc, hr, hrc⟩
            · rintro ⟨_, _, hr, _⟩; exact hr
          have hdisj' : (Cosets : Set (Finset G)).PairwiseDisjoint (fun c => T1 ∩ c) :=
            fun c1 hc1 c2 hc2 hne =>
              (hcos_disj hc1 hc2 hne).mono Finset.inter_subset_right Finset.inter_subset_right
          conv_lhs => rw [h1]
          exact Finset.card_biUnion hdisj'
        have hrest_le : ∑ c ∈ Cosets.erase cs, (T1 ∩ c).card ≤ (t - 1) * H.card := by
          calc ∑ c ∈ Cosets.erase cs, (T1 ∩ c).card
              ≤ ∑ c ∈ Cosets.erase cs, c.card := Finset.sum_le_sum fun c _ =>
                  Finset.card_le_card Finset.inter_subset_right
            _ = ∑ _c ∈ Cosets.erase cs, H.card := Finset.sum_congr rfl fun c hc =>
                  hcos_card c (Finset.mem_of_mem_erase hc)
            _ = (t - 1) * H.card := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem hcs_mem, smul_eq_mul]
        have hT1_split : T1.card = (T1 ∩ cs).card + ∑ c ∈ Cosets.erase cs, (T1 ∩ c).card := by
          rw [hT1_sum, ← Finset.add_sum_erase Cosets (fun c => (T1 ∩ c).card) hcs_mem]
        have hcs_ge : H.card + 1 ≤ (T1 ∩ cs).card + d0 := by
          have hmul : (t - 1) * H.card + H.card = t * H.card := by
            calc (t - 1) * H.card + H.card = ((t - 1) + 1) * H.card := by ring
              _ = t * H.card := by rw [Nat.sub_add_cancel ht_pos]
          omega
        let Img : Finset G := (T1 ∩ cs).image (fun r => h * s * r⁻¹)
        have hImg_sub : Img ⊆ H := fun x hx => by
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨h', hh', rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hr).2
          have : h * s * (h' * s)⁻¹ = h * h'⁻¹ := by group
          rw [this]; exact hH_mul_closed h hh h'⁻¹ (hH_inv_closed h' hh')
        have hImg_card : Img.card = (T1 ∩ cs).card :=
          Finset.card_image_of_injective _ fun r1 r2 heq => by
            have := mul_left_cancel heq; exact inv_injective this
        let AH : Finset G := insert 1 TH
        have hAH_sub : AH ⊆ H := Finset.insert_subset h1_in_H Finset.inter_subset_right
        have hAH_card : AH.card = d0 + 1 := Finset.card_insert_of_notMem (fun h => h1T (Finset.mem_inter.mp h).1)
        have hinter_ne : (AH ∩ Img).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hdisj : Disjoint AH Img := Finset.disjoint_iff_inter_eq_empty.mpr hemp
          have hle : (AH ∪ Img).card ≤ H.card := Finset.card_le_card (Finset.union_subset hAH_sub hImg_sub)
          rw [Finset.card_union_of_disjoint hdisj, hAH_card, hImg_card] at hle
          omega
        obtain ⟨a, ha⟩ := hinter_ne
        obtain ⟨haAH, haImg⟩ := Finset.mem_inter.mp ha
        obtain ⟨r, hr, har⟩ := Finset.mem_image.mp haImg
        have har_eq : a * r = h * s := by rw [← har]; group
        have haA : a ∈ insert (1 : G) T := by
          rcases Finset.mem_insert.mp haAH with rfl | haTH
          · exact Finset.mem_insert_self 1 T
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp haTH).1
        have hrA : r ∈ insert (1 : G) T := Finset.mem_insert_of_mem (Finset.mem_sdiff.mp (Finset.mem_inter.mp hr).1).1
        rw [← har_eq]
        exact Finset.mem_mul.mpr ⟨a, Finset.mem_mul.mpr ⟨1, Finset.mem_singleton_self 1, a, haA, one_mul a⟩,
          r, hrA, rfl⟩
      -- Apply IH to the strictly smaller subgroup `Hsub`!
      let TH_sub : Finset Hsub := Finset.univ.filter fun x : Hsub => (x : G) ∈ TH
      have hTH_card : TH_sub.card = d0 := by
        refine Finset.card_bij (fun x _ => (x : G))
          (fun x hx => (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun s hs => ⟨⟨s, (Finset.mem_inter.mp hs).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)
      have hTH_val_iter : ∀ (k : ℕ) (x : Hsub), x ∈ iterProdSet TH_sub k → (x : G) ∈ iterProdSet T k := by
        intro k; induction k with
        | zero => intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_singleton_self 1
        | succ k ihk =>
            intro x hx
            obtain ⟨a, ha, s, hs, rfl⟩ := Finset.mem_mul.mp hx
            exact Finset.mem_mul.mpr ⟨(a : G), ihk a ha, (s : G),
              (Finset.mem_inter.mp (Finset.mem_filter.mp hs).2).1, rfl⟩
      have hTH_free : ∀ k : ℕ, 1 ≤ k → k ≤ q → (1 : Hsub) ∉ iterProdSet TH_sub k := fun k hk1 hkq h1 =>
        hTfree k hk1 hkq (hTH_val_iter k 1 h1)
      have hTH_val_ball : ∀ (m : ℕ) (x : Hsub), x ∈ closedCayleyBall TH_sub m →
          (x : G) ∈ closedCayleyBall T m ∩ H := by
        intro m; induction m with
        | zero =>
            intro x hx; rw [Finset.mem_singleton.mp hx]
            exact Finset.mem_inter.mpr ⟨one_mem_closedCayleyBall T 0, h1_in_H⟩
        | succ m ihm =>
            intro x hx
            obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
            have ha' := ihm a ha
            have hb' : (b : G) ∈ insert (1 : G) T := by
              rcases Finset.mem_insert.mp hb with rfl | hbTH
              · exact Finset.mem_insert_self 1 T
              · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp (Finset.mem_filter.mp hbTH).2).1
            exact Finset.mem_inter.mpr
              ⟨Finset.mem_mul.mpr ⟨(a : G), (Finset.mem_inter.mp ha').1, (b : G), hb', rfl⟩,
               hH_mul_closed (a : G) (Finset.mem_inter.mp ha').2 (b : G) b.2⟩
      have hIH_H := ih (Fintype.card Hsub) (by omega) Hsub rfl q hq TH_sub hTH_free
      have hball_in_H : ∀ m : ℕ, min m q * d0 + 1 ≤ (closedCayleyBall T m ∩ H).card := fun m => by
        have hle : (closedCayleyBall TH_sub m).card ≤ (closedCayleyBall T m ∩ H).card := by
          calc (closedCayleyBall TH_sub m).card
              = ((closedCayleyBall TH_sub m).image (fun x : Hsub => (x : G))).card :=
                  (Finset.card_image_of_injective _ Subtype.val_injective).symm
            _ ≤ (closedCayleyBall T m ∩ H).card := Finset.card_le_card fun g hg => by
                  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
                  exact hTH_val_ball m x hx
        have := hIH_H.1 m; rw [hTH_card] at this; omega
      have hH_ge_qd0 : q * d0 + 1 ≤ H.card := by
        have := hIH_H.2; rw [hTH_card, hHsub_card] at this; omega
      -- Track `Y m := H ∪ closedCayleyBall T m`.
      let Y : ℕ → Finset G := fun m => H ∪ closedCayleyBall T m
      have hY_step_sub : ∀ m : ℕ, 1 ≤ m → Y m * insert 1 T ⊆ Y (m + 1) := fun m hm g hg => by
        obtain ⟨x, hx, a, ha, rfl⟩ := Finset.mem_mul.mp hg
        rcases Finset.mem_union.mp hx with hxH | hxB
        · rcases Finset.mem_insert.mp ha with rfl | haT
          · exact Finset.mem_union_left _ (by simpa using hxH)
          · by_cases haH : a ∈ H
            · exact Finset.mem_union_left _ (hH_mul_closed x hxH a haH)
            · have h2 : x * a ∈ closedCayleyBall T 2 :=
                hfill (Finset.mem_mul.mpr ⟨x, hxH, a, Finset.mem_sdiff.mpr ⟨haT, haH⟩, rfl⟩)
              exact Finset.mem_union_right _ (closedCayleyBall_mono_le T (by omega : 2 ≤ m + 1) h2)
        · exact Finset.mem_union_right _ (Finset.mem_mul.mpr ⟨x, hxB, a, ha, rfl⟩)
      have hY_disj_T1inv : ∀ m : ℕ, m ≤ q - 1 → Disjoint (Y m) T1⁻¹ := fun m hm =>
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_left.mpr fun g hgH hginv =>
              (Finset.mem_sdiff.mp (Finset.mem_inv'.mp hginv)).2 (hH_inv_closed g hgH),
           (hTball_disj m hm).mono_right (Finset.inv_subset_inv Finset.sdiff_subset)⟩
      have hY_growth : ∀ m : ℕ, 1 ≤ m → m ≤ q - 1 →
          H.card + T1.card + (m - 1) * κ ≤ (Y m).card := by
        intro m hm1 hmq
        induction m with
        | zero => omega
        | succ m ihm =>
            by_cases hm0 : m = 0
            · subst hm0
              have hY1 : Y 1 = H ∪ T1 := by
                ext g; simp only [Y, closedCayleyBall, T1, Finset.mem_union, Finset.mem_mul,
                  Finset.mem_singleton, Finset.mem_insert, exists_eq_left, exists_eq_right, one_mul, Finset.mem_sdiff]
                constructor
                · rintro (hgH | rfl | hgT)
                  · exact Or.inl hgH
                  · exact Or.inl h1_in_H
                  · by_cases hgH : g ∈ H; exact Or.inl hgH; exact Or.inr ⟨hgT, hgH⟩
                · rintro (hgH | ⟨hgT, _⟩); exact Or.inl hgH; exact Or.inr (Or.inr hgT)
              rw [hY1, Finset.card_union_of_disjoint (show Disjoint H T1 from Finset.disjoint_sdiff)]; simp
            · have hYm_mem : Y m ∈ Frags T := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, Finset.mem_union_left _ h1_in_H⟩, ?_⟩
                intro heq
                obtain ⟨s, hs⟩ := hT1_ne
                have hsinv : s⁻¹ ∈ T1⁻¹ := Finset.mem_inv'.mpr (by simpa using hs)
                exact Finset.disjoint_left.mp (hY_disj_T1inv (m + 1) hmq)
                  (hY_step_sub m (by omega) (by rw [heq]; exact Finset.mem_univ _)) hsinv
              have hYm_sub : Y m ⊆ Y m * insert 1 T := fun x hx =>
                Finset.mem_mul.mpr ⟨x, hx, 1, Finset.mem_insert_self 1 T, mul_one x⟩
              have hcard_step := Finset.card_sdiff_add_card_eq_card hYm_sub
              have hfge := hTκ (Y m) hYm_mem
              have hle_next := Finset.card_le_card (hY_step_sub m (by omega))
              have hprev := ihm (by omega) (by omega)
              dsimp [f] at hfge
              have hmul_eq : m * κ = (m - 1) * κ + κ := by
                calc m * κ = ((m - 1) + 1) * κ := by rw [Nat.sub_add_cancel (by omega)]
                  _ = (m - 1) * κ + κ := by ring
              have hsub1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
              rw [hsub1]; omega
      -- Lagrange divisibility (`|G| = r * |H|`) forces `r ≥ q * t + 1`!
      have hdvd : H.card ∣ Fintype.card G := by
        rw [← hHsub_card]
        simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card Hsub
      obtain ⟨r, hr_eq⟩ := hdvd
      have hH_pos : 1 ≤ H.card := Finset.card_pos.mpr ⟨1, h1_in_H⟩
      have hT1_le_κ : T1.card ≤ κ := by
        have hsub : T1 ⊆ H * T1 := fun s hs => Finset.mem_mul.mpr ⟨1, h1_in_H, s, hs, one_mul s⟩
        have h1 : κ = (H * T1).card := by rw [← hH_f]; dsimp [f]; rw [hHT_eq]
        rw [h1]; exact Finset.card_le_card hsub
      have hr_ge : q * t + 1 ≤ r := by
        have hdisj := hY_disj_T1inv (q - 1) le_rfl
        have hle := Finset.card_le_univ (Y (q - 1) ∪ T1⁻¹)
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_inv] at hle
        have hYq := hY_growth (q - 1) (by omega) le_rfl
        have hstep1 : H.card + (q - 2) * (t * H.card) + 2 * T1.card ≤ r * H.card := by
          have : q - 1 - 1 = q - 2 := by omega
          rw [this, hκ_eq_tH] at hYq
          have hr_comm : H.card * r = r * H.card := Nat.mul_comm _ _
          omega
        -- `2 * T1.card = 2 * (T.card - d0) ≥ 2 * (t * H.card + 1 - d0) ≥ (2 * t - 1) * H.card + 3`
        have h2T1 : (2 * t - 1) * H.card < 2 * T1.card := by
          have h1 : t * H.card + 1 ≤ T.card := by omega
          have h2 : 2 * d0 + 1 ≤ H.card := by
            have : 2 * d0 ≤ q * d0 := Nat.mul_le_mul_right d0 hq
            omega
          have h3 : (2 * t - 1) * H.card + H.card = 2 * (t * H.card) := by
            have : 2 * t = (2 * t - 1) + 1 := by omega
            calc (2 * t - 1) * H.card + H.card = ((2 * t - 1) + 1) * H.card := by ring
              _ = (2 * t) * H.card := by rw [← this]
              _ = 2 * (t * H.card) := by ring
          omega
        have hstrict : q * t * H.card < r * H.card := by
          have hcomb : H.card + (q - 2) * (t * H.card) + (2 * t - 1) * H.card = q * t * H.card := by
            have hq2 : (q - 2) + 2 = q := by omega
            have h2t : (2 * t - 1) + 1 = 2 * t := by omega
            calc H.card + (q - 2) * (t * H.card) + (2 * t - 1) * H.card
                = ((2 * t - 1) + 1) * H.card + (q - 2) * (t * H.card) := by ring
              _ = (2 * t) * H.card + (q - 2) * (t * H.card) := by rw [h2t]
              _ = ((q - 2) + 2) * (t * H.card) := by ring
              _ = q * (t * H.card) := by rw [hq2]
              _ = q * t * H.card := by ring
          omega
        have hlt : q * t < r := (Nat.mul_lt_mul_right hH_pos).mp hstrict
        omega
      have hG_ge : q * T.card + 1 ≤ Fintype.card G := by
        have h1 : q * t * H.card + H.card ≤ Fintype.card G := by
          have hle1 : (q * t + 1) * H.card ≤ r * H.card := Nat.mul_le_mul_right H.card hr_ge
          have hle2 : q * t * H.card + H.card = (q * t + 1) * H.card := by ring
          have hle3 : r * H.card = Fintype.card G := by rw [Nat.mul_comm, ← hr_eq]
          omega
        have h2 : q * T1.card ≤ q * (t * H.card) := Nat.mul_le_mul_left q (by omega)
        have h3 : q * (t * H.card) = q * t * H.card := by ring
        have h4 : q * T.card = q * d0 + q * T1.card := by rw [hT_split, mul_add]
        omega
      -- Now derive `min m q * T.card + 1 ≤ (closedCayleyBall T m).card` for every `m`!
      have hball_split : ∀ m : ℕ,
          (closedCayleyBall T m).card = (closedCayleyBall T m ∩ H).card + ((Y m).card - H.card) := fun m => by
        have h1 := Finset.card_union_add_card_inter H (closedCayleyBall T m)
        have h2 : H.card ≤ (Y m).card := Finset.card_le_card Finset.subset_union_left
        have h3 : H ∩ closedCayleyBall T m = closedCayleyBall T m ∩ H := Finset.inter_comm _ _
        rw [h3] at h1; dsimp [Y] at h2 ⊢; omega
      have hball_out_q : q * T1.card ≤ (Y q).card - H.card := by
        by_cases huniv : Y (q - 1) * insert 1 T = Finset.univ
        · have hsub_q : Y (q - 1) * insert 1 T ⊆ Y q := by
            simpa [show (q - 1) + 1 = q by omega] using hY_step_sub (q - 1) (by omega)
          have hYq_univ : Y q = Finset.univ :=
            Finset.eq_univ_iff_forall.mpr fun g => hsub_q (by rw [huniv]; exact Finset.mem_univ g)
          rw [hYq_univ, Finset.card_univ]
          have h1 : q * t * H.card + H.card ≤ Fintype.card G := by
            have hle1 : (q * t + 1) * H.card ≤ r * H.card := Nat.mul_le_mul_right H.card hr_ge
            have hle2 : q * t * H.card + H.card = (q * t + 1) * H.card := by ring
            have hle3 : r * H.card = Fintype.card G := by rw [Nat.mul_comm, ← hr_eq]
            omega
          have h2 : q * T1.card ≤ q * (t * H.card) := Nat.mul_le_mul_left q (by omega)
          have h3 : q * (t * H.card) = q * t * H.card := by ring
          omega
        · have hmem : Y (q - 1) ∈ Frags T :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, Finset.mem_union_left _ h1_in_H⟩, huniv⟩
          have hsub : Y (q - 1) ⊆ Y (q - 1) * insert 1 T := fun x hx =>
            Finset.mem_mul.mpr ⟨x, hx, 1, Finset.mem_insert_self 1 T, mul_one x⟩
          have hstep := Finset.card_sdiff_add_card_eq_card hsub
          have hfge := hTκ (Y (q - 1)) hmem
          have hle_q := Finset.card_le_card
            (by simpa [show (q - 1) + 1 = q by omega] using hY_step_sub (q - 1) (by omega))
          have hprev := hY_growth (q - 1) (by omega) le_rfl
          dsimp [f] at hfge
          have hmul : (q - 1) * T1.card ≤ (q - 1) * κ := Nat.mul_le_mul_left (q - 1) hT1_le_κ
          have hq1 : (q - 1 - 1) * κ + κ = (q - 1) * κ := by
            calc (q - 1 - 1) * κ + κ = ((q - 1 - 1) + 1) * κ := by ring
              _ = (q - 1) * κ := by rw [Nat.sub_add_cancel (by omega)]
          have hq2 : T1.card + (q - 1) * T1.card = q * T1.card := by
            calc T1.card + (q - 1) * T1.card = ((q - 1) + 1) * T1.card := by ring
              _ = q * T1.card := by rw [Nat.sub_add_cancel (by omega)]
          omega
      refine ⟨fun m => ?_, hG_ge⟩
      by_cases hm0 : m = 0
      · subst hm0; simp [closedCayleyBall]
      · by_cases hmq : m ≤ q - 1
        · rw [min_eq_left (by omega : m ≤ q), hball_split m]
          have hin := hball_in_H m
          rw [min_eq_left (by omega : m ≤ q)] at hin
          have hout := hY_growth m (by omega) hmq
          have hmul1 : (m - 1) * T1.card ≤ (m - 1) * κ := Nat.mul_le_mul_left (m - 1) hT1_le_κ
          have hmul2 : T1.card + (m - 1) * T1.card = m * T1.card := by
            calc T1.card + (m - 1) * T1.card = ((m - 1) + 1) * T1.card := by ring
              _ = m * T1.card := by rw [Nat.sub_add_cancel (by omega)]
          have hmul3 : m * T.card = m * d0 + m * T1.card := by rw [hT_split, mul_add]
          omega
        · rw [min_eq_right (by omega : q ≤ m)]
          have hq_ge : q * T.card + 1 ≤ (closedCayleyBall T q).card := by
            rw [hball_split q]
            have hin := hball_in_H q; rw [min_self] at hin
            have hmul3 : q * T.card = q * d0 + q * T1.card := by rw [hT_split, mul_add]
            omega
          exact hq_ge.trans (Finset.card_le_card (closedCayleyBall_mono_le T (by omega : q ≤ m)))
    -- Choose whether `S` or `S⁻¹` owns a global minimum-cardinality boundary-`κ` fragment!
    let MinS := (Frags S).filter fun X => f S X = κ
    let MinSinv := (Frags S⁻¹).filter fun Y => f S⁻¹ Y = κ
    have hMinS_ne : MinS.Nonempty := ⟨X0, Finset.mem_filter.mpr ⟨hX0_mem, rfl⟩⟩
    obtain ⟨Hs, hHs_mem, hHs_min⟩ := Finset.exists_min_image MinS Finset.card hMinS_ne
    have hHs_frag : Hs ∈ Frags S := (Finset.mem_filter.mp hHs_mem).1
    have hHs_f : f S Hs = κ := (Finset.mem_filter.mp hHs_mem).2
    have hdual_Hs := hdual S Hs hHs_frag
    have hMinSinv_ne : MinSinv.Nonempty :=
      ⟨Finset.univ \ (Hs * insert 1 S), Finset.mem_filter.mpr ⟨hdual_Hs.1,
        le_antisymm (hdual_Hs.2.trans hHs_f.le) (hκ_le_inv _ hdual_Hs.1)⟩⟩
    obtain ⟨Hr, hHr_mem, hHr_min⟩ := Finset.exists_min_image MinSinv Finset.card hMinSinv_ne
    have hHr_frag : Hr ∈ Frags S⁻¹ := (Finset.mem_filter.mp hHr_mem).1
    have hHr_f : f S⁻¹ Hr = κ := (Finset.mem_filter.mp hHr_mem).2
    by_cases hle : Hs.card ≤ Hr.card
    · have hdual_card : (Finset.univ \ (Hs * insert 1 S)).card + (Hs.card + κ) = Fintype.card G := by
        have hsub : Hs ⊆ Hs * insert 1 S := fun x hx =>
          Finset.mem_mul.mpr ⟨x, hx, 1, Finset.mem_insert_self 1 S, mul_one x⟩
        have h1 := Finset.card_sdiff_add_card_eq_card hsub
        have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Hs * insert 1 S))
        rw [Finset.card_univ] at h2
        dsimp [f] at hHs_f; omega
      have hHs_le_dual : Hs.card ≤ (Finset.univ \ (Hs * insert 1 S)).card :=
        hle.trans (hHr_min _ (Finset.mem_filter.mpr ⟨hdual_Hs.1,
          le_antisymm (hdual_Hs.2.trans hHs_f.le) (hκ_le_inv _ hdual_Hs.1)⟩))
      exact hcase2 S rfl hfree hKtop hκ_le
        ⟨Hs, hHs_frag, hHs_f, fun X hX hfX => hHs_min X (Finset.mem_filter.mpr ⟨hX, hfX⟩), by omega⟩
    · have hdual_Hr := hdual S⁻¹ Hr hHr_frag
      rw [inv_inv] at hdual_Hr
      have hdual_card : (Finset.univ \ (Hr * insert 1 S⁻¹)).card + (Hr.card + κ) = Fintype.card G := by
        have hsub : Hr ⊆ Hr * insert 1 S⁻¹ := fun x hx =>
          Finset.mem_mul.mpr ⟨x, hx, 1, Finset.mem_insert_self 1 S⁻¹, mul_one x⟩
        have h1 := Finset.card_sdiff_add_card_eq_card hsub
        have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Hr * insert 1 S⁻¹))
        rw [Finset.card_univ] at h2
        dsimp [f] at hHr_f; omega
      have hHr_le_dual : Hr.card ≤ (Finset.univ \ (Hr * insert 1 S⁻¹)).card :=
        (by omega : Hr.card ≤ Hs.card).trans (hHs_min _ (Finset.mem_filter.mpr ⟨hdual_Hr.1,
          le_antisymm (hdual_Hr.2.trans hHr_f.le) (hκ_le _ hdual_Hr.1)⟩))
      have hSinv_top : Subgroup.closure ((S⁻¹ : Finset G) : Set G) = ⊤ := by
        rw [← hKtop]; apply le_antisymm
        · exact (Subgroup.closure_le _).mpr fun g hg => by
            have hgS : g⁻¹ ∈ S := Finset.mem_inv'.mp hg
            simpa using (Subgroup.inv_mem _ (Subgroup.subset_closure hgS))
        · exact (Subgroup.closure_le _).mpr fun g hg => by
            have hginv : g⁻¹ ∈ S⁻¹ := Finset.mem_inv'.mpr (by simpa using hg)
            simpa using (Subgroup.inv_mem _ (Subgroup.subset_closure hginv))
      have hres := hcase2 S⁻¹ (Finset.card_inv S) (iterProdSet_inv_qfree hfree) hSinv_top hκ_le_inv
        ⟨Hr, hHr_frag, hHr_f, fun Y hY hfY => hHr_min Y (Finset.mem_filter.mpr ⟨hY, hfY⟩), by omega⟩
      refine ⟨fun m => ?_, by simpa [Finset.card_inv] using hres.2⟩
      have hm := hres.1 m
      rw [Finset.card_inv, closedCayleyBall_inv, Finset.card_inv] at hm
      exact hm

/-- **Theorem 2A(1) — Universal Non-Abelian Cayley Ball Growth (Hamidoune Atom Proof):**
    For EVERY finite group `G` (Abelian or non-Abelian), every `q ≥ 2`, and every `QFree(q)`
    connection set `S ⊆ G`, every closed Cayley ball obeys `|( {1} ∪ S )^m| ≥ min m q * |S| + 1`
    and `|G| ≥ q * |S| + 1`! -/
theorem nonabelian_cayley_ball_growth_hamidoune {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {q : ℕ} (hq : 2 ≤ q) (S : Finset G)
    (hfree : ∀ k : ℕ, 1 ≤ k → k ≤ q → (1 : G) ∉ iterProdSet S k) :
    (∀ m : ℕ, min m q * S.card + 1 ≤ (closedCayleyBall S m).card) ∧
    q * S.card + 1 ≤ Fintype.card G :=
  nonabelian_cayley_ball_growth_aux (Fintype.card G) G rfl q hq S hfree

/-- Canonical oriented Cayley digraph `Cay(G, S)` on any finite group `G` (indexed by `Fin |G|`). -/
noncomputable def cayleyDigraph {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h1 : (1 : G) ∉ S) (hanti : ∀ s ∈ S, s⁻¹ ∉ S) :
    OrientedDigraph (Fintype.card G) :=
  let e : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  { adj := fun i j => decide ((e i)⁻¹ * e j ∈ S)
    irrefl := fun i => by simp [h1]
    antisymm := fun i j hij => by
      have hs : (e i)⁻¹ * e j ∈ S := of_decide_eq_true hij
      have hinv : (e j)⁻¹ * e i = ((e i)⁻¹ * e j)⁻¹ := by group
      rw [decide_eq_false_iff_not, hinv]
      exact hanti _ hs }

/-- **Theorem 2A(2) — ALL Finite Cayley Digraphs (Abelian & Non-Abelian!) All-`q`, All-`β` Closure:**
    For EVERY finite group `G` (no `CommGroup` assumption!) and `QFree(q)` (`q ≥ 2`) connection set
    `S` giving a strongly connected Cayley digraph `D = Cay(G, S)`, BOTH the uniform Sinkhorn
    free energy and the canonical Gibbs–Perron free energy satisfy
    `B_{q, |S|}(β) ≤ Φ_Sink(D, unif; β) = Φ_max(D; β)` for ALL `β ≥ 0`! -/
theorem sinkhorn_nonabelian_cayley_all_beta {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {q : ℕ} (hq : 2 ≤ q) (S : Finset G)
    (hfree : ∀ k : ℕ, 1 ≤ k → k ≤ q → (1 : G) ∉ iterProdSet S k)
    (h1 : (1 : G) ∉ S) (hanti : ∀ s ∈ S, s⁻¹ ∉ S)
    (hsc : IsStronglyConnected (cayleyDigraph S h1 hanti))
    {β : ℝ} (hβ : 0 ≤ β) :
    let D := cayleyDigraph S h1 hanti
    let unif : Fin (Fintype.card G) → ℝ := fun _ => 1 / (Fintype.card G : ℝ)
    sinkhornBenchmark q (S.card : ℝ) β ≤ sinkhornFreeEnergy D hsc unif β ∧
    sinkhornBenchmark q (S.card : ℝ) β ≤ gibbsPerronFreeEnergy D hsc β := by
  intro D unif
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  let e : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  -- Left-translation invariance of `hasWalk` and `dirDist`:
  have hwalk_shift : ∀ (k : ℕ) (a b : Fin (Fintype.card G)) (g : G),
      D.hasWalk k a b → D.hasWalk k (e.symm (g * e a)) (e.symm (g * e b)) := by
    intro k; induction k with
    | zero => intro a b g h; change a = b at h; subst h; rfl
    | succ k ih =>
        rintro a b g ⟨w, haw, hwb⟩
        refine ⟨e.symm (g * e w), ?_, ih w b g hwb⟩
        have hs : (e a)⁻¹ * e w ∈ S := of_decide_eq_true haw
        change decide ((e (e.symm (g * e a)))⁻¹ * e (e.symm (g * e w)) ∈ S) = true
        rw [e.apply_symm_apply, e.apply_symm_apply]
        have : (g * e a)⁻¹ * (g * e w) = (e a)⁻¹ * e w := by group
        rw [this]; exact decide_eq_true hs
  have hdist_shift : ∀ (a b : Fin (Fintype.card G)) (g : G),
      dirDist D hsc (e.symm (g * e a)) (e.symm (g * e b)) = dirDist D hsc a b := fun a b g => by
    apply le_antisymm
    · exact dirDist_le_of_hasWalk D hsc (hwalk_shift _ a b g (dirDist_hasWalk D hsc a b))
    · have hback := hwalk_shift _ (e.symm (g * e a)) (e.symm (g * e b)) g⁻¹ (dirDist_hasWalk D hsc _ _)
      simp only [e.apply_symm_apply, inv_mul_cancel_left, e.symm_apply_apply] at hback
      exact dirDist_le_of_hasWalk D hsc hback
  let d0 : G → ℕ := fun g => dirDist D hsc (e.symm 1) (e.symm g)
  have hdist_eq : ∀ i j : Fin (Fintype.card G), dirDist D hsc i j = d0 ((e i)⁻¹ * e j) := fun i j => by
    dsimp [d0]
    have h := hdist_shift i j (e i)⁻¹
    simp only [inv_mul_cancel] at h
    exact h.symm
  let Z : ℝ := ∑ g : G, Real.exp (-β * (d0 g : ℝ))
  have hZ_pos : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨1, Finset.mem_univ 1⟩
  have hrow : ∀ i : Fin (Fintype.card G), ∑ j : Fin (Fintype.card G), gibbsKernel D hsc β i j = Z :=
    fun i => by
      simp only [gibbsKernel, Matrix.of_apply, hdist_eq]
      exact Fintype.sum_equiv (e.trans (Equiv.mulLeft (e i)⁻¹)) _ _ (fun j => rfl)
  have hcol : ∀ j : Fin (Fintype.card G), ∑ i : Fin (Fintype.card G), gibbsKernel D hsc β i j = Z :=
    fun j => by
      simp only [gibbsKernel, Matrix.of_apply, hdist_eq]
      let φ : Fin (Fintype.card G) ≃ G :=
        e.trans ((Equiv.inv G).trans (Equiv.mulRight (e j)))
      exact Fintype.sum_equiv φ _ _ (fun i => rfl)
  have heq_const := constantRowColSum_sinkhorn_eq_gibbsPerron hcard_pos D hsc β hZ_pos hrow hcol
  -- Match `dirDist D hsc (e.symm 1) w ≤ m` with `e w ∈ closedCayleyBall S m`!
  have hwalk_ball : ∀ (k : ℕ) (g : G), D.hasWalk k (e.symm 1) (e.symm g) ↔ g ∈ iterProdSet S k := by
    intro k; induction k with
    | zero =>
        intro g; constructor
        · intro h; have : (1 : G) = g := e.symm.injective h; subst this; simp [iterProdSet]
        · intro h; rw [show g = 1 from Finset.mem_singleton.mp h]; rfl
    | succ k ih =>
        intro g; constructor
        · rintro ⟨w, h1w, hwg⟩
          have hs : e w ∈ S := by
            have h1w' : (e (e.symm 1))⁻¹ * e w ∈ S := of_decide_eq_true h1w
            simpa using h1w'
          have hsh := hwalk_shift k w (e.symm g) (e w)⁻¹ hwg
          simp only [inv_mul_cancel, e.apply_symm_apply] at hsh
          have h2 : (e w)⁻¹ * g ∈ iterProdSet S k := (ih ((e w)⁻¹ * g)).mp hsh
          have hleft : ∀ (r : ℕ) (x : G), x ∈ iterProdSet S r → ∀ y ∈ S, y * x ∈ iterProdSet S (r + 1) := by
            intro r; induction r with
            | zero =>
                intro x hx y hy
                rw [Finset.mem_singleton.mp hx, mul_one]
                exact Finset.mem_mul.mpr ⟨1, Finset.mem_singleton_self 1, y, hy, one_mul y⟩
            | succ r ihr =>
                intro x hx y hy
                obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hx
                exact Finset.mem_mul.mpr ⟨y * u, ihr u hu y hy, v, hv, mul_assoc y u v⟩
          simpa [mul_inv_cancel_left] using hleft k ((e w)⁻¹ * g) h2 (e w) hs
        · intro hg
          have hsplit : ∀ (r : ℕ) (x : G), x ∈ iterProdSet S (r + 1) →
              ∃ s ∈ S, ∃ a ∈ iterProdSet S r, s * a = x := by
            intro r; induction r with
            | zero =>
                intro x hx
                obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hx
                rw [Finset.mem_singleton.mp hu, one_mul]
                exact ⟨v, hv, 1, Finset.mem_singleton_self 1, mul_one v⟩
            | succ r ihr =>
                intro x hx
                obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hx
                obtain ⟨s, hs, a, ha, rfl⟩ := ihr u hu
                exact ⟨s, hs, a * v, Finset.mem_mul.mpr ⟨a, ha, v, hv, rfl⟩, (mul_assoc s a v).symm⟩
          obtain ⟨s, hs, a, ha, rfl⟩ := hsplit k g hg
          have h1 : D.adj (e.symm 1) (e.symm s) = true := by
            change decide ((e (e.symm 1))⁻¹ * e (e.symm s) ∈ S) = true; simp [hs]
          have h2 := hwalk_shift k (e.symm 1) (e.symm a) s ((ih a).mpr ha)
          simp only [e.apply_symm_apply, mul_one] at h2
          exact ⟨e.symm s, h1, h2⟩
  have hham := (nonabelian_cayley_ball_growth_hamidoune hq S hfree).1
  have hball_ge : ∀ m : ℕ,
      min m q * S.card + 1 ≤
        (Finset.univ.filter fun w : Fin (Fintype.card G) => dirDist D hsc (e.symm 1) w ≤ m).card := by
    intro m
    have hcard_eq : (closedCayleyBall S m).card =
        (Finset.univ.filter fun w : Fin (Fintype.card G) => dirDist D hsc (e.symm 1) w ≤ m).card := by
      refine Finset.card_bij (fun g _ => e.symm g) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
      · intro g hg
        obtain ⟨k, hkm, hgk⟩ := closedCayleyBall_mem_exists_iterProdSet S m g hg
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (dirDist_le_of_hasWalk D hsc ((hwalk_ball k g).mpr hgk)).trans hkm⟩
      · intro w hw
        have hle := (Finset.mem_filter.mp hw).2
        refine ⟨e w, ?_, e.symm_apply_apply w⟩
        have hwk : D.hasWalk (dirDist D hsc (e.symm 1) w) (e.symm 1) (e.symm (e w)) := by
          simpa [e.symm_apply_apply] using dirDist_hasWalk D hsc (e.symm 1) w
        exact closedCayleyBall_mono_le S hle
          (iterProdSet_subset_closedCayleyBall S _ ((hwalk_ball _ (e w)).mp hwk))
    rw [← hcard_eq]; exact hham m
  have hZ_ge := row_gibbs_sum_ge_of_ball_growth D hsc (e.symm 1) S.card hball_ge hβ
  have hZ_eq : ∑ w : Fin (Fintype.card G), Real.exp (-β * (dirDist D hsc (e.symm 1) w : ℝ)) = Z := by
    simpa [gibbsKernel] using hrow (e.symm 1)
  rw [hZ_eq] at hZ_ge
  have hbench_pos : 0 < 1 + (S.card : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) := by
    have : 0 ≤ (S.card : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    linarith
  have hlog : sinkhornBenchmark q (S.card : ℝ) β ≤ Real.log Z :=
    Real.log_le_log hbench_pos hZ_ge
  exact ⟨by rw [heq_const.2]; exact hlog, by rw [heq_const.1]; exact hlog⟩

/-! ==========================================================================
    §5.28A.5. Out-Clone Homomorphism Deficit Lemma & ALL `δ⁺ ≥ 2` Closure (Thm 2B)
    ========================================================================== -/

/-- **Lemma 2.1 — General Out-Clone Homomorphism Deficit Lemma (5-Line Construction):**
    For any `QFree(m)` digraph `H` (`m ≥ 1`) with `δ⁺(H) ≥ 1` and target out-degree `d ≥ 2`,
    there exists an oriented `QFree(m)` digraph `Htilde` of order `n + ∑_u (d - d_H⁺(u))`
    with `δ⁺(Htilde) ≥ d` and a digraph homomorphism `φ : Htilde → H`! -/
theorem out_clone_homomorphism_deficit {n m d : ℕ} (H : OrientedDigraph n)
    (hfree : ¬H.hasDirectedCycleLe m) (hdeg1 : ∀ u : Fin n, 1 ≤ H.outDeg u) :
    let Δ : ℕ := ∑ u : Fin n, (d - H.outDeg u)
    ∃ (Htilde : OrientedDigraph (n + Δ)) (φ : Fin (n + Δ) → Fin n),
      (∀ a b : Fin (n + Δ), Htilde.adj a b = true → H.adj (φ a) (φ b) = true) ∧
      ¬Htilde.hasDirectedCycleLe m ∧
      (∀ a : Fin (n + Δ), d ≤ Htilde.outDeg a) := by
  intro Δ
  have hy_ex : ∀ u : Fin n, ∃ y : Fin n, H.adj u y = true := fun u => by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (hdeg1 u)
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  let y : Fin n → Fin n := fun u => Classical.choose (hy_ex u)
  have hy_adj : ∀ u : Fin n, H.adj u (y u) = true := fun u => Classical.choose_spec (hy_ex u)
  let Vtilde := Fin n ⊕ (Σ u : Fin n, Fin (d - H.outDeg u))
  have hcard : Fintype.card Vtilde = n + Δ := by
    simp [Vtilde, Δ]
  let e : Fin (n + Δ) ≃ Vtilde := (Fintype.equivFinOfCardEq hcard).symm
  let φ0 : Vtilde → Fin n
    | Sum.inl u => u
    | Sum.inr ⟨u, _⟩ => y u
  let adj0 : Vtilde → Vtilde → Bool
    | Sum.inl u, Sum.inl v => H.adj u v
    | Sum.inl u, Sum.inr ⟨w, _⟩ => decide (u = w)
    | Sum.inr ⟨u, _⟩, Sum.inl v => H.adj (y u) v
    | Sum.inr ⟨u, _⟩, Sum.inr ⟨w, _⟩ => decide (y u = w)
  have hhom0 : ∀ a b : Vtilde, adj0 a b = true → H.adj (φ0 a) (φ0 b) = true := by
    intro a b hab
    cases a with
    | inl u =>
        cases b with
        | inl v => exact hab
        | inr p =>
            obtain ⟨w, t⟩ := p
            have huw : u = w := of_decide_eq_true hab
            subst huw; exact hy_adj u
    | inr p =>
        obtain ⟨u, t⟩ := p
        cases b with
        | inl v => exact hab
        | inr q =>
            obtain ⟨w, s⟩ := q
            have hyw : y u = w := of_decide_eq_true hab
            subst hyw; exact hy_adj (y u)
  let Htilde : OrientedDigraph (n + Δ) :=
    { adj := fun a b => adj0 (e a) (e b)
      irrefl := fun a => by
        by_contra h
        have ht : adj0 (e a) (e a) = true := by cases h1 : adj0 (e a) (e a) <;> simp_all
        have hself := hhom0 (e a) (e a) ht
        rw [H.irrefl] at hself; cases hself
      antisymm := fun a b hab => by
        by_contra h
        have hba : adj0 (e b) (e a) = true := by cases h1 : adj0 (e b) (e a) <;> simp_all
        have h1 := hhom0 (e a) (e b) hab
        have h2 := hhom0 (e b) (e a) hba
        rw [H.antisymm _ _ h1] at h2; cases h2 }
  let φ : Fin (n + Δ) → Fin n := fun a => φ0 (e a)
  have hhom : ∀ a b : Fin (n + Δ), Htilde.adj a b = true → H.adj (φ a) (φ b) = true :=
    fun a b hab => hhom0 (e a) (e b) hab
  have hwalk : ∀ (k : ℕ) (a b : Fin (n + Δ)), Htilde.hasWalk k a b → H.hasWalk k (φ a) (φ b) := by
    intro k; induction k with
    | zero => intro a b h; change a = b at h; subst h; rfl
    | succ k ih => rintro a b ⟨w, haw, hwb⟩; exact ⟨φ w, hhom a w haw, ih w b hwb⟩
  have hfree_tilde : ¬Htilde.hasDirectedCycleLe m := fun ⟨k, hk1, hkm, a, hw⟩ =>
    hfree ⟨k, hk1, hkm, φ a, hwalk k a a hw⟩
  have hdeg_inl : ∀ u : Fin n,
      d ≤ (Finset.univ.filter fun z : Vtilde => adj0 (Sum.inl u) z = true).card := fun u => by
    let S1 : Finset Vtilde := (H.outNbrs u).image Sum.inl
    let S2 : Finset Vtilde := (Finset.univ : Finset (Fin (d - H.outDeg u))).image
      (fun t => Sum.inr ⟨u, t⟩)
    have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun z hz1 hz2 => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hz2
      cases h
    have hsub : S1 ∪ S2 ⊆ Finset.univ.filter fun z : Vtilde => adj0 (Sum.inl u) z = true := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [adj0]⟩
    have hc1 : S1.card = H.outDeg u := Finset.card_image_of_injective _ Sum.inl_injective
    have hc2 : S2.card = d - H.outDeg u := by
      rw [Finset.card_image_of_injective _ (fun t1 t2 h => by injection h with h'; exact eq_of_heq (Sigma.ext_iff.mp h').2)]
      simp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hc1, hc2] at hle
    omega
  have hdeg_tilde : ∀ a : Fin (n + Δ), d ≤ Htilde.outDeg a := fun a => by
    have hcard_eq : Htilde.outDeg a =
        (Finset.univ.filter fun z : Vtilde => adj0 (e a) z = true).card :=
      Finset.card_bij (fun b _ => e b)
        (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun z hz => ⟨e.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change adj0 (e a) (e (e.symm z)) = true
          simpa [e.apply_symm_apply] using (Finset.mem_filter.mp hz).2⟩, e.apply_symm_apply z⟩)
    rw [hcard_eq]
    cases hea : e a with
    | inl u => exact hdeg_inl u
    | inr p =>
        obtain ⟨u, t⟩ := p
        have heq_f : (Finset.univ.filter fun z : Vtilde => adj0 (Sum.inr ⟨u, t⟩) z = true) =
            (Finset.univ.filter fun z : Vtilde => adj0 (Sum.inl (y u)) z = true) := by
          ext z; cases z <;> simp [adj0]
        rw [heq_f]; exact hdeg_inl (y u)
  exact ⟨Htilde, φ, hhom, hfree_tilde, hdeg_tilde⟩

/-- Closed `t`-step out-ball `B_t^+(v) = { w | ∃ k ≤ t, D.hasWalk k v w }` on any oriented digraph. -/
noncomputable def sinkhornClosedOutBall {n : ℕ} (D : OrientedDigraph n) (t : ℕ) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun w : Fin n => ∃ k : ℕ, k ≤ t ∧ D.hasWalk k v w

private lemma sinkhornClosedOutBall_eq_dirDist {n : ℕ} (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    (t : ℕ) (v : Fin n) :
    sinkhornClosedOutBall D t v = Finset.univ.filter fun w : Fin n => dirDist D hsc v w ≤ t := by
  ext w; simp only [sinkhornClosedOutBall, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hkt, hw⟩; exact (dirDist_le_of_hasWalk D hsc hw).trans hkt
  · intro hle; exact ⟨dirDist D hsc v w, hle, dirDist_hasWalk D hsc v w⟩

private noncomputable def inducedSubDigraph {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) :
    OrientedDigraph S.card :=
  let e : Fin S.card ≃ S := S.equivFin.symm
  { adj := fun i j => D.adj (e i).1 (e j).1
    irrefl := fun i => D.irrefl (e i).1
    antisymm := fun i j hij => D.antisymm (e i).1 (e j).1 hij }

private lemma inducedSubDigraph_hasWalk {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n))
    (k : ℕ) (i j : Fin S.card) :
    (inducedSubDigraph D S).hasWalk k i j →
      D.hasWalk k (S.equivFin.symm i).1 (S.equivFin.symm j).1 := by
  induction k generalizing i j with
  | zero => intro h; change i = j at h; subst h; rfl
  | succ k ihk => rintro ⟨w, hiw, hwj⟩; exact ⟨(S.equivFin.symm w).1, hiw, ihk w j hwj⟩

private lemma inducedSubDigraph_qfree {n m : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n))
    (hfree : ¬D.hasDirectedCycleLe m) : ¬(inducedSubDigraph D S).hasDirectedCycleLe m :=
  fun ⟨k, hk1, hkm, i, hw⟩ => hfree ⟨k, hk1, hkm, (S.equivFin.symm i).1, inducedSubDigraph_hasWalk D S k i i hw⟩

private lemma inducedSubDigraph_outDeg_eq {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n))
    (i : Fin S.card) :
    (inducedSubDigraph D S).outDeg i = (S.filter fun w => D.adj (S.equivFin.symm i).1 w = true).card := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  exact Finset.card_bij (fun j _ => (e j).1)
    (fun j hj => Finset.mem_filter.mpr ⟨(e j).2, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h => e.injective (Subtype.ext h))
    (fun w hw => ⟨e.symm ⟨w, (Finset.mem_filter.mp hw).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change D.adj (e i).1 (e (e.symm ⟨w, _⟩)).1 = true
        simpa [e.apply_symm_apply] using (Finset.mem_filter.mp hw).2⟩,
      by simp [e.apply_symm_apply]⟩)

private lemma deltaOutGe2_base1 :
    (∀ (n : ℕ) (_hn : 0 < n) (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe 1 → (∀ v : Fin n, 2 ≤ D.outDeg v) → 3 ≤ n) ∧
    (∀ (n : ℕ) (_hn : 0 < n) (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe 1 → (∀ v : Fin n, 2 ≤ D.outDeg v) →
      ∀ (v : Fin n) (t : ℕ), t ≤ 1 → 2 * t + 1 ≤ (sinkhornClosedOutBall D t v).card) := by
  have hb : ∀ (n : ℕ) (_hn : 0 < n) (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe 1 → (∀ v : Fin n, 2 ≤ D.outDeg v) →
      ∀ (v : Fin n) (t : ℕ), t ≤ 1 → 2 * t + 1 ≤ (sinkhornClosedOutBall D t v).card := by
    intro n _ D _ hdeg v t ht
    by_cases ht0 : t = 0
    · subst ht0
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, le_rfl, rfl⟩⟩⟩
    · have ht1 : t = 1 := by omega
      subst ht1
      have hsub : insert v (D.outNbrs v) ⊆ sinkhornClosedOutBall D 1 v := fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hwO
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, by omega, rfl⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨1, le_rfl, ⟨w, (Finset.mem_filter.mp hwO).2, rfl⟩⟩⟩
      have hv_not : v ∉ D.outNbrs v := fun h => by
        have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv_not] at hc
      have hdv := hdeg v; dsimp [OrientedDigraph.outDeg] at hdv; omega
  exact ⟨fun n hn D hfree hdeg =>
    (hb n hn D hfree hdeg ⟨0, hn⟩ 1 le_rfl).trans
      (by simpa using Finset.card_le_univ (sinkhornClosedOutBall D 1 ⟨0, hn⟩)), hb⟩

private lemma deltaOutGe2_base2 :
    (∀ (n : ℕ) (_hn : 0 < n) (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe 2 → (∀ v : Fin n, 2 ≤ D.outDeg v) → 5 ≤ n) ∧
    (∀ (n : ℕ) (_hn : 0 < n) (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe 2 → (∀ v : Fin n, 2 ≤ D.outDeg v) →
      ∀ (v : Fin n) (t : ℕ), t ≤ 2 → 2 * t + 1 ≤ (sinkhornClosedOutBall D t v).card) := by
  have hb2 : ∀ (n : ℕ) (_hn : 0 < n) (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe 2 → (∀ v : Fin n, 2 ≤ D.outDeg v) →
      ∀ (v : Fin n) (t : ℕ), t ≤ 2 → 2 * t + 1 ≤ (sinkhornClosedOutBall D t v).card := by
    intro n hn D hfree hdeg v t ht
    by_cases ht1 : t ≤ 1
    · exact deltaOutGe2_base1.2 n hn D
        (fun ⟨k, hk1, hkl, u, hw⟩ => hfree ⟨k, hk1, by omega, u, hw⟩) hdeg v t ht1
    · have ht2 : t = 2 := by omega
      subst ht2
      let O := D.outNbrs v
      have hv_not : v ∉ O := fun h => by
        have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
      have hB1_sub : insert v O ⊆ sinkhornClosedOutBall D 2 v := fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hwO
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, by omega, rfl⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨1, by omega, ⟨w, (Finset.mem_filter.mp hwO).2, rfl⟩⟩⟩
      have hO_ge2 : 2 ≤ O.card := hdeg v
      by_cases hO4 : 4 ≤ O.card
      · have hc := Finset.card_le_card hB1_sub
        rw [Finset.card_insert_of_notMem hv_not] at hc; omega
      · have hsum_in : 2 * ∑ w ∈ O, (D.outNbrs w ∩ O).card ≤ O.card * (O.card - 1) := by
          have h1 : ∀ w ∈ O, (D.outNbrs w ∩ O).card =
              ∑ z ∈ O, if D.adj w z = true then (1 : ℕ) else 0 := fun w _ => by
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
            congr 1; ext z; simp [OrientedDigraph.outNbrs, and_comm]
          rw [Finset.sum_congr rfl h1]
          have hpair : ∑ w ∈ O, ∑ z ∈ O, (if D.adj w z = true then (1 : ℕ) else 0) +
              ∑ w ∈ O, ∑ z ∈ O, (if D.adj z w = true then (1 : ℕ) else 0) ≤
              ∑ w ∈ O, ∑ z ∈ O, (if w ≠ z then (1 : ℕ) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun w _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun z _ => ?_
            by_cases hwz : w = z
            · subst hwz; simp [D.irrefl]
            · simp only [hwz, ne_eq, not_false_eq_true, ↓reduceIte]
              by_cases h1 : D.adj w z = true
              · simp [h1, D.antisymm w z h1]
              · split_ifs <;> omega
          have hcomm : ∑ w ∈ O, ∑ z ∈ O, (if D.adj z w = true then (1 : ℕ) else 0) =
              ∑ w ∈ O, ∑ z ∈ O, (if D.adj w z = true then (1 : ℕ) else 0) := Finset.sum_comm
          have hne_sum : ∑ w ∈ O, ∑ z ∈ O, (if w ≠ z then (1 : ℕ) else 0) = O.card * (O.card - 1) := by
            have hrow : ∀ w ∈ O, ∑ z ∈ O, (if w ≠ z then (1 : ℕ) else 0) = O.card - 1 := fun w hw => by
              rw [← Finset.card_filter]
              have heq : O.filter (fun z => w ≠ z) = O.erase w := by
                ext z; simp only [Finset.mem_filter, Finset.mem_erase, ne_comm]; tauto
              rw [heq, Finset.card_erase_of_mem hw]
            rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
          omega
        have hmin_w : ∃ w ∈ O, 2 * (D.outNbrs w ∩ O).card ≤ O.card - 1 := by
          by_contra hall; push Not at hall
          have hsum_gt : O.card * O.card ≤ 2 * ∑ w ∈ O, (D.outNbrs w ∩ O).card := by
            calc O.card * O.card = ∑ _w ∈ O, O.card := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ w ∈ O, 2 * (D.outNbrs w ∩ O).card := Finset.sum_le_sum fun w hw => by
                  have := hall w hw; omega
              _ = 2 * ∑ w ∈ O, (D.outNbrs w ∩ O).card := by rw [Finset.mul_sum]
          have hlt : O.card * (O.card - 1) < O.card * O.card :=
            Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          omega
        obtain ⟨w, hwO, hw_in⟩ := hmin_w
        let N2w := D.outNbrs w \ O
        have hN2w_disj : Disjoint (insert v O) N2w := Finset.disjoint_left.mpr fun z hz1 hz2 => by
          obtain ⟨hzOw, hznotO⟩ := Finset.mem_sdiff.mp hz2
          rcases Finset.mem_insert.mp hz1 with hzv | hzO
          · have hvw := (Finset.mem_filter.mp hwO).2
            have hwv : D.adj w v = true := by rw [← hzv]; exact (Finset.mem_filter.mp hzOw).2
            rw [D.antisymm v w hvw] at hwv; cases hwv
          · exact hznotO hzO
        have hN2w_sub : N2w ⊆ sinkhornClosedOutBall D 2 v := fun z hz => by
          have hvw := (Finset.mem_filter.mp hwO).2
          have hwz := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨2, le_rfl, ⟨w, hvw, ⟨z, hwz, rfl⟩⟩⟩⟩
        have hN2w_card : 2 ≤ (D.outNbrs w ∩ O).card + N2w.card := by
          have hsp := Finset.card_sdiff_add_card_inter (D.outNbrs w) O
          have hdw := hdeg w; dsimp [OrientedDigraph.outDeg, N2w] at hdw ⊢; omega
        have hc := Finset.card_le_card (Finset.union_subset hB1_sub hN2w_sub)
        rw [Finset.card_union_of_disjoint hN2w_disj, Finset.card_insert_of_notMem hv_not] at hc
        omega
  exact ⟨fun n hn D hfree hdeg =>
    (hb2 n hn D hfree hdeg ⟨0, hn⟩ 2 le_rfl).trans
      (by simpa using Finset.card_le_univ (sinkhornClosedOutBall D 2 ⟨0, hn⟩)), hb2⟩

private lemma deltaOutGe2_step1_order (m : ℕ) (hm3 : 3 ≤ m)
    (ih : ∀ m' : ℕ, m' < m → 1 ≤ m' →
      (∀ (n : ℕ) (_hn : 0 < n) (D : OrientedDigraph n),
        ¬D.hasDirectedCycleLe m' → (∀ v : Fin n, 2 ≤ D.outDeg v) → 2 * m' + 1 ≤ n) ∧
      (∀ (n : ℕ) (_hn : 0 < n) (D : OrientedDigraph n),
        ¬D.hasDirectedCycleLe m' → (∀ v : Fin n, 2 ≤ D.outDeg v) →
        ∀ (v : Fin n) (t : ℕ), t ≤ m' → 2 * t + 1 ≤ (sinkhornClosedOutBall D t v).card)) :
    ∀ (n : ℕ) (_hn : 0 < n) (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe m → (∀ v : Fin n, 2 ≤ D.outDeg v) → 2 * m + 1 ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
    intro hn D hfree hdeg
    by_contra hlt
    have hn_le : n ≤ 2 * m := by omega
    have hsc : IsStronglyConnected D := by
      obtain ⟨C, hC_ne, hC_closed, hC_sc⟩ := exists_sink_scc_local hn D
      by_cases hCuniv : C = Finset.univ
      · intro u v; exact hC_sc u (by rw [hCuniv]; exact Finset.mem_univ u)
          v (by rw [hCuniv]; exact Finset.mem_univ v)
      · have hClt : C.card < n := by
          have hle : C.card ≤ n := by simpa using Finset.card_le_univ C
          refine Nat.lt_of_le_of_ne hle fun heq => hCuniv (Finset.eq_univ_of_card C (by simpa using heq))
        have hDC_deg : ∀ i : Fin C.card, 2 ≤ (inducedSubDigraph D C).outDeg i := fun i => by
          rw [inducedSubDigraph_outDeg_eq D C i]
          have hsub : D.outNbrs (C.equivFin.symm i).1 ⊆ C.filter fun w => D.adj (C.equivFin.symm i).1 w = true :=
            fun w hw => Finset.mem_filter.mpr ⟨hC_closed _ (C.equivFin.symm i).2 w (Finset.mem_filter.mp hw).2,
              (Finset.mem_filter.mp hw).2⟩
          exact (hdeg _).trans (Finset.card_le_card hsub)
        have := ihn C.card hClt (Finset.card_pos.mpr hC_ne) (inducedSubDigraph D C)
          (inducedSubDigraph_qfree D C hfree) hDC_deg
        omega
    have hfree_m1 : ¬D.hasDirectedCycleLe (m - 1) := fun ⟨k, hk1, hkl, u, hw⟩ =>
      hfree ⟨k, hk1, by omega, u, hw⟩
    have hPm1 := ih (m - 1) (by omega) (by omega)
    have hball_m1 : ∀ (v : Fin n) (t : ℕ), t ≤ m - 1 → 2 * t + 1 ≤ (sinkhornClosedOutBall D t v).card :=
      fun v t ht => hPm1.2 n hn D hfree_m1 hdeg v t ht
    by_cases hcut : ∃ (X : Finset (Fin n)) (c : Fin n),
        X.Nonempty ∧ c ∉ X ∧ (insert c X).card < n ∧
        (∀ u ∈ X, ∀ w : Fin n, D.adj u w = true → w ∈ X ∨ w = c)
    · obtain ⟨X, c, hXne, hcnotX, hXc_lt, hXclosed⟩ := hcut
      have hX_deg1 : ∀ u ∈ X, 1 ≤ (X.filter fun w => D.adj u w = true).card := fun u hu => by
        have hsub : D.outNbrs u ⊆ insert c (X.filter fun w => D.adj u w = true) := fun w hw => by
          rcases hXclosed u hu w (Finset.mem_filter.mp hw).2 with hwX | hwc
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwX, (Finset.mem_filter.mp hw).2⟩)
          · rw [hwc]; exact Finset.mem_insert_self c _
        have hc := Finset.card_le_card hsub
        have hle := Finset.card_insert_le c (X.filter fun w => D.adj u w = true)
        have hdu := hdeg u; dsimp [OrientedDigraph.outDeg] at hdu; omega
      have hX_ge_m1 : m + 1 ≤ X.card := by
        have hnext_ex : ∀ u : Fin n, u ∈ X → ∃ w ∈ X, D.adj u w = true := fun u hu => by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (hX_deg1 u hu)
          exact ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
        obtain ⟨x0, hx0⟩ := hXne
        let fseq : ℕ → { u : Fin n // u ∈ X } := Nat.rec ⟨x0, hx0⟩ fun _ prev =>
          ⟨Classical.choose (hnext_ex prev.1 prev.2), (Classical.choose_spec (hnext_ex prev.1 prev.2)).1⟩
        have hstep : ∀ k : ℕ, D.adj (fseq k).1 (fseq (k + 1)).1 = true := fun k =>
          (Classical.choose_spec (hnext_ex (fseq k).1 (fseq k).2)).2
        have hwalk_f : ∀ a b : ℕ, a ≤ b → D.hasWalk (b - a) (fseq a).1 (fseq b).1 := by
          intro a b hab
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          clear hab
          rw [Nat.add_sub_cancel_left]
          induction d with
          | zero => rfl
          | succ d ihd =>
              exact D.hasWalk_trans ihd (show D.hasWalk 1 _ _ from ⟨(fseq (a + d + 1)).1, hstep (a + d), rfl⟩)
        have hnot_inj : ¬Function.Injective (fun i : Fin (X.card + 1) => fseq i.1) := fun hinj => by
          have := Fintype.card_le_of_injective _ hinj
          simp only [Fintype.card_fin, Fintype.card_coe] at this; omega
        rw [Function.Injective] at hnot_inj; push Not at hnot_inj
        obtain ⟨i, j, heq, hne⟩ := hnot_inj
        wlog hlt_ij : i.1 < j.1 generalizing i j
        · exact this j i heq.symm hne.symm (by omega)
        have hw := hwalk_f i.1 j.1 hlt_ij.le
        rw [congrArg Subtype.val heq] at hw
        by_contra hltX
        exact hfree ⟨j.1 - i.1, by omega, by omega, (fseq j.1).1, hw⟩
      obtain ⟨x_min, hx_min_mem, hx_min_le⟩ := Finset.exists_min_image X (fun x => dirDist D hsc c x) hXne
      let r : ℕ := dirDist D hsc c x_min
      have hr_pos : 1 ≤ r := dirDist_pos_of_ne D hsc (fun h => hcnotX (h ▸ hx_min_mem))
      by_cases hrm : m ≤ r
      · have hdisj : Disjoint (sinkhornClosedOutBall D (m - 1) c) X := Finset.disjoint_left.mpr fun w hwB hwX => by
          rw [sinkhornClosedOutBall_eq_dirDist D hsc] at hwB
          have h1 := (Finset.mem_filter.mp hwB).2
          have h2 := hx_min_le w hwX; omega
        have hle : (sinkhornClosedOutBall D (m - 1) c ∪ X).card ≤ n := by
          simpa using Finset.card_le_univ (sinkhornClosedOutBall D (m - 1) c ∪ X)
        rw [Finset.card_union_of_disjoint hdisj] at hle
        have hB := hball_m1 c (m - 1) le_rfl; omega
      by_cases hr2 : 2 ≤ r
      · -- Subcase `2 ≤ r ≤ m - 1`: form `H'` on `Xc := insert c X` adding arcs `c → x` (`x ∈ Sr`)!
        let Sr : Finset (Fin n) := X.filter fun x => dirDist D hsc c x = r
        have hSr_ne : Sr.Nonempty := ⟨x_min, Finset.mem_filter.mpr ⟨hx_min_mem, rfl⟩⟩
        let Xc : Finset (Fin n) := insert c X
        have hXc_card : Xc.card = X.card + 1 := Finset.card_insert_of_notMem hcnotX
        let e : Fin Xc.card ≃ Xc := Xc.equivFin.symm
        have hno_back : ∀ x ∈ Sr, D.adj x c = false := fun x hx => by
          by_contra h
          have hxc : D.adj x c = true := by cases h1 : D.adj x c <;> simp_all
          have hw := D.hasWalk_trans (dirDist_hasWalk D hsc c x) (show D.hasWalk 1 x c from ⟨c, hxc, rfl⟩)
          have hdx := (Finset.mem_filter.mp hx).2
          exact hfree ⟨r + 1, by omega, by omega, c, by rwa [hdx] at hw⟩
        let H' : OrientedDigraph Xc.card :=
          { adj := fun i j => D.adj (e i).1 (e j).1 || decide ((e i).1 = c ∧ (e j).1 ∈ Sr)
            irrefl := fun i => by
              simp only [D.irrefl, Bool.false_or, decide_eq_false_iff_not, not_and]
              intro hc hSr; exact hcnotX (hc ▸ (Finset.mem_filter.mp hSr).1)
            antisymm := fun i j hij => by
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hij
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_and]
              rcases hij with hadj | ⟨hi, hj⟩
              · refine ⟨D.antisymm _ _ hadj, fun hj hcSr => ?_⟩
                have h0 := hno_back (e i).1 hcSr
                rw [hj] at hadj; rw [h0] at hadj; cases hadj
              · refine ⟨?_, fun hj2 _ => hcnotX (hj2 ▸ (Finset.mem_filter.mp hj).1)⟩
                rw [hi]; exact hno_back (e j).1 hj }
        have hH'_free : ¬H'.hasDirectedCycleLe (m + 1 - r) := by
          rintro ⟨k, hk1, hkle, i0, hw0⟩
          have hex : ∃ k : ℕ, 1 ≤ k ∧ ∃ u : Fin Xc.card, H'.hasWalk k u u := ⟨k, hk1, i0, hw0⟩
          let kmin := Nat.find hex
          have hkmin_le : kmin ≤ m + 1 - r := (Nat.find_min' hex ⟨hk1, i0, hw0⟩).trans hkle
          obtain ⟨hkmin1, u0, hw_min⟩ := Nat.find_spec hex
          have hlift : ∀ (L : ℕ) (u v : Fin Xc.card), H'.hasWalk L u v →
              (∃ M : ℕ, L ≤ M ∧ M ≤ L + (r - 1) ∧ D.hasWalk M (e u).1 (e v).1) ∨
              (∃ (L' : ℕ) (w : Fin Xc.card), 1 ≤ L' ∧ L' < L ∧ H'.hasWalk L' w w) := by
            intro L; induction L with
            | zero => intro u v h; change u = v at h; subst h; exact Or.inl ⟨0, le_rfl, by omega, rfl⟩
            | succ L ihL =>
                intro u v ⟨w, huw, hwv⟩
                have hadj_or : D.adj (e u).1 (e w).1 = true ∨ ((e u).1 = c ∧ (e w).1 ∈ Sr) := by
                  simpa [H'] using huw
                rcases hadj_or with hD_uw | ⟨hu_c, hw_Sr⟩
                · rcases ihL w v hwv with ⟨M, hLM, hMle, hDwv⟩ | ⟨L', z, h1, hlt, hcyc⟩
                  · exact Or.inl ⟨M + 1, by omega, by omega, ⟨(e w).1, hD_uw, hDwv⟩⟩
                  · exact Or.inr ⟨L', z, h1, by omega, hcyc⟩
                · have htail : ∀ (t : ℕ) (a b : Fin Xc.card), H'.hasWalk t a b →
                      D.hasWalk t (e a).1 (e b).1 ∨ (∃ t1 : ℕ, t1 < t ∧ H'.hasWalk t1 a u) := by
                    intro t; induction t with
                    | zero => intro a b h; change a = b at h; subst h; exact Or.inl rfl
                    | succ t iht =>
                        rintro a b ⟨z, haz, hzb⟩
                        have ha_or : D.adj (e a).1 (e z).1 = true ∨ ((e a).1 = c ∧ (e z).1 ∈ Sr) := by
                          simpa [H'] using haz
                        rcases ha_or with hD_az | ⟨ha_c, _⟩
                        · rcases iht z b hzb with hDzb | ⟨t1, ht1, hwalk_zu⟩
                          · exact Or.inl ⟨(e z).1, hD_az, hDzb⟩
                          · exact Or.inr ⟨t1 + 1, by omega, ⟨z, haz, hwalk_zu⟩⟩
                        · have hau : a = u := e.injective (Subtype.ext (ha_c.trans hu_c.symm))
                          subst hau; exact Or.inr ⟨0, by omega, rfl⟩
                  rcases htail L w v hwv with hD_wv | ⟨t1, ht1, hwalk_wu⟩
                  · have hD_cw : D.hasWalk r (e u).1 (e w).1 := by
                      rw [hu_c, ← (Finset.mem_filter.mp hw_Sr).2]; exact dirDist_hasWalk D hsc c (e w).1
                    exact Or.inl ⟨r + L, by omega, by omega, D.hasWalk_trans hD_cw hD_wv⟩
                  · exact Or.inr ⟨t1 + 1, u, by omega, by omega, ⟨w, huw, hwalk_wu⟩⟩
          rcases hlift kmin u0 u0 hw_min with ⟨M, hMge, hMle, hDcyc⟩ | ⟨L', w, h1, hlt, hcyc⟩
          · exact hfree ⟨M, by omega, by omega, (e u0).1, hDcyc⟩
          · exact Nat.find_min hex hlt ⟨h1, w, hcyc⟩
        let toXc : Fin n → Fin Xc.card := fun w =>
          if hw : w ∈ Xc then e.symm ⟨w, hw⟩ else e.symm ⟨c, Finset.mem_insert_self c X⟩
        have htoXc_val : ∀ w (hw : w ∈ Xc), (e (toXc w)).1 = w := fun w hw => by
          simp only [toXc, hw, ↓reduceDIte, e.apply_symm_apply]
        have hH'_deg_X : ∀ i : Fin Xc.card, (e i).1 ∈ X → 2 ≤ H'.outDeg i := fun i hiX => by
          have hle : D.outDeg (e i).1 ≤ H'.outDeg i := by
            refine Finset.card_le_card_of_injOn toXc ?_ ?_
            · intro w hw
              have hadj := (Finset.mem_filter.mp hw).2
              have hwXc : w ∈ Xc := by
                rcases hXclosed (e i).1 hiX w hadj with hwX | hwc
                · exact Finset.mem_insert_of_mem hwX
                · rw [hwc]; exact Finset.mem_insert_self c X
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              simp only [H', Bool.or_eq_true, htoXc_val w hwXc]
              exact Or.inl hadj
            · intro w1 hw1 w2 hw2 heq
              have hw1Xc : w1 ∈ Xc := by
                rcases hXclosed (e i).1 hiX w1 (Finset.mem_filter.mp hw1).2 with h | hwc
                · exact Finset.mem_insert_of_mem h
                · rw [hwc]; exact Finset.mem_insert_self c X
              have hw2Xc : w2 ∈ Xc := by
                rcases hXclosed (e i).1 hiX w2 (Finset.mem_filter.mp hw2).2 with h | hwc
                · exact Finset.mem_insert_of_mem h
                · rw [hwc]; exact Finset.mem_insert_self c X
              have hval := congrArg (fun k => (e k).1) heq
              rwa [htoXc_val w1 hw1Xc, htoXc_val w2 hw2Xc] at hval
          exact (hdeg (e i).1).trans hle
        have hH'_deg_c : ∀ i : Fin Xc.card, (e i).1 = c → Sr.card ≤ H'.outDeg i := fun i hic => by
          refine Finset.card_le_card_of_injOn toXc ?_ ?_
          · intro x hx
            have hxXc : x ∈ Xc := Finset.mem_insert_of_mem (Finset.mem_filter.mp hx).1
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [H', Bool.or_eq_true, decide_eq_true_eq, htoXc_val x hxXc]
            exact Or.inr ⟨hic, hx⟩
          · intro x1 hx1 x2 hx2 heq
            have hx1Xc : x1 ∈ Xc := Finset.mem_insert_of_mem (Finset.mem_filter.mp hx1).1
            have hx2Xc : x2 ∈ Xc := Finset.mem_insert_of_mem (Finset.mem_filter.mp hx2).1
            have hval := congrArg (fun k => (e k).1) heq
            rwa [htoXc_val x1 hx1Xc, htoXc_val x2 hx2Xc] at hval
        have hIH_m' := (ih (m + 1 - r) (by omega) (by omega)).1
        by_cases hSr2 : 2 ≤ Sr.card
        · have hH'_deg2 : ∀ i : Fin Xc.card, 2 ≤ H'.outDeg i := fun i => by
            rcases Finset.mem_insert.mp (e i).2 with hic | hiX
            · exact hSr2.trans (hH'_deg_c i hic)
            · exact hH'_deg_X i hiX
          have hXc_ge := hIH_m' Xc.card (by omega) H' hH'_free hH'_deg2
          have hdisj : Disjoint (sinkhornClosedOutBall D (r - 1) c) X := Finset.disjoint_left.mpr fun w hwB hwX => by
            rw [sinkhornClosedOutBall_eq_dirDist D hsc] at hwB
            have h1 := (Finset.mem_filter.mp hwB).2
            have h2 := hx_min_le w hwX; omega
          have hle := Finset.card_le_univ (sinkhornClosedOutBall D (r - 1) c ∪ X)
          rw [Finset.card_union_of_disjoint hdisj] at hle
          have hB := hball_m1 c (r - 1) (by omega)
          simp only [Fintype.card_fin] at hle; omega
        · have hSr1 : Sr.card = 1 := by have := Finset.card_pos.mpr hSr_ne; omega
          have hH'_deg1 : ∀ i : Fin Xc.card, 1 ≤ H'.outDeg i := fun i => by
            rcases Finset.mem_insert.mp (e i).2 with hic | hiX
            · have := hH'_deg_c i hic; omega
            · have := hH'_deg_X i hiX; omega
          obtain ⟨Htilde, _, _, ht_free, ht_deg⟩ :=
            out_clone_homomorphism_deficit (d := 2) H' hH'_free hH'_deg1
          have hΔ_le : ∑ i : Fin Xc.card, (2 - H'.outDeg i) ≤ 1 := by
            let ic : Fin Xc.card := e.symm ⟨c, Finset.mem_insert_self c X⟩
            have hzero : ∀ i : Fin Xc.card, i ≠ ic → 2 - H'.outDeg i = 0 := fun i hne => by
              have hiX : (e i).1 ∈ X := by
                rcases Finset.mem_insert.mp (e i).2 with hic | hiX
                · exact absurd (e.injective (Subtype.ext (by simpa [ic] using hic))) hne
                · exact hiX
              have := hH'_deg_X i hiX; omega
            rw [Finset.sum_eq_single ic (fun i _ hne => hzero i hne) (fun h => absurd (Finset.mem_univ ic) h)]
            have := hH'_deg1 ic; omega
          have ht_ge := hIH_m' (Xc.card + ∑ i : Fin Xc.card, (2 - H'.outDeg i)) (by omega)
            Htilde ht_free ht_deg
          have hdisj : Disjoint (sinkhornClosedOutBall D r c \ Sr) X := Finset.disjoint_left.mpr fun w hwB hwX => by
            obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.mp hwB
            rw [sinkhornClosedOutBall_eq_dirDist D hsc] at hw1
            have h1 := (Finset.mem_filter.mp hw1).2
            have h2 := hx_min_le w hwX
            exact hw2 (Finset.mem_filter.mpr ⟨hwX, by omega⟩)
          have hle := Finset.card_le_univ ((sinkhornClosedOutBall D r c \ Sr) ∪ X)
          rw [Finset.card_union_of_disjoint hdisj] at hle
          have hB := hball_m1 c r (by omega)
          have hsdiff : (sinkhornClosedOutBall D r c).card - Sr.card ≤ (sinkhornClosedOutBall D r c \ Sr).card :=
            Finset.le_card_sdiff Sr (sinkhornClosedOutBall D r c)
          simp only [Fintype.card_fin] at hle; omega
      · -- Subcase `r = 1`:
        have hr1 : r = 1 := by omega
        let Ox : Finset (Fin n) := X.filter fun x => D.adj c x = true
        have hcx : D.adj c x_min = true := by
          have hw := dirDist_hasWalk D hsc c x_min
          rw [show dirDist D hsc c x_min = 1 from hr1] at hw
          obtain ⟨w, hcw, hwx⟩ := hw
          change w = x_min at hwx; subst hwx; exact hcw
        have hOx_ne : Ox.Nonempty := ⟨x_min, Finset.mem_filter.mpr ⟨hx_min_mem, hcx⟩⟩
        let Xc : Finset (Fin n) := insert c X
        have hXc_card : Xc.card = X.card + 1 := Finset.card_insert_of_notMem hcnotX
        have hXc_lt' : Xc.card < n := hXc_lt
        let H1 := inducedSubDigraph D Xc
        let e : Fin Xc.card ≃ Xc := Xc.equivFin.symm
        have hH1_free : ¬H1.hasDirectedCycleLe m := inducedSubDigraph_qfree D Xc hfree
        have hH1_deg_X : ∀ i : Fin Xc.card, (e i).1 ∈ X → 2 ≤ H1.outDeg i := fun i hiX => by
          rw [inducedSubDigraph_outDeg_eq D Xc i]
          have hsub : D.outNbrs (e i).1 ⊆ Xc.filter fun w => D.adj (e i).1 w = true := fun w hw => by
            have hadj := (Finset.mem_filter.mp hw).2
            rcases hXclosed (e i).1 hiX w hadj with hwX | hwc
            · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hwX, hadj⟩
            · rw [hwc] at hadj ⊢; exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self c X, hadj⟩
          exact (hdeg (e i).1).trans (Finset.card_le_card hsub)
        have hH1_deg_c : ∀ i : Fin Xc.card, (e i).1 = c → Ox.card ≤ H1.outDeg i := fun i hic => by
          rw [inducedSubDigraph_outDeg_eq D Xc i]
          have hsub : Ox ⊆ Xc.filter fun w => D.adj (e i).1 w = true := fun x hx =>
            Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mp hx).1,
              by rw [hic]; exact (Finset.mem_filter.mp hx).2⟩
          exact Finset.card_le_card hsub
        by_cases hOx2 : 2 ≤ Ox.card
        · have hH1_deg2 : ∀ i : Fin Xc.card, 2 ≤ H1.outDeg i := fun i => by
            rcases Finset.mem_insert.mp (e i).2 with hic | hiX
            · exact hOx2.trans (hH1_deg_c i hic)
            · exact hH1_deg_X i hiX
          have hord := ihn Xc.card hXc_lt' (by omega) H1 hH1_free hH1_deg2
          omega
        · have hOx1 : Ox.card = 1 := by have := Finset.card_pos.mpr hOx_ne; omega
          by_cases hY2 : Xc.card + 1 < n
          · have hH1_deg1 : ∀ i : Fin Xc.card, 1 ≤ H1.outDeg i := fun i => by
              rcases Finset.mem_insert.mp (e i).2 with hic | hiX
              · have := hH1_deg_c i hic; omega
              · have := hH1_deg_X i hiX; omega
            obtain ⟨Htilde, _, _, ht_free, ht_deg⟩ :=
              out_clone_homomorphism_deficit (d := 2) H1 hH1_free hH1_deg1
            have hΔ_le : ∑ i : Fin Xc.card, (2 - H1.outDeg i) ≤ 1 := by
              let ic : Fin Xc.card := e.symm ⟨c, Finset.mem_insert_self c X⟩
              have hzero : ∀ i : Fin Xc.card, i ≠ ic → 2 - H1.outDeg i = 0 := fun i hne => by
                have hiX : (e i).1 ∈ X := by
                  rcases Finset.mem_insert.mp (e i).2 with hic | hiX
                  · exact absurd (e.injective (Subtype.ext (by simpa [ic] using hic))) hne
                  · exact hiX
                have := hH1_deg_X i hiX; omega
              rw [Finset.sum_eq_single ic (fun i _ hne => hzero i hne) (fun h => absurd (Finset.mem_univ ic) h)]
              have := hH1_deg1 ic; omega
            have hord := ihn (Xc.card + ∑ i : Fin Xc.card, (2 - H1.outDeg i)) (by omega) (by omega)
              Htilde ht_free ht_deg
            omega
          · have hY_card : (Finset.univ \ Xc).card = 1 := by
              have hsp := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Xc)
              simp only [Finset.card_univ, Fintype.card_fin] at hsp; omega
            obtain ⟨y1, hy1_eq⟩ := Finset.card_eq_one.mp hY_card
            have hy1_not_Xc : y1 ∉ Xc := by
              have : y1 ∈ Finset.univ \ Xc := by rw [hy1_eq]; exact Finset.mem_singleton_self y1
              exact (Finset.mem_sdiff.mp this).2
            have hy1_ne_c : y1 ≠ c := fun h => hy1_not_Xc (h ▸ Finset.mem_insert_self c X)
            have hy1_not_X : y1 ∉ X := fun h => hy1_not_Xc (Finset.mem_insert_of_mem h)
            have hmem_all : ∀ w : Fin n, w ∈ X ∨ w = c ∨ w = y1 := fun w => by
              by_cases hw : w ∈ Xc
              · rcases Finset.mem_insert.mp hw with hwc | hwX
                · exact Or.inr (Or.inl hwc)
                · exact Or.inl hwX
              · have : w ∈ Finset.univ \ Xc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
                rw [hy1_eq, Finset.mem_singleton] at this
                exact Or.inr (Or.inr this)
            have hc_to_y1 : D.adj c y1 = true := by
              by_contra hno
              have hsub : D.outNbrs c ⊆ Ox := fun w hw => by
                have hadj := (Finset.mem_filter.mp hw).2
                rcases hmem_all w with hwX | hwc | hwy
                · exact Finset.mem_filter.mpr ⟨hwX, hadj⟩
                · rw [hwc, D.irrefl] at hadj; cases hadj
                · rw [hwy] at hadj; exact absurd hadj hno
              have hle := Finset.card_le_card hsub
              have hdc := hdeg c; dsimp [OrientedDigraph.outDeg] at hdc; omega
            have hy1_in_c : ∀ u : Fin n, D.adj u y1 = true → u = c := fun u huy => by
              rcases hmem_all u with huX | huc | huy1
              · rcases hXclosed u huX y1 huy with h1 | h2
                · exact absurd h1 hy1_not_X
                · exact absurd h2 hy1_ne_c
              · exact huc
              · rw [huy1, D.irrefl] at huy; cases huy
            have hc_in_X : ∀ u : Fin n, D.adj u c = true → u ∈ X := fun u huc => by
              rcases hmem_all u with huX | huc' | huy1
              · exact huX
              · rw [huc', D.irrefl] at huc; cases huc
              · rw [huy1, D.antisymm c y1 hc_to_y1] at huc; cases huc
            by_cases hIc2 : 2 ≤ (D.inNbrs c).card
            · obtain ⟨s1, hs1, s2, hs2, hsne⟩ := Finset.one_lt_card.mp (by omega : 1 < (D.inNbrs c).card)
              have hs1X : s1 ∈ X := hc_in_X s1 (Finset.mem_filter.mp hs1).2
              have hs2X : s2 ∈ X := hc_in_X s2 (Finset.mem_filter.mp hs2).2
              let Four : Finset (Fin n) := {c, y1, s1, s2}
              have hFour_card : Four.card = 4 := by
                have hc_ne_s1 : c ≠ s1 := fun h => hcnotX (h ▸ hs1X)
                have hc_ne_s2 : c ≠ s2 := fun h => hcnotX (h ▸ hs2X)
                have hy_ne_s1 : y1 ≠ s1 := fun h => hy1_not_X (h ▸ hs1X)
                have hy_ne_s2 : y1 ≠ s2 := fun h => hy1_not_X (h ▸ hs2X)
                simp [Four, hy1_ne_c.symm, hc_ne_s1, hc_ne_s2, hy_ne_s1, hy_ne_s2, hsne]
              have hFour_disj : Disjoint (sinkhornClosedOutBall D (m - 2) x_min) Four :=
                Finset.disjoint_left.mpr fun w hwB hwF => by
                  obtain ⟨k, hkm2, hwk⟩ := (Finset.mem_filter.mp hwB).2
                  simp only [Four, Finset.mem_insert, Finset.mem_singleton] at hwF
                  rcases hwF with hwc | hwy | hws1 | hws2
                  · rw [hwc] at hwk
                    exact hfree ⟨k + 1, by omega, by omega, c, ⟨x_min, hcx, hwk⟩⟩
                  · rw [hwy] at hwk
                    have hk1 : 1 ≤ k := by
                      by_contra h0; have hk0 : k = 0 := by omega
                      rw [hk0] at hwk
                      change x_min = y1 at hwk; exact hy1_not_X (hwk ▸ hx_min_mem)
                    have hpen : ∀ (t : ℕ) (a b : Fin n), D.hasWalk (t + 1) a b →
                        ∃ u : Fin n, D.hasWalk t a u ∧ D.adj u b = true := by
                      intro t; induction t with
                      | zero => rintro a b ⟨z, haz, hzb⟩; change z = b at hzb; subst hzb; exact ⟨a, rfl, haz⟩
                      | succ t iht =>
                          rintro a b ⟨z, haz, hzb⟩
                          obtain ⟨u, hzu, hub⟩ := iht z b hzb
                          exact ⟨u, ⟨z, haz, hzu⟩, hub⟩
                    obtain ⟨u, hxu, huy⟩ := hpen (k - 1) x_min y1 (by rwa [Nat.sub_add_cancel hk1])
                    have huc : u = c := hy1_in_c u huy
                    rw [huc] at hxu
                    have hcyc : D.hasWalk k c c := by
                      have h1 : D.hasWalk ((k - 1) + 1) c c := ⟨x_min, hcx, hxu⟩
                      rwa [Nat.sub_add_cancel hk1] at h1
                    exact hfree ⟨k, by omega, by omega, c, hcyc⟩
                  · rw [hws1] at hwk
                    have hs1c := (Finset.mem_filter.mp hs1).2
                    exact hfree ⟨k + 2, by omega, by omega, c,
                      ⟨x_min, hcx, D.hasWalk_trans hwk (show D.hasWalk 1 s1 c from ⟨c, hs1c, rfl⟩)⟩⟩
                  · rw [hws2] at hwk
                    have hs2c := (Finset.mem_filter.mp hs2).2
                    exact hfree ⟨k + 2, by omega, by omega, c,
                      ⟨x_min, hcx, D.hasWalk_trans hwk (show D.hasWalk 1 s2 c from ⟨c, hs2c, rfl⟩)⟩⟩
              have hle := Finset.card_le_univ (sinkhornClosedOutBall D (m - 2) x_min ∪ Four)
              rw [Finset.card_union_of_disjoint hFour_disj, hFour_card] at hle
              have hB := hball_m1 x_min (m - 2) (by omega)
              simp only [Fintype.card_fin] at hle; omega
            · -- `|I_D(c)| ≤ 1`: induce `HX := D[X]`, deficit `Δ_2(HX) ≤ 1`, out-clone has size `≤ |X| + 1 = n - 1`!
              let eX : Fin X.card ≃ X := X.equivFin.symm
              let HX := inducedSubDigraph D X
              have hHX_free : ¬HX.hasDirectedCycleLe m := inducedSubDigraph_qfree D X hfree
              have hHX_deg1 : ∀ i : Fin X.card, 1 ≤ HX.outDeg i := fun i => by
                rw [inducedSubDigraph_outDeg_eq D X i]; exact hX_deg1 (eX i).1 (eX i).2
              have hHX_deg2_of_no_c : ∀ i : Fin X.card, D.adj (eX i).1 c = false → 2 ≤ HX.outDeg i :=
                fun i hnoc => by
                  rw [inducedSubDigraph_outDeg_eq D X i]
                  have hsub : D.outNbrs (eX i).1 ⊆ X.filter fun w => D.adj (eX i).1 w = true := fun w hw => by
                    have hadj := (Finset.mem_filter.mp hw).2
                    rcases hXclosed (eX i).1 (eX i).2 w hadj with hwX | hwc
                    · exact Finset.mem_filter.mpr ⟨hwX, hadj⟩
                    · rw [hwc, hnoc] at hadj; cases hadj
                  have hle := Finset.card_le_card hsub
                  have hde := hdeg (eX i).1; dsimp [OrientedDigraph.outDeg, eX] at hle hde; omega
              have hΔ_le : ∑ i : Fin X.card, (2 - HX.outDeg i) ≤ 1 := by
                calc ∑ i : Fin X.card, (2 - HX.outDeg i)
                    ≤ ∑ i : Fin X.card, if D.adj (eX i).1 c = true then (1 : ℕ) else 0 :=
                        Finset.sum_le_sum fun i _ => by
                          split_ifs with hadj
                          · have := hHX_deg1 i; omega
                          · have hnoc : D.adj (eX i).1 c = false := Bool.eq_false_iff.mpr hadj
                            have := hHX_deg2_of_no_c i hnoc; omega
                  _ = (Finset.univ.filter fun i : Fin X.card => D.adj (eX i).1 c = true).card := by
                        rw [Finset.card_filter]
                  _ ≤ (D.inNbrs c).card := by
                        refine Finset.card_le_card_of_injOn (fun i => (eX i).1)
                          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
                          (fun _ _ _ _ h => eX.injective (Subtype.ext h))
                  _ ≤ 1 := by omega
              obtain ⟨Htilde, _, _, ht_free, ht_deg⟩ :=
                out_clone_homomorphism_deficit (d := 2) HX hHX_free hHX_deg1
              have hord := ihn (X.card + ∑ i : Fin X.card, (2 - HX.outDeg i)) (by omega) (by omega)
                Htilde ht_free ht_deg
              omega
    · -- Subcase `κ(D) ≥ 2`: every vertex has `inDeg w ≥ 2`, so `|B_{m-1}^+(v)| + |I_D(v)| ≥ 2m + 1`!
      push Not at hcut
      have hin2 : ∀ w : Fin n, 2 ≤ D.inDeg w := fun w => by
        by_contra hlt_in
        have hn_ge5 : 5 ≤ n := by have := hPm1.1 n hn D hfree_m1 hdeg; omega
        by_cases hin0 : (D.inNbrs w).card = 0
        · obtain ⟨z, hzne⟩ : ∃ z : Fin n, z ≠ w := by
            by_contra hall; push Not at hall
            have : (Finset.univ : Finset (Fin n)).card ≤ 1 :=
              (Finset.card_le_card fun z _ => Finset.mem_singleton.mpr (hall z)).trans
                (by simp)
            simp at this; omega
          obtain ⟨k, hwk⟩ := hsc z w
          have hk1 : 1 ≤ k := by
            by_contra h0; have hk0 : k = 0 := by omega
            rw [hk0] at hwk; exact hzne hwk
          have hpen : ∀ (t : ℕ) (a b : Fin n), D.hasWalk (t + 1) a b →
              ∃ u : Fin n, D.adj u b = true := by
            intro t; induction t with
            | zero => rintro a b ⟨x, hax, hxb⟩; change x = b at hxb; subst hxb; exact ⟨a, hax⟩
            | succ t iht => rintro a b ⟨x, _, hxb⟩; exact iht x b hxb
          obtain ⟨u, huw⟩ := hpen (k - 1) z w (by rwa [Nat.sub_add_cancel hk1])
          have hu_in : u ∈ D.inNbrs w := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huw⟩
          have hpos := Finset.card_pos.mpr ⟨u, hu_in⟩
          omega
        · have hin1 : (D.inNbrs w).card = 1 := by dsimp [OrientedDigraph.inDeg] at hlt_in; omega
          obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hin1
          let X : Finset (Fin n) := (Finset.univ.erase w).erase c
          have hc_ne_w : c ≠ w := fun h => by
            have hc_mem : c ∈ D.inNbrs w := by rw [hc_eq]; exact Finset.mem_singleton_self c
            have hadj := (Finset.mem_filter.mp hc_mem).2
            rw [h, D.irrefl] at hadj; cases hadj
          have hX_card : X.card = n - 2 := by
            have hc_in : c ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨hc_ne_w, Finset.mem_univ c⟩
            rw [Finset.card_erase_of_mem hc_in, Finset.card_erase_of_mem (Finset.mem_univ w),
              Finset.card_univ, Fintype.card_fin]; omega
          have hX_ne : X.Nonempty := Finset.card_pos.mp (by omega)
          have hc_not_X : c ∉ X := Finset.notMem_erase c _
          have hXc_lt : (insert c X).card < n := by
            rw [Finset.card_insert_of_notMem hc_not_X]; omega
          obtain ⟨u, huX, z, huz, hznotX, hznec⟩ := hcut X c hX_ne hc_not_X hXc_lt
          have hzw : z = w := by
            by_contra hne
            exact hznotX (Finset.mem_erase.mpr ⟨hznec, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ z⟩⟩)
          rw [hzw] at huz
          have hu_in : u ∈ D.inNbrs w := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huz⟩
          rw [hc_eq, Finset.mem_singleton] at hu_in
          exact hc_not_X (hu_in ▸ huX)
      let v0 : Fin n := ⟨0, hn⟩
      have hdisj : Disjoint (sinkhornClosedOutBall D (m - 1) v0) (D.inNbrs v0) :=
        Finset.disjoint_left.mpr fun u huB huI => by
          obtain ⟨k, hkm1, hwk⟩ := (Finset.mem_filter.mp huB).2
          have huv := (Finset.mem_filter.mp huI).2
          exact hfree ⟨k + 1, by omega, by omega, v0, D.hasWalk_trans hwk (show D.hasWalk 1 u v0 from ⟨v0, huv, rfl⟩)⟩
      have hle := Finset.card_le_univ (sinkhornClosedOutBall D (m - 1) v0 ∪ D.inNbrs v0)
      rw [Finset.card_union_of_disjoint hdisj] at hle
      have hB := hball_m1 v0 (m - 1) le_rfl
      have hI := hin2 v0; dsimp [OrientedDigraph.inDeg] at hI
      simp only [Fintype.card_fin] at hle; omega

private lemma deltaOutGe2_step2_ball (m : ℕ) (hm3 : 3 ≤ m)
    (hPa : ∀ (n : ℕ) (_hn : 0 < n) (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe m → (∀ v : Fin n, 2 ≤ D.outDeg v) → 2 * m + 1 ≤ n)
    (hPm1_ball : ∀ (n : ℕ) (_hn : 0 < n) (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe (m - 1) → (∀ v : Fin n, 2 ≤ D.outDeg v) →
      ∀ (v : Fin n) (t : ℕ), t ≤ m - 1 → 2 * t + 1 ≤ (sinkhornClosedOutBall D t v).card) :
    ∀ (n : ℕ) (_hn : 0 < n) (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe m → (∀ v : Fin n, 2 ≤ D.outDeg v) →
      ∀ (v : Fin n) (t : ℕ), t ≤ m → 2 * t + 1 ≤ (sinkhornClosedOutBall D t v).card := by
  intro n hn D hfree hdeg v t ht
  have hfree_m1 : ¬D.hasDirectedCycleLe (m - 1) := fun ⟨k, hk1, hkl, u, hw⟩ =>
    hfree ⟨k, hk1, by omega, u, hw⟩
  by_cases htm : t ≤ m - 1
  · exact hPm1_ball n hn D hfree_m1 hdeg v t htm
  · have hteq : t = m := by omega
    rw [hteq]
    by_contra hlt
    have hBm_le : (sinkhornClosedOutBall D m v).card ≤ 2 * m := by omega
    have hBm1_ge : 2 * (m - 1) + 1 ≤ (sinkhornClosedOutBall D (m - 1) v).card :=
      hPm1_ball n hn D hfree_m1 hdeg v (m - 1) le_rfl
    have hsub_m1 : sinkhornClosedOutBall D (m - 1) v ⊆ sinkhornClosedOutBall D m v := fun w hw => by
      obtain ⟨k, hk, hwk⟩ := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, by omega, hwk⟩⟩
    let Nm : Finset (Fin n) := sinkhornClosedOutBall D m v \ sinkhornClosedOutBall D (m - 1) v
    have hNm_card : Nm.card + (sinkhornClosedOutBall D (m - 1) v).card = (sinkhornClosedOutBall D m v).card :=
      Finset.card_sdiff_add_card_eq_card hsub_m1
    have hNm_le1 : Nm.card ≤ 1 := by omega
    by_cases hNm0 : Nm.card = 0
    · have hBm1_closed : ∀ u ∈ sinkhornClosedOutBall D (m - 1) v, ∀ w : Fin n,
          D.adj u w = true → w ∈ sinkhornClosedOutBall D (m - 1) v := fun u hu w huw => by
        obtain ⟨k, hk, hwk⟩ := (Finset.mem_filter.mp hu).2
        have hwBm : w ∈ sinkhornClosedOutBall D m v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨k + 1, by omega, D.hasWalk_trans hwk (show D.hasWalk 1 u w from ⟨w, huw, rfl⟩)⟩⟩
        by_contra hnot
        have hpos := Finset.card_pos.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hwBm, hnot⟩⟩
        dsimp [Nm] at hNm0; omega
      let B := sinkhornClosedOutBall D (m - 1) v
      have hB_card : B.card = (sinkhornClosedOutBall D (m - 1) v).card := rfl
      have hDB_deg : ∀ i : Fin B.card, 2 ≤ (inducedSubDigraph D B).outDeg i := fun i => by
        rw [inducedSubDigraph_outDeg_eq D B i]
        have hsub : D.outNbrs (B.equivFin.symm i).1 ⊆ B.filter fun w => D.adj (B.equivFin.symm i).1 w = true :=
          fun w hw => Finset.mem_filter.mpr ⟨hBm1_closed _ (B.equivFin.symm i).2 w (Finset.mem_filter.mp hw).2,
            (Finset.mem_filter.mp hw).2⟩
        exact (hdeg _).trans (Finset.card_le_card hsub)
      have hord := hPa B.card (by omega) (inducedSubDigraph D B) (inducedSubDigraph_qfree D B hfree) hDB_deg
      omega
    · have hNm1 : Nm.card = 1 := by omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hNm1
      have hv_mem : v ∈ sinkhornClosedOutBall D (m - 1) v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, by omega, rfl⟩⟩
      let S := (sinkhornClosedOutBall D (m - 1) v).erase v
      have hS_card : S.card = 2 * m - 2 := by
        rw [Finset.card_erase_of_mem hv_mem]; omega
      let eS : Fin S.card ≃ S := S.equivFin.symm
      let HS := inducedSubDigraph D S
      have hHS_free : ¬HS.hasDirectedCycleLe m := inducedSubDigraph_qfree D S hfree
      have hno_to_v : ∀ u ∈ S, D.adj u v = false := fun u hu => by
        by_contra h
        have huv : D.adj u v = true := by cases h1 : D.adj u v <;> simp_all
        obtain ⟨k, hkm1, hwk⟩ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2
        exact hfree ⟨k + 1, by omega, by omega, v, D.hasWalk_trans hwk (show D.hasWalk 1 u v from ⟨v, huv, rfl⟩)⟩
      have hout_to_S_or_z : ∀ u ∈ S, ∀ w : Fin n, D.adj u w = true → w ∈ S ∨ w = z := fun u hu w huw => by
        obtain ⟨k, hkm1, hwk⟩ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2
        have hwBm : w ∈ sinkhornClosedOutBall D m v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨k + 1, by omega, D.hasWalk_trans hwk (show D.hasWalk 1 u w from ⟨w, huw, rfl⟩)⟩⟩
        by_cases hwB1 : w ∈ sinkhornClosedOutBall D (m - 1) v
        · left
          refine Finset.mem_erase.mpr ⟨fun h => ?_, hwB1⟩
          rw [h, hno_to_v u hu] at huw; cases huw
        · right
          have : w ∈ Nm := Finset.mem_sdiff.mpr ⟨hwBm, hwB1⟩
          rw [hz_eq, Finset.mem_singleton] at this; exact this
      have hHS_deg1 : ∀ i : Fin S.card, 1 ≤ HS.outDeg i := fun i => by
        rw [inducedSubDigraph_outDeg_eq D S i]
        have hsub : D.outNbrs (eS i).1 ⊆ insert z (S.filter fun w => D.adj (eS i).1 w = true) := fun w hw => by
          rcases hout_to_S_or_z (eS i).1 (eS i).2 w (Finset.mem_filter.mp hw).2 with hwS | hwz
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwS, (Finset.mem_filter.mp hw).2⟩)
          · rw [hwz]; exact Finset.mem_insert_self z _
        have hc := Finset.card_le_card hsub
        have hl := Finset.card_insert_le z (S.filter fun w => D.adj (eS i).1 w = true)
        have hde := hdeg (eS i).1; dsimp [eS, OrientedDigraph.outDeg] at hc hl hde ⊢; omega
      have hHS_deg2_inner : ∀ i : Fin S.card, (eS i).1 ∈ sinkhornClosedOutBall D (m - 2) v → 2 ≤ HS.outDeg i :=
        fun i hi2 => by
          rw [inducedSubDigraph_outDeg_eq D S i]
          have hsub : D.outNbrs (eS i).1 ⊆ S.filter fun w => D.adj (eS i).1 w = true := fun w hw => by
            have huw := (Finset.mem_filter.mp hw).2
            rcases hout_to_S_or_z (eS i).1 (eS i).2 w huw with hwS | hwz
            · exact Finset.mem_filter.mpr ⟨hwS, huw⟩
            · rw [hwz] at huw
              obtain ⟨k, hkm2, hwk⟩ := (Finset.mem_filter.mp hi2).2
              have hzB1 : z ∈ sinkhornClosedOutBall D (m - 1) v :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  ⟨k + 1, by omega, D.hasWalk_trans hwk (show D.hasWalk 1 _ z from ⟨z, huw, rfl⟩)⟩⟩
              have hzNm : z ∈ Nm := by rw [hz_eq]; exact Finset.mem_singleton_self z
              exact absurd hzB1 (Finset.mem_sdiff.mp hzNm).2
          have hle := Finset.card_le_card hsub
          have hde := hdeg (eS i).1; dsimp [eS, OrientedDigraph.outDeg] at hle hde ⊢; omega
      have hΔ_le : ∑ i : Fin S.card, (2 - HS.outDeg i) ≤ 2 := by
        let Inner : Finset (Fin S.card) := Finset.univ.filter fun i => (eS i).1 ∈ sinkhornClosedOutBall D (m - 2) v
        have hInner_card : (sinkhornClosedOutBall D (m - 2) v).card - 1 ≤ Inner.card := by
          have hsub_er : (sinkhornClosedOutBall D (m - 2) v).erase v ⊆ S := fun w hw => by
            refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, ?_⟩
            obtain ⟨k, hkm2, hwk⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, by omega, hwk⟩⟩
          have hcard_er : ((sinkhornClosedOutBall D (m - 2) v).erase v).card = (sinkhornClosedOutBall D (m - 2) v).card - 1 :=
            Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, by omega, rfl⟩⟩)
          rw [← hcard_er]
          let toS : Fin n → Fin S.card := fun w =>
            if hw : w ∈ S then eS.symm ⟨w, hw⟩ else ⟨0, by omega⟩
          have htoS_val : ∀ w (hw : w ∈ S), (eS (toS w)).1 = w := fun w hw => by
            simp only [toS, hw, ↓reduceDIte, eS.apply_symm_apply]
          refine Finset.card_le_card_of_injOn toS ?_ ?_
          · intro w hw
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [htoS_val w (hsub_er hw)]; exact (Finset.mem_erase.mp hw).2
          · intro w1 hw1 w2 hw2 heq
            have hval := congrArg (fun k => (eS k).1) heq
            rwa [htoS_val w1 (hsub_er hw1), htoS_val w2 (hsub_er hw2)] at hval
        have hB2 := hPm1_ball n hn D hfree_m1 hdeg v (m - 2) (by omega)
        have hsum_le : ∑ i : Fin S.card, (2 - HS.outDeg i) ≤
            ∑ i : Fin S.card, if i ∈ Inner then (0 : ℕ) else 1 := Finset.sum_le_sum fun i _ => by
          split_ifs with hi
          · have := hHS_deg2_inner i (Finset.mem_filter.mp hi).2; omega
          · have := hHS_deg1 i; omega
        have hsum_eq : ∑ i : Fin S.card, (if i ∈ Inner then (0 : ℕ) else 1) = S.card - Inner.card := by
          have h1 : ∑ i : Fin S.card, (if i ∈ Inner then (0 : ℕ) else 1) =
              (Finset.univ.filter fun i : Fin S.card => i ∉ Inner).card := by
            rw [Finset.card_filter]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
          have h2 : (Finset.univ.filter fun i : Fin S.card => i ∉ Inner) = Finset.univ \ Inner := by
            ext i; simp
          rw [h1, h2, Finset.card_sdiff_of_subset (Finset.subset_univ Inner), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨Htilde, _, _, ht_free, ht_deg⟩ :=
        out_clone_homomorphism_deficit (d := 2) HS hHS_free hHS_deg1
      have hord := hPa (S.card + ∑ i : Fin S.card, (2 - HS.outDeg i)) (by omega) Htilde ht_free ht_deg
      omega

private lemma deltaOutGe2_simultaneous_induction :
    ∀ m : ℕ, 1 ≤ m →
      (∀ (n : ℕ) (_hn : 0 < n) (D : OrientedDigraph n),
        ¬D.hasDirectedCycleLe m → (∀ v : Fin n, 2 ≤ D.outDeg v) → 2 * m + 1 ≤ n) ∧
      (∀ (n : ℕ) (_hn : 0 < n) (D : OrientedDigraph n),
        ¬D.hasDirectedCycleLe m → (∀ v : Fin n, 2 ≤ D.outDeg v) →
        ∀ (v : Fin n) (t : ℕ), t ≤ m → 2 * t + 1 ≤ (sinkhornClosedOutBall D t v).card) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1
    by_cases hm_eq1 : m = 1
    · subst hm_eq1; exact deltaOutGe2_base1
    by_cases hm_eq2 : m = 2
    · subst hm_eq2; exact deltaOutGe2_base2
    have hm3 : 3 ≤ m := by omega
    have hPa := deltaOutGe2_step1_order m hm3 ih
    exact ⟨hPa, deltaOutGe2_step2_ball m hm3 hPa (ih (m - 1) (by omega) (by omega)).2⟩

/-- **Theorem 2B(1) — Self-Contained All-`q` Pointwise Ball Growth & `CH(q)` for ALL `δ⁺ ≥ 2`:**
    For EVERY finite nonempty arbitrarily irregular `QFree(q)` digraph (`q ≥ 1`) with `δ⁺(D) ≥ 2`:
    `2q + 1 ≤ n` AND for every vertex `v` and every `m ≥ 0`, `2 * min m q + 1 ≤ |B_m^+(v)|`! -/
theorem deltaOutGe2_allQ_pointwise_ball_growth {n q : ℕ} (hn : 0 < n) (hq : 1 ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q) (hdeg : ∀ v : Fin n, 2 ≤ D.outDeg v) :
    2 * q + 1 ≤ n ∧
    ∀ (v : Fin n) (m : ℕ), 2 * min m q + 1 ≤ (sinkhornClosedOutBall D m v).card := by
  have h := deltaOutGe2_simultaneous_induction q hq
  refine ⟨h.1 n hn D hfree hdeg, fun v m => ?_⟩
  by_cases hmq : m ≤ q
  · rw [min_eq_left hmq]; exact h.2 n hn D hfree hdeg v m hmq
  · rw [min_eq_right (by omega : q ≤ m)]
    have hq_ge := h.2 n hn D hfree hdeg v q le_rfl
    have hmono : sinkhornClosedOutBall D q v ⊆ sinkhornClosedOutBall D m v := fun w hw => by
      obtain ⟨k, hkq, hwk⟩ := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, by omega, hwk⟩⟩
    exact hq_ge.trans (Finset.card_le_card hmono)

/-- **Theorem 2B(2) — Unconditional All-`q`, All-`β` Gibbs–Perron Closure for ALL `δ⁺ ≥ 2` Digraphs:**
    Every strongly connected arbitrarily irregular `QFree(q)` digraph (`q ≥ 1`) with `δ⁺(D) ≥ 2`
    obeys `sinkhornBenchmark q 2 β ≤ gibbsPerronFreeEnergy D hsc β` for ALL `β ≥ 0`! -/
theorem deltaOutGe2_allQ_gibbsPerron_closure {n q : ℕ} (hn : 0 < n) (hq : 1 ≤ q)
    (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    (hfree : ¬D.hasDirectedCycleLe q) (hdeg : ∀ v : Fin n, 2 ≤ D.outDeg v)
    {β : ℝ} (hβ : 0 ≤ β) :
    sinkhornBenchmark q 2 β ≤ gibbsPerronFreeEnergy D hsc β := by
  have hball := (deltaOutGe2_allQ_pointwise_ball_growth hn hq D hfree hdeg).2
  let M : ℝ := 1 + (2 : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β)
  have hM_pos : 0 < M := by
    have : 0 ≤ (2 : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    linarith
  have hMu : ∀ v : Fin n, M * 1 ≤ ∑ w : Fin n, gibbsKernel D hsc β v w * 1 := fun v => by
    simp only [mul_one, gibbsKernel, Matrix.of_apply]
    have hball_v : ∀ m : ℕ, min m q * 2 + 1 ≤
        (Finset.univ.filter fun w : Fin n => dirDist D hsc v w ≤ m).card := fun m => by
      rw [← sinkhornClosedOutBall_eq_dirDist D hsc m v]
      have := hball v m; omega
    simpa [M] using row_gibbs_sum_ge_of_ball_growth D hsc v 2 hball_v hβ
  exact gibbsPerron_collatz_wielandt_lower hn D hsc β (u := fun _ => (1 : ℝ))
    (fun _ => zero_lt_one) hM_pos hMu

/-! ==========================================================================
    §5.28A.6. Universal Stationary In-Degree Law & Bilateral Half-Girth
              Entropic `CH(3)` / `CH(4)` (Thm T4)
    ========================================================================== -/

/-- Exact time-reversal entropy identity for the simple random walk `P = rwMat D`. -/
private lemma time_reversal_entropy_eq {n : ℕ} (D : OrientedDigraph n)
    (hdeg : ∀ i : Fin n, 1 ≤ D.outDeg i)
    {π : Fin n → ℝ} (hπ_pos : ∀ i : Fin n, 0 < π i) (hstat : IsStationaryFor π (rwMat D)) :
    let Prev : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => π j * rwMat D j i / π i
    ∑ i : Fin n, π i * shannonEntropy (Prev i) = ∑ i : Fin n, π i * Real.log (D.outDeg i : ℝ) := by
  intro Prev
  have hP_st := rwMat_isRowStochastic D hdeg
  have hsum_P : ∑ j : Fin n, π j * shannonEntropy (rwMat D j) =
      ∑ j : Fin n, π j * Real.log (D.outDeg j : ℝ) :=
    Finset.sum_congr rfl fun j _ => by rw [shannonEntropy_rwMat_row_local D hdeg j]
  rw [← hsum_P]
  unfold shannonEntropy
  simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  have hpt : ∀ i j : Fin n, π i * (Prev i j * Real.log (Prev i j)) =
      π j * rwMat D j i * Real.log (rwMat D j i) + π j * rwMat D j i * Real.log (π j) -
        π j * rwMat D j i * Real.log (π i) := fun i j => by
    simp only [Prev, Matrix.of_apply]
    by_cases hp0 : rwMat D j i = 0
    · simp [hp0]
    · have hp_pos : 0 < rwMat D j i := lt_of_le_of_ne (hP_st.1 j i) (Ne.symm hp0)
      have hmul : π i * (π j * rwMat D j i / π i) = π j * rwMat D j i := by
        field_simp [(hπ_pos i).ne']
      rw [← mul_assoc, hmul, Real.log_div (mul_pos (hπ_pos j) hp_pos).ne' (hπ_pos i).ne',
        Real.log_mul (hπ_pos j).ne' hp_pos.ne']
      ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, π j * rwMat D j i * Real.log (rwMat D j i) =
      ∑ j : Fin n, ∑ i : Fin n, π j * (rwMat D j i * Real.log (rwMat D j i)) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i : Fin n, ∑ j : Fin n, π j * rwMat D j i * Real.log (π j) =
      ∑ j : Fin n, π j * Real.log (π j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ i : Fin n, π j * rwMat D j i * Real.log (π j)
        = (π j * Real.log (π j)) * ∑ i : Fin n, rwMat D j i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = π j * Real.log (π j) := by rw [hP_st.2 j, mul_one]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, π j * rwMat D j i * Real.log (π i) =
      ∑ i : Fin n, π i * Real.log (π i) :=
    Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hstat i]
  rw [h1, h2, h3]; ring

/-- **Theorem T4(1) — Universal Stationary In-Degree Geometric-Mean Law (2-Line Proof):**
    On EVERY strongly connected oriented digraph `D` with positive stationary law `π` of `rwMat D`,
    `∑_i π_i log d⁺(i) ≤ ∑_i π_i log d⁻(i)`, and consequently `geomOutDeg D π ≤ ∑_i π_i d⁻(i)`. -/
theorem stationary_log_inDeg_ge_log_outDeg {n : ℕ} (D : OrientedDigraph n)
    (hdeg : ∀ i : Fin n, 1 ≤ D.outDeg i)
    {π : Fin n → ℝ} (hπ_pos : ∀ i : Fin n, 0 < π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hstat : IsStationaryFor π (rwMat D)) :
    (∑ i : Fin n, π i * Real.log (D.outDeg i : ℝ)) ≤
      (∑ i : Fin n, π i * Real.log (D.inDeg i : ℝ)) ∧
    geomOutDeg D π ≤ ∑ i : Fin n, π i * (D.inDeg i : ℝ) := by
  have hP_st := rwMat_isRowStochastic D hdeg
  let Prev : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => π j * rwMat D j i / π i
  have hPrev_st : IsRowStochastic Prev :=
    ⟨fun i j => div_nonneg (mul_nonneg (hπ_pos j).le (hP_st.1 j i)) (hπ_pos i).le,
     fun i => by simp only [Prev, Matrix.of_apply, ← Finset.sum_div, hstat i, div_self (hπ_pos i).ne']⟩
  -- For each `i`, `Prev i` is supported on `D.inNbrs i`, so `D.inDeg i ≥ 1` and `H(Prev i) ≤ log d⁻(i)`.
  have hin_pos : ∀ i : Fin n, 1 ≤ D.inDeg i := fun i => by
    by_contra h0
    have hemp : D.inNbrs i = ∅ := Finset.card_eq_zero.mp (by dsimp [OrientedDigraph.inDeg] at h0; omega)
    have hsum0 : ∑ j : Fin n, Prev i j = 0 := Finset.sum_eq_zero fun j _ => by
      have hnot : D.adj j i ≠ true := fun hadj => by
        have : j ∈ D.inNbrs i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj⟩
        rw [hemp] at this; exact Finset.notMem_empty j this
      simp [Prev, rwMat, OrientedDigraph.adjMat, hnot]
    linarith [hPrev_st.2 i]
  have hrow_ent : ∀ i : Fin n, shannonEntropy (Prev i) ≤ Real.log (D.inDeg i : ℝ) := fun i => by
    have hd_pos : (0 : ℝ) < (D.inDeg i : ℝ) := by exact_mod_cast (by have := hin_pos i; omega : 0 < D.inDeg i)
    -- Apply `p - q ≤ p log (p / q)` on `j ∈ D.inNbrs i` with `q = 1 / d⁻(i)`!
    have hpt : ∀ j ∈ D.inNbrs i,
        Prev i j - 1 / (D.inDeg i : ℝ) ≤ Prev i j * Real.log (Prev i j * (D.inDeg i : ℝ)) := fun j _ => by
      by_cases hp0 : Prev i j = 0
      · simp only [hp0, zero_sub, zero_mul]; linarith [div_pos one_pos hd_pos]
      · have hp_pos : 0 < Prev i j := lt_of_le_of_ne (hPrev_st.1 i j) (Ne.symm hp0)
        have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos one_pos hd_pos) hp_pos)
        have hinv : Real.log ((1 / (D.inDeg i : ℝ)) / Prev i j) =
            -Real.log (Prev i j * (D.inDeg i : ℝ)) := by
          rw [Real.log_div (div_pos one_pos hd_pos).ne' hp_pos.ne',
            Real.log_div one_ne_zero hd_pos.ne', Real.log_one, zero_sub,
            Real.log_mul hp_pos.ne' hd_pos.ne']; ring
        rw [hinv] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
        have hsimp : Prev i j * (1 / (D.inDeg i : ℝ) / Prev i j - 1) =
            1 / (D.inDeg i : ℝ) - Prev i j := by field_simp [hp_pos.ne', hd_pos.ne']
        rw [hsimp] at hmul; linarith
    have hsum_le := Finset.sum_le_sum hpt
    have hsupp : ∀ j : Fin n, j ∉ D.inNbrs i → Prev i j = 0 := fun j hj => by
      have hnot : D.adj j i ≠ true := fun hadj => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj⟩)
      simp [Prev, rwMat, OrientedDigraph.adjMat, hnot]
    have hsum_P : ∑ j ∈ D.inNbrs i, Prev i j = 1 := by
      rw [← hPrev_st.2 i, ← Finset.sum_subset (Finset.subset_univ (D.inNbrs i))]
      exact fun j _ hj => hsupp j hj
    have hlhs : ∑ j ∈ D.inNbrs i, (Prev i j - 1 / (D.inDeg i : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_P, Finset.sum_const, nsmul_eq_mul]
      change 1 - (D.inDeg i : ℝ) * (1 / (D.inDeg i : ℝ)) = 0
      field_simp [hd_pos.ne']; ring
    have hrhs : ∑ j ∈ D.inNbrs i, Prev i j * Real.log (Prev i j * (D.inDeg i : ℝ)) =
        -shannonEntropy (Prev i) + Real.log (D.inDeg i : ℝ) := by
      have hpt2 : ∀ j ∈ D.inNbrs i, Prev i j * Real.log (Prev i j * (D.inDeg i : ℝ)) =
          Prev i j * Real.log (Prev i j) + Prev i j * Real.log (D.inDeg i : ℝ) := fun j _ => by
        by_cases hp0 : Prev i j = 0
        · simp [hp0]
        · rw [Real.log_mul hp0 hd_pos.ne']; ring
      rw [Finset.sum_congr rfl hpt2, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_P, one_mul]
      unfold shannonEntropy
      have hsum_ent : ∑ j ∈ D.inNbrs i, Prev i j * Real.log (Prev i j) =
          ∑ j : Fin n, Prev i j * Real.log (Prev i j) :=
        Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by simp [hsupp j hj]
      linarith
    linarith
  have hlog_ineq : (∑ i : Fin n, π i * Real.log (D.outDeg i : ℝ)) ≤
      (∑ i : Fin n, π i * Real.log (D.inDeg i : ℝ)) := by
    rw [← time_reversal_entropy_eq D hdeg hπ_pos hstat]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow_ent i) (hπ_pos i).le
  refine ⟨hlog_ineq, ?_⟩
  -- Jensen: `exp(∑ π_i log d⁻(i)) ≤ ∑ π_i d⁻(i)` via `log x ≤ x - 1`!
  let E : ℝ := ∑ i : Fin n, π i * (D.inDeg i : ℝ)
  have hE_pos : 0 < E := by
    calc 0 < ∑ i : Fin n, π i * (1 : ℝ) := by simp [hπ_sum]
      _ ≤ E := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast hin_pos i) (hπ_pos i).le
  have hlogE : ∑ i : Fin n, π i * Real.log (D.inDeg i : ℝ) ≤ Real.log E := by
    have hpt : ∀ i : Fin n, π i * (Real.log (D.inDeg i : ℝ) - Real.log E) ≤
        π i * ((D.inDeg i : ℝ) / E - 1) := fun i => by
      have hd_pos : (0 : ℝ) < (D.inDeg i : ℝ) := by exact_mod_cast (by have := hin_pos i; omega : 0 < D.inDeg i)
      have h1 := Real.log_le_sub_one_of_pos (div_pos hd_pos hE_pos)
      rw [Real.log_div hd_pos.ne' hE_pos.ne'] at h1
      exact mul_le_mul_of_nonneg_left h1 (hπ_pos i).le
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    have hlhs : ∑ i : Fin n, π i * (Real.log (D.inDeg i : ℝ) - Real.log E) =
        (∑ i : Fin n, π i * Real.log (D.inDeg i : ℝ)) - Real.log E := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ_sum, one_mul]
    have hrhs : ∑ i : Fin n, π i * ((D.inDeg i : ℝ) / E - 1) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, hπ_sum, ← mul_div_assoc, ← Finset.sum_div]
      exact sub_eq_zero.mpr (div_self hE_pos.ne')
    linarith
  dsimp [geomOutDeg]
  calc Real.exp (∑ i : Fin n, π i * Real.log (D.outDeg i : ℝ))
      ≤ Real.exp (Real.log E) := Real.exp_le_exp.mpr (hlog_ineq.trans hlogE)
    _ = E := Real.exp_log hE_pos

/-- **Theorem T4(3) — Bilateral Half-Girth Markov–Sinkhorn Theorem:**
    Let `D` be strongly connected `QFree(q)` (`q ≥ 2`) with positive stationary law `π` of `rwMat D`.
    If `D` is `⌈q/2⌉`-shortcut-free (no two distinct walks of lengths `r < s ≤ (q + 1) / 2` share
    endpoints), then `log(1 + q * d_geom(π)) ≤ H(π)` (and hence `q * d_geom(π) + 1 ≤ n`). -/
theorem bilateral_halfGirth_entropy_ge_log_q_dgeom {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    (hfree : ¬D.hasDirectedCycleLe q) (hdeg : ∀ i : Fin n, 1 ≤ D.outDeg i)
    (hsf : ∀ (r s : ℕ), r < s → s ≤ (q + 1) / 2 →
      ∀ (i j : Fin n), D.hasWalk r i j → ¬D.hasWalk s i j)
    {π : Fin n → ℝ} (hπ_pos : ∀ i : Fin n, 0 < π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hstat : IsStationaryFor π (rwMat D)) :
    Real.log (1 + (q : ℝ) * geomOutDeg D π) ≤ shannonEntropy π ∧
    1 + (q : ℝ) * geomOutDeg D π ≤ (n : ℝ) := by
  have hπ : IsProbVec π := ⟨fun i => (hπ_pos i).le, hπ_sum⟩
  let P := rwMat D
  have hP_st : IsRowStochastic P := rwMat_isRowStochastic D hdeg
  let Prev : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => π j * P j i / π i
  have hPrev_st : IsRowStochastic Prev :=
    ⟨fun i j => div_nonneg (mul_nonneg (hπ_pos j).le (hP_st.1 j i)) (hπ_pos i).le,
     fun i => by simp only [Prev, Matrix.of_apply, ← Finset.sum_div, P, hstat i, div_self (hπ_pos i).ne']⟩
  have hPrev_stat : IsStationaryFor π Prev := fun j => by
    simp only [Prev, Matrix.of_apply]
    have hpt : ∀ i : Fin n, π i * (π j * P j i / π i) = π j * P j i := fun i => by
      field_simp [(hπ_pos i).ne']
    simp_rw [hpt, ← Finset.mul_sum, hP_st.2 j, mul_one]
  have hPpow := rowStoch_pow_local P hP_st hstat
  have hRpow := rowStoch_pow_local Prev hPrev_st hPrev_stat
  -- Support characterizations of `P^m` and `(Prev)^r`:
  have hP_supp : ∀ (m : ℕ) (i j : Fin n), (P ^ m) i j ≠ 0 → D.hasWalk m i j := by
    intro m; induction m with
    | zero =>
        intro i j hne; simp only [pow_zero, Matrix.one_apply] at hne
        by_contra h; change i ≠ j at h; exact hne (by simp [h])
    | succ m ih =>
        intro i j hne
        rw [pow_succ, Matrix.mul_apply] at hne
        have hex : ∃ k : Fin n, (P ^ m) i k * P k j ≠ 0 := by
          by_contra hall; push Not at hall
          exact hne (Finset.sum_eq_zero fun k _ => hall k)
        obtain ⟨k, hk⟩ := hex
        have h1 : (P ^ m) i k ≠ 0 := left_ne_zero_of_mul hk
        have h2 : P k j ≠ 0 := right_ne_zero_of_mul hk
        have hadj : D.adj k j = true := by
          by_contra hno
          exact h2 (by simp [P, rwMat, OrientedDigraph.adjMat, hno])
        exact D.hasWalk_trans (ih i k h1) ⟨j, hadj, rfl⟩
  have hR_supp : ∀ (r : ℕ) (i j : Fin n), (Prev ^ r) i j ≠ 0 → D.hasWalk r j i := by
    intro r; induction r with
    | zero =>
        intro i j hne; simp only [pow_zero, Matrix.one_apply] at hne
        by_contra h; change j ≠ i at h; exact hne (by simp [Ne.symm h])
    | succ r ih =>
        intro i j hne
        rw [pow_succ, Matrix.mul_apply] at hne
        have hex : ∃ k : Fin n, (Prev ^ r) i k * Prev k j ≠ 0 := by
          by_contra hall; push Not at hall
          exact hne (Finset.sum_eq_zero fun k _ => hall k)
        obtain ⟨k, hk⟩ := hex
        have h1 : (Prev ^ r) i k ≠ 0 := left_ne_zero_of_mul hk
        have h2 : Prev k j ≠ 0 := right_ne_zero_of_mul hk
        have hadj : D.adj j k = true := by
          by_contra hno
          exact h2 (by simp [Prev, P, rwMat, OrientedDigraph.adjMat, hno])
        exact ⟨k, hadj, ih i k h1⟩
  -- Split `q = a + b` with `a = q / 2`, `b = (q + 1) / 2`!
  let a : ℕ := q / 2
  let b : ℕ := (q + 1) / 2
  have hab : a + b = q := by omega
  have ha_le_b : a ≤ b := by omega
  -- Pack the `q + 1` kernels `K : Fin (q + 1) → Matrix (Fin n) (Fin n) ℝ`:
  -- `0 ↦ 1`, `1..a ↦ P^m`, `a+1..q ↦ Prev^(m - a)`.
  let K : Fin (q + 1) → Matrix (Fin n) (Fin n) ℝ := fun idx =>
    if idx.1 = 0 then (1 : Matrix (Fin n) (Fin n) ℝ)
    else if idx.1 ≤ a then P ^ idx.1
    else Prev ^ (idx.1 - a)
  have hK_st : ∀ idx : Fin (q + 1), IsRowStochastic (K idx) ∧ IsStationaryFor π (K idx) := fun idx => by
    dsimp [K]
    split_ifs
    · exact hPpow 0
    · exact hPpow idx.1
    · exact hRpow (idx.1 - a)
  -- Pairwise disjointness of supports across ALL `q + 1` kernels!
  have hK_disj : ∀ (u v : Fin (q + 1)), u ≠ v → ∀ (i j : Fin n), K u i j = 0 ∨ K v i j = 0 := by
    intro u v huv i j
    by_contra hboth; push Not at hboth
    obtain ⟨hu_ne, hv_ne⟩ := hboth
    have hclass : ∀ (idx : Fin (q + 1)), K idx i j ≠ 0 →
        (idx.1 = 0 ∧ i = j) ∨
        (1 ≤ idx.1 ∧ idx.1 ≤ a ∧ D.hasWalk idx.1 i j) ∨
        (a + 1 ≤ idx.1 ∧ idx.1 ≤ q ∧ D.hasWalk (idx.1 - a) j i) := fun idx hne => by
      dsimp [K] at hne
      split_ifs at hne with h0 hle
      · left; refine ⟨h0, ?_⟩
        by_contra hij; exact hne (by simp [hij])
      · right; left; exact ⟨by omega, hle, hP_supp idx.1 i j hne⟩
      · right; right; exact ⟨by omega, by omega, hR_supp (idx.1 - a) i j hne⟩
    have hval_ne : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
    rcases hclass u hu_ne with ⟨hu0, rfl⟩ | ⟨hu1, hua, hwu⟩ | ⟨hua, huq, hwu⟩ <;>
      rcases hclass v hv_ne with ⟨hv0, hvij⟩ | ⟨hv1, hva, hwv⟩ | ⟨hva, hvq, hwv⟩
    · exact hval_ne (by omega)
    · exact hfree ⟨v.1, hv1, by omega, i, hwv⟩
    · exact hfree ⟨v.1 - a, by omega, by omega, i, hwv⟩
    · subst hvij; exact hfree ⟨u.1, hu1, by omega, i, hwu⟩
    · rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact hsf u.1 v.1 hlt (by omega) i j hwu hwv
      · exact hsf v.1 u.1 hgt (by omega) i j hwv hwu
    · exact hfree ⟨u.1 + (v.1 - a), by omega, by omega, i, D.hasWalk_trans hwu hwv⟩
    · subst hvij; exact hfree ⟨u.1 - a, by omega, by omega, i, hwu⟩
    · exact hfree ⟨v.1 + (u.1 - a), by omega, by omega, i, D.hasWalk_trans hwv hwu⟩
    · rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact hsf (u.1 - a) (v.1 - a) (by omega) (by omega) j i hwu hwv
      · exact hsf (v.1 - a) (u.1 - a) (by omega) (by omega) j i hwv hwu
  -- Mix `Q = ∑ idx, c idx • K idx` with `c 0 = 1 / Z`, `c idx = dg / Z` (`idx ≠ 0`)!
  let dg : ℝ := geomOutDeg D π
  have hdg_pos : 0 < dg := Real.exp_pos _
  let Z : ℝ := 1 + (q : ℝ) * dg
  have hZ_pos : 0 < Z := by positivity
  let c : Fin (q + 1) → ℝ := fun idx => if idx.1 = 0 then 1 / Z else dg / Z
  have hc_pos : ∀ idx : Fin (q + 1), 0 < c idx := fun idx => by dsimp [c]; split_ifs <;> positivity
  let idx0 : Fin (q + 1) := ⟨0, Nat.succ_pos q⟩
  have hc_sum : ∑ idx : Fin (q + 1), c idx = 1 := by
    rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ idx0)]
    have h0 : c idx0 = 1 / Z := by simp [c, idx0]
    have hrest : ∑ idx ∈ Finset.univ.erase idx0, c idx = (q : ℝ) * (dg / Z) := by
      have h1 : ∀ idx ∈ Finset.univ.erase idx0, c idx = dg / Z := fun idx hidx => by
        have hne : idx.1 ≠ 0 := fun h => (Finset.mem_erase.mp hidx).1 (Fin.ext h)
        simp only [c, hne, ↓reduceIte]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ idx0),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [h0, hrest]; dsimp [Z]; field_simp [hZ_pos.ne']
  let Q : Matrix (Fin n) (Fin n) ℝ := ∑ idx : Fin (q + 1), c idx • K idx
  have hQ_st : IsRowStochastic Q := by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun idx _ => mul_nonneg (hc_pos idx).le ((hK_st idx).1.1 i j)
    · simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, fun idx => (hK_st idx).1.2 i, mul_one]; exact hc_sum
  have hQ_stat : IsStationaryFor π Q := fun j => by
    simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ idx : Fin (q + 1), ∑ i : Fin n, π i * (c idx * K idx i j) = c idx * π j := fun idx => by
      calc ∑ i : Fin n, π i * (c idx * K idx i j) = c idx * ∑ i : Fin n, π i * K idx i j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = c idx * π j := by rw [(hK_st idx).2 j]
    simp_rw [h1, ← Finset.sum_mul, hc_sum, one_mul]
  -- Exact disjoint-support entropy decomposition of `Q`:
  have hH_Q : ∑ i : Fin n, π i * shannonEntropy (Q i) =
      (-∑ idx : Fin (q + 1), c idx * Real.log (c idx)) +
        ∑ idx : Fin (q + 1), c idx * (∑ i : Fin n, π i * shannonEntropy (K idx i)) := by
    have hpt : ∀ i j : Fin n, Q i j * Real.log (Q i j) =
        ∑ idx : Fin (q + 1), c idx * K idx i j * (Real.log (c idx) + Real.log (K idx i j)) := fun i j => by
      by_cases hall0 : ∀ idx : Fin (q + 1), K idx i j = 0
      · have hQ0 : Q i j = 0 := by
          simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          exact Finset.sum_eq_zero fun idx _ => by rw [hall0 idx, mul_zero]
        rw [hQ0, zero_mul]
        exact (Finset.sum_eq_zero fun idx _ => by rw [hall0 idx, mul_zero, zero_mul]).symm
      · push Not at hall0
        obtain ⟨u0, hu0_ne⟩ := hall0
        have hothers : ∀ idx : Fin (q + 1), idx ≠ u0 → K idx i j = 0 := fun idx hne =>
          (hK_disj idx u0 hne i j).resolve_right hu0_ne
        have hQ_eq : Q i j = c u0 * K u0 i j := by
          simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single u0 (fun idx _ hne => by rw [hothers idx hne, mul_zero])
            (fun h => absurd (Finset.mem_univ u0) h)]
        rw [hQ_eq, Real.log_mul (hc_pos u0).ne' (lt_of_le_of_ne ((hK_st u0).1.1 i j) (Ne.symm hu0_ne)).ne']
        rw [Finset.sum_eq_single u0 (fun idx _ hne => by rw [hothers idx hne, mul_zero, zero_mul])
          (fun h => absurd (Finset.mem_univ u0) h)]
    have hrow : ∀ i : Fin n, shannonEntropy (Q i) =
        (-∑ idx : Fin (q + 1), c idx * Real.log (c idx)) +
          ∑ idx : Fin (q + 1), c idx * shannonEntropy (K idx i) := fun i => by
      unfold shannonEntropy
      simp_rw [hpt i, mul_add]
      rw [Finset.sum_comm]
      have hsplit : ∑ idx : Fin (q + 1), ∑ j : Fin n,
            (c idx * K idx i j * Real.log (c idx) + c idx * K idx i j * Real.log (K idx i j)) =
          (∑ idx : Fin (q + 1), c idx * Real.log (c idx)) +
          ∑ idx : Fin (q + 1), c idx * ∑ j : Fin n, K idx i j * Real.log (K idx i j) := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun idx _ => ?_
          calc ∑ j : Fin n, c idx * K idx i j * Real.log (c idx)
              = (c idx * Real.log (c idx)) * ∑ j : Fin n, K idx i j := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            _ = c idx * Real.log (c idx) := by rw [(hK_st idx).1.2 i, mul_one]
        · refine Finset.sum_congr rfl fun idx _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit]; simp_rw [mul_neg, Finset.sum_neg_distrib]; ring
    simp_rw [hrow, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ_sum, one_mul]
    congr 1
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun i _ => by ring
  -- Lower bound each `idx ≠ idx0` entropy by `log dg`:
  have hK_ent : ∀ idx : Fin (q + 1), idx ≠ idx0 →
      Real.log dg ≤ ∑ i : Fin n, π i * shannonEntropy (K idx i) := fun idx hne => by
    have hne0 : idx.1 ≠ 0 := fun h => hne (Fin.ext h)
    have hlog_dg : Real.log dg = ∑ i : Fin n, π i * Real.log (D.outDeg i : ℝ) := Real.log_exp _
    dsimp [K]
    simp only [hne0, ↓reduceIte]
    split_ifs with hle
    · rw [hlog_dg]
      have hP1 : ∑ i : Fin n, π i * Real.log (D.outDeg i : ℝ) =
          ∑ i : Fin n, π i * shannonEntropy (P i) :=
        Finset.sum_congr rfl fun i _ => by rw [shannonEntropy_rwMat_row_local D hdeg i]
      rw [hP1]
      exact markov_pow_entropy_ge_one_step_local P hP_st hπ hstat (by omega)
    · rw [hlog_dg, ← time_reversal_entropy_eq D hdeg hπ_pos hstat]
      exact markov_pow_entropy_ge_one_step_local Prev hPrev_st hπ hPrev_stat (by omega)
  have hK0_ent : ∑ i : Fin n, π i * shannonEntropy (K idx0 i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hH0 : shannonEntropy (K idx0 i) = 0 := by
        unfold shannonEntropy
        have : ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j *
            Real.log ((1 : Matrix (Fin n) (Fin n) ℝ) i j) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp only [Matrix.one_apply]; split_ifs <;> simp
        simp [K, idx0, this]
      rw [hH0, mul_zero]
  have hlogZ_le : Real.log Z ≤ sinkhornPrimalObj D hsc π 0 Q := by
    unfold sinkhornPrimalObj
    simp only [zero_mul, sub_zero, hH_Q]
    rw [← Finset.add_sum_erase Finset.univ (fun idx => c idx * Real.log (c idx)) (Finset.mem_univ idx0),
      ← Finset.add_sum_erase Finset.univ (fun idx => c idx * ∑ i : Fin n, π i * shannonEntropy (K idx i))
        (Finset.mem_univ idx0), hK0_ent, mul_zero, zero_add]
    have h0_log : c idx0 * Real.log (c idx0) = -(1 / Z) * Real.log Z := by
      simp only [c, idx0, ↓reduceIte, Real.log_div one_ne_zero hZ_pos.ne', Real.log_one, zero_sub]; ring
    have hrest_log : ∑ idx ∈ Finset.univ.erase idx0, c idx * Real.log (c idx) =
        (q : ℝ) * (dg / Z) * (Real.log dg - Real.log Z) := by
      have h1 : ∀ idx ∈ Finset.univ.erase idx0, c idx * Real.log (c idx) =
          (dg / Z) * (Real.log dg - Real.log Z) := fun idx hidx => by
        have hne0 : idx.1 ≠ 0 := fun h => (Finset.mem_erase.mp hidx).1 (Fin.ext h)
        simp only [c, hne0, ↓reduceIte, Real.log_div hdg_pos.ne' hZ_pos.ne']
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ idx0),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    have hrest_ent : (q : ℝ) * (dg / Z) * Real.log dg ≤
        ∑ idx ∈ Finset.univ.erase idx0, c idx * ∑ i : Fin n, π i * shannonEntropy (K idx i) := by
      calc (q : ℝ) * (dg / Z) * Real.log dg
          = ∑ idx ∈ Finset.univ.erase idx0, c idx * Real.log dg := by
              have h1 : ∀ idx ∈ Finset.univ.erase idx0, c idx * Real.log dg = (dg / Z) * Real.log dg :=
                fun idx hidx => by
                  have hne0 : idx.1 ≠ 0 := fun h => (Finset.mem_erase.mp hidx).1 (Fin.ext h)
                  simp only [c, hne0, ↓reduceIte]
              rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ idx0),
                Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]; ring
        _ ≤ ∑ idx ∈ Finset.univ.erase idx0, c idx * ∑ i : Fin n, π i * shannonEntropy (K idx i) :=
              Finset.sum_le_sum fun idx hidx =>
                mul_le_mul_of_nonneg_left (hK_ent idx (Finset.mem_erase.mp hidx).1) (hc_pos idx).le
    have hid : -(-(1 / Z) * Real.log Z + (q : ℝ) * (dg / Z) * (Real.log dg - Real.log Z)) +
        (q : ℝ) * (dg / Z) * Real.log dg = Real.log Z := by
      have hZ_comb : (1 / Z + (q : ℝ) * (dg / Z)) = 1 := by dsimp [Z]; field_simp [hZ_pos.ne']
      calc -(-(1 / Z) * Real.log Z + (q : ℝ) * (dg / Z) * (Real.log dg - Real.log Z)) +
            (q : ℝ) * (dg / Z) * Real.log dg
          = (1 / Z + (q : ℝ) * (dg / Z)) * Real.log Z := by ring
        _ = Real.log Z := by rw [hZ_comb, one_mul]
    rw [h0_log, hrest_log]; linarith
  have hPhi0 : Real.log Z ≤ shannonEntropy π := by
    rw [← sinkhornFreeEnergy_zero_eq_shannonEntropy hn D hsc hπ_pos hπ_sum]
    exact hlogZ_le.trans (sinkhornFreeEnergy_ge_of_feasible hn D hsc hπ 0 Q hQ_st hQ_stat)
  refine ⟨hPhi0, ?_⟩
  have hle_log := hPhi0.trans (shannonEntropy_nonneg_and_le_log hn hπ).2
  exact (Real.log_le_log_iff hZ_pos (by exact_mod_cast hn)).mp hle_log

/-- A digraph is transitive-triangle-free (`TT-free`) if `u → v` and `v → w` imply `¬(u → w)`. -/
def IsTTFree {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ u v w : Fin n, D.adj u v = true → D.adj v w = true → D.adj u w = false

private lemma ttFree_unrestricted_chQ_entropic {n q d : ℕ} (hn : 0 < n) (hq2 : 2 ≤ q) (hq4 : q ≤ 4)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q) (htt : IsTTFree D)
    (hdeg : ∀ v : Fin n, d ≤ D.outDeg v) :
    q * d + 1 ≤ n := by
  by_cases hd0 : d = 0
  · subst hd0; omega
  obtain ⟨C, hC_ne, hC_closed, hC_sc⟩ := exists_sink_scc_local hn D
  let m : ℕ := C.card
  have hm : 0 < m := Finset.card_pos.mpr hC_ne
  let e : Fin m ≃ C := C.equivFin.symm
  let DC : OrientedDigraph m :=
    { adj := fun i j => D.adj (e i).1 (e j).1
      irrefl := fun i => D.irrefl (e i).1
      antisymm := fun i j hij => D.antisymm (e i).1 (e j).1 hij }
  have hDC_walk : ∀ (k : ℕ) (i j : Fin m), DC.hasWalk k i j ↔ D.hasWalk k (e i).1 (e j).1 := by
    intro k; induction k with
    | zero =>
        intro i j; constructor
        · intro h; change i = j at h; subst h; rfl
        · intro h; exact e.injective (Subtype.ext h)
    | succ k ih =>
        intro i j; constructor
        · rintro ⟨w, hiw, hwj⟩; exact ⟨(e w).1, hiw, (ih w j).mp hwj⟩
        · rintro ⟨w, hiw, hwj⟩
          have hwC := hC_closed (e i).1 (e i).2 w hiw
          refine ⟨e.symm ⟨w, hwC⟩, ?_, (ih _ j).mpr ?_⟩
          · change D.adj (e i).1 (e (e.symm ⟨w, hwC⟩)).1 = true
            simpa [e.apply_symm_apply] using hiw
          · simpa [e.apply_symm_apply] using hwj
  have hDC_sc : IsStronglyConnected DC := fun i j => by
    obtain ⟨k, hw⟩ := hC_sc (e i).1 (e i).2 (e j).1 (e j).2
    exact ⟨k, (hDC_walk k i j).mpr hw⟩
  have hDC_free : ¬DC.hasDirectedCycleLe q := fun ⟨k, hk1, hkq, i, hw⟩ =>
    hfree ⟨k, hk1, hkq, (e i).1, (hDC_walk k i i).mp hw⟩
  have hDC_deg : ∀ i : Fin m, d ≤ DC.outDeg i := fun i => by
    have heq : DC.outDeg i = D.outDeg (e i).1 :=
      Finset.card_bij (fun j _ => (e j).1)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => e.injective (Subtype.ext h))
        (fun v hv =>
          let hvC := hC_closed (e i).1 (e i).2 v (Finset.mem_filter.mp hv).2
          ⟨e.symm ⟨v, hvC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change D.adj (e i).1 (e (e.symm ⟨v, hvC⟩)).1 = true
            simpa [e.apply_symm_apply] using (Finset.mem_filter.mp hv).2⟩,
            by simp [e.apply_symm_apply]⟩)
    rw [heq]; exact hdeg (e i).1
  have hDC_sf : ∀ (r s : ℕ), r < s → s ≤ (q + 1) / 2 →
      ∀ (i j : Fin m), DC.hasWalk r i j → ¬DC.hasWalk s i j := by
    intro r s hrs hs i j hwr hws
    have hs2 : s ≤ 2 := by omega
    by_cases hr0 : r = 0
    · subst hr0; change i = j at hwr; subst hwr
      exact hDC_free ⟨s, by omega, by omega, i, hws⟩
    · have hr1 : r = 1 := by omega
      have hs_eq2 : s = 2 := by omega
      subst hr1; subst hs_eq2
      obtain ⟨w1, hiw1, hw1j⟩ := hwr
      obtain ⟨v, hiv, w2, hv2, hw2j⟩ := hws
      change w1 = j at hw1j; change w2 = j at hw2j
      rw [hw1j] at hiw1; rw [hw2j] at hv2
      have hfalse := htt (e i).1 (e v).1 (e j).1 hiv hv2
      rw [hfalse] at hiw1; cases hiw1
  have hdeg1 : ∀ i : Fin m, 1 ≤ DC.outDeg i := fun i => (by omega : 1 ≤ d).trans (hDC_deg i)
  have hP_st := rwMat_isRowStochastic DC hdeg1
  obtain ⟨π, hπ_nn, hπ_sum, hstat⟩ := exists_stationary_dist hm (rwMat DC) hP_st.1 hP_st.2
  have hπ_pos := stationary_pos_of_sc DC hDC_sc hdeg1 ⟨hπ_nn, hπ_sum⟩ hstat
  have hbilat := (bilateral_halfGirth_entropy_ge_log_q_dgeom hm hq2 DC hDC_sc hDC_free hdeg1
    hDC_sf hπ_pos hπ_sum hstat).2
  have hdg_ge : (d : ℝ) ≤ geomOutDeg DC π := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hlog : Real.log (d : ℝ) ≤ ∑ i : Fin m, π i * Real.log (DC.outDeg i : ℝ) := by
      calc Real.log (d : ℝ) = ∑ i : Fin m, π i * Real.log (d : ℝ) := by rw [← Finset.sum_mul, hπ_sum, one_mul]
        _ ≤ ∑ i : Fin m, π i * Real.log (DC.outDeg i : ℝ) := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (Real.log_le_log hd_pos (by exact_mod_cast hDC_deg i)) (hπ_pos i).le
    calc (d : ℝ) = Real.exp (Real.log (d : ℝ)) := (Real.exp_log hd_pos).symm
      _ ≤ geomOutDeg DC π := Real.exp_le_exp.mpr hlog
  have hm_ge_R : 1 + (q : ℝ) * (d : ℝ) ≤ (m : ℝ) := by nlinarith
  have hm_ge : q * d + 1 ≤ m := by
    have h1 : ((q * d + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith
    exact_mod_cast h1
  have hm_le_n : m ≤ n := by simpa [m] using Finset.card_le_univ C
  omega

/-- **Unconditional Entropic Proof of Unrestricted Non-Eulerian TT-Free `CH(3)`:**
    Every finite nonempty TT-free oriented `QFree(3)` digraph (arbitrarily irregular and
    non-Eulerian, not even assumed strongly connected!) with minimum out-degree `≥ d` has `n ≥ 3d + 1`! -/
theorem ttFree_unrestricted_ch3_entropic {n d : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3) (htt : IsTTFree D) (hdeg : ∀ v : Fin n, d ≤ D.outDeg v) :
    3 * d + 1 ≤ n :=
  ttFree_unrestricted_chQ_entropic hn (by omega) (by omega) D hfree htt hdeg

/-- **Unconditional Entropic Proof of Unrestricted Non-Eulerian TT-Free `CH(4)`:**
    Every finite nonempty TT-free oriented `QFree(4)` digraph (arbitrarily irregular and
    non-Eulerian, not even assumed strongly connected!) with minimum out-degree `≥ d` has `n ≥ 4d + 1`! -/
theorem ttFree_unrestricted_ch4_entropic {n d : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (htt : IsTTFree D) (hdeg : ∀ v : Fin n, d ≤ D.outDeg v) :
    4 * d + 1 ≤ n :=
  ttFree_unrestricted_chQ_entropic hn (by omega) le_rfl D hfree htt hdeg

/-! ==========================================================================
    §5.28A.7. Non-Stationary Disjoint-Support & `q`-Permutation-Transportable
              Variational Closure (Thms 3A–3B)
    ========================================================================== -/

/-- **Theorem 3A (0-Ambiguity Non-Stationary Variational Closure):**
    If `K 0 = 1, K 1, ..., K q` are `x`-stationary row-stochastic Markov kernels with
    pairwise disjoint supports, `supp(K m) ⊆ {d_D ≤ m}`, and conditional entropy
    `∑_i x_i H(K m i) ≥ log d_eff` for `1 ≤ m ≤ q`, then for ALL `β ≥ 0`:
    `B_{q, d_eff}(β) ≤ Φ_Sink(D, x; β) ≤ Φ_max(D; β)`! -/
theorem nonstationary_disjoint_variational_closure {n q : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) {x : Fin n → ℝ} (hx : IsProbVec x) {d_eff : ℝ} (hd_pos : 0 < d_eff)
    (K : Fin (q + 1) → Matrix (Fin n) (Fin n) ℝ)
    (hK0 : K ⟨0, Nat.succ_pos q⟩ = 1)
    (hK_st : ∀ m : Fin (q + 1), IsRowStochastic (K m))
    (hK_stat : ∀ m : Fin (q + 1), IsStationaryFor x (K m))
    (hK_dist : ∀ (m : Fin (q + 1)) (i j : Fin n), K m i j ≠ 0 → dirDist D hsc i j ≤ m.1)
    (hK_disj : ∀ (u v : Fin (q + 1)), u ≠ v → ∀ (i j : Fin n), K u i j = 0 ∨ K v i j = 0)
    (hK_ent : ∀ m : Fin (q + 1), 1 ≤ m.1 → Real.log d_eff ≤ ∑ i : Fin n, x i * shannonEntropy (K m i))
    {β : ℝ} (hβ : 0 ≤ β) :
    sinkhornBenchmark q d_eff β ≤ sinkhornFreeEnergy D hsc x β ∧
    sinkhornBenchmark q d_eff β ≤ gibbsPerronFreeEnergy D hsc β := by
  let Z : ℝ := 1 + d_eff * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β)
  have hZ_pos : 0 < Z := by
    have : 0 ≤ d_eff * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) :=
      mul_nonneg hd_pos.le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    linarith
  let idx0 : Fin (q + 1) := ⟨0, Nat.succ_pos q⟩
  let c : Fin (q + 1) → ℝ := fun m =>
    if m.1 = 0 then 1 / Z else d_eff * Real.exp (-(m.1 : ℝ) * β) / Z
  have hc_pos : ∀ m : Fin (q + 1), 0 < c m := fun m => by dsimp [c]; split_ifs <;> positivity
  have hsum_erase_eq : ∀ f : ℕ → ℝ,
      ∑ m ∈ Finset.univ.erase idx0, f m.1 = ∑ m ∈ Finset.Icc 1 q, f m := fun f =>
    Finset.sum_bij (fun m _ => m.1)
      (fun m hm => Finset.mem_Icc.mpr ⟨by
        have hne : m.1 ≠ 0 := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h)
        omega, by omega⟩)
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, by have := (Finset.mem_Icc.mp hk).2; omega⟩,
        Finset.mem_erase.mpr ⟨fun h => by
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hval : k = 0 := congrArg Fin.val h
          omega, Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ => rfl)
  have hc_sum : ∑ m : Fin (q + 1), c m = 1 := by
    rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ idx0)]
    have h0 : c idx0 = 1 / Z := by simp [c, idx0]
    have hrest : ∑ m ∈ Finset.univ.erase idx0, c m =
        (d_eff * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β)) / Z := by
      have h1 : ∀ m ∈ Finset.univ.erase idx0, c m = d_eff * Real.exp (-(m.1 : ℝ) * β) / Z := fun m hm => by
        have hne : m.1 ≠ 0 := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h)
        simp only [c, hne, ↓reduceIte]
      rw [Finset.sum_congr rfl h1, hsum_erase_eq (fun k => d_eff * Real.exp (-(k : ℝ) * β) / Z),
        ← Finset.sum_div, ← Finset.mul_sum]
    rw [h0, hrest, ← add_div]
    exact div_self hZ_pos.ne'
  let Q : Matrix (Fin n) (Fin n) ℝ := ∑ m : Fin (q + 1), c m • K m
  have hQ_st : IsRowStochastic Q := by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun m _ => mul_nonneg (hc_pos m).le ((hK_st m).1 i j)
    · simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, fun m => (hK_st m).2 i, mul_one]; exact hc_sum
  have hQ_stat : IsStationaryFor x Q := fun j => by
    simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ m : Fin (q + 1), ∑ i : Fin n, x i * (c m * K m i j) = c m * x j := fun m => by
      calc ∑ i : Fin n, x i * (c m * K m i j) = c m * ∑ i : Fin n, x i * K m i j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = c m * x j := by rw [hK_stat m j]
    simp_rw [h1, ← Finset.sum_mul, hc_sum, one_mul]
  -- Exact disjoint-support entropy of `Q`:
  have hH_Q : ∑ i : Fin n, x i * shannonEntropy (Q i) =
      (-∑ m : Fin (q + 1), c m * Real.log (c m)) +
        ∑ m : Fin (q + 1), c m * (∑ i : Fin n, x i * shannonEntropy (K m i)) := by
    have hpt : ∀ i j : Fin n, Q i j * Real.log (Q i j) =
        ∑ m : Fin (q + 1), c m * K m i j * (Real.log (c m) + Real.log (K m i j)) := fun i j => by
      by_cases hall0 : ∀ m : Fin (q + 1), K m i j = 0
      · have hQ0 : Q i j = 0 := by
          simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          exact Finset.sum_eq_zero fun m _ => by rw [hall0 m, mul_zero]
        rw [hQ0, zero_mul]
        exact (Finset.sum_eq_zero fun m _ => by rw [hall0 m, mul_zero, zero_mul]).symm
      · push Not at hall0
        obtain ⟨u0, hu0_ne⟩ := hall0
        have hothers : ∀ m : Fin (q + 1), m ≠ u0 → K m i j = 0 := fun m hne =>
          (hK_disj m u0 hne i j).resolve_right hu0_ne
        have hQ_eq : Q i j = c u0 * K u0 i j := by
          simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single u0 (fun m _ hne => by rw [hothers m hne, mul_zero])
            (fun h => absurd (Finset.mem_univ u0) h)]
        rw [hQ_eq, Real.log_mul (hc_pos u0).ne' (lt_of_le_of_ne ((hK_st u0).1 i j) (Ne.symm hu0_ne)).ne']
        rw [Finset.sum_eq_single u0 (fun m _ hne => by rw [hothers m hne, mul_zero, zero_mul])
          (fun h => absurd (Finset.mem_univ u0) h)]
    have hrow : ∀ i : Fin n, shannonEntropy (Q i) =
        (-∑ m : Fin (q + 1), c m * Real.log (c m)) +
          ∑ m : Fin (q + 1), c m * shannonEntropy (K m i) := fun i => by
      unfold shannonEntropy; simp_rw [hpt i, mul_add]; rw [Finset.sum_comm]
      have hsplit : ∑ m : Fin (q + 1), ∑ j : Fin n,
            (c m * K m i j * Real.log (c m) + c m * K m i j * Real.log (K m i j)) =
          (∑ m : Fin (q + 1), c m * Real.log (c m)) +
          ∑ m : Fin (q + 1), c m * ∑ j : Fin n, K m i j * Real.log (K m i j) := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun m _ => ?_
          calc ∑ j : Fin n, c m * K m i j * Real.log (c m)
              = (c m * Real.log (c m)) * ∑ j : Fin n, K m i j := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            _ = c m * Real.log (c m) := by rw [(hK_st m).2 i, mul_one]
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit]; simp_rw [mul_neg, Finset.sum_neg_distrib]; ring
    simp_rw [hrow, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hx.2, one_mul]
    congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring
  -- Distance cost upper bound:
  have hcost_le : ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * (dirDist D hsc i j : ℝ) ≤
      ∑ m ∈ Finset.univ.erase idx0, (m.1 : ℝ) * c m := by
    have hrow : ∀ i : Fin n, ∑ j : Fin n, Q i j * (dirDist D hsc i j : ℝ) ≤
        ∑ m ∈ Finset.univ.erase idx0, (m.1 : ℝ) * c m := fun i => by
      calc ∑ j : Fin n, Q i j * (dirDist D hsc i j : ℝ)
          = ∑ m : Fin (q + 1), c m * ∑ j : Fin n, K m i j * (dirDist D hsc i j : ℝ) := by
              simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ m : Fin (q + 1), c m * (m.1 : ℝ) := Finset.sum_le_sum fun m _ =>
              mul_le_mul_of_nonneg_left (by
                calc ∑ j : Fin n, K m i j * (dirDist D hsc i j : ℝ)
                    ≤ ∑ j : Fin n, K m i j * (m.1 : ℝ) := Finset.sum_le_sum fun j _ => by
                        by_cases hk0 : K m i j = 0
                        · simp [hk0]
                        · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hK_dist m i j hk0) ((hK_st m).1 i j)
                  _ = (m.1 : ℝ) := by rw [← Finset.sum_mul, (hK_st m).2 i, one_mul]) (hc_pos m).le
        _ = ∑ m ∈ Finset.univ.erase idx0, (m.1 : ℝ) * c m := by
              rw [← Finset.add_sum_erase Finset.univ (fun m : Fin (q + 1) => c m * (m.1 : ℝ)) (Finset.mem_univ idx0)]
              simp only [idx0, Nat.cast_zero, mul_zero, zero_add]
              exact Finset.sum_congr rfl fun m _ => by ring
    calc ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * (dirDist D hsc i j : ℝ)
        = ∑ i : Fin n, x i * ∑ j : Fin n, Q i j * (dirDist D hsc i j : ℝ) :=
            Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i : Fin n, x i * ∑ m ∈ Finset.univ.erase idx0, (m.1 : ℝ) * c m :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hx.1 i)
      _ = ∑ m ∈ Finset.univ.erase idx0, (m.1 : ℝ) * c m := by rw [← Finset.sum_mul, hx.2, one_mul]
  -- Evaluate `log Z ≤ sinkhornPrimalObj D hsc x β Q`:
  have hK0_ent : ∑ i : Fin n, x i * shannonEntropy (K idx0 i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hH0 : shannonEntropy (K idx0 i) = 0 := by
        unfold shannonEntropy; rw [hK0]
        have : ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j *
            Real.log ((1 : Matrix (Fin n) (Fin n) ℝ) i j) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp only [Matrix.one_apply]; split_ifs <;> simp
        linarith
      rw [hH0, mul_zero]
  have hlog_c : ∑ m : Fin (q + 1), c m * Real.log (c m) =
      (∑ m ∈ Finset.univ.erase idx0, c m * Real.log d_eff) -
      β * (∑ m ∈ Finset.univ.erase idx0, (m.1 : ℝ) * c m) - Real.log Z := by
    rw [← Finset.add_sum_erase Finset.univ (fun m => c m * Real.log (c m)) (Finset.mem_univ idx0)]
    have h0 : c idx0 * Real.log (c idx0) = -c idx0 * Real.log Z := by
      simp only [c, idx0, ↓reduceIte, Real.log_div one_ne_zero hZ_pos.ne', Real.log_one, zero_sub]; ring
    have hrest : ∑ m ∈ Finset.univ.erase idx0, c m * Real.log (c m) =
        ∑ m ∈ Finset.univ.erase idx0,
          (c m * Real.log d_eff - β * ((m.1 : ℝ) * c m) - c m * Real.log Z) :=
      Finset.sum_congr rfl fun m hm => by
        have hne : m.1 ≠ 0 := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h)
        have hlog : Real.log (c m) = Real.log d_eff - (m.1 : ℝ) * β - Real.log Z := by
          simp only [c, hne, ↓reduceIte]
          rw [Real.log_div (mul_pos hd_pos (Real.exp_pos _)).ne' hZ_pos.ne',
            Real.log_mul hd_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
        rw [hlog]; ring
    have hZsum : ∑ m ∈ Finset.univ.erase idx0, c m * Real.log Z =
        (∑ m ∈ Finset.univ.erase idx0, c m) * Real.log Z := (Finset.sum_mul ..).symm
    rw [h0, hrest, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hZsum]
    have hc_er : c idx0 + ∑ m ∈ Finset.univ.erase idx0, c m = 1 := by
      rw [Finset.add_sum_erase Finset.univ c (Finset.mem_univ idx0)]; exact hc_sum
    have hcomb : (c idx0 + ∑ m ∈ Finset.univ.erase idx0, c m) * Real.log Z = Real.log Z := by
      rw [hc_er, one_mul]
    linarith
  have hH_ge : (∑ m ∈ Finset.univ.erase idx0, c m * Real.log d_eff) ≤
      ∑ m : Fin (q + 1), c m * (∑ i : Fin n, x i * shannonEntropy (K m i)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0), hK0_ent, mul_zero, zero_add]
    refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (hc_pos m).le
    have hne : m.1 ≠ 0 := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h)
    exact hK_ent m (by omega)
  have hobj : sinkhornBenchmark q d_eff β ≤ sinkhornPrimalObj D hsc x β Q := by
    change Real.log Z ≤ sinkhornPrimalObj D hsc x β Q
    unfold sinkhornPrimalObj
    rw [hH_Q, hlog_c]
    nlinarith
  have hSink := hobj.trans (sinkhornFreeEnergy_ge_of_feasible hn D hsc hx β Q hQ_st hQ_stat)
  exact ⟨hSink, hSink.trans (sinkhornFreeEnergy_le_gibbsPerronFreeEnergy hn D hsc hx β)⟩

/-- **Theorem 3B (`q`-Permutation-Transportable Regular Closure):**
    Let `D` be a `d`-doubly-regular (`d ≥ 1`) strongly connected oriented digraph, and suppose
    there exist permutations `τ 0 = 1, τ 1 = 1, τ 2, ..., τ q` on `Fin n` such that:
    1. Every step `τ m i → τ (m + 1) i` (`1 ≤ m < q`) is an arc of `D` (so `d_D(i, τ m j) ≤ m`
       whenever `D.adj i j = true`), and
    2. The `q + 1` kernels `I` and `A · τ_m` (`1 ≤ m ≤ q`) have pairwise disjoint supports.
    Then `B_{q, d}(β) ≤ Φ_Sink(D, unif; β) ≤ Φ_max(D; β)` for ALL `β ≥ 0`! -/
theorem qPermutation_transportable_sinkhorn_closure {n q d : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    (D : OrientedDigraph n) (hsc : IsStronglyConnected D) (hreg : D.DoublyRegular d)
    (τ : Fin (q + 1) → Equiv.Perm (Fin n))
    (hτ1 : ∀ h1 : 1 < q + 1, τ ⟨1, h1⟩ = 1)
    (hstep : ∀ (m : ℕ) (_hm1 : 1 ≤ m) (hmq : m + 1 < q + 1) (v : Fin n),
      D.adj (τ ⟨m, by omega⟩ v) (τ ⟨m + 1, hmq⟩ v) = true)
    (hdisj_zero : ∀ (m : Fin (q + 1)), 1 ≤ m.1 → ∀ i : Fin n, D.adj i ((τ m).symm i) = false)
    (hdisj_pair : ∀ (u v : Fin (q + 1)), 1 ≤ u.1 → 1 ≤ v.1 → u ≠ v →
      ∀ i j : Fin n, D.adj i ((τ u).symm j) = false ∨ D.adj i ((τ v).symm j) = false)
    {β : ℝ} (hβ : 0 ≤ β) :
    let unif : Fin n → ℝ := fun _ => 1 / (n : ℝ)
    sinkhornBenchmark q (d : ℝ) β ≤ sinkhornFreeEnergy D hsc unif β ∧
    sinkhornBenchmark q (d : ℝ) β ≤ gibbsPerronFreeEnergy D hsc β := by
  intro unif
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hunif : IsProbVec unif := ⟨fun _ => by positivity, by simp [unif, Finset.sum_const, hn_pos.ne']⟩
  have hP_st := rwMat_isRowStochastic D (fun i => by rw [hreg.1 i]; exact hd)
  -- `K 0 = 1`, `K m i j = rwMat D i ((τ m)⁻¹ j)` for `m ≥ 1`.
  let K : Fin (q + 1) → Matrix (Fin n) (Fin n) ℝ := fun m =>
    if m.1 = 0 then (1 : Matrix (Fin n) (Fin n) ℝ)
    else Matrix.of fun i j => rwMat D i ((τ m).symm j)
  have hK0 : K ⟨0, Nat.succ_pos q⟩ = 1 := by simp [K]
  have hK_st : ∀ m : Fin (q + 1), IsRowStochastic (K m) := fun m => by
    dsimp [K]; split_ifs
    · exact ⟨fun i j => by simp only [Matrix.one_apply]; split_ifs <;> norm_num,
        fun i => by simp [Matrix.one_apply]⟩
    · refine ⟨fun i j => hP_st.1 i _, fun i => ?_⟩
      simp only [Matrix.of_apply]
      rw [Equiv.sum_comp (τ m).symm (fun k => rwMat D i k)]
      exact hP_st.2 i
  have hK_stat : ∀ m : Fin (q + 1), IsStationaryFor unif (K m) := fun m j => by
    dsimp [K]; split_ifs
    · simp [Matrix.one_apply]
    · simp only [Matrix.of_apply, unif, ← Finset.mul_sum]
      have hcol : ∑ i : Fin n, rwMat D i ((τ m).symm j) = 1 := by
        have hpt : ∀ i : Fin n, rwMat D i ((τ m).symm j) =
            (if D.adj i ((τ m).symm j) = true then (1 : ℝ) else 0) / (d : ℝ) := fun i => by
          simp [rwMat, OrientedDigraph.adjMat, hreg.1 i]
        simp_rw [hpt, ← Finset.sum_div]
        have hsum : ∑ i : Fin n, (if D.adj i ((τ m).symm j) = true then (1 : ℝ) else 0) = (d : ℝ) := by
          have := hreg.2 ((τ m).symm j)
          dsimp [OrientedDigraph.inDeg, OrientedDigraph.inNbrs] at this
          rw [Finset.sum_boole]; exact_mod_cast this
        rw [hsum, div_self hd_pos.ne']
      rw [hcol, mul_one]
  -- Walk length from `v` to `τ m v` is `m - 1` (for `1 ≤ m`):
  have hτ_walk : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkq : k < q + 1) (v : Fin n),
      D.hasWalk (k - 1) v (τ ⟨k, hkq⟩ v) := by
    intro k; induction k with
    | zero => intro h; omega
    | succ k ih =>
        intro _ hkq v
        by_cases hk0 : k = 0
        · subst hk0; simp [hτ1 hkq]; rfl
        · have hprev := ih (by omega) (by omega) v
          have hst := hstep k (by omega) hkq v
          have h1 : k - 1 + 1 = k := by omega
          rw [Nat.add_sub_cancel]
          have hwalk := D.hasWalk_trans hprev (show D.hasWalk 1 _ _ from ⟨τ ⟨k + 1, hkq⟩ v, hst, rfl⟩)
          rwa [h1] at hwalk
  have hK_dist : ∀ (m : Fin (q + 1)) (i j : Fin n), K m i j ≠ 0 → dirDist D hsc i j ≤ m.1 := by
    intro m i j hne
    dsimp [K] at hne
    split_ifs at hne with h0
    · have hij : i = j := by by_contra h; exact hne (by simp [h])
      subst hij; simp [dirDist_self]
    · simp only [Matrix.of_apply] at hne
      have hadj : D.adj i ((τ m).symm j) = true := by
        by_contra hno; exact hne (by simp [rwMat, OrientedDigraph.adjMat, hno])
      have hw := hτ_walk m.1 (by omega) m.2 ((τ m).symm j)
      have hτj : τ m ((τ m).symm j) = j := (τ m).apply_symm_apply j
      have hfull : D.hasWalk m.1 i j := by
        have h1 : 1 + (m.1 - 1) = m.1 := by omega
        rw [← h1]
        exact D.hasWalk_trans ⟨(τ m).symm j, hadj, rfl⟩ (by simpa [hτj] using hw)
      exact dirDist_le_of_hasWalk D hsc hfull
  have hK_disj : ∀ (u v : Fin (q + 1)), u ≠ v → ∀ (i j : Fin n), K u i j = 0 ∨ K v i j = 0 := by
    intro u v huv i j
    dsimp [K]
    split_ifs with hu0 hv0 hv0
    · exact absurd (Fin.ext (hu0.trans hv0.symm)) huv
    · by_cases hij : i = j
      · subst hij; right; simp [rwMat, OrientedDigraph.adjMat, hdisj_zero v (by omega) i]
      · left; simp [hij]
    · by_cases hij : i = j
      · subst hij; left; simp [rwMat, OrientedDigraph.adjMat, hdisj_zero u (by omega) i]
      · right; simp [hij]
    · rcases hdisj_pair u v (by omega) (by omega) huv i j with h1 | h2
      · left; simp [rwMat, OrientedDigraph.adjMat, h1]
      · right; simp [rwMat, OrientedDigraph.adjMat, h2]
  have hK_ent : ∀ m : Fin (q + 1), 1 ≤ m.1 →
      Real.log (d : ℝ) ≤ ∑ i : Fin n, unif i * shannonEntropy (K m i) := fun m hm => by
    have hm0 : m.1 ≠ 0 := by omega
    have hrow : ∀ i : Fin n, shannonEntropy (K m i) = Real.log (d : ℝ) := fun i => by
      dsimp [K]; simp only [hm0, ↓reduceIte]
      unfold shannonEntropy
      have heq : ∑ j : Fin n, rwMat D i ((τ m).symm j) * Real.log (rwMat D i ((τ m).symm j)) =
          ∑ k : Fin n, rwMat D i k * Real.log (rwMat D i k) :=
        Equiv.sum_comp (τ m).symm (fun k => rwMat D i k * Real.log (rwMat D i k))
      simp only [Matrix.of_apply, heq]
      have := shannonEntropy_rwMat_row_local D (fun v => by rw [hreg.1 v]; exact hd) i
      unfold shannonEntropy at this
      rw [hreg.1 i] at this; exact this
    simp_rw [hrow, ← Finset.sum_mul, hunif.2, one_mul]; exact le_rfl
  exact nonstationary_disjoint_variational_closure hn D hsc hunif hd_pos K hK0 hK_st hK_stat
    hK_dist hK_disj hK_ent hβ

end DATG.Capstone
