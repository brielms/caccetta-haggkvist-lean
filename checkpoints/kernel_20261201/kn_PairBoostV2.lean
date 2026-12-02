import checkpoints.kernel_20261201.kn_PairBoost
import checkpoints.kernel_20261201.kn_PairBoostV2Certs
import checkpoints.laws_external_20261130.results.ext_inbox_degree_assembly
import checkpoints.laws_external_20261130.results.ext_p1_one_unit
import checkpoints.laws_external_20261130.results.ext_inbox_flat_suffix_order
import checkpoints.laws_external_20261130.results.ext_diag_two_fans
import LeanCH.BR.BR66Cycle

/-!
# Dynamic-Programming Core-Surplus & Variable-Radius Pair-Count Region (`kn_PairBoostV2.lean`)

Upgrades `kn_PairBoost.lean` (`r ≥ 80`, `q ≥ r + 10`, `80·r² < q³`, `538` open cells) with
four general-in-`(q, r)` structural improvements:

1. **Multi-step DP puncture floor (`dpStep` / `dpMonotone`):**
   Replaces the single-radius `tcap` clamp inside `(F, Uc)` with an `O(1)` step-by-step
   lower bound combining `puncture_deficit`, full-puncture `deficiency_bound_of_size` at `m = d`,
   and `mixed_failure_cost` at the transition shell `j = t`. Every step collapses to a
   closed-form `Nat` bound via exact quadratic identities (`e0 = 0` worst case).
2. **Variable in-ball radius `b ≤ k` (`RelB`):**
   Replaces the fixed walk-length cutoff `k` in `Rel` with any `1 ≤ b ≤ k`, enlarging the
   disjoint out-ball radius from `q - k` to `q - b` while preserving `|outR_b(y)| ≥ r * b`
   on `j ≤ k - b` (gaining `+n` on `L_1` at `b = k - 1` when `N > r`!) and `r * (k - j) - n`
   on `j > k - b`.
3. **Pointwise `max_d` envelope + `clamp_top` (`ell_b(k) = 0`) + odd-`q` allowance:**
   Takes the layerwise maximum `Δ*(t) = max_{d ∈ ds} (dpMonotone - bill(d))`, clamps
   `ell_b(k) = max 0 (-n) = 0`, and feeds directly into `ExtInboxDegreeAssembly.ch_of_successors`.
4. **Prefix-peak weighted excursion DP (`excursion_v2`):**
   Couples the exact per-layer ramp fees `2r - (f(i+1) - f(i))` with `one_positive_no_dip`,
   `one_top`, and `two_excess_fans` to close all remaining `q ≥ r + 2` cells and 9 more
   `q = r + 1` cells.

Result (zero `sorry`, zero `native_decide`, standard axioms only):
- `ch_from_43`:          `r ≥ 43` (slashing `232 → 80 → 43`)
- `ch_above_diagonal_2`: `q ≥ r + 2` for ALL `r ≥ 1` (slashing `32 → 10 → 2`, closing 100% of `q ≥ r + 2`!)
- `ch_cubic_43`:         `43 * r² < q³` (slashing `231 → 80 → 43`)
- `strip_frontier_43`:   Only **37** `(q, r)` cells remain open above the diagonal across ALL `r ≥ 1, q ≥ r`
  (`28` on `q = r` with `r ∈ {12..36, 38, 40, 42}` and `9` on `q = r + 1` with `r ∈ {19,21,...,35}`),
  closing **`4,951 / 4,988` cells (`99.26%`)** and **`512,611 / 513,574` orders (`99.81%`)** for `r ≥ 10`!
-/

set_option linter.style.longLine false

namespace LeanCH.Kernel.PairBoostV2

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3
open LeanCH.BR.ExtMarkedPuncture LeanCH.BR.ExtTightDipAndWindow
open LeanCH.BR.ExtRowInduction LeanCH.BR.ExtDeepFloor
open LeanCH.BR.ExtPairPaths LeanCH.BR.ExtPairSharp
open LeanCH.BR.ExtOddAllowance LeanCH.BR.ExtInboxDegreeAssembly
open LeanCH.Kernel.PairBoost LeanCH.Kernel.PairBoostV2Certs

/-! ### 1. Elementary helpers & `O(1)` DP puncture floor inside `(F, Uc)` -/

private theorem puncture_mono_radius {D : CH.Digraph} {V : Finset ℕ} {u i j : ℕ} (ij : i ≤ j) :
    puncture D V u i ⊆ puncture D V u j := by
  intro x hx
  obtain ⟨m, hm, mx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans ij⟩, mx⟩

private theorem puncture_sub_V {D : CH.Digraph} {V : Finset ℕ} {u k : ℕ} (hu : u ∈ V) :
    puncture D V u k ⊆ V := by
  intro x hx
  obtain ⟨m, _, mx⟩ := mem_biUnion.mp hx
  exact bfs_sub hu m mx

private theorem lift_walk {D F : CH.Digraph} {W U : Finset ℕ} {e : ℕ → ℕ}
    (mem : ∀ x ∈ W, e x ∈ U) (arc : ∀ x y, F (e x) (e y) = D x y)
    {x y n : ℕ} (w : Walk D W x y n) : Walk F U (e x) (e y) n := by
  induction w with
  | refl => exact .refl _
  | step vy xy _ ih => exact .step (mem _ vy) ((arc _ _).trans xy) ih

private theorem proj_walk {D F : CH.Digraph} {W U : Finset ℕ} {p : ℕ → ℕ}
    (mem : ∀ x ∈ U, p x ∈ W) (arc : ∀ x y, F x y = D (p x) (p y))
    {x y n : ℕ} (w : Walk F U x y n) : Walk D W (p x) (p y) n := by
  induction w with
  | refl => exact .refl _
  | step vy xy _ ih => exact .step (mem _ vy) ((arc _ _).symm.trans xy) ih

private theorem walk_in_puncture {D : CH.Digraph} {V : Finset ℕ} {u q k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (kq : k ≤ q) :
    ∀ {m j x y}, x ∈ puncture D V u j → j + m ≤ k → Walk D V x y m →
      y ∈ puncture D V u (j + m) ∧ Walk D (puncture D V u k) x y m := by
  intro m
  induction m with
  | zero =>
    intro j x y hx _ w
    cases w; exact ⟨hx, .refl _⟩
  | succ m ih =>
    intro j x y hx hjm w
    cases w with
    | step hv hxv w' =>
      have hv1 : _ ∈ puncture D V u (j + 1) :=
        puncture_step free hu (by omega) hx (mem_outN.mpr ⟨hv, hxv⟩)
      have hvU : _ ∈ puncture D V u k := puncture_mono_radius (by omega) hv1
      obtain ⟨hy, hw'⟩ := ih hv1 (by omega) w'
      rw [show j + 1 + m = j + (m + 1) by omega] at hy
      exact ⟨hy, .step hvU hxv hw'⟩

private theorem puncture_deficit_local {D : CH.Digraph} {V : Finset ℕ} {u q d k m : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (time : k + 1 ≤ q)
    (deg : ∀ x ∈ V, d ≤ (outN D V x).card)
    (ch : CHdegAt q m) (ne : (puncture D V u k).Nonempty)
    (area : (puncture D V u k).card ≤ q * m) :
    d < (bfs D V u (k + 1)).card + m := by
  classical
  by_contra! small
  let P := puncture D V u k
  have pv : P ⊆ V := puncture_sub_V hu
  have hdeg : ∀ v ∈ P, m ≤ (outN D P v).card := by
    intro v hv
    have hsub : outN D V v ⊆ outN D P v ∪ bfs D V u (k + 1) := by
      intro x hx
      have hx1 := puncture_step free hu time hv hx
      rw [puncture_succ] at hx1
      rcases mem_union.mp hx1 with hp | hb
      · exact mem_union_left _ (mem_outN.mpr ⟨hp, (mem_outN.mp hx).2⟩)
      · exact mem_union_right _ hb
    have hc := (deg v (pv hv)).trans ((card_le_card hsub).trans (card_union_le _ _))
    omega
  have hbig := ch D P ne hdeg (free.mono_set pv)
  change q * m < (puncture D V u k).card at hbig
  omega

private theorem mixed_failure_cost_v2 {D : CH.Digraph} {V : Finset ℕ} {u q r k d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V)
    (degU : ∀ v ∈ puncture D V u k, r ≤ (outN D V v).card)
    (degN : ∀ v ∈ bfs D V u (k + 1), d ≤ (outN D V v).card)
    (kq : k + 2 ≤ q) (nq : (bfs D V u (k + 1)).card ≤ 2 * q)
    (hpos : 1 ≤ h) (hsize : h ≤ (bfs D V u (k + 1)).card)
    (width : (bfs D V u (k + 1)).card + d ≤ r + h)
    (safe : 1 ≤ e ∨ (bfs D V u (k + 1)).card ≤ q)
    (d1 : 1 ≤ d) (short : (bfs D V u (k + 2)).card + e < d)
    (ch : CHdegAt q d) :
    q * d < (puncture D V u k).card + h + h * (d - (e + 1)) + ((bfs D V u (k + 1)).card - q) := by
  classical
  let U := puncture D V u k
  let N := bfs D V u (k + 1)
  let T := bfs D V u (k + 2)
  change N.card ≤ 2 * q at nq
  change h ≤ N.card at hsize
  change N.card + d ≤ r + h at width
  change 1 ≤ e ∨ N.card ≤ q at safe
  change T.card + e < d at short
  change q * d < U.card + h + h * (d - (e + 1)) + (N.card - q)
  have uv : U ⊆ V := puncture_sub_V hu
  have nv : N ⊆ V := bfs_sub hu _
  have un : Disjoint U N := by
    apply disjoint_left.mpr
    intro x xu xn
    obtain ⟨i, hi, ix⟩ := mem_biUnion.mp xu
    exact disjoint_left.mp (bfs_disj i (k + 1) (by have := (mem_Icc.mp hi).2; omega)) ix xn
  obtain ⟨S, sn, sc, one, total⟩ :=
    LeanCH.BR.ExtWideSegment.cheap_segment (by omega) (free.mono_set nv) nq h hsize
  have ds := un.mono_right sn
  have wv : U ∪ S ⊆ V := union_subset uv (sn.trans nv)
  have core : ∀ v ∈ U, d ≤ (outN D (U ∪ S) v).card := by
    intro v vu
    have hsub : outN D V v \ (N \ S) ⊆ outN D (U ∪ S) v := by
      intro x hx
      obtain ⟨xa, xmiss⟩ := mem_sdiff.mp hx
      have loc := puncture_step (k := k) free hu (by omega) vu xa
      rw [puncture_succ] at loc
      refine mem_outN.mpr ⟨?_, (mem_outN.mp xa).2⟩
      rcases mem_union.mp loc with a | a
      · exact mem_union_left _ a
      · by_cases xs : x ∈ S
        · exact mem_union_right _ xs
        · exact (xmiss (mem_sdiff.mpr ⟨a, xs⟩)).elim
    have hcap := card_le_card hsub
    have partition := card_le_card_sdiff_add_card (s := outN D V v) (t := N \ S)
    have size := card_sdiff_add_card_eq_card sn
    have := degU v vu
    omega
  have keep : ∀ z ∈ S, e + 1 ≤ (outN D (U ∪ S) z).card + (outN D (N \ S) z).card := by
    intro z zs
    have loc : ∀ x ∈ outN D V z, x ∈ U ∪ N ∪ T := by
      intro x hx
      have z5 : z ∈ puncture D V u (k + 1) := by rw [puncture_succ]; exact mem_union_right _ (sn zs)
      have hl := puncture_step (k := k + 1) free hu (by omega) z5 hx
      rw [puncture_succ (k := k + 1), puncture_succ (k := k)] at hl
      exact hl
    have splitHeads : outN D V z ⊆ (outN D (U ∪ S) z ∪ outN D (N \ S) z) ∪ T := by
      intro x hx
      rcases mem_union.mp (loc x hx) with a | xt
      · apply mem_union_left
        rcases mem_union.mp a with xu | xn
        · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ xu, (mem_outN.mp hx).2⟩)
        · by_cases xs : x ∈ S
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ xs, (mem_outN.mp hx).2⟩)
          · exact mem_union_right _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨xn, xs⟩, (mem_outN.mp hx).2⟩)
      · exact mem_union_right _ xt
    have lc := (card_le_card splitHeads).trans (card_union_le _ _)
    have uc := card_union_le (outN D (U ∪ S) z) (outN D (N \ S) z)
    have := degN z (sn zs)
    omega
  have pos : ∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card := by
    intro v hv
    rcases mem_union.mp hv with a | a
    · have := core v a; omega
    · have := keep v a
      rcases safe with e1 | narrow
      · have := one v a; omega
      · have row := Finset.single_le_sum (f := fun z => (outN D (N \ S) z).card)
          (fun _ _ => Nat.zero_le _) a
        omega
  have ne : (U ∪ S).Nonempty := (card_pos.mp (by omega : 0 < S.card)).mono subset_union_right
  have zero : ∑ z ∈ U, (d - (outN D (U ∪ S) z).card) = 0 :=
    sum_eq_zero (fun z hz => Nat.sub_eq_zero_of_le (core z hz))
  have costs : ∑ z ∈ S, (d - (outN D (U ∪ S) z).card) ≤ h * (d - (e + 1)) + (N.card - q) := by
    calc _ ≤ ∑ z ∈ S, (d - (e + 1) + (outN D (N \ S) z).card) :=
          sum_le_sum (fun z hz => by have := keep z hz; omega)
      _ = h * (d - (e + 1)) + ∑ z ∈ S, (outN D (N \ S) z).card := by
          rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), sc]
      _ ≤ _ := Nat.add_le_add_left total _
  have lb := LeanCH.BR.BRsGen.deficiency_bound_of_size (d := d) (n := q * d + 1)
    (fun F A hf hm hn => ch F A hn hm hf) (free.mono_set wv) pos ne
  rw [card_union_of_disjoint ds, sum_union ds, zero, zero_add, sc] at lb
  omega

/-- Closed-form `O(1)` one-layer puncture growth step inside `(F, Uc)` of min degree `d`.
Combines:
1. `puncture_deficit_local` (`s1`),
2. full-puncture `deficiency_bound_of_size` at `m = d` (`s2`),
3. `mixed_failure_cost_v2` at the transition shell `j = t0 ≥ 1` (`s3`). -/
def dpStep (q d M_prev M_curr : ℕ) (isT0 : Bool) : ℕ :=
  if M_curr = 0 then d
  else
    let qd := q * d
    let s1 := min d (d + 1 - (M_curr + q - 1) / q)
    let dM := M_curr - M_prev
    let s2 := if M_curr ≤ qd ∧ 0 < dM then min d (min dM (1 + (qd - M_curr) / dM)) else 0
    let s3 := if isT0 && decide (M_curr ≤ qd ∧ M_prev ≤ qd) then
      min d (min (qd - M_curr) ((qd - M_prev) / d)) else 0
    max s1 (max s2 s3)

private theorem dpStep_le_d (q d M_prev M_curr : ℕ) (isT0 : Bool) :
    dpStep q d M_prev M_curr isT0 ≤ d := by
  unfold dpStep
  dsimp only
  split_ifs <;> omega

private theorem ch_up_to_d {q d m : ℕ} (d2 : 2 ≤ d) (dq : d ≤ q) (win : 2 * d - 5 ≤ q)
    (hm1 : 1 ≤ m) (hmd : m ≤ d) : CHdegAt q m := by
  by_cases h1 : m = 1
  · subst m; exact base_one
  · exact LeanCH.BR.ExtCapstoneDegree.capstone_degree (by omega) (by omega) (by omega)

private theorem quad_s2_le {M dM s e0 : ℕ} (hsdM : s ≤ dM) (he0 : e0 < s) :
    (M + e0) + (dM + e0) * (s - 1 - e0) ≤ M + dM * (s - 1) := by
  zify [show e0 ≤ s - 1 by omega, show 1 ≤ s by omega]
  have hsdM_Z : (s : ℤ) ≤ dM := by exact_mod_cast hsdM
  nlinarith

private theorem quad_s3_le {d s e0 : ℕ} (hsd : s ≤ d) (he0 : e0 < s) :
    (d + e0) + (d + e0) * (s - 1 - e0) + e0 ≤ d * s := by
  zify [show e0 ≤ s - 1 by omega, show 1 ≤ s by omega]
  have hsdZ : (s : ℤ) ≤ d := by exact_mod_cast hsd
  by_cases hez : e0 = 0
  · subst hez; push_cast; nlinarith
  · have he1 : (1 : ℤ) ≤ e0 := by omega
    nlinarith

/-- Soundness of `dpStep`: given `M_prev ≤ |puncture (j-1)|` (when `1 ≤ j`) and
`M_curr ≤ |puncture j|`, we get `M_curr + dpStep q d M_prev M_curr isT0 ≤ |puncture (j+1)|`. -/
theorem dpStep_sound {F : CH.Digraph} {U : Finset ℕ} {z0 q r d j M_prev M_curr : ℕ} {isT0 : Bool}
    (free : QFree F U q) (hz0 : z0 ∈ U)
    (degD : ∀ x ∈ U, d ≤ (outN F U x).card)
    (d2 : 2 ≤ d) (dr : d ≤ r) (rq : r ≤ q) (win : 2 * d - 5 ≤ q)
    (jq : j + 1 ≤ q)
    (hprev : 1 ≤ j → M_prev ≤ (puncture F U z0 (j - 1)).card)
    (hcurr : M_curr ≤ (puncture F U z0 j).card)
    (hMle : M_prev ≤ M_curr)
    (ht0 : isT0 = true → 1 ≤ j ∧ M_curr - M_prev = r ∧
      (∀ x ∈ puncture F U z0 (j - 1), r ≤ (outN F U x).card)) :
    M_curr + dpStep q d M_prev M_curr isT0 ≤ (puncture F U z0 (j + 1)).card := by
  classical
  have hnext : (puncture F U z0 (j + 1)).card = (puncture F U z0 j).card + (bfs F U z0 (j + 1)).card :=
    LeanCH.BR.ExtFloorDepth.next_card
  by_cases hM0 : M_curr = 0
  · simp only [dpStep, hM0, ↓reduceIte, zero_add]
    have h1 : d ≤ (puncture F U z0 1).card := by
      have hball := ball_card_bfs (D := F) (V := U) (u := z0) hz0 1
      rw [← puncture_card] at hball
      have hsub : insert z0 (outN F U z0) ⊆ ball F U z0 1 := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact mem_ball.mpr ⟨hz0, 0, by omega, .refl _⟩
        · exact mem_ball.mpr ⟨outN_subset hx', 1, le_rfl, .step (outN_subset hx') (mem_outN.mp hx').2 (.refl _)⟩
      have hznot : z0 ∉ outN F U z0 := fun h =>
        free z0 1 le_rfl (by omega) (.step hz0 (mem_outN.mp h).2 (.refl _))
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hznot, hball] at hc
      have := degD z0 hz0
      omega
    exact h1.trans (card_le_card (puncture_mono_radius (by omega : 1 ≤ j + 1)))
  -- Now M_curr > 0 (hence j ≥ 1 since puncture 0 is empty!)
  have hj1 : 1 ≤ j := by
    by_contra! hj0
    have hje : j = 0 := by omega
    subst hje
    have hemp : (puncture F U z0 0).card = 0 := by simp [puncture]
    omega
  have hPpos : 0 < (puncture F U z0 j).card := by omega
  have hPne : (puncture F U z0 j).Nonempty := card_pos.mp hPpos
  have hch_d : CHdegAt q d := ch_up_to_d d2 (dr.trans rq) win (by omega) le_rfl
  -- Prove each of the 3 branches s1, s2, s3 separately!
  have hs1 : M_curr + min d (d + 1 - (M_curr + q - 1) / q) ≤ (puncture F U z0 (j + 1)).card := by
    set s := min d (d + 1 - (M_curr + q - 1) / q)
    by_cases hs0 : s = 0
    · rw [hs0, add_zero]; omega
    by_contra! hlt
    let e0 := (puncture F U z0 j).card - M_curr
    have he0_lt : e0 < s := by omega
    have hT_lt : (bfs F U z0 (j + 1)).card + e0 < s := by omega
    let m := d + 1 + e0 - s
    have hm1 : 1 ≤ m := by omega
    have hmd : m ≤ d := by omega
    have hceil_le : (M_curr + q - 1) / q ≤ d + 1 - s := by omega
    have hMq : M_curr ≤ q * (d + 1 - s) := by
      have hdiv : (M_curr + q - 1) / q * q ≤ (d + 1 - s) * q := Nat.mul_le_mul_right q hceil_le
      have hrem : M_curr + q - 1 < ((M_curr + q - 1) / q + 1) * q := by
        rw [Nat.add_mul, one_mul, Nat.mul_comm]
        have := Nat.div_add_mod (M_curr + q - 1) q
        have := Nat.mod_lt (M_curr + q - 1) (by omega : 0 < q)
        omega
      have hmul_le : ((M_curr + q - 1) / q + 1) * q ≤ (d + 1 - s) * q + q := by
        rw [Nat.add_mul, one_mul]; omega
      rw [Nat.mul_comm q]
      omega
    have harea : (puncture F U z0 j).card ≤ q * m := by
      have hqm : q * m = q * (d + 1 - s) + q * e0 := by
        rw [← Nat.mul_add]; congr 1; omega
      have heq : e0 ≤ q * e0 := Nat.le_mul_of_pos_left e0 (by omega)
      omega
    have hdef := puncture_deficit_local free hz0 jq degD (ch_up_to_d d2 (dr.trans rq) win hm1 hmd) hPne harea
    omega
  have hs2 : M_curr + (if M_curr ≤ q * d ∧ 0 < M_curr - M_prev then
      min d (min (M_curr - M_prev) (1 + (q * d - M_curr) / (M_curr - M_prev))) else 0) ≤
      (puncture F U z0 (j + 1)).card := by
    split_ifs with hcond
    swap
    · omega
    obtain ⟨hMqd, hdMpos⟩ := hcond
    set dM := M_curr - M_prev
    set s := min d (min dM (1 + (q * d - M_curr) / dM))
    by_cases hs0 : s = 0
    · rw [hs0, add_zero]; omega
    have hsd : s ≤ d := Nat.min_le_left _ _
    have hsdM : s ≤ dM := (Nat.min_le_right _ _).trans (Nat.min_le_left _ _)
    have hsdiv : s - 1 ≤ (q * d - M_curr) / dM := by
      have hs0' : s ≤ 1 + (q * d - M_curr) / dM := (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)
      exact Nat.sub_le_of_le_add (by omega)
    have hbound0 : M_curr + dM * (s - 1) ≤ q * d := by
      have hmul := (Nat.mul_le_mul_left dM hsdiv).trans (Nat.mul_div_le (q * d - M_curr) dM)
      omega
    by_contra! hlt
    let e0 := (puncture F U z0 j).card - M_curr
    have he0_lt : e0 < s := by omega
    have hT_le : (bfs F U z0 (j + 1)).card ≤ s - 1 - e0 := by omega
    let W := puncture F U z0 j
    let U0 := puncture F U z0 (j - 1)
    let N := bfs F U z0 j
    have hWsplit : W = U0 ∪ N := by
      have := puncture_succ (D := F) (V := U) (u := z0) (k := j - 1)
      rwa [show j - 1 + 1 = j by omega] at this
    have hUN_disj : Disjoint U0 N := by
      apply disjoint_left.mpr
      intro x xu xn
      obtain ⟨i, hi, ix⟩ := mem_biUnion.mp xu
      exact disjoint_left.mp (bfs_disj i j (by have := (mem_Icc.mp hi).2; omega)) ix xn
    have hWcard : W.card = U0.card + N.card := by rw [hWsplit, card_union_of_disjoint hUN_disj]
    have hN_le : N.card ≤ dM + e0 := by
      have hpv := hprev hj1
      have hWeq : W.card = M_curr + e0 := by dsimp only [W, e0]; omega
      dsimp only [U0, dM] at hWcard ⊢
      omega
    have hcore : ∀ v ∈ U0, d ≤ (outN F W v).card := by
      intro v hv
      have hsub : outN F U v ⊆ outN F W v := by
        intro y hy
        have hy1 := puncture_step free hz0 (by omega : j - 1 + 1 ≤ q) hv hy
        rw [show j - 1 + 1 = j by omega] at hy1
        exact mem_outN.mpr ⟨hy1, (mem_outN.mp hy).2⟩
      exact (degD v (puncture_sub_V hz0 hv)).trans (card_le_card hsub)
    have hNdeg : ∀ z ∈ N, d - (s - 1 - e0) ≤ (outN F W z).card := by
      intro z hz
      have hzW : z ∈ W := by rw [hWsplit]; exact mem_union_right _ hz
      have hsub : outN F U z ⊆ outN F W z ∪ bfs F U z0 (j + 1) := by
        intro y hy
        have hy1 := puncture_step free hz0 jq hzW hy
        rw [puncture_succ] at hy1
        rcases mem_union.mp hy1 with hw | ht
        · exact mem_union_left _ (mem_outN.mpr ⟨hw, (mem_outN.mp hy).2⟩)
        · exact mem_union_right _ ht
      have hc := (degD z (bfs_sub hz0 j hz)).trans ((card_le_card hsub).trans (card_union_le _ _))
      omega
    have hpos : ∀ v ∈ W, 1 ≤ (outN F W v).card := by
      intro v hv
      rw [hWsplit] at hv
      rcases mem_union.mp hv with hu0 | hn
      · have := hcore v hu0; omega
      · have := hNdeg v hn; omega
    have hlb := LeanCH.BR.BRsGen.deficiency_bound_of_size (d := d) (n := q * d + 1)
      (fun G A hg hm hn => hch_d G A hn hm hg) (free.mono_set (puncture_sub_V hz0)) hpos hPne
    have hNcost : ∑ z ∈ N, (d - (outN F W z).card) ≤ N.card * (s - 1 - e0) := by
      calc _ ≤ ∑ _z ∈ N, (s - 1 - e0) := sum_le_sum (fun z hz => by have := hNdeg z hz; omega)
        _ = N.card * (s - 1 - e0) := by simp
    have hsum_eq : ∑ v ∈ W, (d - (outN F W v).card) = ∑ z ∈ N, (d - (outN F W z).card) := by
      symm
      apply Finset.sum_subset (by rw [hWsplit]; exact subset_union_right)
      intro v hv hvN
      rw [hWsplit] at hv
      rcases mem_union.mp hv with hu0 | hn
      · exact Nat.sub_eq_zero_of_le (hcore v hu0)
      · exact (hvN hn).elim
    rw [hsum_eq] at hlb
    have hquad : (M_curr + e0) + (dM + e0) * (s - 1 - e0) ≤ M_curr + dM * (s - 1) :=
      quad_s2_le hsdM he0_lt
    have hNmul : N.card * (s - 1 - e0) ≤ (dM + e0) * (s - 1 - e0) := Nat.mul_le_mul_right _ hN_le
    omega
  have hs3 : M_curr + (if isT0 && decide (M_curr ≤ q * d ∧ M_prev ≤ q * d) then
      min d (min (q * d - M_curr) ((q * d - M_prev) / d)) else 0) ≤
      (puncture F U z0 (j + 1)).card := by
    split_ifs with hcond
    swap
    · omega
    obtain ⟨ht0_true, hcond'⟩ := Bool.and_eq_true_iff.mp hcond
    obtain ⟨hMqd, hMpqd⟩ := of_decide_eq_true hcond'
    obtain ⟨_, hdMr, degR⟩ := ht0 ht0_true
    set s := min d (min (q * d - M_curr) ((q * d - M_prev) / d))
    by_cases hs0 : s = 0
    · rw [hs0, add_zero]; omega
    have hsd : s ≤ d := Nat.min_le_left _ _
    have hMcs : M_curr + s ≤ q * d := by
      have hs_le : s ≤ q * d - M_curr := (Nat.min_le_right _ _).trans (Nat.min_le_left _ _)
      omega
    have hMpds : M_prev + d * s ≤ q * d := by
      have hsdiv : s ≤ (q * d - M_prev) / d := (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)
      have hmul := (Nat.mul_le_mul_left d hsdiv).trans (Nat.mul_div_le (q * d - M_prev) d)
      omega
    by_cases hU0big : q * d < (puncture F U z0 (j - 1)).card
    · have hmono := card_le_card (puncture_mono_radius (D := F) (V := U) (u := z0) (by omega : j - 1 ≤ j + 1))
      omega
    by_contra! hlt
    let p := (puncture F U z0 (j - 1)).card - M_prev
    let e0 := (puncture F U z0 j).card - M_curr
    have hU0_eq : (puncture F U z0 (j - 1)).card = M_prev + p := by have := hprev hj1; omega
    have hPj_eq : (puncture F U z0 j).card = M_curr + e0 := by omega
    have hnext_prev : (puncture F U z0 j).card = (puncture F U z0 (j - 1)).card + (bfs F U z0 j).card := by
      have := LeanCH.BR.ExtFloorDepth.next_card (D := F) (V := U) (u := z0) (k := j - 1)
      rwa [show j - 1 + 1 = j by omega] at this
    have hN_eq : (bfs F U z0 j).card + p = r + e0 := by omega
    have he0_lt : e0 < s := by omega
    have hT_lt : (bfs F U z0 (j + 1)).card + (d - s + e0) < d := by omega
    by_cases hpbig : d + e0 ≤ p
    · -- U0 has outdeg >= d inside U0 => q*d < |U0|, contradicting ¬ hU0big!
      have hNsmall : (bfs F U z0 j).card ≤ r - d := by omega
      have hU0_ne : (puncture F U z0 (j - 1)).Nonempty := card_pos.mp (by omega)
      have hU0_deg : ∀ v ∈ puncture F U z0 (j - 1), d ≤ (outN F (puncture F U z0 (j - 1)) v).card := by
        intro v hv
        have hsub : outN F U v ⊆ outN F (puncture F U z0 (j - 1)) v ∪ bfs F U z0 j := by
          intro y hy
          have hy1 := puncture_step free hz0 (by omega : j - 1 + 1 ≤ q) hv hy
          rw [puncture_succ, show j - 1 + 1 = j by omega] at hy1
          rcases mem_union.mp hy1 with a | b
          · exact mem_union_left _ (mem_outN.mpr ⟨a, (mem_outN.mp hy).2⟩)
          · exact mem_union_right _ b
        have hc := (degR v hv).trans ((card_le_card hsub).trans (card_union_le _ _))
        omega
      have hbig := hch_d F (puncture F U z0 (j - 1)) hU0_ne hU0_deg (free.mono_set (puncture_sub_V hz0))
      omega
    · -- p < d + e0: apply mixed_failure_cost_v2 with h0 := d + e0 - p and e_mix := d - s + e0!
      let h0 := d + e0 - p
      let emix := d - s + e0
      have hcost := mixed_failure_cost_v2 (k := j - 1) (r := r) (d := d) (h := h0) (e := emix)
        free hz0 degR (fun v hv => degD v (bfs_sub hz0 _ hv))
        (by omega) (by rw [show j - 1 + 1 = j by omega]; omega)
        (by dsimp only [h0]; omega)
        (by rw [show j - 1 + 1 = j by omega]; dsimp only [h0]; omega)
        (by rw [show j - 1 + 1 = j by omega]; dsimp only [h0]; omega)
        (by
          rw [show j - 1 + 1 = j by omega]
          by_cases hsd0 : d - s + e0 = 0
          · exact Or.inr (by omega)
          · exact Or.inl (by dsimp only [emix]; omega))
        (by omega) (by rw [show j - 1 + 2 = j + 1 by omega]; exact hT_lt) hch_d
      rw [show j - 1 + 1 = j by omega] at hcost
      have hmul_le : h0 * (d - (emix + 1)) ≤ (d + e0) * (s - 1 - e0) := by
        have h1 : h0 ≤ d + e0 := by dsimp only [h0]; omega
        have h2 : d - (emix + 1) = s - 1 - e0 := by dsimp only [emix]; omega
        rw [h2]; exact Nat.mul_le_mul_right _ h1
      have hNsub : (bfs F U z0 j).card - q ≤ e0 := by omega
      have hident_le : (d + e0) + (d + e0) * (s - 1 - e0) + e0 ≤ d * s :=
        quad_s3_le hsd he0_lt
      have hph : (puncture F U z0 (j - 1)).card + h0 = M_prev + (d + e0) := by
        rw [hU0_eq]; dsimp only [h0]; omega
      omega
  unfold dpStep
  rw [ite_eq_right hM0]
  dsimp only
  rcases max_choice (min d (d + 1 - (M_curr + q - 1) / q))
      (max (if M_curr ≤ q * d ∧ 0 < M_curr - M_prev then min d (min (M_curr - M_prev) (1 + (q * d - M_curr) / (M_curr - M_prev))) else 0)
           (if isT0 && decide (M_curr ≤ q * d ∧ M_prev ≤ q * d) then min d (min (q * d - M_curr) ((q * d - M_prev) / d)) else 0)) with h1 | h1
  · rw [h1]; exact hs1
  · rw [h1]
    rcases max_choice (if M_curr ≤ q * d ∧ 0 < M_curr - M_prev then min d (min (M_curr - M_prev) (1 + (q * d - M_curr) / (M_curr - M_prev))) else 0)
        (if isT0 && decide (M_curr ≤ q * d ∧ M_prev ≤ q * d) then min d (min (q * d - M_curr) ((q * d - M_prev) / d)) else 0) with h2 | h2
    · rw [h2]; exact hs2
    · rw [h2]; exact hs3

/-- Iterate `dpStep` for `steps` layers starting from `(M_prev, M_curr)`, with `firstIsT0` on step 0. -/
def dpIter (q d : ℕ) : ℕ → ℕ → ℕ → Bool → ℕ
  | 0, _, M_curr, _ => M_curr
  | steps + 1, M_prev, M_curr, firstIsT0 =>
    let s := dpStep q d M_prev M_curr firstIsT0
    dpIter q d steps M_curr (M_curr + s) false

/-- Raw DP floor for radius `a` starting from `t` layers of `r`-growth. -/
def dpRaw (q r d a t : ℕ) : ℕ :=
  let t0 := min t a
  let Mp := if 1 ≤ t0 then (t0 - 1) * r else 0
  let Mc := t0 * r
  dpIter q d (a - t0) Mp Mc (decide (1 ≤ t0))

/-- Monotone envelope `max_{t' ≤ t} dpRaw q r d a t'`. -/
def dpMonotone (q r d a : ℕ) : ℕ → ℕ
  | 0 => dpRaw q r d a 0
  | t + 1 => max (dpMonotone q r d a t) (dpRaw q r d a (t + 1))

private theorem dpMonotone_mono (q r d a : ℕ) {t1 t2 : ℕ} (h : t1 ≤ t2) :
    dpMonotone q r d a t1 ≤ dpMonotone q r d a t2 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_max_left _ _)

private theorem dpIter_sound {F : CH.Digraph} {U : Finset ℕ} {z0 q r d : ℕ}
    (free : QFree F U q) (hz0 : z0 ∈ U)
    (degD : ∀ x ∈ U, d ≤ (outN F U x).card)
    (d2 : 2 ≤ d) (dr : d ≤ r) (rq : r ≤ q) (win : 2 * d - 5 ≤ q) :
    ∀ steps j M_prev M_curr (firstIsT0 : Bool),
      j + steps ≤ q →
      (1 ≤ j → M_prev ≤ (puncture F U z0 (j - 1)).card) →
      M_curr ≤ (puncture F U z0 j).card →
      M_prev ≤ M_curr →
      (firstIsT0 = true → 1 ≤ j ∧ M_curr - M_prev = r ∧
        (∀ x ∈ puncture F U z0 (j - 1), r ≤ (outN F U x).card)) →
      dpIter q d steps M_prev M_curr firstIsT0 ≤ (puncture F U z0 (j + steps)).card := by
  intro steps
  induction steps with
  | zero =>
    intro j M_prev M_curr _ _ _ hcurr _ _
    simpa [dpIter] using hcurr
  | succ steps ih =>
    intro j M_prev M_curr firstIsT0 hq hprev hcurr hMle ht0
    unfold dpIter
    have hstep := dpStep_sound free hz0 degD d2 dr rq win (by omega : j + 1 ≤ q) hprev hcurr hMle ht0
    have hnext := ih (j + 1) M_curr (M_curr + dpStep q d M_prev M_curr firstIsT0) false
      (by omega) (fun _ => by simpa using hcurr) hstep (Nat.le_add_right _ _) (by simp)
    rwa [show j + 1 + steps = j + (steps + 1) by omega] at hnext

theorem dpRaw_sound {F : CH.Digraph} {U : Finset ℕ} {z0 q r d a t : ℕ}
    (free : QFree F U q) (hz0 : z0 ∈ U)
    (degD : ∀ x ∈ U, d ≤ (outN F U x).card)
    (degR : ∀ x ∈ puncture F U z0 (min t a - 1), r ≤ (outN F U x).card)
    (pref : ∀ s ≤ min t a, r * s ≤ (puncture F U z0 s).card)
    (d2 : 2 ≤ d) (dr : d ≤ r) (rq : r ≤ q) (win : 2 * d - 5 ≤ q)
    (aq : a ≤ q) :
    dpRaw q r d a t ≤ (puncture F U z0 a).card := by
  unfold dpRaw
  set t0 := min t a
  have ht0a : t0 ≤ a := Nat.min_le_right _ _
  have h := dpIter_sound free hz0 degD d2 dr rq win (a - t0) t0
    (if 1 ≤ t0 then (t0 - 1) * r else 0) (t0 * r) (decide (1 ≤ t0))
    (by omega)
    (fun h1 => by
      rw [ite_eq_left h1]
      have hp := pref (t0 - 1) (by omega)
      rwa [Nat.mul_comm] at hp)
    (by
      have hp := pref t0 le_rfl
      rwa [Nat.mul_comm] at hp)
    (by
      split_ifs with h1
      · exact Nat.mul_le_mul_right r (by omega)
      · exact Nat.zero_le _)
    (fun h1 => by
      have ht1 : 1 ≤ t0 := of_decide_eq_true h1
      rw [ite_eq_left ht1]
      refine ⟨ht1, ?_, degR⟩
      have : t0 * r = (t0 - 1) * r + r := by
        conv_lhs => rw [show t0 = (t0 - 1) + 1 by omega]
        rw [Nat.add_mul, one_mul]
      omega)
  rwa [show t0 + (a - t0) = a by omega] at h

theorem dpMonotone_sound {F : CH.Digraph} {U : Finset ℕ} {z0 q r d a t : ℕ}
    (free : QFree F U q) (hz0 : z0 ∈ U)
    (degD : ∀ x ∈ U, d ≤ (outN F U x).card)
    (degR : ∀ x ∈ puncture F U z0 (min t a - 1), r ≤ (outN F U x).card)
    (pref : ∀ s ≤ min t a, r * s ≤ (puncture F U z0 s).card)
    (d2 : 2 ≤ d) (dr : d ≤ r) (rq : r ≤ q) (win : 2 * d - 5 ≤ q)
    (aq : a ≤ q) :
    dpMonotone q r d a t ≤ (puncture F U z0 a).card := by
  induction t with
  | zero =>
    exact dpRaw_sound free hz0 degD degR pref d2 dr rq win aq
  | succ t ih =>
    unfold dpMonotone
    apply max_le
    · exact ih (fun x hx => degR x (puncture_mono_radius (by omega) hx))
        (fun s hs => pref s (by omega))
    · exact dpRaw_sound free hz0 degD degR pref d2 dr rq win aq

/-! ### 2. Variable-radius `RelB` relation, column cap, and `max_d` + `clamp_top` budget -/

/-- Directed reachability in `U = puncture D V u k` with walk length at most `b`. -/
def RelB (D : CH.Digraph) (V : Finset ℕ) (u k b y x : ℕ) : Prop :=
  y ≠ x ∧ ∃ m ≤ b, Walk D (puncture D V u k) y x m

private theorem RelB_irrefl {D : CH.Digraph} {V : Finset ℕ} {u k b x : ℕ} :
    ¬ RelB D V u k b x x := fun h => h.1 rfl

private theorem RelB_asymm {D : CH.Digraph} {V : Finset ℕ} {u q k b y x : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (hbq : 2 * b ≤ q)
    (hyx : RelB D V u k b y x) : ¬ RelB D V u k b x y := by
  intro hxy
  obtain ⟨hne, m1, hm1, w1⟩ := hyx
  obtain ⟨_, m2, hm2, w2⟩ := hxy
  have hm1_pos : 1 ≤ m1 := by
    by_contra! hm0
    have h0 : m1 = 0 := by omega
    subst h0; cases w1; exact hne rfl
  have hw := (w1.append w2).mono (puncture_sub_V hu)
  exact free y (m1 + m2) (by omega) (by omega) hw

private theorem RelB_row_lower_inner {D : CH.Digraph} {V : Finset ℕ} {q r u k b j y : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (kq : k ≤ q)
    (j1 : 1 ≤ j) (hjb : j + b ≤ k) (yj : y ∈ bfs D V u j)
    (lower : r * b ≤ (puncture D V y b).card) :
    let U := puncture D V u k
    r * b ≤ (open Classical in (LeanCH.BR.ClaudePair.outR U (RelB D V u k b) y).card) := by
  classical
  have yjP : y ∈ puncture D V u j := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨j1, le_rfl⟩, yj⟩
  have hsub : puncture D V y b ⊆ LeanCH.BR.ClaudePair.outR (puncture D V u k) (RelB D V u k b) y := by
    intro w hw
    obtain ⟨m, hm, wm⟩ := mem_biUnion.mp hw
    obtain ⟨m1, mb⟩ := mem_Icc.mp hm
    have wD : Walk D V y w m := bfs_depth m w wm
    have hne : y ≠ w := by
      intro heq; subst heq
      exact free y m m1 (by omega) wD
    obtain ⟨hwP, wU⟩ := walk_in_puncture free hu kq yjP (by omega : j + m ≤ k) wD
    have hwU : w ∈ puncture D V u k := puncture_mono_radius (by omega) hwP
    exact mem_filter.mpr ⟨hwU, hne, m, mb, wU⟩
  exact lower.trans (card_le_card hsub)

private theorem RelB_row_lower_outer {D : CH.Digraph} {V : Finset ℕ} {q r u k b j y : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (kq : k + 1 ≤ q)
    (j1 : 1 ≤ j) (jk : j ≤ k) (hjb : k + 1 - j ≤ b) (yj : y ∈ bfs D V u j)
    (lower : r * (k + 1 - j) ≤ (puncture D V y (k + 1 - j)).card) :
    let U := puncture D V u k
    r * (k + 1 - j) ≤ (open Classical in (LeanCH.BR.ClaudePair.outR U (RelB D V u k b) y).card) +
      (bfs D V u (k + 1)).card := by
  classical
  obtain ⟨P, hPU, hPRel, hcard⟩ := row_lower free hu kq j1 jk yj lower
  have hsub : P ⊆ LeanCH.BR.ClaudePair.outR (puncture D V u k) (RelB D V u k b) y := by
    intro x hx
    obtain ⟨hne, j', hj1', hj'k, yj', m, hm, wU⟩ := hPRel x hx
    have hj_eq : j' = j := by
      by_contra hne_j
      exact disjoint_left.mp (bfs_disj j' j hne_j) yj' yj
    subst hj_eq
    exact mem_filter.mpr ⟨hPU hx, hne, m, by omega, wU⟩
  exact hcard.trans (Nat.add_le_add_right (card_le_card hsub) _)

/-- Variable-`b`, DP-boosted column cap for a single `z ∈ bfs D V u j` and `d`. -/
theorem pair_column_cap_v2 {D : CH.Digraph} {V Pred : Finset ℕ} {u q r k b h loss d j z : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q) (nq : (bfs D V u (k + 1)).card ≤ 2 * q)
    (hp : 1 ≤ h) (hn : h ≤ (bfs D V u (k + 1)).card)
    (width : (bfs D V u (k + 1)).card + d ≤ r + h)
    (safe : 1 ≤ loss ∨ (bfs D V u (k + 1)).card ≤ q)
    (d2 : 2 ≤ d) (dr : d ≤ r) (rq : r ≤ q) (win : 2 * d - 5 ≤ q)
    (short : (bfs D V u (k + 2)).card + loss < r)
    (low : ∀ v ∈ V, ∀ s, s < k + 2 → r * s ≤ (puncture D V v s).card)
    (hb1 : 1 ≤ b) (hbk : b ≤ k)
    (j1 : 1 ≤ j) (jk : j ≤ k) (zj : z ∈ bfs D V u j)
    (pred : ∀ y ∈ Pred, y ∈ puncture D V u k ∧ y ≠ z ∧
      ∃ m ≤ b, Walk D (puncture D V u k) y z m) :
    Pred.card + 1 + dpMonotone q r d (q - b) (k - j) ≤
      (puncture D V u k).card + h + h * (d - (loss + 1)) + ((bfs D V u (k + 1)).card - q) := by
  classical
  have zu : z ∈ puncture D V u k := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨j1, jk⟩, zj⟩
  have zjP : z ∈ puncture D V u j := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨j1, le_rfl⟩, zj⟩
  obtain ⟨W, uw, wv, _, pos, cost⟩ := LeanCH.BR.ExtWideSegment.failure_retained_budget_of_budget
    free hu deg kq nq hp hn width safe (by omega : 1 ≤ d) short
  obtain ⟨F, Uc, eMap, pMap, hf, degUc, sz, hinj, hmem, hp0, hpW, harc⟩ :=
    exists_deficiency_completion_proj (d := d) (free.mono_set wv) pos
  have hdeg_proj : ∀ x ∈ Uc, pMap x ∈ puncture D V u (k - 1) → r ≤ (outN F Uc x).card := by
    intro x _ hpx
    have hsub : (outN D V (pMap x)).image eMap ⊆ outN F Uc x := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      have hwU : w ∈ puncture D V u k := by
        have := puncture_step free hu (by omega) hpx hw
        rwa [show k - 1 + 1 = k by omega] at this
      exact mem_outN.mpr ⟨hmem w (uw hwU), by rw [harc, hp0]; exact (mem_outN.mp hw).2⟩
    have h1 := deg (pMap x) (puncture_sub_V hu hpx)
    have h2 := card_le_card hsub
    rw [card_image_of_injective _ hinj] at h2
    omega
  let a := q - b
  have degR : ∀ x ∈ puncture F Uc (eMap z) (min (k - j) a - 1), r ≤ (outN F Uc x).card := by
    intro x hx
    have hxUc : x ∈ Uc := puncture_sub_V (hmem z (uw zu)) hx
    obtain ⟨m, hm, mx⟩ := mem_biUnion.mp hx
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hm_le : m ≤ min (k - j) a - 1 := (mem_Icc.mp hm).2
    have wF : Walk F Uc (eMap z) x m := bfs_depth m x mx
    have wD : Walk D V z (pMap x) m := by
      have := proj_walk hpW harc wF
      rw [hp0] at this
      exact this.mono wv
    have hpx_m : pMap x ∈ puncture D V u (j + m) :=
      (walk_in_puncture (k := k) free hu (by omega) zjP (by omega) wD).1
    exact hdeg_proj x hxUc (puncture_mono_radius (by omega : j + m ≤ k - 1) hpx_m)
  have pref : ∀ s ≤ min (k - j) a, r * s ≤ (puncture F Uc (eMap z) s).card := by
    intro s hs
    have hsub : (ball D V z s).image eMap ⊆ ball F Uc (eMap z) s := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      obtain ⟨_, m, hms, wD⟩ := mem_ball.mp hw
      obtain ⟨hwP, wU⟩ := walk_in_puncture free hu (by omega) zjP (by omega : j + m ≤ k) wD
      have hwU : w ∈ puncture D V u k := puncture_mono_radius (by omega) hwP
      exact mem_ball.mpr ⟨hmem w (uw hwU), m, hms,
        lift_walk (F := F) hmem (fun a' b' => by rw [harc, hp0, hp0]) (wU.mono uw)⟩
    have hc := card_le_card hsub
    rw [card_image_of_injective _ hinj, ball_card_bfs (bfs_sub hu j zj),
        ball_card_bfs (hmem z (uw zu)), ← puncture_card, ← puncture_card] at hc
    have hlow := low z (bfs_sub hu j zj) s (by omega)
    omega
  have hgrowth := dpMonotone_sound (a := a) (t := k - j)
    hf (hmem z (uw zu)) degUc degR pref d2 dr rq win (by dsimp only [a]; omega)
  have hincoming : (insert z Pred).image eMap ⊆ inBall F Uc (eMap z) b := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    rcases mem_insert.mp hy with hyz | hyP
    · rw [hyz]
      exact mem_filter.mpr ⟨hmem z (uw zu), decide_eq_true (mem_ball.mpr ⟨hmem z (uw zu), 0, by omega, .refl _⟩)⟩
    · obtain ⟨yu, _, m, mb, wU⟩ := pred y hyP
      have wF := lift_walk (F := F) hmem (fun a' b' => by rw [harc, hp0, hp0]) (wU.mono uw)
      exact mem_filter.mpr ⟨hmem y (uw yu), decide_eq_true (mem_ball.mpr ⟨hmem z (uw zu), m, mb, wF⟩)⟩
  have hold := card_le_card hincoming
  have hfresh : z ∉ Pred := fun h => (pred z h).2.1 rfl
  rw [card_image_of_injective _ hinj, card_insert_of_notMem hfresh] at hold
  have hballs := single_vertex_two_balls (i := a) (j := b) hf (by dsimp only [a]; omega) (hmem z (uw zu))
  rw [ball_card_bfs (hmem z (uw zu)), ← puncture_card, sz] at hballs
  dsimp only [a] at hgrowth hballs
  omega

/-- Bill charged by `failure_retained_budget_of_budget` for a given `(q, r, loss, N, d)`. -/
def billV2 (q r loss N d : ℕ) : ℕ :=
  let h := max 1 (N + d - r)
  h + h * (d - (loss + 1)) + (N - q)

/-- Pointwise `max_d` surplus `Δ*(t)` over a list `ds` of valid degrees `d`. -/
def deltaMax (q r b loss N : ℕ) (ds : List ℕ) (t : ℕ) : ℤ :=
  match ds with
  | [] => 0
  | d0 :: rest =>
    rest.foldl (fun acc d =>
      max acc ((dpMonotone q r d (q - b) t : ℤ) - (billV2 q r loss N d : ℤ)))
      ((dpMonotone q r d0 (q - b) t : ℤ) - (billV2 q r loss N d0 : ℤ))

private theorem foldl_max_ge (f : ℕ → ℤ) :
    ∀ (l : List ℕ) (init : ℤ),
      init ≤ l.foldl (fun acc d => max acc (f d)) init ∧
      ∀ d ∈ l, f d ≤ l.foldl (fun acc d => max acc (f d)) init
  | [], init => ⟨le_rfl, fun _ h => by simp at h⟩
  | a :: as, init => by
    obtain ⟨h1, h2⟩ := foldl_max_ge f as (max init (f a))
    refine ⟨(le_max_left _ _).trans h1, fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hm
    · exact (le_max_right _ _).trans h1
    · exact h2 d hm

private theorem foldl_max_exists (f : ℕ → ℤ) :
    ∀ (l : List ℕ) (init : ℤ),
      l.foldl (fun acc d => max acc (f d)) init = init ∨
      ∃ d ∈ l, l.foldl (fun acc d => max acc (f d)) init = f d
  | [], init => Or.inl rfl
  | a :: as, init => by
    rcases foldl_max_exists f as (max init (f a)) with h | ⟨d, hm, hd⟩
    · rw [List.foldl_cons, h]
      rcases max_choice init (f a) with hm' | hm'
      · exact Or.inl hm'
      · exact Or.inr ⟨a, List.mem_cons_self, hm'⟩
    · exact Or.inr ⟨d, List.mem_cons_of_mem a hm, by simpa only [List.foldl_cons] using hd⟩

/-- Variable-`b`, `clamp_top` lower bound `ellB r b n t` at `t = k - j`. -/
def ellB (r b : ℕ) (n : ℤ) (t : ℕ) : ℤ :=
  if b ≤ t then (r : ℤ) * b else max 0 ((r : ℤ) * t - n)

/-- Layer ramp weight `f_v2 (i)` at `i = 1..k` (`t = k - i`), with `f_v2 0 = 0`. -/
def rampV2 (q r k b loss N : ℕ) (ds : List ℕ) (i : ℕ) : ℤ :=
  if i = 0 then 0
  else
    let t := k - i
    let n : ℤ := (N : ℤ) - r
    let eb := ellB r b n t
    max 0 (deltaMax q r b loss N ds t - eb) + 2 * (eb - ((r : ℤ) * t - n))

private theorem sum_shell_v2 {D : CH.Digraph} {V : Finset ℕ} {u k : ℕ} {F g : ℕ → ℤ}
    (constant : ∀ i, i < k → ∀ v ∈ bfs D V u (i + 1), F v = g i) :
    ∑ v ∈ puncture D V u k, F v =
      ∑ i ∈ range k, ((bfs D V u (i + 1)).card : ℤ) * g i := by
  classical
  induction k with
  | zero => simp [puncture]
  | succ k ih =>
    have dis : Disjoint (puncture D V u k) (bfs D V u (k + 1)) := by
      apply disjoint_left.mpr
      intro x hx nx
      obtain ⟨j, hj, xj⟩ := mem_biUnion.mp hx
      exact disjoint_left.mp (bfs_disj j (k + 1) (by have := (mem_Icc.mp hj).2; omega)) xj nx
    rw [puncture_succ, sum_union dis, ih (fun i hi => constant i (by omega)), sum_range_succ]
    congr 1
    calc _ = ∑ _v ∈ bfs D V u (k + 1), g k := sum_congr rfl (constant k (by omega))
      _ = _ := by simp

private theorem weighted_prefix_v2 (w P : ℕ → ℤ) (h0 : P 0 = 0)
    (step : ∀ i, P (i + 1) = P i + w i) (k : ℕ) :
    ∑ i ∈ range k, w i * ((k : ℤ) - 1 - i) = ∑ i ∈ range k, P i := by
  have mass (m : ℕ) : ∑ i ∈ range m, w i = P m := by
    induction m with
    | zero => simp [h0]
    | succ m im => rw [sum_range_succ, im, step]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, Nat.cast_succ]
    have term (i : ℕ) : w i * ((k : ℤ) + 1 - 1 - i) = w i * ((k : ℤ) - 1 - i) + w i := by ring
    simp_rw [term]
    rw [sum_add_distrib, ih, mass]; ring

private theorem twice_prefix_v2 (P X : ℕ → ℤ) (r : ℤ) (bal : ∀ i, P i = r * i + X i) (k : ℕ) :
    2 * (∑ i ∈ range k, P i) = r * k * ((k : ℤ) - 1) + 2 * (∑ i ∈ range k, X i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, Nat.cast_succ, bal]
    linarith only [ih, show r * ((k : ℤ) + 1) * (k + 1 - 1) = r * k * (k - 1) + 2 * (r * k) by ring]

/-- **Master Boosted V2 Budget Inequality (`graph_budget_v2`):**
Combines DP puncture floor, variable in-ball radius `b ≤ k`, pointwise `max_d` over `ds`,
and `clamp_top` into a single exact weighted excess inequality. -/
theorem graph_budget_v2 {D : CH.Digraph} {V : Finset ℕ} {q r u k b e x N loss : ℕ} {ds : List ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (half : 2 * k ≤ q) (kq : k + 2 ≤ q)
    (width : (bfs D V u (k + 1)).card = N) (np : 0 < N) (nq : N ≤ 2 * q)
    (safe : 1 ≤ loss ∨ N ≤ q)
    (hb1 : 1 ≤ b) (hbk : b ≤ k)
    (hds_ne : ds ≠ [])
    (hds_ok : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ r ∧ 2 * d - 5 ≤ q ∧ max 1 (N + d - r) ≤ N)
    (short : (bfs D V u (k + 2)).card + loss < r)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u k).card = r * k + x)
    (term : (puncture D V u (k + 1)).card = r * (k + 1) + e) :
    let f := rampV2 q r k b loss N ds
    let X := fun i => ((puncture D V u i).card : ℤ) - (r : ℤ) * i
    let n : ℤ := (N : ℤ) - r
    (r : ℤ) * (∑ i ∈ range k, f (i + 1)) + (x : ℤ) * f k +
      (∑ i ∈ range k, X i * (2 * (r : ℤ) - (f (i + 1) - f i))) ≤
      (r : ℤ) * k * ((r : ℤ) - 1) + 2 * (r : ℤ) * k * e + (x : ℤ) ^ 2 - x + 2 * n * x := by
  classical
  subst width
  let U := puncture D V u k
  let N := (bfs D V u (k + 1)).card
  let w := fun i => ((bfs D V u (i + 1)).card : ℤ)
  let P := fun i => ((puncture D V u i).card : ℤ)
  let X := fun i => P i - (r : ℤ) * i
  let n : ℤ := (N : ℤ) - r
  let dep (y : ℕ) := if hy : y ∈ U then Classical.choose (mem_biUnion.mp hy) else 0
  have uniq {y j : ℕ} (j1 : 1 ≤ j) (jk : j ≤ k) (yj : y ∈ bfs D V u j) : dep y = j := by
    have yu : y ∈ U := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨j1, jk⟩, yj⟩
    simp only [dep, dite_eq_left yu]
    by_contra ne
    exact disjoint_left.mp (bfs_disj _ j ne) (Classical.choose_spec (mem_biUnion.mp yu)).2 yj
  let R := RelB D V u k b
  let ℓ := fun y => ellB r b n (k - dep y)
  let Δ := fun y => deltaMax q r b loss N ds (k - dep y)
  have hlower (y : ℕ) (yu : y ∈ U) : ℓ y ≤ (LeanCH.BR.ClaudePair.outR U R y).card := by
    obtain ⟨j, hj, yj⟩ := mem_biUnion.mp yu
    obtain ⟨j1, jk⟩ := mem_Icc.mp hj
    have hd : dep y = j := uniq j1 jk yj
    dsimp only [ℓ, ellB]
    rw [hd]
    by_cases hbt : b ≤ k - j
    · rw [ite_eq_left hbt]
      have h1 := RelB_row_lower_inner (k := k) free hu (by omega) j1 (by omega) yj
        (low y (bfs_sub hu j yj) b (by omega))
      dsimp only [U, R]
      exact_mod_cast h1
    · rw [ite_eq_right hbt]
      apply max_le (Nat.cast_nonneg _)
      have h1 := RelB_row_lower_outer (q := q) (k := k) (b := b) free hu (by omega) j1 jk (by omega) yj
        (low y (bfs_sub hu j yj) (k + 1 - j) (by omega))
      dsimp only [U, R]
      have h1z : (r : ℤ) * ((k + 1 - j : ℕ) : ℤ) ≤
          ((LeanCH.BR.ClaudePair.outR (puncture D V u k) (RelB D V u k b) y).card : ℤ) + (N : ℤ) := by
        exact_mod_cast h1
      have hkj : ((k + 1 - j : ℕ) : ℤ) = ((k - j : ℕ) : ℤ) + 1 := by omega
      rw [hkj] at h1z
      dsimp only [n]
      linarith
  have hupper (z : ℕ) (zu : z ∈ U) :
      ((LeanCH.BR.ClaudePair.inR U R z).card : ℤ) + Δ z ≤ (U.card : ℤ) - 1 := by
    obtain ⟨j, hj, zj⟩ := mem_biUnion.mp zu
    obtain ⟨j1, jk⟩ := mem_Icc.mp hj
    have hd : dep z = j := uniq j1 jk zj
    dsimp only [Δ, deltaMax]
    rw [hd]
    have hcap_d (d : ℕ) (hd_mem : d ∈ ds) :
        ((LeanCH.BR.ClaudePair.inR U R z).card : ℤ) +
          ((dpMonotone q r d (q - b) (k - j) : ℤ) - (billV2 q r loss N d : ℤ)) ≤ (U.card : ℤ) - 1 := by
      obtain ⟨hd2, hdr, hwin, hhn⟩ := hds_ok d hd_mem
      have hcut := pair_column_cap_v2 (Pred := LeanCH.BR.ClaudePair.inR U R z)
        free hu deg kq nq (le_max_left 1 _) hhn (by omega) safe hd2 hdr rq hwin short low
        hb1 hbk j1 jk zj (fun y hy => by
          have hf := mem_filter.mp hy
          exact ⟨hf.1, hf.2.1, hf.2.2⟩)
      have hcutZ : ((LeanCH.BR.ClaudePair.inR U R z).card : ℤ) + 1 +
          (dpMonotone q r d (q - b) (k - j) : ℤ) ≤
          (U.card : ℤ) + (billV2 q r loss N d : ℤ) := by
        dsimp only [billV2]
        have hcut' : (LeanCH.BR.ClaudePair.inR U R z).card + 1 + dpMonotone q r d (q - b) (k - j) ≤
            U.card + (max 1 (N + d - r) + max 1 (N + d - r) * (d - (loss + 1)) + (N - q)) := by
          simpa only [add_assoc] using hcut
        exact_mod_cast hcut'
      linarith
    cases hds_eq : ds with
    | nil => exact (hds_ne hds_eq).elim
    | cons d0 rest =>
      dsimp only
      have hd0_mem : d0 ∈ ds := by rw [hds_eq]; exact List.mem_cons_self
      rcases foldl_max_exists (fun d => (dpMonotone q r d (q - b) (k - j) : ℤ) - (billV2 q r loss N d : ℤ))
          rest ((dpMonotone q r d0 (q - b) (k - j) : ℤ) - (billV2 q r loss N d0 : ℤ)) with hinit | ⟨d, hdm, hdeq⟩
      · rw [hinit]; exact hcap_d d0 hd0_mem
      · rw [hdeq]; exact hcap_d d (by rw [hds_eq]; exact List.mem_cons_of_mem d0 hdm)
  have hcap := cap_count_var (U := U) (R := R)
    (fun _ _ => RelB_irrefl) (fun _ _ _ _ h => RelB_asymm free hu (by omega) h)
    ℓ Δ hlower hupper
  -- Rewrite cap_count_var in terms of f = rampV2 and ℓ_old(y) = r*(k - dep y) - n
  let ℓold := fun y => (r : ℤ) * ((k - dep y : ℕ) : ℤ) - n
  have hrearr : ∑ y ∈ U, (max 0 (Δ y - ℓ y) + 2 * (ℓ y - ℓold y)) ≤
      (U.card : ℤ) * ((U.card : ℤ) - 1) - 2 * ∑ y ∈ U, ℓold y := by
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
    linarith
  have hLHS_shell := sum_shell_v2 (k := k) (D := D) (V := V) (u := u)
    (F := fun y => max 0 (Δ y - ℓ y) + 2 * (ℓ y - ℓold y))
    (g := fun i => rampV2 q r k b loss N ds (i + 1)) (by
      intro i ik y yi
      have hd : dep y = i + 1 := uniq (by omega) (by omega) yi
      dsimp only [Δ, ℓ, ℓold, rampV2]
      rw [ite_eq_right (by omega : i + 1 ≠ 0), hd])
  have hOld_shell := sum_shell_v2 (k := k) (D := D) (V := V) (u := u)
    (F := ℓold) (g := fun i => (r : ℤ) * ((k : ℤ) - 1 - i) - n) (by
      intro i ik y yi
      have hd : dep y = i + 1 := uniq (by omega) (by omega) yi
      dsimp only [ℓold]
      rw [hd]
      have hsub : ((k - (i + 1) : ℕ) : ℤ) = (k : ℤ) - 1 - i := by omega
      rw [hsub])
  have hplus (i : ℕ) : P (i + 1) = P i + w i := by
    dsimp only [P, w]; rw [LeanCH.BR.ExtFloorDepth.next_card, Nat.cast_add]
  have hP0 : P 0 = 0 := by simp [P, puncture]
  have hX0 : X 0 = 0 := by simp [X, hP0]
  have hbal (i : ℕ) : w i = (r : ℤ) + X (i + 1) - X i := by
    dsimp only [X]; rw [hplus, Nat.cast_succ]; ring
  have hXk : X k = (x : ℤ) := by
    dsimp only [X, P]; rw [prev, Nat.cast_add, Nat.cast_mul]; ring
  have hUk : (U.card : ℤ) = (r : ℤ) * k + x := by
    change P k = _; dsimp only [P]; rw [prev]; push_cast; ring
  have he_eq : (x : ℤ) + n = (e : ℤ) := by
    have z := hplus k
    change P (k + 1) = P k + (N : ℤ) at z
    dsimp only [P] at z
    rw [term, prev] at z
    push_cast at z
    dsimp only [n]; linarith
  have hsum_w : ∑ i ∈ range k, w i = (U.card : ℤ) := by
    have hm : ∀ m, ∑ i ∈ range m, w i = P m := by
      intro m; induction m with
      | zero => simp [hP0]
      | succ m im => rw [sum_range_succ, im, hplus]
    exact hm k
  have hsum_old : ∑ y ∈ U, ℓold y = (r : ℤ) * (∑ i ∈ range k, P i) - n * (U.card : ℤ) := by
    rw [hOld_shell]
    have hsplit : ∑ i ∈ range k, w i * ((r : ℤ) * ((k : ℤ) - 1 - i) - n) =
        (r : ℤ) * (∑ i ∈ range k, w i * ((k : ℤ) - 1 - i)) - n * (∑ i ∈ range k, w i) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl; intro i _; ring
    rw [hsplit, weighted_prefix_v2 w P hP0 hplus k, hsum_w]
  have htwice := twice_prefix_v2 P X (r : ℤ) (fun i => by dsimp only [X]; ring) k
  have hRHS_eq : (U.card : ℤ) * ((U.card : ℤ) - 1) - 2 * ∑ y ∈ U, ℓold y =
      (r : ℤ) * k * ((r : ℤ) - 1) + 2 * (r : ℤ) * k * e - 2 * (r : ℤ) * (∑ i ∈ range k, X i)
        + (x : ℤ) ^ 2 - x + 2 * n * x := by
    rw [hsum_old, hUk]
    have htp : 2 * (r : ℤ) * (∑ i ∈ range k, P i) =
        (r : ℤ) * (r * k * ((k : ℤ) - 1) + 2 * (∑ i ∈ range k, X i)) := by
      have hmul := congr_arg ((r : ℤ) * ·) htwice
      linarith
    have he2 : (e : ℤ) = (x : ℤ) + n := he_eq.symm
    rw [he2]
    linarith [htp, show ((r : ℤ) * k + x) * ((r : ℤ) * k + x - 1) -
        ((r : ℤ) * (r * k * ((k : ℤ) - 1) + 2 * (∑ i ∈ range k, X i)) - 2 * n * ((r : ℤ) * k + x)) =
        (r : ℤ) * k * ((r : ℤ) - 1) + 2 * (r : ℤ) * k * (x + n) - 2 * (r : ℤ) * (∑ i ∈ range k, X i)
          + (x : ℤ) ^ 2 - x + 2 * n * x by ring]
  have hident := weighted_identity (r : ℤ) w X (rampV2 q r k b loss N ds) k hX0 hbal
  rw [hXk] at hident
  have hfee_eq :
      (∑ i ∈ range k, X i * (2 * (r : ℤ) - (rampV2 q r k b loss N ds (i + 1) - rampV2 q r k b loss N ds i))) =
      2 * (r : ℤ) * (∑ i ∈ range k, X i) -
        ∑ i ∈ range k, X i * (rampV2 q r k b loss N ds (i + 1) - rampV2 q r k b loss N ds i) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, mul_comm (2 * (r : ℤ))]
  change (r : ℤ) * (∑ i ∈ range k, rampV2 q r k b loss N ds (i + 1)) +
      (x : ℤ) * rampV2 q r k b loss N ds k +
      (∑ i ∈ range k, X i * (2 * (r : ℤ) - (rampV2 q r k b loss N ds (i + 1) - rampV2 q r k b loss N ds i))) ≤ _
  rw [hLHS_shell, hRHS_eq] at hrearr
  rw [hfee_eq]
  linarith only [hrearr, hident]

/-! ### 3. Soundness of the zero-import pure-`Nat` V2 certificate engine -/

/-- Re-export `isOpen37` in `LeanCH.Kernel.PairBoostV2` for public consumers. -/
abbrev isOpen37 := PairBoostV2Certs.isOpen37

private theorem forceNat_eq {α : Type} (x : ℕ) (f : ℕ → α) : forceNat x f = f x := by
  cases x <;> rfl

private theorem forceList_eq {α : Type} (l : List ℕ) (f : List ℕ → α) : forceList l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [forceList, forceNat_eq, ih]

private theorem forceTbl_eq {α : Type} (l : List (ℕ × List ℕ)) (f : List (ℕ × List ℕ) → α) :
    forceTbl l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨d, xs⟩
    simp only [forceTbl, forceNat_eq, forceList_eq, ih]

private theorem natMax_eq_max (a b : ℕ) : natMax a b = max a b := by
  unfold natMax
  cases h : a.ble b with
  | true =>
    dsimp only
    have := Nat.ble_eq.mp h
    omega
  | false =>
    dsimp only
    have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
    omega

private theorem natMin_eq_min (a b : ℕ) : natMin a b = min a b := by
  unfold natMin
  cases h : a.ble b with
  | true =>
    dsimp only
    have := Nat.ble_eq.mp h
    omega
  | false =>
    dsimp only
    have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
    omega

private theorem depthN_eq (q r d : ℕ) : depthN q r d = LeanCH.BR.ExtFloorDepth.depth q r d := by
  unfold depthN LeanCH.BR.ExtFloorDepth.depth; rw [natMin_eq_min]

private theorem kN_eq (q r : ℕ) : kN q r = K q r := by
  unfold kN K
  simp only [natMin_eq_min, depthN_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    or_assoc, and_assoc]

private theorem allowanceN_eq (q j : ℕ) : allowanceN q j = allowance q j := by
  unfold allowanceN allowance
  simp only [Bool.and_eq_true, beq_iff_eq]

private theorem dpStepN_eq (q d M_prev M_curr : ℕ) (isT0 : Bool) :
    dpStepN q d M_prev M_curr isT0 = dpStep q d M_prev M_curr isT0 := by
  unfold dpStepN dpStep
  cases M_curr with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, natMax_eq_max, natMin_eq_min]
    have hs2 : (match (m + 1).ble (q * d), (0 : ℕ).blt (m + 1 - M_prev) with
        | true, true => min d (min (m + 1 - M_prev) (1 + (q * d - (m + 1)) / (m + 1 - M_prev)))
        | _, _ => 0) =
        (if m + 1 ≤ q * d ∧ 0 < m + 1 - M_prev then
          min d (min (m + 1 - M_prev) (1 + (q * d - (m + 1)) / (m + 1 - M_prev))) else 0) := by
      cases h1 : (m + 1).ble (q * d) <;> cases h2 : (0 : ℕ).blt (m + 1 - M_prev)
      · have : ¬ (m + 1 ≤ q * d) := fun hle => by rw [Nat.ble_eq.mpr hle] at h1; cases h1
        simp [this]
      · have : ¬ (m + 1 ≤ q * d) := fun hle => by rw [Nat.ble_eq.mpr hle] at h1; cases h1
        simp [this]
      · have : ¬ (0 < m + 1 - M_prev) := fun hlt => by rw [Nat.blt_eq.mpr hlt] at h2; cases h2
        simp [this]
      · have ha := Nat.ble_eq.mp h1
        have hb := Nat.blt_eq.mp h2
        simp [ha, hb]
    have hs3 : (match isT0, (m + 1).ble (q * d), M_prev.ble (q * d) with
        | true, true, true => min d (min (q * d - (m + 1)) ((q * d - M_prev) / d))
        | _, _, _ => 0) =
        (if isT0 && decide (m + 1 ≤ q * d ∧ M_prev ≤ q * d) then
          min d (min (q * d - (m + 1)) ((q * d - M_prev) / d)) else 0) := by
      cases isT0
      · simp
      · cases h1 : (m + 1).ble (q * d) <;> cases h2 : M_prev.ble (q * d)
        · have : ¬ (m + 1 ≤ q * d) := fun hle => by rw [Nat.ble_eq.mpr hle] at h1; cases h1
          simp [this]
        · have : ¬ (m + 1 ≤ q * d) := fun hle => by rw [Nat.ble_eq.mpr hle] at h1; cases h1
          simp [this]
        · have : ¬ (M_prev ≤ q * d) := fun hle => by rw [Nat.ble_eq.mpr hle] at h2; cases h2
          simp [this]
        · have ha := Nat.ble_eq.mp h1
          have hb := Nat.ble_eq.mp h2
          simp [ha, hb]
    exact congrArg (max _) (congrArg₂ max hs2 hs3)

private theorem dpStep_eq_zero_of_gt {q d M_prev M_curr : ℕ} {isT0 : Bool}
    (hqpos : 0 < q) (hgt : q * d < M_curr) : dpStep q d M_prev M_curr isT0 = 0 := by
  unfold dpStep
  have hne : M_curr ≠ 0 := by omega
  rw [ite_eq_right hne]
  dsimp only
  have hdiv : d + 1 ≤ (M_curr + q - 1) / q := by
    rw [Nat.le_div_iff_mul_le hqpos]
    have : (d + 1) * q = q * d + q := by ring
    omega
  have hs1 : min d (d + 1 - (M_curr + q - 1) / q) = 0 := by omega
  have hnotle : ¬ (M_curr ≤ q * d ∧ 0 < M_curr - M_prev) := by omega
  have hnot3 : (isT0 && decide (M_curr ≤ q * d ∧ M_prev ≤ q * d)) = false := by
    cases isT0 <;> simp [show ¬ (M_curr ≤ q * d ∧ M_prev ≤ q * d) by omega]
  rw [hs1, ite_eq_right hnotle, hnot3]
  simp

private theorem dpIter_const_of_gt (q d : ℕ) (hq : 0 < q) :
    ∀ (s Mp Mc : ℕ) (t0 : Bool), q * d < Mc → dpIter q d s Mp Mc t0 = Mc := by
  intro s
  induction s with
  | zero => intro Mp Mc t0 _; rfl
  | succ s ih =>
    intro Mp Mc t0 hgt
    unfold dpIter
    dsimp only
    rw [dpStep_eq_zero_of_gt hq hgt, add_zero]
    exact ih Mc Mc false hgt

private theorem dpIterN_eq (q d : ℕ) :
    ∀ (s Mp Mc : ℕ) (t0 : Bool), dpIterN q d s Mp Mc t0 = dpIter q d s Mp Mc t0 := by
  intro s
  induction s with
  | zero => intro Mp Mc t0; rfl
  | succ s ih =>
    intro Mp Mc t0
    unfold dpIterN dpIter
    dsimp only
    cases h1 : (0 : ℕ).blt q <;> cases h2 : (q * d).blt Mc
    · simp only [forceNat_eq, dpStepN_eq]; exact ih _ _ _
    · simp only [forceNat_eq, dpStepN_eq]; exact ih _ _ _
    · simp only [forceNat_eq, dpStepN_eq]; exact ih _ _ _
    · have hq := Nat.blt_eq.mp h1
      have hgt := Nat.blt_eq.mp h2
      rw [dpStep_eq_zero_of_gt hq hgt, add_zero, dpIter_const_of_gt q d hq s Mc Mc false hgt]

private theorem dpRawN_eq (q r d a t : ℕ) : dpRawN q r d a t = dpRaw q r d a t := by
  unfold dpRawN dpRaw
  simp only [forceNat_eq, natMin_eq_min, dpIterN_eq]
  cases h : (1 : ℕ).ble (min t a) with
  | true =>
    have h1 := Nat.ble_eq.mp h
    simp [h1]
  | false =>
    have h1 : ¬ (1 ≤ min t a) := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
    simp [h1]

private theorem dpArrN_tail (q r d a m : ℕ) :
    (dpArrN q r d a (m + 1)).tail = dpArrN q r d a m := by
  conv_lhs => unfold dpArrN
  cases dpArrN q r d a m with
  | nil => simp [forceNat_eq]
  | cons hd tl => simp [forceNat_eq]

private theorem dpArrN_spec (q r d a : ℕ) :
    ∀ m, (dpArrN q r d a m).length = m ∧
      (∀ t < m, (dpArrN q r d a m).getD (m - 1 - t) 0 = dpMonotone q r d a t) ∧
      (1 ≤ m → (dpArrN q r d a m).headD 0 = dpMonotone q r d a (m - 1)) := by
  intro m
  induction m with
  | zero => simp [dpArrN]
  | succ m ih =>
    obtain ⟨hlen, hget, hhead⟩ := ih
    unfold dpArrN
    cases hm : dpArrN q r d a m with
    | nil =>
      have hm0 : m = 0 := by rw [hm] at hlen; simpa using hlen.symm
      subst hm0
      simp only [forceNat_eq, dpRawN_eq]
      refine ⟨by simp, ?_, fun _ => by simp [dpMonotone]⟩
      intro t ht
      have : t = 0 := by omega
      subst this
      simp [dpMonotone]
    | cons hd tl =>
      have hm_pos : 1 ≤ m := by rw [hm] at hlen; simp at hlen; omega
      have hhd_eq : hd = dpMonotone q r d a (m - 1) := by
        have := hhead hm_pos
        rw [hm] at this
        simpa [List.headD] using this
      have hval : natMax hd (dpRawN q r d a m) = dpMonotone q r d a m := by
        rw [natMax_eq_max, hhd_eq, dpRawN_eq]
        cases m with
        | zero => omega
        | succ m0 => simp [dpMonotone]
      simp only [forceNat_eq, hval, List.length_cons, List.headD_cons]
      refine ⟨by rw [hm] at hlen; simpa using hlen, ?_, fun _ => rfl⟩
      intro t ht
      by_cases htm : t = m
      · subst htm; simp
      · have hidx : m + 1 - 1 - t = (m - 1 - t) + 1 := by omega
        rw [hidx, List.getD_cons_succ, ← hm]
        exact hget t (by omega)

private theorem dpArrN_eq_reverse_map (q r d a : ℕ) :
    ∀ m, dpArrN q r d a m = (List.range m).reverse.map (dpMonotone q r d a) := by
  intro m
  apply List.ext_getElem
  · rw [(dpArrN_spec q r d a m).1]; simp
  · intro i hi1 hi2
    have him : i < m := by rw [(dpArrN_spec q r d a m).1] at hi1; exact hi1
    have hget := (dpArrN_spec q r d a m).2.1 (m - 1 - i) (by omega)
    rw [show m - 1 - (m - 1 - i) = i by omega] at hget
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some] at hget
    rw [hget, List.getElem_map, List.getElem_reverse, List.getElem_range]
    congr 1; simp

private theorem billN_eq (q r loss N d : ℕ) : billN q r loss N d = billV2 q r loss N d := by
  unfold billN billV2; rw [natMax_eq_max]

private theorem candDsFast_ok {q r d : ℕ} (hd : d ∈ candDsFast q r) :
    2 ≤ d ∧ d ≤ r ∧ 2 * d - 5 ≤ q := by
  unfold candDsFast at hd
  rw [List.mem_filter] at hd
  have h := of_decide_eq_true hd.2
  simp only [Bool.and_eq_true, decide_eq_true_eq, natMin_eq_min] at h
  omega

private theorem candDsFull_ok {q r d : ℕ} (hd : d ∈ candDsFull q r) :
    2 ≤ d ∧ d ≤ r ∧ 2 * d - 5 ≤ q := by
  unfold candDsFull at hd
  rw [List.mem_filter] at hd
  have h := of_decide_eq_true hd.2
  simp only [Bool.and_eq_true, decide_eq_true_eq, natMin_eq_min] at h
  omega

/-! #### 3a. Pure-`Nat` `bill - (N - r)` upper bounds & `O(k)` interval screening -/

private theorem bill_sub_n_le {q r e loss N d : ℕ}
    (rq : r ≤ q) (d2 : 2 ≤ d) (dr : d ≤ r) (er : e < r) (eloss : e ≤ loss)
    (np : 0 < N) (hNr : N ≤ r + e) :
    (billV2 q r loss N d : ℤ) - ((N : ℤ) - r) ≤ (natMax (d * d - e * e) (d + r) : ℤ) := by
  unfold billV2
  rw [natMax_eq_max]
  dsimp only
  have hsub_le : d - (loss + 1) ≤ d - (e + 1) := by omega
  by_cases hsmall : N + d ≤ r + 1
  · have hh1 : max 1 (N + d - r) = 1 := by omega
    have hNq : N - q = 0 := by omega
    rw [hh1, hNq, one_mul, add_zero]
    have h1 : 1 + (d - (loss + 1)) ≤ d := by omega
    have h2 : d + r ≤ max (d * d - e * e) (d + r) := le_max_right _ _
    omega
  · have hh_eq : max 1 (N + d - r) = N + d - r := by omega
    rw [hh_eq]
    let x : ℕ := r + e - N
    have hN_eq : (N : ℤ) - r = (e : ℤ) - x := by dsimp only [x]; omega
    have hh_Z : ((N + d - r : ℕ) : ℤ) = (d : ℤ) + e - x := by dsimp only [x]; omega
    by_cases hde : d ≤ e + 1
    · have hz : d - (loss + 1) = 0 := by omega
      rw [hz, mul_zero, add_zero]
      have h2 : d + r ≤ max (d * d - e * e) (d + r) := le_max_right _ _
      have hNq : N - q ≤ r := by omega
      omega
    · have hmul_le : (N + d - r) * (d - (loss + 1)) ≤ (N + d - r) * (d - (e + 1)) :=
        Nat.mul_le_mul_left _ hsub_le
      have hmulZ : ((N + d - r : ℕ) : ℤ) * ((d - (loss + 1) : ℕ) : ℤ) ≤
          ((d : ℤ) + e - x) * ((d : ℤ) - e - 1) := by
        have h2 : ((d - (e + 1) : ℕ) : ℤ) = (d : ℤ) - e - 1 := by omega
        calc ((N + d - r : ℕ) : ℤ) * ((d - (loss + 1) : ℕ) : ℤ)
            ≤ ((N + d - r : ℕ) : ℤ) * ((d - (e + 1) : ℕ) : ℤ) := by exact_mod_cast hmul_le
          _ = ((d : ℤ) + e - x) * ((d : ℤ) - e - 1) := by rw [hh_Z, h2]
      have hdd : e * e ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
      set M : ℕ := max (d * d - e * e) (d + r)
      have hmax : ((d * d - e * e : ℕ) : ℤ) ≤ (M : ℤ) := Nat.cast_le.mpr (le_max_left _ _)
      have hsub_dd : ((d * d - e * e : ℕ) : ℤ) = (d : ℤ) * d - (e : ℤ) * e := by
        rw [Nat.cast_sub hdd]; push_cast; rfl
      have hx_nn : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg _
      have hx_prod1 : (0 : ℤ) ≤ (x : ℤ) * ((d : ℤ) - e - 1) := mul_nonneg hx_nn (by omega)
      have hx_prod2 : (0 : ℤ) ≤ (x : ℤ) * ((d : ℤ) - e) := mul_nonneg hx_nn (by omega)
      by_cases hqN : q < N
      · have hNq_le : ((N - q : ℕ) : ℤ) ≤ (e : ℤ) - x := by omega
        push_cast
        linarith [hmulZ, hmax, hsub_dd, hNq_le, hh_Z, hN_eq, hx_prod2,
          show ((d : ℤ) + e - x) + ((d : ℤ) + e - x) * ((d : ℤ) - e - 1) =
            (d : ℤ) * d - (e : ℤ) * e - (x : ℤ) * ((d : ℤ) - e) by ring]
      · have hNq0 : N - q = 0 := by omega
        rw [hNq0]; push_cast
        linarith [hmulZ, hmax, hsub_dd, hh_Z, hN_eq, hx_prod1, (Nat.cast_nonneg e : (0 : ℤ) ≤ e),
          show ((d : ℤ) + e - x) + ((d : ℤ) + e - x) * ((d : ℤ) - e - 1) - ((e : ℤ) - x) =
            (d : ℤ) * d - (e : ℤ) * e - e - (x : ℤ) * ((d : ℤ) - e - 1) by ring]

private theorem bill_sub_n_le_drop {q r A N d : ℕ}
    (rq : r ≤ q) (d2 : 2 ≤ d) (dr : d ≤ r) (Ar : A < r) (A1 : 1 ≤ A)
    (np : 0 < N) (hNr : N ≤ r + A) :
    (billV2 q r (A - 1) N d : ℤ) - ((N : ℤ) - r) ≤ (natMax (d * d + d + A - A * A) (d + r) : ℤ) := by
  unfold billV2
  rw [natMax_eq_max, show A - 1 + 1 = A by omega]
  dsimp only
  by_cases hsmall : N + d ≤ r + 1
  · have hh1 : max 1 (N + d - r) = 1 := by omega
    have hNq : N - q = 0 := by omega
    rw [hh1, hNq, one_mul, add_zero]
    have h1 : 1 + (d - A) ≤ d := by omega
    have h2 : d + r ≤ max (d * d + d + A - A * A) (d + r) := le_max_right _ _
    omega
  · have hh_eq : max 1 (N + d - r) = N + d - r := by omega
    rw [hh_eq]
    let x : ℕ := r + A - N
    have hN_eq : (N : ℤ) - r = (A : ℤ) - x := by dsimp only [x]; omega
    have hh_Z : ((N + d - r : ℕ) : ℤ) = (d : ℤ) + A - x := by dsimp only [x]; omega
    by_cases hdA : d ≤ A
    · have hz : d - A = 0 := by omega
      rw [hz, mul_zero, add_zero]
      have h2 : d + r ≤ max (d * d + d + A - A * A) (d + r) := le_max_right _ _
      have hNq : N - q ≤ r := by omega
      omega
    · have hdA_Z : ((d - A : ℕ) : ℤ) = (d : ℤ) - A := by omega
      have hdd : A * A ≤ d * d + d + A := by
        have : A * A ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
        omega
      set M : ℕ := max (d * d + d + A - A * A) (d + r)
      have hmax : ((d * d + d + A - A * A : ℕ) : ℤ) ≤ (M : ℤ) := Nat.cast_le.mpr (le_max_left _ _)
      have hsub_dd : ((d * d + d + A - A * A : ℕ) : ℤ) = (d : ℤ) * d + d + A - (A : ℤ) * A := by
        rw [Nat.cast_sub hdd]; push_cast; rfl
      have hx_nn : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg _
      have hx_prod1 : (0 : ℤ) ≤ (x : ℤ) * ((d : ℤ) - A) := mul_nonneg hx_nn (by omega)
      have hx_prod2 : (0 : ℤ) ≤ (x : ℤ) * ((d : ℤ) - A + 1) := mul_nonneg hx_nn (by omega)
      by_cases hqN : q < N
      · have hNq_le : ((N - q : ℕ) : ℤ) ≤ (A : ℤ) - x := by omega
        push_cast
        rw [hh_Z, hdA_Z]
        linarith [hmax, hsub_dd, hNq_le, hN_eq, hx_prod2,
          show ((d : ℤ) + A - x) + ((d : ℤ) + A - x) * ((d : ℤ) - A) =
            (d : ℤ) * d + d + A - (A : ℤ) * A - (x : ℤ) * ((d : ℤ) - A + 1) by ring]
      · have hNq0 : N - q = 0 := by omega
        rw [hNq0]; push_cast
        rw [hh_Z, hdA_Z]
        linarith [hmax, hsub_dd, hN_eq, hx_prod1, (Nat.cast_nonneg A : (0 : ℤ) ≤ A),
          show ((d : ℤ) + A - x) + ((d : ℤ) + A - x) * ((d : ℤ) - A) - ((A : ℤ) - x) =
            (d : ℤ) * d + d - (A : ℤ) * A - (x : ℤ) * ((d : ℤ) - A) by ring]

private theorem bill_sub_n_le_lo {q r e loss N d : ℕ}
    (rq : r ≤ q) (d2 : 2 ≤ d) (dr : d ≤ r) (er : e < r) (eloss : e ≤ loss)
    (np : 0 < N) (hNlt : N < r) :
    (billV2 q r loss N d : ℤ) - ((N : ℤ) - r) ≤ (natMax ((d - 1) * (d - e) + 1) (d + r - 1) : ℤ) := by
  unfold billV2
  rw [natMax_eq_max]
  dsimp only
  have hNq0 : N - q = 0 := by omega
  rw [hNq0, add_zero]
  by_cases hsmall : N + d ≤ r + 1
  · have hh1 : max 1 (N + d - r) = 1 := by omega
    rw [hh1, one_mul]
    have h1 : 1 + (d - (loss + 1)) ≤ d := by omega
    have h2 : d + r - 1 ≤ max ((d - 1) * (d - e) + 1) (d + r - 1) := le_max_right _ _
    omega
  · have hh_eq : max 1 (N + d - r) = N + d - r := by omega
    rw [hh_eq]
    by_cases hde : d ≤ e + 1
    · have hz : d - (loss + 1) = 0 := by omega
      rw [hz, mul_zero, add_zero]
      have h2 : d + r - 1 ≤ max ((d - 1) * (d - e) + 1) (d + r - 1) := le_max_right _ _
      omega
    · let m : ℕ := r - N
      have hm1 : 1 ≤ m := by dsimp only [m]; omega
      have hN_eq : (N : ℤ) - r = -(m : ℤ) := by dsimp only [m]; omega
      have hh_Z : ((N + d - r : ℕ) : ℤ) = (d : ℤ) - m := by dsimp only [m]; omega
      have hmul_le : (N + d - r) * (d - (loss + 1)) ≤ (N + d - r) * (d - (e + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      have hmulZ : ((N + d - r : ℕ) : ℤ) * ((d - (loss + 1) : ℕ) : ℤ) ≤
          ((d : ℤ) - m) * ((d : ℤ) - e - 1) := by
        have h2 : ((d - (e + 1) : ℕ) : ℤ) = (d : ℤ) - e - 1 := by omega
        calc ((N + d - r : ℕ) : ℤ) * ((d - (loss + 1) : ℕ) : ℤ)
            ≤ ((N + d - r : ℕ) : ℤ) * ((d - (e + 1) : ℕ) : ℤ) := by exact_mod_cast hmul_le
          _ = ((d : ℤ) - m) * ((d : ℤ) - e - 1) := by rw [hh_Z, h2]
      set M : ℕ := max ((d - 1) * (d - e) + 1) (d + r - 1)
      have hmax : (((d - 1) * (d - e) + 1 : ℕ) : ℤ) ≤ (M : ℤ) := Nat.cast_le.mpr (le_max_left _ _)
      have hcast_lhs : (((d - 1) * (d - e) + 1 : ℕ) : ℤ) = ((d : ℤ) - 1) * ((d : ℤ) - e) + 1 := by
        have h1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
        have h2 : ((d - e : ℕ) : ℤ) = (d : ℤ) - e := by omega
        push_cast; rw [h1, h2]
      have hprod : (0 : ℤ) ≤ ((m : ℤ) - 1) * ((d : ℤ) - e - 1) :=
        mul_nonneg (by omega) (by omega)
      push_cast
      linarith [hmulZ, hmax, hcast_lhs, hh_Z, hN_eq, hprod,
        show ((d : ℤ) - m) + ((d : ℤ) - m) * ((d : ℤ) - e - 1) + (m : ℤ) =
          ((d : ℤ) - 1) * ((d : ℤ) - e) + 1 - ((m : ℤ) - 1) * ((d : ℤ) - e - 1) by ring]

private theorem bill_sub_n_le_hi {q r e loss N d : ℕ}
    (rq : r ≤ q) (d2 : 2 ≤ d) (dr : d ≤ r) (er : e < r) (eloss : e ≤ loss)
    (hNge : r ≤ N) (hNr : N ≤ r + e) :
    (billV2 q r loss N d : ℤ) - ((N : ℤ) - r) ≤ (natMax (d * d - e * e) (d + e) : ℤ) := by
  unfold billV2
  rw [natMax_eq_max]
  dsimp only
  have hh_eq : max 1 (N + d - r) = N + d - r := by omega
  rw [hh_eq]
  let x : ℕ := r + e - N
  have hN_eq : (N : ℤ) - r = (e : ℤ) - x := by dsimp only [x]; omega
  have hh_Z : ((N + d - r : ℕ) : ℤ) = (d : ℤ) + e - x := by dsimp only [x]; omega
  by_cases hde : d ≤ e + 1
  · have hz : d - (loss + 1) = 0 := by omega
    rw [hz, mul_zero, add_zero]
    have h2 : d + e ≤ max (d * d - e * e) (d + e) := le_max_right _ _
    have hNq : N - q ≤ e := by omega
    omega
  · have hmul_le : (N + d - r) * (d - (loss + 1)) ≤ (N + d - r) * (d - (e + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have hmulZ : ((N + d - r : ℕ) : ℤ) * ((d - (loss + 1) : ℕ) : ℤ) ≤
        ((d : ℤ) + e - x) * ((d : ℤ) - e - 1) := by
      have h2 : ((d - (e + 1) : ℕ) : ℤ) = (d : ℤ) - e - 1 := by omega
      calc ((N + d - r : ℕ) : ℤ) * ((d - (loss + 1) : ℕ) : ℤ)
          ≤ ((N + d - r : ℕ) : ℤ) * ((d - (e + 1) : ℕ) : ℤ) := by exact_mod_cast hmul_le
        _ = ((d : ℤ) + e - x) * ((d : ℤ) - e - 1) := by rw [hh_Z, h2]
    have hdd : e * e ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
    set M : ℕ := max (d * d - e * e) (d + e)
    have hmax : ((d * d - e * e : ℕ) : ℤ) ≤ (M : ℤ) := Nat.cast_le.mpr (le_max_left _ _)
    have hsub_dd : ((d * d - e * e : ℕ) : ℤ) = (d : ℤ) * d - (e : ℤ) * e := by
      rw [Nat.cast_sub hdd]; push_cast; rfl
    have hx_nn : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg _
    have hx_prod1 : (0 : ℤ) ≤ (x : ℤ) * ((d : ℤ) - e - 1) := mul_nonneg hx_nn (by omega)
    have hx_prod2 : (0 : ℤ) ≤ (x : ℤ) * ((d : ℤ) - e) := mul_nonneg hx_nn (by omega)
    by_cases hqN : q < N
    · have hNq_le : ((N - q : ℕ) : ℤ) ≤ (e : ℤ) - x := by omega
      push_cast
      linarith [hmulZ, hmax, hsub_dd, hNq_le, hh_Z, hN_eq, hx_prod2,
        show ((d : ℤ) + e - x) + ((d : ℤ) + e - x) * ((d : ℤ) - e - 1) =
          (d : ℤ) * d - (e : ℤ) * e - (x : ℤ) * ((d : ℤ) - e) by ring]
    · have hNq0 : N - q = 0 := by omega
      rw [hNq0]; push_cast
      linarith [hmulZ, hmax, hsub_dd, hh_Z, hN_eq, hx_prod1, (Nat.cast_nonneg e : (0 : ℤ) ≤ e),
        show ((d : ℤ) + e - x) + ((d : ℤ) + e - x) * ((d : ℤ) - e - 1) - ((e : ℤ) - x) =
          (d : ℤ) * d - (e : ℤ) * e - e - (x : ℤ) * ((d : ℤ) - e - 1) by ring]

private theorem fastESumN_go_spec (r billMax : ℕ) (F : ℕ → ℕ) :
    ∀ (m acc last : ℕ),
      fastESumN.go r billMax (m - 1) ((List.range m).reverse.map F) acc last =
        (acc + ∑ i ∈ range m, (F (m - 1 - i) - (billMax + r * (m - 1 - i))),
         if m = 0 then last else F 0 - billMax) := by
  intro m
  induction m with
  | zero => intro acc last; simp [fastESumN.go]
  | succ m ih =>
    intro acc last
    rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, List.map_cons]
    unfold fastESumN.go
    simp only [forceNat_eq]
    have hm_sub : m + 1 - 1 = m := by omega
    rw [hm_sub]
    have hnext := ih (acc + (F m - (billMax + r * m))) (F m - (billMax + r * m))
    by_cases hm0 : m = 0
    · subst hm0
      simp only [List.range_zero, List.reverse_nil, List.map_nil, fastESumN.go, Nat.zero_sub,
        mul_zero, add_zero, zero_add, sum_range_one, one_ne_zero, ↓reduceIte]
    · rw [hnext]
      simp only [hm0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      refine Prod.ext ?_ rfl
      dsimp only
      rw [sum_range_succ', Nat.sub_zero]
      have hcongr : ∑ i ∈ range m, (F (m - 1 - i) - (billMax + r * (m - 1 - i))) =
          ∑ i ∈ range m, (F (m - (i + 1)) - (billMax + r * (m - (i + 1)))) := by
        apply sum_congr rfl; intro i _; rw [show m - 1 - i = m - (i + 1) by omega]
      rw [hcongr]; omega

private theorem step_diff_le_two_r (r v0 v1 l0 : ℤ) (hmono : v0 ≤ v1) (hl1 : 0 ≤ l0 + r) (hr : 0 ≤ r) :
    (max 0 (v0 - max 0 l0) + 2 * (max 0 l0 - l0)) -
    (max 0 (v1 - max 0 (l0 + r)) + 2 * (max 0 (l0 + r) - (l0 + r))) ≤ 2 * r := by
  rw [max_eq_right hl1]
  have h1 := le_max_left (0 : ℤ) (v1 - (l0 + r))
  have h2 := le_max_right (0 : ℤ) (v1 - (l0 + r))
  by_cases hl0 : 0 ≤ l0
  · rw [max_eq_right hl0]
    have hA : max 0 (v0 - l0) - max 0 (v1 - (l0 + r)) ≤ r := by
      apply sub_le_iff_le_add.mpr
      apply max_le <;> linarith
    linarith
  · have hm0 : max 0 l0 = 0 := max_eq_left (by linarith)
    rw [hm0]
    have hA : max 0 (v0 - 0) - max 0 (v1 - (l0 + r)) ≤ l0 + r := by
      apply sub_le_iff_le_add.mpr
      apply max_le <;> linarith
    linarith

private theorem step_diff_c1_le_two_r (r v0 v1 l1 n : ℤ) (hmono : v0 ≤ v1) (hn : 0 ≤ n) (hr : 0 ≤ r)
    (hl0 : 0 ≤ l1 - r - n) :
    (max 0 (v0 - max 0 (l1 - r - n)) + 2 * (max 0 (l1 - r - n) - (l1 - r - n))) -
    (max 0 (v1 - l1) + 2 * (l1 - (l1 - n))) ≤ 2 * r := by
  rw [max_eq_right hl0]
  have h1 := le_max_left (0 : ℤ) (v1 - l1)
  have h2 := le_max_right (0 : ℤ) (v1 - l1)
  have hA : max 0 (v0 - (l1 - r - n)) - max 0 (v1 - l1) ≤ r + n := by
    apply sub_le_iff_le_add.mpr
    apply max_le <;> linarith
  linarith

private theorem fastESumN_sound_core {D : CH.Digraph} {V : Finset ℕ} {q r u k b e x N loss d billMax : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (half : 2 * k ≤ q) (kq : k + 2 ≤ q) (hk1 : 1 ≤ k)
    (hb_case : b = k ∨ (3 ≤ k ∧ b = k - 1 ∧ r ≤ N))
    (width : (bfs D V u (k + 1)).card = N) (np : 0 < N) (nq : N ≤ 2 * q)
    (er : e < r) (safe : 1 ≤ loss ∨ N ≤ q)
    (hd2 : 2 ≤ d) (hdr : d ≤ r) (hwin : 2 * d - 5 ≤ q)
    (hbill : (billV2 q r loss N d : ℤ) - ((N : ℤ) - r) ≤ (billMax : ℤ))
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u k).card = r * k + x)
    (term : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (short : (bfs D V u (k + 2)).card + loss < r) :
    let res := fastESumN r billMax k (dpArrN q r d (q - b) k)
    (r : ℤ) * (res.1 : ℤ) + (x : ℤ) * (res.2 : ℤ) ≤
      (r : ℤ) * k * ((r : ℤ) - 1 + 2 * e) + (x : ℤ) * (2 * (e : ℤ) - 1 - x) := by
  dsimp only
  have hrel := LeanCH.BR.ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k)
  change (puncture D V u (k + 1)).card = (puncture D V u k).card + (bfs D V u (k + 1)).card at hrel
  rw [prev, term, width, Nat.mul_succ] at hrel
  have hNr : N ≤ r + e := by omega
  have hhn : max 1 (N + d - r) ≤ N := by omega
  have hb1 : 1 ≤ b := by rcases hb_case with rfl | ⟨_, rfl, _⟩ <;> omega
  have hbk : b ≤ k := by rcases hb_case with rfl | ⟨_, rfl, _⟩ <;> omega
  have hbud := graph_budget_v2 (b := b) (ds := [d]) free hu deg rq half kq width np nq safe
    hb1 hbk (by simp) (fun d' hd' => by rw [List.mem_singleton] at hd'; subst hd'; exact ⟨hd2, hdr, hwin, hhn⟩)
    short low prev term
  rw [dpArrN_eq_reverse_map]
  unfold fastESumN
  rw [fastESumN_go_spec]
  simp only [zero_add, show k ≠ 0 by omega, ↓reduceIte]
  have hterm_ge : ∀ i < k,
      ((dpMonotone q r d (q - b) (k - 1 - i) - (billMax + r * (k - 1 - i)) : ℕ) : ℤ) ≤
      rampV2 q r k b loss N [d] (i + 1) := by
    intro i hik
    unfold rampV2 deltaMax ellB
    rw [ite_eq_right (by omega : i + 1 ≠ 0)]
    dsimp only
    simp only [List.foldl_nil]
    have ht_eq : k - (i + 1) = k - 1 - i := by omega
    rw [ht_eq]
    by_cases hbt : b ≤ k - 1 - i
    · have ⟨hk3, hbeq, hNge⟩ : 3 ≤ k ∧ b = k - 1 ∧ r ≤ N := by
        rcases hb_case with rfl | h; · omega
        · exact h
      have hteq : k - 1 - i = b := by omega
      rw [ite_eq_left hbt, hteq]
      have hn0 : (0 : ℤ) ≤ (N : ℤ) - r := by omega
      have hnat_sub : ((dpMonotone q r d (q - b) b - (billMax + r * b) : ℕ) : ℤ) =
          max 0 ((dpMonotone q r d (q - b) b : ℤ) - ((billMax : ℤ) + (r : ℤ) * b)) := by
        by_cases hle : billMax + r * b ≤ dpMonotone q r d (q - b) b
        · rw [Nat.cast_sub hle]; push_cast; rw [max_eq_right (by omega)]
        · have hz : dpMonotone q r d (q - b) b - (billMax + r * b) = 0 := by omega
          rw [hz, Nat.cast_zero, max_eq_left (by omega)]
      rw [hnat_sub]
      apply max_le
      · linarith [le_max_left (0 : ℤ) ((dpMonotone q r d (q - b) b : ℤ) - (billV2 q r loss N d : ℤ) - (r : ℤ) * b)]
      · linarith [le_max_right (0 : ℤ) ((dpMonotone q r d (q - b) b : ℤ) - (billV2 q r loss N d : ℤ) - (r : ℤ) * b)]
    · rw [ite_eq_right hbt]
      have hnat_sub : ((dpMonotone q r d (q - b) (k - 1 - i) - (billMax + r * (k - 1 - i)) : ℕ) : ℤ) =
          max 0 ((dpMonotone q r d (q - b) (k - 1 - i) : ℤ) - ((billMax : ℤ) + (r : ℤ) * (k - 1 - i : ℕ))) := by
        by_cases hle : billMax + r * (k - 1 - i) ≤ dpMonotone q r d (q - b) (k - 1 - i)
        · rw [Nat.cast_sub hle]; push_cast; rw [max_eq_right (by omega)]
        · have hz : dpMonotone q r d (q - b) (k - 1 - i) - (billMax + r * (k - 1 - i)) = 0 := by omega
          rw [hz, Nat.cast_zero, max_eq_left (by omega)]
      rw [hnat_sub]
      by_cases hpos : 0 ≤ (r : ℤ) * ((k - 1 - i : ℕ) : ℤ) - ((N : ℤ) - r)
      · rw [max_eq_right hpos]
        have h1 : 2 * (((r : ℤ) * ((k - 1 - i : ℕ) : ℤ) - ((N : ℤ) - r)) -
            ((r : ℤ) * ((k - 1 - i : ℕ) : ℤ) - ((N : ℤ) - r))) = 0 := by ring
        rw [h1, add_zero]
        apply max_le_max_left; linarith
      · have hm0 : max 0 ((r : ℤ) * ((k - 1 - i : ℕ) : ℤ) - ((N : ℤ) - r)) = 0 := max_eq_left (by linarith)
        rw [hm0]
        apply max_le
        · linarith [le_max_left (0 : ℤ) ((dpMonotone q r d (q - b) (k - 1 - i) : ℤ) - (billV2 q r loss N d : ℤ) - 0)]
        · linarith [le_max_right (0 : ℤ) ((dpMonotone q r d (q - b) (k - 1 - i) : ℤ) - (billV2 q r loss N d : ℤ) - 0)]
  have hsum_ge : ((∑ i ∈ range k, (dpMonotone q r d (q - b) (k - 1 - i) - (billMax + r * (k - 1 - i))) : ℕ) : ℤ) ≤
      ∑ i ∈ range k, rampV2 q r k b loss N [d] (i + 1) := by
    rw [Nat.cast_sum]
    exact sum_le_sum (fun i hi => hterm_ge i (mem_range.mp hi))
  have hfk_ge : ((dpMonotone q r d (q - b) 0 - billMax : ℕ) : ℤ) ≤ rampV2 q r k b loss N [d] k := by
    have := hterm_ge (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega, show k - 1 - (k - 1) = 0 by omega, mul_zero, add_zero] at this
    exact this
  have hnonneg : 0 ≤ ∑ i ∈ range k, (((puncture D V u i).card : ℤ) - (r : ℤ) * i) *
      (2 * (r : ℤ) - (rampV2 q r k b loss N [d] (i + 1) - rampV2 q r k b loss N [d] i)) := by
    apply sum_nonneg
    intro i hi
    have hik : i < k := mem_range.mp hi
    by_cases hi0 : i = 0
    · subst hi0; simp [puncture]
    · have hXnn : (0 : ℤ) ≤ ((puncture D V u i).card : ℤ) - (r : ℤ) * i :=
        sub_nonneg.mpr (by exact_mod_cast low u hu i (by omega))
      have hdiff_le : rampV2 q r k b loss N [d] (i + 1) - rampV2 q r k b loss N [d] i ≤ 2 * (r : ℤ) := by
        unfold rampV2 deltaMax ellB
        rw [ite_eq_right (by omega : i + 1 ≠ 0), ite_eq_right hi0]
        dsimp only
        simp only [List.foldl_nil]
        have hmono : (dpMonotone q r d (q - b) (k - (i + 1)) : ℤ) - (billV2 q r loss N d : ℤ) ≤
            (dpMonotone q r d (q - b) (k - i) : ℤ) - (billV2 q r loss N d : ℤ) := by
          have := dpMonotone_mono q r d (q - b) (by omega : k - (i + 1) ≤ k - i)
          omega
        by_cases hbt1 : b ≤ k - i
        · have ⟨hk3, hbeq, hNge⟩ : 3 ≤ k ∧ b = k - 1 ∧ r ≤ N := by
            rcases hb_case with rfl | h; · omega
            · exact h
          have hi1 : i = 1 := by omega
          subst hi1
          have hlt0 : ¬ b ≤ k - (1 + 1) := by omega
          rw [ite_eq_right hlt0, ite_eq_left hbt1]
          have hkeq : k - 1 = b := by omega
          rw [hkeq] at hmono ⊢
          have hstep : (r : ℤ) * ((k - (1 + 1) : ℕ) : ℤ) - ((N : ℤ) - r) =
              (r : ℤ) * (b : ℤ) - (r : ℤ) - ((N : ℤ) - r) := by
            have : ((k - (1 + 1) : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
            rw [this]; ring
          have hl0 : 0 ≤ (r : ℤ) * (b : ℤ) - (r : ℤ) - ((N : ℤ) - r) := by
            have hb2 : (2 : ℤ) ≤ (b : ℤ) := by omega
            have hn_lt : (N : ℤ) - r < r := by omega
            nlinarith
          rw [hstep]
          exact step_diff_c1_le_two_r (r : ℤ)
            ((dpMonotone q r d (q - b) (k - (1 + 1)) : ℤ) - (billV2 q r loss N d : ℤ))
            ((dpMonotone q r d (q - b) b : ℤ) - (billV2 q r loss N d : ℤ))
            ((r : ℤ) * b) ((N : ℤ) - r) hmono (by omega) (Nat.cast_nonneg _) hl0
        · have hlt0 : ¬ b ≤ k - (i + 1) := by omega
          rw [ite_eq_right hlt0, ite_eq_right hbt1]
          have hstep_l : (r : ℤ) * ((k - i : ℕ) : ℤ) - ((N : ℤ) - r) =
              ((r : ℤ) * ((k - (i + 1) : ℕ) : ℤ) - ((N : ℤ) - r)) + (r : ℤ) := by
            have : ((k - i : ℕ) : ℤ) = ((k - (i + 1) : ℕ) : ℤ) + 1 := by omega
            rw [this]; ring
          have hl1 : 0 ≤ ((r : ℤ) * ((k - (i + 1) : ℕ) : ℤ) - ((N : ℤ) - r)) + (r : ℤ) := by
            have hn_lt : (N : ℤ) - r < r := by omega
            have hnn : (0 : ℤ) ≤ (r : ℤ) * ((k - (i + 1) : ℕ) : ℤ) :=
              mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            linarith
          rw [hstep_l]
          exact step_diff_le_two_r (r : ℤ)
            ((dpMonotone q r d (q - b) (k - (i + 1)) : ℤ) - (billV2 q r loss N d : ℤ))
            ((dpMonotone q r d (q - b) (k - i) : ℤ) - (billV2 q r loss N d : ℤ))
            ((r : ℤ) * ((k - (i + 1) : ℕ) : ℤ) - ((N : ℤ) - r))
            hmono hl1 (Nat.cast_nonneg _)
      exact mul_nonneg hXnn (by linarith)
  have hmul_sum : (r : ℤ) * ((∑ i ∈ range k, (dpMonotone q r d (q - b) (k - 1 - i) -
      (billMax + r * (k - 1 - i))) : ℕ) : ℤ) ≤
      (r : ℤ) * (∑ i ∈ range k, rampV2 q r k b loss N [d] (i + 1)) :=
    mul_le_mul_of_nonneg_left hsum_ge (Nat.cast_nonneg _)
  have hmul_x : (x : ℤ) * ((dpMonotone q r d (q - b) 0 - billMax : ℕ) : ℤ) ≤
      (x : ℤ) * rampV2 q r k b loss N [d] k :=
    mul_le_mul_of_nonneg_left hfk_ge (Nat.cast_nonneg _)
  have hxn : (x : ℤ) ^ 2 - x + 2 * ((N : ℤ) - r) * x = (x : ℤ) * (2 * (e : ℤ) - 1 - x) := by
    have : (N : ℤ) - r = (e : ℤ) - x := by omega
    rw [this]; ring
  have hrk : (r : ℤ) * k * ((r : ℤ) - 1) + 2 * r * k * e = (r : ℤ) * k * ((r : ℤ) - 1 + 2 * e) := by ring
  linarith

private theorem quad_four_le {x e eHi L : ℕ} (he : e ≤ eHi) :
    4 * ((x : ℤ) * (2 * (e : ℤ) - 1 - x) - (x : ℤ) * (L : ℤ)) ≤
      ((2 * eHi - (1 + L) : ℕ) : ℤ) * ((2 * eHi - (1 + L) : ℕ) : ℤ) := by
  set M : ℤ := ((2 * eHi - (1 + L) : ℕ) : ℤ)
  have hM_ge : 2 * (e : ℤ) - 1 - L ≤ M := by dsimp only [M]; omega
  have hsq : (0 : ℤ) ≤ (2 * (x : ℤ) - M) * (2 * (x : ℤ) - M) := mul_self_nonneg _
  have hprod : (0 : ℤ) ≤ 4 * (x : ℤ) * (M - (2 * (e : ℤ) - 1 - L)) :=
    mul_nonneg (by omega) (by linarith)
  nlinarith

private theorem quad_lo_le {x e eHi L : ℕ} (hx : e + 1 ≤ x) (he : e ≤ eHi) :
    (x : ℤ) * (2 * (e : ℤ) - 1 - x) - (x : ℤ) * (L : ℤ) ≤
      ((if 2 ≤ eHi then (eHi + 1) * (eHi - (2 + L)) else 0 : ℕ) : ℤ) := by
  let d : ℕ := x - (e + 1)
  have hx_eq : (x : ℤ) = (e : ℤ) + 1 + d := by dsimp only [d]; omega
  have hd_nn : (0 : ℤ) ≤ d := Nat.cast_nonneg _
  have hL_nn : (0 : ℤ) ≤ L := Nat.cast_nonneg _
  have hstep : (x : ℤ) * (2 * (e : ℤ) - 1 - x) - (x : ℤ) * (L : ℤ) ≤
      ((e : ℤ) + 1) * ((e : ℤ) - 2 - L) := by
    rw [hx_eq]
    have hdrop : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + L + 3) := mul_nonneg hd_nn (by linarith)
    nlinarith
  split_ifs with h2
  · have hbound : ((e : ℤ) + 1) * ((e : ℤ) - 2 - L) ≤ ((eHi : ℤ) + 1) * ((eHi - (2 + L) : ℕ) : ℤ) := by
      have h1 : (e : ℤ) - 2 - L ≤ ((eHi - (2 + L) : ℕ) : ℤ) := by omega
      have h2' : ((e : ℤ) + 1) * ((e : ℤ) - 2 - L) ≤ ((e : ℤ) + 1) * ((eHi - (2 + L) : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_left h1 (by omega)
      have h3 : ((e : ℤ) + 1) * ((eHi - (2 + L) : ℕ) : ℤ) ≤ ((eHi : ℤ) + 1) * ((eHi - (2 + L) : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg _)
      exact h2'.trans h3
    push_cast; linarith
  · have he1 : (e : ℤ) ≤ 1 := by omega
    have hneg : ((e : ℤ) + 1) * ((e : ℤ) - 2 - L) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    push_cast; linarith

private theorem checkFastEBk_sound {D : CH.Digraph} {V : Finset ℕ} {q r u k e x N loss d eLo eHi : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (half : 2 * k ≤ q) (kq : k + 2 ≤ q) (hk1 : 1 ≤ k)
    (width : (bfs D V u (k + 1)).card = N) (np : 0 < N) (nq : N ≤ 2 * q)
    (er : e < r) (eloss : e ≤ loss) (safe : 1 ≤ loss ∨ N ≤ q)
    (hd2 : 2 ≤ d) (hdr : d ≤ r) (hwin : 2 * d - 5 ≤ q)
    (heLo : eLo ≤ e) (heHi : e ≤ eHi)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u k).card = r * k + x)
    (term : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (hok : checkFastEBk r k d eLo eHi (dpArrN q r d (q - k) k) = true) :
    r ≤ (bfs D V u (k + 2)).card + loss := by
  by_contra! short
  have hrel := LeanCH.BR.ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k)
  change (puncture D V u (k + 1)).card = (puncture D V u k).card + (bfs D V u (k + 1)).card at hrel
  rw [prev, term, width, Nat.mul_succ] at hrel
  have hbill_mono : natMax (d * d - e * e) (d + r) ≤ natMax (d * d - eLo * eLo) (d + r) := by
    simp only [natMax_eq_max]
    have : eLo * eLo ≤ e * e := Nat.mul_le_mul heLo heLo
    omega
  have hbill := (bill_sub_n_le rq hd2 hdr er eloss np (by omega)).trans (Nat.cast_le.mpr hbill_mono)
  have hcore := fastESumN_sound_core free hu deg rq half kq hk1 (Or.inl rfl) width np nq er safe
    hd2 hdr hwin hbill low prev term short
  unfold checkFastEBk at hok
  dsimp only at hok
  have hlt := Nat.blt_eq.mp hok
  have hltZ : (4 : ℤ) * r * (k * ((r : ℤ) - 1 + 2 * eHi)) +
      ((2 * eHi - (1 + (fastESumN r (natMax (d * d - eLo * eLo) (d + r)) k (dpArrN q r d (q - k) k)).2) : ℕ) : ℤ) *
      ((2 * eHi - (1 + (fastESumN r (natMax (d * d - eLo * eLo) (d + r)) k (dpArrN q r d (q - k) k)).2) : ℕ) : ℤ) <
      4 * r * ((fastESumN r (natMax (d * d - eLo * eLo) (d + r)) k (dpArrN q r d (q - k) k)).1 : ℤ) := by
    have h1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    have hlt' : ((4 * r * (k * (r - 1 + 2 * eHi)) +
        (2 * eHi - (1 + (fastESumN r (natMax (d * d - eLo * eLo) (d + r)) k (dpArrN q r d (q - k) k)).2)) *
        (2 * eHi - (1 + (fastESumN r (natMax (d * d - eLo * eLo) (d + r)) k (dpArrN q r d (q - k) k)).2)) : ℕ) : ℤ) <
        ((4 * r * (fastESumN r (natMax (d * d - eLo * eLo) (d + r)) k (dpArrN q r d (q - k) k)).1 : ℕ) : ℤ) := by
      exact_mod_cast hlt
    push_cast at hlt'
    rw [h1] at hlt'
    exact hlt'
  have hq4 := quad_four_le (x := x) (L := (fastESumN r (natMax (d * d - eLo * eLo) (d + r)) k (dpArrN q r d (q - k) k)).2) heHi
  have hmono_e : (r : ℤ) * k * ((r : ℤ) - 1 + 2 * e) ≤ (r : ℤ) * k * ((r : ℤ) - 1 + 2 * eHi) :=
    mul_le_mul_of_nonneg_left (by omega) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  generalize fastESumN r (natMax (d * d - eLo * eLo) (d + r)) k (dpArrN q r d (q - k) k) = res at hcore hltZ hq4
  linarith only [hcore, hltZ, hq4, hmono_e]

private theorem checkFastEDrop_sound {D : CH.Digraph} {V : Finset ℕ} {q r u k A x N d : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (half : 2 * k ≤ q) (kq : k + 2 ≤ q) (hk1 : 1 ≤ k)
    (width : (bfs D V u (k + 1)).card = N) (np : 0 < N) (nq : N ≤ 2 * q)
    (Ar : A < r) (A1 : 1 ≤ A) (safe : 1 ≤ A - 1 ∨ N ≤ q)
    (hd2 : 2 ≤ d) (hdr : d ≤ r) (hwin : 2 * d - 5 ≤ q)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u k).card = r * k + x)
    (term : (puncture D V u (k + 1)).card = r * (k + 1) + A)
    (hok : checkFastEDrop r k d A (dpArrN q r d (q - k) k) = true) :
    r ≤ (bfs D V u (k + 2)).card + (A - 1) := by
  by_contra! short
  have hrel := LeanCH.BR.ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k)
  change (puncture D V u (k + 1)).card = (puncture D V u k).card + (bfs D V u (k + 1)).card at hrel
  rw [prev, term, width, Nat.mul_succ] at hrel
  have hbill := bill_sub_n_le_drop rq hd2 hdr Ar A1 np (by omega)
  have hcore := fastESumN_sound_core free hu deg rq half kq hk1 (Or.inl rfl) width np nq Ar safe
    hd2 hdr hwin hbill low prev term short
  unfold checkFastEDrop at hok
  dsimp only at hok
  have hlt := Nat.blt_eq.mp hok
  have hltZ : (4 : ℤ) * r * (k * ((r : ℤ) - 1 + 2 * A)) +
      ((2 * A - (1 + (fastESumN r (natMax (d * d + d + A - A * A) (d + r)) k (dpArrN q r d (q - k) k)).2) : ℕ) : ℤ) *
      ((2 * A - (1 + (fastESumN r (natMax (d * d + d + A - A * A) (d + r)) k (dpArrN q r d (q - k) k)).2) : ℕ) : ℤ) <
      4 * r * ((fastESumN r (natMax (d * d + d + A - A * A) (d + r)) k (dpArrN q r d (q - k) k)).1 : ℤ) := by
    have h1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    have hlt' : ((4 * r * (k * (r - 1 + 2 * A)) +
        (2 * A - (1 + (fastESumN r (natMax (d * d + d + A - A * A) (d + r)) k (dpArrN q r d (q - k) k)).2)) *
        (2 * A - (1 + (fastESumN r (natMax (d * d + d + A - A * A) (d + r)) k (dpArrN q r d (q - k) k)).2)) : ℕ) : ℤ) <
        ((4 * r * (fastESumN r (natMax (d * d + d + A - A * A) (d + r)) k (dpArrN q r d (q - k) k)).1 : ℕ) : ℤ) := by
      exact_mod_cast hlt
    push_cast at hlt'
    rw [h1] at hlt'
    exact hlt'
  have hq4 := quad_four_le (x := x) (L := (fastESumN r (natMax (d * d + d + A - A * A) (d + r)) k (dpArrN q r d (q - k) k)).2) (le_refl A)
  generalize fastESumN r (natMax (d * d + d + A - A * A) (d + r)) k (dpArrN q r d (q - k) k) = res at hcore hltZ hq4
  linarith only [hcore, hltZ, hq4]

private theorem checkFastESplit_sound {D : CH.Digraph} {V : Finset ℕ} {q r u k e x N loss d eLo eHi : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (half : 2 * k ≤ q) (kq : k + 2 ≤ q)
    (width : (bfs D V u (k + 1)).card = N) (np : 0 < N) (nq : N ≤ 2 * q)
    (er : e < r) (eloss : e ≤ loss) (safe : 1 ≤ loss ∨ N ≤ q)
    (hd2 : 2 ≤ d) (hdr : d ≤ r) (hwin : 2 * d - 5 ≤ q)
    (heLo : eLo ≤ e) (heHi : e ≤ eHi)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u k).card = r * k + x)
    (term : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (hok : checkFastESplit r k d eLo eHi (dpArrN q r d (q - k) k) (dpArrN q r d (q - (k - 1)) k) = true) :
    r ≤ (bfs D V u (k + 2)).card + loss := by
  by_contra! short
  unfold checkFastESplit at hok
  dsimp only at hok
  by_cases hk3 : k < 3
  · rw [ite_eq_left hk3] at hok; simp at hok
  rw [ite_eq_right hk3] at hok
  have hk3' : 3 ≤ k := by omega
  set billLo := natMax ((d - 1) * (d - eLo) + 1) (d + r - 1)
  set resA := fastESumN r billLo k (dpArrN q r d (q - k) k)
  set xTermA := if 2 ≤ eHi then (eHi + 1) * (eHi - (2 + resA.2)) else 0
  by_cases hAok : (r * (k * (r - 1 + 2 * eHi)) + xTermA).blt (r * resA.1) = true
  swap
  · rw [Bool.eq_false_iff.mpr hAok] at hok; simp at hok
  rw [hAok] at hok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  have hAlt := Nat.blt_eq.mp hAok
  have hBlt := Nat.blt_eq.mp hok
  have hrel := LeanCH.BR.ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k)
  change (puncture D V u (k + 1)).card = (puncture D V u k).card + (bfs D V u (k + 1)).card at hrel
  rw [prev, term, width, Nat.mul_succ] at hrel
  have hmono_e : (r : ℤ) * k * ((r : ℤ) - 1 + 2 * e) ≤ (r : ℤ) * k * ((r : ℤ) - 1 + 2 * eHi) :=
    mul_le_mul_of_nonneg_left (by omega) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  by_cases hNlt : N < r
  · have hbill_mono : natMax ((d - 1) * (d - e) + 1) (d + r - 1) ≤ billLo := by
      dsimp only [billLo]; simp only [natMax_eq_max]
      have : (d - 1) * (d - e) ≤ (d - 1) * (d - eLo) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hbill := (bill_sub_n_le_lo rq hd2 hdr er eloss np hNlt).trans (Nat.cast_le.mpr hbill_mono)
    have hcore := fastESumN_sound_core free hu deg rq half kq (by omega) (Or.inl rfl) width np nq er safe
      hd2 hdr hwin hbill low prev term short
    change (r : ℤ) * (resA.1 : ℤ) + (x : ℤ) * (resA.2 : ℤ) ≤ _ at hcore
    have hqlo := quad_lo_le (x := x) (L := resA.2) (by omega) heHi
    have hAltZ : (r : ℤ) * (k * ((r : ℤ) - 1 + 2 * eHi)) + (xTermA : ℤ) < (r : ℤ) * (resA.1 : ℤ) := by
      have h1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
      have h' : ((r * (k * (r - 1 + 2 * eHi)) + xTermA : ℕ) : ℤ) < ((r * resA.1 : ℕ) : ℤ) := by
        exact_mod_cast hAlt
      push_cast at h'; rw [h1] at h'; exact h'
    dsimp only [xTermA] at hAltZ
    linarith only [hcore, hqlo, hAltZ, hmono_e]
  · have hNge : r ≤ N := by omega
    set billHi := natMax (d * d - eLo * eLo) (d + eHi)
    set resB := fastESumN r billHi k (dpArrN q r d (q - (k - 1)) k)
    have hbill_mono : natMax (d * d - e * e) (d + e) ≤ billHi := by
      dsimp only [billHi]; simp only [natMax_eq_max]
      have : eLo * eLo ≤ e * e := Nat.mul_le_mul heLo heLo
      omega
    have hbill := (bill_sub_n_le_hi rq hd2 hdr er eloss hNge (by omega)).trans (Nat.cast_le.mpr hbill_mono)
    have hcore := fastESumN_sound_core free hu deg rq half kq (by omega) (Or.inr ⟨hk3', rfl, hNge⟩)
      width np nq er safe hd2 hdr hwin hbill low prev term short
    change (r : ℤ) * (resB.1 : ℤ) + (x : ℤ) * (resB.2 : ℤ) ≤ _ at hcore
    have hq4 := quad_four_le (x := x) (L := resB.2) heHi
    have hBltZ : (4 : ℤ) * r * (k * ((r : ℤ) - 1 + 2 * eHi)) +
        ((2 * eHi - (1 + resB.2) : ℕ) : ℤ) * ((2 * eHi - (1 + resB.2) : ℕ) : ℤ) <
        4 * r * (resB.1 : ℤ) := by
      have h1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
      have h' : ((4 * r * (k * (r - 1 + 2 * eHi)) + (2 * eHi - (1 + resB.2)) * (2 * eHi - (1 + resB.2)) : ℕ) : ℤ) <
          ((4 * r * resB.1 : ℕ) : ℤ) := by exact_mod_cast hBlt
      push_cast at h'; rw [h1] at h'; exact h'
    linarith only [hcore, hq4, hBltZ, hmono_e]

private theorem collectHardEs2_sound {D : CH.Digraph} {V : Finset ℕ} {q r u k e x N loss d1 d2 : ℕ}
    {a10 a20 : List ℕ} {ok1 ok2 : Bool}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (half : 2 * k ≤ q) (kq : k + 2 ≤ q) (hk1 : 1 ≤ k)
    (width : (bfs D V u (k + 1)).card = N) (np : 0 < N) (nq : N ≤ 2 * q)
    (er : e < r) (eloss : e ≤ loss) (safe : 1 ≤ loss ∨ N ≤ q)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u k).card = r * k + x)
    (term : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (h1_ok : ok1 = true → 2 ≤ d1 ∧ d1 ≤ r ∧ 2 * d1 - 5 ≤ q ∧ a10 = dpArrN q r d1 (q - k) k)
    (h2_ok : ok2 = true → 2 ≤ d2 ∧ d2 ≤ r ∧ 2 * d2 - 5 ≤ q ∧ a20 = dpArrN q r d2 (q - k) k) :
    ∀ (fuel eLo eHi : ℕ), eLo ≤ e → e ≤ eHi →
      e ∈ collectHardEs2 r k d1 d2 a10 a20 ok1 ok2 fuel eLo eHi ∨
        r ≤ (bfs D V u (k + 2)).card + loss := by
  have hcheck : ∀ eLo eHi, eLo ≤ e → e ≤ eHi →
      ((ok1 && checkFastEBk r k d1 eLo eHi a10) || (ok2 && checkFastEBk r k d2 eLo eHi a20)) = true →
      r ≤ (bfs D V u (k + 2)).card + loss := by
    intro eLo eHi hlo hhi hcond
    rcases Bool.or_eq_true_iff.mp hcond with h1 | h2
    · obtain ⟨h1t, hfast⟩ := Bool.and_eq_true_iff.mp h1
      obtain ⟨hd2, hdr, hwin, ha⟩ := h1_ok h1t
      rw [ha] at hfast
      exact checkFastEBk_sound free hu deg rq half kq hk1 width np nq er eloss safe hd2 hdr hwin hlo hhi low prev term hfast
    · obtain ⟨h2t, hfast⟩ := Bool.and_eq_true_iff.mp h2
      obtain ⟨hd2, hdr, hwin, ha⟩ := h2_ok h2t
      rw [ha] at hfast
      exact checkFastEBk_sound free hu deg rq half kq hk1 width np nq er eloss safe hd2 hdr hwin hlo hhi low prev term hfast
  intro fuel
  induction fuel with
  | zero =>
    intro eLo eHi hlo hhi
    unfold collectHardEs2
    rw [ite_eq_right (by omega : ¬ eHi < eLo)]
    by_cases hc : ((ok1 && checkFastEBk r k d1 eLo eHi a10) || (ok2 && checkFastEBk r k d2 eLo eHi a20)) = true
    · exact Or.inr (hcheck eLo eHi hlo hhi hc)
    rw [Bool.eq_false_iff.mpr hc]; simp only [Bool.false_eq_true, ↓reduceIte]
    left; exact List.mem_map.mpr ⟨e - eLo, List.mem_range.mpr (by omega), by omega⟩
  | succ fuel' ih =>
    intro eLo eHi hlo hhi
    unfold collectHardEs2
    rw [ite_eq_right (by omega : ¬ eHi < eLo)]
    by_cases hc : ((ok1 && checkFastEBk r k d1 eLo eHi a10) || (ok2 && checkFastEBk r k d2 eLo eHi a20)) = true
    · exact Or.inr (hcheck eLo eHi hlo hhi hc)
    rw [Bool.eq_false_iff.mpr hc]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases heq : eLo = eHi
    · rw [show (eLo == eHi) = true from beq_iff_eq.mpr heq]
      simp only [↓reduceIte, List.mem_singleton]
      left; omega
    · rw [show (eLo == eHi) = false from beq_false_of_ne heq]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append]
      by_cases hle : e ≤ (eLo + eHi) / 2
      · rcases ih eLo ((eLo + eHi) / 2) hlo hle with hm | hg
        · exact Or.inl (Or.inl hm)
        · exact Or.inr hg
      · rcases ih ((eLo + eHi) / 2 + 1) eHi (by omega) hhi with hm | hg
        · exact Or.inl (Or.inr hm)
        · exact Or.inr hg

private theorem mem_zip_map_dp {q r k : ℕ} {ds : List ℕ} {p1 p2 : ℕ × List ℕ}
    (h : (p1, p2) ∈ (ds.map fun d => (d, dpArrN q r d (q - k) k)).zip
                    (ds.map fun d => (d, dpArrN q r d (q - (k - 1)) k))) :
    p1.1 ∈ ds ∧ p1.2 = dpArrN q r p1.1 (q - k) k ∧ p2.2 = dpArrN q r p1.1 (q - (k - 1)) k := by
  induction ds with
  | nil => simp at h
  | cons d rest ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with heq | hrest
    · cases heq; exact ⟨by simp, rfl, rfl⟩
    · obtain ⟨hm, h1, h2⟩ := ih hrest
      exact ⟨by simp [hm], h1, h2⟩

private theorem collectHardEsPre_sound {D : CH.Digraph} {V : Finset ℕ} {q r u k e x N loss : ℕ}
    {ds : List ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (half : 2 * k ≤ q) (kq : k + 2 ≤ q) (hk1 : 1 ≤ k)
    (width : (bfs D V u (k + 1)).card = N) (np : 0 < N) (nq : N ≤ 2 * q)
    (er : e < r) (eloss : e ≤ loss) (safe : 1 ≤ loss ∨ N ≤ q)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ r ∧ 2 * d - 5 ≤ q)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u k).card = r * k + x)
    (term : (puncture D V u (k + 1)).card = r * (k + 1) + e) :
    let tbl0 := ds.map fun d => (d, dpArrN q r d (q - k) k)
    let tbl1 := ds.map fun d => (d, dpArrN q r d (q - (k - 1)) k)
    ∀ (fuel eLo eHi : ℕ), eLo ≤ e → e ≤ eHi →
      e ∈ collectHardEsPre r k tbl0 tbl1 fuel eLo eHi ∨ r ≤ (bfs D V u (k + 2)).card + loss := by
  intro tbl0 tbl1
  have hcheck : ∀ eLo eHi, eLo ≤ e → e ≤ eHi →
      ((tbl0.any fun p => checkFastEBk r k p.1 eLo eHi p.2) ||
       (decide (3 ≤ k) && (tbl0.zip tbl1).any fun pq => checkFastESplit r k pq.1.1 eLo eHi pq.1.2 pq.2.2)) = true →
      r ≤ (bfs D V u (k + 2)).card + loss := by
    intro eLo eHi hlo hhi hcond
    rcases Bool.or_eq_true_iff.mp hcond with hbk | hsp
    · obtain ⟨p, hp, hfast⟩ := List.any_eq_true.mp hbk
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
      obtain ⟨h1', h2', h3'⟩ := hds d hd
      exact checkFastEBk_sound free hu deg rq half kq hk1 width np nq er eloss safe h1' h2' h3' hlo hhi low prev term hfast
    · obtain ⟨_, hany⟩ := Bool.and_eq_true_iff.mp hsp
      obtain ⟨⟨p1, p2⟩, hp, hfast⟩ := List.any_eq_true.mp hany
      obtain ⟨hd, hp1, hp2⟩ := mem_zip_map_dp hp
      obtain ⟨h1', h2', h3'⟩ := hds p1.1 hd
      rw [hp1, hp2] at hfast
      exact checkFastESplit_sound free hu deg rq half kq width np nq er eloss safe h1' h2' h3' hlo hhi low prev term hfast
  intro fuel
  induction fuel with
  | zero =>
    intro eLo eHi hlo hhi
    unfold collectHardEsPre
    rw [ite_eq_right (by omega : ¬ eHi < eLo)]
    by_cases hc : ((tbl0.any fun p => checkFastEBk r k p.1 eLo eHi p.2) ||
       (decide (3 ≤ k) && (tbl0.zip tbl1).any fun pq => checkFastESplit r k pq.1.1 eLo eHi pq.1.2 pq.2.2)) = true
    · exact Or.inr (hcheck eLo eHi hlo hhi hc)
    rw [Bool.eq_false_iff.mpr hc]; simp only [Bool.false_eq_true, ↓reduceIte]
    left; exact List.mem_map.mpr ⟨e - eLo, List.mem_range.mpr (by omega), by omega⟩
  | succ fuel' ih =>
    intro eLo eHi hlo hhi
    unfold collectHardEsPre
    rw [ite_eq_right (by omega : ¬ eHi < eLo)]
    by_cases hc : ((tbl0.any fun p => checkFastEBk r k p.1 eLo eHi p.2) ||
       (decide (3 ≤ k) && (tbl0.zip tbl1).any fun pq => checkFastESplit r k pq.1.1 eLo eHi pq.1.2 pq.2.2)) = true
    · exact Or.inr (hcheck eLo eHi hlo hhi hc)
    rw [Bool.eq_false_iff.mpr hc]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases heq : eLo = eHi
    · rw [show (eLo == eHi) = true from beq_iff_eq.mpr heq]
      simp only [↓reduceIte, List.mem_singleton]
      left; omega
    · rw [show (eLo == eHi) = false from beq_false_of_ne heq]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append]
      by_cases hle : e ≤ (eLo + eHi) / 2
      · rcases ih eLo ((eLo + eHi) / 2) hlo hle with hm | hg
        · exact Or.inl (Or.inl hm)
        · exact Or.inr hg
      · rcases ih ((eLo + eHi) / 2 + 1) eHi (by omega) hhi with hm | hg
        · exact Or.inl (Or.inr hm)
        · exact Or.inr hg

/-! #### 3b. Pure-`Nat` shifted `checkRampFastN` & `checkPairLazyN` soundness -/

private theorem foldl_natMax_sub_eq (q r b loss N eb t : ℕ) :
    ∀ (ds : List ℕ) (init : ℤ) (initN : ℕ),
      (initN : ℤ) = max 0 (init - (eb : ℤ)) →
      ((ds.foldl (fun acc d => natMax acc (dpMonotone q r d (q - b) t - (billV2 q r loss N d + eb))) initN : ℕ) : ℤ) =
      max 0 (ds.foldl (fun acc d => max acc ((dpMonotone q r d (q - b) t : ℤ) - (billV2 q r loss N d : ℤ))) init - (eb : ℤ)) := by
  intro ds
  induction ds with
  | nil => intro init initN h; exact h
  | cons d rest ih =>
    intro init initN h
    simp only [List.foldl_cons]
    apply ih
    rw [natMax_eq_max, Nat.cast_max, h]
    have hsub : ((dpMonotone q r d (q - b) t - (billV2 q r loss N d + eb) : ℕ) : ℤ) =
        max 0 (((dpMonotone q r d (q - b) t : ℤ) - (billV2 q r loss N d : ℤ)) - (eb : ℤ)) := by
      by_cases hle : billV2 q r loss N d + eb ≤ dpMonotone q r d (q - b) t
      · rw [Nat.cast_sub hle]; push_cast; rw [max_eq_right (by omega)]; ring
      · have hz : dpMonotone q r d (q - b) t - (billV2 q r loss N d + eb) = 0 := by omega
        rw [hz, Nat.cast_zero, max_eq_left (by omega)]
    rw [hsub]
    omega

private theorem mval_eq_max_deltaMax (q r b loss N eb step : ℕ) (ds' : List ℕ) :
    (((ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) (step + 1)))).foldl
      (fun acc pr => natMax acc (pr.2.headD 0 - (pr.1 + eb))) 0 : ℕ) : ℤ) =
    max 0 (deltaMax q r b loss N ds' step - (eb : ℤ)) := by
  have h1 : ∀ (l : List ℕ) (initN : ℕ),
      ((l.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) (step + 1)))).foldl
        (fun acc pr => natMax acc (pr.2.headD 0 - (pr.1 + eb))) initN) =
      l.foldl (fun acc d => natMax acc (dpMonotone q r d (q - b) step - (billV2 q r loss N d + eb))) initN := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons d rest ih =>
      intro initN
      simp only [List.map_cons, List.foldl_cons]
      have hhd : (dpArrN q r d (q - b) (step + 1)).headD 0 = dpMonotone q r d (q - b) step := by
        simpa using (dpArrN_spec q r d (q - b) (step + 1)).2.2 (by omega)
      rw [billN_eq, hhd]; exact ih _
  rw [h1]
  cases ds' with
  | nil => simp [deltaMax]
  | cons d0 rest =>
    simp only [List.foldl_cons, deltaMax]
    apply foldl_natMax_sub_eq
    rw [natMax_eq_max, Nat.zero_max]
    by_cases hle : billV2 q r loss N d0 + eb ≤ dpMonotone q r d0 (q - b) step
    · rw [Nat.cast_sub hle]; push_cast; rw [max_eq_right (by omega)]; ring
    · have hz : dpMonotone q r d0 (q - b) step - (billV2 q r loss N d0 + eb) = 0 := by omega
      rw [hz, Nat.cast_zero, max_eq_left (by omega)]

private theorem fvShift_eq_rampV2' (q r k b loss N step : ℕ) (ds' : List ℕ)
    (hstep_lt : step < k) (hkb : k ≤ b + 2) (hnp : 0 < N) (hN2r : N ≤ 2 * r) :
    ((if b ≤ step then
        ((ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) (step + 1)))).foldl
          (fun acc pr => natMax acc (pr.2.headD 0 - (pr.1 + r * b))) 0) +
          (2 * (r * b + N + r) - 2 * (r * step))
      else if N ≤ r * step + r then
        ((ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) (step + 1)))).foldl
          (fun acc pr => natMax acc (pr.2.headD 0 - (pr.1 + (r * step + r - N)))) 0) + 4 * r
      else
        ((ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) (step + 1)))).foldl
          (fun acc pr => natMax acc (pr.2.headD 0 - pr.1)) 0) + 2 * (N - r) + 4 * r : ℕ) : ℤ) =
    rampV2 q r k b loss N ds' (k - (step + 1) + 1) + 4 * (r : ℤ) := by
  unfold rampV2 ellB
  rw [ite_eq_right (by omega : k - (step + 1) + 1 ≠ 0)]
  dsimp only
  have ht_eq : k - (k - (step + 1) + 1) = step := by omega
  rw [ht_eq]
  by_cases hbt : b ≤ step
  · rw [ite_eq_left hbt, ite_eq_left hbt]
    have hm := mval_eq_max_deltaMax q r b loss N (r * b) step ds'
    have hle_sub : 2 * (r * step) ≤ 2 * (r * b + N + r) := by
      have : step ≤ b + 1 := by omega
      have hmul : r * step ≤ r * (b + 1) := Nat.mul_le_mul_left r this
      have : r * (b + 1) = r * b + r := by ring
      omega
    push_cast
    rw [hm, Nat.cast_sub hle_sub]
    push_cast; ring
  · rw [ite_eq_right hbt, ite_eq_right hbt]
    by_cases hNle : N ≤ r * step + r
    · rw [ite_eq_left hNle]
      have hm := mval_eq_max_deltaMax q r b loss N (r * step + r - N) step ds'
      have hpos : 0 ≤ (r : ℤ) * step - ((N : ℤ) - r) := by omega
      have heb_eq : ((r * step + r - N : ℕ) : ℤ) = (r : ℤ) * step - ((N : ℤ) - r) := by
        rw [Nat.cast_sub hNle]; push_cast; ring
      rw [max_eq_right hpos]
      push_cast; rw [hm, heb_eq]; ring
    · rw [ite_eq_right hNle]
      have hstep0 : step = 0 := by
        by_contra hne
        have : 1 ≤ step := by omega
        have : r * 1 ≤ r * step := Nat.mul_le_mul_left r this
        omega
      subst hstep0
      have hm := mval_eq_max_deltaMax q r b loss N 0 0 ds'
      have hneg : (r : ℤ) * (0 : ℕ) - ((N : ℤ) - r) ≤ 0 := by omega
      rw [max_eq_left hneg]
      push_cast
      have hm0 : (((ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) (0 + 1)))).foldl
          (fun acc pr => natMax acc (pr.2.headD 0 - pr.1)) 0 : ℕ) : ℤ) =
          max 0 (deltaMax q r b loss N ds' 0 - 0) := by
        simpa only [add_zero, Nat.cast_zero] using hm
      rw [hm0, Nat.cast_sub (by omega : r ≤ N)]
      simp only [mul_zero, zero_sub]
      ring

private theorem checkRampFastN_go_eq (q r k b e N loss : ℕ) (ds' : List ℕ)
    (hbr : 1 ≤ b ∧ b ≤ k ∧ k ≤ b + 2) (hnp : 0 < N) (hNle : N ≤ r + e) (her : e < r) :
    let f := rampV2 q r k b loss N ds'
    let x : ℕ := r + e - N
    ∀ (step : ℕ), step ≤ k →
      ∀ (prevF sumF : ℕ) (ok : Bool),
        (step < k → (prevF : ℤ) = f (k - step) + 4 * r) →
        checkRampFastN.go r k b e N x (step - 1) step
          (ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) step))) prevF sumF ok =
        ((ok && (List.range step).all (fun j =>
            let i := k - step + j
            decide (i = 0) || decide (f (i + 1) - f i ≤ 2 * (r : ℤ)))) &&
          decide ((r : ℤ) * k * (5 * (r : ℤ) - 1 + 2 * e) + (x : ℤ) * (2 * e + 4 * r) <
            (r : ℤ) * ((sumF : ℤ) + ∑ j ∈ range step, (f (k - step + j + 1) + 4 * r)) +
            (x : ℤ) * (if step = 0 then (prevF : ℤ) else f k + 4 * r) + (x : ℤ) * ((x : ℤ) + 1))) := by
  intro f x step
  induction step with
  | zero =>
    intro _ prevF sumF ok _
    simp only [checkRampFastN.go, List.range_zero, List.all_nil, Bool.and_true, sum_range_zero,
      add_zero, ↓reduceIte]
    congr 1
    apply decide_eq_decide.mpr
    have h5r : ((5 * r - 1 : ℕ) : ℤ) = 5 * (r : ℤ) - 1 := by omega
    constructor
    · intro h
      have h' : ((r * k * (5 * r - 1 + 2 * e) + x * (2 * e + 4 * r) : ℕ) : ℤ) <
          ((r * sumF + x * prevF + x * (x + 1) : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at h'; rw [h5r] at h'; exact h'
    · intro h
      have h' : ((r * k * (5 * r - 1 + 2 * e) + x * (2 * e + 4 * r) : ℕ) : ℤ) <
          ((r * sumF + x * prevF + x * (x + 1) : ℕ) : ℤ) := by
        push_cast; rw [h5r]; exact h
      exact_mod_cast h'
  | succ step ih =>
    intro hsk prevF sumF ok hprev
    unfold checkRampFastN.go
    dsimp only
    simp only [forceNat_eq]
    have htail : (ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) (step + 1)))).map
        (fun pr => (pr.1, pr.2.tail)) =
        ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) step)) := by
      rw [List.map_map]; apply List.map_congr_left; intro d _; simp [Function.comp, dpArrN_tail]
    set fv : ℕ :=
      if b ≤ step then
        ((ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) (step + 1)))).foldl
          (fun acc pr => natMax acc (pr.2.headD 0 - (pr.1 + r * b))) 0) +
          (2 * (r * b + N + r) - 2 * (r * step))
      else if N ≤ r * step + r then
        ((ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) (step + 1)))).foldl
          (fun acc pr => natMax acc (pr.2.headD 0 - (pr.1 + (r * step + r - N)))) 0) + 4 * r
      else
        ((ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) (step + 1)))).foldl
          (fun acc pr => natMax acc (pr.2.headD 0 - pr.1)) 0) + 2 * (N - r) + 4 * r
    have hfvZ : (fv : ℤ) = f (k - (step + 1) + 1) + 4 * r :=
      fvShift_eq_rampV2' q r k b loss N step ds' (by omega) hbr.2.2 hnp (by omega)
    have hsub1 : step + 1 - 1 = step := by omega
    rw [hsub1, htail]
    have hnext := ih (by omega) fv (sumF + fv)
      (ok && (step == k - 1 || decide (fv ≤ prevF + 2 * r)))
      (fun _ => by rw [hfvZ]; congr 2; omega)
    rw [hnext]
    have hcur_check : (step == k - 1 || decide (fv ≤ prevF + 2 * r)) =
        (decide (k - (step + 1) = 0) || decide (f (k - (step + 1) + 1) - f (k - (step + 1)) ≤ 2 * (r : ℤ))) := by
      by_cases htop : step = k - 1
      · have h0 : k - (step + 1) = 0 := by omega
        rw [h0]; simp [htop]
      · have hne0 : k - (step + 1) ≠ 0 := by omega
        have hpv := hprev (by omega)
        simp only [beq_false_of_ne htop, decide_eq_false hne0, Bool.false_or]
        apply decide_eq_decide.mpr
        omega
    have hall_split :
        ((List.range (step + 1)).all fun j =>
          decide (k - (step + 1) + j = 0) || decide (f (k - (step + 1) + j + 1) - f (k - (step + 1) + j) ≤ 2 * (r : ℤ))) =
        ((decide (k - (step + 1) = 0) || decide (f (k - (step + 1) + 1) - f (k - (step + 1)) ≤ 2 * (r : ℤ))) &&
         ((List.range step).all fun j =>
          decide (k - step + j = 0) || decide (f (k - step + j + 1) - f (k - step + j) ≤ 2 * (r : ℤ)))) := by
      rw [List.range_succ_eq_map, List.all_cons, List.all_map]
      simp only [Nat.add_zero]
      congr 1
      apply congrArg (List.all (List.range step))
      funext j
      simp only [Function.comp]
      have hij : k - (step + 1) + (j + 1) = k - step + j := by omega
      rw [hij]
    have hsum_split :
        ((sumF + fv : ℕ) : ℤ) + ∑ j ∈ range step, (f (k - step + j + 1) + 4 * r) =
        (sumF : ℤ) + ∑ j ∈ range (step + 1), (f (k - (step + 1) + j + 1) + 4 * r) := by
      rw [Nat.cast_add, hfvZ, sum_range_succ']
      simp only [Nat.add_zero]
      have hcongr : ∑ j ∈ range step, (f (k - step + j + 1) + 4 * r) =
          ∑ j ∈ range step, (f (k - (step + 1) + (j + 1) + 1) + 4 * r) := by
        apply sum_congr rfl; intro j _; congr 2; omega
      rw [hcongr]; ring
    have hlast_eq : (if step = 0 then (fv : ℤ) else f k + 4 * r) = f k + 4 * r := by
      split_ifs with h0
      · subst h0; rw [hfvZ]; congr 2; omega
      · rfl
    rw [hcur_check, hall_split, hsum_split, hlast_eq]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Bool.and_assoc]

theorem checkRampFastN_sound {D : CH.Digraph} {V : Finset ℕ} {q r u k b e x N loss : ℕ}
    {ds : List ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (half : 2 * k ≤ q) (kq : k + 2 ≤ q)
    (width : (bfs D V u (k + 1)).card = N) (np : 0 < N) (nq : N ≤ 2 * q)
    (er : e < r) (safe : 1 ≤ loss ∨ N ≤ q)
    (hds_sub : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ r ∧ 2 * d - 5 ≤ q)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u k).card = r * k + x)
    (term : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (hok : checkRampFastN q r k b e N loss (ds.map (fun d => (d, dpArrN q r d (q - b) k))) = true) :
    r ≤ (bfs D V u (k + 2)).card + loss := by
  by_contra! short
  unfold checkRampFastN at hok
  dsimp only at hok
  have hfilt : (ds.map (fun d => (d, dpArrN q r d (q - b) k))).filter (fun p => decide (natMax 1 (N + p.1 - r) ≤ N)) =
      (ds.filter (fun d => decide (natMax 1 (N + d - r) ≤ N))).map (fun d => (d, dpArrN q r d (q - b) k)) := by
    rw [List.filter_map]; rfl
  rw [hfilt] at hok
  set ds' := ds.filter (fun d => decide (natMax 1 (N + d - r) ≤ N))
  by_cases hemp : ds'.isEmpty = true
  · have hemp' : (ds'.map (fun d => (d, dpArrN q r d (q - b) k))).isEmpty = true := by
      rw [List.isEmpty_iff] at hemp ⊢; simp [hemp]
    rw [hemp'] at hok; simp at hok
  have hemp'_f : (ds'.map (fun d => (d, dpArrN q r d (q - b) k))).isEmpty = false := by
    cases h : ds' with
    | nil => exfalso; exact hemp (by simp [h])
    | cons _ _ => rfl
  rw [hemp'_f] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hbr : 1 ≤ b ∧ b ≤ k ∧ k ≤ b + 2
  swap
  · rw [show decide (1 ≤ b ∧ b ≤ k ∧ k ≤ b + 2) = false from decide_eq_false hbr] at hok; simp at hok
  rw [show decide (1 ≤ b ∧ b ≤ k ∧ k ≤ b + 2) = true from decide_eq_true hbr] at hok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  have hrel := LeanCH.BR.ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k)
  change (puncture D V u (k + 1)).card = (puncture D V u k).card + (bfs D V u (k + 1)).card at hrel
  rw [prev, term, width, Nat.mul_succ] at hrel
  have hx_eq : r + e - N = x := by omega
  have hmap : (ds'.map (fun d => (d, dpArrN q r d (q - b) k))).map (fun p => (billN q r loss N p.1, p.2)) =
      ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) k)) := by
    rw [List.map_map]; rfl
  rw [hmap, checkRampFastN_go_eq q r k b e N loss ds' hbr np (by omega) er k le_rfl 0 0 true (by omega)] at hok
  simp only [Nat.sub_self, zero_add, Bool.true_and, show k ≠ 0 by omega, ↓reduceIte] at hok
  obtain ⟨hfees, hltB⟩ := Bool.and_eq_true_iff.mp hok
  have hlt := of_decide_eq_true hltB
  have hds'_ne : ds' ≠ [] := fun h => hemp (by simp [h])
  have hds'_ok : ∀ d ∈ ds', 2 ≤ d ∧ d ≤ r ∧ 2 * d - 5 ≤ q ∧ max 1 (N + d - r) ≤ N := by
    intro d hd
    rw [List.mem_filter] at hd
    obtain ⟨h1, h2, h3⟩ := hds_sub d hd.1
    have h4 := of_decide_eq_true hd.2
    rw [natMax_eq_max] at h4
    exact ⟨h1, h2, h3, h4⟩
  have hbud := graph_budget_v2 (b := b) (ds := ds') free hu deg rq half kq width np nq safe
    hbr.1 hbr.2.1 hds'_ne hds'_ok short low prev term
  have hnonneg : 0 ≤ ∑ i ∈ range k, (((puncture D V u i).card : ℤ) - (r : ℤ) * i) *
      (2 * (r : ℤ) - (rampV2 q r k b loss N ds' (i + 1) - rampV2 q r k b loss N ds' i)) := by
    apply sum_nonneg
    intro i hi
    have hik : i < k := mem_range.mp hi
    by_cases hi0 : i = 0
    · subst hi0; simp [puncture]
    · have hXnn : (0 : ℤ) ≤ ((puncture D V u i).card : ℤ) - (r : ℤ) * i :=
        sub_nonneg.mpr (by exact_mod_cast low u hu i (by omega))
      have hfe := List.all_eq_true.mp hfees i (List.mem_range.mpr hik)
      have hfe' : rampV2 q r k b loss N ds' (i + 1) - rampV2 q r k b loss N ds' i ≤ 2 * (r : ℤ) := by
        rcases Bool.or_eq_true_iff.mp hfe with h0 | h1
        · exact absurd (of_decide_eq_true h0) hi0
        · exact of_decide_eq_true h1
      exact mul_nonneg hXnn (by linarith)
  have hsum_shift : ∑ j ∈ range k, (rampV2 q r k b loss N ds' (j + 1) + 4 * (r : ℤ)) =
      (∑ j ∈ range k, rampV2 q r k b loss N ds' (j + 1)) + 4 * (r : ℤ) * k := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring
  rw [hsum_shift, hx_eq] at hlt
  simp only [Nat.cast_zero, zero_add] at hlt
  dsimp only at hbud
  have hxn : (x : ℤ) ^ 2 - x + 2 * ((N : ℤ) - r) * x = (x : ℤ) * (2 * (e : ℤ) - 1 - x) := by
    have : (N : ℤ) - r = (e : ℤ) - x := by omega
    rw [this]; ring
  nlinarith only [hbud, hnonneg, hlt, hxn]

theorem checkPairLazyN_sound {D : CH.Digraph} {V : Finset ℕ} {q r u k e x N loss : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (half : 2 * k ≤ q) (kq : k + 2 ≤ q)
    (width : (bfs D V u (k + 1)).card = N) (np : 0 < N) (nq : N ≤ 2 * q)
    (er : e < r) (safe : 1 ≤ loss ∨ N ≤ q)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u k).card = r * k + x)
    (term : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (hok : checkPairLazyN q r k e N loss = true) :
    r ≤ (bfs D V u (k + 2)).card + loss := by
  unfold checkPairLazyN at hok
  dsimp only at hok
  rcases Bool.or_eq_true_iff.mp hok with h1 | h2
  · obtain ⟨c, _, hc_ok⟩ := List.any_eq_true.mp h1
    obtain ⟨d, hd_mem, hd_ok⟩ := List.any_eq_true.mp hc_ok
    rw [List.mem_filter] at hd_mem
    have hfilt := of_decide_eq_true hd_mem.2
    simp only [Bool.and_eq_true, decide_eq_true_eq, natMin_eq_min] at hfilt
    exact checkRampFastN_sound (ds := [d]) free hu deg rq half kq width np nq er safe
      (fun d'' hd'' => by rw [List.mem_singleton] at hd''; subst hd''; omega)
      low prev term hd_ok
  · obtain ⟨c, _, hc_ok⟩ := List.any_eq_true.mp h2
    exact checkRampFastN_sound (ds := candDsFull q r) free hu deg rq half kq width np nq er safe
      (fun _ hd => candDsFull_ok hd) low prev term hc_ok

private theorem checkTableLazy_sound {D : CH.Digraph} {V : Finset ℕ} {q r u k b e x N loss : ℕ}
    {ds : List ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (half : 2 * k ≤ q) (kq : k + 2 ≤ q)
    (width : (bfs D V u (k + 1)).card = N) (np : 0 < N) (nq : N ≤ 2 * q)
    (er : e < r) (safe : 1 ≤ loss ∨ N ≤ q)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ r ∧ 2 * d - 5 ≤ q)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u k).card = r * k + x)
    (term : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (hok : checkTableLazy q r k b e N loss (ds.map fun d => (d, dpArrN q r d (q - b) k)) = true) :
    r ≤ (bfs D V u (k + 2)).card + loss := by
  unfold checkTableLazy at hok
  rcases Bool.or_eq_true_iff.mp hok with h1 | h2
  · obtain ⟨p, hp, hchk⟩ := List.any_eq_true.mp h1
    have hmem := List.mem_of_mem_take hp
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hmem
    exact checkRampFastN_sound (ds := [d]) free hu deg rq half kq width np nq er safe
      (fun d' hd' => by rw [List.mem_singleton.mp hd']; exact hds d hd) low prev term hchk
  · exact checkRampFastN_sound (ds := ds) free hu deg rq half kq width np nq er safe
      hds low prev term h2

private theorem checkDirectK_sound {D : CH.Digraph} {V : Finset ℕ} {q r u k e x N eMax allow : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (half : 2 * k ≤ q) (kq : k + 2 ≤ q)
    (width : (bfs D V u (k + 1)).card = N) (np : 0 < N) (nq : N ≤ 2 * q)
    (er : e < r) (heMax : e ≤ eMax) (hN_lo : (if k ≤ 1 then r + e else 1) ≤ N)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u k).card = r * k + x)
    (term : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (hok : checkDirectK q r k eMax allow = true) :
    r ≤ (bfs D V u (k + 2)).card + (e + allow) := by
  have safe : 1 ≤ e + allow ∨ N ≤ q := by
    have hrel := LeanCH.BR.ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k)
    change (puncture D V u (k + 1)).card = (puncture D V u k).card + (bfs D V u (k + 1)).card at hrel
    rw [prev, term, width, Nat.mul_succ] at hrel
    omega
  have hNr : N ≤ r + e := by
    have hrel := LeanCH.BR.ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k)
    change (puncture D V u (k + 1)).card = (puncture D V u k).card + (bfs D V u (k + 1)).card at hrel
    rw [prev, term, width, Nat.mul_succ] at hrel
    omega
  unfold checkDirectK at hok
  by_cases hk0 : k = 0
  · subst hk0
    simp only [beq_self_eq_true, ↓reduceIte] at hok
    have he_ok := List.all_eq_true.mp hok e (List.mem_range.mpr (by omega))
    have hNeq : N = r + e := by simp at hN_lo; omega
    subst hNeq
    exact checkRampFastN_sound (ds := candDsFull q r) free hu deg rq half kq width np nq er safe
      (fun _ hd => candDsFull_ok hd) low prev term he_ok
  rw [show (k == 0) = false from beq_false_of_ne hk0] at hok
  simp only [Bool.false_eq_true, ↓reduceIte, forceList_eq, forceTbl_eq] at hok
  have hk1 : 1 ≤ k := by omega
  set dc := (q + 2) / 4
  set dm := (q + 1) / 2
  set dmax := natMin r ((q + 5) / 2)
  set okc := decide (2 ≤ dc && dc ≤ dmax && 2 * dc - 5 ≤ q)
  set okm := decide (2 ≤ dm && dm ≤ dmax && 2 * dm - 5 ≤ q)
  have h1_ok : okc = true → 2 ≤ dc ∧ dc ≤ r ∧ 2 * dc - 5 ≤ q ∧
      (if okc then dpArrN q r dc (q - k) k else []) = dpArrN q r dc (q - k) k := by
    intro h
    have h' := h
    dsimp only [okc] at h'
    simp only [decide_eq_true_eq, Bool.and_eq_true, natMin_eq_min, dmax] at h'
    exact ⟨h'.1.1, by omega, h'.2, by simp [h]⟩
  have h2_ok : okm = true → 2 ≤ dm ∧ dm ≤ r ∧ 2 * dm - 5 ≤ q ∧
      (if okm then dpArrN q r dm (q - k) k else []) = dpArrN q r dm (q - k) k := by
    intro h
    have h' := h
    dsimp only [okm] at h'
    simp only [decide_eq_true_eq, Bool.and_eq_true, natMin_eq_min, dmax] at h'
    exact ⟨h'.1.1, by omega, h'.2, by simp [h]⟩
  rcases collectHardEs2_sound (loss := e + allow) free hu deg rq half kq hk1 width np nq er
      (by omega) safe low prev term h1_ok h2_ok 3 0 eMax (Nat.zero_le _) heMax with he2 | hgood
  swap; · exact hgood
  have hne2 : (collectHardEs2 r k dc dm (if okc then dpArrN q r dc (q - k) k else [])
      (if okm then dpArrN q r dm (q - k) k else []) okc okm 3 0 eMax).isEmpty = false := by
    cases h : collectHardEs2 r k dc dm (if okc then dpArrN q r dc (q - k) k else [])
        (if okm then dpArrN q r dm (q - k) k else []) okc okm 3 0 eMax with
    | nil => rw [h] at he2; simp at he2
    | cons _ _ => rfl
  rw [hne2] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
  rcases collectHardEsPre_sound (ds := candDsFast q r) (loss := e + allow) free hu deg rq half kq hk1
      width np nq er (by omega) safe (fun _ hd => candDsFast_ok hd) low prev term 3 0 eMax
      (Nat.zero_le _) heMax with he_hard | hgood
  swap; · exact hgood
  set hardEs := collectHardEsPre r k ((candDsFast q r).map fun d => (d, dpArrN q r d (q - k) k))
      ((candDsFast q r).map fun d => (d, dpArrN q r d (q - (k - 1)) k)) 3 0 eMax
  have hne_hard : hardEs.isEmpty = false := by
    cases h : hardEs with
    | nil => rw [h] at he_hard; simp at he_hard
    | cons _ _ => rfl
  rw [hne_hard] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
  set ds := candDsFull q r
  set full0 := ds.map fun d => (d, dpArrN q r d (q - k) k)
  set full1 := if 1 < k then ds.map fun d => (d, dpArrN q r d (q - (k - 1)) k) else []
  by_cases hkill1 : ((full0.any fun p => checkFastEBk r k p.1 e e p.2) ||
      (decide (3 ≤ k) && (full0.zip full1).any fun pq => checkFastESplit r k pq.1.1 e e pq.1.2 pq.2.2)) = true
  · rcases Bool.or_eq_true_iff.mp hkill1 with hbk | hsp
    · obtain ⟨p, hp, hfast⟩ := List.any_eq_true.mp hbk
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
      obtain ⟨h1', h2', h3'⟩ := candDsFull_ok hd
      exact checkFastEBk_sound free hu deg rq half kq hk1 width np nq er (by omega) safe h1' h2' h3' le_rfl le_rfl low prev term hfast
    · obtain ⟨hk3b, hany⟩ := Bool.and_eq_true_iff.mp hsp
      have hk3 : 3 ≤ k := of_decide_eq_true hk3b
      have hfull1_eq : full1 = ds.map fun d => (d, dpArrN q r d (q - (k - 1)) k) := by
        dsimp only [full1]; exact ite_eq_left (by omega)
      rw [hfull1_eq] at hany
      obtain ⟨⟨p1, p2⟩, hp, hfast⟩ := List.any_eq_true.mp hany
      obtain ⟨hd, hp1, hp2⟩ := mem_zip_map_dp hp
      obtain ⟨h1', h2', h3'⟩ := candDsFull_ok hd
      rw [hp1, hp2] at hfast
      exact checkFastESplit_sound free hu deg rq half kq width np nq er (by omega) safe h1' h2' h3' le_rfl le_rfl low prev term hfast
  have he_hard2 : e ∈ hardEs.filter fun e' =>
      !((full0.any fun p => checkFastEBk r k p.1 e' e' p.2) ||
        (decide (3 ≤ k) && (full0.zip full1).any fun pq => checkFastESplit r k pq.1.1 e' e' pq.1.2 pq.2.2)) := by
    rw [List.mem_filter]
    exact ⟨he_hard, by rw [Bool.eq_false_iff.mpr hkill1]; rfl⟩
  set hardEs2 := hardEs.filter fun e' =>
      !((full0.any fun p => checkFastEBk r k p.1 e' e' p.2) ||
        (decide (3 ≤ k) && (full0.zip full1).any fun pq => checkFastESplit r k pq.1.1 e' e' pq.1.2 pq.2.2))
  have hne_hard2 : hardEs2.isEmpty = false := by
    cases h : hardEs2 with
    | nil => rw [h] at he_hard2; simp at he_hard2
    | cons _ _ => rfl
  rw [hne_hard2] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
  have he_ok := List.all_eq_true.mp hok e he_hard2
  have hN_ok := List.all_eq_true.mp he_ok (N - (if k ≤ 1 then r + e else 1))
    (List.mem_range.mpr (by omega))
  rw [show (if k ≤ 1 then r + e else 1) + (N - (if k ≤ 1 then r + e else 1)) = N by omega] at hN_ok
  rcases Bool.or_eq_true_iff.mp hN_ok with h12 | h0
  · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
    · obtain ⟨hk1b, hchk⟩ := Bool.and_eq_true_iff.mp h1
      have hk1' : 1 < k := of_decide_eq_true hk1b
      have hfull1_eq : full1 = ds.map fun d => (d, dpArrN q r d (q - (k - 1)) k) := by
        dsimp only [full1]; exact ite_eq_left hk1'
      rw [hfull1_eq] at hchk
      exact checkTableLazy_sound free hu deg rq half kq width np nq er safe (fun _ hd => candDsFull_ok hd) low prev term hchk
    · obtain ⟨hk2b, hchk⟩ := Bool.and_eq_true_iff.mp h2
      have hk2' : 2 < k := of_decide_eq_true hk2b
      rw [ite_eq_left hk2'] at hchk
      exact checkTableLazy_sound free hu deg rq half kq width np nq er safe (fun _ hd => candDsFull_ok hd) low prev term hchk
  · exact checkTableLazy_sound free hu deg rq half kq width np nq er safe (fun _ hd => candDsFull_ok hd) low prev term h0

theorem ch_of_checkDirectCellN {q r : ℕ} (r2 : 2 ≤ r) (rq : r ≤ q) (strip : q ≤ 2 * r - 6)
    (hok : checkDirectCellN q r = true) : CHdegAt q r := by
  apply ch_of_successors r2 rq
  intro k hdeep hhalf D V u e free hu reg low term
  by_contra! short
  have er : e < r := by omega
  have deg : ∀ v ∈ V, r ≤ (outN D V v).card := fun v hv => (reg v hv).ge
  obtain ⟨x, prev⟩ := Nat.exists_eq_add_of_le (low u hu k (by omega))
  let N := (bfs D V u (k + 1)).card
  have np : 0 < N := by
    by_contra! h0
    exact LeanCH.BR.ExtPairTheorem.empty_top free hu deg r2 rq strip hhalf term er (by change N = 0; omega)
  have hrel := LeanCH.BR.ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k)
  change (puncture D V u (k + 1)).card = (puncture D V u k).card + N at hrel
  rw [prev, term, Nat.mul_succ] at hrel
  have hx0_k1 : k ≤ 1 → x = 0 := by
    intro hk1
    by_cases hk0 : k = 0
    · subst hk0; simp [puncture] at prev; omega
    · have hk1' : k = 1 := by omega
      subst hk1'
      have hw1 : (bfs D V u 1).card = r := by
        rw [bfs_pos one_ne_zero]
        exact LeanCH.BR.ShapeClimbRoot.layer_one_card free (by omega) hu (reg u hu)
      have hp1 : (puncture D V u 1).card = (bfs D V u 1).card := by rw [puncture_card]; simp
      omega
  have hN_lo : (if k ≤ 1 then r + e else 1) ≤ N := by
    split_ifs with hk1
    · have := hx0_k1 hk1; omega
    · omega
  unfold checkDirectCellN at hok
  rw [kN_eq] at hok
  dsimp only at hok
  have hkLo : (if K q r ≤ 1 then 0 else K q r - 1) ≤ k := by split_ifs <;> omega
  have hkHi : k ≤ q - q / 2 - 2 := by omega
  rw [ite_eq_right (by omega)] at hok
  have hk_ok := List.all_eq_true.mp hok (k - (if K q r ≤ 1 then 0 else K q r - 1))
    (List.mem_range.mpr (by omega))
  rw [show (if K q r ≤ 1 then 0 else K q r - 1) + (k - (if K q r ≤ 1 then 0 else K q r - 1)) = k by omega] at hk_ok
  rw [allowanceN_eq] at hk_ok
  rw [ite_eq_right (by omega : ¬ r ≤ allowance q (k + 2))] at hk_ok
  have hgood := checkDirectK_sound free hu deg rq (by omega) (by omega) rfl np (by omega)
    er (by omega) hN_lo low prev term hk_ok
  omega

/-! ### 4. Zero-DP `b = 0` drop exclusion soundness (for the 16 remaining `j ≥ 1` cells) -/

private theorem order_at_v2 {D : CH.Digraph} {V : Finset ℕ} {u q r k e m : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ z ∈ V, r ≤ (outN D V z).card)
    (time : k + 2 ≤ q) (ch : CHdegAt q m)
    (endE : (puncture D V u (k + 1)).card = r * (k + 1) + e) (r3 : 3 ≤ r)
    (order : r * (k + 1) + e ≤ q * m) (shy : (bfs D V u (k + 2)).card + m ≤ r) : False := by
  classical
  let P := puncture D V u (k + 1)
  have pv : P ⊆ V := puncture_sub_V hu
  have internal (z : ℕ) (hz : z ∈ P) : m ≤ (outN D P z).card := by
    have loc : outN D V z ⊆ outN D P z ∪ bfs D V u (k + 2) := by
      intro y hy
      have yn := puncture_step free hu time hz hy
      rw [puncture_succ] at yn
      rcases mem_union.mp yn with yp | top
      · exact mem_union_left _ (mem_outN.mpr ⟨yp, (mem_outN.mp hy).2⟩)
      · exact mem_union_right _ top
    have bill := (deg z (pv hz)).trans ((card_le_card loc).trans (card_union_le _ _))
    omega
  have pos : 0 < P.card := by
    change 0 < (puncture D V u (k + 1)).card
    rw [endE, Nat.mul_succ]; omega
  have bigger := ch D P (card_pos.mp pos) internal (free.mono_set pv)
  change q * m < (puncture D V u (k + 1)).card at bigger
  omega

private theorem prefix_peak_of_no_dip {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq1 : r + 1 ≤ q) (strip : q ≤ 2 * r - 6) (half : k + 2 ≤ q - q / 2)
    (root : (bfs D V u 1).card = r)
    (low : ∀ j, j < k + 2 → r * j ≤ (puncture D V u j).card)
    (hpeak_bound : ∀ j, j < k + 2 → (puncture D V u j).card ≤ r * j + 1) :
    ∀ i, 1 ≤ i → i ≤ k + 2 → r ≤ (bfs D V u i).card := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro i1 ik
    let S := Icc 1 (i - 1)
    have hpaid (j : ℕ) (hj : j ∈ S) : ((bfs D V u j).card - r) + r = (bfs D V u j).card := by
      obtain ⟨j1, ji⟩ := mem_Icc.mp hj
      exact Nat.sub_add_cancel (ih j (by omega) j1 (by omega))
    have htot : (∑ j ∈ S, ((bfs D V u j).card - r)) + r * (i - 1) = (puncture D V u (i - 1)).card := by
      have hs := sum_congr rfl hpaid
      rw [sum_add_distrib] at hs
      simpa [puncture_card, S, Nat.mul_comm] using hs
    have hlast := hpeak_bound (i - 1) (by omega)
    have hmass : (∑ j ∈ Icc 1 (i - 1), ((bfs D V u j).card - r)) ≤ 1 := by
      change (∑ j ∈ S, ((bfs D V u j).card - r)) ≤ 1
      omega
    exact LeanCH.BR.ExtP1OneRise.one_positive_no_dip free hu deg r10 rq1 strip (by omega) root hmass i i1 le_rfl

private theorem forced_prefix_peak {D : CH.Digraph} {V : Finset ℕ} {u q r k e x N loss : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq1 : r + 1 ≤ q) (strip : q ≤ 2 * r - 6) (half : k + 2 ≤ q - q / 2)
    (k1 : 1 ≤ k) (root : (bfs D V u 1).card = r)
    (low : ∀ j, j < k + 2 → r * j ≤ (puncture D V u j).card)
    (prev : (puncture D V u k).card = r * k + x)
    (term : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (width : (bfs D V u (k + 1)).card = N)
    (short : (bfs D V u (k + 2)).card + loss < r)
    (hbranch : (x ≤ 1 ∧ e ≤ 1) ∨
      (r + 2 ≤ q ∧ x = 0 ∧ N ≤ q) ∨
      (14 ≤ q ∧ k + 1 ≤ (r + 1) / 2 ∧ x = 0 ∧ e = 2 ∧ 2 ≤ loss)) :
    ∃ i, 1 ≤ i ∧ i ≤ k ∧ 1 < ((puncture D V u i).card - r * i) := by
  by_contra! no_peak
  have hle1 : ∀ j, j < k + 1 → (puncture D V u j).card ≤ r * j + 1 := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; simp [puncture]
    · have := no_peak j (by omega) (by omega)
      have := low j (by omega)
      omega
  rcases hbranch with ⟨hx1, he1⟩ | ⟨hq2, hx0, hNq⟩ | ⟨hq14, hkhalf, hx0, he2, hloss2⟩
  · have hall : ∀ j, j < k + 2 → (puncture D V u j).card ≤ r * j + 1 := by
      intro j hj
      by_cases hje : j = k + 1
      · subst hje; omega
      · exact hle1 j (by omega)
    have hnodip := prefix_peak_of_no_dip free hu deg r10 rq1 strip half root low hall (k + 2) (by omega) le_rfl
    omega
  · have hnodip_k : ∀ i, 1 ≤ i → i ≤ k → r ≤ (bfs D V u i).card := fun i hi1 hik =>
      prefix_peak_of_no_dip (k := k - 1) free hu deg r10 rq1 strip (by omega) root
        (fun j hj => low j (by omega)) (fun j hj => hle1 j (by omega)) i hi1 (by omega)
    have hflat : ∀ i, 1 ≤ i → i ≤ k → (bfs D V u i).card = r := by
      intro i hi1 hik
      by_contra hne
      have hgt : r + 1 ≤ (bfs D V u i).card := by have := hnodip_k i hi1 hik; omega
      have hsum : ∑ j ∈ Icc 1 k, r < ∑ j ∈ Icc 1 k, (bfs D V u j).card := by
        apply sum_lt_sum (fun j hj => hnodip_k j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)
        exact ⟨i, mem_Icc.mpr ⟨hi1, hik⟩, by omega⟩
      rw [← puncture_card, prev, hx0, add_zero] at hsum
      simp [Nat.card_Icc, Nat.mul_comm] at hsum
    have htop := LeanCH.BR.ExtInboxFlatSuffix.one_top free hu deg (by omega) hq2 k1 (by omega)
      hflat (by rw [width]; exact hNq)
    omega
  · have hnodip_k : ∀ i, 1 ≤ i → i ≤ k → r ≤ (bfs D V u i).card := fun i hi1 hik =>
      prefix_peak_of_no_dip (k := k - 1) free hu deg r10 rq1 strip (by omega) root
        (fun j hj => low j (by omega)) (fun j hj => hle1 j (by omega)) i hi1 (by omega)
    have hflat : ∀ i, 1 ≤ i → i < k + 1 → (bfs D V u i).card = r := by
      intro i hi1 hik
      by_contra hne
      have hgt : r + 1 ≤ (bfs D V u i).card := by have := hnodip_k i hi1 (by omega); omega
      have hsum : ∑ j ∈ Icc 1 k, r < ∑ j ∈ Icc 1 k, (bfs D V u j).card := by
        apply sum_lt_sum (fun j hj => hnodip_k j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)
        exact ⟨i, mem_Icc.mpr ⟨hi1, by omega⟩, by omega⟩
      rw [← puncture_card, prev, hx0, add_zero] at hsum
      simp [Nat.card_Icc, Nat.mul_comm] at hsum
    have hN_eq : (bfs D V u (k + 1)).card = r + 2 := by
      have hnext := LeanCH.BR.ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k)
      change (puncture D V u (k + 1)).card = (puncture D V u k).card + (bfs D V u (k + 1)).card at hnext
      rw [prev, term, hx0, he2, Nat.mul_succ] at hnext
      omega
    have hfan := (LeanCH.BR.ExtDiagonalTwoFans.two_excess_fans (k := k + 1) free hu deg r10 (by omega)
      (Or.inl hq14) (by omega) hkhalf hflat hN_eq (by rw [show k + 1 + 1 = k + 2 by omega]; omega)).1
    rw [show k + 1 + 1 = k + 2 by omega] at hfan
    omega

private theorem rampShiftListN_go_spec (q r k b loss N : ℕ) (ds' : List ℕ)
    (hkb : k ≤ b + 2) (hnp : 0 < N) (hN2r : N ≤ 2 * r) :
    ∀ (step : ℕ), step ≤ k → ∀ (acc : List ℕ),
      (rampShiftListN.go r b N (step - 1) step
        (ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) step))) acc).length =
        acc.length + step ∧
      (∀ (j : ℕ), j < step →
        (((rampShiftListN.go r b N (step - 1) step
          (ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) step))) acc).getD (acc.length + j) 0 : ℕ) : ℤ) =
        rampV2 q r k b loss N ds' (k - step + j + 1) + 4 * (r : ℤ)) ∧
      (∀ (j : ℕ), j < acc.length →
        (rampShiftListN.go r b N (step - 1) step
          (ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) step))) acc).getD j 0 =
        acc.reverse.getD j 0) := by
  intro step
  induction step with
  | zero =>
    intro _ acc
    refine ⟨by simp [rampShiftListN.go], fun _ hj => by omega, fun j _ => by simp [rampShiftListN.go]⟩
  | succ step ih =>
    intro hsk acc
    unfold rampShiftListN.go
    dsimp only
    have htail : (ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) (step + 1)))).map
        (fun pr => (pr.1, pr.2.tail)) =
        ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) step)) := by
      rw [List.map_map]; apply List.map_congr_left; intro d _; simp [Function.comp, dpArrN_tail]
    set fv : ℕ :=
      if b ≤ step then
        ((ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) (step + 1)))).foldl
          (fun a pr => natMax a (pr.2.headD 0 - (pr.1 + r * b))) 0) +
          (2 * (r * b + N + r) - 2 * (r * step))
      else if N ≤ r * step + r then
        ((ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) (step + 1)))).foldl
          (fun a pr => natMax a (pr.2.headD 0 - (pr.1 + (r * step + r - N)))) 0) + 4 * r
      else
        ((ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) (step + 1)))).foldl
          (fun a pr => natMax a (pr.2.headD 0 - pr.1)) 0) + 2 * (N - r) + 4 * r
    have hfvZ : (fv : ℤ) = rampV2 q r k b loss N ds' (k - (step + 1) + 1) + 4 * (r : ℤ) :=
      fvShift_eq_rampV2' q r k b loss N step ds' (by omega) hkb hnp hN2r
    have hsub1 : step + 1 - 1 = step := by omega
    rw [hsub1, htail]
    obtain ⟨hlen, hget_new, hget_old⟩ := ih (by omega) (fv :: acc)
    refine ⟨by rw [hlen]; simp; omega, ?_, ?_⟩
    · intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        have ho := hget_old acc.length (by simp)
        rw [add_zero, ho]
        have hrev : (fv :: acc).reverse.getD acc.length 0 = fv := by
          simp [List.getD_eq_getElem?_getD, List.reverse_cons]
        rw [hrev]
        simpa using hfvZ
      · have hn := hget_new (j - 1) (by omega)
        simp only [List.length_cons] at hn
        rw [show acc.length + j = acc.length + 1 + (j - 1) by omega, hn]
        congr 2; omega
    · intro j hj
      have ho := hget_old j (by simp; omega)
      rw [ho]
      have hjr : j < acc.reverse.length := by simp [hj]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.reverse_cons,
          List.getElem?_append_left hjr]

private theorem rampShiftListN_spec (q r k b loss N : ℕ) (ds' : List ℕ)
    (hkb : k ≤ b + 2) (hnp : 0 < N) (hN2r : N ≤ 2 * r) :
    let fList := rampShiftListN q r k b N loss (ds'.map (fun d => (d, dpArrN q r d (q - b) k)))
    fList.length = k ∧
    (∀ j < k, ((fList.getD j 0 : ℕ) : ℤ) = rampV2 q r k b loss N ds' (j + 1) + 4 * (r : ℤ)) := by
  dsimp only
  unfold rampShiftListN
  dsimp only
  have hmap : (ds'.map (fun d => (d, dpArrN q r d (q - b) k))).map (fun p => (billN q r loss N p.1, p.2)) =
      ds'.map (fun d => (billN q r loss N d, dpArrN q r d (q - b) k)) := by
    rw [List.map_map]; rfl
  rw [hmap]
  obtain ⟨hlen, hget, _⟩ := rampShiftListN_go_spec q r k b loss N ds' hkb hnp hN2r k le_rfl []
  refine ⟨by simpa using hlen, fun j hj => ?_⟩
  simpa using hget j hj

private theorem list_foldl_add_eq_sum (l : List ℕ) :
    l.foldl (· + ·) 0 = ∑ j ∈ range l.length, l.getD j 0 := by
  have hgen : ∀ (l : List ℕ) (init : ℕ), l.foldl (· + ·) init = init + ∑ j ∈ range l.length, l.getD j 0 := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a as ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons, ih, sum_range_succ']
      have hcongr : ∑ j ∈ range as.length, (a :: as).getD (j + 1) 0 = ∑ j ∈ range as.length, as.getD j 0 := by
        apply sum_congr rfl; intro j _; rfl
      rw [hcongr]
      have h0 : (a :: as).getD 0 0 = a := rfl
      rw [h0]; omega
  simpa using hgen l 0

private theorem getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) (i : ℕ) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  have hlen : i < ((List.range n).map f).length := by simp [hi]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  simp

private theorem foldl_natMin_cond_le (P : ℕ → Bool) (g : ℕ → ℕ) :
    ∀ (l : List ℕ) (init p : ℕ), p ∈ l → P p = true →
      l.foldl (fun acc x => if P x then natMin acc (g x) else acc) init ≤ g p := by
  have hle_init : ∀ (l' : List ℕ) (x : ℕ),
      l'.foldl (fun acc z => if P z then natMin acc (g z) else acc) x ≤ x := by
    intro l'
    induction l' with
    | nil => intro x; exact le_rfl
    | cons z zs ihz =>
      intro x
      simp only [List.foldl_cons]
      split_ifs
      · rw [natMin_eq_min]; exact (ihz _).trans (min_le_left _ _)
      · exact ihz _
  intro l
  induction l with
  | nil => intro _ _ h; simp at h
  | cons a as ih =>
    intro init p hp hPp
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hm
    · rw [ite_eq_left hPp, natMin_eq_min]
      exact (hle_init as _).trans (min_le_right _ _)
    · exact ih _ p hm hPp

private theorem two_mul_le_of_half {m k q : ℕ} (hm : m < k - 1) (half : k + 2 ≤ q - q / 2) :
    2 * m ≤ q ∧ m + 2 ≤ q := by omega

private theorem sub_add_le_two_mul {r A p q : ℕ} (hA : A < r) (hrq : r ≤ q) :
    r + A - p ≤ 2 * q := by omega

private theorem decide_and_false {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬ (P ∧ Q)) :
    (decide P && decide Q) = false := by
  by_cases hp : P <;> by_cases hq : Q <;> simp_all

set_option maxHeartbeats 400000 in
theorem checkDropZeroN_sound {D : CH.Digraph} {V : Finset ℕ} {q r u k e x N loss : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq1 : r + 1 ≤ q) (strip : q ≤ 2 * r - 6)
    (half : k + 2 ≤ q - q / 2) (root : (bfs D V u 1).card = r)
    (width : (bfs D V u (k + 1)).card = N) (np : 0 < N) (nq : N ≤ 2 * q)
    (er : e < r) (safe : 1 ≤ loss ∨ N ≤ q)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u k).card = r * k + x)
    (term : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (hok : checkDropZeroN q r k e N loss = true) :
    r ≤ (bfs D V u (k + 2)).card + loss := by
  by_contra! short
  unfold checkDropZeroN at hok
  dsimp only at hok
  have hrel := LeanCH.BR.ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k)
  change (puncture D V u (k + 1)).card = (puncture D V u k).card + (bfs D V u (k + 1)).card at hrel
  rw [prev, term, width, Nat.mul_succ] at hrel
  have hxNat : r + e - N = x := by omega
  rw [hxNat] at hok
  by_cases hx0 : x = 0
  swap
  · rw [show (x != 0) = true by simp [hx0]] at hok; simp at hok
  subst hx0
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hbr : (e ≤ 1) ∨ (r + 2 ≤ q ∧ N ≤ q) ∨ (14 ≤ q ∧ k + 1 ≤ (r + 1) / 2 ∧ e = 2 ∧ 2 ≤ loss)
  swap
  · rw [show decide ((e ≤ 1) ∨ (r + 2 ≤ q ∧ N ≤ q) ∨ (14 ≤ q ∧ k + 1 ≤ (r + 1) / 2 ∧ e = 2 ∧ 2 ≤ loss)) = false from decide_eq_false hbr] at hok
    simp at hok
  rw [show decide ((e ≤ 1) ∨ (r + 2 ≤ q ∧ N ≤ q) ∨ (14 ≤ q ∧ k + 1 ≤ (r + 1) / 2 ∧ e = 2 ∧ 2 ≤ loss)) = true from decide_eq_true hbr] at hok
  simp only [Bool.not_true, Bool.false_or] at hok
  by_cases hk3 : k < 3
  · rw [decide_eq_true hk3] at hok; simp at hok
  rw [decide_eq_false hk3] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
  have hk3' : 3 ≤ k := by omega
  set b := k - 1
  set ds := (candDsFull q r).filter (fun d => decide (natMax 1 (N + d - r) ≤ N))
  by_cases hemp : ds.isEmpty = true
  · rw [hemp] at hok; simp at hok
  rw [Bool.eq_false_iff.mpr hemp] at hok; simp only [Bool.false_eq_true, ↓reduceIte, forceTbl_eq] at hok
  set fList := rampShiftListN q r k b N loss (ds.map (fun d => (d, dpArrN q r d (q - b) k)))
  have ⟨hfLen, hfGet⟩ := rampShiftListN_spec q r k b loss N ds (by omega) np (by omega)
  change fList.length = k at hfLen
  by_cases hfees : ((List.range (k - 1)).all fun j => decide (fList.getD (j + 1) 0 ≤ fList.getD j 0 + 2 * r)) = true
  swap
  · rw [Bool.eq_false_iff.mpr hfees] at hok; simp at hok
  rw [hfees] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  have hds_ne : ds ≠ [] := fun h => hemp (by simp [h])
  have hds_ok : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ r ∧ 2 * d - 5 ≤ q ∧ max 1 (N + d - r) ≤ N := by
    intro d hd
    rw [List.mem_filter] at hd
    obtain ⟨h1, h2, h3⟩ := candDsFull_ok hd.1
    have h4 := of_decide_eq_true hd.2; rw [natMax_eq_max] at h4
    exact ⟨h1, h2, h3, h4⟩
  have hbud := graph_budget_v2 (b := b) (ds := ds) free hu deg (by omega) (by omega) (by omega)
    width np nq safe (by omega) (by omega) hds_ne hds_ok short low prev term
  let Xnat : ℕ → ℕ := fun i => (puncture D V u i).card - r * i
  let fee : ℕ → ℕ := fun i => if i == 0 then 0 else 2 * r + fList.getD (i - 1) 0 - fList.getD i 0
  have hX0 : Xnat 0 = 0 := by simp [Xnat, puncture]
  have hX1 : Xnat 1 = 0 := by
    have hp1 : (puncture D V u 1).card = (bfs D V u 1).card := by rw [puncture_card]; simp
    simp [Xnat, hp1, root]
  have hXk : Xnat k = 0 := by dsimp only [Xnat]; rw [prev]; omega
  have hfee_cast : ∀ i, 1 ≤ i → i < k →
      (fee i : ℤ) = 2 * (r : ℤ) - (rampV2 q r k b loss N ds (i + 1) - rampV2 q r k b loss N ds i) := by
    intro i hi1 hik
    dsimp only [fee]
    rw [show (i == 0) = false from beq_false_of_ne (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hle := of_decide_eq_true (List.all_eq_true.mp hfees (i - 1) (List.mem_range.mpr (by omega)))
    rw [show i - 1 + 1 = i by omega] at hle
    have h1 := hfGet (i - 1) (by omega)
    have h2 := hfGet i hik
    rw [show i - 1 + 1 = i by omega] at h1
    have hsub_le : fList.getD i 0 ≤ 2 * r + fList.getD (i - 1) 0 := by omega
    rw [Nat.cast_sub hsub_le]; push_cast; linarith
  have hsumF_eq : ((fList.foldl (· + ·) 0 : ℕ) : ℤ) =
      (∑ j ∈ range k, rampV2 q r k b loss N ds (j + 1)) + 4 * (r : ℤ) * k := by
    rw [list_foldl_add_eq_sum, hfLen, Nat.cast_sum]
    have hcongr : ∑ j ∈ range k, ((fList.getD j 0 : ℕ) : ℤ) =
        ∑ j ∈ range k, (rampV2 q r k b loss N ds (j + 1) + 4 * (r : ℤ)) :=
      sum_congr rfl (fun j hj => hfGet j (mem_range.mp hj))
    rw [hcongr, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring
  have hcost_cast : ((∑ i ∈ range k, fee i * Xnat i : ℕ) : ℤ) =
      ∑ i ∈ range k, (((puncture D V u i).card : ℤ) - (r : ℤ) * i) *
        (2 * (r : ℤ) - (rampV2 q r k b loss N ds (i + 1) - rampV2 q r k b loss N ds i)) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    have hik : i < k := mem_range.mp hi
    by_cases hi0 : i = 0
    · subst hi0; simp [Xnat, puncture]
    · have hX_eq : (Xnat i : ℤ) = ((puncture D V u i).card : ℤ) - (r : ℤ) * i := by
        have hli := low u hu i (by omega)
        dsimp only [Xnat]; rw [Nat.cast_sub hli, Nat.cast_mul]
      rw [Nat.cast_mul, hfee_cast i (by omega) hik, hX_eq, mul_comm]
  set sumF := fList.foldl (· + ·) 0
  set lhsShift := r * k * (5 * r - 1 + 2 * e)
  set rhsShift := r * sumF
  have hbud_shift : (rhsShift : ℤ) + ((∑ i ∈ range k, fee i * Xnat i : ℕ) : ℤ) ≤ (lhsShift : ℤ) := by
    have h5r : ((5 * r - 1 : ℕ) : ℤ) = 5 * (r : ℤ) - 1 := by omega
    have hlhs_cast : (lhsShift : ℤ) = (r : ℤ) * k * (5 * (r : ℤ) - 1 + 2 * e) := by
      dsimp only [lhsShift]; push_cast; rw [h5r]
    have hrhs_cast : (rhsShift : ℤ) = (r : ℤ) * ((∑ j ∈ range k, rampV2 q r k b loss N ds (j + 1)) + 4 * (r : ℤ) * k) := by
      dsimp only [rhsShift]; push_cast; rw [hsumF_eq]
    rw [hlhs_cast, hrhs_cast, hcost_cast]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_pow (by omega : 2 ≠ 0), sub_zero, mul_zero] at hbud
    linarith [hbud]
  by_cases hlt0 : lhsShift < rhsShift
  · have : (0 : ℤ) ≤ ((∑ i ∈ range k, fee i * Xnat i : ℕ) : ℤ) := Nat.cast_nonneg _
    omega
  rw [ite_eq_right hlt0] at hok
  set gap := lhsShift - rhsShift
  have hcost_le_gap : ∑ i ∈ range k, fee i * Xnat i ≤ gap := by
    have h1 : (gap : ℤ) = (lhsShift : ℤ) - (rhsShift : ℤ) := by dsimp only [gap]; omega
    have h2 : ((∑ i ∈ range k, fee i * Xnat i : ℕ) : ℤ) ≤ (gap : ℤ) := by linarith
    exact_mod_cast h2
  have hbr' : (0 ≤ 1 ∧ e ≤ 1) ∨ (r + 2 ≤ q ∧ 0 = 0 ∧ N ≤ q) ∨
      (14 ≤ q ∧ k + 1 ≤ (r + 1) / 2 ∧ 0 = 0 ∧ e = 2 ∧ 2 ≤ loss) := by
    rcases hbr with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨by omega, h1⟩
    · exact Or.inr (Or.inl ⟨h1, rfl, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, rfl, h3, h4⟩)
  obtain ⟨iPeak, hiP1, hiPk, hiPgt⟩ := forced_prefix_peak free hu deg r10 rq1 strip half (by omega) root
    (fun j hj => low u hu j hj) prev term width short hbr'
  have hiP_lt : iPeak < k := by
    by_contra! hge
    have heq : iPeak = k := by omega
    change 1 < Xnat iPeak at hiPgt; rw [heq] at hiPgt; omega
  have hiP_ge2 : 2 ≤ iPeak := by
    by_contra! hlt
    have heq : iPeak = 1 := by omega
    change 1 < Xnat iPeak at hiPgt; rw [heq] at hiPgt; omega
  let S := (range k).filter (fun j => 0 < Xnat j)
  have hiP_mem : iPeak ∈ S := mem_filter.mpr ⟨mem_range.mpr hiP_lt, by have : 1 < Xnat iPeak := hiPgt; omega⟩
  have hSne : S.Nonempty := ⟨iPeak, hiP_mem⟩
  let jMax := S.max' hSne
  have hjMax_mem : jMax ∈ S := max'_mem S hSne
  have hjMax_lt : jMax < k := mem_range.mp (mem_filter.mp hjMax_mem).1
  have hjMax_pos : 0 < Xnat jMax := (mem_filter.mp hjMax_mem).2
  have hiP_le_jMax : iPeak ≤ jMax := le_max' S iPeak hiP_mem
  have hjMax_ge2 : 2 ≤ jMax := by omega
  let m' := jMax - 1
  have hm'1 : 1 ≤ m' := by omega
  have hm'lt : m' < k - 1 := by omega
  have hjMax_eq : m' + 1 = jMax := by omega
  have hXnext0 : Xnat (m' + 2) = 0 := by
    by_cases heqk : m' + 2 = k
    · rw [heqk]; exact hXk
    · by_contra hne0
      have hmem : m' + 2 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
      have := le_max' S (m' + 2) hmem
      omega
  set A := Xnat (m' + 1)
  set p := Xnat m'
  have hA1 : 1 ≤ A := by dsimp only [A]; rw [hjMax_eq]; exact hjMax_pos
  have hm'_ok := List.all_eq_true.mp hok (m' - 1) (List.mem_range.mpr (by omega))
  rw [show m' - 1 + 1 = m' by omega] at hm'_ok
  set feeArr := (List.range k).map fee
  have hfm1_eq : feeArr.getD (m' + 1) 0 = fee (m' + 1) := getD_map_range k fee 0 (m' + 1) (by omega)
  have hfm_eq : feeArr.getD m' 0 = fee m' := getD_map_range k fee 0 m' (by omega)
  rw [hfm1_eq] at hm'_ok
  by_cases hfm1_0 : fee (m' + 1) = 0
  · rw [show (fee (m' + 1) == 0) = true from beq_iff_eq.mpr hfm1_0] at hm'_ok; simp at hm'_ok
  rw [show (fee (m' + 1) == 0) = false from beq_false_of_ne hfm1_0] at hm'_ok
  simp only [Bool.false_eq_true, ↓reduceIte] at hm'_ok
  have htermA : fee (m' + 1) * A ≤ gap :=
    (single_le_sum (f := fun t => fee t * Xnat t) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))).trans hcost_le_gap
  have hA_le_aMax : A ≤ gap / fee (m' + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm])
  have haMax_ne0 : gap / fee (m' + 1) ≠ 0 := by omega
  rw [show (gap / fee (m' + 1) == 0) = false from beq_false_of_ne haMax_ne0] at hm'_ok
  simp only [Bool.false_eq_true, ↓reduceIte] at hm'_ok
  have hA_mem_range : A ∈ (List.range (gap / fee (m' + 1))).map (· + 1) :=
    List.mem_map.mpr ⟨A - 1, List.mem_range.mpr (by omega), by omega⟩
  have hprevM : (puncture D V u m').card = r * m' + p := by
    dsimp only [p, Xnat]; have := low u hu m' (by omega); omega
  have hcurrM : (puncture D V u (m' + 1)).card = r * (m' + 1) + A := by
    dsimp only [A, Xnat]; have := low u hu (m' + 1) (by omega); omega
  have hendM : (puncture D V u (m' + 2)).card = r * (m' + 2) := by
    have := low u hu (m' + 2) (by omega); dsimp only [Xnat] at hXnext0; omega
  have heq1 := LeanCH.BR.ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := m')
  have heq2 := LeanCH.BR.ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := m' + 1)
  change (puncture D V u (m' + 1)).card = (puncture D V u m').card + (bfs D V u (m' + 1)).card at heq1
  change (puncture D V u (m' + 2)).card = (puncture D V u (m' + 1)).card + (bfs D V u (m' + 2)).card at heq2
  rw [hprevM, hcurrM, Nat.mul_succ] at heq1
  rw [hcurrM, hendM, show r * (m' + 2) = r * (m' + 1) + r by ring] at heq2
  have hAr : A ≤ r := by omega
  have hA_lt_r : A < r := by
    by_contra! hge
    have hAe : A = r := by omega
    have hL0 : (bfs D V u (m' + 2)).card = 0 := by omega
    have hch_r : ∀ z ∈ puncture D V u (m' + 1), r ≤ (outN D (puncture D V u (m' + 1)) z).card := by
      intro z hz
      have hsub : outN D V z ⊆ outN D (puncture D V u (m' + 1)) z := by
        intro y hy
        have yn := puncture_step free hu (by omega) hz hy
        rw [puncture_succ] at yn
        rcases mem_union.mp yn with yp | top
        · exact mem_outN.mpr ⟨yp, (mem_outN.mp hy).2⟩
        · exfalso; exact card_eq_zero.mp hL0 ▸ top |> notMem_empty y
      exact (deg z (puncture_sub_V hu hz)).trans (card_le_card hsub)
    have hd_ch : CHdegAt q ((q + 1) / 2) := LeanCH.BR.ExtCapstoneDegree.capstone_degree (by omega) (by omega) (by omega)
    have hbig := hd_ch D (puncture D V u (m' + 1)) (card_pos.mp (by rw [hcurrM]; omega))
      (fun z hz => (show (q + 1) / 2 ≤ r by omega).trans (hch_r z hz))
      (free.mono_set (puncture_sub_V hu))
    rw [hcurrM] at hbig
    have hmul1 : r * (m' + 1) + A ≤ r * (q - q / 2 - 1) := by
      have h1 : r * (m' + 1) + A = r * (m' + 2) := by rw [hAe]; ring
      rw [h1]; exact Nat.mul_le_mul_left r (by omega)
    have hmul2 : r * (q - q / 2 - 1) ≤ q * ((q + 1) / 2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hNm_eq : (bfs D V u (m' + 1)).card = r + A - p := by omega
  have hNm_pos : 0 < r + A - p := by
    by_contra! h0
    exact LeanCH.BR.ExtPairTheorem.empty_top free hu deg (by omega) (by omega) strip (by omega)
      hcurrM hA_lt_r (by omega)
  have hshy_m : (bfs D V u (m' + 2)).card + (A - 1) < r := by omega
  have hsafe_m : 1 ≤ A - 1 ∨ r + A - p ≤ q := by omega
  have hA_surv : A ∈ ((List.range (gap / fee (m' + 1))).map (· + 1)).filter fun A =>
      let dOrd := natMin (r - 1) A
      !((dOrd == 1 || (2 ≤ dOrd && 2 * dOrd - 5 ≤ q)) && r * (m' + 1) + A ≤ q * dOrd) := by
    rw [List.mem_filter]
    refine ⟨hA_mem_range, ?_⟩
    by_contra hkill
    have hkill' : ((natMin (r - 1) A == 1 || (2 ≤ natMin (r - 1) A && 2 * natMin (r - 1) A - 5 ≤ q)) &&
        r * (m' + 1) + A ≤ q * natMin (r - 1) A) = true := by
      cases h : ((natMin (r - 1) A == 1 || (2 ≤ natMin (r - 1) A && 2 * natMin (r - 1) A - 5 ≤ q)) &&
        r * (m' + 1) + A ≤ q * natMin (r - 1) A) with
      | true => rfl
      | false => exfalso; exact hkill (by dsimp only; rw [h]; rfl)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, natMin_eq_min] at hkill'
    obtain ⟨hdegOk, hord⟩ := hkill'
    have hch : CHdegAt q (min (r - 1) A) := by
      rcases hdegOk with h1 | ⟨h2, hw⟩
      · rw [h1]; exact base_one
      · exact LeanCH.BR.ExtCapstoneDegree.capstone_degree h2 (by omega) hw
    have hm2q : m' + 2 ≤ q := by
      have h1 : k + 2 ≤ q := le_trans half (Nat.sub_le q (q / 2))
      have h2 : m' ≤ k := le_trans (le_of_lt hm'lt) (Nat.sub_le k 1)
      linarith only [h1, h2]
    have hr3 : 3 ≤ r := Nat.le_trans (by decide : 3 ≤ 10) r10
    have hshy_min : (bfs D V u (m' + 2)).card + min (r - 1) A ≤ r := by
      have hsum : (bfs D V u (m' + 2)).card + A = r := by linarith only [heq2]
      exact (Nat.add_le_add_left (min_le_right (r - 1) A) _).trans hsum.le
    exact order_at_v2 free hu deg hm2q hch hcurrM hr3 hord hshy_min
  set survAs := ((List.range (gap / fee (m' + 1))).map (· + 1)).filter fun A =>
      let dOrd := natMin (r - 1) A
      !((dOrd == 1 || (2 ≤ dOrd && 2 * dOrd - 5 ≤ q)) && r * (m' + 1) + A ≤ q * dOrd)
  have hsurv_ne : survAs.isEmpty = false := by
    cases h : survAs with
    | nil => rw [h] at hA_surv; simp at hA_surv
    | cons _ _ => rfl
  rw [hsurv_ne] at hm'_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hm'_ok
  set tblDrop := (candDsFast q r).map fun d => (d, dpArrN q r d (q - m') m')
  have hA_hard : A ∈ survAs.filter fun A =>
      !(tblDrop.any fun p => checkFastEDrop r m' p.1 A p.2) := by
    rw [List.mem_filter]
    refine ⟨hA_surv, ?_⟩
    by_contra hkill
    have hkill' : (tblDrop.any fun p => checkFastEDrop r m' p.1 A p.2) = true := by
      cases h : (tblDrop.any fun p => checkFastEDrop r m' p.1 A p.2) with
      | true => rfl
      | false => exfalso; exact hkill (by rw [h]; rfl)
    obtain ⟨p, hp, hfast⟩ := List.any_eq_true.mp hkill'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
    obtain ⟨h1, h2, h3⟩ := candDsFast_ok hd
    have hrq_le : r ≤ q := le_trans (Nat.le_succ r) rq1
    have ⟨hm'2_le_q, hm2q'⟩ := two_mul_le_of_half hm'lt half
    have hNm_le_2q := sub_add_le_two_mul (p := p) hA_lt_r hrq_le
    have hgood := checkFastEDrop_sound free hu deg hrq_le hm'2_le_q hm2q' hm'1
      hNm_eq hNm_pos hNm_le_2q hA_lt_r hA1 hsafe_m h1 h2 h3
      (fun v hv j hj => low v hv j (lt_of_lt_of_le hj (Nat.add_le_add_right (le_trans (le_of_lt hm'lt) (Nat.sub_le k 1)) 2)))
      hprevM hcurrM hfast
    exact absurd hgood (not_le_of_gt hshy_m)
  have hA_ok := List.all_eq_true.mp hm'_ok A hA_hard
  rw [hfm_eq] at hA_ok
  by_cases hbad_fm : (m' != 1 && fee m' == 0) = true
  · rw [hbad_fm] at hA_ok; simp at hA_ok
  rw [Bool.eq_false_iff.mpr hbad_fm] at hA_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hA_ok
  have hp_mem : p ∈ (if m' == 1 then [0] else if fee m' == 0 then [] else List.range (gap / fee m' + 1)) := by
    by_cases hm1 : m' = 1
    · rw [show (m' == 1) = true from beq_iff_eq.mpr hm1]
      simp only [↓reduceIte, List.mem_singleton]
      dsimp only [p]; rw [hm1]; exact hX1
    · rw [show (m' == 1) = false from beq_false_of_ne hm1]
      have hfm_ne0 : fee m' ≠ 0 := by
        intro h0; apply hbad_fm
        simp [hm1, h0]
      rw [show (fee m' == 0) = false from beq_false_of_ne hfm_ne0]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_range]
      have htermP : fee m' * p ≤ gap :=
        (single_le_sum (f := fun t => fee t * Xnat t) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))).trans hcost_le_gap
      have hdiv : p ≤ gap / fee m' := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm])
      omega
  have hp_ok := List.all_eq_true.mp hA_ok p hp_mem
  set minBefore := (List.range m').foldl (fun acc j =>
    if 2 ≤ j then natMin acc (feeArr.getD j 0) else acc) 1000000000
  have hbase_le : (if 2 ≤ m' then fee m' * p else 0) + fee (m' + 1) * A ≤ ∑ t ∈ range k, fee t * Xnat t := by
    by_cases hm2 : 2 ≤ m'
    · rw [ite_eq_left hm2]
      have hsub : ({m', m' + 1} : Finset ℕ) ⊆ range k := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl <;> exact mem_range.mpr (by omega)
      have hsum2 := sum_le_sum_of_subset_of_nonneg (f := fun t => fee t * Xnat t) hsub (fun _ _ _ => Nat.zero_le _)
      rw [sum_pair (by omega : m' ≠ m' + 1)] at hsum2
      exact hsum2
    · rw [ite_eq_right hm2, zero_add]
      exact single_le_sum (f := fun t => fee t * Xnat t) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have hcost_le : (if A ≤ 1 && p ≤ 1 then
      if m' ≤ 2 then gap + 1 else ((if 2 ≤ m' then fee m' * p else 0) + fee (m' + 1) * A) + 2 * minBefore
    else (if 2 ≤ m' then fee m' * p else 0) + fee (m' + 1) * A) ≤ gap := by
    by_cases hAp : A ≤ 1 ∧ p ≤ 1
    · rw [show (decide (A ≤ 1) && decide (p ≤ 1)) = true by simp [hAp]]
      simp only [↓reduceIte]
      have hiP_lt_m' : iPeak < m' := by
        by_contra! hge
        have hcases : iPeak = m' ∨ iPeak = m' + 1 := by omega
        rcases hcases with h1 | h2
        · change 1 < Xnat iPeak at hiPgt; rw [h1] at hiPgt; dsimp only [p] at hAp; omega
        · change 1 < Xnat iPeak at hiPgt; rw [h2] at hiPgt; dsimp only [A] at hAp; omega
      have hm'_ge3 : ¬ m' ≤ 2 := by omega
      rw [ite_eq_right hm'_ge3, ite_eq_left (by omega : 2 ≤ m')]
      have hmin_le : minBefore ≤ fee iPeak := by
        have h1 := foldl_natMin_cond_le (P := fun j => decide (2 ≤ j)) (g := fun j => feeArr.getD j 0)
          (List.range m') 1000000000 iPeak (List.mem_range.mpr hiP_lt_m') (decide_eq_true hiP_ge2)
        have h2 : feeArr.getD iPeak 0 = fee iPeak := getD_map_range k fee 0 iPeak (by omega)
        rw [h2] at h1
        simpa [minBefore] using h1
      have hsub3 : ({iPeak, m', m' + 1} : Finset ℕ) ⊆ range k := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> exact mem_range.mpr (by omega)
      have hsum3 := sum_le_sum_of_subset_of_nonneg (f := fun t => fee t * Xnat t) hsub3 (fun _ _ _ => Nat.zero_le _)
      rw [sum_insert (by simp; omega), sum_pair (by omega : m' ≠ m' + 1)] at hsum3
      have hpeak_term : 2 * minBefore ≤ fee iPeak * Xnat iPeak := by
        have h2x : 2 ≤ Xnat iPeak := Nat.succ_le_of_lt hiPgt
        have hmul : minBefore * 2 ≤ fee iPeak * Xnat iPeak := Nat.mul_le_mul hmin_le h2x
        rw [Nat.mul_comm] at hmul; exact hmul
      change fee iPeak * Xnat iPeak + (fee m' * p + fee (m' + 1) * A) ≤ _ at hsum3
      have htot3 := hsum3.trans hcost_le_gap
      linarith only [htot3, hpeak_term]
    · rw [decide_and_false hAp]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hbase_le.trans hcost_le_gap
  rw [ite_eq_right (by omega)] at hp_ok
  have hNm_ok_cond : ((r + A - p == 0) || decide (2 * q < r + A - p) ||
      ((A == 1) && decide (q < r + A - p))) = false := by
    have h1 : (r + A - p == 0) = false := beq_false_of_ne (by omega)
    have h2 : decide (2 * q < r + A - p) = false := decide_eq_false (by omega)
    have h3 : ((A == 1) && decide (q < r + A - p)) = false := by
      by_cases hA1' : A = 1
      · rw [show decide (q < r + A - p) = false from decide_eq_false (by omega), Bool.and_false]
      · rw [beq_false_of_ne hA1', Bool.false_and]
    rw [h1, h2, h3]; rfl
  rw [hNm_ok_cond] at hp_ok
  simp only [Bool.false_eq_true, ↓reduceIte] at hp_ok
  have hgood := checkPairLazyN_sound free hu deg (by omega) (by omega) (by omega)
    hNm_eq hNm_pos (by omega) hA_lt_r hsafe_m
    (fun v hv j hj => low v hv j (by omega)) hprevM hcurrM hp_ok
  omega

private theorem checkRampFastN_zero_false (q r e N loss : ℕ) (tbl : List (ℕ × List ℕ)) :
    checkRampFastN q r 0 0 e N loss tbl = false := by
  unfold checkRampFastN; dsimp only
  cases (tbl.filter fun p => decide (natMax 1 (N + p.1 - r) ≤ N)).isEmpty <;> simp

private theorem checkDropZeroN_zero_false (q r e N loss : ℕ) :
    checkDropZeroN q r 0 e N loss = false := by
  unfold checkDropZeroN; dsimp only
  cases (r + e - N != 0) <;> simp

theorem ch_of_checkExcursionCellN {q r : ℕ} (r10 : 10 ≤ r) (rq1 : r + 1 ≤ q) (strip : q ≤ 2 * r - 6)
    (hok : checkExcursionCellN q r = true) : CHdegAt q r := by
  apply ch_of_successors (by omega) (by omega)
  intro k hdeep hhalf D V u e free hu reg low term
  by_contra! short
  have er : e < r := by omega
  have deg : ∀ v ∈ V, r ≤ (outN D V v).card := fun v hv => (reg v hv).ge
  obtain ⟨x, prev⟩ := Nat.exists_eq_add_of_le (low u hu k (by omega))
  let N := (bfs D V u (k + 1)).card
  have np : 0 < N := by
    by_contra! h0
    exact LeanCH.BR.ExtPairTheorem.empty_top free hu deg (by omega) (by omega) strip hhalf term er (by change N = 0; omega)
  have hrel := LeanCH.BR.ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k)
  change (puncture D V u (k + 1)).card = (puncture D V u k).card + N at hrel
  rw [prev, term, Nat.mul_succ] at hrel
  have root : (bfs D V u 1).card = r := by
    rw [bfs_pos one_ne_zero]
    exact LeanCH.BR.ShapeClimbRoot.layer_one_card free (by omega) hu (reg u hu)
  have hx0_k1 : k ≤ 1 → x = 0 := by
    intro hk1
    by_cases hk0 : k = 0
    · subst hk0; simp [puncture] at prev; omega
    · have hk1' : k = 1 := by omega
      subst hk1'
      have hp1 : (puncture D V u 1).card = (bfs D V u 1).card := by rw [puncture_card]; simp
      omega
  have hN_lo : (if k ≤ 1 then r + e else 1) ≤ N := by
    split_ifs with hk1
    · have := hx0_k1 hk1; omega
    · omega
  unfold checkExcursionCellN at hok
  rw [kN_eq] at hok
  dsimp only at hok
  have hkLo : (if K q r ≤ 1 then 0 else K q r - 1) ≤ k := by split_ifs <;> omega
  have hkHi : k ≤ q - q / 2 - 2 := by omega
  rw [ite_eq_right (by omega)] at hok
  have hk_ok := List.all_eq_true.mp hok (k - (if K q r ≤ 1 then 0 else K q r - 1))
    (List.mem_range.mpr (by omega))
  rw [show (if K q r ≤ 1 then 0 else K q r - 1) + (k - (if K q r ≤ 1 then 0 else K q r - 1)) = k by omega] at hk_ok
  rw [allowanceN_eq] at hk_ok
  rw [ite_eq_right (by omega : ¬ r ≤ allowance q (k + 2))] at hk_ok
  set eMax := r - 1 - allowance q (k + 2)
  have heMax : e ≤ eMax := by dsimp only [eMax]; omega
  have safe : 1 ≤ e + allowance q (k + 2) ∨ N ≤ q := by omega
  unfold checkExcursionK at hk_ok
  by_cases hk0 : k = 0
  · subst hk0
    simp only [beq_self_eq_true, ↓reduceIte] at hk_ok
    have he_ok := List.all_eq_true.mp hk_ok e (List.mem_range.mpr (by omega))
    rcases Bool.or_eq_true_iff.mp he_ok with hdir | hdrop
    · rw [checkRampFastN_zero_false] at hdir; cases hdir
    · rw [checkDropZeroN_zero_false] at hdrop; cases hdrop
  rw [show (k == 0) = false from beq_false_of_ne hk0] at hk_ok
  simp only [Bool.false_eq_true, ↓reduceIte, forceList_eq, forceTbl_eq] at hk_ok
  have hk1 : 1 ≤ k := by omega
  set dc := (q + 2) / 4
  set dm := (q + 1) / 2
  set dmax := natMin r ((q + 5) / 2)
  set okc := decide (2 ≤ dc && dc ≤ dmax && 2 * dc - 5 ≤ q)
  set okm := decide (2 ≤ dm && dm ≤ dmax && 2 * dm - 5 ≤ q)
  have h1_ok : okc = true → 2 ≤ dc ∧ dc ≤ r ∧ 2 * dc - 5 ≤ q ∧
      (if okc then dpArrN q r dc (q - k) k else []) = dpArrN q r dc (q - k) k := by
    intro h
    have h' := h; dsimp only [okc] at h'
    simp only [decide_eq_true_eq, Bool.and_eq_true, natMin_eq_min, dmax] at h'
    exact ⟨h'.1.1, by omega, h'.2, by simp [h]⟩
  have h2_ok : okm = true → 2 ≤ dm ∧ dm ≤ r ∧ 2 * dm - 5 ≤ q ∧
      (if okm then dpArrN q r dm (q - k) k else []) = dpArrN q r dm (q - k) k := by
    intro h
    have h' := h; dsimp only [okm] at h'
    simp only [decide_eq_true_eq, Bool.and_eq_true, natMin_eq_min, dmax] at h'
    exact ⟨h'.1.1, by omega, h'.2, by simp [h]⟩
  rcases collectHardEs2_sound (loss := e + allowance q (k + 2)) free hu deg (by omega) (by omega)
      (by omega) hk1 rfl np (by omega) er (by omega) safe low prev term h1_ok h2_ok 3 0 eMax
      (Nat.zero_le _) heMax with he2 | hgood
  swap; · omega
  have hne2 : (collectHardEs2 r k dc dm (if okc then dpArrN q r dc (q - k) k else [])
      (if okm then dpArrN q r dm (q - k) k else []) okc okm 3 0 eMax).isEmpty = false := by
    cases h : collectHardEs2 r k dc dm (if okc then dpArrN q r dc (q - k) k else [])
        (if okm then dpArrN q r dm (q - k) k else []) okc okm 3 0 eMax with
    | nil => rw [h] at he2; simp at he2
    | cons _ _ => rfl
  rw [hne2] at hk_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hk_ok
  rcases collectHardEsPre_sound (ds := candDsFast q r) (loss := e + allowance q (k + 2)) free hu deg
      (by omega) (by omega) (by omega) hk1 rfl np (by omega) er (by omega) safe
      (fun _ hd => candDsFast_ok hd) low prev term 3 0 eMax (Nat.zero_le _) heMax with he_hard | hgood
  swap; · omega
  set hardEs := collectHardEsPre r k ((candDsFast q r).map fun d => (d, dpArrN q r d (q - k) k))
      ((candDsFast q r).map fun d => (d, dpArrN q r d (q - (k - 1)) k)) 3 0 eMax
  have hne_hard : hardEs.isEmpty = false := by
    cases h : hardEs with
    | nil => rw [h] at he_hard; simp at he_hard
    | cons _ _ => rfl
  rw [hne_hard] at hk_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hk_ok
  set ds := candDsFull q r
  set full0 := ds.map fun d => (d, dpArrN q r d (q - k) k)
  set full1 := if 1 < k then ds.map fun d => (d, dpArrN q r d (q - (k - 1)) k) else []
  by_cases hkill1 : ((full0.any fun p => checkFastEBk r k p.1 e e p.2) ||
      (decide (3 ≤ k) && (full0.zip full1).any fun pq => checkFastESplit r k pq.1.1 e e pq.1.2 pq.2.2)) = true
  · rcases Bool.or_eq_true_iff.mp hkill1 with hbk | hsp
    · obtain ⟨p, hp, hfast⟩ := List.any_eq_true.mp hbk
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
      obtain ⟨h1', h2', h3'⟩ := candDsFull_ok hd
      have := checkFastEBk_sound free hu deg (by omega) (by omega) (by omega) hk1 rfl np (by omega) er (by omega) safe h1' h2' h3' le_rfl le_rfl low prev term hfast
      omega
    · obtain ⟨hk3b, hany⟩ := Bool.and_eq_true_iff.mp hsp
      have hk3 : 3 ≤ k := of_decide_eq_true hk3b
      have hfull1_eq : full1 = ds.map fun d => (d, dpArrN q r d (q - (k - 1)) k) := by
        dsimp only [full1]; exact ite_eq_left (by omega)
      rw [hfull1_eq] at hany
      obtain ⟨⟨p1, p2⟩, hp, hfast⟩ := List.any_eq_true.mp hany
      obtain ⟨hd, hp1, hp2⟩ := mem_zip_map_dp hp
      obtain ⟨h1', h2', h3'⟩ := candDsFull_ok hd
      rw [hp1, hp2] at hfast
      have := checkFastESplit_sound free hu deg (by omega) (by omega) (by omega) rfl np (by omega) er (by omega) safe h1' h2' h3' le_rfl le_rfl low prev term hfast
      omega
  have he_hard2 : e ∈ hardEs.filter fun e' =>
      !((full0.any fun p => checkFastEBk r k p.1 e' e' p.2) ||
        (decide (3 ≤ k) && (full0.zip full1).any fun pq => checkFastESplit r k pq.1.1 e' e' pq.1.2 pq.2.2)) := by
    rw [List.mem_filter]
    exact ⟨he_hard, by rw [Bool.eq_false_iff.mpr hkill1]; rfl⟩
  set hardEs2 := hardEs.filter fun e' =>
      !((full0.any fun p => checkFastEBk r k p.1 e' e' p.2) ||
        (decide (3 ≤ k) && (full0.zip full1).any fun pq => checkFastESplit r k pq.1.1 e' e' pq.1.2 pq.2.2))
  have hne_hard2 : hardEs2.isEmpty = false := by
    cases h : hardEs2 with
    | nil => rw [h] at he_hard2; simp at he_hard2
    | cons _ _ => rfl
  rw [hne_hard2] at hk_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hk_ok
  have he_ok := List.all_eq_true.mp hk_ok e he_hard2
  have hN_ok := List.all_eq_true.mp he_ok (N - (if k ≤ 1 then r + e else 1))
    (List.mem_range.mpr (by omega))
  rw [show (if k ≤ 1 then r + e else 1) + (N - (if k ≤ 1 then r + e else 1)) = N by omega] at hN_ok
  rcases Bool.or_eq_true_iff.mp hN_ok with hdir | hdrop
  · rcases Bool.or_eq_true_iff.mp hdir with h12 | h0
    · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
      · obtain ⟨hk1b, hchk⟩ := Bool.and_eq_true_iff.mp h1
        have hk1' : 1 < k := of_decide_eq_true hk1b
        have hfull1_eq : full1 = ds.map fun d => (d, dpArrN q r d (q - (k - 1)) k) := by
          dsimp only [full1]; exact ite_eq_left hk1'
        rw [hfull1_eq] at hchk
        have := checkTableLazy_sound free hu deg (by omega) (by omega) (by omega) rfl np (by omega) er safe (fun _ hd => candDsFull_ok hd) low prev term hchk
        omega
      · obtain ⟨hk2b, hchk⟩ := Bool.and_eq_true_iff.mp h2
        have hk2' : 2 < k := of_decide_eq_true hk2b
        rw [ite_eq_left hk2'] at hchk
        have := checkTableLazy_sound free hu deg (by omega) (by omega) (by omega) rfl np (by omega) er safe (fun _ hd => candDsFull_ok hd) low prev term hchk
        omega
    · have := checkTableLazy_sound free hu deg (by omega) (by omega) (by omega) rfl np (by omega) er safe (fun _ hd => candDsFull_ok hd) low prev term h0
      omega
  · have hgood := checkDropZeroN_sound free hu deg r10 rq1 strip hhalf root rfl np (by omega)
      er (by omega) low prev term hdrop
    omega

/-! ### 5. Exact 37-cell open frontier theorems (assembling `kn_PairBoostV2Certs`) -/

/-- **Exact 37-cell above-the-diagonal frontier theorem (`ch_of_not_open37`):**
For EVERY `q, r` with `r ≤ q`, if `(q, r)` is not one of the 37 open cells in `isOpen37`,
then `CHdegAt q r` holds! -/
theorem ch_of_not_open37 {q r : ℕ} (rq : r ≤ q) (hnot : isOpen37 q r = false) : CHdegAt q r := by
  by_contra hbad
  obtain ⟨hr79, hq9, hstrip, hncube⟩ := strip_frontier_80 rq hbad
  have hcube_le : q ^ 3 ≤ 80 * r ^ 2 := by omega
  have hr6 : 6 ≤ r := by omega
  by_cases hr6eq : r = 6
  · subst hr6eq
    have hq6 : q = 6 := by omega
    subst hq6
    apply hbad
    intro D W ne deg free
    have h37 := LeanCH.BR.BRq6.card_ge_thirty_seven free deg ne
    omega
  have hr7 : 7 ≤ r := by omega
  by_cases hexc : excursion16Cells.contains (q, r) = true
  · have hmem : (q, r) ∈ excursion16Cells := List.contains_iff_mem.mp hexc
    have hok := List.all_eq_true.mp cert_excursion_16 (q, r) hmem
    have hprops : 10 ≤ r ∧ r + 1 ≤ q ∧ q ≤ 2 * r - 6 := by
      unfold excursion16Cells at hmem
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact hbad (ch_of_checkExcursionCellN hprops.1 hprops.2.1 hprops.2.2 hok)
  · have hexc_f : excursion16Cells.contains (q, r) = false := Bool.eq_false_iff.mpr hexc
    have extract {rLo rHi : ℕ} (hcert : checkDirectRangeN rLo rHi = true)
        (hlo : rLo ≤ r) (hhi : r < rHi) : checkDirectCellN q r = true := by
      unfold checkDirectRangeN at hcert
      have hi := List.all_eq_true.mp hcert (r - rLo) (List.mem_range.mpr (by omega))
      rw [show rLo + (r - rLo) = r by omega] at hi
      have hj := List.all_eq_true.mp hi (q - r) (List.mem_range.mpr (by omega))
      rw [show r + (q - r) = q by omega] at hj
      have hcond : (decide (q + 6 ≤ 2 * r) && decide (q ^ 3 ≤ 80 * r ^ 2)) = true := by
        simp [hstrip, hcube_le]
      dsimp only at hj
      rw [hcond] at hj
      simpa only [↓reduceIte, hnot, hexc_f, Bool.or_self, Bool.false_eq_true] using hj
    have hok : checkDirectCellN q r = true := by
      by_cases h35 : r < 35
      · exact extract cert_direct_7_35 hr7 h35
      by_cases h50 : r < 50
      · exact extract cert_direct_35_50 (by omega) h50
      by_cases h65 : r < 65
      · exact extract cert_direct_50_65 (by omega) h65
      · exact extract cert_direct_65_80 (by omega) (by omega)
    exact hbad (ch_of_checkDirectCellN (by omega) rq (by omega) hok)

/-- **Degree at least 43 (slashing `232 → 80 → 43`):**
`CHdegAt q r` holds for all `43 ≤ r` and all `r ≤ q` (`n ≥ r² - r + 1`). -/
theorem ch_from_43 {q r : ℕ} (hr : 43 ≤ r) (rq : r ≤ q) : CHdegAt q r := by
  apply ch_of_not_open37 rq
  cases h : isOpen37 q r with
  | false => rfl
  | true =>
    unfold isOpen37 PairBoostV2Certs.isOpen37 at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    omega

/-- **Every degree, 2 above the diagonal (slashing `32 → 10 → 2`):**
`CHdegAt q r` holds for all `r + 2 ≤ q` (`n ≥ r² + r + 1`) and ALL `r ≥ 1`! -/
theorem ch_above_diagonal_2 {q r : ℕ} (gap : r + 2 ≤ q) : CHdegAt q r := by
  apply ch_of_not_open37 (by omega)
  cases h : isOpen37 q r with
  | false => rfl
  | true =>
    unfold isOpen37 PairBoostV2Certs.isOpen37 at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    omega

/-- **Cubic pair-count region with constant `43` (slashing `231 → 80 → 43`):**
`CHdegAt q r` holds for all `r ≤ q` with `43 * r² < q³`. -/
theorem ch_cubic_43 {q r : ℕ} (rq : r ≤ q) (cube : 43 * r ^ 2 < q ^ 3) : CHdegAt q r := by
  apply ch_of_not_open37 rq
  cases h : isOpen37 q r with
  | false => rfl
  | true =>
    unfold isOpen37 PairBoostV2Certs.isOpen37 at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨hqeq, hr⟩ | ⟨hqeq, hr⟩
    · rw [hqeq] at cube
      have hle : r ≤ 42 := by omega
      have h1 : r ^ 3 ≤ 42 * r ^ 2 := by nlinarith [sq_nonneg r]
      omega
    · rw [hqeq] at cube
      have hle : r ≤ 35 := by omega
      have hr19 : 19 ≤ r := by omega
      have h3 : (r + 1) ^ 3 ≤ 43 * r ^ 2 := by nlinarith [sq_nonneg r]
      omega

/-- **Exact 37-cell strip frontier (`strip_frontier_43`):**
Across ALL `r ≥ 1, q ≥ r`, only `37` `(q, r)` cells remain open (`28` on `q = r`, `9` on `q = r + 1`),
closing `4,951 / 4,988` cells (`99.26%`) and `512,611 / 513,574` orders (`99.81%`) for `r ≥ 10`! -/
theorem strip_frontier_43 {q r : ℕ} (rq : r ≤ q) (bad : ¬ CHdegAt q r) :
    isOpen37 q r = true := by
  cases h : isOpen37 q r with
  | true => rfl
  | false => exact absurd (ch_of_not_open37 rq h) bad

end LeanCH.Kernel.PairBoostV2
