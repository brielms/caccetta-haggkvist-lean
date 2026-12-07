import checkpoints.subdiagonal.ParabolaCollarRelV
import checkpoints.subdiagonal.TiltedBallWalkQ2

/-!
# Uniform Subdiagonal Engine (`Δ ≥ 1`) & Second-Subdiagonal Closure (`65 ≤ q`)
(`checkpoints/subdiagonal/UniformSubdiagDelta.lean`)

Provides the zero-table, completely uniform subdiagonal induction engine for general `1 ≤ Δ ≤ q`
and closes the unconditional non-bi-regular second subdiagonal `CHdegAt q (q + 2)` for ALL `65 ≤ q`:

1. **Tool A — General-`Δ` Minimal Fans & 6-Line Sharp Sink-SCC Peeling (`1 ≤ Δ ≤ q`):**
   - `IsMinFanDelta` / `HasMinFanDelta`, equivalence `hasMinFanDelta_two_iff` at `Δ = 2`,
     and `exists_minFanDelta_of_closed_sinkFree`.
   - `closed_shell_retained_budget_of_no_minFanDelta`: at `loss = 0` (`q < |N| ≤ q + Δ`,
     `¬ HasMinFanDelta D V q Δ N T`), peeling a minimal `M`-out-closed subset (sink SCC) `K ⊆ M`
     and applying `MinFan2.sc_qfree_outdeg_le_delta` yields exact total retained cross-arc budget
     `∑ z ∈ S, (outN D (N \ S) z).card ≤ Δ * (Δ + 1) / 2` (`≤ 3` at `Δ = 2`, `≤ 6` at `Δ = 3`).
2. **Tool B — Symmetric `SuperRelV` Double Counting & Low-Depth Kill (`noMinFanDelta`):**
   - `billDelta`, `deltaDeltaR`, `deltaMaxDeltaR`, `gSuperDelta`,
     `closed_layer_super_relV_sum_noMinFanDelta`, and `low_depth_noMinFanDelta_layer_step`.
3. **Exact Abel Residual & Uniform Parameterized `RootStratifiedDelta` (`1 ≤ Δ`, `65 ≤ q`, `57 + 4 * Δ ≤ q`):**
   - `rootStratDelta_abel_rhs` proves the exact `D_k`-negative Abel residual
     `≤ r * k * (r + k - 2 + 2 * e) + x * (x - 1) + 2 * (|N| - r) * x`.
   - Combining Stage-1 (`d₁ = q / 4`) + exact-denominator `Φ`-parabola (`D_xy = 2 * (d₁ - 1)`) for
     `e = 0` and Case B1, with `r₃`-free `d₂ = q / 3` `Φ`-parabola for Cases B2 and C,
     `rootStratDelta_floor` closes the entire uniform linear cone `1 ≤ Δ ∧ 65 ≤ q ∧ 57 + 4 * Δ ≤ q`
     with ZERO `q`-by-`q` lookup tables.
4. **Headline Unconditional Second-Subdiagonal Theorem (`65 ≤ q`):**
   - Instantiating `rootStratDelta_floor` at `Δ = 2` with `ParabolaCollarRelV.subdiag_lin_collar_floor_q2_ge_65`
     and feeding into `TiltedBallWalkQ2.ballWalk_tilted_q2_odd` / `ballWalk_tilted_q2_even` yields
     `chdegAt_subdiag2_ge_65 : ∀ {q : ℕ}, 65 ≤ q → CHdegAt q (q + 2)`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. General-`Δ` Minimal Fans & Sharp Sink-SCC Peeling (`1 ≤ Δ ≤ q`) -/

/-- A minimal `Δ`-collar fan `(N', T)` inside `(D, V)`: a strongly connected `q`-free subset `N' ⊆ V`
of size `q + 1 ≤ |N'| ≤ q + Δ`, disjoint from `T ⊆ V` (`|T| = q + Δ - 1`), with `outN D V z ⊆ N' ∪ T`. -/
def IsMinFanDelta (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ) (N' T : Finset ℕ) : Prop :=
  N' ⊆ V ∧ T ⊆ V ∧ Disjoint N' T ∧
  q + 1 ≤ N'.card ∧ N'.card ≤ q + Δ ∧ T.card = q + Δ - 1 ∧
  (∀ x ∈ N', ∀ y ∈ N', ∃ m, Walk D N' x y m) ∧
  (∀ z ∈ N', outN D V z ⊆ N' ∪ T)

/-- Layer pair `(N, T)` contains a minimal `Δ`-collar fan `N' ⊆ N`. -/
def HasMinFanDelta (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ) (N T : Finset ℕ) : Prop :=
  ∃ N' ⊆ N, IsMinFanDelta D V q Δ N' T

/-- At `Δ = 2`, `IsMinFanDelta` coincides identically with `IsMinFan2`. -/
theorem isMinFanDelta_two_iff {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} {N' T : Finset ℕ} :
    IsMinFanDelta D V q 2 N' T ↔ IsMinFan2 D V q N' T := by
  unfold IsMinFanDelta IsMinFan2
  have h : q + 2 - 1 = q + 1 := by omega
  rw [h]

/-- At `Δ = 2`, `HasMinFanDelta` coincides identically with `HasMinFan2`. -/
theorem hasMinFanDelta_two_iff {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} {N T : Finset ℕ} :
    HasMinFanDelta D V q 2 N T ↔ HasMinFan2 D V q N T := by
  unfold HasMinFanDelta HasMinFan2
  constructor
  · rintro ⟨N', hsub, hfan⟩; exact ⟨N', hsub, isMinFanDelta_two_iff.mp hfan⟩
  · rintro ⟨N', hsub, hfan⟩; exact ⟨N', hsub, isMinFanDelta_two_iff.mpr hfan⟩

/-- Any nonempty closed sink-free subset `M ⊆ V` of size `≤ q + Δ` (`1 ≤ Δ ≤ q`) facing `T ⊆ V`
of size `≤ q + Δ - 1` in a `q`-free `(q + Δ)`-min-out-degree host contains a minimal `Δ`-fan `N' ⊆ M`. -/
theorem exists_minFanDelta_of_closed_sinkFree {D : CH.Digraph} {V M T : Finset ℕ} {q Δ : ℕ}
    (hq2 : 2 ≤ q) (hΔq : Δ ≤ q) (free : QFree D V q)
    (hMV : M ⊆ V) (hTV : T ⊆ V) (hMT : Disjoint M T)
    (hMne : M.Nonempty) (hMle : M.card ≤ q + Δ) (hTle : T.card ≤ q + Δ - 1)
    (hnosink : ∀ z ∈ M, 1 ≤ (outN D M z).card)
    (hclosed : ∀ z ∈ M, outN D V z ⊆ M ∪ T)
    (hdeg : ∀ z ∈ M, q + Δ ≤ (outN D V z).card) :
    HasMinFanDelta D V q Δ M T := by
  classical
  let fam := M.powerset.filter (fun A => A.Nonempty ∧ ∀ z ∈ A, outN D M z ⊆ A)
  have hMfam : M ∈ fam := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hMne, fun _ _ => outN_subset⟩
  obtain ⟨N', hN'fam, hN'min⟩ := exists_min_image fam Finset.card ⟨M, hMfam⟩
  obtain ⟨hN'pow, hN'ne, hN'cl⟩ := mem_filter.mp hN'fam
  have hN'sub : N' ⊆ M := mem_powerset.mp hN'pow
  have hN'V : N' ⊆ V := hN'sub.trans hMV
  have hN'T : Disjoint N' T := hMT.mono_left hN'sub
  have hN'sinkFree : ∀ z ∈ N', 1 ≤ (outN D N' z).card := by
    intro z hz
    have hsub : outN D M z ⊆ outN D N' z := fun y hy =>
      mem_outN.mpr ⟨hN'cl z hz hy, (mem_outN.mp hy).2⟩
    exact (hnosink z (hN'sub hz)).trans (card_le_card hsub)
  have hN'ge : q + 1 ≤ N'.card := by
    by_contra hlt
    obtain ⟨s, hs, hsink⟩ := exists_sink (free.mono_set hN'V) hN'ne (by omega : N'.card ≤ q)
    obtain ⟨y, hy⟩ := card_pos.mp (hN'sinkFree s hs)
    exact hsink y (mem_outN.mp hy).1 (mem_outN.mp hy).2
  have hN'le : N'.card ≤ q + Δ := (card_le_card hN'sub).trans hMle
  have hN'sc : ∀ x ∈ N', ∀ y ∈ N', ∃ m, Walk D N' x y m := by
    intro x hx
    let R := N'.filter (fun y => ∃ m, Walk D N' x y m)
    have hRsub : R ⊆ N' := filter_subset _ _
    have hRne : R.Nonempty := ⟨x, mem_filter.mpr ⟨hx, 0, .refl x⟩⟩
    have hRcl : ∀ z ∈ R, outN D M z ⊆ R := by
      intro z hz y hy
      obtain ⟨hzN', m, wk⟩ := mem_filter.mp hz
      have hyN' : y ∈ N' := hN'cl z hzN' hy
      exact mem_filter.mpr ⟨hyN', m + 1, wk.snoc hyN' (mem_outN.mp hy).2⟩
    have hRfam : R ∈ fam := mem_filter.mpr ⟨mem_powerset.mpr (hRsub.trans hN'sub), hRne, hRcl⟩
    have hReq : R = N' := eq_of_subset_of_card_le hRsub (hN'min R hRfam)
    intro y hy
    rw [← hReq] at hy
    exact (mem_filter.mp hy).2
  have hN'outV : ∀ z ∈ N', outN D V z ⊆ N' ∪ T := by
    intro z hz y hy
    rcases mem_union.mp (hclosed z (hN'sub hz) hy) with hyM | hyT
    · exact mem_union_left _ (hN'cl z hz (mem_outN.mpr ⟨hyM, (mem_outN.mp hy).2⟩))
    · exact mem_union_right _ hyT
  have hTcard : T.card = q + Δ - 1 := by
    have hex1 : ∃ z0 ∈ N', (outN D N' z0).card ≤ 1 := by
      by_contra! hall
      have hbig := above_diagonal_all (q := q) (r := 2) hq2 D N' hN'ne
        (fun v hv => Nat.succ_le_of_lt (hall v hv)) (free.mono_set hN'V)
      omega
    obtain ⟨z0, hz0, hz0_le1⟩ := hex1
    have hsplit : outN D V z0 ⊆ outN D N' z0 ∪ T := by
      intro y hy
      rcases mem_union.mp (hN'outV z0 hz0 hy) with hyN' | hyT
      · exact mem_union_left _ (mem_outN.mpr ⟨hyN', (mem_outN.mp hy).2⟩)
      · exact mem_union_right _ hyT
    have hc := (hdeg z0 (hN'sub hz0)).trans ((card_le_card hsplit).trans (card_union_le _ _))
    omega
  exact ⟨N', hN'sub, hN'V, hTV, hN'T, hN'ge, hN'le, hTcard, hN'sc, hN'outV⟩

/-- Triangular cross-arc budget `((m - q) * (m - q + 1)) / 2` for sink-SCC greedy peeling. -/
private def triBudget (q m : ℕ) : ℕ :=
  (m - q) * (m - q + 1) / 2

private theorem triBudget_mono {q m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    triBudget q m₁ ≤ triBudget q m₂ :=
  Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))

private theorem triBudget_step {q m : ℕ} (hqm : q < m) :
    triBudget q (m - 1) + (m - q) = triBudget q m := by
  unfold triBudget
  set j := m - q
  have hj1 : 1 ≤ j := by dsimp only [j]; omega
  have hm1 : m - 1 - q = j - 1 := by dsimp only [j]; omega
  have hm2 : j - 1 + 1 = j := by omega
  rw [hm1, hm2]
  have hid : (j - 1) * j + 2 * j = j * (j + 1) := by
    cases j with
    | zero => omega
    | succ j' => simp only [Nat.add_sub_cancel]; ring
  rw [← hid, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- **Tool A — Sharp Sink-SCC Greedy Peeling for General `1 ≤ Δ ≤ q`:**
For any `r = q + Δ` closed shell `(U, N, T)` facing `T` with `|T| + loss < q + Δ` and
`¬ HasMinFanDelta D V q Δ N T`:
- If `(N.card - 1) / q ≤ loss`: delegates directly to `closed_shell_retained_budget_le_sq`.
- If `loss = 0` and `q < N.card ≤ q + Δ`: at each step, pick a minimal nonempty `M`-out-closed
  subset (sink SCC) `K ⊆ M = N \ S`. If `|K| ≤ q`, `q`-freeness gives a sink of `M` (`0` cross-arcs).
  If `q + 1 ≤ |K| ≤ |M|`, `¬ HasMinFanDelta` forces some `w ∈ K` with an arc into `U ∪ S`, and
  `sc_qfree_outdeg_le_delta` caps its `M`-out-degree by `|K| - q ≤ |M| - q`, summing across all
  steps to at most `triBudget q N.card ≤ Δ * (Δ + 1) / 2` (`≤ 3` at `Δ = 2`, `≤ 6` at `Δ = 3`)! -/
theorem closed_shell_retained_budget_of_no_minFanDelta
    {D : CH.Digraph} {V U N T : Finset ℕ} {q Δ d h loss : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hΔq : Δ ≤ q)
    (nv : N ⊆ V) (tv : T ⊆ V) (un : Disjoint U N) (nt : Disjoint N T)
    (closedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N)
    (closedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T)
    (degU : ∀ v ∈ U, q + Δ ≤ (outN D V v).card)
    (degN : ∀ z ∈ N, q + Δ ≤ (outN D V z).card)
    (noMinFan : ¬ HasMinFanDelta D V q Δ N T)
    (nq : N.card ≤ q * q) (hsize : h ≤ N.card) (width : N.card - h + d ≤ q + Δ)
    (hsafe_or : (N.card - 1) / q ≤ loss ∨ (loss = 0 ∧ N.card ≤ q + Δ))
    (d1 : 1 ≤ d) (short : T.card + loss < q + Δ) :
    ∃ S ⊆ N, S.card = h ∧
      (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
      (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
        U.card + h + h * (d - (loss + 1)) +
          (if loss = 0 ∧ q < N.card then Δ * (Δ + 1) / 2
           else peelCap q N.card - peelCap q (N.card - h)) := by
  classical
  have hsafe_branch : (N.card - 1) / q ≤ loss →
      ∃ S ⊆ N, S.card = h ∧
        (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
        (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
          U.card + h + h * (d - (loss + 1)) +
            (if loss = 0 ∧ q < N.card then Δ * (Δ + 1) / 2
             else peelCap q N.card - peelCap q (N.card - h)) := by
    intro hsafe
    have hnot0 : ¬ (loss = 0 ∧ q < N.card) := by
      rintro ⟨h0, hqN⟩
      have hdiv1 : 1 ≤ (N.card - 1) / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    rw [ite_eq_right hnot0]
    exact closed_shell_retained_budget_le_sq free (by omega) nv un closedU closedN degU degN
      nq hsize (by omega) hsafe d1 short
  rcases hsafe_or with hsafe | ⟨hloss0, hNle⟩
  · exact hsafe_branch hsafe
  · by_cases hNq : N.card ≤ q
    · refine hsafe_branch ?_
      rw [Nat.div_eq_of_lt (by omega)]; omega
    · subst hloss0
      have hqN : q < N.card := by omega
      have hTle : T.card ≤ q + Δ - 1 := by omega
      -- Inductive Sink-SCC greedy peeling: at step `i`, retained cross-arc sum ≤ `triBudget q N.card - triBudget q (N.card - i)`.
      have hgreedy : ∀ i ≤ N.card,
          ∃ S ⊆ N, S.card = i ∧
            (∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card) ∧
            (∑ z ∈ S, (outN D (N \ S) z).card) ≤ triBudget q N.card - triBudget q (N.card - i) := by
        intro i
        induction i with
        | zero =>
          intro _
          refine ⟨∅, empty_subset N, card_empty, fun _ h => absurd h (notMem_empty _), ?_⟩
          simp
        | succ i ih =>
          intro hiN
          obtain ⟨S, hSN, hScard, hSpos, hScross⟩ := ih (by omega)
          let M := N \ S
          have hMsub : M ⊆ N := sdiff_subset
          have hMV : M ⊆ V := hMsub.trans nv
          have hMcard : M.card = N.card - i := by
            have := card_sdiff_add_card_eq_card hSN; dsimp only [M]; omega
          have hMne : M.Nonempty := card_pos.mp (by omega)
          -- Pick a minimal nonempty `M`-out-closed subset (sink SCC) `K ⊆ M`!
          let fam := M.powerset.filter (fun A => A.Nonempty ∧ ∀ z ∈ A, outN D M z ⊆ A)
          have hMfam : M ∈ fam := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hMne, fun _ _ => outN_subset⟩
          obtain ⟨K, hKfam, hKmin⟩ := exists_min_image fam Finset.card ⟨M, hMfam⟩
          obtain ⟨hKpow, hKne, hKcl⟩ := mem_filter.mp hKfam
          have hKsub : K ⊆ M := mem_powerset.mp hKpow
          have hKV : K ⊆ V := hKsub.trans hMV
          have hKcard_le : K.card ≤ M.card := card_le_card hKsub
          -- Produce `w ∈ K ⊆ M` with `1 ≤ |outN D (U ∪ S) w|` and `(outN D (M.erase w) w).card ≤ M.card - q`!
          have hstep : ∃ w ∈ M, 1 ≤ (outN D (U ∪ S) w).card ∧
              (outN D (M.erase w) w).card ≤ (if q < M.card then M.card - q else 0) := by
            by_cases hKq : K.card ≤ q
            · obtain ⟨w, hwK, hwsink⟩ := exists_sink (free.mono_set hKV) hKne hKq
              have hwM : w ∈ M := hKsub hwK
              have hwM0 : (outN D M w).card = 0 := by
                by_contra hpos
                obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (outN D M w).card)
                exact hwsink y (hKcl w hwK hy) (mem_outN.mp hy).2
              have hw_to_US : 1 ≤ (outN D (U ∪ S) w).card := by
                have hsplit : outN D V w ⊆ outN D (U ∪ S) w ∪ (outN D M w ∪ T) := by
                  intro y hy
                  rcases mem_union.mp (closedN w (hMsub hwM) hy) with hun | hyT
                  · rcases mem_union.mp hun with hyU | hyN
                    · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ hyU, (mem_outN.mp hy).2⟩)
                    · by_cases hyS : y ∈ S
                      · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ hyS, (mem_outN.mp hy).2⟩)
                      · exact mem_union_right _ (mem_union_left _
                          (mem_outN.mpr ⟨mem_sdiff.mpr ⟨hyN, hyS⟩, (mem_outN.mp hy).2⟩))
                  · exact mem_union_right _ (mem_union_right _ hyT)
                have hc1 := (degN w (hMsub hwM)).trans ((card_le_card hsplit).trans (card_union_le _ _))
                have hc2 := card_union_le (outN D M w) T
                omega
              have hrem0 : (outN D (M.erase w) w).card = 0 := by
                have hsub : outN D (M.erase w) w ⊆ outN D M w := fun y hy =>
                  mem_outN.mpr ⟨mem_of_mem_erase (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
                have := card_le_card hsub; omega
              exact ⟨w, hwM, hw_to_US, by omega⟩
            · have hKgtq : q < K.card := by omega
              have hMgtq : q < M.card := by omega
              -- `K` is strongly connected by minimality in `fam`!
              have hKsc : ∀ x ∈ K, ∀ y ∈ K, ∃ m, Walk D K x y m := by
                intro x hx
                let R := K.filter (fun y => ∃ m, Walk D K x y m)
                have hRsub : R ⊆ K := filter_subset _ _
                have hRne : R.Nonempty := ⟨x, mem_filter.mpr ⟨hx, 0, .refl x⟩⟩
                have hRcl : ∀ z ∈ R, outN D M z ⊆ R := by
                  intro z hz y hy
                  obtain ⟨hzK, m, wk⟩ := mem_filter.mp hz
                  have hyK : y ∈ K := hKcl z hzK hy
                  exact mem_filter.mpr ⟨hyK, m + 1, wk.snoc hyK (mem_outN.mp hy).2⟩
                have hRfam : R ∈ fam := mem_filter.mpr ⟨mem_powerset.mpr (hRsub.trans hKsub), hRne, hRcl⟩
                have hReq : R = K := eq_of_subset_of_card_le hRsub (hKmin R hRfam)
                intro y hy; rw [← hReq] at hy; exact (mem_filter.mp hy).2
              -- `¬ HasMinFanDelta` forces some `w ∈ K` with an arc into `U ∪ S`!
              have htoUS : ∃ w ∈ K, 1 ≤ (outN D (U ∪ S) w).card := by
                by_contra! hall0
                have hclK : ∀ z ∈ K, outN D V z ⊆ K ∪ T := by
                  intro z hz y hy
                  rcases mem_union.mp (closedN z (hMsub (hKsub hz)) hy) with hun | hyT
                  · rcases mem_union.mp hun with hyU | hyN
                    · have : y ∈ outN D (U ∪ S) z := mem_outN.mpr ⟨mem_union_left _ hyU, (mem_outN.mp hy).2⟩
                      have := card_pos.mpr ⟨y, this⟩; have := hall0 z hz; omega
                    · by_cases hyS : y ∈ S
                      · have : y ∈ outN D (U ∪ S) z := mem_outN.mpr ⟨mem_union_right _ hyS, (mem_outN.mp hy).2⟩
                        have := card_pos.mpr ⟨y, this⟩; have := hall0 z hz; omega
                      · exact mem_union_left _ (hKcl z hz (mem_outN.mpr ⟨mem_sdiff.mpr ⟨hyN, hyS⟩, (mem_outN.mp hy).2⟩))
                  · exact mem_union_right _ hyT
                have hTcard : T.card = q + Δ - 1 := by
                  have hex1 : ∃ z0 ∈ K, (outN D K z0).card ≤ 1 := by
                    by_contra! hall
                    have hbig := above_diagonal_all (q := q) (r := 2) hq2 D K hKne
                      (fun v hv => Nat.succ_le_of_lt (hall v hv)) (free.mono_set hKV)
                    omega
                  obtain ⟨z0, hz0, hz0_le1⟩ := hex1
                  have hsplit : outN D V z0 ⊆ outN D K z0 ∪ T := by
                    intro y hy
                    rcases mem_union.mp (hclK z0 hz0 hy) with hyK | hyT
                    · exact mem_union_left _ (mem_outN.mpr ⟨hyK, (mem_outN.mp hy).2⟩)
                    · exact mem_union_right _ hyT
                  have hc := (degN z0 (hMsub (hKsub hz0))).trans ((card_le_card hsplit).trans (card_union_le _ _))
                  exact le_antisymm hTle (Nat.sub_le_of_le_add (by linarith only [hc, hz0_le1]))
                exact noMinFan ⟨K, hKsub.trans hMsub, hKV, tv, nt.mono_left (hKsub.trans hMsub),
                  by omega, by omega, hTcard, hKsc, hclK⟩
              obtain ⟨w, hwK, hwUS⟩ := htoUS
              have hwM : w ∈ M := hKsub hwK
              have hdegK := sc_qfree_outdeg_le_delta (q := q) (Δ := K.card - q) (by omega)
                (free.mono_set hKV) (by omega) (by omega) hKsc hwK
              have hrem : (outN D (M.erase w) w).card ≤ K.card - q := by
                have hsub : outN D (M.erase w) w ⊆ outN D K w := fun y hy =>
                  mem_outN.mpr ⟨hKcl w hwK (mem_outN.mpr ⟨mem_of_mem_erase (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩),
                    (mem_outN.mp hy).2⟩
                exact (card_le_card hsub).trans hdegK
              refine ⟨w, hwM, hwUS, ?_⟩
              rw [ite_eq_left hMgtq]; omega
          obtain ⟨w, hwM, hwUS, hwRem⟩ := hstep
          have hwN : w ∈ N := hMsub hwM
          have hwNotS : w ∉ S := (mem_sdiff.mp hwM).2
          let S' := insert w S
          have hS'N : S' ⊆ N := insert_subset hwN hSN
          have hS'card : S'.card = i + 1 := by rw [card_insert_of_notMem hwNotS, hScard]
          have hS'pos : ∀ z ∈ S', 1 ≤ (outN D (U ∪ S') z).card := by
            intro z hz
            have hsub : outN D (U ∪ S) z ⊆ outN D (U ∪ S') z := fun y hy =>
              mem_outN.mpr ⟨by
                rcases mem_union.mp (mem_outN.mp hy).1 with hyU | hyS
                · exact mem_union_left _ hyU
                · exact mem_union_right _ (mem_insert_of_mem hyS), (mem_outN.mp hy).2⟩
            rcases mem_insert.mp hz with rfl | hzS
            · exact hwUS.trans (card_le_card hsub)
            · exact (hSpos z hzS).trans (card_le_card hsub)
          have hrem_eq : N \ S' = M.erase w := by
            ext y; simp only [S', M, mem_sdiff, mem_insert, mem_erase]; tauto
          have hS'cross : (∑ z ∈ S', (outN D (N \ S') z).card) ≤
              triBudget q N.card - triBudget q (N.card - (i + 1)) := by
            change (∑ z ∈ insert w S, (outN D (N \ S') z).card) ≤ _
            rw [sum_insert hwNotS, hrem_eq]
            have hmono_S : ∑ z ∈ S, (outN D (M.erase w) z).card ≤ ∑ z ∈ S, (outN D (N \ S) z).card :=
              sum_le_sum fun z _ => card_le_card fun y hy =>
                mem_outN.mpr ⟨mem_of_mem_erase (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
            have htri_le : triBudget q (N.card - i) ≤ triBudget q N.card := triBudget_mono (Nat.sub_le _ _)
            by_cases hMgtq : q < M.card
            · rw [ite_eq_left hMgtq] at hwRem
              have hstep_tri := triBudget_step (q := q) (m := N.card - i) (by omega)
              have hsub_eq : N.card - i - 1 = N.card - (i + 1) := by omega
              rw [hsub_eq] at hstep_tri
              omega
            · rw [ite_eq_right hMgtq] at hwRem
              have htri_mono2 : triBudget q (N.card - (i + 1)) ≤ triBudget q (N.card - i) :=
                triBudget_mono (by omega)
              omega
          exact ⟨S', hS'N, hS'card, hS'pos, hS'cross⟩
      obtain ⟨S, hSN, hScard, hSpos, hScross⟩ := hgreedy h hsize
      have htotal : (∑ z ∈ S, (outN D (N \ S) z).card) ≤ Δ * (Δ + 1) / 2 := by
        have h1 : triBudget q N.card ≤ triBudget q (q + Δ) := triBudget_mono hNle
        have h2 : triBudget q (q + Δ) = Δ * (Δ + 1) / 2 := by
          unfold triBudget; rw [Nat.add_sub_cancel_left]
        omega
      have ds : Disjoint U S := un.mono_right hSN
      have core : ∀ v ∈ U, d ≤ (outN D (U ∪ S) v).card := by
        intro v vu
        have hsub : outN D V v \ (N \ S) ⊆ outN D (U ∪ S) v := by
          intro x hx
          obtain ⟨xa, xmiss⟩ := mem_sdiff.mp hx
          refine mem_outN.mpr ⟨?_, (mem_outN.mp xa).2⟩
          rcases mem_union.mp (closedU v vu xa) with a | a
          · exact mem_union_left _ a
          · by_cases xs : x ∈ S
            · exact mem_union_right _ xs
            · exact (xmiss (mem_sdiff.mpr ⟨a, xs⟩)).elim
        have hcap := card_le_card hsub
        have partition := card_le_card_sdiff_add_card (s := outN D V v) (t := N \ S)
        have size := card_sdiff_add_card_eq_card hSN
        have hNS : (N \ S).card = N.card - h := Nat.eq_sub_of_add_eq (hScard ▸ size)
        have hdv := degU v vu
        linarith only [width, hdv, partition, hcap, hNS]
      have keep : ∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card + (outN D (N \ S) z).card := by
        intro z zs
        have splitHeads : outN D V z ⊆ (outN D (U ∪ S) z ∪ outN D (N \ S) z) ∪ T := by
          intro x hx
          rcases mem_union.mp (closedN z (hSN zs) hx) with a | xt
          · apply mem_union_left
            rcases mem_union.mp a with xu | xn
            · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ xu, (mem_outN.mp hx).2⟩)
            · by_cases xs : x ∈ S
              · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ xs, (mem_outN.mp hx).2⟩)
              · exact mem_union_right _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨xn, xs⟩, (mem_outN.mp hx).2⟩)
          · exact mem_union_right _ xt
        have lc := (card_le_card splitHeads).trans (card_union_le _ _)
        have uc := card_union_le (outN D (U ∪ S) z) (outN D (N \ S) z)
        have := degN z (hSN zs); omega
      have pos : ∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card := by
        intro v hv
        rcases mem_union.mp hv with vu | vs
        · exact d1.trans (core v vu)
        · exact hSpos v vs
      have zero : ∑ z ∈ U, (d - (outN D (U ∪ S) z).card) = 0 :=
        sum_eq_zero fun z hz => Nat.sub_eq_zero_of_le (core z hz)
      have costs : (∑ z ∈ S, (d - (outN D (U ∪ S) z).card)) ≤ h * (d - 1) + Δ * (Δ + 1) / 2 := by
        calc _ ≤ ∑ z ∈ S, (d - 1 + (outN D (N \ S) z).card) :=
              sum_le_sum fun z hz => by have := keep z hz; omega
          _ = h * (d - 1) + ∑ z ∈ S, (outN D (N \ S) z).card := by
              rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), hScard]
          _ ≤ h * (d - 1) + Δ * (Δ + 1) / 2 := Nat.add_le_add_left htotal _
      refine ⟨S, hSN, hScard, pos, ?_⟩
      rw [ite_eq_left ⟨rfl, hqN⟩, card_union_of_disjoint ds, sum_union ds, zero, zero_add, hScard, zero_add]
      omega

/-- Count of minimal `Δ`-collar fan layers `i ∈ [1, s - 1]` in layer system `L`. -/
noncomputable def layerFanDeltaCount (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ)
    (L : ℕ → Finset ℕ) (s : ℕ) : ℕ := by
  classical exact ((Icc 1 (s - 1)).filter (fun i => HasMinFanDelta D V q Δ (L i) (L (i + 1)))).card

theorem layerFanDeltaCount_zero (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ) (L : ℕ → Finset ℕ) :
    layerFanDeltaCount D V q Δ L 0 = 0 := by
  classical simp [layerFanDeltaCount]

theorem layerFanDeltaCount_one (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ) (L : ℕ → Finset ℕ) :
    layerFanDeltaCount D V q Δ L 1 = 0 := by
  classical simp [layerFanDeltaCount]

theorem layerFanDeltaCount_succ_of_fan (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ)
    (L : ℕ → Finset ℕ) {s : ℕ} (hs : 1 ≤ s) (hfan : HasMinFanDelta D V q Δ (L s) (L (s + 1))) :
    layerFanDeltaCount D V q Δ L (s + 1) = layerFanDeltaCount D V q Δ L s + 1 := by
  classical
  unfold layerFanDeltaCount
  rw [Nat.add_sub_cancel]
  have heq : Icc 1 s = insert s (Icc 1 (s - 1)) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  rw [heq, filter_insert, ite_eq_left hfan, card_insert_of_notMem]
  intro hm; have := (mem_Icc.mp (mem_filter.mp hm).1).2; omega

theorem layerFanDeltaCount_succ_of_not_fan (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ)
    (L : ℕ → Finset ℕ) {s : ℕ} (hs : 1 ≤ s) (hno : ¬ HasMinFanDelta D V q Δ (L s) (L (s + 1))) :
    layerFanDeltaCount D V q Δ L (s + 1) = layerFanDeltaCount D V q Δ L s := by
  classical
  unfold layerFanDeltaCount
  rw [Nat.add_sub_cancel]
  have heq : Icc 1 s = insert s (Icc 1 (s - 1)) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  rw [heq, filter_insert, ite_eq_right hno]

theorem layerFanDeltaCount_mono (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ)
    (L : ℕ → Finset ℕ) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    layerFanDeltaCount D V q Δ L s₁ ≤ layerFanDeltaCount D V q Δ L s₂ := by
  classical
  unfold layerFanDeltaCount
  exact card_le_card fun i hi => by
    obtain ⟨hiI, hif⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hiI).1, by have := (mem_Icc.mp hiI).2; omega⟩, hif⟩

theorem layerFanDeltaCount_succ_le (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ)
    (L : ℕ → Finset ℕ) (s : ℕ) :
    layerFanDeltaCount D V q Δ L (s + 1) ≤ layerFanDeltaCount D V q Δ L s + 1 := by
  classical
  cases s with
  | zero => rw [layerFanDeltaCount_one, layerFanDeltaCount_zero]; omega
  | succ s =>
    by_cases hf : HasMinFanDelta D V q Δ (L (s + 1)) (L (s + 2))
    · rw [layerFanDeltaCount_succ_of_fan D V q Δ L (by omega) hf]
    · rw [layerFanDeltaCount_succ_of_not_fan D V q Δ L (by omega) hf]; omega

theorem layerFanDeltaCount_le_pred (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ)
    (L : ℕ → Finset ℕ) (s : ℕ) :
    layerFanDeltaCount D V q Δ L s ≤ s - 1 := by
  classical
  unfold layerFanDeltaCount
  calc _ ≤ (Icc 1 (s - 1)).card := card_le_card (filter_subset _ _)
    _ = s - 1 := by rw [Nat.card_Icc]; omega

/-- At `Δ = 2`, `layerFanDeltaCount` equals `RootStratifiedQ2.layerFan2Count` identically. -/
theorem layerFanDeltaCount_two_eq (D : CH.Digraph) (V : Finset ℕ) (q : ℕ)
    (L : ℕ → Finset ℕ) (s : ℕ) :
    layerFanDeltaCount D V q 2 L s = layerFan2Count D V q L s := by
  classical
  unfold layerFanDeltaCount layerFan2Count
  apply congrArg Finset.card
  ext i; simp only [mem_filter, hasMinFanDelta_two_iff]

/-! ### 2. `billDelta`, Symmetric `SuperRelV` Double-Counting & Low-Depth Kill (`noMinFanDelta`) -/

/-- Exact deficiency completion bill for general `r = q + Δ` under `¬ HasMinFanDelta`, using
the sharp sink-SCC budget `Δ * (Δ + 1) / 2` at `loss = 0 ∧ q < nCard`! -/
def billDelta (q Δ loss nCard d : ℕ) : ℕ :=
  let r := q + Δ
  let h := max 1 (nCard + d - r)
  h + h * (d - (loss + 1)) +
    (if loss = 0 ∧ q < nCard then Δ * (Δ + 1) / 2
     else peelCap q nCard - peelCap q (nCard - h))

/-- Net `dpMonoSubdiag - billDelta` reach gain at radius `R` for `r = q + Δ` and layer `j`. -/
def deltaDeltaR (q Δ k R nCard loss d : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ :=
  dpMonoSubdiag q (q + Δ) d R P (k - j) - billDelta q Δ loss nCard d

/-- Maximum of `deltaDeltaR` over a list `ds` of degrees `d`. -/
def deltaMaxDeltaR (q Δ k R nCard loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  ds.foldl (fun acc d => max acc (deltaDeltaR q Δ k R nCard loss d P j)) 0

/-- Symmetric delta-boosted pair-reach lower bound `gSuperDelta` on BOTH radii `q - b` and `b`
for general `r = q + Δ` under `¬ HasMinFanDelta`! -/
def gSuperDelta (q Δ k b nCard loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  max (ellTrue (q + Δ) k (q - b) nCard loss P j) (deltaMaxDeltaR q Δ k (q - b) nCard loss P ds j) +
    max (ellTrue (q + Δ) k b nCard loss P j) (deltaMaxDeltaR q Δ k b nCard loss P ds j)

theorem deltaMaxDeltaR_le_of_all {q Δ k R nCard loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ} {j m : ℕ}
    (h : ∀ d ∈ ds, deltaDeltaR q Δ k R nCard loss d P j ≤ m) :
    deltaMaxDeltaR q Δ k R nCard loss P ds j ≤ m := by
  unfold deltaMaxDeltaR
  suffices ∀ (acc : ℕ), acc ≤ m →
      ds.foldl (fun a d => max a (deltaDeltaR q Δ k R nCard loss d P j)) acc ≤ m from
    this 0 (Nat.zero_le m)
  induction ds with
  | nil => intro acc ha; exact ha
  | cons d rest ih =>
    intro acc ha
    exact ih (fun d' hd' => h d' (List.mem_cons_of_mem d hd')) _ (max_le ha (h d List.mem_cons_self))

theorem deltaMaxDeltaR_ge_mem {q Δ k R nCard loss d : ℕ} {P : ℕ → ℕ} {ds : List ℕ} {j : ℕ}
    (hd : d ∈ ds) :
    deltaDeltaR q Δ k R nCard loss d P j ≤ deltaMaxDeltaR q Δ k R nCard loss P ds j := by
  unfold deltaMaxDeltaR
  suffices ∀ (acc : ℕ), (d ∈ ds ∨ deltaDeltaR q Δ k R nCard loss d P j ≤ acc) →
      deltaDeltaR q Δ k R nCard loss d P j ≤
        ds.foldl (fun a d' => max a (deltaDeltaR q Δ k R nCard loss d' P j)) acc from
    this 0 (Or.inl hd)
  clear hd
  induction ds with
  | nil =>
    intro acc h
    rcases h with h | h
    · exact absurd h List.not_mem_nil
    · exact h
  | cons d0 rest ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with hm | hle
    · rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inr (le_max_right _ _)
      · exact Or.inl hrest
    · exact Or.inr (hle.trans (le_max_left _ _))

theorem deltaMaxDeltaR_antitone_j {q Δ k R nCard loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    deltaMaxDeltaR q Δ k R nCard loss P ds j₂ ≤ deltaMaxDeltaR q Δ k R nCard loss P ds j₁ := by
  unfold deltaMaxDeltaR
  suffices ∀ (a₁ a₂ : ℕ), a₂ ≤ a₁ →
      ds.foldl (fun acc d => max acc (deltaDeltaR q Δ k R nCard loss d P j₂)) a₂ ≤
      ds.foldl (fun acc d => max acc (deltaDeltaR q Δ k R nCard loss d P j₁)) a₁ from
    this 0 0 le_rfl
  induction ds with
  | nil => intro _ _ ha; exact ha
  | cons d rest ih =>
    intro a₁ a₂ ha
    apply ih
    apply max_le_max ha
    unfold deltaDeltaR
    exact Nat.sub_le_sub_right (dpMonoSubdiag_mono_t _ _ _ _ _ (by omega)) _

theorem gSuperDelta_antitone_j {q Δ k b nCard loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (hPmono : ∀ s, P s ≤ P (s + 1)) (hloss : loss + 1 ≤ q + Δ)
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    gSuperDelta q Δ k b nCard loss P ds j₂ ≤ gSuperDelta q Δ k b nCard loss P ds j₁ := by
  unfold gSuperDelta
  exact Nat.add_le_add
    (max_le_max (ellTrue_antitone_j hPmono hloss hle) (deltaMaxDeltaR_antitone_j hle))
    (max_le_max (ellTrue_antitone_j hPmono hloss hle) (deltaMaxDeltaR_antitone_j hle))

private theorem walk_in_layers_u {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ m j y x, 1 ≤ j → j + m ≤ k + 2 →
      y ∈ (Icc 1 j).biUnion L → Walk D V y x m →
      x ∈ (Icc 1 (j + m)).biUnion L ∧
        (j + m ≤ k + 1 → Walk D ((Icc 1 (j + m)).biUnion L) y x m)
  | 0, j, y, _, _, _, hy, .refl _ => ⟨by simpa using hy, fun _ => .refl y⟩
  | m + 1, j, y, x, hj1, hjm, hy, .step (b := v) hv hvy w => by
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
        obtain ⟨hi1, _⟩ := mem_Icc.mp hi
        have hstep := stepL i hi1 (by have := (mem_Icc.mp hi).2; omega) y hyi (mem_outN.mpr ⟨hv, hvy⟩)
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hstep
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have ⟨hx, hw⟩ := walk_in_layers_u stepL m (j + 1) v x (by omega) (by omega) hv_in w
      refine ⟨by rwa [show j + 1 + m = j + (m + 1) by omega] at hx, fun hle => ?_⟩
      have hw' : Walk D ((Icc 1 (j + (m + 1))).biUnion L) v x m := by
        have hw1 := hw (by omega)
        rwa [show j + 1 + m = j + (m + 1) by omega] at hw1
      have hv_sub : v ∈ (Icc 1 (j + (m + 1))).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      exact .step hv_sub hvy hw'

private theorem walk_into_US_u {D : CH.Digraph} {V S : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ {m j y x}, 1 ≤ j → j + m ≤ k + 1 →
      y ∈ (Icc 1 j).biUnion L → x ∈ (Icc 1 k).biUnion L ∪ S →
      Walk D V y x m → Walk D ((Icc 1 k).biUnion L ∪ S) y x m
  | 0, _, y, _, _, _, _, _, .refl _ => .refl y
  | 1, _, _, _, _, _, _, hx, .step _ hvy (.refl _) => .step hx hvy (.refl _)
  | m + 2, j, y, x, hj1, hjm, hy, hx, .step (b := v) hv hvy w => by
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
        obtain ⟨hi1, _⟩ := mem_Icc.mp hi
        have hstep := stepL i hi1 (by have := (mem_Icc.mp hi).2; omega) y hyi (mem_outN.mpr ⟨hv, hvy⟩)
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hstep
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have hvU : v ∈ (Icc 1 k).biUnion L ∪ S := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
          by have := (mem_Icc.mp ha).2; omega⟩, hva⟩)
      exact .step hvU hvy (walk_into_US_u stepL (by omega) (by omega) hv_in hx w)

private theorem lift_walk_u {D F : CH.Digraph} {U Uc : Finset ℕ} {e : ℕ → ℕ}
    (he : ∀ v ∈ U, e v ∈ Uc) (harc : ∀ a b, F (e a) (e b) = D a b) :
    ∀ {u v m}, Walk D U u v m → Walk F Uc (e u) (e v) m
  | _, _, _, .refl u => .refl (e u)
  | _, _, _, .step hv huv w => .step (he _ hv) (by rw [harc]; exact huv) (lift_walk_u he harc w)

private theorem proj_walk_u {D F : CH.Digraph} {Uc V : Finset ℕ} {p : ℕ → ℕ}
    (hp : ∀ x ∈ Uc, p x ∈ V) (harc : ∀ x y, F x y = D (p x) (p y)) :
    ∀ {u v m}, Walk F Uc u v m → Walk D V (p u) (p v) m
  | _, _, _, .refl u => .refl (p u)
  | _, _, _, .step hv huv w => .step (hp _ hv) (by rw [← harc]; exact huv) (proj_walk_u hp harc w)

/-- **Master Symmetric `SuperRelV` Double-Counting Theorem for General `1 ≤ Δ ≤ q` under `¬ HasMinFanDelta`:**
Applies `dpMonoSubdiag` on BOTH radii `q - b` and `b` via projected deficiency completion with
sharp Tool-A peeling (`Δ * (Δ + 1) / 2` at `loss = 0`). -/
theorem closed_layer_super_relV_sum_noMinFanDelta {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q Δ k b loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hΔq : Δ ≤ q) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b) (hbq : b < q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + Δ ≤ (outN D V v).card)
    (noMinFan : ¬ HasMinFanDelta D V q Δ (L (k + 1)) (L (k + 2)))
    (hPmono : ∀ s, P s ≤ P (s + 1))
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → P s ≤ (puncture D V v s).card)
    (short : (L (k + 2)).card + loss < q + Δ)
    (npos : 1 ≤ (L (k + 1)).card) (nq : (L (k + 1)).card ≤ q * q)
    (hsafe_or : ((L (k + 1)).card - 1) / q ≤ loss ∨ (loss = 0 ∧ (L (k + 1)).card ≤ q + Δ))
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) :
    ∑ j ∈ Icc 1 k, (L j).card * gSuperDelta q Δ k b (L (k + 1)).card loss P ds j ≤
      ((Icc 1 k).biUnion L).card * (((Icc 1 k).biUnion L).card - 1) := by
  classical
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  let T := L (k + 2)
  have hUV : U ⊆ V := fun v hv => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hvi
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hTV : T ⊆ V := sub (k + 2) (by omega) le_rfl
  have hUN : Disjoint U N := disjoint_left.mpr fun v hvU hvN => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hvU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hvi hvN
  have hNT : Disjoint N T := disj (k + 1) (k + 2) (by omega) (by omega) (by omega) le_rfl (by omega)
  have hclosedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N := fun v hv y hy => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hy)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩)
    · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
      exact mem_union_right _ (show y ∈ L (k + 1) from haeq ▸ hya)
  have hclosedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T := fun z hz y hy => by
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL (k + 1) (by omega) le_rfl z hz hy)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩))
    · by_cases hak1 : a = k + 1
      · exact mem_union_left _ (mem_union_right _ (show y ∈ L (k + 1) from hak1 ▸ hya))
      · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
        exact mem_union_right _ (show y ∈ L (k + 2) from haeq ▸ hya)
  have houtR_ell : ∀ R, 1 ≤ R → R < q → ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      ellTrue (q + Δ) k R N.card loss P j ≤ (U.filter (fun x => RelV D V R z x)).card := by
    intro R hR1 hRq j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzV : z ∈ V := sub j hj1 (by omega) hz
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    set t := k - j
    have hsub_pure : ∀ s, s ≤ min R t → puncture D V z s ⊆ U.filter (fun x => RelV D V R z x) := by
      intro s hs x hx
      obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
      obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
      have hw := bfs_depth m x hxm
      have hmem := (walk_in_layers_u stepL m j z x hj1 (by omega) hz_in hw).1
      have hxU : x ∈ U := by
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
      have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hx)
      exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
    unfold ellTrue; dsimp only
    by_cases hRt : R ≤ t
    · rw [ite_eq_left hRt]
      exact (low z hzV R (by omega)).trans (card_le_card (hsub_pure R (by omega)))
    · rw [ite_eq_right hRt]
      have hv0 : P t ≤ (U.filter (fun x => RelV D V R z x)).card :=
        (low z hzV t (by omega)).trans (card_le_card (hsub_pure t (by omega)))
      have hv1 : t + 1 ≤ R → P (t + 1) - N.card ≤ (U.filter (fun x => RelV D V R z x)).card := by
        intro h1
        have hsub : puncture D V z (t + 1) \ N ⊆ U.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxN⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_u stepL m j z x hj1 (by omega) hz_in hw).1
          have hxU : x ∈ U := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩
            · have haeq : a = k + 1 := by have := (mem_Icc.mp ha).2; omega
              exact (hxN (show x ∈ L (k + 1) from haeq ▸ hxa)).elim
          have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
        have hc1 := low z hzV (t + 1) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N)
        have hc3 := card_le_card hsub
        omega
      have hv2 : t + 2 ≤ R → P (t + 2) + loss + 1 - (q + Δ) - N.card ≤ (U.filter (fun x => RelV D V R z x)).card := by
        intro h2
        have hsub : puncture D V z (t + 2) \ (N ∪ T) ⊆ U.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxNT⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_u stepL m j z x hj1 (by omega) hz_in hw).1
          have hxU : x ∈ U := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩
            · by_cases hak1 : a = k + 1
              · exact (hxNT (mem_union_left _ (show x ∈ L (k + 1) from hak1 ▸ hxa))).elim
              · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
                exact (hxNT (mem_union_right _ (show x ∈ L (k + 2) from haeq ▸ hxa))).elim
          have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
        have hc1 := low z hzV (t + 2) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 2)) (t := N ∪ T)
        have hc3 := card_union_le N T
        have hc4 := card_le_card hsub
        dsimp only [N, T] at hc2 hc3 hc4 ⊢; omega
      split_ifs with c1 c2 c3
      · exact max_le (max_le hv0 (hv1 c2)) (hv2 c1)
      · exact max_le hv0 (hv2 c1)
      · exact max_le hv0 (hv1 c3)
      · exact hv0
  have houtR_delta : ∀ R, 1 ≤ R → R < q → ∀ d ∈ ds, ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      deltaDeltaR q Δ k R N.card loss d P j ≤ (U.filter (fun x => RelV D V R z x)).card := by
    intro R hR1 hRq d hd
    obtain ⟨hd2, hdq⟩ := hds d hd
    let h := max 1 (N.card + d - (q + Δ))
    have hdh : h ≤ N.card := by dsimp only [h, N]; omega
    obtain ⟨S, sn, sc, hpos, hcost⟩ :=
      closed_shell_retained_budget_of_no_minFanDelta (U := U) (N := N) (T := T)
        (q := q) (Δ := Δ) (d := d) (h := h) (loss := loss) free hq2 hΔq
        hNV hTV hUN hNT hclosedU hclosedN
        (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz)) noMinFan
        nq hdh (by dsimp only [h]; omega) hsafe_or (by omega) short
    have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
    obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
      exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hpos
    have hUc_le : Uc.card ≤ U.card + billDelta q Δ loss N.card d := by
      dsimp only [billDelta, h] at hcost ⊢; omega
    have hpV : ∀ x ∈ Uc, pMap x ∈ V := fun x hx => hUSV (hpUS x hx)
    have hFarc_e : ∀ u v, F (eMap u) (eMap v) = D u v := fun u v => by rw [hFarc, hpe, hpe]
    have hNS_card : (N \ S).card ≤ q + Δ - d := by
      have := card_sdiff_add_card_eq_card sn
      dsimp only [h] at sc; omega
    intro j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
    have hez : eMap z ∈ Uc := heMem z (mem_union_left _ hzU)
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    set t := k - j
    have hpref : ∀ s ≤ min t R, P s ≤ (puncture F Uc (eMap z) s).card := by
      intro s hs
      have hsub : (puncture D V z s).image eMap ⊆ puncture F Uc (eMap z) s := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
        obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have ⟨hw_in, hwkU⟩ := walk_in_layers_u stepL m j z w hj1 (by omega) hz_in hwk
        have hwkUS : Walk D (U ∪ S) z w m :=
          (hwkU (by omega)).mono fun u hu => by
            obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
            exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)
        have hlift : Walk F Uc (eMap z) (eMap w) m := lift_walk_u heMem hFarc_e hwkUS
        have hene : eMap w ≠ eMap z := fun heq => root_not_mem_puncture ((heInj heq) ▸ hw)
        have hwU : w ∈ U := by
          obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
          exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, by have := (mem_Icc.mp hc).2; omega⟩, hwc⟩
        have hball : eMap w ∈ ball F Uc (eMap z) s :=
          mem_ball.mpr ⟨heMem w (mem_union_left _ hwU), m, hms, hlift⟩
        rw [ball_eq_insert_puncture hez s, mem_insert] at hball
        exact hball.resolve_left hene
      have hcard := card_le_card hsub
      rw [card_image_of_injective _ heInj] at hcard
      exact (low z (hUV hzU) s (by omega)).trans hcard
    have hjump : t + 1 ≤ R → P (t + 1) + d - (q + Δ) ≤ (puncture F Uc (eMap z) (t + 1)).card := by
      intro hfit
      have hsub : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨hwp, hwNS⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
        obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have hmem := (walk_in_layers_u stepL m j z w hj1 (by omega) hz_in hwk).1
        have hwUS : w ∈ U ∪ S := by
          obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hmem
          by_cases hak : a ≤ k
          · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hwa⟩)
          · have haeq : a = k + 1 := by have := (mem_Icc.mp ha).2; omega
            have hwN : w ∈ N := show w ∈ L (k + 1) from haeq ▸ hwa
            by_cases hwS : w ∈ S
            · exact mem_union_right _ hwS
            · exact (hwNS (Finset.mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
        have hwkUS : Walk D (U ∪ S) z w m := walk_into_US_u stepL hj1 (by omega) hz_in hwUS hwk
        have hlift : Walk F Uc (eMap z) (eMap w) m := lift_walk_u heMem hFarc_e hwkUS
        have hene : eMap w ≠ eMap z := fun heq => root_not_mem_puncture ((heInj heq) ▸ hwp)
        have hball : eMap w ∈ ball F Uc (eMap z) (t + 1) :=
          mem_ball.mpr ⟨heMem w hwUS, m, hms, hlift⟩
        rw [ball_eq_insert_puncture hez (t + 1), mem_insert] at hball
        exact hball.resolve_left hene
      have hcard := card_le_card hsub
      rw [card_image_of_injective _ heInj] at hcard
      have hc1 := low z (hUV hzU) (t + 1) (by omega)
      have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S)
      omega
    have hdp := dpMonoSubdiag_sound hFfree hez hFdeg hPmono (by omega : d ≤ q + Δ) hpref hjump hd2 hdq (by omega)
    have hproj_sub : (puncture F Uc (eMap z) R ∩ U.image eMap) ⊆
        (U.filter (fun x => RelV D V R z x)).image eMap := by
      intro x hx
      obtain ⟨hxp, hxu⟩ := mem_inter.mp hx
      obtain ⟨y, hyU, rfl⟩ := mem_image.mp hxu
      refine mem_image.mpr ⟨y, mem_filter.mpr ⟨hyU, ?_⟩, rfl⟩
      obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
      obtain ⟨hm1, hmR⟩ := mem_Icc.mp hm
      have hwkF := bfs_depth m (eMap y) hxm
      have hwkD : Walk D V z y m := by
        have h := proj_walk_u hpV hFarc hwkF
        rwa [hpe z, hpe y] at h
      have hne : z ≠ y := fun heq => root_not_mem_puncture (heq ▸ hxp)
      exact ⟨hne, m, hmR, hwkD⟩
    have hcap := card_le_card hproj_sub
    rw [card_image_of_injective _ heInj] at hcap
    have hcov : (puncture F Uc (eMap z) R).card ≤
        (puncture F Uc (eMap z) R ∩ U.image eMap).card + (Uc \ U.image eMap).card := by
      have hsub : puncture F Uc (eMap z) R ⊆ (puncture F Uc (eMap z) R ∩ U.image eMap) ∪ (Uc \ U.image eMap) := by
        intro x hx
        by_cases hxu : x ∈ U.image eMap
        · exact mem_union_left _ (mem_inter.mpr ⟨hx, hxu⟩)
        · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨puncture_sub hez hx, hxu⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hUimg_sub : U.image eMap ⊆ Uc := fun x hx => by
      obtain ⟨y, hyU, rfl⟩ := mem_image.mp hx; exact heMem y (mem_union_left _ hyU)
    have hUimg_card : (U.image eMap).card = U.card := card_image_of_injective _ heInj
    have hsdiff_card : (Uc \ U.image eMap).card = Uc.card - U.card := by
      have := card_sdiff_add_card_eq_card hUimg_sub; omega
    dsimp only [deltaDeltaR]
    dsimp only [t] at hdp
    omega
  have houtR_best : ∀ R, 1 ≤ R → R < q → ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      max (ellTrue (q + Δ) k R N.card loss P j) (deltaMaxDeltaR q Δ k R N.card loss P ds j) ≤
        (U.filter (fun x => RelV D V R z x)).card := fun R hR1 hRq j hj z hz =>
    max_le (houtR_ell R hR1 hRq j hj z hz)
      (deltaMaxDeltaR_le_of_all fun d hd => houtR_delta R hR1 hRq d hd j hj z hz)
  have hdisj_in_out : ∀ z ∈ U,
      (U.filter (fun x => RelV D V b x z)).card + (U.filter (fun x => RelV D V (q - b) z x)).card ≤
        U.card - 1 := by
    intro z hz
    have hdisj : Disjoint (U.filter (fun x => RelV D V b x z))
        (U.filter (fun x => RelV D V (q - b) z x)) := by
      apply disjoint_left.mpr
      intro x hx1 hx2
      obtain ⟨_, hxz_ne, m1, hm1_hi, wk1⟩ := mem_filter.mp hx1
      obtain ⟨_, hzx_ne, m2, hm2_hi, wk2⟩ := mem_filter.mp hx2
      have hm1_lo : 1 ≤ m1 := by cases wk1 with | refl => exact (hxz_ne rfl).elim | step _ _ _ => omega
      have hm2_lo : 1 ≤ m2 := by cases wk2 with | refl => exact (hzx_ne rfl).elim | step _ _ _ => omega
      exact free x (m1 + m2) (by omega) (by omega) (wk1.append wk2)
    have hsub : (U.filter (fun x => RelV D V b x z)) ∪ (U.filter (fun x => RelV D V (q - b) z x)) ⊆
        U.erase z := by
      intro x hx
      rcases mem_union.mp hx with h1 | h2
      · obtain ⟨hxU, hne, _⟩ := mem_filter.mp h1
        exact mem_erase.mpr ⟨hne, hxU⟩
      · obtain ⟨hxU, hne, _⟩ := mem_filter.mp h2
        exact mem_erase.mpr ⟨hne.symm, hxU⟩
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_erase_of_mem hz] at hc
    exact hc
  have hsum_ub : (∑ z ∈ U, (U.filter (fun x => RelV D V b x z)).card) +
      (∑ z ∈ U, (U.filter (fun x => RelV D V (q - b) z x)).card) ≤ U.card * (U.card - 1) := by
    rw [← sum_add_distrib]
    calc ∑ z ∈ U, ((U.filter (fun x => RelV D V b x z)).card +
            (U.filter (fun x => RelV D V (q - b) z x)).card)
        ≤ ∑ _z ∈ U, (U.card - 1) := sum_le_sum hdisj_in_out
      _ = U.card * (U.card - 1) := sum_const_nat fun _ _ => rfl
  have hbal : (∑ z ∈ U, (U.filter (fun x => RelV D V b x z)).card) =
      ∑ z ∈ U, (U.filter (fun x => RelV D V b z x)).card := by
    simp_rw [card_filter]
    exact sum_comm
  rw [hbal, ← sum_add_distrib] at hsum_ub
  have hUdisj : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun i hi j hj hne =>
    disj i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hne
  have hUsum : ∑ z ∈ U, ((U.filter (fun x => RelV D V b z x)).card +
        (U.filter (fun x => RelV D V (q - b) z x)).card) =
      ∑ j ∈ Icc 1 k, ∑ z ∈ L j, ((U.filter (fun x => RelV D V b z x)).card +
        (U.filter (fun x => RelV D V (q - b) z x)).card) :=
    sum_biUnion hUdisj
  rw [hUsum] at hsum_ub
  refine le_trans ?_ hsum_ub
  refine sum_le_sum fun j hj => ?_
  calc (L j).card * gSuperDelta q Δ k b N.card loss P ds j
      = ∑ _z ∈ L j, gSuperDelta q Δ k b N.card loss P ds j := (sum_const_nat fun _ _ => rfl).symm
    _ ≤ ∑ z ∈ L j, ((U.filter (fun x => RelV D V b z x)).card +
          (U.filter (fun x => RelV D V (q - b) z x)).card) := by
        refine sum_le_sum fun z hz => ?_
        unfold gSuperDelta
        have hqb := houtR_best (q - b) (by omega) (by omega) j hj z hz
        have hb  := houtR_best b hb1 hbq j hj z hz
        omega

/-- Low-depth closed-layer kill for general `1 ≤ Δ ≤ q` under `¬ HasMinFanDelta` via `above_diagonal_all`. -/
theorem low_depth_noMinFanDelta_layer_step {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q Δ k loss dL : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hΔq : Δ ≤ q) (hk1 : 1 ≤ k)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + Δ ≤ (outN D V v).card)
    (noMinFan : ¬ HasMinFanDelta D V q Δ (L (k + 1)) (L (k + 2)))
    (hdL1 : 1 ≤ dL) (hdLq : dL ≤ q)
    (hNpos : 1 ≤ (L (k + 1)).card) (nq : (L (k + 1)).card ≤ q * q)
    (hsafe_or : ((L (k + 1)).card - 1) / q ≤ loss ∨ (loss = 0 ∧ (L (k + 1)).card ≤ q + Δ))
    (hbud : ((Icc 1 k).biUnion L).card + billDelta q Δ loss (L (k + 1)).card dL ≤ q * dL) :
    q + Δ ≤ (L (k + 2)).card + loss := by
  classical
  by_contra! hshort
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  let T := L (k + 2)
  have hUV : U ⊆ V := fun x hx => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hxi
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hTV : T ⊆ V := sub (k + 2) (by omega) le_rfl
  have hUN : Disjoint U N := disjoint_left.mpr fun x hxU hxN => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hxN
  have hNT : Disjoint N T := disj (k + 1) (k + 2) (by omega) (by omega) (by omega) le_rfl (by omega)
  have hclosedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N := fun v hv x hx => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hx)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩)
    · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
      exact mem_union_right _ (show x ∈ L (k + 1) from haeq ▸ hxa)
  have hclosedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T := fun z hz x hx => by
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp (stepL (k + 1) (by omega) le_rfl z hz hx)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩))
    · by_cases hak1 : a = k + 1
      · exact mem_union_left _ (mem_union_right _ (show x ∈ L (k + 1) from hak1 ▸ hxa))
      · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
        exact mem_union_right _ (show x ∈ L (k + 2) from haeq ▸ hxa)
  let h := max 1 (N.card + dL - (q + Δ))
  have hdh : h ≤ N.card := by dsimp only [h, N]; omega
  obtain ⟨S, sn, sc, hpos, hcost⟩ := closed_shell_retained_budget_of_no_minFanDelta
    (U := U) (N := N) (T := T) (q := q) (Δ := Δ) (d := dL) (h := h) (loss := loss)
    free hq2 hΔq hNV hTV hUN hNT hclosedU hclosedN
    (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz)) noMinFan
    nq hdh (by dsimp only [h]; omega) hsafe_or hdL1 hshort
  have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
  obtain ⟨F, Uc, eMap, _, hFfree, hFdeg, hUcsz, _, heMem, _, _, _⟩ :=
    exists_deficiency_completion_proj (d := dL) (free.mono_set hUSV) hpos
  obtain ⟨s0, hs0⟩ := card_pos.mp (by dsimp only [h] at sc; omega : 0 < S.card)
  have hbig := above_diagonal_all (q := q) (r := dL) hdLq F Uc ⟨eMap s0, heMem s0 (mem_union_right _ hs0)⟩
    hFdeg hFfree
  dsimp only [billDelta, h, U, N] at hbud hcost hUcsz
  omega

/-! ### 3. Exact Abel Residual, Sharp `billDelta` Shift Bounds & Summation Helpers -/

private theorem sum_Icc_diff_Z (P : ℕ → ℤ) (hP0 : P 0 = 0) :
    ∀ m, ∑ i ∈ Icc 1 m, (P i - P (i - 1)) = P m := by
  intro m
  induction m with
  | zero => simp [hP0]
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    simp only [Nat.add_sub_cancel]; ring

private theorem sum_Icc_diff_mul_pLinC1 (P : ℕ → ℤ) (hP0 : P 0 = 0) {r nCard : ℕ} (hr1 : 1 ≤ r) :
    ∀ k, 1 ≤ k →
      ∑ j ∈ Icc 1 k, (P j - P (j - 1)) * (2 * ((pLinC r 1 (k - j + 1) : ℤ) - (nCard : ℤ))) =
        P k * (2 * ((r : ℤ) - (nCard : ℤ))) +
          2 * ((r : ℤ) - 1) * (∑ j ∈ Icc 1 (k - 1), P j) := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero =>
    simp only [Nat.zero_add, Icc_self, sum_singleton, Nat.sub_self, hP0, sub_zero, pLinC_one hr1]
    have hemp : Icc 1 0 = ∅ := by decide
    rw [hemp, sum_empty]; ring
  | succ m ih =>
    have ih' := ih (by omega)
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1)]
    have hshift : ∑ j ∈ Icc 1 (m + 1),
        (P j - P (j - 1)) * (2 * ((pLinC r 1 (m + 1 + 1 - j + 1) : ℤ) - (nCard : ℤ))) =
        (∑ j ∈ Icc 1 (m + 1), (P j - P (j - 1)) * (2 * ((pLinC r 1 (m + 1 - j + 1) : ℤ) - (nCard : ℤ)))) +
        2 * ((r : ℤ) - 1) * P (m + 1) := by
      rw [← sum_Icc_diff_Z P hP0 (m + 1), mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hjk := (mem_Icc.mp hj).2
      have heq : m + 1 + 1 - j + 1 = (m + 1 - j + 1) + 1 := by omega
      rw [heq, pLinC_succ (by omega : 1 ≤ m + 1 - j + 1)]
      have hrZ : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Nat.cast_sub hr1
      push_cast [hrZ]; ring
    rw [hshift, ih']
    have h1 : m + 1 + 1 - (m + 1 + 1) + 1 = 1 := by omega
    have h2 : m + 1 + 1 - 1 = m + 1 := by omega
    rw [h1, h2, pLinC_one hr1, sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    simp only [Nat.add_sub_cancel]
    ring

private theorem two_mul_sum_Icc_id (m : ℕ) :
    2 * (∑ j ∈ Icc 1 m, (j : ℤ)) = (m : ℤ) * ((m : ℤ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]; push_cast; ring

/-- **Exact `RootStratifiedDelta` Abel Residual Bound (General `1 ≤ Δ ≤ q`):**
With `P_root j = if j = 0 then 0 else r * j - shift - fc j` (`r = q + Δ`, `shift ≤ Δ`,
`∀ j, fc j ≤ j - 1`, `nCard + x = (r - dTop) + e`), every `D_k = shift + fc k`, `D_sum`, and `dTop`
term is strictly `≤ 0`, leaving the exact clean residual `r * k * (r + k - 2 + 2 * e)` plus the
`x`-quadratic! -/
theorem rootStratDelta_abel_rhs {q Δ k shift dTop nCard e x : ℕ} {fc : ℕ → ℕ}
    (hq2 : 2 ≤ q) (hk1 : 1 ≤ k) (hshift : shift ≤ Δ) (hdTop : dTop ≤ 1)
    (hfc_mono : ∀ j, j < k → fc j ≤ fc (j + 1))
    (hfc_pred : ∀ j, fc j ≤ j - 1)
    (hNx : nCard + x = (q + Δ - dTop) + e) :
    let r := q + Δ
    let P_root : ℕ → ℕ := fun j => if j = 0 then 0 else r * j - shift - fc j
    (((P_root k : ℤ) + (x : ℤ)) * ((P_root k : ℤ) + (x : ℤ) - 1)) -
      ((∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) *
          (2 * ((pLinC r 1 (k - j + 1) : ℤ) - (nCard : ℤ)))) +
        (x : ℤ) * (2 * ((pLinC r 1 1 : ℤ) - (nCard : ℤ)))) ≤
      (r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2 + 2 * (e : ℤ)) +
        (x : ℤ) * ((x : ℤ) - 1) + 2 * ((nCard : ℤ) - (r : ℤ)) * (x : ℤ) := by
  intro r P_root
  have hr1 : 1 ≤ r := by dsimp only [r]; omega
  have hfc_le_k : ∀ j, j ≤ k → fc j ≤ fc k := by
    have hstep : ∀ d j, j + d ≤ k → fc j ≤ fc (j + d) := by
      intro d
      induction d with
      | zero => intro j _; simp
      | succ d ih => intro j hjd; exact (ih j (by omega)).trans (hfc_mono (j + d) (by omega))
    intro j hjk
    simpa [Nat.add_sub_of_le hjk] using hstep (k - j) j (by omega)
  have hP_cast : ∀ j, 1 ≤ j → j ≤ k →
      (P_root j : ℤ) = (r : ℤ) * (j : ℤ) - ((shift + fc j : ℕ) : ℤ) := by
    intro j hj1 _
    dsimp only [P_root]; rw [ite_eq_right (by omega)]
    have hfcj : fc j ≤ j - 1 := hfc_pred j
    have hsub : shift + fc j ≤ r * j := by
      have : r * j = q * j + Δ * j := by dsimp only [r]; ring
      have : Δ ≤ Δ * j := Nat.le_mul_of_pos_right Δ (by omega)
      have : j ≤ q * j := Nat.le_mul_of_pos_left j (by omega)
      omega
    have hsub_eq : r * j - shift - fc j = r * j - (shift + fc j) := by omega
    rw [hsub_eq, Nat.cast_sub hsub]; push_cast; rfl
  have hsbp := sum_Icc_diff_mul_pLinC1 (nCard := nCard) (fun j => (P_root j : ℤ)) (by simp [P_root]) hr1 k hk1
  rw [hsbp, pLinC_one hr1]
  set Dk : ℤ := ((shift + fc k : ℕ) : ℤ)
  have hPk : (P_root k : ℤ) = (r : ℤ) * (k : ℤ) - Dk := hP_cast k hk1 le_rfl
  have hsum_lb : (r : ℤ) * (k : ℤ) * ((k : ℤ) - 1) - 2 * ((k : ℤ) - 1) * Dk ≤
      2 * (∑ j ∈ Icc 1 (k - 1), (P_root j : ℤ)) := by
    have hpt : ∀ j ∈ Icc 1 (k - 1), (r : ℤ) * (j : ℤ) - Dk ≤ (P_root j : ℤ) := by
      intro j hj
      obtain ⟨hj1, hjk1⟩ := mem_Icc.mp hj
      rw [hP_cast j hj1 (by omega)]
      have : shift + fc j ≤ shift + fc k := Nat.add_le_add_left (hfc_le_k j (by omega)) shift
      have hZ : ((shift + fc j : ℕ) : ℤ) ≤ Dk := Nat.cast_le.mpr this
      linarith
    have hs := sum_le_sum hpt
    rw [sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul] at hs
    have hmul2 := mul_le_mul_of_nonneg_left hs (by omega : (0 : ℤ) ≤ 2)
    have hid := two_mul_sum_Icc_id (k - 1)
    have hk1Z : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub hk1
    have hcard : ((k - 1 + 1 - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [hcard] at hmul2
    rw [hk1Z] at hid
    linear_combination hmul2 - (r : ℤ) * hid
  have hmul_sum := mul_le_mul_of_nonneg_left hsum_lb (show (0 : ℤ) ≤ (r : ℤ) - 1 by dsimp only [r]; omega)
  have hmul_sum_eq : ((r : ℤ) - 1) * (2 * ∑ j ∈ Icc 1 (k - 1), (P_root j : ℤ)) =
      2 * ((r : ℤ) - 1) * (∑ j ∈ Icc 1 (k - 1), (P_root j : ℤ)) := by ring
  have hNxZ : (nCard : ℤ) + (x : ℤ) + (dTop : ℤ) = (r : ℤ) + (e : ℤ) := by
    have h1 : nCard + x + dTop = r + e := by dsimp only [r]; omega
    exact_mod_cast h1
  have hDk_nn : 0 ≤ Dk := Nat.cast_nonneg _
  have hDk_le : Dk ≤ (Δ : ℤ) + (k : ℤ) - 1 := by
    have : fc k ≤ k - 1 := hfc_pred k
    dsimp only [Dk]; omega
  have hDk_fac : Dk + 2 * (dTop : ℤ) - 2 * (e : ℤ) - 2 * (k : ℤ) - 2 * (r : ℤ) + 3 ≤ 0 := by
    dsimp only [r]; omega
  have hDk_prod : Dk * (Dk + 2 * (dTop : ℤ) - 2 * (e : ℤ) - 2 * (k : ℤ) - 2 * (r : ℤ) + 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hDk_nn hDk_fac
  have hdTop_prod : 0 ≤ 2 * (dTop : ℤ) * (k : ℤ) * (r : ℤ) := by positivity
  have hid_main :
      ((r : ℤ) * (k : ℤ) - Dk + (x : ℤ)) * ((r : ℤ) * (k : ℤ) - Dk + (x : ℤ) - 1) -
        (((r : ℤ) * (k : ℤ) - Dk) * (2 * ((r : ℤ) - (nCard : ℤ))) +
          ((r : ℤ) - 1) * ((r : ℤ) * (k : ℤ) * ((k : ℤ) - 1) - 2 * ((k : ℤ) - 1) * Dk) +
          (x : ℤ) * (2 * ((r : ℤ) - (nCard : ℤ)))) =
      (r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2 + 2 * (e : ℤ)) +
        (x : ℤ) * ((x : ℤ) - 1) + 2 * ((nCard : ℤ) - (r : ℤ)) * (x : ℤ) -
        2 * (dTop : ℤ) * (k : ℤ) * (r : ℤ) +
        Dk * (Dk + 2 * (dTop : ℤ) - 2 * (e : ℤ) - 2 * (k : ℤ) - 2 * (r : ℤ) + 3) := by
    linear_combination (2 * ((r : ℤ) * (k : ℤ) - Dk)) * hNxZ
  rw [hPk]
  linarith

/-- Sharp `billDelta` bound at `e = 0` (`r < nCard + d`): `billDelta + x ≤ d^2 + Δ*(Δ+1)/2`. -/
theorem billDelta_e0_le {q Δ d nCard x dTop : ℕ}
    (hd2 : 2 ≤ d) (hdTop : dTop ≤ 1)
    (hNx : nCard + x = q + Δ - dTop) (hbig : q + Δ < nCard + d) :
    (billDelta q Δ 0 nCard d : ℤ) + (x : ℤ) ≤ (d : ℤ) ^ 2 + ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) := by
  unfold billDelta; dsimp only
  set h := max 1 (nCard + d - (q + Δ))
  have hh : h = nCard + d - (q + Δ) := by dsimp only [h]; omega
  have hhd : h + x ≤ d := by omega
  have hmul : h + h * (d - (0 + 1)) = h * d := by
    have : 1 + (d - (0 + 1)) = d := by omega
    calc h + h * (d - (0 + 1)) = h * (1 + (d - (0 + 1))) := by ring
      _ = h * d := by rw [this]
  have hbound : h * d + x ≤ d * d := by
    have h1 : (h + x) * d ≤ d * d := Nat.mul_le_mul_right d hhd
    have h2 : x ≤ x * d := Nat.le_mul_of_pos_right x (by omega)
    nlinarith only [h1, h2]
  have hpeel : (if 0 = 0 ∧ q < nCard then Δ * (Δ + 1) / 2 else peelCap q nCard - peelCap q (nCard - h)) ≤
      Δ * (Δ + 1) / 2 := by
    by_cases hqN : q < nCard
    · rw [ite_eq_left ⟨rfl, hqN⟩]
    · rw [ite_eq_right (by omega)]
      have := peelCap_le_of_le_two_q (q := q) (M := nCard) (by omega)
      omega
  have hnat : h + h * (d - (0 + 1)) +
      (if 0 = 0 ∧ q < nCard then Δ * (Δ + 1) / 2 else peelCap q nCard - peelCap q (nCard - h)) + x ≤
      d * d + Δ * (Δ + 1) / 2 := by omega
  have hZ : ((h + h * (d - (0 + 1)) +
      (if 0 = 0 ∧ q < nCard then Δ * (Δ + 1) / 2 else peelCap q nCard - peelCap q (nCard - h)) + x : ℕ) : ℤ) ≤
      ((d * d + Δ * (Δ + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hnat
  have hsq : (d : ℤ) * (d : ℤ) = (d : ℤ) ^ 2 := by ring
  have hZL : ((h + h * (d - (0 + 1)) +
      (if 0 = 0 ∧ q < nCard then Δ * (Δ + 1) / 2 else peelCap q nCard - peelCap q (nCard - h)) + x : ℕ) : ℤ) =
      ((h + h * (d - (0 + 1)) +
      (if 0 = 0 ∧ q < nCard then Δ * (Δ + 1) / 2 else peelCap q nCard - peelCap q (nCard - h)) : ℕ) : ℤ) + (x : ℤ) :=
    Nat.cast_add _ _
  have hZR : ((d * d + Δ * (Δ + 1) / 2 : ℕ) : ℤ) = (d : ℤ) ^ 2 + ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, hsq]
  rw [hZL, hZR] at hZ
  exact hZ

/-- Sharp `billDelta` bound when `nCard + d ≤ q + Δ` and `Δ ≤ d` (both `e = 0` and `1 ≤ e`):
`nCard ≤ q` forces `peel = 0`, giving `billDelta + x - e ≤ d + (q + Δ) - 1`. -/
theorem billDelta_smallN_le {q Δ d e nCard x dTop : ℕ}
    (hΔd : Δ ≤ d) (hd1 : 1 ≤ d) (hdTop : dTop ≤ 1)
    (hNx : nCard + x = (q + Δ - dTop) + e) (hNpos : 1 ≤ nCard) (hsmall : nCard + d ≤ q + Δ) :
    (billDelta q Δ e nCard d : ℤ) + (x : ℤ) - (e : ℤ) ≤ (d : ℤ) + ((q + Δ : ℕ) : ℤ) - 1 := by
  unfold billDelta; dsimp only
  set h := max 1 (nCard + d - (q + Δ))
  have hh : h = 1 := by dsimp only [h]; omega
  rw [hh, one_mul]
  have hNq : nCard ≤ q := by omega
  have hpeel0 : (if e = 0 ∧ q < nCard then Δ * (Δ + 1) / 2 else peelCap q nCard - peelCap q (nCard - 1)) = 0 := by
    rw [ite_eq_right (by omega)]
    have := peelCap_le_of_le_two_q (q := q) (M := nCard) (by omega)
    omega
  rw [hpeel0, Nat.add_zero]
  omega

/-- Sharp Case-B `billDelta` bound (`1 ≤ e`, `e + 2 ≤ d`, `r < nCard + d`, `nCard ≤ 2 * q`):
`peelCap q nCard + x - e ≤ Δ` cancels the entire `q`-scale peeling cost! -/
theorem billDelta_B_le {q Δ d e nCard x dTop : ℕ}
    (he1 : 1 ≤ e) (hed : e + 2 ≤ d) (hdTop : dTop ≤ 1)
    (hNx : nCard + x = (q + Δ - dTop) + e) (hbig : q + Δ < nCard + d) (hN2q : nCard ≤ 2 * q) :
    (billDelta q Δ e nCard d : ℤ) + (x : ℤ) - (e : ℤ) ≤
      (d : ℤ) ^ 2 - (e : ℤ) ^ 2 + (Δ : ℤ) := by
  unfold billDelta; dsimp only
  rw [ite_eq_right (by omega : ¬ (e = 0 ∧ q < nCard))]
  set h := max 1 (nCard + d - (q + Δ))
  have hh : h = nCard + d - (q + Δ) := by dsimp only [h]; omega
  have hmul : h + h * (d - (e + 1)) = h * (d - e) := by
    have : 1 + (d - (e + 1)) = d - e := by omega
    calc h + h * (d - (e + 1)) = h * (1 + (d - (e + 1))) := by ring
      _ = h * (d - e) := by rw [this]
  rw [hmul]
  have hpeel2 := peelCap_le_of_le_two_q hN2q
  by_cases hqΔ0 : q + Δ = 0
  · have hq0 : q = 0 := by omega
    have hΔ0 : Δ = 0 := by omega
    have hn0 : nCard = 0 := by omega
    have hx0 : x = e := by omega
    have hh0 : h = d := by omega
    have hp0 : peelCap q nCard - peelCap q (nCard - h) = 0 := by
      rw [hq0, hn0]; simp [peelCap]
    rw [hp0, hh0, Nat.add_zero, hx0, hΔ0, Nat.cast_mul, Nat.cast_sub (by omega)]
    have hedZ : (e : ℤ) ≤ (d : ℤ) := by omega
    have he0Z : (0 : ℤ) ≤ (e : ℤ) := Nat.cast_nonneg e
    nlinarith only [hedZ, he0Z]
  have hhZ : (h : ℤ) = (d : ℤ) + (e : ℤ) - (x : ℤ) - (dTop : ℤ) := by omega
  have hdeZ : ((d - e : ℕ) : ℤ) = (d : ℤ) - (e : ℤ) := Nat.cast_sub (by omega)
  have hprod : ((h * (d - e) : ℕ) : ℤ) =
      ((d : ℤ) + (e : ℤ) - (x : ℤ) - (dTop : ℤ)) * ((d : ℤ) - (e : ℤ)) := by
    rw [Nat.cast_mul, hhZ, hdeZ]
  by_cases hnq : nCard ≤ q
  · have hpeel0 : peelCap q nCard - peelCap q (nCard - h) = 0 := by omega
    rw [hpeel0, Nat.add_zero]
    have hxnon : (0 : ℤ) ≤ (x : ℤ) * ((d : ℤ) - (e : ℤ) - 1) := mul_nonneg (Nat.cast_nonneg x) (by omega)
    have hdnon : (0 : ℤ) ≤ (dTop : ℤ) * ((d : ℤ) - (e : ℤ)) := mul_nonneg (Nat.cast_nonneg dTop) (by omega)
    have hid : ((d : ℤ) + (e : ℤ) - (x : ℤ) - (dTop : ℤ)) * ((d : ℤ) - (e : ℤ)) + (x : ℤ) - (e : ℤ) =
        (d : ℤ) ^ 2 - (e : ℤ) ^ 2 - (x : ℤ) * ((d : ℤ) - (e : ℤ) - 1) -
        (dTop : ℤ) * ((d : ℤ) - (e : ℤ)) - (e : ℤ) := by ring
    linarith [hprod, hxnon, hdnon, hid, show (0 : ℤ) ≤ (e : ℤ) from Nat.cast_nonneg e,
      show (0 : ℤ) ≤ (Δ : ℤ) from Nat.cast_nonneg Δ]
  · have hpeelZ : ((peelCap q nCard - peelCap q (nCard - h) : ℕ) : ℤ) + (x : ℤ) - (e : ℤ) ≤ (Δ : ℤ) := by
      have : peelCap q nCard - peelCap q (nCard - h) ≤ nCard - q := by omega
      omega
    rw [Nat.cast_add]
    have hxnon : (0 : ℤ) ≤ ((x : ℤ) + (dTop : ℤ)) * ((d : ℤ) - (e : ℤ)) := mul_nonneg (by positivity) (by omega)
    have hid : ((d : ℤ) + (e : ℤ) - (x : ℤ) - (dTop : ℤ)) * ((d : ℤ) - (e : ℤ)) =
        (d : ℤ) ^ 2 - (e : ℤ) ^ 2 - ((x : ℤ) + (dTop : ℤ)) * ((d : ℤ) - (e : ℤ)) := by ring
    linarith [hprod, hpeelZ, hxnon, hid]

/-- Sharp Case-C `billDelta` bound (`d ≤ e + 1 ∨ nCard + d ≤ q + Δ`, with `Δ ≤ d`, `e < q + Δ`):
absorbs BOTH the high-`e` branch (`peelCap_le_sq_sub` on `2 * r - 1`) and the small-`N` branch
(`nCard ≤ q ⇒ peel = 0`, `2 * q * (r - 1) ≤ (2 * r - 1)^2 - q^2`) into one clean integer bound! -/
theorem billDelta_C_le {q Δ d e nCard x dTop : ℕ}
    (hq2 : 2 ≤ q) (hΔ1 : 1 ≤ Δ) (hΔd : Δ ≤ d) (hd1 : 1 ≤ d) (hdTop : dTop ≤ 1)
    (he : e < q + Δ) (hC_or : d ≤ e + 1 ∨ nCard + d ≤ q + Δ)
    (hNx : nCard + x = (q + Δ - dTop) + e) (hNpos : 1 ≤ nCard) :
    let r : ℤ := ((q + Δ : ℕ) : ℤ)
    2 * (q : ℤ) * ((billDelta q Δ e nCard d : ℤ) + (x : ℤ) - (e : ℤ)) ≤
      2 * (q : ℤ) * (d : ℤ) + (4 * r ^ 2 - 4 * r + 1 - (q : ℤ) ^ 2) := by
  intro r
  by_cases hsmall : nCard + d ≤ q + Δ
  · have h1 := billDelta_smallN_le hΔd hd1 hdTop hNx hNpos hsmall
    have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ 2 * (q : ℤ) by omega)
    have hcomp : 2 * (q : ℤ) * (r - 1) ≤ 4 * r ^ 2 - 4 * r + 1 - (q : ℤ) ^ 2 := by
      have hrq : (q : ℤ) + 1 ≤ r := by dsimp only [r]; omega
      have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
      nlinarith
    have hid : 2 * (q : ℤ) * ((d : ℤ) + r - 1) = 2 * (q : ℤ) * (d : ℤ) + 2 * (q : ℤ) * (r - 1) := by ring
    dsimp only [r] at hcomp hid ⊢
    linarith
  · have hhigh : d ≤ e + 1 := by rcases hC_or with h1 | h2; exact h1; exact absurd h2 hsmall
    by_cases he0 : e = 0
    · subst he0
      have hd_eq : d = 1 := by omega
      have hΔ_eq : Δ = 1 := by omega
      unfold billDelta; dsimp only
      set h := max 1 (nCard + d - (q + Δ))
      have hh : h = nCard + d - (q + Δ) := by dsimp only [h]; omega
      have h0 : d - (0 + 1) = 0 := by omega
      rw [h0, Nat.mul_zero, Nat.add_zero]
      have hpeel_le1 : (if 0 = 0 ∧ q < nCard then Δ * (Δ + 1) / 2 else peelCap q nCard - peelCap q (nCard - h)) ≤ 1 := by
        by_cases hqN : q < nCard
        · rw [ite_eq_left ⟨rfl, hqN⟩, hΔ_eq]
        · rw [ite_eq_right (by omega)]
          have := peelCap_le_of_le_two_q (q := q) (M := nCard) (by omega)
          omega
      have hsum_le2 : h + (if 0 = 0 ∧ q < nCard then Δ * (Δ + 1) / 2 else peelCap q nCard - peelCap q (nCard - h)) + x ≤ 2 := by
        omega
      have hsum_le2Z : ((h + (if 0 = 0 ∧ q < nCard then Δ * (Δ + 1) / 2 else peelCap q nCard - peelCap q (nCard - h)) : ℕ) : ℤ) +
          (x : ℤ) - (0 : ℤ) ≤ 2 := by omega
      have hmul := mul_le_mul_of_nonneg_left hsum_le2Z (show (0 : ℤ) ≤ 2 * (q : ℤ) by omega)
      have hr_eq : r = (q : ℤ) + 1 := by dsimp only [r]; omega
      have hq2Z : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
      rw [hd_eq, hr_eq, Nat.cast_zero]
      nlinarith only [hmul, hq2Z]
    unfold billDelta; dsimp only
    rw [ite_eq_right (by omega : ¬ (e = 0 ∧ q < nCard))]
    set h := max 1 (nCard + d - (q + Δ))
    have hh : h = nCard + d - (q + Δ) := by dsimp only [h]; omega
    have h0 : d - (e + 1) = 0 := by omega
    rw [h0, Nat.mul_zero, Nat.add_zero]
    have hN_le : nCard ≤ 2 * (q + Δ) - 1 := by omega
    have hpeel_le : peelCap q nCard - peelCap q (nCard - h) ≤ peelCap q (2 * (q + Δ) - 1) :=
      (Nat.sub_le _ _).trans (peelCap_mono hN_le)
    have hsq := peelCap_le_sq_sub (q := q) (M := 2 * (q + Δ) - 1) (by omega) (by omega)
    have hq_le_M : q * q ≤ (2 * (q + Δ) - 1) * (2 * (q + Δ) - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    zify [hq_le_M] at hsq
    have hMcast : ((2 * (q + Δ) - 1 : ℕ) : ℤ) = 2 * r - 1 := by dsimp only [r]; omega
    rw [hMcast] at hsq
    have hpeelZ : 2 * (q : ℤ) * ((peelCap q nCard - peelCap q (nCard - h) : ℕ) : ℤ) ≤
        4 * r ^ 2 - 4 * r + 1 - (q : ℤ) ^ 2 := by
      have hleZ : ((peelCap q nCard - peelCap q (nCard - h) : ℕ) : ℤ) ≤ (peelCap q (2 * (q + Δ) - 1) : ℤ) := by
        exact_mod_cast hpeel_le
      have hmul := mul_le_mul_of_nonneg_left hleZ (show (0 : ℤ) ≤ 2 * (q : ℤ) by omega)
      nlinarith
    have hhx : (h : ℤ) + (x : ℤ) - (e : ℤ) ≤ (d : ℤ) := by omega
    have hmul := mul_le_mul_of_nonneg_left hhx (show (0 : ℤ) ≤ 2 * (q : ℤ) by omega)
    have hid : 2 * (q : ℤ) * ((h : ℤ) + ((peelCap q nCard - peelCap q (nCard - h) : ℕ) : ℤ) + (x : ℤ) - (e : ℤ)) =
        2 * (q : ℤ) * ((h : ℤ) + (x : ℤ) - (e : ℤ)) +
          2 * (q : ℤ) * ((peelCap q nCard - peelCap q (nCard - h) : ℕ) : ℤ) := by ring
    push_cast
    linarith

/-- Reusable `Φ`-parabola `r₃`-free helper (`c = 1, d2 = q / 3, 39 ≤ q`). -/
private theorem phi_X19_bound_u {q : ℕ} (hq39 : 39 ≤ q) :
    let d2 := q / 3
    let s : ℤ := ((d2 - 1 : ℕ) : ℤ)
    (6 * (q : ℤ)) * (2 * s ^ 2 + (4 - (q : ℤ)) * s + 2 * ((q - 1 : ℕ) : ℤ) * (d2 : ℤ)) ≤
      2 * s * ((q : ℤ) * (5 * (q : ℤ) + 19)) := by
  intro d2 s
  set r3 : ℤ := (q : ℤ) - 3 * (d2 : ℤ)
  have hr3 : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by dsimp only [r3, d2]; omega
  have hs_eq : 3 * s = (q : ℤ) - r3 - 3 := by dsimp only [s, r3, d2]; omega
  have hd2_eq : 3 * (d2 : ℤ) = (q : ℤ) - r3 := by dsimp only [r3]; ring
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hmul3 : 3 * (2 * s * ((q : ℤ) * (5 * (q : ℤ) + 19)) -
      (6 * (q : ℤ)) * (2 * s ^ 2 + (4 - (q : ℤ)) * s + 2 * ((q - 1 : ℕ) : ℤ) * (d2 : ℤ))) =
      2 * (q : ℤ) * ((1 + 2 * r3) * (q : ℤ) - (19 + 2 * r3) * (r3 + 3) + 18) := by
    rw [hq1]
    have h1 : 9 * s ^ 2 = ((q : ℤ) - r3 - 3) ^ 2 := by
      linear_combination (3 * s + (q : ℤ) - r3 - 3) * hs_eq
    linear_combination 2 * (q : ℤ) * (5 * (q : ℤ) + 19) * hs_eq -
      4 * (q : ℤ) * h1 - 6 * (q : ℤ) * (4 - (q : ℤ)) * hs_eq -
      12 * (q : ℤ) * ((q : ℤ) - 1) * hd2_eq
  have hnn : 0 ≤ (1 + 2 * r3) * (q : ℤ) - (19 + 2 * r3) * (r3 + 3) + 18 := by
    rcases hr3 with h | h | h <;> rw [h] <;> omega
  have hpos : 0 ≤ 2 * (q : ℤ) * ((1 + 2 * r3) * (q : ℤ) - (19 + 2 * r3) * (r3 + 3) + 18) :=
    mul_nonneg (by omega) hnn
  linarith

private theorem phi_Y_bound_u {q rp : ℕ} (hq4 : 4 ≤ q) (_hqrp : q ≤ rp) :
    let s : ℤ := ((q / 3 - 1 : ℕ) : ℤ)
    (6 * (3 * (rp : ℤ) - (q : ℤ))) * s ≤ (6 * (q : ℤ)) * ((rp : ℤ) - s) := by
  intro s
  have hs_le : 3 * s ≤ (q : ℤ) := by dsimp only [s]; omega
  have hrp0 : 0 ≤ (rp : ℤ) := Nat.cast_nonneg rp
  nlinarith

/-- Reusable summation of `1728 * q^2 * g t` over `Ico m1 m2` from a `288 * q^2` quadratic lower bound. -/
private theorem sum_Ico_phi288_lower_u {m1 m2 : ℕ} {q rp base288 X_n Y_n : ℤ} {g : ℕ → ℤ}
    (hle : m1 ≤ m2)
    (hpt : ∀ t ∈ Ico m1 m2,
      base288 - 576 * q ^ 2 * rp * (t : ℤ) - 4 * (X_n - Y_n * (t : ℤ)) ^ 2 ≤ 288 * q ^ 2 * g t) :
    let s0 : ℤ := (m2 : ℤ) - (m1 : ℤ)
    let s1 : ℤ := (m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)
    let s2 : ℤ := (m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) -
                  (m1 : ℤ) * ((m1 : ℤ) - 1) * (2 * (m1 : ℤ) - 1)
    6 * s0 * base288 - 1728 * q ^ 2 * rp * s1 - (24 * X_n ^ 2 * s0 - 24 * X_n * Y_n * s1 + 4 * Y_n ^ 2 * s2) ≤
      1728 * q ^ 2 * (∑ t ∈ Ico m1 m2, g t) := by
  intro s0 s1 s2
  have hsum := sum_le_sum hpt
  rw [← mul_sum] at hsum
  have hmul6 := mul_le_mul_of_nonneg_left hsum (by omega : (0 : ℤ) ≤ 6)
  have hcard : ((Ico m1 m2).card : ℤ) = s0 := by
    rw [Nat.card_Ico]; dsimp only [s0]; exact Nat.cast_sub hle
  have hlhs_expand : 6 * (∑ t ∈ Ico m1 m2,
        (base288 - 576 * q ^ 2 * rp * (t : ℤ) - 4 * (X_n - Y_n * (t : ℤ)) ^ 2)) =
      6 * s0 * base288 - 1728 * q ^ 2 * rp * s1 -
        (24 * X_n ^ 2 * s0 - 24 * X_n * Y_n * s1 + 4 * Y_n ^ 2 * s2) := by
    have hrew : ∀ t ∈ Ico m1 m2,
        base288 - 576 * q ^ 2 * rp * (t : ℤ) - 4 * (X_n - Y_n * (t : ℤ)) ^ 2 =
        (base288 - 4 * X_n ^ 2) + (8 * X_n * Y_n - 576 * q ^ 2 * rp) * (t : ℤ) + (-4 * Y_n ^ 2) * (t : ℤ) ^ 2 := by
      intro t _; ring
    rw [sum_congr rfl hrew, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, hcard,
      ← mul_sum, ← mul_sum]
    have h1 := sum_Ico_linear_Z hle
    have h2 := sum_Ico_sq_Z hle
    dsimp only [s1, s2]
    linear_combination (3 * (8 * X_n * Y_n - 576 * q ^ 2 * rp)) * h1 + (-4 * Y_n ^ 2) * h2
  have hmul_rhs : 6 * (288 * q ^ 2 * ∑ t ∈ Ico m1 m2, g t) = 1728 * q ^ 2 * ∑ t ∈ Ico m1 m2, g t := by ring
  linarith

/-- Reusable summation of `48 * s1^2 * g t` over `Ico m1 m2` from an exact-denominator `8 * s1^2`
quadratic lower bound (`D_xy = 2 * s1`). -/
private theorem sum_Ico_phi8s_lower_u {m1 m2 : ℕ} {s1 rp base8 X1 Y1 : ℤ} {g : ℕ → ℤ}
    (hle : m1 ≤ m2)
    (hpt : ∀ t ∈ Ico m1 m2,
      base8 - 16 * s1 ^ 2 * rp * (t : ℤ) - (X1 - Y1 * (t : ℤ)) ^ 2 ≤ 8 * s1 ^ 2 * g t) :
    let s0 : ℤ := (m2 : ℤ) - (m1 : ℤ)
    let s1s : ℤ := (m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)
    let s2s : ℤ := (m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) -
                   (m1 : ℤ) * ((m1 : ℤ) - 1) * (2 * (m1 : ℤ) - 1)
    6 * s0 * (base8 - X1 ^ 2) + 3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * s1s - Y1 ^ 2 * s2s ≤
      48 * s1 ^ 2 * (∑ t ∈ Ico m1 m2, g t) := by
  intro s0 s1s s2s
  have hsum := sum_le_sum hpt
  rw [← mul_sum] at hsum
  have hmul6 := mul_le_mul_of_nonneg_left hsum (by omega : (0 : ℤ) ≤ 6)
  have hcard : ((Ico m1 m2).card : ℤ) = s0 := by
    rw [Nat.card_Ico]; dsimp only [s0]; exact Nat.cast_sub hle
  have hlhs_expand : 6 * (∑ t ∈ Ico m1 m2,
        (base8 - 16 * s1 ^ 2 * rp * (t : ℤ) - (X1 - Y1 * (t : ℤ)) ^ 2)) =
      6 * s0 * (base8 - X1 ^ 2) + 3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * s1s - Y1 ^ 2 * s2s := by
    have hrew : ∀ t ∈ Ico m1 m2,
        base8 - 16 * s1 ^ 2 * rp * (t : ℤ) - (X1 - Y1 * (t : ℤ)) ^ 2 =
        (base8 - X1 ^ 2) + (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * (t : ℤ) + (-Y1 ^ 2) * (t : ℤ) ^ 2 := by
      intro t _; ring
    rw [sum_congr rfl hrew, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, hcard,
      ← mul_sum, ← mul_sum]
    have h1 := sum_Ico_linear_Z hle
    have h2 := sum_Ico_sq_Z hle
    dsimp only [s1s, s2s]
    linear_combination (3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp)) * h1 + (-Y1 ^ 2) * h2
  have hmul_rhs : 6 * (8 * s1 ^ 2 * ∑ t ∈ Ico m1 m2, g t) = 48 * s1 ^ 2 * ∑ t ∈ Ico m1 m2, g t := by ring
  linarith

/-- Reusable summation of `96 * s1^2 * g t` over `Ico m1 m2` from a doubled `16 * s1^2` quadratic
lower bound (`2 * peel_e0 = Δ * (Δ + 1)`). -/
private theorem sum_Ico_phi16s_lower_u {m1 m2 : ℕ} {s1 rp base16 X1 Y1 : ℤ} {g : ℕ → ℤ}
    (hle : m1 ≤ m2)
    (hpt : ∀ t ∈ Ico m1 m2,
      base16 - 32 * s1 ^ 2 * rp * (t : ℤ) - 2 * (X1 - Y1 * (t : ℤ)) ^ 2 ≤ 16 * s1 ^ 2 * g t) :
    let s0 : ℤ := (m2 : ℤ) - (m1 : ℤ)
    let s1s : ℤ := (m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)
    let s2s : ℤ := (m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) -
                   (m1 : ℤ) * ((m1 : ℤ) - 1) * (2 * (m1 : ℤ) - 1)
    6 * s0 * (base16 - 2 * X1 ^ 2) + 6 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * s1s - 2 * Y1 ^ 2 * s2s ≤
      96 * s1 ^ 2 * (∑ t ∈ Ico m1 m2, g t) := by
  intro s0 s1s s2s
  have hsum := sum_le_sum hpt
  rw [← mul_sum] at hsum
  have hmul6 := mul_le_mul_of_nonneg_left hsum (by omega : (0 : ℤ) ≤ 6)
  have hcard : ((Ico m1 m2).card : ℤ) = s0 := by
    rw [Nat.card_Ico]; dsimp only [s0]; exact Nat.cast_sub hle
  have hlhs_expand : 6 * (∑ t ∈ Ico m1 m2,
        (base16 - 32 * s1 ^ 2 * rp * (t : ℤ) - 2 * (X1 - Y1 * (t : ℤ)) ^ 2)) =
      6 * s0 * (base16 - 2 * X1 ^ 2) + 6 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * s1s - 2 * Y1 ^ 2 * s2s := by
    have hrew : ∀ t ∈ Ico m1 m2,
        base16 - 32 * s1 ^ 2 * rp * (t : ℤ) - 2 * (X1 - Y1 * (t : ℤ)) ^ 2 =
        (base16 - 2 * X1 ^ 2) + (4 * X1 * Y1 - 32 * s1 ^ 2 * rp) * (t : ℤ) + (-2 * Y1 ^ 2) * (t : ℤ) ^ 2 := by
      intro t _; ring
    rw [sum_congr rfl hrew, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, hcard,
      ← mul_sum, ← mul_sum]
    have h1 := sum_Ico_linear_Z hle
    have h2 := sum_Ico_sq_Z hle
    dsimp only [s1s, s2s]
    linear_combination (3 * (4 * X1 * Y1 - 32 * s1 ^ 2 * rp)) * h1 + (-2 * Y1 ^ 2) * h2
  have hmul_rhs : 6 * (16 * s1 ^ 2 * ∑ t ∈ Ico m1 m2, g t) = 96 * s1 ^ 2 * ∑ t ∈ Ico m1 m2, g t := by ring
  linarith

/-- Pointwise `deltaDeltaR` lower bound on `f (k - t)` for ANY `d ∈ ds`! -/
private theorem f_delta_ge_dp_pair {q Δ k b nCard e x d t dTop : ℕ} {ds : List ℕ}
    (hΔ1 : 1 ≤ Δ) (hd : d ∈ ds) (htk : t < k) (hdTop : dTop ≤ 1)
    (hNx : nCard + x = (q + Δ - dTop) + e) :
    (dpMonoSubdiag q (q + Δ) d (q - b) (pLinC (q + Δ) 1) t : ℤ) +
        (dpMonoSubdiag q (q + Δ) d b (pLinC (q + Δ) 1) t : ℤ) -
        2 * ((q + Δ - 1 : ℕ) : ℤ) * (t : ℤ) - 2 - 2 * ((billDelta q Δ e nCard d : ℤ) + (x : ℤ) - (e : ℤ)) ≤
      (gSuperDelta q Δ k b nCard e (pLinC (q + Δ) 1) ds (k - t) : ℤ) -
        2 * ((pLinC (q + Δ) 1 (k - (k - t) + 1) : ℤ) - (nCard : ℤ)) := by
  have hksub : k - (k - t) = t := by omega
  have h1 : (dpMonoSubdiag q (q + Δ) d (q - b) (pLinC (q + Δ) 1) t : ℤ) - (billDelta q Δ e nCard d : ℤ) ≤
      (max (ellTrue (q + Δ) k (q - b) nCard e (pLinC (q + Δ) 1) (k - t))
           (deltaMaxDeltaR q Δ k (q - b) nCard e (pLinC (q + Δ) 1) ds (k - t)) : ℤ) := by
    have hdm := (deltaMaxDeltaR_ge_mem (q := q) (Δ := Δ) (k := k) (R := q - b) (nCard := nCard)
      (loss := e) (P := pLinC (q + Δ) 1) (j := k - t) hd).trans
      (le_max_right (ellTrue (q + Δ) k (q - b) nCard e (pLinC (q + Δ) 1) (k - t)) _)
    unfold deltaDeltaR at hdm; rw [hksub] at hdm
    have hdmZ : ((dpMonoSubdiag q (q + Δ) d (q - b) (pLinC (q + Δ) 1) t - billDelta q Δ e nCard d : ℕ) : ℤ) ≤
        (max (ellTrue (q + Δ) k (q - b) nCard e (pLinC (q + Δ) 1) (k - t))
             (deltaMaxDeltaR q Δ k (q - b) nCard e (pLinC (q + Δ) 1) ds (k - t)) : ℤ) := by
      exact_mod_cast hdm
    omega
  have h2 : (dpMonoSubdiag q (q + Δ) d b (pLinC (q + Δ) 1) t : ℤ) - (billDelta q Δ e nCard d : ℤ) ≤
      (max (ellTrue (q + Δ) k b nCard e (pLinC (q + Δ) 1) (k - t))
           (deltaMaxDeltaR q Δ k b nCard e (pLinC (q + Δ) 1) ds (k - t)) : ℤ) := by
    have hdm := (deltaMaxDeltaR_ge_mem (q := q) (Δ := Δ) (k := k) (R := b) (nCard := nCard)
      (loss := e) (P := pLinC (q + Δ) 1) (j := k - t) hd).trans
      (le_max_right (ellTrue (q + Δ) k b nCard e (pLinC (q + Δ) 1) (k - t)) _)
    unfold deltaDeltaR at hdm; rw [hksub] at hdm
    have hdmZ : ((dpMonoSubdiag q (q + Δ) d b (pLinC (q + Δ) 1) t - billDelta q Δ e nCard d : ℕ) : ℤ) ≤
        (max (ellTrue (q + Δ) k b nCard e (pLinC (q + Δ) 1) (k - t))
             (deltaMaxDeltaR q Δ k b nCard e (pLinC (q + Δ) 1) ds (k - t)) : ℤ) := by
      exact_mod_cast hdm
    omega
  have hp_eq : (pLinC (q + Δ) 1 (k - (k - t) + 1) : ℤ) =
      ((q + Δ - 1 : ℕ) : ℤ) * (t : ℤ) + ((q + Δ - 1 : ℕ) : ℤ) + 1 := by
    rw [hksub]; unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte]; push_cast; ring
  have hNxZ : (nCard : ℤ) + (x : ℤ) + (dTop : ℤ) = ((q + Δ : ℕ) : ℤ) + (e : ℤ) := by
    have : nCard + x + dTop = q + Δ + e := by omega
    exact_mod_cast this
  have hrZ : ((q + Δ - 1 : ℕ) : ℤ) = ((q + Δ : ℕ) : ℤ) - 1 := Nat.cast_sub (by omega)
  have hdTopZ : (dTop : ℤ) ≤ 1 := by exact_mod_cast hdTop
  unfold gSuperDelta; push_cast
  linarith

/-! ### 4. Pure-ℤ Cubic Bernstein Certificates (`1 ≤ Δ`, `65 ≤ q`, `57 + 4 * Δ ≤ q`) -/

private def bernB0 (c3 c2 c1 c0 N D : ℤ) : ℤ :=
  c3 * N ^ 3 + c2 * D * N ^ 2 + c1 * D ^ 2 * N + c0 * D ^ 3

private def bernB1 (c3 c2 c1 c0 N D : ℤ) : ℤ :=
  3 * bernB0 c3 c2 c1 c0 N D + (-3 * c3 * N ^ 2 - 2 * c2 * D * N - c1 * D ^ 2) * D

private def bernB2 (c3 c2 c1 c0 N D : ℤ) : ℤ :=
  3 * bernB0 c3 c2 c1 c0 N D + 2 * (-3 * c3 * N ^ 2 - 2 * c2 * D * N - c1 * D ^ 2) * D +
    (3 * c3 * N + c2 * D) * D ^ 2

private def bernB3 (c3 c2 c1 c0 N D : ℤ) : ℤ :=
  c3 * (N - D) ^ 3 + c2 * D * (N - D) ^ 2 + c1 * D ^ 2 * (N - D) + c0 * D ^ 3

private theorem cubic_bernstein_id (a0 a1 a2 a3 r f D : ℤ) (hfr : f + r = D) :
    D ^ 3 * (a0 + a1 * r + a2 * r ^ 2 + a3 * r ^ 3) =
      a0 * f ^ 3 + (3 * a0 + a1 * D) * r * f ^ 2 +
        (3 * a0 + 2 * a1 * D + a2 * D ^ 2) * r ^ 2 * f +
        (a0 + a1 * D + a2 * D ^ 2 + a3 * D ^ 3) * r ^ 3 := by
  rw [← hfr]; ring

private theorem cubic_m_bernstein_pos {c3 c2 c1 c0 m N D r f : ℤ}
    (hr : 0 ≤ r) (hf : 0 ≤ f) (hD : 0 < D) (hfr : f + r = D) (hX : D * m = N - r)
    (hb0 : 1 ≤ bernB0 c3 c2 c1 c0 N D) (hb1 : 3 ≤ bernB1 c3 c2 c1 c0 N D)
    (hb2 : 3 ≤ bernB2 c3 c2 c1 c0 N D) (hb3 : 1 ≤ bernB3 c3 c2 c1 c0 N D) :
    0 < c3 * m ^ 3 + c2 * m ^ 2 + c1 * m + c0 := by
  set a0 : ℤ := bernB0 c3 c2 c1 c0 N D
  set a1 : ℤ := -3 * c3 * N ^ 2 - 2 * c2 * D * N - c1 * D ^ 2
  set a2 : ℤ := 3 * c3 * N + c2 * D
  set a3 : ℤ := -c3
  have hmul : D ^ 3 * (c3 * m ^ 3 + c2 * m ^ 2 + c1 * m + c0) =
      a0 + a1 * r + a2 * r ^ 2 + a3 * r ^ 3 := by
    have h1 : D ^ 3 * (c3 * m ^ 3 + c2 * m ^ 2 + c1 * m + c0) =
        c3 * (D * m) ^ 3 + c2 * D * (D * m) ^ 2 + c1 * D ^ 2 * (D * m) + c0 * D ^ 3 := by ring
    rw [h1, hX]; dsimp only [a0, a1, a2, a3, bernB0]; ring
  have hid := cubic_bernstein_id a0 a1 a2 a3 r f D hfr
  have hb3' : 1 ≤ a0 + a1 * D + a2 * D ^ 2 + a3 * D ^ 3 := by
    have : a0 + a1 * D + a2 * D ^ 2 + a3 * D ^ 3 = bernB3 c3 c2 c1 c0 N D := by
      dsimp only [a0, a1, a2, a3, bernB0, bernB3]; ring
    linarith
  have h1 : f ^ 3 ≤ a0 * f ^ 3 := le_mul_of_one_le_left (by positivity) hb0
  have h2 : 3 * r * f ^ 2 ≤ (3 * a0 + a1 * D) * r * f ^ 2 := by
    have h2' := mul_le_mul_of_nonneg_right (show 3 ≤ 3 * a0 + a1 * D by dsimp only [a0, a1, bernB1] at hb1 ⊢; linarith)
      (show 0 ≤ r * f ^ 2 by positivity)
    have hidL : 3 * (r * f ^ 2) = 3 * r * f ^ 2 := by ring
    have hidR : (3 * a0 + a1 * D) * (r * f ^ 2) = (3 * a0 + a1 * D) * r * f ^ 2 := by ring
    linarith
  have h3 : 3 * r ^ 2 * f ≤ (3 * a0 + 2 * a1 * D + a2 * D ^ 2) * r ^ 2 * f := by
    have h3' := mul_le_mul_of_nonneg_right (show 3 ≤ 3 * a0 + 2 * a1 * D + a2 * D ^ 2 by dsimp only [a0, a1, a2, bernB2] at hb2 ⊢; linarith)
      (show 0 ≤ r ^ 2 * f by positivity)
    have hidL : 3 * (r ^ 2 * f) = 3 * r ^ 2 * f := by ring
    have hidR : (3 * a0 + 2 * a1 * D + a2 * D ^ 2) * (r ^ 2 * f) = (3 * a0 + 2 * a1 * D + a2 * D ^ 2) * r ^ 2 * f := by ring
    linarith
  have h4 : r ^ 3 ≤ (a0 + a1 * D + a2 * D ^ 2 + a3 * D ^ 3) * r ^ 3 :=
    le_mul_of_one_le_left (by positivity) hb3'
  have hsum : f ^ 3 + 3 * r * f ^ 2 + 3 * r ^ 2 * f + r ^ 3 = D ^ 3 := by rw [← hfr]; ring
  have hposD : 0 < D ^ 3 := by positivity
  have hpos1 : 0 < D ^ 3 * (a0 + a1 * r + a2 * r ^ 2 + a3 * r ^ 3) := by linarith
  have hpos2 := pos_of_mul_pos_right hpos1 hposD.le
  rw [← hmul] at hpos2
  exact pos_of_mul_pos_right hpos2 hposD.le

private theorem cubic_m_bernstein_ge_end {c3 c2 c1 c0 m N D r f : ℤ}
    (hr : 0 ≤ r) (hf : 0 ≤ f) (hD : 0 < D) (hfr : f + r = D) (hX : D * m = N - r)
    (hb0 : 0 ≤ bernB0 c3 c2 c1 c0 N D - bernB3 c3 c2 c1 c0 N D)
    (hb1 : 0 ≤ bernB1 c3 c2 c1 c0 N D - 3 * bernB3 c3 c2 c1 c0 N D)
    (hb2 : 0 ≤ bernB2 c3 c2 c1 c0 N D - 3 * bernB3 c3 c2 c1 c0 N D) :
    bernB3 c3 c2 c1 c0 N D ≤ D ^ 3 * (c3 * m ^ 3 + c2 * m ^ 2 + c1 * m + c0) := by
  set a0 : ℤ := bernB0 c3 c2 c1 c0 N D
  set a1 : ℤ := -3 * c3 * N ^ 2 - 2 * c2 * D * N - c1 * D ^ 2
  set a2 : ℤ := 3 * c3 * N + c2 * D
  set a3 : ℤ := -c3
  set b3 : ℤ := bernB3 c3 c2 c1 c0 N D
  have hmul : D ^ 3 * (c3 * m ^ 3 + c2 * m ^ 2 + c1 * m + c0) =
      a0 + a1 * r + a2 * r ^ 2 + a3 * r ^ 3 := by
    have h1 : D ^ 3 * (c3 * m ^ 3 + c2 * m ^ 2 + c1 * m + c0) =
        c3 * (D * m) ^ 3 + c2 * D * (D * m) ^ 2 + c1 * D ^ 2 * (D * m) + c0 * D ^ 3 := by ring
    rw [h1, hX]; dsimp only [a0, a1, a2, a3, bernB0]; ring
  have hid := cubic_bernstein_id a0 a1 a2 a3 r f D hfr
  have hb3eq : a0 + a1 * D + a2 * D ^ 2 + a3 * D ^ 3 = b3 := by
    dsimp only [a0, a1, a2, a3, b3, bernB0, bernB3]; ring
  have hsum : D ^ 3 * b3 = b3 * f ^ 3 + 3 * b3 * r * f ^ 2 + 3 * b3 * r ^ 2 * f + b3 * r ^ 3 := by
    rw [← hfr]; ring
  have h1 : b3 * f ^ 3 ≤ a0 * f ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : 3 * b3 * r * f ^ 2 ≤ (3 * a0 + a1 * D) * r * f ^ 2 := by
    have h2' := mul_le_mul_of_nonneg_right (show 3 * b3 ≤ 3 * a0 + a1 * D by dsimp only [a0, a1, b3, bernB1] at hb1 ⊢; linarith)
      (show 0 ≤ r * f ^ 2 by positivity)
    have hidL : 3 * b3 * (r * f ^ 2) = 3 * b3 * r * f ^ 2 := by ring
    have hidR : (3 * a0 + a1 * D) * (r * f ^ 2) = (3 * a0 + a1 * D) * r * f ^ 2 := by ring
    linarith
  have h3 : 3 * b3 * r ^ 2 * f ≤ (3 * a0 + 2 * a1 * D + a2 * D ^ 2) * r ^ 2 * f := by
    have h3' := mul_le_mul_of_nonneg_right (show 3 * b3 ≤ 3 * a0 + 2 * a1 * D + a2 * D ^ 2 by dsimp only [a0, a1, a2, b3, bernB2] at hb2 ⊢; linarith)
      (show 0 ≤ r ^ 2 * f by positivity)
    have hidL : 3 * b3 * (r ^ 2 * f) = 3 * b3 * r ^ 2 * f := by ring
    have hidR : (3 * a0 + 2 * a1 * D + a2 * D ^ 2) * (r ^ 2 * f) = (3 * a0 + 2 * a1 * D + a2 * D ^ 2) * r ^ 2 * f := by ring
    linarith
  have h4 : b3 * r ^ 3 = (a0 + a1 * D + a2 * D ^ 2 + a3 * D ^ 3) * r ^ 3 := by rw [hb3eq]
  have hle : D ^ 3 * b3 ≤ D ^ 3 * (a0 + a1 * r + a2 * r ^ 2 + a3 * r ^ 3) := by linarith
  have hle2 := le_of_mul_le_mul_left hle (by positivity : 0 < D ^ 3)
  linarith

private def gC3 (r4 d1 D : ℤ) : ℤ :=
  let q := 4 * d1 + r4
  let rp := q + D - 1
  let s1 := d1 - 1
  let Y1 := 2 * (rp - s1)
  2 * Y1 ^ 2

private def gC2 (r4 d1 D : ℤ) : ℤ :=
  let q := 4 * d1 + r4
  let rp := q + D - 1
  let s1 := d1 - 1
  let X1 := 2 * s1 ^ 2 + (4 - q) * s1 + 2 * (q - 1) * d1
  let Y1 := 2 * (rp - s1)
  (-48) * s1 ^ 3 - 3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) - 3 * Y1 ^ 2

private def gC1 (r4 d1 D : ℤ) : ℤ :=
  let q := 4 * d1 + r4
  let rp := q + D - 1
  let s1 := d1 - 1
  let X1 := 2 * s1 ^ 2 + (4 - q) * s1 + 2 * (q - 1) * d1
  let Y1 := 2 * (rp - s1)
  let b0 := 8 * s1 ^ 2 * (2 * q * d1 - 2 - 2 * d1 ^ 2) - s1 ^ 2
  48 * s1 ^ 2 * (q * s1 - 2 * d1 ^ 2 + s1) - 6 * (b0 - X1 ^ 2) +
    3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) + Y1 ^ 2

private def gN1 (r4 aRem d1 D : ℤ) : ℤ :=
  let q := 4 * d1 + r4
  let rp := q + D - 1
  let s1 := d1 - 1
  let a := 2 * d1 + aRem
  (q - s1) * d1 - (a - 1) * s1 + (rp - s1)

private def gD1 (r4 d1 D : ℤ) : ℤ := 4 * d1 + r4 + D - 1 - (d1 - 1)

private def e0C3 (r4 d1 D : ℤ) : ℤ :=
  let q := 4 * d1 + r4
  let rp := q + D - 1
  let s1 := d1 - 1
  let Y1 := 2 * (rp - s1)
  (rp - s1) ^ 3 * (rp * (-4 * Y1 ^ 2))

private def e0C2 (r4 d1 D : ℤ) : ℤ :=
  let q := 4 * d1 + r4
  let rp := q + D - 1
  let s1 := d1 - 1
  let X1 := 2 * s1 ^ 2 + (4 - q) * s1 + 2 * (q - 1) * d1
  let Y1 := 2 * (rp - s1)
  (rp - s1) ^ 3 * (rp * (6 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) + 6 * Y1 ^ 2))

private def e0C1 (r4 d1 D : ℤ) : ℤ :=
  let q := 4 * d1 + r4
  let rp := q + D - 1
  let s1 := d1 - 1
  let X1 := 2 * s1 ^ 2 + (4 - q) * s1 + 2 * (q - 1) * d1
  let Y1 := 2 * (rp - s1)
  let b16 := 8 * s1 ^ 2 * (4 * q * d1 - 4 - 4 * d1 ^ 2 - 2 * D * (D + 1)) - 2 * s1 ^ 2
  (rp - s1) ^ 3 * (rp * (6 * (b16 - 2 * X1 ^ 2) - 6 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) - 2 * Y1 ^ 2))

private def e0C0 (r4 aRem kRem d1 D : ℤ) : ℤ :=
  let q := 4 * d1 + r4
  let r := q + D
  let rp := q + D - 1
  let s1 := d1 - 1
  let km := 2 * d1 + kRem
  (rp - s1) ^ 3 * (-96 * s1 ^ 2 * r * km * (r + km - 2)) +
    2 * rp * bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D)

private def b1C3 (r4 d1 D : ℤ) : ℤ :=
  let q := 4 * d1 + r4
  let rp := q + D - 1
  let s1 := d1 - 1
  let Y1 := 2 * (rp - s1)
  (rp - s1) ^ 3 * (8 * rp * (-2 * Y1 ^ 2))

private def b1C2 (r4 d1 D : ℤ) : ℤ :=
  let q := 4 * d1 + r4
  let rp := q + D - 1
  let s1 := d1 - 1
  let X1 := 2 * s1 ^ 2 + (4 - q) * s1 + 2 * (q - 1) * d1
  let Y1 := 2 * (rp - s1)
  (rp - s1) ^ 3 * (8 * rp * (3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) + 3 * Y1 ^ 2))

private def b1C1 (r4 d1 D : ℤ) : ℤ :=
  let q := 4 * d1 + r4
  let rp := q + D - 1
  let s1 := d1 - 1
  let X1 := 2 * s1 ^ 2 + (4 - q) * s1 + 2 * (q - 1) * d1
  let Y1 := 2 * (rp - s1)
  let b8 := 8 * s1 ^ 2 * (2 * q * d1 - 2 - 2 * d1 ^ 2 - 2 * D) - s1 ^ 2
  (rp - s1) ^ 3 * (8 * rp * (6 * (b8 - X1 ^ 2) - 3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) - Y1 ^ 2))

private def b1C0 (r4 aRem kRem d1 D : ℤ) : ℤ :=
  let q := 4 * d1 + r4
  let r := q + D
  let rp := q + D - 1
  let s1 := d1 - 1
  let km := 2 * d1 + kRem
  (rp - s1) ^ 3 * (-48 * s1 ^ 2 * (8 * r * km * (r + km - 2) + 7 * r ^ 2)) +
    8 * rp * bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D)

private def b2C3 (q D : ℤ) : ℤ :=
  let rp := q + D - 1
  let Y2 := 6 * (3 * rp - q)
  (-64) * rp * Y2 ^ 2

private def b2C2 (q D : ℤ) : ℤ :=
  let rp := q + D - 1
  let X2 := q * (5 * q + 19)
  let Y2 := 6 * (3 * rp - q)
  8 * rp * (24 * X2 * Y2 - 1728 * q ^ 2 * rp + 12 * Y2 ^ 2)

private def b2C1 (q D : ℤ) : ℤ :=
  let rp := q + D - 1
  let X2 := q * (5 * q + 19)
  let Y2 := 6 * (3 * rp - q)
  let base288 := 64 * q ^ 2 * (q - 2) * (2 * q + 2) - 576 * q ^ 2 * (1 + D) - 36 * q ^ 2
  8 * rp * (6 * base288 - 24 * X2 ^ 2 + 1728 * q ^ 2 * rp - 24 * X2 * Y2 - 4 * Y2 ^ 2) +
    1728 * q ^ 2 * rp * (q - 7) ^ 2

private def b2C0 (q D : ℤ) : ℤ :=
  let r := q + D
  (-2) * 1728 * q ^ 2 * r * (q - 2) * (q - 7) - 2 * 1728 * q ^ 2 * r * (q - 2) * (2 * r + q - 6)

private def cC3 (q D : ℤ) : ℤ :=
  let rp := q + D - 1
  let Y2 := 6 * (3 * rp - q)
  (-32) * rp * Y2 ^ 2

private def cC2 (q D : ℤ) : ℤ :=
  let rp := q + D - 1
  let X2 := q * (5 * q + 19)
  let Y2 := 6 * (3 * rp - q)
  4 * rp * (24 * X2 * Y2 - 1728 * q ^ 2 * rp + 12 * Y2 ^ 2)

private def cC1 (q D : ℤ) : ℤ :=
  let r := q + D
  let rp := q + D - 1
  let X2 := q * (5 * q + 19)
  let Y2 := 6 * (3 * rp - q)
  let base288 := 192 * q ^ 2 * (q - 1) * (q - 2) - 576 * q ^ 2 - 288 * q * (4 * r ^ 2 - 4 * r + 1 - q ^ 2) - 36 * q ^ 2
  4 * rp * (6 * base288 - 24 * X2 ^ 2 + 1728 * q ^ 2 * rp - 24 * X2 * Y2 - 4 * Y2 ^ 2)

private def cC0 (q D : ℤ) : ℤ :=
  let r := q + D
  (-1728) * q ^ 2 * r * (q - 2) * (6 * r + q - 10)

/-- Pure-kernel univariate integer polynomial evaluation (Horner form) for certificate reflection. -/
private def p1Eval (p : List ℤ) (v : ℤ) : ℤ :=
  p.foldr (fun c acc => c + v * acc) 0

/-- Strict CPS normal-form forcing for `List ℤ` in the Lean 4 kernel (eliminates call-by-name blowup). -/
private def nfP1 {α : Type} : List ℤ → (List ℤ → α) → α
  | [], k => k []
  | a :: as, k =>
    match a with
    | .ofNat n => nfP1 as (fun as' => k (.ofNat n :: as'))
    | .negSucc n => nfP1 as (fun as' => k (.negSucc n :: as'))

/-- Strict CPS normal-form forcing for `List (List ℤ)` in the Lean 4 kernel. -/
private def nfP2 {α : Type} : List (List ℤ) → (List (List ℤ) → α) → α
  | [], k => k []
  | r :: rs, k => nfP1 r (fun r' => nfP2 rs (fun rs' => k (r' :: rs')))

private theorem nfP1_eq {α : Type} (p : List ℤ) (k : List ℤ → α) : nfP1 p k = k p := by
  induction p generalizing k with
  | nil => rfl
  | cons a as ih => cases a <;> exact ih _

private theorem nfP2_eq {α : Type} (p : List (List ℤ)) (k : List (List ℤ) → α) : nfP2 p k = k p := by
  induction p generalizing k with
  | nil => rfl
  | cons r rs ih => simp only [nfP2, nfP1_eq]; exact ih _

private def p1Add : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => Int.add x y :: p1Add xs ys

private def p1Scale (c : ℤ) (xs : List ℤ) : List ℤ :=
  match c with
  | .ofNat 0 => []
  | _ => xs.map (Int.mul c)

private def p1Mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => p1Add (p1Scale x ys) (0 :: p1Mul xs ys)

private def intNonneg : ℤ → Bool
  | .ofNat _ => true
  | .negSucc _ => false

/-- Pure-kernel bivariate integer polynomial evaluation `∑_i ∑_j c_{i,j} u^i v^j` (nested Horner). -/
private def p2Eval (p : List (List ℤ)) (u v : ℤ) : ℤ :=
  p.foldr (fun row acc => p1Eval row v + u * acc) 0

private def p2Add : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => p1Add x y :: p2Add xs ys

private def p2Neg (p : List (List ℤ)) : List (List ℤ) :=
  p.map (fun r => r.map Int.neg)

private def p2Sub (p q : List (List ℤ)) : List (List ℤ) :=
  p2Add p (p2Neg q)

private def p2ScaleC (c : ℤ) (p : List (List ℤ)) : List (List ℤ) :=
  match c with
  | .ofNat 0 => []
  | _ => p.map (fun r => r.map (Int.mul c))

private def p2Scale1 (r : List ℤ) (q : List (List ℤ)) : List (List ℤ) :=
  match r with
  | [] => []
  | _ => q.map (p1Mul r)

private def p2Mul : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | r :: rs, q => p2Add (p2Scale1 r q) ([] :: p2Mul rs q)

private def p2Const (c : ℤ) : List (List ℤ) :=
  match c with
  | .ofNat 0 => []
  | _ => [[c]]
private def p2V : List (List ℤ) := [[0, 1]]
private def p2U : List (List ℤ) := [[], [1]]
private def p2Sq (p : List (List ℤ)) : List (List ℤ) := p2Mul p p

private def p2AllNonneg (p : List (List ℤ)) : Bool :=
  p.all (fun row => row.all intNonneg)

private theorem p1Eval_nil (v : ℤ) : p1Eval [] v = 0 := rfl
private theorem p1Eval_cons (c : ℤ) (p : List ℤ) (v : ℤ) :
    p1Eval (c :: p) v = c + v * p1Eval p v := rfl

private theorem p1Eval_add (p q : List ℤ) (v : ℤ) :
    p1Eval (p1Add p q) v = p1Eval p v + p1Eval q v := by
  induction p generalizing q with
  | nil => simp [p1Add, p1Eval]
  | cons x xs ih =>
    cases q with
    | nil => simp [p1Add, p1Eval]
    | cons y ys =>
      simp only [p1Add, p1Eval_cons, ih]
      change (x + y) + v * (p1Eval xs v + p1Eval ys v) = (x + v * p1Eval xs v) + (y + v * p1Eval ys v)
      ring

private theorem p1Eval_scale (c : ℤ) (p : List ℤ) (v : ℤ) :
    p1Eval (p1Scale c p) v = c * p1Eval p v := by
  have hmap : ∀ (k : ℤ) (l : List ℤ), p1Eval (l.map (Int.mul k)) v = k * p1Eval l v := by
    intro k l
    induction l with
    | nil => simp [p1Eval]
    | cons x xs ih =>
      simp only [List.map_cons, p1Eval_cons, ih]
      change k * x + v * (k * p1Eval xs v) = k * (x + v * p1Eval xs v)
      ring
  cases c with
  | ofNat n =>
    cases n with
    | zero => show p1Eval [] v = (0 : ℤ) * p1Eval p v; simp [p1Eval]
    | succ m => exact hmap _ p
  | negSucc n => exact hmap _ p

private theorem p1Eval_mul (p q : List ℤ) (v : ℤ) :
    p1Eval (p1Mul p q) v = p1Eval p v * p1Eval q v := by
  induction p with
  | nil => simp [p1Mul, p1Eval]
  | cons x xs ih =>
    simp only [p1Mul, p1Eval_add, p1Eval_scale, p1Eval_cons, ih]; ring

private theorem intNonneg_le {c : ℤ} (h : intNonneg c = true) : 0 ≤ c := by
  cases c with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n => simp [intNonneg] at h

private theorem p1Eval_nonneg {p : List ℤ} {v : ℤ} (hv : 0 ≤ v)
    (h : p.all intNonneg = true) : 0 ≤ p1Eval p v := by
  induction p with
  | nil => simp [p1Eval]
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [p1Eval_cons]
    have hx : 0 ≤ x := intNonneg_le h.1
    have hxs : 0 ≤ p1Eval xs v := ih h.2
    nlinarith only [hv, hx, hxs]

private theorem p2Eval_nil (u v : ℤ) : p2Eval [] u v = 0 := rfl
private theorem p2Eval_cons (r : List ℤ) (p : List (List ℤ)) (u v : ℤ) :
    p2Eval (r :: p) u v = p1Eval r v + u * p2Eval p u v := rfl

private theorem p2Eval_add (p q : List (List ℤ)) (u v : ℤ) :
    p2Eval (p2Add p q) u v = p2Eval p u v + p2Eval q u v := by
  induction p generalizing q with
  | nil => simp [p2Add, p2Eval]
  | cons x xs ih =>
    cases q with
    | nil => simp [p2Add, p2Eval]
    | cons y ys => simp only [p2Add, p2Eval_cons, p1Eval_add, ih]; ring

private theorem p2Eval_neg (p : List (List ℤ)) (u v : ℤ) :
    p2Eval (p2Neg p) u v = -p2Eval p u v := by
  have h1 : ∀ r : List ℤ, p1Eval (r.map Int.neg) v = -p1Eval r v := by
    intro r
    induction r with
    | nil => simp [p1Eval]
    | cons x xs ih =>
      simp only [List.map_cons, p1Eval_cons, ih]
      change (-x) + v * (-p1Eval xs v) = -(x + v * p1Eval xs v)
      ring
  induction p with
  | nil => simp [p2Neg, p2Eval]
  | cons r rs ih =>
    simp only [p2Neg, List.map_cons, p2Eval_cons, h1] at ih ⊢
    rw [ih]; ring

private theorem p2Eval_sub (p q : List (List ℤ)) (u v : ℤ) :
    p2Eval (p2Sub p q) u v = p2Eval p u v - p2Eval q u v := by
  simp only [p2Sub, p2Eval_add, p2Eval_neg]; ring

private theorem p2Eval_scaleC (c : ℤ) (p : List (List ℤ)) (u v : ℤ) :
    p2Eval (p2ScaleC c p) u v = c * p2Eval p u v := by
  have hmap : ∀ (k : ℤ) (q : List (List ℤ)), p2Eval (q.map (fun r => r.map (Int.mul k))) u v = k * p2Eval q u v := by
    intro k q
    have h1 : ∀ r : List ℤ, p1Eval (r.map (Int.mul k)) v = k * p1Eval r v := by
      intro r
      induction r with
      | nil => simp [p1Eval]
      | cons x xs ih =>
        simp only [List.map_cons, p1Eval_cons, ih]
        change k * x + v * (k * p1Eval xs v) = k * (x + v * p1Eval xs v)
        ring
    induction q with
    | nil => simp [p2Eval]
    | cons r rs ih => simp only [List.map_cons, p2Eval_cons, h1, ih]; ring
  cases c with
  | ofNat n =>
    cases n with
    | zero => show p2Eval [] u v = (0 : ℤ) * p2Eval p u v; simp [p2Eval]
    | succ m => exact hmap _ p
  | negSucc n => exact hmap _ p

private theorem p2Eval_scale1 (r : List ℤ) (q : List (List ℤ)) (u v : ℤ) :
    p2Eval (p2Scale1 r q) u v = p1Eval r v * p2Eval q u v := by
  cases r with
  | nil => simp [p2Scale1, p2Eval, p1Eval]
  | cons a as =>
    induction q with
    | nil => simp [p2Scale1, p2Eval]
    | cons s ss ih =>
      simp only [p2Scale1, List.map_cons, p2Eval_cons, p1Eval_mul] at ih ⊢
      rw [ih]; ring

private theorem p2Eval_mul (p q : List (List ℤ)) (u v : ℤ) :
    p2Eval (p2Mul p q) u v = p2Eval p u v * p2Eval q u v := by
  induction p with
  | nil => simp [p2Mul, p2Eval]
  | cons r rs ih =>
    simp only [p2Mul, p2Eval_add, p2Eval_scale1, p2Eval_cons, p1Eval_nil, ih]; ring

private theorem p2Eval_sq (p : List (List ℤ)) (u v : ℤ) :
    p2Eval (p2Sq p) u v = (p2Eval p u v) ^ 2 := by
  rw [p2Sq, p2Eval_mul, sq]

private theorem p2Eval_const (c u v : ℤ) : p2Eval (p2Const c) u v = c := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ m =>
      change (Int.ofNat (m + 1) + v * 0) + u * 0 = Int.ofNat (m + 1)
      ring
  | negSucc n =>
    change (Int.negSucc n + v * 0) + u * 0 = Int.negSucc n
    ring

private theorem p2Eval_u (u v : ℤ) : p2Eval p2U u v = u := by
  simp [p2U, p2Eval, p1Eval]

private theorem p2Eval_v (u v : ℤ) : p2Eval p2V u v = v := by
  simp [p2V, p2Eval, p1Eval]

private theorem p2Eval_nonneg {p : List (List ℤ)} {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : p2AllNonneg p = true) : 0 ≤ p2Eval p u v := by
  induction p with
  | nil => simp [p2Eval]
  | cons r rs ih =>
    simp only [p2AllNonneg, List.all_cons, Bool.and_eq_true] at h
    rw [p2Eval_cons]
    have hr : 0 ≤ p1Eval r v := p1Eval_nonneg hv h.1
    have hrs : 0 ≤ p2Eval rs u v := ih h.2
    nlinarith only [hu, hr, hrs]

private theorem nfP2_eval {p : List (List ℤ)} {k : List (List ℤ) → Bool} {u v : ℤ}
    (h : nfP2 p k = true) : ∃ x, p2Eval x u v = p2Eval p u v ∧ k x = true :=
  ⟨p, rfl, by rwa [nfP2_eq] at h⟩

private def p2BernCheck (c3 c2 c1 c0 N D : List (List ℤ)) (k0 k1 k2 k3 : ℤ) : Bool :=
  nfP2 c3 fun c3 => nfP2 c2 fun c2 => nfP2 c1 fun c1 => nfP2 c0 fun c0 =>
  nfP2 N fun N => nfP2 D fun D =>
  nfP2 (p2Sq N) fun N2 =>
  nfP2 (p2Mul N2 N) fun N3 =>
  nfP2 (p2Sq D) fun D2 =>
  nfP2 (p2Mul D2 D) fun D3 =>
  nfP2 (p2Mul c3 N2) fun c3N2 =>
  nfP2 (p2Mul (p2Mul c2 D) N) fun c2DN =>
  nfP2 (p2Mul c1 D2) fun c1D2 =>
  nfP2 (p2Add (p2Add (p2Mul c3 N3) (p2Mul c2DN N)) (p2Add (p2Mul c1D2 N) (p2Mul c0 D3))) fun b0 =>
  nfP2 (p2Mul (p2Sub (p2Sub (p2ScaleC (-3) c3N2) (p2ScaleC 2 c2DN)) c1D2) D) fun a1D =>
  nfP2 (p2Mul (p2Add (p2ScaleC 3 (p2Mul c3 N)) (p2Mul c2 D)) D2) fun a2D2 =>
  nfP2 (p2ScaleC 3 b0) fun b0_3 =>
  p2AllNonneg (p2Sub b0 (p2Const k0)) &&
  p2AllNonneg (p2Sub (p2Add b0_3 a1D) (p2Const k1)) &&
  p2AllNonneg (p2Sub (p2Add (p2Add b0_3 (p2ScaleC 2 a1D)) a2D2) (p2Const k2)) &&
  p2AllNonneg (p2Sub (p2Sub (p2Add (p2Add b0 a1D) a2D2) (p2Mul c3 D3)) (p2Const k3))

private theorem p2BernCheck_sound {c3 c2 c1 c0 N D : List (List ℤ)} {k0 k1 k2 k3 u v : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : p2BernCheck c3 c2 c1 c0 N D k0 k1 k2 k3 = true) :
    k0 ≤ bernB0 (p2Eval c3 u v) (p2Eval c2 u v) (p2Eval c1 u v) (p2Eval c0 u v) (p2Eval N u v) (p2Eval D u v) ∧
    k1 ≤ bernB1 (p2Eval c3 u v) (p2Eval c2 u v) (p2Eval c1 u v) (p2Eval c0 u v) (p2Eval N u v) (p2Eval D u v) ∧
    k2 ≤ bernB2 (p2Eval c3 u v) (p2Eval c2 u v) (p2Eval c1 u v) (p2Eval c0 u v) (p2Eval N u v) (p2Eval D u v) ∧
    k3 ≤ bernB3 (p2Eval c3 u v) (p2Eval c2 u v) (p2Eval c1 u v) (p2Eval c0 u v) (p2Eval N u v) (p2Eval D u v) := by
  unfold p2BernCheck at h
  obtain ⟨c3', hc3, h⟩ := nfP2_eval (u := u) (v := v) h
  obtain ⟨c2', hc2, h⟩ := nfP2_eval (u := u) (v := v) h
  obtain ⟨c1', hc1, h⟩ := nfP2_eval (u := u) (v := v) h
  obtain ⟨c0', hc0, h⟩ := nfP2_eval (u := u) (v := v) h
  obtain ⟨N', hN, h⟩ := nfP2_eval (u := u) (v := v) h
  obtain ⟨D', hD, h⟩ := nfP2_eval (u := u) (v := v) h
  obtain ⟨N2, hN2, h⟩ := nfP2_eval (u := u) (v := v) h; rw [p2Eval_sq, hN] at hN2
  obtain ⟨N3, hN3, h⟩ := nfP2_eval (u := u) (v := v) h; rw [p2Eval_mul, hN2, hN] at hN3
  obtain ⟨D2, hD2, h⟩ := nfP2_eval (u := u) (v := v) h; rw [p2Eval_sq, hD] at hD2
  obtain ⟨D3, hD3, h⟩ := nfP2_eval (u := u) (v := v) h; rw [p2Eval_mul, hD2, hD] at hD3
  obtain ⟨c3N2, hc3N2, h⟩ := nfP2_eval (u := u) (v := v) h; rw [p2Eval_mul, hc3, hN2] at hc3N2
  obtain ⟨c2DN, hc2DN, h⟩ := nfP2_eval (u := u) (v := v) h; rw [p2Eval_mul, p2Eval_mul, hc2, hD, hN] at hc2DN
  obtain ⟨c1D2, hc1D2, h⟩ := nfP2_eval (u := u) (v := v) h; rw [p2Eval_mul, hc1, hD2] at hc1D2
  obtain ⟨b0, hb0, h⟩ := nfP2_eval (u := u) (v := v) h
  simp only [p2Eval_add, p2Eval_mul, hc3, hN3, hc2DN, hN, hc1D2, hc0, hD3] at hb0
  obtain ⟨a1D, ha1D, h⟩ := nfP2_eval (u := u) (v := v) h
  simp only [p2Eval_mul, p2Eval_sub, p2Eval_scaleC, hc3N2, hc2DN, hc1D2, hD] at ha1D
  obtain ⟨a2D2, ha2D2, h⟩ := nfP2_eval (u := u) (v := v) h
  simp only [p2Eval_mul, p2Eval_add, p2Eval_scaleC, hc3, hN, hc2, hD, hD2] at ha2D2
  obtain ⟨b0_3, hb0_3, h⟩ := nfP2_eval (u := u) (v := v) h; rw [p2Eval_scaleC, hb0] at hb0_3
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have p0 := p2Eval_nonneg hu hv h0
  have p1 := p2Eval_nonneg hu hv h1
  have p2 := p2Eval_nonneg hu hv h2
  have p3 := p2Eval_nonneg hu hv h3
  simp only [p2Eval_add, p2Eval_sub, p2Eval_mul, p2Eval_scaleC, p2Eval_const,
    hb0, hb0_3, ha1D, ha2D2, hc3, hD3] at p0 p1 p2 p3
  set vc3 := p2Eval c3 u v; set vc2 := p2Eval c2 u v; set vc1 := p2Eval c1 u v; set vc0 := p2Eval c0 u v
  set vN := p2Eval N u v; set vD := p2Eval D u v
  have e0 : vc3 * (vN ^ 2 * vN) + vc2 * vD * vN * vN + (vc1 * vD ^ 2 * vN + vc0 * (vD ^ 2 * vD)) - k0 =
      bernB0 vc3 vc2 vc1 vc0 vN vD - k0 := by dsimp only [bernB0]; ring
  have e1 : 3 * (vc3 * (vN ^ 2 * vN) + vc2 * vD * vN * vN + (vc1 * vD ^ 2 * vN + vc0 * (vD ^ 2 * vD))) +
      (-3 * (vc3 * vN ^ 2) - 2 * (vc2 * vD * vN) - vc1 * vD ^ 2) * vD - k1 =
      bernB1 vc3 vc2 vc1 vc0 vN vD - k1 := by dsimp only [bernB1, bernB0]; ring
  have e2 : 3 * (vc3 * (vN ^ 2 * vN) + vc2 * vD * vN * vN + (vc1 * vD ^ 2 * vN + vc0 * (vD ^ 2 * vD))) +
      2 * ((-3 * (vc3 * vN ^ 2) - 2 * (vc2 * vD * vN) - vc1 * vD ^ 2) * vD) +
      (3 * (vc3 * vN) + vc2 * vD) * vD ^ 2 - k2 =
      bernB2 vc3 vc2 vc1 vc0 vN vD - k2 := by dsimp only [bernB2, bernB0]; ring
  have e3 : vc3 * (vN ^ 2 * vN) + vc2 * vD * vN * vN + (vc1 * vD ^ 2 * vN + vc0 * (vD ^ 2 * vD)) +
      (-3 * (vc3 * vN ^ 2) - 2 * (vc2 * vD * vN) - vc1 * vD ^ 2) * vD +
      (3 * (vc3 * vN) + vc2 * vD) * vD ^ 2 - vc3 * (vD ^ 2 * vD) - k3 =
      bernB3 vc3 vc2 vc1 vc0 vN vD - k3 := by dsimp only [bernB3]; ring
  exact ⟨by linarith only [p0, e0], by linarith only [p1, e1], by linarith only [p2, e2], by linarith only [p3, e3]⟩

private def p2G_check (r4 aRem : ℤ) (d1 D : List (List ℤ)) : Bool :=
  nfP2 d1 fun d1 => nfP2 D fun D =>
  nfP2 (p2Add (p2ScaleC 4 d1) (p2Const r4)) fun q =>
  nfP2 (p2Sub (p2Add q D) (p2Const 1)) fun rp =>
  nfP2 (p2Sub d1 (p2Const 1)) fun s1 =>
  nfP2 (p2Sq s1) fun s1_2 =>
  nfP2 (p2Sq d1) fun d1_2 =>
  nfP2 (p2Add (p2Add (p2ScaleC 2 s1_2) (p2Mul (p2Sub (p2Const 4) q) s1))
              (p2ScaleC 2 (p2Mul (p2Sub q (p2Const 1)) d1))) fun X1 =>
  nfP2 (p2Sub rp s1) fun rps =>
  nfP2 (p2ScaleC 2 rps) fun Y1 =>
  nfP2 (p2Sq Y1) fun Y1_2 =>
  nfP2 (p2Sub (p2ScaleC 2 (p2Mul X1 Y1)) (p2ScaleC 16 (p2Mul s1_2 rp))) fun cross =>
  nfP2 (p2Sub (p2Mul (p2ScaleC 8 s1_2)
                (p2Sub (p2Sub (p2ScaleC 2 (p2Mul q d1)) (p2Const 2)) (p2ScaleC 2 d1_2)))
              s1_2) fun b0 =>
  nfP2 (p2ScaleC 2 Y1_2) fun gC3p =>
  nfP2 (p2Sub (p2Sub (p2ScaleC (-48) (p2Mul s1_2 s1)) (p2ScaleC 3 cross)) (p2ScaleC 3 Y1_2)) fun gC2p =>
  nfP2 (p2Add (p2Add (p2Sub (p2Mul (p2ScaleC 48 s1_2)
                                   (p2Add (p2Sub (p2Mul q s1) (p2ScaleC 2 d1_2)) s1))
                            (p2ScaleC 6 (p2Sub b0 (p2Sq X1))))
                     (p2ScaleC 3 cross))
              Y1_2) fun gC1p =>
  nfP2 (p2Add (p2ScaleC 2 d1) (p2Const aRem)) fun a =>
  nfP2 (p2Add (p2Sub (p2Mul (p2Sub q s1) d1) (p2Mul (p2Sub a (p2Const 1)) s1)) rps) fun gN1p =>
  nfP2 (p2Sq gN1p) fun N2 =>
  nfP2 (p2Mul N2 gN1p) fun N3 =>
  nfP2 (p2Sq rps) fun D2 =>
  nfP2 (p2Mul D2 rps) fun D3 =>
  nfP2 (p2Mul gC3p N2) fun c3N2 =>
  nfP2 (p2Mul (p2Mul gC2p rps) gN1p) fun c2DN =>
  nfP2 (p2Mul gC1p D2) fun c1D2 =>
  nfP2 (p2Add (p2Add (p2Mul gC3p N3) (p2Mul c2DN gN1p)) (p2Mul c1D2 gN1p)) fun B0 =>
  nfP2 (p2Mul (p2Sub (p2Sub (p2ScaleC (-3) c3N2) (p2ScaleC 2 c2DN)) c1D2) rps) fun a1D =>
  nfP2 (p2Mul (p2Add (p2ScaleC 3 (p2Mul gC3p gN1p)) (p2Mul gC2p rps)) D2) fun a2D2 =>
  nfP2 (p2Sub (p2Add (p2Add B0 a1D) a2D2) (p2Mul gC3p D3)) fun B3 =>
  nfP2 (p2ScaleC 3 B0) fun B0_3 =>
  nfP2 (p2ScaleC 3 B3) fun B3_3 =>
  p2AllNonneg (p2Sub B0 B3) &&
  p2AllNonneg (p2Sub (p2Add B0_3 a1D) B3_3) &&
  p2AllNonneg (p2Sub (p2Add (p2Add B0_3 (p2ScaleC 2 a1D)) a2D2) B3_3)

private theorem p2G_sound {r4 aRem : ℤ} {d1P DP : List (List ℤ)} {u v : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hchk : p2G_check r4 aRem d1P DP = true) :
    let d1 := p2Eval d1P u v
    let D := p2Eval DP u v
    0 ≤ bernB0 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D) -
        bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D) ∧
    0 ≤ bernB1 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D) -
        3 * bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D) ∧
    0 ≤ bernB2 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D) -
        3 * bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D) := by
  intro d1 D
  set qV : ℤ := 4 * d1 + r4
  set rpV : ℤ := qV + D - 1
  set s1V : ℤ := d1 - 1
  set X1V : ℤ := 2 * s1V ^ 2 + (4 - qV) * s1V + 2 * (qV - 1) * d1
  set Y1V : ℤ := 2 * (rpV - s1V)
  set b0V : ℤ := 8 * s1V ^ 2 * (2 * qV * d1 - 2 - 2 * d1 ^ 2) - s1V ^ 2
  set aV : ℤ := 2 * d1 + aRem
  unfold p2G_check at hchk
  obtain ⟨d1', hd1', hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  obtain ⟨D', hD', hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  obtain ⟨q, hq, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hqV : p2Eval q u v = qV := by simp only [p2Eval_add, p2Eval_scaleC, p2Eval_const, hd1'] at hq; exact hq
  obtain ⟨rp, hrp, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hrpV : p2Eval rp u v = rpV := by simp only [p2Eval_sub, p2Eval_add, p2Eval_const, hqV, hD'] at hrp; exact hrp
  obtain ⟨s1, hs1, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hs1V : p2Eval s1 u v = s1V := by simp only [p2Eval_sub, p2Eval_const, hd1'] at hs1; exact hs1
  obtain ⟨s1_2, hs1_2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sq, hs1V] at hs1_2
  obtain ⟨d1_2, hd1_2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sq, hd1'] at hd1_2
  obtain ⟨X1, hX1, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hX1V : p2Eval X1 u v = X1V := by
    simp only [p2Eval_add, p2Eval_sub, p2Eval_mul, p2Eval_scaleC, p2Eval_const, hs1_2, hqV, hs1V, hd1'] at hX1
    rw [hX1]; dsimp only [X1V]; ring
  obtain ⟨rps, hrps, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sub, hrpV, hs1V] at hrps
  obtain ⟨Y1, hY1, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hY1V : p2Eval Y1 u v = Y1V := by rw [p2Eval_scaleC, hrps] at hY1; exact hY1
  obtain ⟨Y1_2, hY1_2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sq, hY1V] at hY1_2
  obtain ⟨cross, hcross, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hcrossV : p2Eval cross u v = 2 * X1V * Y1V - 16 * s1V ^ 2 * rpV := by
    simp only [p2Eval_sub, p2Eval_scaleC, p2Eval_mul, hX1V, hY1V, hs1_2, hrpV] at hcross
    rw [hcross]; simp only [mul_assoc]
  obtain ⟨b0, hb0, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hb0V : p2Eval b0 u v = b0V := by
    simp only [p2Eval_sub, p2Eval_mul, p2Eval_scaleC, p2Eval_const, hs1_2, hqV, hd1', hd1_2] at hb0
    rw [hb0]; dsimp only [b0V]; simp only [mul_assoc]; rfl
  obtain ⟨gC3p, hgC3, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_scaleC, hY1_2] at hgC3
  obtain ⟨gC2p, hgC2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_sub, p2Eval_scaleC, p2Eval_mul, hs1_2, hs1V, hcrossV, hY1_2] at hgC2
  obtain ⟨gC1p, hgC1, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_add, p2Eval_sub, p2Eval_mul, p2Eval_scaleC, p2Eval_sq, hs1_2, hqV, hs1V, hd1_2, hb0V, hX1V, hcrossV, hY1_2] at hgC1
  obtain ⟨a, ha, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have haV : p2Eval a u v = aV := by simp only [p2Eval_add, p2Eval_scaleC, p2Eval_const, hd1'] at ha; exact ha
  obtain ⟨gN1p, hgN1, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_add, p2Eval_sub, p2Eval_mul, p2Eval_const, hqV, hs1V, hd1', haV, hrps] at hgN1
  have eqC3 : p2Eval gC3p u v = gC3 r4 d1 D := hgC3
  have eqC2 : p2Eval gC2p u v = gC2 r4 d1 D := by
    change p2Eval gC2p u v = (-48) * s1V ^ 3 - 3 * (2 * X1V * Y1V - 16 * s1V ^ 2 * rpV) - 3 * Y1V ^ 2
    rw [hgC2, ← pow_succ]
  have eqC1 : p2Eval gC1p u v = gC1 r4 d1 D := hgC1
  have eqN1 : p2Eval gN1p u v = gN1 r4 aRem d1 D := hgN1
  have eqD1 : p2Eval rps u v = gD1 r4 d1 D := hrps
  obtain ⟨N2, hN2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sq, eqN1] at hN2
  obtain ⟨N3, hN3, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_mul, hN2, eqN1] at hN3
  obtain ⟨D2, hD2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sq, eqD1] at hD2
  obtain ⟨D3, hD3, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_mul, hD2, eqD1] at hD3
  obtain ⟨c3N2, hc3N2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_mul, eqC3, hN2] at hc3N2
  obtain ⟨c2DN, hc2DN, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_mul, p2Eval_mul, eqC2, eqD1, eqN1] at hc2DN
  obtain ⟨c1D2, hc1D2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_mul, eqC1, hD2] at hc1D2
  obtain ⟨B0, hB0, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_add, p2Eval_mul, eqC3, hN3, hc2DN, eqN1, hc1D2] at hB0
  obtain ⟨a1D, ha1D, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_mul, p2Eval_sub, p2Eval_scaleC, hc3N2, hc2DN, hc1D2, eqD1] at ha1D
  obtain ⟨a2D2, ha2D2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_mul, p2Eval_add, p2Eval_scaleC, eqC3, eqN1, eqC2, eqD1, hD2] at ha2D2
  obtain ⟨B3, hB3, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_sub, p2Eval_add, p2Eval_mul, hB0, ha1D, ha2D2, eqC3, hD3] at hB3
  obtain ⟨B0_3, hB0_3, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_scaleC, hB0] at hB0_3
  obtain ⟨B3_3, hB3_3, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_scaleC, hB3] at hB3_3
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨h0c, h1c⟩, h2c⟩ := hchk
  have p0 := p2Eval_nonneg hu hv h0c
  have p1 := p2Eval_nonneg hu hv h1c
  have p2 := p2Eval_nonneg hu hv h2c
  simp only [p2Eval_sub, p2Eval_add, p2Eval_scaleC, hB0, hB0_3, ha1D, ha2D2, hB3, hB3_3] at p0 p1 p2
  set c3 := gC3 r4 d1 D; set c2 := gC2 r4 d1 D; set c1 := gC1 r4 d1 D
  set N := gN1 r4 aRem d1 D; set Dm := gD1 r4 d1 D
  have e0 : c3 * (N ^ 2 * N) + c2 * Dm * N * N + c1 * Dm ^ 2 * N -
      (c3 * (N ^ 2 * N) + c2 * Dm * N * N + c1 * Dm ^ 2 * N +
        (-3 * (c3 * N ^ 2) - 2 * (c2 * Dm * N) - c1 * Dm ^ 2) * Dm +
        (3 * (c3 * N) + c2 * Dm) * Dm ^ 2 - c3 * (Dm ^ 2 * Dm)) =
      bernB0 c3 c2 c1 0 N Dm - bernB3 c3 c2 c1 0 N Dm := by dsimp only [bernB0, bernB3]; ring
  have e1 : 3 * (c3 * (N ^ 2 * N) + c2 * Dm * N * N + c1 * Dm ^ 2 * N) +
      (-3 * (c3 * N ^ 2) - 2 * (c2 * Dm * N) - c1 * Dm ^ 2) * Dm -
      3 * (c3 * (N ^ 2 * N) + c2 * Dm * N * N + c1 * Dm ^ 2 * N +
        (-3 * (c3 * N ^ 2) - 2 * (c2 * Dm * N) - c1 * Dm ^ 2) * Dm +
        (3 * (c3 * N) + c2 * Dm) * Dm ^ 2 - c3 * (Dm ^ 2 * Dm)) =
      bernB1 c3 c2 c1 0 N Dm - 3 * bernB3 c3 c2 c1 0 N Dm := by dsimp only [bernB1, bernB0, bernB3]; ring
  have e2 : 3 * (c3 * (N ^ 2 * N) + c2 * Dm * N * N + c1 * Dm ^ 2 * N) +
      2 * ((-3 * (c3 * N ^ 2) - 2 * (c2 * Dm * N) - c1 * Dm ^ 2) * Dm) +
      (3 * (c3 * N) + c2 * Dm) * Dm ^ 2 -
      3 * (c3 * (N ^ 2 * N) + c2 * Dm * N * N + c1 * Dm ^ 2 * N +
        (-3 * (c3 * N ^ 2) - 2 * (c2 * Dm * N) - c1 * Dm ^ 2) * Dm +
        (3 * (c3 * N) + c2 * Dm) * Dm ^ 2 - c3 * (Dm ^ 2 * Dm)) =
      bernB2 c3 c2 c1 0 N Dm - 3 * bernB3 c3 c2 c1 0 N Dm := by dsimp only [bernB2, bernB0, bernB3]; ring
  exact ⟨by linarith only [p0, e0], by linarith only [p1, e1], by linarith only [p2, e2]⟩

private def p2E0_check (r4 aRem kRem : ℤ) (d1 D : List (List ℤ)) : Bool :=
  nfP2 d1 fun d1 => nfP2 D fun D =>
  nfP2 (p2Add (p2ScaleC 4 d1) (p2Const r4)) fun q =>
  nfP2 (p2Add q D) fun r =>
  nfP2 (p2Sub r (p2Const 1)) fun rp =>
  nfP2 (p2Sub d1 (p2Const 1)) fun s1 =>
  nfP2 (p2Sq s1) fun s1_2 =>
  nfP2 (p2Sq d1) fun d1_2 =>
  nfP2 (p2Add (p2Add (p2ScaleC 2 s1_2) (p2Mul (p2Sub (p2Const 4) q) s1))
              (p2ScaleC 2 (p2Mul (p2Sub q (p2Const 1)) d1))) fun X1 =>
  nfP2 (p2Sub rp s1) fun rps =>
  nfP2 (p2ScaleC 2 rps) fun Y1 =>
  nfP2 (p2Sq Y1) fun Y1_2 =>
  nfP2 (p2Sub (p2ScaleC 2 (p2Mul X1 Y1)) (p2ScaleC 16 (p2Mul s1_2 rp))) fun cross =>
  nfP2 (p2Sub (p2Mul (p2ScaleC 8 s1_2)
                (p2Sub (p2Sub (p2ScaleC 2 (p2Mul q d1)) (p2Const 2)) (p2ScaleC 2 d1_2)))
              s1_2) fun b0 =>
  nfP2 (p2ScaleC 2 Y1_2) fun gC3p =>
  nfP2 (p2Sub (p2Sub (p2ScaleC (-48) (p2Mul s1_2 s1)) (p2ScaleC 3 cross)) (p2ScaleC 3 Y1_2)) fun gC2p =>
  nfP2 (p2Add (p2Add (p2Sub (p2Mul (p2ScaleC 48 s1_2)
                                   (p2Add (p2Sub (p2Mul q s1) (p2ScaleC 2 d1_2)) s1))
                            (p2ScaleC 6 (p2Sub b0 (p2Sq X1))))
                     (p2ScaleC 3 cross))
              Y1_2) fun gC1p =>
  nfP2 (p2Add (p2ScaleC 2 d1) (p2Const aRem)) fun a =>
  nfP2 (p2Sub (p2Mul (p2Sub q s1) d1) (p2Mul (p2Sub a (p2Const 1)) s1)) fun gND =>
  nfP2 (p2Sq gND) fun gND2 =>
  nfP2 (p2Sq rps) fun rps2 =>
  nfP2 (p2Add (p2Add (p2Mul gC3p (p2Mul gND2 gND)) (p2Mul (p2Mul gC2p rps) gND2))
              (p2Mul (p2Mul gC1p rps2) gND)) fun gB3 =>
  nfP2 (p2Mul rps2 rps) fun d1m3 =>
  nfP2 (p2Mul d1m3 rp) fun d1m3rp =>
  nfP2 (p2Mul d1m3rp (p2ScaleC (-4) Y1_2)) fun c3 =>
  nfP2 (p2Mul d1m3rp (p2Add (p2ScaleC 6 cross) (p2ScaleC 6 Y1_2))) fun c2 =>
  nfP2 (p2Sub (p2Mul (p2ScaleC 8 s1_2)
                (p2Sub (p2Sub (p2Sub (p2ScaleC 4 (p2Mul q d1)) (p2Const 4)) (p2ScaleC 4 d1_2))
                       (p2ScaleC 2 (p2Mul D (p2Add D (p2Const 1))))))
              (p2ScaleC 2 s1_2)) fun b16 =>
  nfP2 (p2Mul d1m3rp (p2Sub (p2Sub (p2ScaleC 6 (p2Sub b16 (p2ScaleC 2 (p2Sq X1))))
                                   (p2ScaleC 6 cross))
                            (p2ScaleC 2 Y1_2))) fun c1 =>
  nfP2 (p2Add (p2ScaleC 2 d1) (p2Const kRem)) fun km =>
  nfP2 (p2Add (p2Mul d1m3 (p2ScaleC (-96) (p2Mul s1_2 (p2Mul r (p2Mul km (p2Sub (p2Add r km) (p2Const 2)))))))
              (p2ScaleC 2 (p2Mul rp gB3))) fun c0 =>
  nfP2 (p2Mul d1 (p2Add (p2ScaleC 3 d1) (p2Const r4))) fun N2 =>
  p2BernCheck c3 c2 c1 c0 N2 rp 1 3 3 1

private theorem p2E0_sound {r4 aRem kRem : ℤ} {d1P DP : List (List ℤ)} {u v : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hchk : p2E0_check r4 aRem kRem d1P DP = true) :
    let d1 := p2Eval d1P u v
    let D := p2Eval DP u v
    1 ≤ bernB0 (e0C3 r4 d1 D) (e0C2 r4 d1 D) (e0C1 r4 d1 D) (e0C0 r4 aRem kRem d1 D)
          (d1 * (3 * d1 + r4)) (4 * d1 + r4 + D - 1) ∧
    3 ≤ bernB1 (e0C3 r4 d1 D) (e0C2 r4 d1 D) (e0C1 r4 d1 D) (e0C0 r4 aRem kRem d1 D)
          (d1 * (3 * d1 + r4)) (4 * d1 + r4 + D - 1) ∧
    3 ≤ bernB2 (e0C3 r4 d1 D) (e0C2 r4 d1 D) (e0C1 r4 d1 D) (e0C0 r4 aRem kRem d1 D)
          (d1 * (3 * d1 + r4)) (4 * d1 + r4 + D - 1) ∧
    1 ≤ bernB3 (e0C3 r4 d1 D) (e0C2 r4 d1 D) (e0C1 r4 d1 D) (e0C0 r4 aRem kRem d1 D)
          (d1 * (3 * d1 + r4)) (4 * d1 + r4 + D - 1) := by
  intro d1 D
  set qV : ℤ := 4 * d1 + r4
  set rV : ℤ := qV + D
  set rpV : ℤ := qV + D - 1
  set s1V : ℤ := d1 - 1
  set X1V : ℤ := 2 * s1V ^ 2 + (4 - qV) * s1V + 2 * (qV - 1) * d1
  set Y1V : ℤ := 2 * (rpV - s1V)
  set b0V : ℤ := 8 * s1V ^ 2 * (2 * qV * d1 - 2 - 2 * d1 ^ 2) - s1V ^ 2
  set b16V : ℤ := 8 * s1V ^ 2 * (4 * qV * d1 - 4 - 4 * d1 ^ 2 - 2 * D * (D + 1)) - 2 * s1V ^ 2
  set aV : ℤ := 2 * d1 + aRem
  set kmV : ℤ := 2 * d1 + kRem
  unfold p2E0_check at hchk
  obtain ⟨d1', hd1', hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  obtain ⟨D', hD', hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  obtain ⟨q, hq, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hqV : p2Eval q u v = qV := by simp only [p2Eval_add, p2Eval_scaleC, p2Eval_const, hd1'] at hq; exact hq
  obtain ⟨r, hr, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hrV : p2Eval r u v = rV := by rw [p2Eval_add, hqV, hD'] at hr; exact hr
  obtain ⟨rp, hrp, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hrpV : p2Eval rp u v = rpV := by rw [p2Eval_sub, p2Eval_const, hrV] at hrp; exact hrp
  obtain ⟨s1, hs1, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hs1V : p2Eval s1 u v = s1V := by rw [p2Eval_sub, p2Eval_const, hd1'] at hs1; exact hs1
  obtain ⟨s1_2, hs1_2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sq, hs1V] at hs1_2
  obtain ⟨d1_2, hd1_2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sq, hd1'] at hd1_2
  obtain ⟨X1, hX1, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hX1V : p2Eval X1 u v = X1V := by
    simp only [p2Eval_add, p2Eval_sub, p2Eval_mul, p2Eval_scaleC, p2Eval_const, hs1_2, hqV, hs1V, hd1'] at hX1
    rw [hX1]; dsimp only [X1V]; ring
  obtain ⟨rps, hrps, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sub, hrpV, hs1V] at hrps
  obtain ⟨Y1, hY1, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hY1V : p2Eval Y1 u v = Y1V := by rw [p2Eval_scaleC, hrps] at hY1; exact hY1
  obtain ⟨Y1_2, hY1_2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sq, hY1V] at hY1_2
  obtain ⟨cross, hcross, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hcrossV : p2Eval cross u v = 2 * X1V * Y1V - 16 * s1V ^ 2 * rpV := by
    simp only [p2Eval_sub, p2Eval_scaleC, p2Eval_mul, hX1V, hY1V, hs1_2, hrpV] at hcross
    rw [hcross]; simp only [mul_assoc]
  obtain ⟨b0, hb0, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hb0V : p2Eval b0 u v = b0V := by
    simp only [p2Eval_sub, p2Eval_mul, p2Eval_scaleC, p2Eval_const, hs1_2, hqV, hd1', hd1_2] at hb0
    rw [hb0]; dsimp only [b0V]; simp only [mul_assoc]; rfl
  obtain ⟨gC3p, hgC3, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_scaleC, hY1_2] at hgC3
  obtain ⟨gC2p, hgC2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_sub, p2Eval_scaleC, p2Eval_mul, hs1_2, hs1V, hcrossV, hY1_2] at hgC2
  obtain ⟨gC1p, hgC1, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_add, p2Eval_sub, p2Eval_mul, p2Eval_scaleC, p2Eval_sq, hs1_2, hqV, hs1V, hd1_2, hb0V, hX1V, hcrossV, hY1_2] at hgC1
  obtain ⟨a, ha, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have haV : p2Eval a u v = aV := by simp only [p2Eval_add, p2Eval_scaleC, p2Eval_const, hd1'] at ha; exact ha
  obtain ⟨gND, hgND, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_sub, p2Eval_mul, p2Eval_const, hqV, hs1V, hd1', haV] at hgND
  obtain ⟨gND2, hgND2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sq] at hgND2
  obtain ⟨rps2, hrps2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sq] at hrps2
  obtain ⟨gB3, hgB3, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_add, p2Eval_mul, hgND2, hrps2] at hgB3
  have eqgC3 : p2Eval gC3p u v = gC3 r4 d1 D := hgC3
  have eqgC2 : p2Eval gC2p u v = gC2 r4 d1 D := by
    change p2Eval gC2p u v = (-48) * s1V ^ 3 - 3 * (2 * X1V * Y1V - 16 * s1V ^ 2 * rpV) - 3 * Y1V ^ 2
    rw [hgC2, ← pow_succ]
  have eqgC1 : p2Eval gC1p u v = gC1 r4 d1 D := hgC1
  have eqgND : p2Eval gND u v = gN1 r4 aRem d1 D - gD1 r4 d1 D := by
    change p2Eval gND u v = ((qV - s1V) * d1 - (aV - 1) * s1V + (rpV - s1V)) - (rpV - s1V)
    rw [hgND, add_sub_cancel_right]
  have eqgD1 : p2Eval rps u v = gD1 r4 d1 D := hrps
  have eqgB3 : p2Eval gB3 u v = bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D) := by
    rw [hgB3, eqgC3, eqgC2, eqgC1, eqgND, eqgD1]; dsimp only [bernB3]; ring
  obtain ⟨d1m3, hd1m3, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hd1m3V : p2Eval d1m3 u v = (rpV - s1V) ^ 3 := by rw [p2Eval_mul, hrps2, hrps] at hd1m3; rw [hd1m3, ← pow_succ]
  obtain ⟨d1m3rp, hd1m3rp, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_mul, hd1m3V, hrpV] at hd1m3rp
  obtain ⟨c3, hc3, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_mul, p2Eval_scaleC, hd1m3rp, hY1_2] at hc3
  obtain ⟨c2, hc2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_mul, p2Eval_add, p2Eval_scaleC, hd1m3rp, hcrossV, hY1_2] at hc2
  obtain ⟨b16, hb16, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hb16V : p2Eval b16 u v = b16V := by
    simp only [p2Eval_sub, p2Eval_add, p2Eval_mul, p2Eval_scaleC, p2Eval_const, hs1_2, hqV, hd1', hd1_2, hD'] at hb16
    rw [hb16]; dsimp only [b16V]; simp only [mul_assoc]; rfl
  obtain ⟨c1, hc1, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_mul, p2Eval_sub, p2Eval_scaleC, p2Eval_sq, hd1m3rp, hb16V, hX1V, hcrossV, hY1_2] at hc1
  obtain ⟨km, hkm, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hkmV : p2Eval km u v = kmV := by simp only [p2Eval_add, p2Eval_scaleC, p2Eval_const, hd1'] at hkm; exact hkm
  obtain ⟨c0, hc0, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_add, p2Eval_sub, p2Eval_mul, p2Eval_scaleC, p2Eval_const, hd1m3V, hs1_2, hrV, hkmV, hrpV, eqgB3] at hc0
  obtain ⟨N2, hN2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_mul, p2Eval_add, p2Eval_scaleC, p2Eval_const, hd1'] at hN2
  have h := p2BernCheck_sound hu hv hchk
  have eqc3 : p2Eval c3 u v = e0C3 r4 d1 D := by
    change p2Eval c3 u v = (rpV - s1V) ^ 3 * (rpV * (-4 * Y1V ^ 2)); rw [hc3, mul_assoc]
  have eqc2 : p2Eval c2 u v = e0C2 r4 d1 D := by
    change p2Eval c2 u v = (rpV - s1V) ^ 3 * (rpV * (6 * (2 * X1V * Y1V - 16 * s1V ^ 2 * rpV) + 6 * Y1V ^ 2))
    rw [hc2, mul_assoc]
  have eqc1 : p2Eval c1 u v = e0C1 r4 d1 D := by
    change p2Eval c1 u v = (rpV - s1V) ^ 3 * (rpV * (6 * (b16V - 2 * X1V ^ 2) - 6 * (2 * X1V * Y1V - 16 * s1V ^ 2 * rpV) - 2 * Y1V ^ 2))
    rw [hc1, mul_assoc]
  have eqc0 : p2Eval c0 u v = e0C0 r4 aRem kRem d1 D := by
    change p2Eval c0 u v = (rpV - s1V) ^ 3 * (-96 * s1V ^ 2 * rV * kmV * (rV + kmV - 2)) +
      2 * rpV * bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D)
    rw [hc0]; simp only [mul_assoc]
  have eqN2 : p2Eval N2 u v = d1 * (3 * d1 + r4) := hN2
  have eqrp : p2Eval rp u v = 4 * d1 + r4 + D - 1 := hrpV
  rwa [eqc3, eqc2, eqc1, eqc0, eqN2, eqrp] at h

private def p2B1_check (r4 aRem kRem : ℤ) (d1 D : List (List ℤ)) : Bool :=
  nfP2 d1 fun d1 => nfP2 D fun D =>
  nfP2 (p2Add (p2ScaleC 4 d1) (p2Const r4)) fun q =>
  nfP2 (p2Add q D) fun r =>
  nfP2 (p2Sub r (p2Const 1)) fun rp =>
  nfP2 (p2Sub d1 (p2Const 1)) fun s1 =>
  nfP2 (p2Sq s1) fun s1_2 =>
  nfP2 (p2Sq d1) fun d1_2 =>
  nfP2 (p2Add (p2Add (p2ScaleC 2 s1_2) (p2Mul (p2Sub (p2Const 4) q) s1))
              (p2ScaleC 2 (p2Mul (p2Sub q (p2Const 1)) d1))) fun X1 =>
  nfP2 (p2Sub rp s1) fun rps =>
  nfP2 (p2ScaleC 2 rps) fun Y1 =>
  nfP2 (p2Sq Y1) fun Y1_2 =>
  nfP2 (p2Sub (p2ScaleC 2 (p2Mul X1 Y1)) (p2ScaleC 16 (p2Mul s1_2 rp))) fun cross =>
  nfP2 (p2Sub (p2Mul (p2ScaleC 8 s1_2)
                (p2Sub (p2Sub (p2ScaleC 2 (p2Mul q d1)) (p2Const 2)) (p2ScaleC 2 d1_2)))
              s1_2) fun b0 =>
  nfP2 (p2ScaleC 2 Y1_2) fun gC3p =>
  nfP2 (p2Sub (p2Sub (p2ScaleC (-48) (p2Mul s1_2 s1)) (p2ScaleC 3 cross)) (p2ScaleC 3 Y1_2)) fun gC2p =>
  nfP2 (p2Add (p2Add (p2Sub (p2Mul (p2ScaleC 48 s1_2)
                                   (p2Add (p2Sub (p2Mul q s1) (p2ScaleC 2 d1_2)) s1))
                            (p2ScaleC 6 (p2Sub b0 (p2Sq X1))))
                     (p2ScaleC 3 cross))
              Y1_2) fun gC1p =>
  nfP2 (p2Add (p2ScaleC 2 d1) (p2Const aRem)) fun a =>
  nfP2 (p2Sub (p2Mul (p2Sub q s1) d1) (p2Mul (p2Sub a (p2Const 1)) s1)) fun gND =>
  nfP2 (p2Sq gND) fun gND2 =>
  nfP2 (p2Sq rps) fun rps2 =>
  nfP2 (p2Add (p2Add (p2Mul gC3p (p2Mul gND2 gND)) (p2Mul (p2Mul gC2p rps) gND2))
              (p2Mul (p2Mul gC1p rps2) gND)) fun gB3 =>
  nfP2 (p2Mul rps2 rps) fun d1m3 =>
  nfP2 (p2Mul d1m3 (p2ScaleC 8 rp)) fun d1m3_8rp =>
  nfP2 (p2Mul d1m3_8rp (p2ScaleC (-2) Y1_2)) fun c3 =>
  nfP2 (p2Mul d1m3_8rp (p2Add (p2ScaleC 3 cross) (p2ScaleC 3 Y1_2))) fun c2 =>
  nfP2 (p2Sub (p2Mul (p2ScaleC 8 s1_2)
                (p2Sub (p2Sub (p2Sub (p2ScaleC 2 (p2Mul q d1)) (p2Const 2)) (p2ScaleC 2 d1_2))
                       (p2ScaleC 2 D)))
              s1_2) fun b8 =>
  nfP2 (p2Mul d1m3_8rp (p2Sub (p2Sub (p2ScaleC 6 (p2Sub b8 (p2Sq X1)))
                                     (p2ScaleC 3 cross))
                              Y1_2)) fun c1 =>
  nfP2 (p2Add (p2ScaleC 2 d1) (p2Const kRem)) fun km =>
  nfP2 (p2Add (p2Mul d1m3 (p2ScaleC (-48) (p2Mul s1_2
                (p2Add (p2ScaleC 8 (p2Mul r (p2Mul km (p2Sub (p2Add r km) (p2Const 2)))))
                       (p2ScaleC 7 (p2Sq r))))))
              (p2ScaleC 8 (p2Mul rp gB3))) fun c0 =>
  nfP2 (p2Mul d1 (p2Add (p2ScaleC 3 d1) (p2Const r4))) fun N2 =>
  p2BernCheck c3 c2 c1 c0 N2 rp 1 3 3 1

private theorem p2B1_sound {r4 aRem kRem : ℤ} {d1P DP : List (List ℤ)} {u v : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hchk : p2B1_check r4 aRem kRem d1P DP = true) :
    let d1 := p2Eval d1P u v
    let D := p2Eval DP u v
    1 ≤ bernB0 (b1C3 r4 d1 D) (b1C2 r4 d1 D) (b1C1 r4 d1 D) (b1C0 r4 aRem kRem d1 D)
          (d1 * (3 * d1 + r4)) (4 * d1 + r4 + D - 1) ∧
    3 ≤ bernB1 (b1C3 r4 d1 D) (b1C2 r4 d1 D) (b1C1 r4 d1 D) (b1C0 r4 aRem kRem d1 D)
          (d1 * (3 * d1 + r4)) (4 * d1 + r4 + D - 1) ∧
    3 ≤ bernB2 (b1C3 r4 d1 D) (b1C2 r4 d1 D) (b1C1 r4 d1 D) (b1C0 r4 aRem kRem d1 D)
          (d1 * (3 * d1 + r4)) (4 * d1 + r4 + D - 1) ∧
    1 ≤ bernB3 (b1C3 r4 d1 D) (b1C2 r4 d1 D) (b1C1 r4 d1 D) (b1C0 r4 aRem kRem d1 D)
          (d1 * (3 * d1 + r4)) (4 * d1 + r4 + D - 1) := by
  intro d1 D
  set qV : ℤ := 4 * d1 + r4
  set rV : ℤ := qV + D
  set rpV : ℤ := qV + D - 1
  set s1V : ℤ := d1 - 1
  set X1V : ℤ := 2 * s1V ^ 2 + (4 - qV) * s1V + 2 * (qV - 1) * d1
  set Y1V : ℤ := 2 * (rpV - s1V)
  set b0V : ℤ := 8 * s1V ^ 2 * (2 * qV * d1 - 2 - 2 * d1 ^ 2) - s1V ^ 2
  set b8V : ℤ := 8 * s1V ^ 2 * (2 * qV * d1 - 2 - 2 * d1 ^ 2 - 2 * D) - s1V ^ 2
  set aV : ℤ := 2 * d1 + aRem
  set kmV : ℤ := 2 * d1 + kRem
  unfold p2B1_check at hchk
  obtain ⟨d1', hd1', hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  obtain ⟨D', hD', hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  obtain ⟨q, hq, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hqV : p2Eval q u v = qV := by simp only [p2Eval_add, p2Eval_scaleC, p2Eval_const, hd1'] at hq; exact hq
  obtain ⟨r, hr, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hrV : p2Eval r u v = rV := by rw [p2Eval_add, hqV, hD'] at hr; exact hr
  obtain ⟨rp, hrp, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hrpV : p2Eval rp u v = rpV := by rw [p2Eval_sub, p2Eval_const, hrV] at hrp; exact hrp
  obtain ⟨s1, hs1, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hs1V : p2Eval s1 u v = s1V := by rw [p2Eval_sub, p2Eval_const, hd1'] at hs1; exact hs1
  obtain ⟨s1_2, hs1_2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sq, hs1V] at hs1_2
  obtain ⟨d1_2, hd1_2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sq, hd1'] at hd1_2
  obtain ⟨X1, hX1, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hX1V : p2Eval X1 u v = X1V := by
    simp only [p2Eval_add, p2Eval_sub, p2Eval_mul, p2Eval_scaleC, p2Eval_const, hs1_2, hqV, hs1V, hd1'] at hX1
    rw [hX1]; dsimp only [X1V]; ring
  obtain ⟨rps, hrps, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sub, hrpV, hs1V] at hrps
  obtain ⟨Y1, hY1, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hY1V : p2Eval Y1 u v = Y1V := by rw [p2Eval_scaleC, hrps] at hY1; exact hY1
  obtain ⟨Y1_2, hY1_2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sq, hY1V] at hY1_2
  obtain ⟨cross, hcross, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hcrossV : p2Eval cross u v = 2 * X1V * Y1V - 16 * s1V ^ 2 * rpV := by
    simp only [p2Eval_sub, p2Eval_scaleC, p2Eval_mul, hX1V, hY1V, hs1_2, hrpV] at hcross
    rw [hcross]; simp only [mul_assoc]
  obtain ⟨b0, hb0, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hb0V : p2Eval b0 u v = b0V := by
    simp only [p2Eval_sub, p2Eval_mul, p2Eval_scaleC, p2Eval_const, hs1_2, hqV, hd1', hd1_2] at hb0
    rw [hb0]; dsimp only [b0V]; simp only [mul_assoc]; rfl
  obtain ⟨gC3p, hgC3, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_scaleC, hY1_2] at hgC3
  obtain ⟨gC2p, hgC2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_sub, p2Eval_scaleC, p2Eval_mul, hs1_2, hs1V, hcrossV, hY1_2] at hgC2
  obtain ⟨gC1p, hgC1, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_add, p2Eval_sub, p2Eval_mul, p2Eval_scaleC, p2Eval_sq, hs1_2, hqV, hs1V, hd1_2, hb0V, hX1V, hcrossV, hY1_2] at hgC1
  obtain ⟨a, ha, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have haV : p2Eval a u v = aV := by simp only [p2Eval_add, p2Eval_scaleC, p2Eval_const, hd1'] at ha; exact ha
  obtain ⟨gND, hgND, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_sub, p2Eval_mul, p2Eval_const, hqV, hs1V, hd1', haV] at hgND
  obtain ⟨gND2, hgND2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sq] at hgND2
  obtain ⟨rps2, hrps2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sq] at hrps2
  obtain ⟨gB3, hgB3, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_add, p2Eval_mul, hgND2, hrps2] at hgB3
  have eqgC3 : p2Eval gC3p u v = gC3 r4 d1 D := hgC3
  have eqgC2 : p2Eval gC2p u v = gC2 r4 d1 D := by
    change p2Eval gC2p u v = (-48) * s1V ^ 3 - 3 * (2 * X1V * Y1V - 16 * s1V ^ 2 * rpV) - 3 * Y1V ^ 2
    rw [hgC2, ← pow_succ]
  have eqgC1 : p2Eval gC1p u v = gC1 r4 d1 D := hgC1
  have eqgND : p2Eval gND u v = gN1 r4 aRem d1 D - gD1 r4 d1 D := by
    change p2Eval gND u v = ((qV - s1V) * d1 - (aV - 1) * s1V + (rpV - s1V)) - (rpV - s1V)
    rw [hgND, add_sub_cancel_right]
  have eqgD1 : p2Eval rps u v = gD1 r4 d1 D := hrps
  have eqgB3 : p2Eval gB3 u v = bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D) := by
    rw [hgB3, eqgC3, eqgC2, eqgC1, eqgND, eqgD1]; dsimp only [bernB3]; ring
  obtain ⟨d1m3, hd1m3, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hd1m3V : p2Eval d1m3 u v = (rpV - s1V) ^ 3 := by rw [p2Eval_mul, hrps2, hrps] at hd1m3; rw [hd1m3, ← pow_succ]
  obtain ⟨d1m3_8rp, hd1m3_8rp, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  rw [p2Eval_mul, p2Eval_scaleC, hd1m3V, hrpV] at hd1m3_8rp
  obtain ⟨c3, hc3, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_mul, p2Eval_scaleC, hd1m3_8rp, hY1_2] at hc3
  obtain ⟨c2, hc2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_mul, p2Eval_add, p2Eval_scaleC, hd1m3_8rp, hcrossV, hY1_2] at hc2
  obtain ⟨b8, hb8, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hb8V : p2Eval b8 u v = b8V := by
    simp only [p2Eval_sub, p2Eval_mul, p2Eval_scaleC, p2Eval_const, hs1_2, hqV, hd1', hd1_2, hD'] at hb8
    rw [hb8]; dsimp only [b8V]; simp only [mul_assoc]; rfl
  obtain ⟨c1, hc1, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_mul, p2Eval_sub, p2Eval_scaleC, p2Eval_sq, hd1m3_8rp, hb8V, hX1V, hcrossV, hY1_2] at hc1
  obtain ⟨km, hkm, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hkmV : p2Eval km u v = kmV := by simp only [p2Eval_add, p2Eval_scaleC, p2Eval_const, hd1'] at hkm; exact hkm
  obtain ⟨c0, hc0, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_add, p2Eval_sub, p2Eval_mul, p2Eval_scaleC, p2Eval_sq, p2Eval_const, hd1m3V, hs1_2, hrV, hkmV, hrpV, eqgB3] at hc0
  obtain ⟨N2, hN2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_mul, p2Eval_add, p2Eval_scaleC, p2Eval_const, hd1'] at hN2
  have h := p2BernCheck_sound hu hv hchk
  have eqc3 : p2Eval c3 u v = b1C3 r4 d1 D := by
    change p2Eval c3 u v = (rpV - s1V) ^ 3 * (8 * rpV * (-2 * Y1V ^ 2)); rw [hc3, mul_assoc]
  have eqc2 : p2Eval c2 u v = b1C2 r4 d1 D := by
    change p2Eval c2 u v = (rpV - s1V) ^ 3 * (8 * rpV * (3 * (2 * X1V * Y1V - 16 * s1V ^ 2 * rpV) + 3 * Y1V ^ 2))
    rw [hc2, mul_assoc]
  have eqc1 : p2Eval c1 u v = b1C1 r4 d1 D := by
    change p2Eval c1 u v = (rpV - s1V) ^ 3 * (8 * rpV * (6 * (b8V - X1V ^ 2) - 3 * (2 * X1V * Y1V - 16 * s1V ^ 2 * rpV) - Y1V ^ 2))
    rw [hc1, mul_assoc]
  have eqc0 : p2Eval c0 u v = b1C0 r4 aRem kRem d1 D := by
    change p2Eval c0 u v = (rpV - s1V) ^ 3 * (-48 * s1V ^ 2 * (8 * rV * kmV * (rV + kmV - 2) + 7 * rV ^ 2)) +
      8 * rpV * bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D)
    rw [hc0]; simp only [mul_assoc]
  have eqN2 : p2Eval N2 u v = d1 * (3 * d1 + r4) := hN2
  have eqrp : p2Eval rp u v = 4 * d1 + r4 + D - 1 := hrpV
  rwa [eqc3, eqc2, eqc1, eqc0, eqN2, eqrp] at h

private def p2B2_check (q D : List (List ℤ)) : Bool :=
  nfP2 q fun q => nfP2 D fun D =>
  nfP2 (p2Add q D) fun r =>
  nfP2 (p2Sub r (p2Const 1)) fun rp =>
  nfP2 (p2Sq q) fun q2 =>
  nfP2 (p2Mul q (p2Add (p2ScaleC 5 q) (p2Const 19))) fun X2 =>
  nfP2 (p2ScaleC 6 (p2Sub (p2ScaleC 3 rp) q)) fun Y2 =>
  nfP2 (p2Sq Y2) fun Y2_2 =>
  nfP2 (p2Sub (p2Sub (p2Mul (p2Mul (p2ScaleC 64 q2) (p2Sub q (p2Const 2))) (p2Add (p2ScaleC 2 q) (p2Const 2)))
                     (p2Mul (p2ScaleC 576 q2) (p2Add (p2Const 1) D)))
              (p2ScaleC 36 q2)) fun base288 =>
  nfP2 (p2ScaleC 8 rp) fun rp8 =>
  nfP2 (p2Mul (p2ScaleC (-64) rp) Y2_2) fun c3 =>
  nfP2 (p2Mul rp8 (p2Add (p2Sub (p2ScaleC 24 (p2Mul X2 Y2)) (p2ScaleC 1728 (p2Mul q2 rp))) (p2ScaleC 12 Y2_2))) fun c2 =>
  nfP2 (p2Add (p2Mul rp8 (p2Sub (p2Sub (p2Add (p2Sub (p2ScaleC 6 base288) (p2ScaleC 24 (p2Sq X2)))
                                              (p2ScaleC 1728 (p2Mul q2 rp)))
                                       (p2ScaleC 24 (p2Mul X2 Y2)))
                                (p2ScaleC 4 Y2_2)))
              (p2ScaleC 1728 (p2Mul q2 (p2Mul rp (p2Sq (p2Sub q (p2Const 7))))))) fun c1 =>
  nfP2 (p2Mul q2 (p2Mul r (p2Sub q (p2Const 2)))) fun q2r_qm2 =>
  nfP2 (p2Sub (p2ScaleC (-3456) (p2Mul q2r_qm2 (p2Sub q (p2Const 7))))
              (p2ScaleC 3456 (p2Mul q2r_qm2 (p2Sub (p2Add (p2ScaleC 2 r) q) (p2Const 6))))) fun c0 =>
  p2BernCheck c3 c2 c1 c0 (p2ScaleC 2 q2) (p2ScaleC 11 rp) 1 3 3 1

private theorem p2B2_sound {qP DP : List (List ℤ)} {u v : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hchk : p2B2_check qP DP = true) :
    let q := p2Eval qP u v
    let D := p2Eval DP u v
    1 ≤ bernB0 (b2C3 q D) (b2C2 q D) (b2C1 q D) (b2C0 q D) (2 * q ^ 2) (11 * (q + D - 1)) ∧
    3 ≤ bernB1 (b2C3 q D) (b2C2 q D) (b2C1 q D) (b2C0 q D) (2 * q ^ 2) (11 * (q + D - 1)) ∧
    3 ≤ bernB2 (b2C3 q D) (b2C2 q D) (b2C1 q D) (b2C0 q D) (2 * q ^ 2) (11 * (q + D - 1)) ∧
    1 ≤ bernB3 (b2C3 q D) (b2C2 q D) (b2C1 q D) (b2C0 q D) (2 * q ^ 2) (11 * (q + D - 1)) := by
  intro q D
  set rV : ℤ := q + D
  set rpV : ℤ := q + D - 1
  set X2V : ℤ := q * (5 * q + 19)
  set Y2V : ℤ := 6 * (3 * rpV - q)
  set baseV : ℤ := 64 * q ^ 2 * (q - 2) * (2 * q + 2) - 576 * q ^ 2 * (1 + D) - 36 * q ^ 2
  unfold p2B2_check at hchk
  obtain ⟨q', hq', hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  obtain ⟨D', hD', hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  obtain ⟨r, hr, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hrV : p2Eval r u v = rV := by rw [p2Eval_add, hq', hD'] at hr; exact hr
  obtain ⟨rp, hrp, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hrpV : p2Eval rp u v = rpV := by rw [p2Eval_sub, p2Eval_const, hrV] at hrp; exact hrp
  obtain ⟨q2, hq2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sq, hq'] at hq2
  obtain ⟨X2, hX2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hX2V : p2Eval X2 u v = X2V := by simp only [p2Eval_mul, p2Eval_add, p2Eval_scaleC, p2Eval_const, hq'] at hX2; exact hX2
  obtain ⟨Y2, hY2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hY2V : p2Eval Y2 u v = Y2V := by simp only [p2Eval_scaleC, p2Eval_sub, hrpV, hq'] at hY2; exact hY2
  obtain ⟨Y2_2, hY2_2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sq, hY2V] at hY2_2
  obtain ⟨base288, hbase, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hbaseV : p2Eval base288 u v = baseV := by
    simp only [p2Eval_sub, p2Eval_add, p2Eval_mul, p2Eval_scaleC, p2Eval_const, hq2, hq', hD'] at hbase
    exact hbase
  obtain ⟨rp8, hrp8, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_scaleC, hrpV] at hrp8
  obtain ⟨c3, hc3, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_mul, p2Eval_scaleC, hrpV, hY2_2] at hc3
  obtain ⟨c2, hc2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_mul, p2Eval_add, p2Eval_sub, p2Eval_scaleC, hrp8, hX2V, hY2V, hq2, hrpV, hY2_2] at hc2
  obtain ⟨c1, hc1, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_add, p2Eval_sub, p2Eval_mul, p2Eval_scaleC, p2Eval_sq, p2Eval_const, hrp8, hbaseV, hX2V, hq2, hrpV, hY2V, hY2_2, hq'] at hc1
  obtain ⟨q2r, hq2r, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_mul, p2Eval_sub, p2Eval_const, hq2, hrV, hq'] at hq2r
  obtain ⟨c0, hc0, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_sub, p2Eval_add, p2Eval_mul, p2Eval_scaleC, p2Eval_const, hq2r, hq', hrV] at hc0
  have h := p2BernCheck_sound hu hv hchk
  simp only [p2Eval_scaleC, hq2, hrpV] at h
  have eqc3 : p2Eval c3 u v = b2C3 q D := by change p2Eval c3 u v = (-64) * rpV * Y2V ^ 2; rw [hc3]
  have eqc2 : p2Eval c2 u v = b2C2 q D := by
    change p2Eval c2 u v = 8 * rpV * (24 * X2V * Y2V - 1728 * q ^ 2 * rpV + 12 * Y2V ^ 2)
    rw [hc2]; simp only [mul_assoc]; rfl
  have eqc1 : p2Eval c1 u v = b2C1 q D := by
    change p2Eval c1 u v = 8 * rpV * (6 * baseV - 24 * X2V ^ 2 + 1728 * q ^ 2 * rpV - 24 * X2V * Y2V - 4 * Y2V ^ 2) +
      1728 * q ^ 2 * rpV * (q - 7) ^ 2
    rw [hc1]; simp only [mul_assoc]; rfl
  have eqc0 : p2Eval c0 u v = b2C0 q D := by
    change p2Eval c0 u v = (-2) * 1728 * q ^ 2 * rV * (q - 2) * (q - 7) - 2 * 1728 * q ^ 2 * rV * (q - 2) * (2 * rV + q - 6)
    rw [hc0, show (-3456 : ℤ) = (-2) * 1728 from rfl, show (3456 : ℤ) = 2 * 1728 from rfl]
    simp only [mul_assoc]; rfl
  rwa [eqc3, eqc2, eqc1, eqc0] at h

private def p2C_check (q D : List (List ℤ)) : Bool :=
  nfP2 q fun q => nfP2 D fun D =>
  nfP2 (p2Add q D) fun r =>
  nfP2 (p2Sub r (p2Const 1)) fun rp =>
  nfP2 (p2Sq q) fun q2 =>
  nfP2 (p2Mul q (p2Add (p2ScaleC 5 q) (p2Const 19))) fun X2 =>
  nfP2 (p2ScaleC 6 (p2Sub (p2ScaleC 3 rp) q)) fun Y2 =>
  nfP2 (p2Sq Y2) fun Y2_2 =>
  nfP2 (p2Sub (p2Sub (p2Sub (p2Mul (p2Mul (p2ScaleC 192 q2) (p2Sub q (p2Const 1))) (p2Sub q (p2Const 2)))
                            (p2ScaleC 576 q2))
                     (p2Mul (p2ScaleC 288 q) (p2Sub (p2Add (p2Sub (p2ScaleC 4 (p2Sq r)) (p2ScaleC 4 r)) (p2Const 1)) q2)))
              (p2ScaleC 36 q2)) fun base288 =>
  nfP2 (p2ScaleC 4 rp) fun rp4 =>
  nfP2 (p2Mul (p2ScaleC (-32) rp) Y2_2) fun c3 =>
  nfP2 (p2Mul rp4 (p2Add (p2Sub (p2ScaleC 24 (p2Mul X2 Y2)) (p2ScaleC 1728 (p2Mul q2 rp))) (p2ScaleC 12 Y2_2))) fun c2 =>
  nfP2 (p2Mul rp4 (p2Sub (p2Sub (p2Add (p2Sub (p2ScaleC 6 base288) (p2ScaleC 24 (p2Sq X2)))
                                       (p2ScaleC 1728 (p2Mul q2 rp)))
                                (p2ScaleC 24 (p2Mul X2 Y2)))
                         (p2ScaleC 4 Y2_2))) fun c1 =>
  nfP2 (p2ScaleC (-1728) (p2Mul q2 (p2Mul r (p2Mul (p2Sub q (p2Const 2)) (p2Sub (p2Add (p2ScaleC 6 r) q) (p2Const 10)))))) fun c0 =>
  p2BernCheck c3 c2 c1 c0 (p2ScaleC 2 q2) (p2ScaleC 11 rp) 1 3 3 1

private theorem p2C_sound {qP DP : List (List ℤ)} {u v : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hchk : p2C_check qP DP = true) :
    let q := p2Eval qP u v
    let D := p2Eval DP u v
    1 ≤ bernB0 (cC3 q D) (cC2 q D) (cC1 q D) (cC0 q D) (2 * q ^ 2) (11 * (q + D - 1)) ∧
    3 ≤ bernB1 (cC3 q D) (cC2 q D) (cC1 q D) (cC0 q D) (2 * q ^ 2) (11 * (q + D - 1)) ∧
    3 ≤ bernB2 (cC3 q D) (cC2 q D) (cC1 q D) (cC0 q D) (2 * q ^ 2) (11 * (q + D - 1)) ∧
    1 ≤ bernB3 (cC3 q D) (cC2 q D) (cC1 q D) (cC0 q D) (2 * q ^ 2) (11 * (q + D - 1)) := by
  intro q D
  set rV : ℤ := q + D
  set rpV : ℤ := q + D - 1
  set X2V : ℤ := q * (5 * q + 19)
  set Y2V : ℤ := 6 * (3 * rpV - q)
  set baseV : ℤ := 192 * q ^ 2 * (q - 1) * (q - 2) - 576 * q ^ 2 - 288 * q * (4 * rV ^ 2 - 4 * rV + 1 - q ^ 2) - 36 * q ^ 2
  unfold p2C_check at hchk
  obtain ⟨q', hq', hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  obtain ⟨D', hD', hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  obtain ⟨r, hr, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hrV : p2Eval r u v = rV := by rw [p2Eval_add, hq', hD'] at hr; exact hr
  obtain ⟨rp, hrp, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hrpV : p2Eval rp u v = rpV := by rw [p2Eval_sub, p2Eval_const, hrV] at hrp; exact hrp
  obtain ⟨q2, hq2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sq, hq'] at hq2
  obtain ⟨X2, hX2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hX2V : p2Eval X2 u v = X2V := by simp only [p2Eval_mul, p2Eval_add, p2Eval_scaleC, p2Eval_const, hq'] at hX2; exact hX2
  obtain ⟨Y2, hY2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hY2V : p2Eval Y2 u v = Y2V := by simp only [p2Eval_scaleC, p2Eval_sub, hrpV, hq'] at hY2; exact hY2
  obtain ⟨Y2_2, hY2_2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_sq, hY2V] at hY2_2
  obtain ⟨base288, hbase, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  have hbaseV : p2Eval base288 u v = baseV := by
    simp only [p2Eval_sub, p2Eval_add, p2Eval_mul, p2Eval_scaleC, p2Eval_sq, p2Eval_const, hq2, hq', hrV] at hbase
    exact hbase
  obtain ⟨rp4, hrp4, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_scaleC, hrpV] at hrp4
  obtain ⟨c3, hc3, hchk⟩ := nfP2_eval (u := u) (v := v) hchk; rw [p2Eval_mul, p2Eval_scaleC, hrpV, hY2_2] at hc3
  obtain ⟨c2, hc2, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_mul, p2Eval_add, p2Eval_sub, p2Eval_scaleC, hrp4, hX2V, hY2V, hq2, hrpV, hY2_2] at hc2
  obtain ⟨c1, hc1, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_add, p2Eval_sub, p2Eval_mul, p2Eval_scaleC, p2Eval_sq, hrp4, hbaseV, hX2V, hq2, hrpV, hY2V, hY2_2] at hc1
  obtain ⟨c0, hc0, hchk⟩ := nfP2_eval (u := u) (v := v) hchk
  simp only [p2Eval_sub, p2Eval_add, p2Eval_mul, p2Eval_scaleC, p2Eval_const, hq2, hrV, hq'] at hc0
  have h := p2BernCheck_sound hu hv hchk
  simp only [p2Eval_scaleC, hq2, hrpV] at h
  have eqc3 : p2Eval c3 u v = cC3 q D := by change p2Eval c3 u v = (-32) * rpV * Y2V ^ 2; rw [hc3]
  have eqc2 : p2Eval c2 u v = cC2 q D := by
    change p2Eval c2 u v = 4 * rpV * (24 * X2V * Y2V - 1728 * q ^ 2 * rpV + 12 * Y2V ^ 2)
    rw [hc2]; simp only [mul_assoc]; rfl
  have eqc1 : p2Eval c1 u v = cC1 q D := by
    change p2Eval c1 u v = 4 * rpV * (6 * baseV - 24 * X2V ^ 2 + 1728 * q ^ 2 * rpV - 24 * X2V * Y2V - 4 * Y2V ^ 2)
    rw [hc1]; simp only [mul_assoc]; rfl
  have eqc0 : p2Eval c0 u v = cC0 q D := by
    change p2Eval c0 u v = (-1728) * q ^ 2 * rV * (q - 2) * (6 * rV + q - 10)
    rw [hc0]; simp only [mul_assoc]; rfl
  rwa [eqc3, eqc2, eqc1, eqc0] at h

private theorem certG_heq_id (D1c s1 qsd cr Y1sq b0X m1 : ℤ) :
    D1c * (48 * s1 ^ 2 * (m1 * qsd - s1 * m1 * (m1 - 1)) -
      (6 * m1 * b0X + 3 * cr * m1 * (m1 - 1) - Y1sq * m1 * (m1 - 1) * (2 * m1 - 1))) =
    D1c * ((2 * Y1sq) * m1 ^ 3 +
      ((-48) * s1 ^ 3 - 3 * cr - 3 * Y1sq) * m1 ^ 2 +
      (48 * s1 ^ 2 * (qsd + s1) - 6 * b0X + 3 * cr + Y1sq) * m1 + 0) := by ring

private theorem certE0_hcomb_id (D1c rp s1 qsd DD cr Y1sq b0X b16X m1 m2 gB3 tail : ℤ)
    (hb : b16X - 2 * b0X = -16 * s1 ^ 2 * DD) :
    D1c * (rp * (48 * s1 ^ 2 * (m1 * (2 * qsd - 2 * DD) - 2 * s1 * m1 * (m1 - 1)) +
      (6 * (m2 - m1) * b16X + 6 * cr * (m2 * (m2 - 1) - m1 * (m1 - 1)) -
        2 * Y1sq * (m2 * (m2 - 1) * (2 * m2 - 1) - m1 * (m1 - 1) * (2 * m1 - 1)))) - tail) =
    ((D1c * (rp * (-4 * Y1sq))) * m2 ^ 3 +
      (D1c * (rp * (6 * cr + 6 * Y1sq))) * m2 ^ 2 +
      (D1c * (rp * (6 * b16X - 6 * cr - 2 * Y1sq))) * m2 +
      (D1c * (-tail) + 2 * rp * gB3)) +
    2 * rp * (D1c * (48 * s1 ^ 2 * (m1 * qsd - s1 * m1 * (m1 - 1)) -
      (6 * m1 * b0X + 3 * cr * m1 * (m1 - 1) - Y1sq * m1 * (m1 - 1) * (2 * m1 - 1))) - gB3) := by
  linear_combination -6 * D1c * rp * m1 * hb

private theorem certB1_hcomb_id (D1c rp s1 qsd D cr Y1sq b0X b8X m1 m2 gB3 tail : ℤ)
    (hb : b8X - b0X = -16 * s1 ^ 2 * D) :
    D1c * (8 * rp * (48 * s1 ^ 2 * (m1 * (qsd - 2 * D) - s1 * m1 * (m1 - 1)) +
      (6 * (m2 - m1) * b8X + 3 * cr * (m2 * (m2 - 1) - m1 * (m1 - 1)) -
        Y1sq * (m2 * (m2 - 1) * (2 * m2 - 1) - m1 * (m1 - 1) * (2 * m1 - 1)))) - tail) =
    ((D1c * (8 * rp * (-2 * Y1sq))) * m2 ^ 3 +
      (D1c * (8 * rp * (3 * cr + 3 * Y1sq))) * m2 ^ 2 +
      (D1c * (8 * rp * (6 * b8X - 3 * cr - Y1sq))) * m2 +
      (D1c * (-tail) + 8 * rp * gB3)) +
    8 * rp * (D1c * (48 * s1 ^ 2 * (m1 * qsd - s1 * m1 * (m1 - 1)) -
      (6 * m1 * b0X + 3 * cr * m1 * (m1 - 1) - Y1sq * m1 * (m1 - 1) * (2 * m1 - 1))) - gB3) := by
  linear_combination -48 * D1c * rp * m1 * hb

private theorem certG_generic {r4 aRem d1_lo d1 D m1 : ℤ}
    (hr4 : 0 ≤ r4) (hdlo : 16 ≤ d1_lo)
    (hG1 : p2G_check r4 aRem (p2Add (p2Const d1_lo) p2V) (p2Const 1) = true)
    (hG2 : p2G_check r4 aRem (p2Add (p2Add (p2Const d1_lo) p2U) p2V) (p2Add (p2Const 2) p2U) = true)
    (hcone : (D = 1 ∧ d1_lo ≤ d1) ∨ (2 ≤ D ∧ d1_lo + (D - 2) ≤ d1))
    (hm1_lo : gN1 r4 aRem d1 D - gD1 r4 d1 D ≤ gD1 r4 d1 D * m1)
    (hm1_hi : gD1 r4 d1 D * m1 ≤ gN1 r4 aRem d1 D) :
    let q : ℤ := 4 * d1 + r4
    let rp : ℤ := q + D - 1
    let s1 : ℤ := d1 - 1
    let X1 : ℤ := 2 * s1 ^ 2 + (4 - q) * s1 + 2 * (q - 1) * d1
    let Y1 : ℤ := 2 * (rp - s1)
    let b0 : ℤ := 8 * s1 ^ 2 * (2 * q * d1 - 2 - 2 * d1 ^ 2) - s1 ^ 2
    bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D) ≤
      (rp - s1) ^ 3 * (48 * s1 ^ 2 * (m1 * (q * s1 - 2 * d1 ^ 2) - s1 * m1 * (m1 - 1)) -
        (6 * m1 * (b0 - X1 ^ 2) + 3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * m1 * (m1 - 1) -
          Y1 ^ 2 * m1 * (m1 - 1) * (2 * m1 - 1))) := by
  intro q rp s1 X1 Y1 b0
  have hD1 : 0 < gD1 r4 d1 D := by dsimp only [gD1]; rcases hcone with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  set r1 : ℤ := gN1 r4 aRem d1 D - gD1 r4 d1 D * m1
  set f1 : ℤ := gD1 r4 d1 D - r1
  have hr1 : 0 ≤ r1 := by dsimp only [r1]; omega
  have hf1 : 0 ≤ f1 := by dsimp only [f1, r1]; omega
  have hfr1 : f1 + r1 = gD1 r4 d1 D := by dsimp only [f1]; ring
  have hX1 : gD1 r4 d1 D * m1 = gN1 r4 aRem d1 D - r1 := by dsimp only [r1]; ring
  have hGb : 0 ≤ bernB0 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D) -
        bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D) ∧
      0 ≤ bernB1 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D) -
        3 * bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D) ∧
      0 ≤ bernB2 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D) -
        3 * bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D) := by
    rcases hcone with ⟨hD1eq, hlo⟩ | ⟨hD2, hlo⟩
    · have h := p2G_sound (u := 0) (v := d1 - d1_lo) le_rfl (by omega) hG1
      simp only [p2Eval_add, p2Eval_const, p2Eval_v] at h
      have ed1 : d1_lo + (d1 - d1_lo) = d1 := by ring
      rwa [ed1, ← hD1eq] at h
    · have h := p2G_sound (u := D - 2) (v := d1 - d1_lo - (D - 2)) (by omega) (by omega) hG2
      simp only [p2Eval_add, p2Eval_const, p2Eval_u, p2Eval_v] at h
      have ed1 : d1_lo + (D - 2) + (d1 - d1_lo - (D - 2)) = d1 := by ring
      have eD : 2 + (D - 2) = D := by ring
      rwa [ed1, eD] at h
  have hB := cubic_m_bernstein_ge_end hr1 hf1 hD1 hfr1 hX1 hGb.1 hGb.2.1 hGb.2.2
  have heq : (rp - s1) ^ 3 * (48 * s1 ^ 2 * (m1 * (q * s1 - 2 * d1 ^ 2) - s1 * m1 * (m1 - 1)) -
        (6 * m1 * (b0 - X1 ^ 2) + 3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * m1 * (m1 - 1) -
          Y1 ^ 2 * m1 * (m1 - 1) * (2 * m1 - 1))) =
      (gD1 r4 d1 D) ^ 3 * (gC3 r4 d1 D * m1 ^ 3 + gC2 r4 d1 D * m1 ^ 2 + gC1 r4 d1 D * m1 + 0) :=
    certG_heq_id ((rp - s1) ^ 3) s1 (q * s1 - 2 * d1 ^ 2) (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) (Y1 ^ 2) (b0 - X1 ^ 2) m1
  linarith only [hB, heq]

private theorem certE0_generic {r4 aRem kRem d1_lo d1 D m1 m2 : ℤ}
    (hr4 : 0 ≤ r4) (hdlo : 16 ≤ d1_lo)
    (hG1 : p2G_check r4 aRem (p2Add (p2Const d1_lo) p2V) (p2Const 1) = true)
    (hG2 : p2G_check r4 aRem (p2Add (p2Add (p2Const d1_lo) p2U) p2V) (p2Add (p2Const 2) p2U) = true)
    (hE1 : p2E0_check r4 aRem kRem (p2Add (p2Const d1_lo) p2V) (p2Const 1) = true)
    (hE2 : p2E0_check r4 aRem kRem (p2Add (p2Add (p2Const d1_lo) p2U) p2V) (p2Add (p2Const 2) p2U) = true)
    (hcone : (D = 1 ∧ d1_lo ≤ d1) ∨ (2 ≤ D ∧ d1_lo + (D - 2) ≤ d1))
    (hm1_lo : gN1 r4 aRem d1 D - gD1 r4 d1 D ≤ gD1 r4 d1 D * m1)
    (hm1_hi : gD1 r4 d1 D * m1 ≤ gN1 r4 aRem d1 D)
    (hm2_lo : d1 * (3 * d1 + r4) - (4 * d1 + r4 + D - 1) ≤ (4 * d1 + r4 + D - 1) * m2)
    (hm2_hi : (4 * d1 + r4 + D - 1) * m2 ≤ d1 * (3 * d1 + r4)) :
    let q : ℤ := 4 * d1 + r4
    let r : ℤ := q + D
    let rp : ℤ := q + D - 1
    let s1 : ℤ := d1 - 1
    let km : ℤ := 2 * d1 + kRem
    let X1 : ℤ := 2 * s1 ^ 2 + (4 - q) * s1 + 2 * (q - 1) * d1
    let Y1 : ℤ := 2 * (rp - s1)
    let b16 : ℤ := 8 * s1 ^ 2 * (4 * q * d1 - 4 - 4 * d1 ^ 2 - 2 * D * (D + 1)) - 2 * s1 ^ 2
    let s0 : ℤ := m2 - m1
    let s1s : ℤ := m2 * (m2 - 1) - m1 * (m1 - 1)
    let s2s : ℤ := m2 * (m2 - 1) * (2 * m2 - 1) - m1 * (m1 - 1) * (2 * m1 - 1)
    96 * s1 ^ 2 * r * km * (r + km - 2) <
      rp * (48 * s1 ^ 2 * (m1 * (2 * q * s1 - 4 * d1 ^ 2 - 2 * D * (D + 1)) - 2 * s1 * m1 * (m1 - 1)) +
        (6 * s0 * (b16 - 2 * X1 ^ 2) + 6 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * s1s - 2 * Y1 ^ 2 * s2s)) := by
  intro q r rp s1 km X1 Y1 b16 s0 s1s s2s
  have hD2p : 0 < 4 * d1 + r4 + D - 1 := by rcases hcone with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hD1p : 0 < rp - s1 := by dsimp only [rp, q, s1]; rcases hcone with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hrpp : 0 ≤ rp := by dsimp only [rp, q]; rcases hcone with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hG : 0 ≤ (rp - s1) ^ 3 * (48 * s1 ^ 2 * (m1 * (q * s1 - 2 * d1 ^ 2) - s1 * m1 * (m1 - 1)) -
        (6 * m1 * ((8 * s1 ^ 2 * (2 * q * d1 - 2 - 2 * d1 ^ 2) - s1 ^ 2) - X1 ^ 2) +
          3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * m1 * (m1 - 1) - Y1 ^ 2 * m1 * (m1 - 1) * (2 * m1 - 1))) -
      bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D) :=
    sub_nonneg.mpr (certG_generic hr4 hdlo hG1 hG2 hcone hm1_lo hm1_hi)
  set r2 : ℤ := d1 * (3 * d1 + r4) - (4 * d1 + r4 + D - 1) * m2
  set f2 : ℤ := (4 * d1 + r4 + D - 1) - r2
  have hr2 : 0 ≤ r2 := by dsimp only [r2]; omega
  have hf2 : 0 ≤ f2 := by dsimp only [f2, r2]; omega
  have hfr2 : f2 + r2 = 4 * d1 + r4 + D - 1 := by dsimp only [f2]; ring
  have hX2 : (4 * d1 + r4 + D - 1) * m2 = d1 * (3 * d1 + r4) - r2 := by dsimp only [r2]; ring
  have hEb : 1 ≤ bernB0 (e0C3 r4 d1 D) (e0C2 r4 d1 D) (e0C1 r4 d1 D) (e0C0 r4 aRem kRem d1 D)
          (d1 * (3 * d1 + r4)) (4 * d1 + r4 + D - 1) ∧
      3 ≤ bernB1 (e0C3 r4 d1 D) (e0C2 r4 d1 D) (e0C1 r4 d1 D) (e0C0 r4 aRem kRem d1 D)
          (d1 * (3 * d1 + r4)) (4 * d1 + r4 + D - 1) ∧
      3 ≤ bernB2 (e0C3 r4 d1 D) (e0C2 r4 d1 D) (e0C1 r4 d1 D) (e0C0 r4 aRem kRem d1 D)
          (d1 * (3 * d1 + r4)) (4 * d1 + r4 + D - 1) ∧
      1 ≤ bernB3 (e0C3 r4 d1 D) (e0C2 r4 d1 D) (e0C1 r4 d1 D) (e0C0 r4 aRem kRem d1 D)
          (d1 * (3 * d1 + r4)) (4 * d1 + r4 + D - 1) := by
    rcases hcone with ⟨hD1eq, hlo⟩ | ⟨hD2, hlo⟩
    · have h := p2E0_sound (u := 0) (v := d1 - d1_lo) le_rfl (by omega) hE1
      simp only [p2Eval_add, p2Eval_const, p2Eval_v] at h
      have ed1 : d1_lo + (d1 - d1_lo) = d1 := by ring
      rw [hD1eq]; rwa [ed1] at h
    · have h := p2E0_sound (u := D - 2) (v := d1 - d1_lo - (D - 2)) (by omega) (by omega) hE2
      simp only [p2Eval_add, p2Eval_const, p2Eval_u, p2Eval_v] at h
      have ed1 : d1_lo + (D - 2) + (d1 - d1_lo - (D - 2)) = d1 := by ring
      have eD : 2 + (D - 2) = D := by ring
      rwa [ed1, eD] at h
  have hH := cubic_m_bernstein_pos hr2 hf2 hD2p hfr2 hX2 hEb.1 hEb.2.1 hEb.2.2.1 hEb.2.2.2
  have hGmul : 0 ≤ 2 * rp * ((rp - s1) ^ 3 * (48 * s1 ^ 2 * (m1 * (q * s1 - 2 * d1 ^ 2) - s1 * m1 * (m1 - 1)) -
        (6 * m1 * ((8 * s1 ^ 2 * (2 * q * d1 - 2 - 2 * d1 ^ 2) - s1 ^ 2) - X1 ^ 2) +
          3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * m1 * (m1 - 1) - Y1 ^ 2 * m1 * (m1 - 1) * (2 * m1 - 1))) -
      bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D)) :=
    mul_nonneg (by linarith only [hrpp]) hG
  have hb_diff : (b16 - 2 * X1 ^ 2) - 2 * ((8 * s1 ^ 2 * (2 * q * d1 - 2 - 2 * d1 ^ 2) - s1 ^ 2) - X1 ^ 2) =
      -16 * s1 ^ 2 * (D * (D + 1)) := by
    dsimp only [b16]; ring
  have hcomb : (rp - s1) ^ 3 * (rp * (48 * s1 ^ 2 * (m1 * (2 * q * s1 - 4 * d1 ^ 2 - 2 * D * (D + 1)) - 2 * s1 * m1 * (m1 - 1)) +
        (6 * s0 * (b16 - 2 * X1 ^ 2) + 6 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * s1s - 2 * Y1 ^ 2 * s2s)) -
      96 * s1 ^ 2 * r * km * (r + km - 2)) =
      (e0C3 r4 d1 D * m2 ^ 3 + e0C2 r4 d1 D * m2 ^ 2 + e0C1 r4 d1 D * m2 + e0C0 r4 aRem kRem d1 D) +
      2 * rp * ((rp - s1) ^ 3 * (48 * s1 ^ 2 * (m1 * (q * s1 - 2 * d1 ^ 2) - s1 * m1 * (m1 - 1)) -
        (6 * m1 * ((8 * s1 ^ 2 * (2 * q * d1 - 2 - 2 * d1 ^ 2) - s1 ^ 2) - X1 ^ 2) +
          3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * m1 * (m1 - 1) - Y1 ^ 2 * m1 * (m1 - 1) * (2 * m1 - 1))) -
        bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D)) := by
    have hqsd : 2 * q * s1 - 4 * d1 ^ 2 - 2 * D * (D + 1) = 2 * (q * s1 - 2 * d1 ^ 2) - 2 * (D * (D + 1)) := by ring
    have hneg : -(96 * s1 ^ 2 * r * km * (r + km - 2)) = -96 * s1 ^ 2 * r * km * (r + km - 2) := by ring
    have hc := certE0_hcomb_id ((rp - s1) ^ 3) rp s1 (q * s1 - 2 * d1 ^ 2) (D * (D + 1))
      (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) (Y1 ^ 2) ((8 * s1 ^ 2 * (2 * q * d1 - 2 - 2 * d1 ^ 2) - s1 ^ 2) - X1 ^ 2)
      (b16 - 2 * X1 ^ 2) m1 m2
      (bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D))
      (96 * s1 ^ 2 * r * km * (r + km - 2)) hb_diff
    rw [← hqsd, hneg] at hc
    exact hc
  have hposD1 : 0 < (rp - s1) ^ 3 := by positivity
  have hgt : 0 < (rp - s1) ^ 3 * (rp * (48 * s1 ^ 2 * (m1 * (2 * q * s1 - 4 * d1 ^ 2 - 2 * D * (D + 1)) - 2 * s1 * m1 * (m1 - 1)) +
        (6 * s0 * (b16 - 2 * X1 ^ 2) + 6 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * s1s - 2 * Y1 ^ 2 * s2s)) -
      96 * s1 ^ 2 * r * km * (r + km - 2)) := by linarith only [hcomb, hH, hGmul]
  have hdiff := pos_of_mul_pos_right hgt hposD1.le
  linarith only [hdiff]

private theorem certB1_generic {r4 aRem kRem d1_lo d1 D m1 m2 : ℤ}
    (hr4 : 0 ≤ r4) (hdlo : 16 ≤ d1_lo)
    (hG1 : p2G_check r4 aRem (p2Add (p2Const d1_lo) p2V) (p2Const 1) = true)
    (hG2 : p2G_check r4 aRem (p2Add (p2Add (p2Const d1_lo) p2U) p2V) (p2Add (p2Const 2) p2U) = true)
    (hB1 : p2B1_check r4 aRem kRem (p2Add (p2Const d1_lo) p2V) (p2Const 1) = true)
    (hB2 : p2B1_check r4 aRem kRem (p2Add (p2Add (p2Const d1_lo) p2U) p2V) (p2Add (p2Const 2) p2U) = true)
    (hcone : (D = 1 ∧ d1_lo ≤ d1) ∨ (2 ≤ D ∧ d1_lo + (D - 2) ≤ d1))
    (hm1_lo : gN1 r4 aRem d1 D - gD1 r4 d1 D ≤ gD1 r4 d1 D * m1)
    (hm1_hi : gD1 r4 d1 D * m1 ≤ gN1 r4 aRem d1 D)
    (hm2_lo : d1 * (3 * d1 + r4) - (4 * d1 + r4 + D - 1) ≤ (4 * d1 + r4 + D - 1) * m2)
    (hm2_hi : (4 * d1 + r4 + D - 1) * m2 ≤ d1 * (3 * d1 + r4)) :
    let q : ℤ := 4 * d1 + r4
    let r : ℤ := q + D
    let rp : ℤ := q + D - 1
    let s1 : ℤ := d1 - 1
    let km : ℤ := 2 * d1 + kRem
    let X1 : ℤ := 2 * s1 ^ 2 + (4 - q) * s1 + 2 * (q - 1) * d1
    let Y1 : ℤ := 2 * (rp - s1)
    let b8 : ℤ := 8 * s1 ^ 2 * (2 * q * d1 - 2 - 2 * d1 ^ 2 - 2 * D) - s1 ^ 2
    let s0 : ℤ := m2 - m1
    let s1s : ℤ := m2 * (m2 - 1) - m1 * (m1 - 1)
    let s2s : ℤ := m2 * (m2 - 1) * (2 * m2 - 1) - m1 * (m1 - 1) * (2 * m1 - 1)
    48 * s1 ^ 2 * (8 * r * km * (r + km - 2) + 7 * r ^ 2) <
      8 * rp * (48 * s1 ^ 2 * (m1 * (q * s1 - 2 * d1 ^ 2 - 2 * D) - s1 * m1 * (m1 - 1)) +
        (6 * s0 * (b8 - X1 ^ 2) + 3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * s1s - Y1 ^ 2 * s2s)) := by
  intro q r rp s1 km X1 Y1 b8 s0 s1s s2s
  have hD2p : 0 < 4 * d1 + r4 + D - 1 := by rcases hcone with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hD1p : 0 < rp - s1 := by dsimp only [rp, q, s1]; rcases hcone with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hrpp : 0 ≤ rp := by dsimp only [rp, q]; rcases hcone with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hG : 0 ≤ (rp - s1) ^ 3 * (48 * s1 ^ 2 * (m1 * (q * s1 - 2 * d1 ^ 2) - s1 * m1 * (m1 - 1)) -
        (6 * m1 * ((8 * s1 ^ 2 * (2 * q * d1 - 2 - 2 * d1 ^ 2) - s1 ^ 2) - X1 ^ 2) +
          3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * m1 * (m1 - 1) - Y1 ^ 2 * m1 * (m1 - 1) * (2 * m1 - 1))) -
      bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D) :=
    sub_nonneg.mpr (certG_generic hr4 hdlo hG1 hG2 hcone hm1_lo hm1_hi)
  set r2 : ℤ := d1 * (3 * d1 + r4) - (4 * d1 + r4 + D - 1) * m2
  set f2 : ℤ := (4 * d1 + r4 + D - 1) - r2
  have hr2 : 0 ≤ r2 := by dsimp only [r2]; omega
  have hf2 : 0 ≤ f2 := by dsimp only [f2, r2]; omega
  have hfr2 : f2 + r2 = 4 * d1 + r4 + D - 1 := by dsimp only [f2]; ring
  have hX2 : (4 * d1 + r4 + D - 1) * m2 = d1 * (3 * d1 + r4) - r2 := by dsimp only [r2]; ring
  have hBb : 1 ≤ bernB0 (b1C3 r4 d1 D) (b1C2 r4 d1 D) (b1C1 r4 d1 D) (b1C0 r4 aRem kRem d1 D)
          (d1 * (3 * d1 + r4)) (4 * d1 + r4 + D - 1) ∧
      3 ≤ bernB1 (b1C3 r4 d1 D) (b1C2 r4 d1 D) (b1C1 r4 d1 D) (b1C0 r4 aRem kRem d1 D)
          (d1 * (3 * d1 + r4)) (4 * d1 + r4 + D - 1) ∧
      3 ≤ bernB2 (b1C3 r4 d1 D) (b1C2 r4 d1 D) (b1C1 r4 d1 D) (b1C0 r4 aRem kRem d1 D)
          (d1 * (3 * d1 + r4)) (4 * d1 + r4 + D - 1) ∧
      1 ≤ bernB3 (b1C3 r4 d1 D) (b1C2 r4 d1 D) (b1C1 r4 d1 D) (b1C0 r4 aRem kRem d1 D)
          (d1 * (3 * d1 + r4)) (4 * d1 + r4 + D - 1) := by
    rcases hcone with ⟨hD1eq, hlo⟩ | ⟨hD2, hlo⟩
    · have h := p2B1_sound (u := 0) (v := d1 - d1_lo) le_rfl (by omega) hB1
      simp only [p2Eval_add, p2Eval_const, p2Eval_v] at h
      have ed1 : d1_lo + (d1 - d1_lo) = d1 := by ring
      rw [hD1eq]; rwa [ed1] at h
    · have h := p2B1_sound (u := D - 2) (v := d1 - d1_lo - (D - 2)) (by omega) (by omega) hB2
      simp only [p2Eval_add, p2Eval_const, p2Eval_u, p2Eval_v] at h
      have ed1 : d1_lo + (D - 2) + (d1 - d1_lo - (D - 2)) = d1 := by ring
      have eD : 2 + (D - 2) = D := by ring
      rwa [ed1, eD] at h
  have hH := cubic_m_bernstein_pos hr2 hf2 hD2p hfr2 hX2 hBb.1 hBb.2.1 hBb.2.2.1 hBb.2.2.2
  have hGmul : 0 ≤ 8 * rp * ((rp - s1) ^ 3 * (48 * s1 ^ 2 * (m1 * (q * s1 - 2 * d1 ^ 2) - s1 * m1 * (m1 - 1)) -
        (6 * m1 * ((8 * s1 ^ 2 * (2 * q * d1 - 2 - 2 * d1 ^ 2) - s1 ^ 2) - X1 ^ 2) +
          3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * m1 * (m1 - 1) - Y1 ^ 2 * m1 * (m1 - 1) * (2 * m1 - 1))) -
      bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D)) :=
    mul_nonneg (by linarith only [hrpp]) hG
  have hb_diff : (b8 - X1 ^ 2) - ((8 * s1 ^ 2 * (2 * q * d1 - 2 - 2 * d1 ^ 2) - s1 ^ 2) - X1 ^ 2) =
      -16 * s1 ^ 2 * D := by
    dsimp only [b8]; ring
  have hcomb : (rp - s1) ^ 3 * (8 * rp * (48 * s1 ^ 2 * (m1 * (q * s1 - 2 * d1 ^ 2 - 2 * D) - s1 * m1 * (m1 - 1)) +
        (6 * s0 * (b8 - X1 ^ 2) + 3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * s1s - Y1 ^ 2 * s2s)) -
      48 * s1 ^ 2 * (8 * r * km * (r + km - 2) + 7 * r ^ 2)) =
      (b1C3 r4 d1 D * m2 ^ 3 + b1C2 r4 d1 D * m2 ^ 2 + b1C1 r4 d1 D * m2 + b1C0 r4 aRem kRem d1 D) +
      8 * rp * ((rp - s1) ^ 3 * (48 * s1 ^ 2 * (m1 * (q * s1 - 2 * d1 ^ 2) - s1 * m1 * (m1 - 1)) -
        (6 * m1 * ((8 * s1 ^ 2 * (2 * q * d1 - 2 - 2 * d1 ^ 2) - s1 ^ 2) - X1 ^ 2) +
          3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * m1 * (m1 - 1) - Y1 ^ 2 * m1 * (m1 - 1) * (2 * m1 - 1))) -
        bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D)) := by
    have hneg : -(48 * s1 ^ 2 * (8 * r * km * (r + km - 2) + 7 * r ^ 2)) =
        -48 * s1 ^ 2 * (8 * r * km * (r + km - 2) + 7 * r ^ 2) := by ring
    have hc := certB1_hcomb_id ((rp - s1) ^ 3) rp s1 (q * s1 - 2 * d1 ^ 2) D
      (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) (Y1 ^ 2) ((8 * s1 ^ 2 * (2 * q * d1 - 2 - 2 * d1 ^ 2) - s1 ^ 2) - X1 ^ 2)
      (b8 - X1 ^ 2) m1 m2
      (bernB3 (gC3 r4 d1 D) (gC2 r4 d1 D) (gC1 r4 d1 D) 0 (gN1 r4 aRem d1 D) (gD1 r4 d1 D))
      (48 * s1 ^ 2 * (8 * r * km * (r + km - 2) + 7 * r ^ 2)) hb_diff
    rw [hneg] at hc
    exact hc
  have hposD1 : 0 < (rp - s1) ^ 3 := by positivity
  have hgt : 0 < (rp - s1) ^ 3 * (8 * rp * (48 * s1 ^ 2 * (m1 * (q * s1 - 2 * d1 ^ 2 - 2 * D) - s1 * m1 * (m1 - 1)) +
        (6 * s0 * (b8 - X1 ^ 2) + 3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * s1s - Y1 ^ 2 * s2s)) -
      48 * s1 ^ 2 * (8 * r * km * (r + km - 2) + 7 * r ^ 2)) := by linarith only [hcomb, hH, hGmul]
  have hdiff := pos_of_mul_pos_right hgt hposD1.le
  linarith only [hdiff]

-- Shared pure-kernel `decide +kernel` certificate verifications (zero `ring`/`MetaM` bloat, zero extra axioms!).
private theorem p2_chk_G_r0_1 : p2G_check 0 0 (p2Add (p2Const 17) p2V) (p2Const 1) = true := by decide +kernel
private theorem p2_chk_G_r0_2 : p2G_check 0 0 (p2Add (p2Add (p2Const 17) p2U) p2V) (p2Add (p2Const 2) p2U) = true := by decide +kernel
private theorem p2_chk_G_r1_1 : p2G_check 1 1 (p2Add (p2Const 16) p2V) (p2Const 1) = true := by decide +kernel
private theorem p2_chk_G_r1_2 : p2G_check 1 1 (p2Add (p2Add (p2Const 16) p2U) p2V) (p2Add (p2Const 2) p2U) = true := by decide +kernel
private theorem p2_chk_G_r2_1 : p2G_check 2 1 (p2Add (p2Const 16) p2V) (p2Const 1) = true := by decide +kernel
private theorem p2_chk_G_r2_2 : p2G_check 2 1 (p2Add (p2Add (p2Const 16) p2U) p2V) (p2Add (p2Const 2) p2U) = true := by decide +kernel
private theorem p2_chk_G_r3_1 : p2G_check 3 2 (p2Add (p2Const 16) p2V) (p2Const 1) = true := by decide +kernel
private theorem p2_chk_G_r3_2 : p2G_check 3 2 (p2Add (p2Add (p2Const 16) p2U) p2V) (p2Add (p2Const 2) p2U) = true := by decide +kernel

private theorem p2_chk_E0_r0_1 : p2E0_check 0 0 (-1) (p2Add (p2Const 17) p2V) (p2Const 1) = true := by decide +kernel
private theorem p2_chk_E0_r0_2 : p2E0_check 0 0 (-1) (p2Add (p2Add (p2Const 17) p2U) p2V) (p2Add (p2Const 2) p2U) = true := by decide +kernel
private theorem p2_chk_E0_r1_1 : p2E0_check 1 1 (-1) (p2Add (p2Const 16) p2V) (p2Const 1) = true := by decide +kernel
private theorem p2_chk_E0_r1_2 : p2E0_check 1 1 (-1) (p2Add (p2Add (p2Const 16) p2U) p2V) (p2Add (p2Const 2) p2U) = true := by decide +kernel
private theorem p2_chk_E0_r2_1 : p2E0_check 2 1 0 (p2Add (p2Const 16) p2V) (p2Const 1) = true := by decide +kernel
private theorem p2_chk_E0_r2_2 : p2E0_check 2 1 0 (p2Add (p2Add (p2Const 16) p2U) p2V) (p2Add (p2Const 2) p2U) = true := by decide +kernel
private theorem p2_chk_E0_r3_1 : p2E0_check 3 2 0 (p2Add (p2Const 16) p2V) (p2Const 1) = true := by decide +kernel
private theorem p2_chk_E0_r3_2 : p2E0_check 3 2 0 (p2Add (p2Add (p2Const 16) p2U) p2V) (p2Add (p2Const 2) p2U) = true := by decide +kernel

private theorem p2_chk_B1_r0_1 : p2B1_check 0 0 (-1) (p2Add (p2Const 17) p2V) (p2Const 1) = true := by decide +kernel
private theorem p2_chk_B1_r0_2 : p2B1_check 0 0 (-1) (p2Add (p2Add (p2Const 17) p2U) p2V) (p2Add (p2Const 2) p2U) = true := by decide +kernel
private theorem p2_chk_B1_r1_1 : p2B1_check 1 1 (-1) (p2Add (p2Const 16) p2V) (p2Const 1) = true := by decide +kernel
private theorem p2_chk_B1_r1_2 : p2B1_check 1 1 (-1) (p2Add (p2Add (p2Const 16) p2U) p2V) (p2Add (p2Const 2) p2U) = true := by decide +kernel
private theorem p2_chk_B1_r2_1 : p2B1_check 2 1 0 (p2Add (p2Const 16) p2V) (p2Const 1) = true := by decide +kernel
private theorem p2_chk_B1_r2_2 : p2B1_check 2 1 0 (p2Add (p2Add (p2Const 16) p2U) p2V) (p2Add (p2Const 2) p2U) = true := by decide +kernel
private theorem p2_chk_B1_r3_1 : p2B1_check 3 2 0 (p2Add (p2Const 16) p2V) (p2Const 1) = true := by decide +kernel
private theorem p2_chk_B1_r3_2 : p2B1_check 3 2 0 (p2Add (p2Add (p2Const 16) p2U) p2V) (p2Add (p2Const 2) p2U) = true := by decide +kernel

private theorem p2_chk_B2_1 : p2B2_check (p2Add (p2Const 65) p2V) (p2Const 1) = true := by decide +kernel
private theorem p2_chk_B2_2 : p2B2_check (p2Add (p2Add (p2Const 65) (p2ScaleC 4 p2U)) p2V) (p2Add (p2Const 2) p2U) = true := by decide +kernel
private theorem p2_chk_C_1 : p2C_check (p2Add (p2Const 65) p2V) (p2Const 1) = true := by decide +kernel
private theorem p2_chk_C_2 : p2C_check (p2Add (p2Add (p2Const 65) (p2ScaleC 4 p2U)) p2V) (p2Add (p2Const 2) p2U) = true := by decide +kernel

private theorem certE0_r0 {d1 D m1 m2 : ℤ}
    (hcone : (D = 1 ∧ 17 ≤ d1) ∨ (2 ≤ D ∧ 17 + (D - 2) ≤ d1))
    (hm1_lo : gN1 0 0 d1 D - gD1 0 d1 D ≤ gD1 0 d1 D * m1)
    (hm1_hi : gD1 0 d1 D * m1 ≤ gN1 0 0 d1 D)
    (hm2_lo : d1 * (3 * d1 + 0) - (4 * d1 + 0 + D - 1) ≤ (4 * d1 + 0 + D - 1) * m2)
    (hm2_hi : (4 * d1 + 0 + D - 1) * m2 ≤ d1 * (3 * d1 + 0)) :
    let q : ℤ := 4 * d1 + 0
    let r : ℤ := q + D
    let rp : ℤ := q + D - 1
    let s1 : ℤ := d1 - 1
    let km : ℤ := 2 * d1 + (-1)
    let X1 : ℤ := 2 * s1 ^ 2 + (4 - q) * s1 + 2 * (q - 1) * d1
    let Y1 : ℤ := 2 * (rp - s1)
    let b16 : ℤ := 8 * s1 ^ 2 * (4 * q * d1 - 4 - 4 * d1 ^ 2 - 2 * D * (D + 1)) - 2 * s1 ^ 2
    let s0 : ℤ := m2 - m1
    let s1s : ℤ := m2 * (m2 - 1) - m1 * (m1 - 1)
    let s2s : ℤ := m2 * (m2 - 1) * (2 * m2 - 1) - m1 * (m1 - 1) * (2 * m1 - 1)
    96 * s1 ^ 2 * r * km * (r + km - 2) <
      rp * (48 * s1 ^ 2 * (m1 * (2 * q * s1 - 4 * d1 ^ 2 - 2 * D * (D + 1)) - 2 * s1 * m1 * (m1 - 1)) +
        (6 * s0 * (b16 - 2 * X1 ^ 2) + 6 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * s1s - 2 * Y1 ^ 2 * s2s)) :=
  certE0_generic (r4 := 0) (aRem := 0) (kRem := -1) (d1_lo := 17) (by omega) (by omega)
    p2_chk_G_r0_1 p2_chk_G_r0_2 p2_chk_E0_r0_1 p2_chk_E0_r0_2 hcone hm1_lo hm1_hi hm2_lo hm2_hi

private theorem certB1_r0 {d1 D m1 m2 : ℤ}
    (hcone : (D = 1 ∧ 17 ≤ d1) ∨ (2 ≤ D ∧ 17 + (D - 2) ≤ d1))
    (hm1_lo : gN1 0 0 d1 D - gD1 0 d1 D ≤ gD1 0 d1 D * m1)
    (hm1_hi : gD1 0 d1 D * m1 ≤ gN1 0 0 d1 D)
    (hm2_lo : d1 * (3 * d1 + 0) - (4 * d1 + 0 + D - 1) ≤ (4 * d1 + 0 + D - 1) * m2)
    (hm2_hi : (4 * d1 + 0 + D - 1) * m2 ≤ d1 * (3 * d1 + 0)) :
    let q : ℤ := 4 * d1 + 0
    let r : ℤ := q + D
    let rp : ℤ := q + D - 1
    let s1 : ℤ := d1 - 1
    let km : ℤ := 2 * d1 + (-1)
    let X1 : ℤ := 2 * s1 ^ 2 + (4 - q) * s1 + 2 * (q - 1) * d1
    let Y1 : ℤ := 2 * (rp - s1)
    let b8 : ℤ := 8 * s1 ^ 2 * (2 * q * d1 - 2 - 2 * d1 ^ 2 - 2 * D) - s1 ^ 2
    let s0 : ℤ := m2 - m1
    let s1s : ℤ := m2 * (m2 - 1) - m1 * (m1 - 1)
    let s2s : ℤ := m2 * (m2 - 1) * (2 * m2 - 1) - m1 * (m1 - 1) * (2 * m1 - 1)
    48 * s1 ^ 2 * (8 * r * km * (r + km - 2) + 7 * r ^ 2) <
      8 * rp * (48 * s1 ^ 2 * (m1 * (q * s1 - 2 * d1 ^ 2 - 2 * D) - s1 * m1 * (m1 - 1)) +
        (6 * s0 * (b8 - X1 ^ 2) + 3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * s1s - Y1 ^ 2 * s2s)) :=
  certB1_generic (r4 := 0) (aRem := 0) (kRem := -1) (d1_lo := 17) (by omega) (by omega)
    p2_chk_G_r0_1 p2_chk_G_r0_2 p2_chk_B1_r0_1 p2_chk_B1_r0_2 hcone hm1_lo hm1_hi hm2_lo hm2_hi

private theorem certE0_r1 {d1 D m1 m2 : ℤ}
    (hcone : (D = 1 ∧ 16 ≤ d1) ∨ (2 ≤ D ∧ 16 + (D - 2) ≤ d1))
    (hm1_lo : gN1 1 1 d1 D - gD1 1 d1 D ≤ gD1 1 d1 D * m1)
    (hm1_hi : gD1 1 d1 D * m1 ≤ gN1 1 1 d1 D)
    (hm2_lo : d1 * (3 * d1 + 1) - (4 * d1 + 1 + D - 1) ≤ (4 * d1 + 1 + D - 1) * m2)
    (hm2_hi : (4 * d1 + 1 + D - 1) * m2 ≤ d1 * (3 * d1 + 1)) :
    let q : ℤ := 4 * d1 + 1
    let r : ℤ := q + D
    let rp : ℤ := q + D - 1
    let s1 : ℤ := d1 - 1
    let km : ℤ := 2 * d1 + (-1)
    let X1 : ℤ := 2 * s1 ^ 2 + (4 - q) * s1 + 2 * (q - 1) * d1
    let Y1 : ℤ := 2 * (rp - s1)
    let b16 : ℤ := 8 * s1 ^ 2 * (4 * q * d1 - 4 - 4 * d1 ^ 2 - 2 * D * (D + 1)) - 2 * s1 ^ 2
    let s0 : ℤ := m2 - m1
    let s1s : ℤ := m2 * (m2 - 1) - m1 * (m1 - 1)
    let s2s : ℤ := m2 * (m2 - 1) * (2 * m2 - 1) - m1 * (m1 - 1) * (2 * m1 - 1)
    96 * s1 ^ 2 * r * km * (r + km - 2) <
      rp * (48 * s1 ^ 2 * (m1 * (2 * q * s1 - 4 * d1 ^ 2 - 2 * D * (D + 1)) - 2 * s1 * m1 * (m1 - 1)) +
        (6 * s0 * (b16 - 2 * X1 ^ 2) + 6 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * s1s - 2 * Y1 ^ 2 * s2s)) :=
  certE0_generic (r4 := 1) (aRem := 1) (kRem := -1) (d1_lo := 16) (by omega) (by omega)
    p2_chk_G_r1_1 p2_chk_G_r1_2 p2_chk_E0_r1_1 p2_chk_E0_r1_2 hcone hm1_lo hm1_hi hm2_lo hm2_hi

private theorem certB1_r1 {d1 D m1 m2 : ℤ}
    (hcone : (D = 1 ∧ 16 ≤ d1) ∨ (2 ≤ D ∧ 16 + (D - 2) ≤ d1))
    (hm1_lo : gN1 1 1 d1 D - gD1 1 d1 D ≤ gD1 1 d1 D * m1)
    (hm1_hi : gD1 1 d1 D * m1 ≤ gN1 1 1 d1 D)
    (hm2_lo : d1 * (3 * d1 + 1) - (4 * d1 + 1 + D - 1) ≤ (4 * d1 + 1 + D - 1) * m2)
    (hm2_hi : (4 * d1 + 1 + D - 1) * m2 ≤ d1 * (3 * d1 + 1)) :
    let q : ℤ := 4 * d1 + 1
    let r : ℤ := q + D
    let rp : ℤ := q + D - 1
    let s1 : ℤ := d1 - 1
    let km : ℤ := 2 * d1 + (-1)
    let X1 : ℤ := 2 * s1 ^ 2 + (4 - q) * s1 + 2 * (q - 1) * d1
    let Y1 : ℤ := 2 * (rp - s1)
    let b8 : ℤ := 8 * s1 ^ 2 * (2 * q * d1 - 2 - 2 * d1 ^ 2 - 2 * D) - s1 ^ 2
    let s0 : ℤ := m2 - m1
    let s1s : ℤ := m2 * (m2 - 1) - m1 * (m1 - 1)
    let s2s : ℤ := m2 * (m2 - 1) * (2 * m2 - 1) - m1 * (m1 - 1) * (2 * m1 - 1)
    48 * s1 ^ 2 * (8 * r * km * (r + km - 2) + 7 * r ^ 2) <
      8 * rp * (48 * s1 ^ 2 * (m1 * (q * s1 - 2 * d1 ^ 2 - 2 * D) - s1 * m1 * (m1 - 1)) +
        (6 * s0 * (b8 - X1 ^ 2) + 3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * s1s - Y1 ^ 2 * s2s)) :=
  certB1_generic (r4 := 1) (aRem := 1) (kRem := -1) (d1_lo := 16) (by omega) (by omega)
    p2_chk_G_r1_1 p2_chk_G_r1_2 p2_chk_B1_r1_1 p2_chk_B1_r1_2 hcone hm1_lo hm1_hi hm2_lo hm2_hi

private theorem certE0_r2 {d1 D m1 m2 : ℤ}
    (hcone : (D = 1 ∧ 16 ≤ d1) ∨ (2 ≤ D ∧ 16 + (D - 2) ≤ d1))
    (hm1_lo : gN1 2 1 d1 D - gD1 2 d1 D ≤ gD1 2 d1 D * m1)
    (hm1_hi : gD1 2 d1 D * m1 ≤ gN1 2 1 d1 D)
    (hm2_lo : d1 * (3 * d1 + 2) - (4 * d1 + 2 + D - 1) ≤ (4 * d1 + 2 + D - 1) * m2)
    (hm2_hi : (4 * d1 + 2 + D - 1) * m2 ≤ d1 * (3 * d1 + 2)) :
    let q : ℤ := 4 * d1 + 2
    let r : ℤ := q + D
    let rp : ℤ := q + D - 1
    let s1 : ℤ := d1 - 1
    let km : ℤ := 2 * d1 + (0)
    let X1 : ℤ := 2 * s1 ^ 2 + (4 - q) * s1 + 2 * (q - 1) * d1
    let Y1 : ℤ := 2 * (rp - s1)
    let b16 : ℤ := 8 * s1 ^ 2 * (4 * q * d1 - 4 - 4 * d1 ^ 2 - 2 * D * (D + 1)) - 2 * s1 ^ 2
    let s0 : ℤ := m2 - m1
    let s1s : ℤ := m2 * (m2 - 1) - m1 * (m1 - 1)
    let s2s : ℤ := m2 * (m2 - 1) * (2 * m2 - 1) - m1 * (m1 - 1) * (2 * m1 - 1)
    96 * s1 ^ 2 * r * km * (r + km - 2) <
      rp * (48 * s1 ^ 2 * (m1 * (2 * q * s1 - 4 * d1 ^ 2 - 2 * D * (D + 1)) - 2 * s1 * m1 * (m1 - 1)) +
        (6 * s0 * (b16 - 2 * X1 ^ 2) + 6 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * s1s - 2 * Y1 ^ 2 * s2s)) :=
  certE0_generic (r4 := 2) (aRem := 1) (kRem := 0) (d1_lo := 16) (by omega) (by omega)
    p2_chk_G_r2_1 p2_chk_G_r2_2 p2_chk_E0_r2_1 p2_chk_E0_r2_2 hcone hm1_lo hm1_hi hm2_lo hm2_hi

private theorem certB1_r2 {d1 D m1 m2 : ℤ}
    (hcone : (D = 1 ∧ 16 ≤ d1) ∨ (2 ≤ D ∧ 16 + (D - 2) ≤ d1))
    (hm1_lo : gN1 2 1 d1 D - gD1 2 d1 D ≤ gD1 2 d1 D * m1)
    (hm1_hi : gD1 2 d1 D * m1 ≤ gN1 2 1 d1 D)
    (hm2_lo : d1 * (3 * d1 + 2) - (4 * d1 + 2 + D - 1) ≤ (4 * d1 + 2 + D - 1) * m2)
    (hm2_hi : (4 * d1 + 2 + D - 1) * m2 ≤ d1 * (3 * d1 + 2)) :
    let q : ℤ := 4 * d1 + 2
    let r : ℤ := q + D
    let rp : ℤ := q + D - 1
    let s1 : ℤ := d1 - 1
    let km : ℤ := 2 * d1 + (0)
    let X1 : ℤ := 2 * s1 ^ 2 + (4 - q) * s1 + 2 * (q - 1) * d1
    let Y1 : ℤ := 2 * (rp - s1)
    let b8 : ℤ := 8 * s1 ^ 2 * (2 * q * d1 - 2 - 2 * d1 ^ 2 - 2 * D) - s1 ^ 2
    let s0 : ℤ := m2 - m1
    let s1s : ℤ := m2 * (m2 - 1) - m1 * (m1 - 1)
    let s2s : ℤ := m2 * (m2 - 1) * (2 * m2 - 1) - m1 * (m1 - 1) * (2 * m1 - 1)
    48 * s1 ^ 2 * (8 * r * km * (r + km - 2) + 7 * r ^ 2) <
      8 * rp * (48 * s1 ^ 2 * (m1 * (q * s1 - 2 * d1 ^ 2 - 2 * D) - s1 * m1 * (m1 - 1)) +
        (6 * s0 * (b8 - X1 ^ 2) + 3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * s1s - Y1 ^ 2 * s2s)) :=
  certB1_generic (r4 := 2) (aRem := 1) (kRem := 0) (d1_lo := 16) (by omega) (by omega)
    p2_chk_G_r2_1 p2_chk_G_r2_2 p2_chk_B1_r2_1 p2_chk_B1_r2_2 hcone hm1_lo hm1_hi hm2_lo hm2_hi

private theorem certE0_r3 {d1 D m1 m2 : ℤ}
    (hcone : (D = 1 ∧ 16 ≤ d1) ∨ (2 ≤ D ∧ 16 + (D - 2) ≤ d1))
    (hm1_lo : gN1 3 2 d1 D - gD1 3 d1 D ≤ gD1 3 d1 D * m1)
    (hm1_hi : gD1 3 d1 D * m1 ≤ gN1 3 2 d1 D)
    (hm2_lo : d1 * (3 * d1 + 3) - (4 * d1 + 3 + D - 1) ≤ (4 * d1 + 3 + D - 1) * m2)
    (hm2_hi : (4 * d1 + 3 + D - 1) * m2 ≤ d1 * (3 * d1 + 3)) :
    let q : ℤ := 4 * d1 + 3
    let r : ℤ := q + D
    let rp : ℤ := q + D - 1
    let s1 : ℤ := d1 - 1
    let km : ℤ := 2 * d1 + (0)
    let X1 : ℤ := 2 * s1 ^ 2 + (4 - q) * s1 + 2 * (q - 1) * d1
    let Y1 : ℤ := 2 * (rp - s1)
    let b16 : ℤ := 8 * s1 ^ 2 * (4 * q * d1 - 4 - 4 * d1 ^ 2 - 2 * D * (D + 1)) - 2 * s1 ^ 2
    let s0 : ℤ := m2 - m1
    let s1s : ℤ := m2 * (m2 - 1) - m1 * (m1 - 1)
    let s2s : ℤ := m2 * (m2 - 1) * (2 * m2 - 1) - m1 * (m1 - 1) * (2 * m1 - 1)
    96 * s1 ^ 2 * r * km * (r + km - 2) <
      rp * (48 * s1 ^ 2 * (m1 * (2 * q * s1 - 4 * d1 ^ 2 - 2 * D * (D + 1)) - 2 * s1 * m1 * (m1 - 1)) +
        (6 * s0 * (b16 - 2 * X1 ^ 2) + 6 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * s1s - 2 * Y1 ^ 2 * s2s)) :=
  certE0_generic (r4 := 3) (aRem := 2) (kRem := 0) (d1_lo := 16) (by omega) (by omega)
    p2_chk_G_r3_1 p2_chk_G_r3_2 p2_chk_E0_r3_1 p2_chk_E0_r3_2 hcone hm1_lo hm1_hi hm2_lo hm2_hi

private theorem certB1_r3 {d1 D m1 m2 : ℤ}
    (hcone : (D = 1 ∧ 16 ≤ d1) ∨ (2 ≤ D ∧ 16 + (D - 2) ≤ d1))
    (hm1_lo : gN1 3 2 d1 D - gD1 3 d1 D ≤ gD1 3 d1 D * m1)
    (hm1_hi : gD1 3 d1 D * m1 ≤ gN1 3 2 d1 D)
    (hm2_lo : d1 * (3 * d1 + 3) - (4 * d1 + 3 + D - 1) ≤ (4 * d1 + 3 + D - 1) * m2)
    (hm2_hi : (4 * d1 + 3 + D - 1) * m2 ≤ d1 * (3 * d1 + 3)) :
    let q : ℤ := 4 * d1 + 3
    let r : ℤ := q + D
    let rp : ℤ := q + D - 1
    let s1 : ℤ := d1 - 1
    let km : ℤ := 2 * d1 + (0)
    let X1 : ℤ := 2 * s1 ^ 2 + (4 - q) * s1 + 2 * (q - 1) * d1
    let Y1 : ℤ := 2 * (rp - s1)
    let b8 : ℤ := 8 * s1 ^ 2 * (2 * q * d1 - 2 - 2 * d1 ^ 2 - 2 * D) - s1 ^ 2
    let s0 : ℤ := m2 - m1
    let s1s : ℤ := m2 * (m2 - 1) - m1 * (m1 - 1)
    let s2s : ℤ := m2 * (m2 - 1) * (2 * m2 - 1) - m1 * (m1 - 1) * (2 * m1 - 1)
    48 * s1 ^ 2 * (8 * r * km * (r + km - 2) + 7 * r ^ 2) <
      8 * rp * (48 * s1 ^ 2 * (m1 * (q * s1 - 2 * d1 ^ 2 - 2 * D) - s1 * m1 * (m1 - 1)) +
        (6 * s0 * (b8 - X1 ^ 2) + 3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * s1s - Y1 ^ 2 * s2s)) :=
  certB1_generic (r4 := 3) (aRem := 2) (kRem := 0) (d1_lo := 16) (by omega) (by omega)
    p2_chk_G_r3_1 p2_chk_G_r3_2 p2_chk_B1_r3_1 p2_chk_B1_r3_2 hcone hm1_lo hm1_hi hm2_lo hm2_hi

private theorem certB2_heq_id (q2 r rp X2 Y2 base288 qm2 qm7 t2 m2c : ℤ) :
    8 * rp * (6 * m2c * base288 - 1728 * q2 * rp * (m2c * (m2c - 1)) -
      (24 * X2 ^ 2 * m2c - 24 * X2 * Y2 * (m2c * (m2c - 1)) +
        4 * Y2 ^ 2 * (m2c * (m2c - 1) * (2 * m2c - 1)))) +
    1728 * q2 * qm7 * (rp * m2c * qm7 - 2 * r * qm2) -
    2 * 1728 * q2 * r * qm2 * t2 =
    ((-64) * rp * Y2 ^ 2) * m2c ^ 3 +
    (8 * rp * (24 * X2 * Y2 - 1728 * q2 * rp + 12 * Y2 ^ 2)) * m2c ^ 2 +
    (8 * rp * (6 * base288 - 24 * X2 ^ 2 + 1728 * q2 * rp - 24 * X2 * Y2 - 4 * Y2 ^ 2) +
      1728 * q2 * rp * qm7 ^ 2) * m2c +
    ((-2) * 1728 * q2 * r * qm2 * qm7 - 2 * 1728 * q2 * r * qm2 * t2) := by ring

private theorem certC_heq_id (q2 r rp X2 Y2 base288 qm2 t6 m2c : ℤ) :
    4 * rp * (6 * m2c * base288 - 1728 * q2 * rp * (m2c * (m2c - 1)) -
      (24 * X2 ^ 2 * m2c - 24 * X2 * Y2 * (m2c * (m2c - 1)) +
        4 * Y2 ^ 2 * (m2c * (m2c - 1) * (2 * m2c - 1)))) -
    1728 * q2 * r * qm2 * t6 =
    ((-32) * rp * Y2 ^ 2) * m2c ^ 3 +
    (4 * rp * (24 * X2 * Y2 - 1728 * q2 * rp + 12 * Y2 ^ 2)) * m2c ^ 2 +
    (4 * rp * (6 * base288 - 24 * X2 ^ 2 + 1728 * q2 * rp - 24 * X2 * Y2 - 4 * Y2 ^ 2)) * m2c +
    ((-1728) * q2 * r * qm2 * t6) := by ring

private theorem certB2 {q D m2c : ℤ}
    (hcone : (D = 1 ∧ 65 ≤ q) ∨ (2 ≤ D ∧ 57 + 4 * D ≤ q))
    (hm_lo : 2 * q ^ 2 - 11 * (q + D - 1) ≤ 11 * (q + D - 1) * m2c)
    (hm_hi : 11 * (q + D - 1) * m2c ≤ 2 * q ^ 2) :
    let r : ℤ := q + D
    let rp : ℤ := q + D - 1
    let X2 : ℤ := q * (5 * q + 19)
    let Y2 : ℤ := 6 * (3 * rp - q)
    let base288 : ℤ := 64 * q ^ 2 * (q - 2) * (2 * q + 2) - 576 * q ^ 2 * (1 + D) - 36 * q ^ 2
    2 * 1728 * q ^ 2 * r * (q - 2) * (2 * r + q - 6) <
      8 * rp * (6 * m2c * base288 - 1728 * q ^ 2 * rp * (m2c * (m2c - 1)) -
        (24 * X2 ^ 2 * m2c - 24 * X2 * Y2 * (m2c * (m2c - 1)) +
          4 * Y2 ^ 2 * (m2c * (m2c - 1) * (2 * m2c - 1)))) +
      1728 * q ^ 2 * (q - 7) * (rp * m2c * (q - 7) - 2 * r * (q - 2)) := by
  intro r rp X2 Y2 base288
  have hDp : 0 < 11 * (q + D - 1) := by rcases hcone with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  set r2 : ℤ := 2 * q ^ 2 - 11 * (q + D - 1) * m2c
  set f2 : ℤ := 11 * (q + D - 1) - r2
  have hr2 : 0 ≤ r2 := by dsimp only [r2]; omega
  have hf2 : 0 ≤ f2 := by dsimp only [f2, r2]; omega
  have hfr2 : f2 + r2 = 11 * (q + D - 1) := by dsimp only [f2]; ring
  have hX2 : 11 * (q + D - 1) * m2c = 2 * q ^ 2 - r2 := by dsimp only [r2]; ring
  have hBb : 1 ≤ bernB0 (b2C3 q D) (b2C2 q D) (b2C1 q D) (b2C0 q D) (2 * q ^ 2) (11 * (q + D - 1)) ∧
      3 ≤ bernB1 (b2C3 q D) (b2C2 q D) (b2C1 q D) (b2C0 q D) (2 * q ^ 2) (11 * (q + D - 1)) ∧
      3 ≤ bernB2 (b2C3 q D) (b2C2 q D) (b2C1 q D) (b2C0 q D) (2 * q ^ 2) (11 * (q + D - 1)) ∧
      1 ≤ bernB3 (b2C3 q D) (b2C2 q D) (b2C1 q D) (b2C0 q D) (2 * q ^ 2) (11 * (q + D - 1)) := by
    rcases hcone with ⟨hD1eq, hlo⟩ | ⟨hD2, hlo⟩
    · have h := p2B2_sound (u := 0) (v := q - 65) le_rfl (by omega) p2_chk_B2_1
      simp only [p2Eval_add, p2Eval_const, p2Eval_v] at h
      have eqq : 65 + (q - 65) = q := by ring
      rw [hD1eq]; rwa [eqq] at h
    · have h := p2B2_sound (u := D - 2) (v := q - 65 - 4 * (D - 2)) (by omega) (by omega) p2_chk_B2_2
      simp only [p2Eval_add, p2Eval_const, p2Eval_scaleC, p2Eval_u, p2Eval_v] at h
      have eqq : 65 + 4 * (D - 2) + (q - 65 - 4 * (D - 2)) = q := by ring
      have eD : 2 + (D - 2) = D := by ring
      rwa [eqq, eD] at h
  have hH := cubic_m_bernstein_pos hr2 hf2 hDp hfr2 hX2 hBb.1 hBb.2.1 hBb.2.2.1 hBb.2.2.2
  have heq : 8 * rp * (6 * m2c * base288 - 1728 * q ^ 2 * rp * (m2c * (m2c - 1)) -
        (24 * X2 ^ 2 * m2c - 24 * X2 * Y2 * (m2c * (m2c - 1)) +
          4 * Y2 ^ 2 * (m2c * (m2c - 1) * (2 * m2c - 1)))) +
      1728 * q ^ 2 * (q - 7) * (rp * m2c * (q - 7) - 2 * r * (q - 2)) -
      2 * 1728 * q ^ 2 * r * (q - 2) * (2 * r + q - 6) =
      b2C3 q D * m2c ^ 3 + b2C2 q D * m2c ^ 2 + b2C1 q D * m2c + b2C0 q D :=
    certB2_heq_id (q ^ 2) r rp X2 Y2 base288 (q - 2) (q - 7) (2 * r + q - 6) m2c
  linarith only [hH, heq]

private theorem certC {q D m2c : ℤ}
    (hcone : (D = 1 ∧ 65 ≤ q) ∨ (2 ≤ D ∧ 57 + 4 * D ≤ q))
    (hm_lo : 2 * q ^ 2 - 11 * (q + D - 1) ≤ 11 * (q + D - 1) * m2c)
    (hm_hi : 11 * (q + D - 1) * m2c ≤ 2 * q ^ 2) :
    let r : ℤ := q + D
    let rp : ℤ := q + D - 1
    let X2 : ℤ := q * (5 * q + 19)
    let Y2 : ℤ := 6 * (3 * rp - q)
    let base288 : ℤ := 192 * q ^ 2 * (q - 1) * (q - 2) - 576 * q ^ 2 - 288 * q * (4 * r ^ 2 - 4 * r + 1 - q ^ 2) - 36 * q ^ 2
    1728 * q ^ 2 * r * (q - 2) * (6 * r + q - 10) <
      4 * rp * (6 * m2c * base288 - 1728 * q ^ 2 * rp * (m2c * (m2c - 1)) -
        (24 * X2 ^ 2 * m2c - 24 * X2 * Y2 * (m2c * (m2c - 1)) +
          4 * Y2 ^ 2 * (m2c * (m2c - 1) * (2 * m2c - 1)))) := by
  intro r rp X2 Y2 base288
  have hDp : 0 < 11 * (q + D - 1) := by rcases hcone with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  set r2 : ℤ := 2 * q ^ 2 - 11 * (q + D - 1) * m2c
  set f2 : ℤ := 11 * (q + D - 1) - r2
  have hr2 : 0 ≤ r2 := by dsimp only [r2]; omega
  have hf2 : 0 ≤ f2 := by dsimp only [f2, r2]; omega
  have hfr2 : f2 + r2 = 11 * (q + D - 1) := by dsimp only [f2]; ring
  have hX2 : 11 * (q + D - 1) * m2c = 2 * q ^ 2 - r2 := by dsimp only [r2]; ring
  have hCb : 1 ≤ bernB0 (cC3 q D) (cC2 q D) (cC1 q D) (cC0 q D) (2 * q ^ 2) (11 * (q + D - 1)) ∧
      3 ≤ bernB1 (cC3 q D) (cC2 q D) (cC1 q D) (cC0 q D) (2 * q ^ 2) (11 * (q + D - 1)) ∧
      3 ≤ bernB2 (cC3 q D) (cC2 q D) (cC1 q D) (cC0 q D) (2 * q ^ 2) (11 * (q + D - 1)) ∧
      1 ≤ bernB3 (cC3 q D) (cC2 q D) (cC1 q D) (cC0 q D) (2 * q ^ 2) (11 * (q + D - 1)) := by
    rcases hcone with ⟨hD1eq, hlo⟩ | ⟨hD2, hlo⟩
    · have h := p2C_sound (u := 0) (v := q - 65) le_rfl (by omega) p2_chk_C_1
      simp only [p2Eval_add, p2Eval_const, p2Eval_v] at h
      have eqq : 65 + (q - 65) = q := by ring
      rw [hD1eq]; rwa [eqq] at h
    · have h := p2C_sound (u := D - 2) (v := q - 65 - 4 * (D - 2)) (by omega) (by omega) p2_chk_C_2
      simp only [p2Eval_add, p2Eval_const, p2Eval_scaleC, p2Eval_u, p2Eval_v] at h
      have eqq : 65 + 4 * (D - 2) + (q - 65 - 4 * (D - 2)) = q := by ring
      have eD : 2 + (D - 2) = D := by ring
      rwa [eqq, eD] at h
  have hH := cubic_m_bernstein_pos hr2 hf2 hDp hfr2 hX2 hCb.1 hCb.2.1 hCb.2.2.1 hCb.2.2.2
  have heq : 4 * rp * (6 * m2c * base288 - 1728 * q ^ 2 * rp * (m2c * (m2c - 1)) -
        (24 * X2 ^ 2 * m2c - 24 * X2 * Y2 * (m2c * (m2c - 1)) +
          4 * Y2 ^ 2 * (m2c * (m2c - 1) * (2 * m2c - 1)))) -
      1728 * q ^ 2 * r * (q - 2) * (6 * r + q - 10) =
      cC3 q D * m2c ^ 3 + cC2 q D * m2c ^ 2 + cC1 q D * m2c + cC0 q D :=
    certC_heq_id (q ^ 2) r rp X2 Y2 base288 (q - 2) (6 * r + q - 10) m2c
  linarith only [hH, heq]

private theorem aux_low_e0 {q D : ℤ}
    (hcone : (D = 1 ∧ 65 ≤ q) ∨ (2 ≤ D ∧ 57 + 4 * D ≤ q)) :
    0 ≤ 8 * (q + D - 1) * q * (q - 1) - (3 * q ^ 2 * (q + D) + 4 * (q + D - 1) * q ^ 2 + 8 * (q + D - 1) * D * (D + 1)) := by
  rcases hcone with ⟨hD1, hlo⟩ | ⟨hD2, hlo⟩
  · set v : ℤ := q - 65
    have hv : 0 ≤ v := by dsimp only [v]; omega
    have hq : q = 65 + v := by dsimp only [v]; ring
    set R : ℤ :=
      1 * v ^ 3 + 184 * v ^ 2 + 11229 * v
    have hnn : 0 ≤ R := by dsimp only [R]; positivity
    have heq : 8 * (q + D - 1) * q * (q - 1) - (3 * q ^ 2 * (q + D) + 4 * (q + D - 1) * q ^ 2 + 8 * (q + D - 1) * D * (D + 1)) = R + 227110 := by
      dsimp only [R]; rw [hq, hD1]; ring
    linarith
  · set u : ℤ := D - 2
    set v : ℤ := q - 65 - 4 * u
    have hu : 0 ≤ u := by dsimp only [u]; omega
    have hv : 0 ≤ v := by dsimp only [u, v]; omega
    have hD : D = 2 + u := by dsimp only [u]; ring
    have hq : q = 65 + 4 * u + v := by dsimp only [u, v]; ring
    set R : ℤ :=
      40 * u ^ 3 + 48 * u ^ 2 * v + 2720 * u ^ 2 + 13 * u * v ^ 2 + 1562 * u * v
      + 46293 * u + 1 * v ^ 3 + 185 * v ^ 2 + 11319 * v
    have hnn : 0 ≤ R := by dsimp only [R]; positivity
    have heq : 8 * (q + D - 1) * q * (q - 1) - (3 * q ^ 2 * (q + D) + 4 * (q + D - 1) * q ^ 2 + 8 * (q + D - 1) * D * (D + 1)) = R + 228687 := by
      dsimp only [R]; rw [hq, hD]; ring
    linarith

private theorem aux_low_e0s {q D : ℤ}
    (hcone : (D = 1 ∧ 65 ≤ q) ∨ (2 ≤ D ∧ 57 + 4 * D ≤ q)) :
    0 ≤ 8 * (q + D - 1) * q * (q - 1) - (3 * q ^ 2 * (q + D) + 8 * (q + D - 1) * q + 16 * (q + D - 1) * (q + D) + 16 * (q + D - 1) * D) := by
  rcases hcone with ⟨hD1, hlo⟩ | ⟨hD2, hlo⟩
  · set v : ℤ := q - 65
    have hv : 0 ≤ v := by dsimp only [v]; omega
    have hq : q = 65 + v := by dsimp only [v]; ring
    set R : ℤ :=
      5 * v ^ 3 + 940 * v ^ 2 + 58793 * v
    have hnn : 0 ≤ R := by dsimp only [R]; positivity
    have heq : 8 * (q + D - 1) * q * (q - 1) - (3 * q ^ 2 * (q + D) + 8 * (q + D - 1) * q + 16 * (q + D - 1) * (q + D) + 16 * (q + D - 1) * D) = R + 1223170 := by
      dsimp only [R]; rw [hq, hD1]; ring
    linarith
  · set u : ℤ := D - 2
    set v : ℤ := q - 65 - 4 * u
    have hu : 0 ≤ u := by dsimp only [u]; omega
    have hv : 0 ≤ v := by dsimp only [u, v]; omega
    have hD : D = 2 + u := by dsimp only [u]; ring
    have hq : q = 65 + 4 * u + v := by dsimp only [u, v]; ring
    set R : ℤ :=
      400 * u ^ 3 + 280 * u ^ 2 * v + 17432 * u ^ 2 + 65 * u * v ^ 2 + 8146 * u * v
      + 254385 * u + 5 * v ^ 3 + 945 * v ^ 2 + 59379 * v
    have hnn : 0 ≤ R := by dsimp only [R]; positivity
    have heq : 8 * (q + D - 1) * q * (q - 1) - (3 * q ^ 2 * (q + D) + 8 * (q + D - 1) * q + 16 * (q + D - 1) * (q + D) + 16 * (q + D - 1) * D) = R + 1240071 := by
      dsimp only [R]; rw [hq, hD]; ring
    linarith

private theorem aux_low_C {q D : ℤ}
    (hcone : (D = 1 ∧ 65 ≤ q) ∨ (2 ≤ D ∧ 57 + 4 * D ≤ q)) :
    0 ≤ 8 * (q + D - 1) * q ^ 2 * (q - 1) - (3 * q ^ 3 * (q + D) + 8 * (q + D - 1) * q ^ 2 + 16 * (q + D - 1) * q * (q + D) + 8 * (q + D - 1) * (4 * (q + D) ^ 2 - q ^ 2)) := by
  rcases hcone with ⟨hD1, hlo⟩ | ⟨hD2, hlo⟩
  · set v : ℤ := q - 65
    have hv : 0 ≤ v := by dsimp only [v]; omega
    have hq : q = 65 + v := by dsimp only [v]; ring
    set R : ℤ :=
      5 * v ^ 4 + 1241 * v ^ 3 + 115165 * v ^ 2 + 4734243 * v
    have hnn : 0 ≤ R := by dsimp only [R]; positivity
    have heq : 8 * (q + D - 1) * q ^ 2 * (q - 1) - (3 * q ^ 3 * (q + D) + 8 * (q + D - 1) * q ^ 2 + 16 * (q + D - 1) * q * (q + D) + 8 * (q + D - 1) * (4 * (q + D) ^ 2 - q ^ 2)) = R + 72710170 := by
      dsimp only [R]; rw [hq, hD1]; ring
    linarith
  · set u : ℤ := D - 2
    set v : ℤ := q - 65 - 4 * u
    have hu : 0 ≤ u := by dsimp only [u]; omega
    have hv : 0 ≤ v := by dsimp only [u, v]; omega
    have hD : D = 2 + u := by dsimp only [u]; ring
    have hq : q = 65 + 4 * u + v := by dsimp only [u, v]; ring
    set R : ℤ :=
      1600 * u ^ 4 + 1520 * u ^ 3 * v + 92688 * u ^ 3 + 540 * u ^ 2 * v ^ 2 + 66408 * u ^ 2 * v
      + 2029932 * u ^ 2 + 85 * u * v ^ 3 + 15791 * u * v ^ 2 + 973359 * u * v + 19893077 * u
      + 5 * v ^ 4 + 1246 * v ^ 3 + 116004 * v ^ 2 + 4779682 * v
    have hnn : 0 ≤ R := by dsimp only [R]; positivity
    have heq : 8 * (q + D - 1) * q ^ 2 * (q - 1) - (3 * q ^ 3 * (q + D) + 8 * (q + D - 1) * q ^ 2 + 16 * (q + D - 1) * q * (q + D) + 8 * (q + D - 1) * (4 * (q + D) ^ 2 - q ^ 2)) = R + 73491927 := by
      dsimp only [R]; rw [hq, hD]; ring
    linarith

private theorem aux_fk_B {q D : ℤ}
    (hcone : (D = 1 ∧ 65 ≤ q) ∨ (2 ≤ D ∧ 57 + 4 * D ≤ q)) :
    0 ≤ (q ^ 2 - 8 * q - 9 - 8 * D * (D + 1)) - 16 * (q + D - 1) := by
  rcases hcone with ⟨hD1, hlo⟩ | ⟨hD2, hlo⟩
  · set v : ℤ := q - 65
    have hv : 0 ≤ v := by dsimp only [v]; omega
    have hq : q = 65 + v := by dsimp only [v]; ring
    set R : ℤ :=
      1 * v ^ 2 + 106 * v
    have hnn : 0 ≤ R := by dsimp only [R]; positivity
    have heq : (q ^ 2 - 8 * q - 9 - 8 * D * (D + 1)) - 16 * (q + D - 1) = R + 2640 := by
      dsimp only [R]; rw [hq, hD1]; ring
    linarith
  · set u : ℤ := D - 2
    set v : ℤ := q - 65 - 4 * u
    have hu : 0 ≤ u := by dsimp only [u]; omega
    have hv : 0 ≤ v := by dsimp only [u, v]; omega
    have hD : D = 2 + u := by dsimp only [u]; ring
    have hq : q = 65 + 4 * u + v := by dsimp only [u, v]; ring
    set R : ℤ :=
      8 * u ^ 2 + 8 * u * v + 368 * u + 1 * v ^ 2 + 106 * v
    have hnn : 0 ≤ R := by dsimp only [R]; positivity
    have heq : (q ^ 2 - 8 * q - 9 - 8 * D * (D + 1)) - 16 * (q + D - 1) = R + 2592 := by
      dsimp only [R]; rw [hq, hD]; ring
    linarith

private theorem aux_fk_B2 {q D : ℤ}
    (hcone : (D = 1 ∧ 65 ≤ q) ∨ (2 ≤ D ∧ 57 + 4 * D ≤ q)) :
    0 ≤ (64 * q ^ 2 * (q - 2) * (2 * q + 2) - 576 * q ^ 2 * (1 + D) - 36 * q ^ 2) - 4 * (q * (5 * q + 19)) ^ 2 - 576 * q ^ 2 * (q + D - 1) := by
  rcases hcone with ⟨hD1, hlo⟩ | ⟨hD2, hlo⟩
  · set v : ℤ := q - 65
    have hv : 0 ≤ v := by dsimp only [v]; omega
    have hq : q = 65 + v := by dsimp only [v]; ring
    set R : ℤ :=
      28 * v ^ 4 + 5816 * v ^ 3 + 421432 * v ^ 2 + 11826360 * v
    have hnn : 0 ≤ R := by dsimp only [R]; positivity
    have heq : (64 * q ^ 2 * (q - 2) * (2 * q + 2) - 576 * q ^ 2 * (1 + D) - 36 * q ^ 2) - 4 * (q * (5 * q + 19)) ^ 2 - 576 * q ^ 2 * (q + D - 1) = R + 85564700 := by
      dsimp only [R]; rw [hq, hD1]; ring
    linarith
  · set u : ℤ := D - 2
    set v : ℤ := q - 65 - 4 * u
    have hu : 0 ≤ u := by dsimp only [u]; omega
    have hv : 0 ≤ v := by dsimp only [u, v]; omega
    have hD : D = 2 + u := by dsimp only [u]; ring
    have hq : q = 65 + 4 * u + v := by dsimp only [u, v]; ring
    set R : ℤ :=
      7168 * u ^ 4 + 7168 * u ^ 3 * v + 353792 * u ^ 3 + 2688 * u ^ 2 * v ^ 2 + 269952 * u ^ 2 * v
      + 6125440 * u ^ 2 + 448 * u * v ^ 3 + 68640 * u * v ^ 2 + 3212480 * u * v + 41839200 * u
      + 28 * v ^ 4 + 5816 * v ^ 3 + 420280 * v ^ 2 + 11676600 * v
    have hnn : 0 ≤ R := by dsimp only [R]; positivity
    have heq : (64 * q ^ 2 * (q - 2) * (2 * q + 2) - 576 * q ^ 2 * (1 + D) - 36 * q ^ 2) - 4 * (q * (5 * q + 19)) ^ 2 - 576 * q ^ 2 * (q + D - 1) = R + 80697500 := by
      dsimp only [R]; rw [hq, hD]; ring
    linarith

private theorem aux_fk_C {q D : ℤ}
    (hcone : (D = 1 ∧ 65 ≤ q) ∨ (2 ≤ D ∧ 57 + 4 * D ≤ q)) :
    0 ≤ (192 * q ^ 2 * (q - 1) * (q - 2) - 576 * q ^ 2 - 288 * q * (4 * (q + D) ^ 2 - 4 * (q + D) + 1 - q ^ 2) - 36 * q ^ 2) - 4 * (q * (5 * q + 19)) ^ 2 - 576 * q ^ 2 * (q + D - 1) := by
  rcases hcone with ⟨hD1, hlo⟩ | ⟨hD2, hlo⟩
  · set v : ℤ := q - 65
    have hv : 0 ≤ v := by dsimp only [v]; omega
    have hq : q = 65 + v := by dsimp only [v]; ring
    set R : ℤ :=
      92 * v ^ 4 + 21144 * v ^ 3 + 1788056 * v ^ 2 + 65508792 * v
    have hnn : 0 ≤ R := by dsimp only [R]; positivity
    have heq : (192 * q ^ 2 * (q - 1) * (q - 2) - 576 * q ^ 2 - 288 * q * (4 * (q + D) ^ 2 - 4 * (q + D) + 1 - q ^ 2) - 36 * q ^ 2) - 4 * (q * (5 * q + 19)) ^ 2 - 576 * q ^ 2 * (q + D - 1) = R + 867948380 := by
      dsimp only [R]; rw [hq, hD1]; ring
    linarith
  · set u : ℤ := D - 2
    set v : ℤ := q - 65 - 4 * u
    have hu : 0 ≤ u := by dsimp only [u]; omega
    have hv : 0 ≤ v := by dsimp only [u, v]; omega
    have hD : D = 2 + u := by dsimp only [u]; ring
    have hq : q = 65 + 4 * u + v := by dsimp only [u, v]; ring
    set R : ℤ :=
      23552 * u ^ 4 + 23552 * u ^ 3 * v + 1302528 * u ^ 3 + 8832 * u ^ 2 * v ^ 2 + 990720 * u ^ 2 * v
      + 26976512 * u ^ 2 + 1472 * u * v ^ 3 + 250848 * u * v ^ 2 + 13903552 * u * v + 248135712 * u
      + 92 * v ^ 4 + 21144 * v ^ 3 + 1785176 * v ^ 2 + 65132088 * v
    have hnn : 0 ≤ R := by dsimp only [R]; positivity
    have heq : (192 * q ^ 2 * (q - 1) * (q - 2) - 576 * q ^ 2 - 288 * q * (4 * (q + D) ^ 2 - 4 * (q + D) + 1 - q ^ 2) - 36 * q ^ 2) - 4 * (q * (5 * q + 19)) ^ 2 - 576 * q ^ 2 * (q + D - 1) = R + 855630620 := by
      dsimp only [R]; rw [hq, hD]; ring
    linarith

private theorem aux_smallN_reduce {q D : ℤ}
    (hcone : (D = 1 ∧ 65 ≤ q) ∨ (2 ≤ D ∧ 57 + 4 * D ≤ q)) :
    0 ≤ q ^ 2 * ((q - 3) * (q - 7) + 8 * D * (D + 1) - 16 * (q + D) + 16) - 14 * (q + D) * (q - 2) * (q - 8) := by
  rcases hcone with ⟨hD1, hlo⟩ | ⟨hD2, hlo⟩
  · set v : ℤ := q - 65
    have hv : 0 ≤ v := by dsimp only [v]; omega
    have hq : q = 65 + v := by dsimp only [v]; ring
    set R : ℤ :=
      1 * v ^ 4 + 220 * v ^ 3 + 17713 * v ^ 2 + 612606 * v
    have hnn : 0 ≤ R := by dsimp only [R]; positivity
    have heq : q ^ 2 * ((q - 3) * (q - 7) + 8 * D * (D + 1) - 16 * (q + D) + 16) - 14 * (q + D) * (q - 2) * (q - 8) = R + 7548616 := by
      dsimp only [R]; rw [hq, hD1]; ring
    linarith
  · set u : ℤ := D - 2
    set v : ℤ := q - 65 - 4 * u
    have hu : 0 ≤ u := by dsimp only [u]; omega
    have hv : 0 ≤ v := by dsimp only [u, v]; omega
    have hD : D = 2 + u := by dsimp only [u]; ring
    have hq : q = 65 + 4 * u + v := by dsimp only [u, v]; ring
    set R : ℤ :=
      384 * u ^ 4 + 320 * u ^ 3 * v + 18400 * u ^ 3 + 104 * u ^ 2 * v ^ 2 + 11680 * u ^ 2 * v
      + 323000 * u ^ 2 + 16 * u * v ^ 3 + 2650 * u * v ^ 2 + 143160 * u * v + 2503150 * u
      + 1 * v ^ 4 + 220 * v ^ 3 + 17715 * v ^ 2 + 613006 * v
    have hnn : 0 ≤ R := by dsimp only [R]; positivity
    have heq : q ^ 2 * ((q - 3) * (q - 7) + 8 * D * (D + 1) - 16 * (q + D) + 16) - 14 * (q + D) * (q - 2) * (q - 8) = R + 7565942 := by
      dsimp only [R]; rw [hq, hD]; ring
    linarith

/-! ### 5. Uniform Parameterized `RootStratifiedDelta` & Headline `chdegAt_subdiag2_ge_65` -/

private theorem two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have : (k + k) * (k + k + 1) = 2 * (k * (k + k + 1)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  · have : (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Reusable master `SuperRelV` + Abel + reindexing bound on `range m` (`m + 1 ≤ k`) for
`RootStratifiedDelta`. Because `m + 1 ≤ k`, every index `j ∈ Icc (k + 1 - m) k` has `2 ≤ j`,
so its step weight `P_root j - P_root (j - 1)` is at least `rp = q + Δ - 1` with ZERO `shift` loss! -/
private theorem rootStratDelta_master_sum {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q Δ k m shift dTop e x : ℕ}
    (hq8 : 8 ≤ q) (hΔq : Δ ≤ q)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + Δ)
    (hk2 : 2 ≤ k) (h2k : 2 * k ≤ q - 2) (hmk : m + 1 ≤ k) (hshift : shift ≤ Δ) (hdTop : dTop ≤ 1)
    (he : e < q + Δ)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → pLinC (q + Δ) 1 s ≤ (puncture D V v s).card)
    (hIH : ∀ s, 1 ≤ s → s ≤ k →
      (q + Δ) * s - shift - layerFanDeltaCount D V q Δ L s ≤ ((Icc 1 s).biUnion L).card)
    (noMinFan : ¬ HasMinFanDelta D V q Δ (L (k + 1)) (L (k + 2)))
    (hUcard : ((Icc 1 k).biUnion L).card = ((q + Δ) * k - shift - layerFanDeltaCount D V q Δ L k) + x)
    (hNcard : (L (k + 1)).card + x = (q + Δ - dTop) + e)
    (hNpos : 1 ≤ (L (k + 1)).card) (hnq : (L (k + 1)).card ≤ q * q)
    (hsafe_or : ((L (k + 1)).card - 1) / q ≤ e ∨ (e = 0 ∧ (L (k + 1)).card ≤ q + Δ))
    (hshort : (L (k + 2)).card + e < q + Δ)
    (hfk_ge : 2 * ((q + Δ - 1 : ℕ) : ℤ) ≤
      (gSuperDelta q Δ k (q / 2) (L (k + 1)).card e (pLinC (q + Δ) 1) [q / 4, q / 3] k : ℤ) -
        2 * ((pLinC (q + Δ) 1 1 : ℤ) - ((L (k + 1)).card : ℤ))) :
    let r := q + Δ
    let rp : ℤ := ((r - 1 : ℕ) : ℤ)
    let f : ℕ → ℤ := fun j =>
      (gSuperDelta q Δ k (q / 2) (L (k + 1)).card e (pLinC r 1) [q / 4, q / 3] j : ℤ) -
        2 * ((pLinC r 1 (k - j + 1) : ℤ) - ((L (k + 1)).card : ℤ))
    rp * (∑ t ∈ range m, f (k - t)) ≤
      (r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2 + 2 * (e : ℤ)) := by
  intro r rp f
  set b := q / 2
  set d1 := q / 4
  set d2 := q / 3
  set N := L (k + 1)
  set fc := layerFanDeltaCount D V q Δ L
  let P_root : ℕ → ℕ := fun j => if j = 0 then 0 else r * j - shift - fc j
  have hrel_nat := closed_layer_super_relV_sum_noMinFanDelta (L := L) (q := q) (Δ := Δ) (k := k)
    (b := b) (loss := e) (P := pLinC r 1) (ds := [d1, d2])
    free (by omega) hΔq (by omega) (by omega) (by omega) sub disj stepL
    (fun v hv => (reg v hv).ge) noMinFan (pLinC_mono r 1) low hshort hNpos hnq hsafe_or
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> dsimp only [d1, d2] <;> omega)
  have hPk_eq : P_root k = r * k - shift - fc k := by dsimp only [P_root]; rw [ite_eq_right (by omega)]
  have hfc_pred : ∀ j, fc j ≤ j - 1 := fun j => layerFanDeltaCount_le_pred D V q Δ L j
  have hUpos : 1 ≤ ((Icc 1 k).biUnion L).card := by
    have hIHk := hIH k (by omega) le_rfl
    have : fc k ≤ k - 1 := hfc_pred k
    have : r * k = q * k + Δ * k := by dsimp only [r]; ring
    have : Δ ≤ Δ * k := Nat.le_mul_of_pos_right Δ (by omega)
    have : k ≤ q * k := Nat.le_mul_of_pos_left k (by omega)
    dsimp only [r, fc] at *
    omega
  have hrel : ∑ j ∈ Icc 1 k, ((L j).card : ℤ) *
        (gSuperDelta q Δ k b N.card e (pLinC r 1) [d1, d2] j : ℤ) ≤
      (((Icc 1 k).biUnion L).card : ℤ) * ((((Icc 1 k).biUnion L).card : ℤ) - 1) := by
    have hZ : ((∑ j ∈ Icc 1 k, (L j).card *
        gSuperDelta q Δ k b N.card e (pLinC r 1) [d1, d2] j : ℕ) : ℤ) ≤
        ((((Icc 1 k).biUnion L).card * (((Icc 1 k).biUnion L).card - 1) : ℕ) : ℤ) := by
      exact_mod_cast hrel_nat
    push_cast [Nat.cast_sub hUpos] at hZ
    exact hZ
  have habel := abel_antitone_lower (L := L) (P := P_root)
    (g := fun j => (gSuperDelta q Δ k b N.card e (pLinC r 1) [d1, d2] j : ℤ))
    (k := k) (x := x) (by omega) (by simp [P_root])
    (fun a ha b' hb' hne => disj a b' (mem_Icc.mp ha).1 (by have := (mem_Icc.mp ha).2; omega)
      (mem_Icc.mp hb').1 (by have := (mem_Icc.mp hb').2; omega) hne)
    (fun j hj1 hjk => by dsimp only [P_root]; rw [ite_eq_right (by omega)]; exact hIH j hj1 hjk)
    (by rw [hPk_eq]; exact hUcard)
    (fun j _ _ => by exact_mod_cast gSuperDelta_antitone_j (pLinC_mono r 1) (by omega) (Nat.le_succ j))
  have hrhs := rootStratDelta_abel_rhs (q := q) (Δ := Δ) (k := k) (shift := shift) (dTop := dTop)
    (nCard := N.card) (e := e) (x := x) (fc := fc) (by omega) (by omega) hshift hdTop
    (fun j _ => layerFanDeltaCount_mono D V q Δ L (Nat.le_succ j)) hfc_pred hNcard
  dsimp only at hrhs
  have hUZ : (((Icc 1 k).biUnion L).card : ℤ) = (P_root k : ℤ) + (x : ℤ) := by
    rw [hPk_eq]; exact_mod_cast hUcard
  rw [hUZ] at hrel
  have hsplit : (∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) *
        (gSuperDelta q Δ k b N.card e (pLinC r 1) [d1, d2] j : ℤ)) +
      (x : ℤ) * (gSuperDelta q Δ k b N.card e (pLinC r 1) [d1, d2] k : ℤ) =
      ((∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * f j) + (x : ℤ) * f k) +
      ((∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) *
        (2 * ((pLinC r 1 (k - j + 1) : ℤ) - (N.card : ℤ)))) +
        (x : ℤ) * (2 * ((pLinC r 1 1 : ℤ) - (N.card : ℤ)))) := by
    have h1 : ∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) *
        (gSuperDelta q Δ k b N.card e (pLinC r 1) [d1, d2] j : ℤ) =
        (∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * f j) +
        ∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) *
          (2 * ((pLinC r 1 (k - j + 1) : ℤ) - (N.card : ℤ))) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => by dsimp only [f]; ring
    have h2 : (gSuperDelta q Δ k b N.card e (pLinC r 1) [d1, d2] k : ℤ) =
        f k + 2 * ((pLinC r 1 1 : ℤ) - (N.card : ℤ)) := by
      dsimp only [f]; rw [Nat.sub_self, Nat.zero_add]; ring
    rw [h1, h2]; ring
  have hx_absorb : (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - (r : ℤ)) * (x : ℤ) ≤ (x : ℤ) * f k := by
    have hfk_eq : f k = (gSuperDelta q Δ k b N.card e (pLinC r 1) [d1, d2] k : ℤ) -
        2 * ((pLinC r 1 1 : ℤ) - (N.card : ℤ)) := by
      dsimp only [f]; rw [Nat.sub_self, Nat.zero_add]
    have hlin : ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - (r : ℤ)) ≤ 2 * rp := by
      have hNxZ : (N.card : ℤ) + (x : ℤ) + (dTop : ℤ) = (r : ℤ) + (e : ℤ) := by
        have : N.card + x + dTop = r + e := by dsimp only [r]; omega
        exact_mod_cast this
      dsimp only [rp, r] at *; omega
    have hmul := mul_le_mul_of_nonneg_left (hlin.trans (hfk_eq ▸ hfk_ge)) (Nat.cast_nonneg x)
    have hid : (x : ℤ) * (((x : ℤ) - 1) + 2 * ((N.card : ℤ) - (r : ℤ))) =
        (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - (r : ℤ)) * (x : ℤ) := by ring
    linarith
  have hsum_all : ∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * f j ≤
      (r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2 + 2 * (e : ℤ)) := by
    linarith only [hrel, habel, hsplit, hrhs, hx_absorb]
  have hf_nn : ∀ j ∈ Icc 1 k, 0 ≤ f j := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hell_ge : ∀ R, k - j + 1 ≤ R →
        ((pLinC r 1 (k - j + 1) : ℤ) - (N.card : ℤ)) ≤ (ellTrue r k R N.card e (pLinC r 1) j : ℤ) := by
      intro R hR
      unfold ellTrue; dsimp only
      have hnot : ¬ R ≤ k - j := by omega
      rw [ite_eq_right hnot, ite_eq_left hR]
      have h1 : pLinC r 1 (k - j + 1) - N.card ≤
          if k - j + 2 ≤ R then
            max (max (pLinC r 1 (k - j)) (pLinC r 1 (k - j + 1) - N.card))
              (pLinC r 1 (k - j + 2) + e + 1 - r - N.card)
          else max (pLinC r 1 (k - j)) (pLinC r 1 (k - j + 1) - N.card) := by
        split_ifs
        · exact le_trans (le_max_right _ _) (le_max_left _ _)
        · exact le_max_right _ _
      have h1Z : ((pLinC r 1 (k - j + 1) - N.card : ℕ) : ℤ) ≤
          ((if k - j + 2 ≤ R then
            max (max (pLinC r 1 (k - j)) (pLinC r 1 (k - j + 1) - N.card))
              (pLinC r 1 (k - j + 2) + e + 1 - r - N.card)
          else max (pLinC r 1 (k - j)) (pLinC r 1 (k - j + 1) - N.card) : ℕ) : ℤ) :=
        Nat.cast_le.mpr h1
      have hsub : (pLinC r 1 (k - j + 1) : ℤ) - (N.card : ℤ) ≤ ((pLinC r 1 (k - j + 1) - N.card : ℕ) : ℤ) := by
        by_cases hle : N.card ≤ pLinC r 1 (k - j + 1)
        · rw [Nat.cast_sub hle]
        · omega
      exact hsub.trans h1Z
    have hqb := hell_ge (q - b) (by dsimp only [b]; omega)
    have hb  := hell_ge b (by dsimp only [b]; omega)
    dsimp only [f]; unfold gSuperDelta
    have hm1 : (ellTrue r k (q - b) N.card e (pLinC r 1) j : ℤ) ≤
        (max (ellTrue r k (q - b) N.card e (pLinC r 1) j)
             (deltaMaxDeltaR q Δ k (q - b) N.card e (pLinC r 1) [d1, d2] j) : ℤ) := by
      exact_mod_cast le_max_left _ _
    have hm2 : (ellTrue r k b N.card e (pLinC r 1) j : ℤ) ≤
        (max (ellTrue r k b N.card e (pLinC r 1) j)
             (deltaMaxDeltaR q Δ k b N.card e (pLinC r 1) [d1, d2] j) : ℤ) := by
      exact_mod_cast le_max_left _ _
    push_cast; linarith
  have hP_diff_nn : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ (P_root j : ℤ) - (P_root (j - 1) : ℤ) := by
    intro j hj1 _
    have hfcj : fc j ≤ j - 1 := hfc_pred j
    cases j with
    | zero => omega
    | succ j' =>
      cases j' with
      | zero =>
        simp only [P_root, Nat.zero_add, Nat.sub_self, Nat.one_ne_zero, ↓reduceIte, Nat.cast_zero, sub_zero]
        exact Nat.cast_nonneg _
      | succ j'' =>
        have hstep : fc (j'' + 2) ≤ fc (j'' + 1) + 1 := layerFanDeltaCount_succ_le D V q Δ L (j'' + 1)
        have hfc1 : fc (j'' + 1) ≤ j'' := hfc_pred (j'' + 1)
        have hsub1 : shift + fc (j'' + 1) ≤ r * (j'' + 1) := by
          have : r * (j'' + 1) = q * (j'' + 1) + Δ * (j'' + 1) := by dsimp only [r]; ring
          have : Δ ≤ Δ * (j'' + 1) := Nat.le_mul_of_pos_right Δ (by omega)
          have : j'' + 1 ≤ q * (j'' + 1) := Nat.le_mul_of_pos_left (j'' + 1) (by omega)
          omega
        have hmul_s : r * (j'' + 2) = r * (j'' + 1) + r := by ring
        dsimp only [P_root]
        have hsub_eq : j'' + 1 + 1 - 1 = j'' + 1 := rfl
        have hadd_eq : j'' + 1 + 1 = j'' + 2 := rfl
        rw [hsub_eq, hadd_eq]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hnat : r * (j'' + 1) - shift - fc (j'' + 1) ≤ r * (j'' + 2) - shift - fc (j'' + 2) := by
          dsimp only [r] at hmul_s hsub1 ⊢; omega
        omega
  have hP_diff_ge_rp : ∀ j, 2 ≤ j → j ≤ k → rp ≤ (P_root j : ℤ) - (P_root (j - 1) : ℤ) := by
    intro j hj2 _
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    have hstep : fc (j' + 2) ≤ fc (j' + 1) + 1 := layerFanDeltaCount_succ_le D V q Δ L (j' + 1)
    have hfc1 : fc (j' + 1) ≤ j' := hfc_pred (j' + 1)
    have hsub1 : shift + fc (j' + 1) ≤ r * (j' + 1) := by
      have : r * (j' + 1) = q * (j' + 1) + Δ * (j' + 1) := by dsimp only [r]; ring
      have : Δ ≤ Δ * (j' + 1) := Nat.le_mul_of_pos_right Δ (by omega)
      have : j' + 1 ≤ q * (j' + 1) := Nat.le_mul_of_pos_left (j' + 1) (by omega)
      omega
    have hmul_s : r * (j' + 2) = r * (j' + 1) + r := by ring
    dsimp only [P_root, rp]
    have hsub_eq : j' + 2 - 1 = j' + 1 := rfl
    rw [hsub_eq]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hnat : (r * (j' + 1) - shift - fc (j' + 1)) + (r - 1) ≤ r * (j' + 2) - shift - fc (j' + 2) := by
      dsimp only [r] at hmul_s hsub1 ⊢; omega
    omega
  have hsub_sum : rp * (∑ t ∈ range m, f (k - t)) ≤
      ∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * f j := by
    have hreindex : ∑ t ∈ range m, rp * f (k - t) = ∑ j ∈ Icc (k + 1 - m) k, rp * f j := by
      refine sum_nbij (fun t => k - t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [mem_range] at ht; simp only [mem_Icc]; omega
      · intro t1 ht1 t2 ht2 heq
        simp only [Finset.mem_coe, mem_range] at ht1 ht2
        dsimp only at heq; omega
      · intro j hj
        simp only [Finset.mem_coe, mem_Icc] at hj
        exact ⟨k - j, mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro _ _; rfl
    rw [mul_sum, hreindex]
    have hsub_set : Icc (k + 1 - m) k ⊆ Icc 1 k := fun j hj => by
      simp only [mem_Icc] at hj ⊢; omega
    calc ∑ j ∈ Icc (k + 1 - m) k, rp * f j
        ≤ ∑ j ∈ Icc (k + 1 - m) k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * f j := by
          refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
            (hP_diff_ge_rp j (by have := (mem_Icc.mp hj).1; omega) (mem_Icc.mp hj).2)
            (hf_nn j (hsub_set hj))
      _ ≤ ∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * f j := by
          refine sum_le_sum_of_subset_of_nonneg hsub_set fun j hj _ =>
            mul_nonneg (hP_diff_nn j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2) (hf_nn j hj)
  exact hsub_sum.trans hsum_all

private theorem rootStratDelta_low_k_budget {q Δ k e x dTop uCard nCard : ℕ}
    (hΔ1 : 1 ≤ Δ) (hq65 : 65 ≤ q) (hlin : 57 + 4 * Δ ≤ q)
    (hconeZ : ((Δ : ℤ) = 1 ∧ 65 ≤ (q : ℤ)) ∨ (2 ≤ (Δ : ℤ) ∧ 57 + 4 * (Δ : ℤ) ≤ (q : ℤ)))
    (hdTop_le : dTop ≤ 1) (he : e < q + Δ) (hNpos : 1 ≤ nCard)
    (hNcard : nCard + x = (q + Δ - dTop) + e)
    (hU_le_nat : uCard ≤ (q + Δ) * k + x)
    (h16rpk : 16 * (q + Δ - 1) * k ≤ 3 * q * q) :
    uCard + billDelta q Δ e nCard (q / 2) ≤ q * (q / 2) := by
  set r := q + Δ
  set rp := q + Δ - 1
  set b := q / 2
  have hU_le : (uCard : ℤ) ≤ (r : ℤ) * (k : ℤ) + (x : ℤ) := by exact_mod_cast hU_le_nat
  have h16Z : 16 * (rp : ℤ) * (k : ℤ) ≤ 3 * (q : ℤ) ^ 2 := by
    have hZ : ((16 * rp * k : ℕ) : ℤ) ≤ ((3 * q * q : ℕ) : ℤ) := by exact_mod_cast h16rpk
    push_cast at hZ; linarith
  have hrpZ : (rp : ℤ) = (q : ℤ) + (Δ : ℤ) - 1 := by dsimp only [rp]; omega
  have hrZ : (r : ℤ) = (q : ℤ) + (Δ : ℤ) := by dsimp only [r]; omega
  have hb_lo : (q : ℤ) - 1 ≤ 2 * (b : ℤ) := by dsimp only [b]; omega
  have hb_hi : 2 * (b : ℤ) ≤ (q : ℤ) := by dsimp only [b]; omega
  have h16rk : 16 * (rp : ℤ) * ((r : ℤ) * (k : ℤ)) ≤ 3 * (q : ℤ) ^ 2 * (r : ℤ) := by
    have h := mul_le_mul_of_nonneg_right h16Z (Nat.cast_nonneg r)
    have hid : 16 * (rp : ℤ) * (k : ℤ) * (r : ℤ) = 16 * (rp : ℤ) * ((r : ℤ) * (k : ℤ)) := by ring
    linarith
  suffices hgoalZ : (uCard : ℤ) + (billDelta q Δ e nCard b : ℤ) ≤ (q : ℤ) * (b : ℤ) from by
    exact_mod_cast hgoalZ
  by_cases hC_low : b ≤ e + 1 ∨ nCard + b ≤ r
  · by_cases hsm0 : e = 0 ∧ nCard + b ≤ r
    · have hsm := billDelta_smallN_le (q := q) (Δ := Δ) (d := b) (e := 0) (nCard := nCard)
        (x := x) (dTop := dTop) (by dsimp only [b]; omega) (by dsimp only [b]; omega)
        hdTop_le (by rw [hsm0.1, Nat.add_zero] at hNcard; exact hNcard) hNpos hsm0.2
      rw [hsm0.1]
      have haux := aux_low_e0s hconeZ
      have h1 : 16 * (rp : ℤ) * ((uCard : ℤ) + (billDelta q Δ 0 nCard b : ℤ)) ≤
          3 * (q : ℤ) ^ 2 * (r : ℤ) + 8 * (rp : ℤ) * (q : ℤ) + 16 * (rp : ℤ) * (r : ℤ) := by
        have hbx : (billDelta q Δ 0 nCard b : ℤ) + (x : ℤ) ≤ (b : ℤ) + (r : ℤ) := by
          rw [show ((q + Δ : ℕ) : ℤ) = (r : ℤ) from rfl] at hsm
          simp only [Nat.cast_zero, sub_zero] at hsm; linarith
        have hm1 := mul_le_mul_of_nonneg_left (show (uCard : ℤ) + (billDelta q Δ 0 nCard b : ℤ) ≤
          (r : ℤ) * (k : ℤ) + (b : ℤ) + (r : ℤ) by linarith) (show (0 : ℤ) ≤ 16 * (rp : ℤ) by omega)
        have hm2 := mul_le_mul_of_nonneg_left hb_hi (show (0 : ℤ) ≤ 8 * (rp : ℤ) by omega)
        have hid : 16 * (rp : ℤ) * ((r : ℤ) * (k : ℤ) + (b : ℤ) + (r : ℤ)) =
            16 * (rp : ℤ) * ((r : ℤ) * (k : ℤ)) + 8 * (rp : ℤ) * (2 * (b : ℤ)) + 16 * (rp : ℤ) * (r : ℤ) := by ring
        linarith
      have h2 : 8 * (rp : ℤ) * (q : ℤ) * ((q : ℤ) - 1) ≤ 16 * (rp : ℤ) * ((q : ℤ) * (b : ℤ)) := by
        have h := mul_le_mul_of_nonneg_left hb_lo (show (0 : ℤ) ≤ 8 * (rp : ℤ) * (q : ℤ) by positivity)
        have hid : 8 * (rp : ℤ) * (q : ℤ) * (2 * (b : ℤ)) = 16 * (rp : ℤ) * ((q : ℤ) * (b : ℤ)) := by ring
        linarith
      have hDnn : (0 : ℤ) ≤ 16 * (rp : ℤ) * (Δ : ℤ) := by positivity
      rw [hrZ, hrpZ] at h1; rw [hrpZ] at h2 hDnn
      have hmul : 16 * (rp : ℤ) * ((uCard : ℤ) + (billDelta q Δ 0 nCard b : ℤ)) ≤
          16 * (rp : ℤ) * ((q : ℤ) * (b : ℤ)) := by rw [hrpZ]; linarith
      exact le_of_mul_le_mul_left hmul (show (0 : ℤ) < 16 * (rp : ℤ) by omega)
    · have hC := billDelta_C_le (q := q) (Δ := Δ) (d := b) (e := e) (nCard := nCard)
        (x := x) (dTop := dTop) (by omega) hΔ1 (by dsimp only [b]; omega)
        (by dsimp only [b]; omega) hdTop_le he hC_low hNcard hNpos
      dsimp only at hC
      have haux := aux_low_C hconeZ
      have hbx2q : 2 * (q : ℤ) * ((billDelta q Δ e nCard b : ℤ) + (x : ℤ)) ≤
          2 * (q : ℤ) * (b : ℤ) + 2 * (q : ℤ) * (r : ℤ) + (4 * (r : ℤ) ^ 2 - (q : ℤ) ^ 2) := by
        have he_r : (e : ℤ) ≤ (r : ℤ) := by omega
        have hmul_e := mul_le_mul_of_nonneg_left he_r (show (0 : ℤ) ≤ 2 * (q : ℤ) by omega)
        have hr4 : (0 : ℤ) ≤ 4 * (r : ℤ) - 1 := by dsimp only [r]; omega
        rw [show ((q + Δ : ℕ) : ℤ) = (r : ℤ) from rfl] at hC
        have hid : 2 * (q : ℤ) * ((billDelta q Δ e nCard b : ℤ) + (x : ℤ)) =
            2 * (q : ℤ) * ((billDelta q Δ e nCard b : ℤ) + (x : ℤ) - (e : ℤ)) + 2 * (q : ℤ) * (e : ℤ) := by ring
        linarith
      have h1 : 16 * (rp : ℤ) * (q : ℤ) * ((uCard : ℤ) + (billDelta q Δ e nCard b : ℤ)) ≤
          3 * (q : ℤ) ^ 3 * (r : ℤ) + 8 * (rp : ℤ) * (q : ℤ) ^ 2 + 16 * (rp : ℤ) * (q : ℤ) * (r : ℤ) +
            8 * (rp : ℤ) * (4 * (r : ℤ) ^ 2 - (q : ℤ) ^ 2) := by
        have hm0 := mul_le_mul_of_nonneg_left hU_le (show (0 : ℤ) ≤ 16 * (rp : ℤ) * (q : ℤ) by positivity)
        have hm1 := mul_le_mul_of_nonneg_left hbx2q (show (0 : ℤ) ≤ 8 * (rp : ℤ) by omega)
        have hm2 := mul_le_mul_of_nonneg_left h16rk (show (0 : ℤ) ≤ (q : ℤ) by omega)
        have hm3 := mul_le_mul_of_nonneg_left hb_hi (show (0 : ℤ) ≤ 8 * (rp : ℤ) * (q : ℤ) by positivity)
        have hidL : 16 * (rp : ℤ) * (q : ℤ) * ((uCard : ℤ) + (billDelta q Δ e nCard b : ℤ)) +
            16 * (rp : ℤ) * (q : ℤ) * (x : ℤ) =
            16 * (rp : ℤ) * (q : ℤ) * (uCard : ℤ) +
              8 * (rp : ℤ) * (2 * (q : ℤ) * ((billDelta q Δ e nCard b : ℤ) + (x : ℤ))) := by ring
        have hidM : 16 * (rp : ℤ) * (q : ℤ) * ((r : ℤ) * (k : ℤ) + (x : ℤ)) =
            (q : ℤ) * (16 * (rp : ℤ) * ((r : ℤ) * (k : ℤ))) + 16 * (rp : ℤ) * (q : ℤ) * (x : ℤ) := by ring
        have hidR : (q : ℤ) * (3 * (q : ℤ) ^ 2 * (r : ℤ)) +
            8 * (rp : ℤ) * (2 * (q : ℤ) * (b : ℤ) + 2 * (q : ℤ) * (r : ℤ) + (4 * (r : ℤ) ^ 2 - (q : ℤ) ^ 2)) =
            3 * (q : ℤ) ^ 3 * (r : ℤ) + 8 * (rp : ℤ) * (q : ℤ) * (2 * (b : ℤ)) +
              16 * (rp : ℤ) * (q : ℤ) * (r : ℤ) + 8 * (rp : ℤ) * (4 * (r : ℤ) ^ 2 - (q : ℤ) ^ 2) := by ring
        have hidQ : 8 * (rp : ℤ) * (q : ℤ) * (q : ℤ) = 8 * (rp : ℤ) * (q : ℤ) ^ 2 := by ring
        linarith
      have h2 : 8 * (rp : ℤ) * (q : ℤ) ^ 2 * ((q : ℤ) - 1) ≤ 16 * (rp : ℤ) * (q : ℤ) * ((q : ℤ) * (b : ℤ)) := by
        have h := mul_le_mul_of_nonneg_left hb_lo (show (0 : ℤ) ≤ 8 * (rp : ℤ) * (q : ℤ) ^ 2 by positivity)
        have hid : 8 * (rp : ℤ) * (q : ℤ) ^ 2 * (2 * (b : ℤ)) = 16 * (rp : ℤ) * (q : ℤ) * ((q : ℤ) * (b : ℤ)) := by ring
        linarith
      rw [hrZ, hrpZ] at h1; rw [hrpZ] at h2
      have hmul : 16 * (rp : ℤ) * (q : ℤ) * ((uCard : ℤ) + (billDelta q Δ e nCard b : ℤ)) ≤
          16 * (rp : ℤ) * (q : ℤ) * ((q : ℤ) * (b : ℤ)) := by rw [hrpZ]; linarith
      exact le_of_mul_le_mul_left hmul (mul_pos (by dsimp only [rp]; omega) (by omega))
  · push Not at hC_low
    have hbx_tri : (billDelta q Δ e nCard b : ℤ) + (x : ℤ) ≤
        (b : ℤ) ^ 2 + ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) := by
      rcases Nat.eq_zero_or_pos e with he0 | hepos
      · have h0 := billDelta_e0_le (q := q) (Δ := Δ) (d := b) (nCard := nCard) (x := x) (dTop := dTop)
          (by dsimp only [b]; omega) hdTop_le (by rw [he0, Nat.add_zero] at hNcard; exact hNcard) hC_low.2
        rw [he0]; linarith
      · have hB := billDelta_B_le (q := q) (Δ := Δ) (d := b) (e := e) (nCard := nCard) (x := x) (dTop := dTop)
          hepos (by omega) hdTop_le hNcard hC_low.2 (by dsimp only [b] at hC_low; omega)
        have hesq : (e : ℤ) ≤ (e : ℤ) ^ 2 := by
          have he1 : (1 : ℤ) ≤ (e : ℤ) := by exact_mod_cast hepos
          nlinarith only [he1]
        have hDtri : (Δ : ℤ) ≤ ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) := by
          have h2t := two_mul_tri Δ; have h2le : 2 * Δ ≤ Δ * (Δ + 1) := by nlinarith only [hΔ1]
          omega
        linarith
    have haux := aux_low_e0 hconeZ
    have htri2 : 2 * ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) = (Δ : ℤ) * ((Δ : ℤ) + 1) := by
      have := two_mul_tri Δ; exact_mod_cast this
    have h1 : 16 * (rp : ℤ) * ((uCard : ℤ) + (billDelta q Δ e nCard b : ℤ)) ≤
        3 * (q : ℤ) ^ 2 * (r : ℤ) + 4 * (rp : ℤ) * (q : ℤ) ^ 2 + 8 * (rp : ℤ) * (Δ : ℤ) * ((Δ : ℤ) + 1) := by
      have hm0 := mul_le_mul_of_nonneg_left (show (uCard : ℤ) + (billDelta q Δ e nCard b : ℤ) ≤
        (r : ℤ) * (k : ℤ) + (b : ℤ) ^ 2 + ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) by linarith)
        (show (0 : ℤ) ≤ 16 * (rp : ℤ) by omega)
      have hbsq : 4 * (b : ℤ) ^ 2 ≤ (q : ℤ) ^ 2 := by
        have hb0 : (0 : ℤ) ≤ (b : ℤ) := Nat.cast_nonneg b; nlinarith only [hb0, hb_hi]
      have hm2 := mul_le_mul_of_nonneg_left hbsq (show (0 : ℤ) ≤ 4 * (rp : ℤ) by omega)
      have htri_rp : 16 * (rp : ℤ) * ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) =
          8 * (rp : ℤ) * (Δ : ℤ) * ((Δ : ℤ) + 1) := by linear_combination 8 * (rp : ℤ) * htri2
      have hid : 16 * (rp : ℤ) * ((r : ℤ) * (k : ℤ) + (b : ℤ) ^ 2 + ((Δ * (Δ + 1) / 2 : ℕ) : ℤ)) =
          16 * (rp : ℤ) * ((r : ℤ) * (k : ℤ)) + 4 * (rp : ℤ) * (4 * (b : ℤ) ^ 2) +
            16 * (rp : ℤ) * ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) := by ring
      linarith
    have h2 : 8 * (rp : ℤ) * (q : ℤ) * ((q : ℤ) - 1) ≤ 16 * (rp : ℤ) * ((q : ℤ) * (b : ℤ)) := by
      have h := mul_le_mul_of_nonneg_left hb_lo (show (0 : ℤ) ≤ 8 * (rp : ℤ) * (q : ℤ) by positivity)
      have hid : 8 * (rp : ℤ) * (q : ℤ) * (2 * (b : ℤ)) = 16 * (rp : ℤ) * ((q : ℤ) * (b : ℤ)) := by ring
      linarith
    rw [hrZ, hrpZ] at h1; rw [hrpZ] at h2
    have hmul : 16 * (rp : ℤ) * ((uCard : ℤ) + (billDelta q Δ e nCard b : ℤ)) ≤
        16 * (rp : ℤ) * ((q : ℤ) * (b : ℤ)) := by rw [hrpZ]; linarith
    exact le_of_mul_le_mul_left hmul (show (0 : ℤ) < 16 * (rp : ℤ) by omega)

private theorem rootStratDelta_certE0_contra {q Δ k m1 m2 : ℕ}
    (hq65 : 65 ≤ q) (hlin : 57 + 4 * Δ ≤ q) (h2k : 2 * k ≤ q - 2)
    (hconeZ : ((Δ : ℤ) = 1 ∧ 65 ≤ (q : ℤ)) ∨ (2 ≤ (Δ : ℤ) ∧ 57 + 4 * (Δ : ℤ) ≤ (q : ℤ)))
    (hm1_bounds :
      ((((q - (q / 4 - 1)) * (q / 4) - (q - q / 2 - 1) * (q / 4 - 1) : ℕ) : ℤ)) ≤
        (((q + Δ - 1 - (q / 4 - 1) : ℕ) : ℤ)) * (m1 : ℤ) ∧
      (((q + Δ - 1 - (q / 4 - 1) : ℕ) : ℤ)) * (m1 : ℤ) ≤
        ((((q - (q / 4 - 1)) * (q / 4) - (q - q / 2 - 1) * (q / 4 - 1) : ℕ) : ℤ)) +
          (((q + Δ - 1 - (q / 4 - 1) : ℕ) : ℤ)))
    (hm2_bounds :
      ((q / 4 : ℕ) : ℤ) * ((q : ℤ) - ((q / 4 : ℕ) : ℤ)) - ((q + Δ - 1 : ℕ) : ℤ) ≤
        ((q + Δ - 1 : ℕ) : ℤ) * (m2 : ℤ) ∧
      ((q + Δ - 1 : ℕ) : ℤ) * (m2 : ℤ) ≤ ((q / 4 : ℕ) : ℤ) * ((q : ℤ) - ((q / 4 : ℕ) : ℤ)))
    (hmul_tot :
      let r := q + Δ; let rp := q + Δ - 1; let d1 := q / 4; let s1 := d1 - 1
      let X1 : ℤ := 2 * (s1 : ℤ) ^ 2 + (4 - (q : ℤ)) * (s1 : ℤ) + 2 * ((q : ℤ) - 1) * (d1 : ℤ)
      let Y1 : ℤ := 2 * ((rp : ℤ) - (s1 : ℤ))
      let b16 : ℤ := 8 * (s1 : ℤ) ^ 2 * (4 * (q : ℤ) * (d1 : ℤ) - 4 - 4 * (d1 : ℤ) ^ 2 -
        2 * (Δ : ℤ) * ((Δ : ℤ) + 1)) - 2 * (s1 : ℤ) ^ 2
      (rp : ℤ) * (48 * (s1 : ℤ) ^ 2 * ((m1 : ℤ) * (2 * (q : ℤ) * (s1 : ℤ) - 4 * (d1 : ℤ) ^ 2 -
          2 * (Δ : ℤ) * ((Δ : ℤ) + 1)) - 2 * (s1 : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1)) +
        (6 * ((m2 : ℤ) - (m1 : ℤ)) * (b16 - 2 * X1 ^ 2) +
          6 * (2 * X1 * Y1 - 16 * (s1 : ℤ) ^ 2 * (rp : ℤ)) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)) -
          2 * Y1 ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1) * (2 * (m1 : ℤ) - 1)))) ≤
        96 * (s1 : ℤ) ^ 2 * ((r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2))) : False := by
  dsimp only at hmul_tot
  set r := q + Δ
  set rp := q + Δ - 1
  set d1 := q / 4
  set b := q / 2
  set a := q - b
  set s1 := d1 - 1
  set num1 := (q - s1) * d1 - (a - 1) * s1
  set D1 := rp - s1
  set X1 : ℤ := 2 * (s1 : ℤ) ^ 2 + (4 - (q : ℤ)) * (s1 : ℤ) + 2 * ((q : ℤ) - 1) * (d1 : ℤ)
  set Y1 : ℤ := 2 * ((rp : ℤ) - (s1 : ℤ))
  set b16 : ℤ := 8 * (s1 : ℤ) ^ 2 * (4 * (q : ℤ) * (d1 : ℤ) - 4 - 4 * (d1 : ℤ) ^ 2 -
    2 * (Δ : ℤ) * ((Δ : ℤ) + 1)) - 2 * (s1 : ℤ) ^ 2
  have hs1Z : (s1 : ℤ) = (d1 : ℤ) - 1 := Nat.cast_sub (by dsimp only [d1]; omega)
  have hrZ : (r : ℤ) = (q : ℤ) + (Δ : ℤ) := by dsimp only [r]; omega
  have hrpZ : (rp : ℤ) = (q : ℤ) + (Δ : ℤ) - 1 := by dsimp only [rp]; omega
  have hnum1_pos : (a - 1) * s1 ≤ (q - s1) * d1 :=
    Nat.mul_le_mul (by dsimp only [a, b, s1, d1]; omega) (by dsimp only [s1]; omega)
  have hnum1_cast : (num1 : ℤ) = ((q : ℤ) - (s1 : ℤ)) * (d1 : ℤ) - ((a : ℤ) - 1) * (s1 : ℤ) := by
    have hqs1 : ((q - s1 : ℕ) : ℤ) = (q : ℤ) - (s1 : ℤ) := Nat.cast_sub (by dsimp only [s1, d1]; omega)
    have ha1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := Nat.cast_sub (by dsimp only [a, b]; omega)
    dsimp only [num1]; rw [Nat.cast_sub hnum1_pos, Nat.cast_mul, Nat.cast_mul, hqs1, ha1]
  have hD1_cast : (D1 : ℤ) = (rp : ℤ) - (s1 : ℤ) := Nat.cast_sub (by dsimp only [rp, s1, d1]; omega)
  have hkrhs_mono : ∀ km : ℤ, (k : ℤ) ≤ km →
      (r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2) ≤ (r : ℤ) * km * ((r : ℤ) + km - 2) := by
    intro km hkm
    have h1 : (r : ℤ) * (k : ℤ) ≤ (r : ℤ) * km := mul_le_mul_of_nonneg_left hkm (Nat.cast_nonneg r)
    have h2 : (r : ℤ) + (k : ℤ) - 2 ≤ (r : ℤ) + km - 2 := by linarith
    exact mul_le_mul h1 h2 (by dsimp only [r]; omega) (mul_nonneg (Nat.cast_nonneg r) (by omega))
  have hclose : ∀ (r4 aRem kRem d1_lo : ℤ), 0 ≤ r4 → 16 ≤ d1_lo →
      p2G_check r4 aRem (p2Add (p2Const d1_lo) p2V) (p2Const 1) = true →
      p2G_check r4 aRem (p2Add (p2Add (p2Const d1_lo) p2U) p2V) (p2Add (p2Const 2) p2U) = true →
      p2E0_check r4 aRem kRem (p2Add (p2Const d1_lo) p2V) (p2Const 1) = true →
      p2E0_check r4 aRem kRem (p2Add (p2Add (p2Const d1_lo) p2U) p2V) (p2Add (p2Const 2) p2U) = true →
      (q : ℤ) = 4 * (d1 : ℤ) + r4 → (a : ℤ) = 2 * (d1 : ℤ) + aRem → (k : ℤ) ≤ 2 * (d1 : ℤ) + kRem →
      (((Δ : ℤ) = 1 ∧ d1_lo ≤ (d1 : ℤ)) ∨ (2 ≤ (Δ : ℤ) ∧ d1_lo + ((Δ : ℤ) - 2) ≤ (d1 : ℤ))) → False := by
    intro r4 aRem kRem d1_lo hr4 hdlo hG1 hG2 hE1 hE2 hqZ haZ hkm hcone_d1
    have hGD1 : gD1 r4 d1 Δ = (D1 : ℤ) := by dsimp only [gD1]; rw [hD1_cast, hs1Z, hrpZ, hqZ]
    have hGN1 : gN1 r4 aRem d1 Δ = (num1 : ℤ) + (D1 : ℤ) := by
      dsimp only [gN1]; rw [hnum1_cast, hD1_cast, hs1Z, hrpZ, hqZ, haZ]
    have hN2 : (d1 : ℤ) * (3 * (d1 : ℤ) + r4) = (d1 : ℤ) * ((q : ℤ) - (d1 : ℤ)) := by rw [hqZ]; ring
    have hD2 : 4 * (d1 : ℤ) + r4 + (Δ : ℤ) - 1 = (rp : ℤ) := by rw [hrpZ, hqZ]
    have hcert := certE0_generic hr4 hdlo hG1 hG2 hE1 hE2 hcone_d1
      (by rw [hGN1, hGD1]; linarith only [hm1_bounds.1]) (by rw [hGN1, hGD1]; exact hm1_bounds.2)
      (by rw [hN2, hD2]; exact hm2_bounds.1) (by rw [hN2, hD2]; exact hm2_bounds.2)
    dsimp only at hcert
    rw [← hqZ, ← hrpZ, ← hrZ, ← hs1Z] at hcert
    have hmul_k := mul_le_mul_of_nonneg_left (hkrhs_mono (2 * (d1 : ℤ) + kRem) hkm)
      (by positivity : (0 : ℤ) ≤ 96 * (s1 : ℤ) ^ 2)
    have hidL : 96 * (s1 : ℤ) ^ 2 * ((r : ℤ) * (2 * (d1 : ℤ) + kRem) * ((r : ℤ) + (2 * (d1 : ℤ) + kRem) - 2)) =
        96 * (s1 : ℤ) ^ 2 * (r : ℤ) * (2 * (d1 : ℤ) + kRem) * ((r : ℤ) + (2 * (d1 : ℤ) + kRem) - 2) := by
      simp only [mul_assoc]
    linarith only [hmul_tot, hmul_k, hidL, hcert]
  have hr4_cases : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hr4_cases with hr4 | hr4 | hr4 | hr4
  · exact hclose 0 0 (-1) 17 (by omega) (by omega) p2_chk_G_r0_1 p2_chk_G_r0_2 p2_chk_E0_r0_1 p2_chk_E0_r0_2
      (by dsimp only [d1]; omega) (by dsimp only [a, b, d1]; omega) (by dsimp only [d1]; omega)
      (by rcases hconeZ with ⟨h1, h2⟩ | ⟨h1, h2⟩; · left; exact ⟨h1, by dsimp only [d1]; omega⟩
          · right; exact ⟨h1, by dsimp only [d1]; omega⟩)
  · exact hclose 1 1 (-1) 16 (by omega) (by omega) p2_chk_G_r1_1 p2_chk_G_r1_2 p2_chk_E0_r1_1 p2_chk_E0_r1_2
      (by dsimp only [d1]; omega) (by dsimp only [a, b, d1]; omega) (by dsimp only [d1]; omega)
      (by rcases hconeZ with ⟨h1, h2⟩ | ⟨h1, h2⟩; · left; exact ⟨h1, by dsimp only [d1]; omega⟩
          · right; exact ⟨h1, by dsimp only [d1]; omega⟩)
  · exact hclose 2 1 0 16 (by omega) (by omega) p2_chk_G_r2_1 p2_chk_G_r2_2 p2_chk_E0_r2_1 p2_chk_E0_r2_2
      (by dsimp only [d1]; omega) (by dsimp only [a, b, d1]; omega) (by dsimp only [d1]; omega)
      (by rcases hconeZ with ⟨h1, h2⟩ | ⟨h1, h2⟩; · left; exact ⟨h1, by dsimp only [d1]; omega⟩
          · right; exact ⟨h1, by dsimp only [d1]; omega⟩)
  · exact hclose 3 2 0 16 (by omega) (by omega) p2_chk_G_r3_1 p2_chk_G_r3_2 p2_chk_E0_r3_1 p2_chk_E0_r3_2
      (by dsimp only [d1]; omega) (by dsimp only [a, b, d1]; omega) (by dsimp only [d1]; omega)
      (by rcases hconeZ with ⟨h1, h2⟩ | ⟨h1, h2⟩; · left; exact ⟨h1, by dsimp only [d1]; omega⟩
          · right; exact ⟨h1, by dsimp only [d1]; omega⟩)

private theorem rootStratDelta_certB1_contra {q Δ k m1 m2 : ℕ}
    (hq65 : 65 ≤ q) (hlin : 57 + 4 * Δ ≤ q) (h2k : 2 * k ≤ q - 2)
    (hconeZ : ((Δ : ℤ) = 1 ∧ 65 ≤ (q : ℤ)) ∨ (2 ≤ (Δ : ℤ) ∧ 57 + 4 * (Δ : ℤ) ≤ (q : ℤ)))
    (hm1_bounds :
      ((((q - (q / 4 - 1)) * (q / 4) - (q - q / 2 - 1) * (q / 4 - 1) : ℕ) : ℤ)) ≤
        (((q + Δ - 1 - (q / 4 - 1) : ℕ) : ℤ)) * (m1 : ℤ) ∧
      (((q + Δ - 1 - (q / 4 - 1) : ℕ) : ℤ)) * (m1 : ℤ) ≤
        ((((q - (q / 4 - 1)) * (q / 4) - (q - q / 2 - 1) * (q / 4 - 1) : ℕ) : ℤ)) +
          (((q + Δ - 1 - (q / 4 - 1) : ℕ) : ℤ)))
    (hm2_bounds :
      ((q / 4 : ℕ) : ℤ) * ((q : ℤ) - ((q / 4 : ℕ) : ℤ)) - ((q + Δ - 1 : ℕ) : ℤ) ≤
        ((q + Δ - 1 : ℕ) : ℤ) * (m2 : ℤ) ∧
      ((q + Δ - 1 : ℕ) : ℤ) * (m2 : ℤ) ≤ ((q / 4 : ℕ) : ℤ) * ((q : ℤ) - ((q / 4 : ℕ) : ℤ)))
    (hmul_tot :
      let r := q + Δ; let rp := q + Δ - 1; let d1 := q / 4; let s1 := d1 - 1
      let X1 : ℤ := 2 * (s1 : ℤ) ^ 2 + (4 - (q : ℤ)) * (s1 : ℤ) + 2 * ((q : ℤ) - 1) * (d1 : ℤ)
      let Y1 : ℤ := 2 * ((rp : ℤ) - (s1 : ℤ))
      let b8 : ℤ := 8 * (s1 : ℤ) ^ 2 * (2 * (q : ℤ) * (d1 : ℤ) - 2 - 2 * (d1 : ℤ) ^ 2 - 2 * (Δ : ℤ)) - (s1 : ℤ) ^ 2
      8 * (rp : ℤ) * (48 * (s1 : ℤ) ^ 2 * ((m1 : ℤ) * ((q : ℤ) * (s1 : ℤ) - 2 * (d1 : ℤ) ^ 2 -
          2 * (Δ : ℤ)) - (s1 : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1)) +
        (6 * ((m2 : ℤ) - (m1 : ℤ)) * (b8 - X1 ^ 2) +
          3 * (2 * X1 * Y1 - 16 * (s1 : ℤ) ^ 2 * (rp : ℤ)) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)) -
          Y1 ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1) * (2 * (m1 : ℤ) - 1)))) ≤
        48 * (s1 : ℤ) ^ 2 * (8 * (r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2) + 7 * (r : ℤ) ^ 2)) : False := by
  dsimp only at hmul_tot
  set r := q + Δ
  set rp := q + Δ - 1
  set d1 := q / 4
  set b := q / 2
  set a := q - b
  set s1 := d1 - 1
  set num1 := (q - s1) * d1 - (a - 1) * s1
  set D1 := rp - s1
  set X1 : ℤ := 2 * (s1 : ℤ) ^ 2 + (4 - (q : ℤ)) * (s1 : ℤ) + 2 * ((q : ℤ) - 1) * (d1 : ℤ)
  set Y1 : ℤ := 2 * ((rp : ℤ) - (s1 : ℤ))
  set b8 : ℤ := 8 * (s1 : ℤ) ^ 2 * (2 * (q : ℤ) * (d1 : ℤ) - 2 - 2 * (d1 : ℤ) ^ 2 - 2 * (Δ : ℤ)) - (s1 : ℤ) ^ 2
  have hs1Z : (s1 : ℤ) = (d1 : ℤ) - 1 := Nat.cast_sub (by dsimp only [d1]; omega)
  have hrZ : (r : ℤ) = (q : ℤ) + (Δ : ℤ) := by dsimp only [r]; omega
  have hrpZ : (rp : ℤ) = (q : ℤ) + (Δ : ℤ) - 1 := by dsimp only [rp]; omega
  have hnum1_pos : (a - 1) * s1 ≤ (q - s1) * d1 :=
    Nat.mul_le_mul (by dsimp only [a, b, s1, d1]; omega) (by dsimp only [s1]; omega)
  have hnum1_cast : (num1 : ℤ) = ((q : ℤ) - (s1 : ℤ)) * (d1 : ℤ) - ((a : ℤ) - 1) * (s1 : ℤ) := by
    have hqs1 : ((q - s1 : ℕ) : ℤ) = (q : ℤ) - (s1 : ℤ) := Nat.cast_sub (by dsimp only [s1, d1]; omega)
    have ha1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := Nat.cast_sub (by dsimp only [a, b]; omega)
    dsimp only [num1]; rw [Nat.cast_sub hnum1_pos, Nat.cast_mul, Nat.cast_mul, hqs1, ha1]
  have hD1_cast : (D1 : ℤ) = (rp : ℤ) - (s1 : ℤ) := Nat.cast_sub (by dsimp only [rp, s1, d1]; omega)
  have hkrhs_mono : ∀ km : ℤ, (k : ℤ) ≤ km →
      8 * (r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2) + 7 * (r : ℤ) ^ 2 ≤
        8 * (r : ℤ) * km * ((r : ℤ) + km - 2) + 7 * (r : ℤ) ^ 2 := by
    intro km hkm
    have h1 : (r : ℤ) * (k : ℤ) ≤ (r : ℤ) * km := mul_le_mul_of_nonneg_left hkm (Nat.cast_nonneg r)
    have h2 : (r : ℤ) + (k : ℤ) - 2 ≤ (r : ℤ) + km - 2 := by linarith
    have hp := mul_le_mul h1 h2 (by dsimp only [r]; omega) (mul_nonneg (Nat.cast_nonneg r) (by omega))
    linarith only [hp]
  have hclose : ∀ (r4 aRem kRem d1_lo : ℤ), 0 ≤ r4 → 16 ≤ d1_lo →
      p2G_check r4 aRem (p2Add (p2Const d1_lo) p2V) (p2Const 1) = true →
      p2G_check r4 aRem (p2Add (p2Add (p2Const d1_lo) p2U) p2V) (p2Add (p2Const 2) p2U) = true →
      p2B1_check r4 aRem kRem (p2Add (p2Const d1_lo) p2V) (p2Const 1) = true →
      p2B1_check r4 aRem kRem (p2Add (p2Add (p2Const d1_lo) p2U) p2V) (p2Add (p2Const 2) p2U) = true →
      (q : ℤ) = 4 * (d1 : ℤ) + r4 → (a : ℤ) = 2 * (d1 : ℤ) + aRem → (k : ℤ) ≤ 2 * (d1 : ℤ) + kRem →
      (((Δ : ℤ) = 1 ∧ d1_lo ≤ (d1 : ℤ)) ∨ (2 ≤ (Δ : ℤ) ∧ d1_lo + ((Δ : ℤ) - 2) ≤ (d1 : ℤ))) → False := by
    intro r4 aRem kRem d1_lo hr4 hdlo hG1 hG2 hB1 hB2 hqZ haZ hkm hcone_d1
    have hGD1 : gD1 r4 d1 Δ = (D1 : ℤ) := by dsimp only [gD1]; rw [hD1_cast, hs1Z, hrpZ, hqZ]
    have hGN1 : gN1 r4 aRem d1 Δ = (num1 : ℤ) + (D1 : ℤ) := by
      dsimp only [gN1]; rw [hnum1_cast, hD1_cast, hs1Z, hrpZ, hqZ, haZ]
    have hN2 : (d1 : ℤ) * (3 * (d1 : ℤ) + r4) = (d1 : ℤ) * ((q : ℤ) - (d1 : ℤ)) := by rw [hqZ]; ring
    have hD2 : 4 * (d1 : ℤ) + r4 + (Δ : ℤ) - 1 = (rp : ℤ) := by rw [hrpZ, hqZ]
    have hcert := certB1_generic hr4 hdlo hG1 hG2 hB1 hB2 hcone_d1
      (by rw [hGN1, hGD1]; linarith only [hm1_bounds.1]) (by rw [hGN1, hGD1]; exact hm1_bounds.2)
      (by rw [hN2, hD2]; exact hm2_bounds.1) (by rw [hN2, hD2]; exact hm2_bounds.2)
    dsimp only at hcert
    rw [← hqZ, ← hrpZ, ← hrZ, ← hs1Z] at hcert
    have hmul_k := mul_le_mul_of_nonneg_left (hkrhs_mono (2 * (d1 : ℤ) + kRem) hkm)
      (by positivity : (0 : ℤ) ≤ 48 * (s1 : ℤ) ^ 2)
    linarith only [hmul_tot, hmul_k, hcert]
  have hr4_cases : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hr4_cases with hr4 | hr4 | hr4 | hr4
  · exact hclose 0 0 (-1) 17 (by omega) (by omega) p2_chk_G_r0_1 p2_chk_G_r0_2 p2_chk_B1_r0_1 p2_chk_B1_r0_2
      (by dsimp only [d1]; omega) (by dsimp only [a, b, d1]; omega) (by dsimp only [d1]; omega)
      (by rcases hconeZ with ⟨h1, h2⟩ | ⟨h1, h2⟩; · left; exact ⟨h1, by dsimp only [d1]; omega⟩
          · right; exact ⟨h1, by dsimp only [d1]; omega⟩)
  · exact hclose 1 1 (-1) 16 (by omega) (by omega) p2_chk_G_r1_1 p2_chk_G_r1_2 p2_chk_B1_r1_1 p2_chk_B1_r1_2
      (by dsimp only [d1]; omega) (by dsimp only [a, b, d1]; omega) (by dsimp only [d1]; omega)
      (by rcases hconeZ with ⟨h1, h2⟩ | ⟨h1, h2⟩; · left; exact ⟨h1, by dsimp only [d1]; omega⟩
          · right; exact ⟨h1, by dsimp only [d1]; omega⟩)
  · exact hclose 2 1 0 16 (by omega) (by omega) p2_chk_G_r2_1 p2_chk_G_r2_2 p2_chk_B1_r2_1 p2_chk_B1_r2_2
      (by dsimp only [d1]; omega) (by dsimp only [a, b, d1]; omega) (by dsimp only [d1]; omega)
      (by rcases hconeZ with ⟨h1, h2⟩ | ⟨h1, h2⟩; · left; exact ⟨h1, by dsimp only [d1]; omega⟩
          · right; exact ⟨h1, by dsimp only [d1]; omega⟩)
  · exact hclose 3 2 0 16 (by omega) (by omega) p2_chk_G_r3_1 p2_chk_G_r3_2 p2_chk_B1_r3_1 p2_chk_B1_r3_2
      (by dsimp only [d1]; omega) (by dsimp only [a, b, d1]; omega) (by dsimp only [d1]; omega)
      (by rcases hconeZ with ⟨h1, h2⟩ | ⟨h1, h2⟩; · left; exact ⟨h1, by dsimp only [d1]; omega⟩
          · right; exact ⟨h1, by dsimp only [d1]; omega⟩)

set_option maxHeartbeats 1600000 in
/-- Unified non-fan inductive step contradiction for `RootStratifiedDelta` across the entire
uniform linear cone `1 ≤ Δ ∧ 65 ≤ q ∧ 57 + 4 * Δ ≤ q` (ZERO `q`-by-`q` lookup tables!). -/
private theorem rootStratDelta_step_noMinFan {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q Δ k shift : ℕ}
    (hΔ1 : 1 ≤ Δ) (hq65 : 65 ≤ q) (hlin : 57 + 4 * Δ ≤ q)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + Δ)
    (hk1 : 1 ≤ k) (h2k : 2 * k ≤ q - 2) (hshift : shift ≤ Δ)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → pLinC (q + Δ) 1 s ≤ (puncture D V v s).card)
    (hIH : ∀ s, 1 ≤ s → s ≤ k + 1 →
      (q + Δ) * s - shift - layerFanDeltaCount D V q Δ L s ≤ ((Icc 1 s).biUnion L).card)
    (noMinFan : ¬ HasMinFanDelta D V q Δ (L (k + 1)) (L (k + 2))) :
    (q + Δ) * (k + 2) - shift - layerFanDeltaCount D V q Δ L (k + 2) ≤ ((Icc 1 (k + 2)).biUnion L).card := by
  classical
  set r := q + Δ
  set rp := q + Δ - 1
  set fc := layerFanDeltaCount D V q Δ L
  have hfc_k2 : fc (k + 2) = fc (k + 1) := layerFanDeltaCount_succ_of_not_fan D V q Δ L (by omega) noMinFan
  rw [hfc_k2]
  have hΔq : Δ ≤ q := by omega
  have hconeZ : ((Δ : ℤ) = 1 ∧ 65 ≤ (q : ℤ)) ∨ (2 ≤ (Δ : ℤ) ∧ 57 + 4 * (Δ : ℤ) ≤ (q : ℤ)) := by
    by_cases h1 : Δ = 1
    · left; exact ⟨by exact_mod_cast h1, by omega⟩
    · right; omega
  have hS_step : ∀ m, 1 ≤ m → m ≤ k + 1 →
      ((Icc 1 (m + 1)).biUnion L).card = ((Icc 1 m).biUnion L).card + (L (m + 1)).card := by
    intro m hm1 hmk
    have heq : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by ext i; simp only [mem_Icc, mem_insert]; omega
    have hdisj_m : Disjoint (L (m + 1)) ((Icc 1 m).biUnion L) :=
      disjoint_right.mpr fun y hy hyN => by
        obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
        exact disjoint_left.mp (disj (m + 1) i (by omega) (by omega) (mem_Icc.mp hi).1
          (by have := (mem_Icc.mp hi).2; omega) (by have := (mem_Icc.mp hi).2; omega)) hyN hyi
    rw [heq, biUnion_insert, card_union_of_disjoint hdisj_m]; omega
  by_contra! hfail
  have hfc_k1_le : fc (k + 1) ≤ k := layerFanDeltaCount_le_pred D V q Δ L (k + 1)
  have hfc_k_le : fc k ≤ k - 1 := layerFanDeltaCount_le_pred D V q Δ L k
  set dTop := if HasMinFanDelta D V q Δ (L k) (L (k + 1)) then 1 else 0
  have hdTop_le : dTop ≤ 1 := by dsimp only [dTop]; split_ifs <;> omega
  have hfc_top : fc (k + 1) = fc k + dTop := by
    dsimp only [dTop]
    by_cases hf : HasMinFanDelta D V q Δ (L k) (L (k + 1))
    · rw [ite_eq_left hf]; exact layerFanDeltaCount_succ_of_fan D V q Δ L (by omega) hf
    · rw [ite_eq_right hf, add_zero]; exact layerFanDeltaCount_succ_of_not_fan D V q Δ L (by omega) hf
  have hIH_k1 := hIH (k + 1) (by omega) le_rfl
  have hIH_k := hIH k (by omega) (by omega)
  set e := ((Icc 1 (k + 1)).biUnion L).card - (r * (k + 1) - shift - fc (k + 1))
  have hSk2_eq : ((Icc 1 (k + 2)).biUnion L).card = ((Icc 1 (k + 1)).biUnion L).card + (L (k + 2)).card :=
    hS_step (k + 1) (by omega) le_rfl
  have hsub_le_k1 : shift + fc (k + 1) ≤ r * (k + 1) := by
    have : r * (k + 1) = q * (k + 1) + Δ * (k + 1) := by dsimp only [r]; ring
    have : Δ ≤ Δ * (k + 1) := Nat.le_mul_of_pos_right Δ (by omega)
    have : k + 1 ≤ q * (k + 1) := Nat.le_mul_of_pos_left (k + 1) (by omega)
    omega
  have hsub_le_k : shift + fc k ≤ r * k := by
    have : r * k = q * k + Δ * k := by dsimp only [r]; ring
    have : Δ ≤ Δ * k := Nat.le_mul_of_pos_right Δ (by omega)
    have : k ≤ q * k := Nat.le_mul_of_pos_left k (by omega)
    omega
  have hmul_k1 : r * (k + 2) = r * (k + 1) + r := by ring
  have hmul_k : r * (k + 1) = r * k + r := by ring
  have hshort : (L (k + 2)).card + e < r := by omega
  have he : e < r := by omega
  set U := (Icc 1 k).biUnion L
  set N := L (k + 1)
  set x := U.card - (r * k - shift - fc k)
  have hUcard : U.card = (r * k - shift - fc k) + x := by dsimp only [x]; omega
  have hNcard : N.card + x = (r - dTop) + e := by
    have hstep_k : ((Icc 1 (k + 1)).biUnion L).card = U.card + N.card := hS_step k (by omega) (by omega)
    omega
  have hNpos : 1 ≤ N.card := by
    by_contra h0
    have hN0 : N = ∅ := card_eq_zero.mp (by omega)
    have hUV : U ⊆ V := fun v hv => by
      obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
      exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hvi
    have hdeg_U : ∀ v ∈ U, q ≤ (outN D U v).card := by
      intro v hv
      have hsub : outN D V v ⊆ outN D U v := by
        intro y hy
        obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
        obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hy)
        by_cases hak : a ≤ k
        · exact mem_outN.mpr ⟨mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩, (mem_outN.mp hy).2⟩
        · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
          have hyN : y ∈ N := show y ∈ L (k + 1) from haeq ▸ hya
          rw [hN0] at hyN; exact absurd hyN (notMem_empty y)
      have := reg v (hUV hv); have := card_le_card hsub; omega
    have hL1ne : (L 1).Nonempty := by
      have h1 := hIH 1 le_rfl (by omega)
      have hfc1 : fc 1 = 0 := layerFanDeltaCount_one D V q Δ L
      rw [Icc_self, singleton_biUnion, Nat.mul_one, hfc1, Nat.sub_zero] at h1
      exact card_pos.mp (by dsimp only [r] at h1; omega)
    have hUne : U.Nonempty := hL1ne.mono (subset_biUnion_of_mem L (mem_Icc.mpr ⟨le_rfl, hk1⟩))
    have hbig := above_diagonal_all (q := q) (r := q) le_rfl D U hUne hdeg_U (free.mono_set hUV)
    have hUle : U.card ≤ r * (k + 1) + e := by have := hS_step k (by omega) (by omega); omega
    have h2U : 2 * U.card ≤ r * (q + 2) := by
      have : r * (k + 1) + e ≤ r * (k + 2) := by omega
      have : 2 * (r * (k + 2)) ≤ r * (q + 2) := by
        have : 2 * (k + 2) ≤ q + 2 := by omega
        calc 2 * (r * (k + 2)) = r * (2 * (k + 2)) := by ring
          _ ≤ r * (q + 2) := Nat.mul_le_mul_left r this
      omega
    have hq_sq : r * (q + 2) ≤ 2 * (q * q) := by dsimp only [r]; nlinarith only [hq65, hlin]
    omega
  have hN_le_2r : N.card ≤ 2 * r - 1 := by omega
  have hnq : N.card ≤ q * q := by
    have h2 : 2 * (q + Δ) ≤ q * q := by nlinarith only [hq65, hlin]
    dsimp only [r] at hN_le_2r; omega
  have hsafe_or : (N.card - 1) / q ≤ e ∨ (e = 0 ∧ N.card ≤ r) := by
    by_cases he0 : e = 0
    · right; exact ⟨he0, by omega⟩
    · left
      by_cases he1 : e = 1
      · have : (N.card - 1) / q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
        omega
      · have hNr : N.card ≤ q + Δ + e := by dsimp only [r] at hNcard; omega
        have he2 : 2 ≤ e := by omega
        have hle_eq : N.card ≤ (e + 1) * q := by nlinarith only [he2, hq65, hΔq, hNr]
        have hlt : N.card - 1 < (e + 1) * q := by omega
        have : (N.card - 1) / q < e + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
        omega
  set d1 := q / 4
  set d2 := q / 3
  set b := q / 2
  set a := q - b
  set s1 := d1 - 1
  set num1 := (q - s1) * d1 - (a - 1) * s1
  set D1 := rp - s1
  set m1 := num1 / D1 + 1
  set m2 := d1 * (q - d1) / rp
  set m2c := 2 * q * q / (11 * rp)
  -- Step 1: Kill low depths `k ≤ max m2 m2c` via `low_depth_noMinFanDelta_layer_step` (`dL = q / 2`)!
  by_cases hlow_k : k ≤ max m2 m2c
  · have h16rpk : 16 * rp * k ≤ 3 * q * q := by
      have hm2_ub : 16 * rp * m2 ≤ 3 * q * q := by
        have h1 : rp * m2 ≤ d1 * (q - d1) := Nat.mul_div_le (d1 * (q - d1)) rp
        have h2 : 16 * (d1 * (q - d1)) ≤ 3 * q * q := by
          have hd1_hi : 4 * d1 ≤ q := by dsimp only [d1]; omega
          have hd1_lo : q - 3 ≤ 4 * d1 := by dsimp only [d1]; omega
          have hnn : (0 : ℤ) ≤ ((q : ℤ) - 4 * (d1 : ℤ)) * (3 * (q : ℤ) - 4 * (d1 : ℤ)) :=
            mul_nonneg (by omega) (by omega)
          have hqZ : (4 * (d1 : ℤ)) * (4 * (q : ℤ) - 4 * (d1 : ℤ)) ≤ 3 * (q : ℤ) ^ 2 := by
            linarith only [hnn, show (4 * (d1 : ℤ)) * (4 * (q : ℤ) - 4 * (d1 : ℤ)) +
              ((q : ℤ) - 4 * (d1 : ℤ)) * (3 * (q : ℤ) - 4 * (d1 : ℤ)) = 3 * (q : ℤ) ^ 2 by ring]
          have hZ : (16 : ℤ) * ((d1 : ℤ) * ((q - d1 : ℕ) : ℤ)) ≤ 3 * (q : ℤ) * (q : ℤ) := by
            rw [Nat.cast_sub (by dsimp only [d1]; omega)]; linarith only [hqZ]
          exact_mod_cast hZ
        calc 16 * rp * m2 = 16 * (rp * m2) := by ring
          _ ≤ 16 * (d1 * (q - d1)) := Nat.mul_le_mul_left 16 h1
          _ ≤ 3 * q * q := h2
      have hm2c_ub : 16 * rp * m2c ≤ 3 * q * q := by
        have h1 : 11 * rp * m2c ≤ 2 * q * q := Nat.mul_div_le (2 * q * q) (11 * rp)
        nlinarith only [h1]
      rcases le_max_iff.mp hlow_k with h1 | h2
      · exact (Nat.mul_le_mul_left (16 * rp) h1).trans hm2_ub
      · exact (Nat.mul_le_mul_left (16 * rp) h2).trans hm2c_ub
    have hbud : U.card + billDelta q Δ e N.card b ≤ q * b :=
      rootStratDelta_low_k_budget hΔ1 hq65 hlin hconeZ hdTop_le he hNpos hNcard
        (by dsimp only [r] at hUcard; omega) h16rpk
    have hge := low_depth_noMinFanDelta_layer_step (L := L) (q := q) (Δ := Δ) (k := k) (loss := e) (dL := b)
      free (by omega) hΔq hk1 sub disj stepL (fun v hv => (reg v hv).ge) noMinFan
      (by dsimp only [b]; omega) (by dsimp only [b]; omega) hNpos hnq hsafe_or hbud
    omega
  -- Step 2: High depth (`max m2 m2c + 1 ≤ k`, so `2 ≤ k`, `m2 + 1 ≤ k`, `m2c + 1 ≤ k`)!
  have hm2_ge1 : 1 ≤ m2 := (Nat.le_div_iff_mul_le (by dsimp only [rp]; omega)).mpr (by
    have h1 : 16 ≤ d1 := by dsimp only [d1]; omega
    have h2 : 3 * d1 ≤ q - d1 := by dsimp only [d1]; omega
    have h3 : rp ≤ 2 * q := by dsimp only [rp]; omega
    have h4 : q ≤ 4 * d1 + 3 := by dsimp only [d1]; omega
    nlinarith only [h1, h2, h3, h4])
  have hm2c_ge1 : 1 ≤ m2c := (Nat.le_div_iff_mul_le (by dsimp only [rp]; omega)).mpr (by
    have hrp2q : rp ≤ 2 * q := by dsimp only [rp]; omega
    nlinarith only [hrp2q, hq65])
  have hm2k : m2 + 1 ≤ k := by omega
  have hm2ck : m2c + 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hnum1_pos : (a - 1) * s1 ≤ (q - s1) * d1 :=
    Nat.mul_le_mul (by dsimp only [a, b, s1, d1]; omega) (by dsimp only [s1]; omega)
  have hm1_le_m2 : m1 ≤ m2 := by
    have hm1_eq : m1 = (num1 + D1) / D1 := by
      dsimp only [m1]; rw [Nat.add_div_right num1 (by dsimp only [D1, rp, s1, d1]; omega)]
    rw [hm1_eq]
    refine (Nat.le_div_iff_mul_le (by dsimp only [rp]; omega)).mpr ?_
    have hdiv := Nat.div_mul_le_self (num1 + D1) D1
    have hprod : rp * (num1 + D1) ≤ d1 * (q - d1) * D1 := by
      have hd1_lo : (q : ℤ) - 3 ≤ 4 * (d1 : ℤ) := by dsimp only [d1]; omega
      have hd1_hi : 4 * (d1 : ℤ) ≤ (q : ℤ) := by dsimp only [d1]; omega
      have ha_lo : (q : ℤ) ≤ 2 * (a : ℤ) := by dsimp only [a, b]; omega
      have ha_hi : 2 * (a : ℤ) ≤ (q : ℤ) + 1 := by dsimp only [a, b]; omega
      have hnum1Z : (num1 : ℤ) = ((q : ℤ) - (s1 : ℤ)) * (d1 : ℤ) - ((a : ℤ) - 1) * (s1 : ℤ) := by
        have hqs1 : ((q - s1 : ℕ) : ℤ) = (q : ℤ) - (s1 : ℤ) := Nat.cast_sub (by dsimp only [s1, d1]; omega)
        have ha1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := Nat.cast_sub (by dsimp only [a, b]; omega)
        dsimp only [num1]; rw [Nat.cast_sub hnum1_pos, Nat.cast_mul, Nat.cast_mul, hqs1, ha1]
      have hD1Z : (D1 : ℤ) = (rp : ℤ) - (s1 : ℤ) := Nat.cast_sub (by dsimp only [rp, s1, d1]; omega)
      have hqd1Z : ((q - d1 : ℕ) : ℤ) = (q : ℤ) - (d1 : ℤ) := Nat.cast_sub (by dsimp only [d1]; omega)
      have hs1Z : (s1 : ℤ) = (d1 : ℤ) - 1 := Nat.cast_sub (by dsimp only [d1]; omega)
      have hrpZ : (rp : ℤ) = (q : ℤ) + (Δ : ℤ) - 1 := by dsimp only [rp]; omega
      have hd1_16 : (16 : ℤ) ≤ (d1 : ℤ) := by dsimp only [d1]; omega
      have hΔ_d1 : (Δ : ℤ) + 14 ≤ (d1 : ℤ) := by dsimp only [d1]; omega
      have h1 : (num1 : ℤ) + (D1 : ℤ) ≤ 2 * (d1 : ℤ) ^ 2 := by
        rw [hnum1Z, hD1Z, hs1Z, hrpZ]; nlinarith only [hd1_lo, hd1_hi, ha_lo, ha_hi, hd1_16, hΔ_d1]
      have h2 : 3 * (d1 : ℤ) ^ 2 ≤ (d1 : ℤ) * ((q - d1 : ℕ) : ℤ) := by
        rw [hqd1Z]; nlinarith only [hd1_hi, hd1_16]
      have h3 : 2 * (rp : ℤ) ≤ 3 * (D1 : ℤ) := by rw [hD1Z, hs1Z, hrpZ]; omega
      have hp1 : (rp : ℤ) * ((num1 : ℤ) + (D1 : ℤ)) ≤ (rp : ℤ) * (2 * (d1 : ℤ) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg rp)
      have hp2 : (rp : ℤ) * (2 * (d1 : ℤ) ^ 2) ≤ (3 * (d1 : ℤ) ^ 2) * (D1 : ℤ) := by
        have h := mul_le_mul_of_nonneg_right h3 (sq_nonneg (d1 : ℤ))
        have hid1 : (2 * (rp : ℤ)) * (d1 : ℤ) ^ 2 = (rp : ℤ) * (2 * (d1 : ℤ) ^ 2) := by ring
        have hid2 : (3 * (D1 : ℤ)) * (d1 : ℤ) ^ 2 = (3 * (d1 : ℤ) ^ 2) * (D1 : ℤ) := by ring
        linarith
      have hp3 : (3 * (d1 : ℤ) ^ 2) * (D1 : ℤ) ≤ (d1 : ℤ) * ((q - d1 : ℕ) : ℤ) * (D1 : ℤ) :=
        mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg D1)
      have hgoalZ : (rp : ℤ) * ((num1 : ℤ) + (D1 : ℤ)) ≤ (d1 : ℤ) * ((q - d1 : ℕ) : ℤ) * (D1 : ℤ) :=
        hp1.trans (hp2.trans hp3)
      exact_mod_cast hgoalZ
    have hmul := Nat.mul_le_mul_left rp hdiv
    have : ((num1 + D1) / D1 * rp) * D1 ≤ (d1 * (q - d1)) * D1 := by
      calc ((num1 + D1) / D1 * rp) * D1 = rp * ((num1 + D1) / D1 * D1) := by ring
        _ ≤ rp * (num1 + D1) := hmul
        _ ≤ d1 * (q - d1) * D1 := hprod
    exact Nat.le_of_mul_le_mul_right this (by dsimp only [D1, rp, s1, d1]; omega)
  have hq2_7m2 : (q : ℤ) ^ 2 ≤ 7 * (rp : ℤ) * (m2 : ℤ) := by
    have hlo : d1 * (q - d1) - rp ≤ rp * m2 := by
      have hdiv := Nat.lt_mul_div_succ (d1 * (q - d1)) (show 0 < rp by dsimp only [rp]; omega)
      have hmul : rp * (m2 + 1) = rp * m2 + rp := by ring
      dsimp only [m2] at hdiv hmul ⊢; omega
    have hloZ : (d1 : ℤ) * ((q : ℤ) - (d1 : ℤ)) - (rp : ℤ) ≤ (rp : ℤ) * (m2 : ℤ) := by
      have h1 : ((d1 * (q - d1) : ℕ) : ℤ) - (rp : ℤ) ≤ ((rp * m2 : ℕ) : ℤ) := by omega
      have hqd1 : ((q - d1 : ℕ) : ℤ) = (q : ℤ) - (d1 : ℤ) := Nat.cast_sub (by dsimp only [d1]; omega)
      rw [Nat.cast_mul, Nat.cast_mul, hqd1] at h1
      exact h1
    have hd1_lo : (q : ℤ) - 3 ≤ 4 * (d1 : ℤ) := by dsimp only [d1]; omega
    have hd1_hi : 4 * (d1 : ℤ) ≤ (q : ℤ) := by dsimp only [d1]; omega
    have hrpZ : (rp : ℤ) = (q : ℤ) + (Δ : ℤ) - 1 := by dsimp only [rp]; omega
    have hq65Z : (65 : ℤ) ≤ (q : ℤ) := by omega
    have hlinZ : 57 + 4 * (Δ : ℤ) ≤ (q : ℤ) := by omega
    nlinarith only [hloZ, hd1_lo, hd1_hi, hrpZ, hq65Z, hlinZ]
  -- Stage-1 and `Φ`-parabola preconditions for `d1 = q / 4` and `d2 = q / 3`!
  have hs1_cap : ∀ t < m1, rp * t + d1 + (a - (t + 1)) * s1 + (s1 - 1) * d1 ≤ q * d1 := by
    intro t ht
    have htle : t ≤ num1 / D1 := by dsimp only [m1] at ht; omega
    have hmul : D1 * t ≤ num1 := (Nat.mul_le_mul_left D1 htle).trans (Nat.mul_div_le num1 D1)
    have hta : t + 1 ≤ a := by omega
    have hmulZ : ((rp : ℤ) - (s1 : ℤ)) * (t : ℤ) ≤ ((q : ℤ) - (s1 : ℤ)) * (d1 : ℤ) - ((a : ℤ) - 1) * (s1 : ℤ) := by
      have hZ : ((D1 * t : ℕ) : ℤ) ≤ (num1 : ℤ) := by exact_mod_cast hmul
      have hD1Z : (D1 : ℤ) = (rp : ℤ) - (s1 : ℤ) := Nat.cast_sub (by dsimp only [rp, s1, d1]; omega)
      have hqs1 : ((q - s1 : ℕ) : ℤ) = (q : ℤ) - (s1 : ℤ) := Nat.cast_sub (by dsimp only [s1, d1]; omega)
      have ha1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := Nat.cast_sub (by dsimp only [a, b]; omega)
      have hnum1Z : (num1 : ℤ) = ((q : ℤ) - (s1 : ℤ)) * (d1 : ℤ) - ((a : ℤ) - 1) * (s1 : ℤ) := by
        dsimp only [num1]; rw [Nat.cast_sub hnum1_pos, Nat.cast_mul, Nat.cast_mul, hqs1, ha1]
      rw [Nat.cast_mul, hD1Z, hnum1Z] at hZ; exact hZ
    have hgoalZ : (rp : ℤ) * (t : ℤ) + (d1 : ℤ) + ((a - (t + 1) : ℕ) : ℤ) * (s1 : ℤ) +
        ((s1 - 1 : ℕ) : ℤ) * (d1 : ℤ) ≤ (q : ℤ) * (d1 : ℤ) := by
      have hsub_a : ((a - (t + 1) : ℕ) : ℤ) = (a : ℤ) - ((t : ℤ) + 1) := by
        rw [Nat.cast_sub hta]; push_cast; rfl
      have hsub_s1 : ((s1 - 1 : ℕ) : ℤ) = (s1 : ℤ) - 1 := Nat.cast_sub (by dsimp only [s1, d1]; omega)
      rw [hsub_a, hsub_s1]
      linarith only [hmulZ]
    exact_mod_cast hgoalZ
  have hphi1_M0 : ∀ t < m2, rp * t + d1 ≤ q * d1 := by
    intro t ht
    have h1 : rp * t ≤ d1 * (q - d1) := (Nat.mul_le_mul_left rp (by omega : t ≤ m2)).trans (Nat.mul_div_le _ _)
    have h2 : d1 * (q - d1) + d1 ≤ q * d1 := by
      have : d1 * (q - d1) + d1 * d1 = q * d1 := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by dsimp only [d1]; omega), Nat.mul_comm]
      have : d1 ≤ d1 * d1 := Nat.le_mul_self d1
      omega
    omega
  have hphi1_cap : ∀ t < m2, s1 * d1 ≤ q * d1 - (rp * t + d1) := by
    intro t ht
    have h1 : rp * t ≤ d1 * (q - d1) := (Nat.mul_le_mul_left rp (by omega : t ≤ m2)).trans (Nat.mul_div_le _ _)
    have h2 : s1 * d1 + d1 = d1 * d1 := by
      have : s1 + 1 = d1 := by dsimp only [s1, d1]; omega
      calc s1 * d1 + d1 = (s1 + 1) * d1 := by ring
        _ = d1 * d1 := by rw [this]
    have h3 : d1 * (q - d1) + d1 * d1 = q * d1 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by dsimp only [d1]; omega), Nat.mul_comm]
    omega
  have hphi1_Aa : ∀ t < m2, (0 : ℤ) ≤ (s1 : ℤ) * ((s1 : ℤ) + 2 - (a : ℤ)) +
      ((q - 1 : ℕ) : ℤ) * (d1 : ℤ) - ((rp : ℤ) - (s1 : ℤ)) * (t : ℤ) := by
    intro t ht
    have h1 : (rp : ℤ) * (t : ℤ) ≤ (d1 : ℤ) * ((q : ℤ) - (d1 : ℤ)) := by
      have hn : rp * t ≤ d1 * (q - d1) := (Nat.mul_le_mul_left rp (by omega : t ≤ m2)).trans (Nat.mul_div_le _ _)
      have hZ : ((rp * t : ℕ) : ℤ) ≤ ((d1 * (q - d1) : ℕ) : ℤ) := by exact_mod_cast hn
      have hqd1 : ((q - d1 : ℕ) : ℤ) = (q : ℤ) - (d1 : ℤ) := Nat.cast_sub (by dsimp only [d1]; omega)
      rw [Nat.cast_mul, Nat.cast_mul, hqd1] at hZ; exact hZ
    have hs1Z : (s1 : ℤ) = (d1 : ℤ) - 1 := Nat.cast_sub (by dsimp only [d1]; omega)
    have hq1Z : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    have ha_hi : (a : ℤ) ≤ 2 * (d1 : ℤ) + 2 := by dsimp only [a, b, d1]; omega
    have hmul : (rp : ℤ) * ((s1 : ℤ) * ((s1 : ℤ) + 2 - (a : ℤ)) + ((q - 1 : ℕ) : ℤ) * (d1 : ℤ) -
        ((rp : ℤ) - (s1 : ℤ)) * (t : ℤ)) ≥ 0 := by
      have hid : (rp : ℤ) * ((s1 : ℤ) * ((s1 : ℤ) + 2 - (a : ℤ)) + ((q : ℤ) - 1) * (d1 : ℤ)) -
          ((rp : ℤ) - (s1 : ℤ)) * ((d1 : ℤ) * ((q : ℤ) - (d1 : ℤ))) =
          (s1 : ℤ) * ((d1 : ℤ) * ((q : ℤ) - (d1 : ℤ)) + (rp : ℤ) * (2 * (d1 : ℤ) + 1 - (a : ℤ))) := by
        rw [hs1Z]; ring
      have hsub_t : ((rp : ℤ) - (s1 : ℤ)) * ((rp : ℤ) * (t : ℤ)) ≤
          ((rp : ℤ) - (s1 : ℤ)) * ((d1 : ℤ) * ((q : ℤ) - (d1 : ℤ))) :=
        mul_le_mul_of_nonneg_left h1 (by dsimp only [rp, s1, d1]; omega)
      have hpos_inner : 0 ≤ (d1 : ℤ) * ((q : ℤ) - (d1 : ℤ)) + (rp : ℤ) * (2 * (d1 : ℤ) + 1 - (a : ℤ)) := by
        have hd1_lo : (q : ℤ) - 3 ≤ 4 * (d1 : ℤ) := by dsimp only [d1]; omega
        have hd1_hi : 4 * (d1 : ℤ) ≤ (q : ℤ) := by dsimp only [d1]; omega
        have hrpZ : (rp : ℤ) = (q : ℤ) + (Δ : ℤ) - 1 := by dsimp only [rp]; omega
        have hrp0 : (0 : ℤ) ≤ (rp : ℤ) := Nat.cast_nonneg rp
        have hq65Z : (65 : ℤ) ≤ (q : ℤ) := by omega
        have hlinZ : 57 + 4 * (Δ : ℤ) ≤ (q : ℤ) := by omega
        have hstep1 : -(rp : ℤ) ≤ (rp : ℤ) * (2 * (d1 : ℤ) + 1 - (a : ℤ)) := by
          nlinarith only [ha_hi, hrp0]
        nlinarith only [hstep1, hd1_lo, hd1_hi, hrpZ, hq65Z, hlinZ]
      have hs1_prod : 0 ≤ (s1 : ℤ) * ((d1 : ℤ) * ((q : ℤ) - (d1 : ℤ)) + (rp : ℤ) * (2 * (d1 : ℤ) + 1 - (a : ℤ))) :=
        mul_nonneg (Nat.cast_nonneg s1) hpos_inner
      have hid2 : (rp : ℤ) * ((s1 : ℤ) * ((s1 : ℤ) + 2 - (a : ℤ)) + ((q : ℤ) - 1) * (d1 : ℤ) -
            ((rp : ℤ) - (s1 : ℤ)) * (t : ℤ)) =
          (rp : ℤ) * ((s1 : ℤ) * ((s1 : ℤ) + 2 - (a : ℤ)) + ((q : ℤ) - 1) * (d1 : ℤ)) -
            ((rp : ℤ) - (s1 : ℤ)) * ((rp : ℤ) * (t : ℤ)) := by ring
      rw [hq1Z]; linarith
    exact nonneg_of_mul_nonneg_right hmul (by dsimp only [rp]; omega)
  have hqd_d2 : ((q : ℤ) - 2) * (2 * (q : ℤ) + 2) ≤ 9 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ) ^ 2) := by
    set r3 : ℤ := (q : ℤ) - 3 * (d2 : ℤ)
    have hr3 : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by dsimp only [r3, d2]; omega
    have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    have h1 : 9 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ) ^ 2) = 2 * (q : ℤ) ^ 2 - r3 * (q : ℤ) - r3 ^ 2 := by
      have h3d : 3 * (d2 : ℤ) = (q : ℤ) - r3 := by dsimp only [r3]; ring
      nlinarith only [h3d]
    rcases hr3 with h | h | h <;> rw [h] at h1 <;> nlinarith only [h1, hq0]
  have hphi2_rt : ∀ t < m2c, rp * t ≤ d2 * (q - d2) := by
    intro t ht
    have h1 : 11 * rp * t ≤ 2 * q * q := (Nat.mul_le_mul_left (11 * rp) (by omega : t ≤ m2c)).trans (Nat.mul_div_le _ _)
    have h1Z : 11 * (rp : ℤ) * (t : ℤ) ≤ 2 * (q : ℤ) ^ 2 := by
      have : ((11 * rp * t : ℕ) : ℤ) ≤ ((2 * q * q : ℕ) : ℤ) := by exact_mod_cast h1
      push_cast at this; linarith
    have h2Z : 18 * (q : ℤ) ^ 2 ≤ 11 * ((q : ℤ) - 2) * (2 * (q : ℤ) + 2) := by
      have hq65Z : (65 : ℤ) ≤ (q : ℤ) := by omega
      nlinarith only [hq65Z]
    have h3Z : 99 * ((rp : ℤ) * (t : ℤ)) ≤ 99 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ) ^ 2) := by linarith
    have h4Z : (rp : ℤ) * (t : ℤ) ≤ (d2 : ℤ) * ((q - d2 : ℕ) : ℤ) := by
      have hqd2 : ((q - d2 : ℕ) : ℤ) = (q : ℤ) - (d2 : ℤ) := Nat.cast_sub (by dsimp only [d2]; omega)
      rw [hqd2]
      have hid : (d2 : ℤ) * ((q : ℤ) - (d2 : ℤ)) = (q : ℤ) * (d2 : ℤ) - (d2 : ℤ) ^ 2 := by ring
      linarith only [h3Z, hid]
    exact_mod_cast h4Z
  have hphi2_M0 : ∀ t < m2c, rp * t + d2 ≤ q * d2 := by
    intro t ht
    have h1 := hphi2_rt t ht
    have h2 : d2 * (q - d2) + d2 * d2 = q * d2 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by dsimp only [d2]; omega), Nat.mul_comm]
    have h3 : d2 ≤ d2 * d2 := Nat.le_mul_self d2
    omega
  have hphi2_cap : ∀ t < m2c, (d2 - 1) * d2 ≤ q * d2 - (rp * t + d2) := by
    intro t ht
    have h1 := hphi2_rt t ht
    have h2 : (d2 - 1) * d2 + d2 = d2 * d2 := by
      have : d2 - 1 + 1 = d2 := by dsimp only [d2]; omega
      calc (d2 - 1) * d2 + d2 = (d2 - 1 + 1) * d2 := by ring
        _ = d2 * d2 := by rw [this]
    have h3 : d2 * (q - d2) + d2 * d2 = q * d2 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by dsimp only [d2]; omega), Nat.mul_comm]
    omega
  have hphi2_Aa : ∀ t < m2c, (0 : ℤ) ≤ ((d2 - 1 : ℕ) : ℤ) * (((d2 - 1 : ℕ) : ℤ) + 2 - (a : ℤ)) +
      ((q - 1 : ℕ) : ℤ) * (d2 : ℤ) - ((rp : ℤ) - ((d2 - 1 : ℕ) : ℤ)) * (t : ℤ) := by
    intro t ht
    have h1 : (rp : ℤ) * (t : ℤ) ≤ (d2 : ℤ) * ((q : ℤ) - (d2 : ℤ)) := by
      have hZ : ((rp * t : ℕ) : ℤ) ≤ ((d2 * (q - d2) : ℕ) : ℤ) := by exact_mod_cast hphi2_rt t ht
      have hqd2 : ((q - d2 : ℕ) : ℤ) = (q : ℤ) - (d2 : ℤ) := Nat.cast_sub (by dsimp only [d2]; omega)
      rw [Nat.cast_mul, Nat.cast_mul, hqd2] at hZ; exact hZ
    have hs2Z : ((d2 - 1 : ℕ) : ℤ) = (d2 : ℤ) - 1 := Nat.cast_sub (by dsimp only [d2]; omega)
    have hq1Z : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    have h2d2a : (0 : ℤ) ≤ 2 * (d2 : ℤ) + 1 - (a : ℤ) := by
      have : (q : ℤ) - 2 ≤ 3 * (d2 : ℤ) := by dsimp only [d2]; omega
      have : 2 * (a : ℤ) ≤ (q : ℤ) + 1 := by dsimp only [a, b]; omega
      omega
    have hprod_nn : (0 : ℤ) ≤ ((d2 : ℤ) - 1) * (2 * (d2 : ℤ) + 1 - (a : ℤ)) :=
      mul_nonneg (by dsimp only [d2]; omega) h2d2a
    have hst_nn : (0 : ℤ) ≤ ((d2 : ℤ) - 1) * (t : ℤ) := mul_nonneg (by dsimp only [d2]; omega) (Nat.cast_nonneg t)
    have hid : ((d2 : ℤ) - 1) * (((d2 : ℤ) - 1) + 2 - (a : ℤ)) + ((q : ℤ) - 1) * (d2 : ℤ) =
        (d2 : ℤ) * ((q : ℤ) - (d2 : ℤ)) + ((d2 : ℤ) - 1) * (2 * (d2 : ℤ) + 1 - (a : ℤ)) := by ring
    rw [hs2Z, hq1Z]; linarith
  have hX19 := phi_X19_bound_u (by omega : 39 ≤ q)
  have hrpeq : r - 1 = rp := rfl
  have hqΔp : q + Δ - 1 = rp := rfl
  have hY2_lb : (6 * (3 * (rp : ℤ) - (q : ℤ))) * ((d2 - 1 : ℕ) : ℤ) ≤
      (6 * (q : ℤ)) * (((r - 1 : ℕ) : ℤ) - ((d2 - 1 : ℕ) : ℤ)) := by
    have h := phi_Y_bound_u (q := q) (rp := r - 1) (by omega) (by dsimp only [r]; omega)
    rw [hrpeq] at h ⊢; exact h
  set X2 : ℤ := (q : ℤ) * (5 * (q : ℤ) + 19)
  set Y2 : ℤ := 6 * (3 * (rp : ℤ) - (q : ℤ))
  set f : ℕ → ℤ := fun j =>
    (gSuperDelta q Δ k b N.card e (pLinC r 1) [d1, d2] j : ℤ) -
      2 * ((pLinC r 1 (k - j + 1) : ℤ) - (N.card : ℤ))
  -- Step 3: Verify `2 * rp ≤ f k` for ALL `e`!
  have hfk_ge : 2 * ((r - 1 : ℕ) : ℤ) ≤
      (gSuperDelta q Δ k b N.card e (pLinC r 1) [d1, d2] k : ℤ) -
        2 * ((pLinC r 1 1 : ℤ) - (N.card : ℤ)) := by
    have hft0_d := fun d (hd : d ∈ [d1, d2]) => by
      have h := f_delta_ge_dp_pair (q := q) (Δ := Δ) (k := k) (b := b) (nCard := N.card)
        (e := e) (x := x) (d := d) (t := 0) (dTop := dTop) (ds := [d1, d2])
        hΔ1 hd (by omega) hdTop_le hNcard
      simp only [Nat.sub_zero, Nat.sub_self, Nat.zero_add, Nat.cast_zero, mul_zero, sub_zero] at h
      exact h
    by_cases hC_or : d2 ≤ e + 1 ∨ N.card + d2 ≤ r
    · have hft0 := hft0_d d2 (by simp)
      have hdp0 := dpMonoSubdiag_pLinC_pair_phi (q := q) (r := r) (c := 1) (d := d2) (a := a) (b := b) (t := 0)
        (X_n := X2) (Y_n := Y2) (D_xy := 6 * (q : ℤ))
        (by dsimp only [d2]; omega) (by dsimp only [r]; omega) (by dsimp only [d2]; omega)
        (by dsimp only [a, b]; omega) (by dsimp only [a, b]; omega) (by dsimp only [a, b]; omega) (by dsimp only [b]; omega)
        (by rw [hrpeq]; exact hphi2_M0 0 hm2c_ge1) (by rw [hrpeq]; exact hphi2_cap 0 hm2c_ge1)
        (by omega) (by rw [hrpeq]; exact hphi2_Aa 0 hm2c_ge1) hX19 hY2_lb
      simp only [Nat.cast_zero, mul_zero, sub_zero] at hdp0
      have hbillC := billDelta_C_le (q := q) (Δ := Δ) (d := d2) (e := e) (nCard := N.card) (x := x) (dTop := dTop)
        (by omega) hΔ1 (by dsimp only [d2]; omega) (by dsimp only [d2]; omega) hdTop_le he hC_or hNcard hNpos
      dsimp only at hbillC
      have haux := aux_fk_C hconeZ
      have hd2_lo : (q : ℤ) - 2 ≤ 3 * (d2 : ℤ) := by dsimp only [d2]; omega
      have hmul_d2 : 192 * (q : ℤ) ^ 2 * ((q : ℤ) - 1) * ((q : ℤ) - 2) ≤
          576 * (q : ℤ) ^ 2 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ)) := by
        have h := mul_le_mul_of_nonneg_left hd2_lo
          (mul_nonneg (by positivity) (by omega) : (0 : ℤ) ≤ 192 * (q : ℤ) ^ 2 * ((q : ℤ) - 1))
        have hid : 192 * (q : ℤ) ^ 2 * ((q : ℤ) - 1) * (3 * (d2 : ℤ)) =
            576 * (q : ℤ) ^ 2 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ)) := by ring
        linarith only [h, hid]
      have hmul_ft := mul_le_mul_of_nonneg_left hft0 (by positivity : (0 : ℤ) ≤ 288 * (q : ℤ) ^ 2)
      have hmul_bC := mul_le_mul_of_nonneg_left hbillC (by positivity : (0 : ℤ) ≤ 288 * (q : ℤ))
      have hrpZ : ((r - 1 : ℕ) : ℤ) = (q : ℤ) + (Δ : ℤ) - 1 := by dsimp only [r]; omega
      have hmul_res : 288 * (q : ℤ) ^ 2 * (2 * ((r - 1 : ℕ) : ℤ)) ≤
          288 * (q : ℤ) ^ 2 * ((gSuperDelta q Δ k b N.card e (pLinC r 1) [d1, d2] k : ℤ) -
            2 * ((pLinC r 1 1 : ℤ) - (N.card : ℤ))) := by
        rw [hrpZ]; push_cast at hmul_bC; dsimp only [r, a, X2] at hdp0 ⊢
        set Sdp : ℤ := (dpMonoSubdiag q (q + Δ) d2 (q - b) (pLinC (q + Δ) 1) 0 : ℤ) +
          (dpMonoSubdiag q (q + Δ) d2 b (pLinC (q + Δ) 1) 0 : ℤ)
        have hid_dp : 8 * (6 * (q : ℤ)) ^ 2 * (2 * (q : ℤ) * (d2 : ℤ)) - 4 * ((q : ℤ) * (5 * (q : ℤ) + 19)) ^ 2 - (6 * (q : ℤ)) ^ 2 =
            576 * (q : ℤ) ^ 2 * ((q : ℤ) * (d2 : ℤ)) - 4 * ((q : ℤ) * (5 * (q : ℤ) + 19)) ^ 2 - 36 * (q : ℤ) ^ 2 := by ring
        have hid_dpR : 8 * (6 * (q : ℤ)) ^ 2 * Sdp = 288 * (q : ℤ) ^ 2 * Sdp := by ring
        have hid_ft : 288 * (q : ℤ) ^ 2 * (Sdp - 2 - 2 * ((billDelta q Δ e N.card d2 : ℤ) + (x : ℤ) - (e : ℤ))) =
            288 * (q : ℤ) ^ 2 * Sdp - 576 * (q : ℤ) ^ 2 -
              288 * (q : ℤ) * (2 * (q : ℤ) * ((billDelta q Δ e N.card d2 : ℤ) + (x : ℤ) - (e : ℤ))) := by ring
        have hid_bC : 288 * (q : ℤ) * (2 * (q : ℤ) * (d2 : ℤ) + (4 * ((q : ℤ) + (Δ : ℤ)) ^ 2 - 4 * ((q : ℤ) + (Δ : ℤ)) + 1 - (q : ℤ) ^ 2)) =
            576 * (q : ℤ) ^ 2 * (d2 : ℤ) + 288 * (q : ℤ) * (4 * ((q : ℤ) + (Δ : ℤ)) ^ 2 - 4 * ((q : ℤ) + (Δ : ℤ)) + 1 - (q : ℤ) ^ 2) := by ring
        have hid_d2 : 576 * (q : ℤ) ^ 2 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ)) =
            576 * (q : ℤ) ^ 2 * ((q : ℤ) * (d2 : ℤ)) - 576 * (q : ℤ) ^ 2 * (d2 : ℤ) := by ring
        have hid_g : 288 * (q : ℤ) ^ 2 * (2 * ((q : ℤ) + (Δ : ℤ) - 1)) = 576 * (q : ℤ) ^ 2 * ((q : ℤ) + (Δ : ℤ) - 1) := by ring
        linarith
      exact le_of_mul_le_mul_left hmul_res
        (mul_pos (by omega) (sq_pos_of_pos (by omega : (0 : ℤ) < (q : ℤ))))
    · push Not at hC_or
      by_cases hB2 : d1 ≤ e + 1
      · have hft0 := hft0_d d2 (by simp)
        have hdp0 := dpMonoSubdiag_pLinC_pair_phi (q := q) (r := r) (c := 1) (d := d2) (a := a) (b := b) (t := 0)
          (X_n := X2) (Y_n := Y2) (D_xy := 6 * (q : ℤ))
          (by dsimp only [d2]; omega) (by dsimp only [r]; omega) (by dsimp only [d2]; omega)
          (by dsimp only [a, b]; omega) (by dsimp only [a, b]; omega) (by dsimp only [a, b]; omega) (by dsimp only [b]; omega)
          (by rw [hrpeq]; exact hphi2_M0 0 hm2c_ge1) (by rw [hrpeq]; exact hphi2_cap 0 hm2c_ge1)
          (by omega) (by rw [hrpeq]; exact hphi2_Aa 0 hm2c_ge1) hX19 hY2_lb
        simp only [Nat.cast_zero, mul_zero, sub_zero] at hdp0
        have hbillB := billDelta_B_le (q := q) (Δ := Δ) (d := d2) (e := e) (nCard := N.card) (x := x) (dTop := dTop)
          (by dsimp only [d1] at hB2; omega) (by omega) hdTop_le hNcard hC_or.2
          (by dsimp only [d2] at hC_or; dsimp only [r] at hNcard; omega)
        have haux := aux_fk_B2 hconeZ
        have hmul_qd := mul_le_mul_of_nonneg_left hqd_d2 (by positivity : (0 : ℤ) ≤ 64 * (q : ℤ) ^ 2)
        have hmul_ft := mul_le_mul_of_nonneg_left hft0 (by positivity : (0 : ℤ) ≤ 288 * (q : ℤ) ^ 2)
        have hmul_bB := mul_le_mul_of_nonneg_left hbillB (by positivity : (0 : ℤ) ≤ 576 * (q : ℤ) ^ 2)
        have he2_nn : (0 : ℤ) ≤ 576 * (q : ℤ) ^ 2 * (e : ℤ) ^ 2 := by positivity
        have hrpZ : ((r - 1 : ℕ) : ℤ) = (q : ℤ) + (Δ : ℤ) - 1 := by dsimp only [r]; omega
        have hmul_res : 288 * (q : ℤ) ^ 2 * (2 * ((r - 1 : ℕ) : ℤ)) ≤
            288 * (q : ℤ) ^ 2 * ((gSuperDelta q Δ k b N.card e (pLinC r 1) [d1, d2] k : ℤ) -
              2 * ((pLinC r 1 1 : ℤ) - (N.card : ℤ))) := by
          rw [hrpZ]; dsimp only [r, a, X2] at hdp0 ⊢
          set Sdp : ℤ := (dpMonoSubdiag q (q + Δ) d2 (q - b) (pLinC (q + Δ) 1) 0 : ℤ) +
            (dpMonoSubdiag q (q + Δ) d2 b (pLinC (q + Δ) 1) 0 : ℤ)
          have hid_dp : 8 * (6 * (q : ℤ)) ^ 2 * (2 * (q : ℤ) * (d2 : ℤ)) - 4 * ((q : ℤ) * (5 * (q : ℤ) + 19)) ^ 2 - (6 * (q : ℤ)) ^ 2 =
              576 * (q : ℤ) ^ 2 * ((q : ℤ) * (d2 : ℤ)) - 4 * ((q : ℤ) * (5 * (q : ℤ) + 19)) ^ 2 - 36 * (q : ℤ) ^ 2 := by ring
          have hid_dpR : 8 * (6 * (q : ℤ)) ^ 2 * Sdp = 288 * (q : ℤ) ^ 2 * Sdp := by ring
          have hid_ft : 288 * (q : ℤ) ^ 2 * (Sdp - 2 - 2 * ((billDelta q Δ e N.card d2 : ℤ) + (x : ℤ) - (e : ℤ))) =
              288 * (q : ℤ) ^ 2 * Sdp - 576 * (q : ℤ) ^ 2 -
                576 * (q : ℤ) ^ 2 * ((billDelta q Δ e N.card d2 : ℤ) + (x : ℤ) - (e : ℤ)) := by ring
          have hid_bB : 576 * (q : ℤ) ^ 2 * ((d2 : ℤ) ^ 2 - (e : ℤ) ^ 2 + (Δ : ℤ)) =
              576 * (q : ℤ) ^ 2 * (d2 : ℤ) ^ 2 - 576 * (q : ℤ) ^ 2 * (e : ℤ) ^ 2 + 576 * (q : ℤ) ^ 2 * (Δ : ℤ) := by ring
          have hid_qd : 64 * (q : ℤ) ^ 2 * (9 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ) ^ 2)) =
              576 * (q : ℤ) ^ 2 * ((q : ℤ) * (d2 : ℤ)) - 576 * (q : ℤ) ^ 2 * (d2 : ℤ) ^ 2 := by ring
          have hid_qdL : 64 * (q : ℤ) ^ 2 * (((q : ℤ) - 2) * (2 * (q : ℤ) + 2)) =
              64 * (q : ℤ) ^ 2 * ((q : ℤ) - 2) * (2 * (q : ℤ) + 2) := by ring
          have hid_1D : 576 * (q : ℤ) ^ 2 * (1 + (Δ : ℤ)) = 576 * (q : ℤ) ^ 2 + 576 * (q : ℤ) ^ 2 * (Δ : ℤ) := by ring
          have hid_g : 288 * (q : ℤ) ^ 2 * (2 * ((q : ℤ) + (Δ : ℤ) - 1)) = 576 * (q : ℤ) ^ 2 * ((q : ℤ) + (Δ : ℤ) - 1) := by ring
          linarith
        exact le_of_mul_le_mul_left hmul_res
          (mul_pos (by omega) (sq_pos_of_pos (by omega : (0 : ℤ) < (q : ℤ))))
      · have hft0 := hft0_d d1 (by simp)
        have hdp0 := dpMonoSubdiag_pLinC_pair_stage1 (q := q) (r := r) (c := 1) (d := d1) (a := a) (b := b) (t := 0)
          (by dsimp only [r]; omega) (by dsimp only [d1]; omega) (by dsimp only [r, d1]; omega)
          (by dsimp only [a, b]; omega) (by dsimp only [a, b]; omega) (by dsimp only [b]; omega)
          (by rw [hrpeq]; exact hs1_cap 0 (Nat.succ_pos _))
        simp only [Nat.cast_zero, mul_zero, add_zero] at hdp0
        have hbill_le : (billDelta q Δ e N.card d1 : ℤ) + (x : ℤ) - (e : ℤ) ≤
            (d1 : ℤ) ^ 2 + ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) := by
          by_cases hsm1 : N.card + d1 ≤ r
          · have hsm := billDelta_smallN_le (q := q) (Δ := Δ) (d := d1) (e := e) (nCard := N.card)
              (x := x) (dTop := dTop) (by dsimp only [d1]; omega) (by dsimp only [d1]; omega)
              hdTop_le hNcard hNpos hsm1
            have hd1sq : (d1 : ℤ) + ((q + Δ : ℕ) : ℤ) - 1 ≤ (d1 : ℤ) ^ 2 := by
              have hq4 : (q : ℤ) - 3 ≤ 4 * (d1 : ℤ) := by dsimp only [d1]; omega
              have hd16 : (d1 : ℤ) ≥ 16 := by dsimp only [d1]; omega
              have hDd1 : (Δ : ℤ) ≤ (d1 : ℤ) := by dsimp only [d1]; omega
              push_cast; nlinarith only [hq4, hd16, hDd1]
            have htri_nn : (0 : ℤ) ≤ ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) := Nat.cast_nonneg _
            linarith
          · rcases Nat.eq_zero_or_pos e with he0 | hepos
            · have h0 := billDelta_e0_le (q := q) (Δ := Δ) (d := d1) (nCard := N.card) (x := x) (dTop := dTop)
                (by dsimp only [d1]; omega) hdTop_le (by rw [he0, Nat.add_zero] at hNcard; exact hNcard) (by omega)
              rw [he0]; simp only [Nat.cast_zero, sub_zero]; exact h0
            · have hB := billDelta_B_le (q := q) (Δ := Δ) (d := d1) (e := e) (nCard := N.card) (x := x) (dTop := dTop)
                hepos (by omega) hdTop_le hNcard (by omega) (by dsimp only [d1] at hB2; dsimp only [r] at hNcard; omega)
              have hDtri : (Δ : ℤ) ≤ ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) := by
                have h2t := two_mul_tri Δ; have h2le : 2 * Δ ≤ Δ * (Δ + 1) := by nlinarith only [hΔ1]
                omega
              have he2_nn : (0 : ℤ) ≤ (e : ℤ) ^ 2 := by positivity
              linarith
        have hquad_d1 : (q : ℤ) ^ 2 - 9 ≤ 8 * ((q : ℤ) * (d1 : ℤ) - 2 * (d1 : ℤ) ^ 2) := by
          set r4 : ℤ := (q : ℤ) - 4 * (d1 : ℤ)
          have hr4 : r4 = 0 ∨ r4 = 1 ∨ r4 = 2 ∨ r4 = 3 := by dsimp only [r4, d1]; omega
          have hid : 8 * ((q : ℤ) * (d1 : ℤ) - 2 * (d1 : ℤ) ^ 2) = (q : ℤ) ^ 2 - r4 ^ 2 := by
            have h4d : 4 * (d1 : ℤ) = (q : ℤ) - r4 := by dsimp only [r4]; ring
            nlinarith only [h4d]
          rcases hr4 with h | h | h | h <;> rw [h] at hid <;> linarith only [hid]
        have htri2 : 2 * ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) = (Δ : ℤ) * ((Δ : ℤ) + 1) := by
          have := two_mul_tri Δ; exact_mod_cast this
        have haux := aux_fk_B hconeZ
        have hrpZ : ((r - 1 : ℕ) : ℤ) = (q : ℤ) + (Δ : ℤ) - 1 := by dsimp only [r]; omega
        have hs1Z : ((d1 - 1 : ℕ) : ℤ) = (d1 : ℤ) - 1 := Nat.cast_sub (by dsimp only [d1]; omega)
        rw [hrpZ]; dsimp only [r, a] at hdp0 ⊢; push_cast [hs1Z] at hdp0
        have hid_q : (q : ℤ) * ((d1 : ℤ) - 1) = (q : ℤ) * (d1 : ℤ) - (q : ℤ) := by ring
        linarith
  -- Step 4: Main 4-way split on `e` & `N.card`!
  by_cases hC_or : d2 ≤ e + 1 ∨ N.card + d2 ≤ r
  · -- ==================== CASE C (`d2 ≤ e + 1 ∨ N.card + d2 ≤ r`, `r3`-free & `r4`-free!) ====================
    have hmaster := rootStratDelta_master_sum (m := m2c) (dTop := dTop) (e := e) (x := x)
      (by omega) hΔq free reg hk2 h2k hm2ck hshift hdTop_le he sub disj stepL low
      (fun s hs1 hsk => hIH s hs1 (by omega)) noMinFan hUcard hNcard hNpos hnq hsafe_or hshort hfk_ge
    dsimp only at hmaster
    set base288_C : ℤ := 192 * (q : ℤ) ^ 2 * ((q : ℤ) - 1) * ((q : ℤ) - 2) - 576 * (q : ℤ) ^ 2 -
      288 * (q : ℤ) * (4 * (r : ℤ) ^ 2 - 4 * (r : ℤ) + 1 - (q : ℤ) ^ 2) - 36 * (q : ℤ) ^ 2
    have hpt_C : ∀ t ∈ Ico 0 m2c,
        base288_C - 576 * (q : ℤ) ^ 2 * (rp : ℤ) * (t : ℤ) - 4 * (X2 - Y2 * (t : ℤ)) ^ 2 ≤
          288 * (q : ℤ) ^ 2 * f (k - t) := by
      intro t ht
      have htm : t < m2c := (mem_Ico.mp ht).2
      have hft := f_delta_ge_dp_pair (q := q) (Δ := Δ) (k := k) (b := b) (nCard := N.card)
        (e := e) (x := x) (d := d2) (t := t) (dTop := dTop) (ds := [d1, d2])
        hΔ1 (by simp) (by omega) hdTop_le hNcard
      have hdp := dpMonoSubdiag_pLinC_pair_phi (q := q) (r := r) (c := 1) (d := d2) (a := a) (b := b) (t := t)
        (X_n := X2) (Y_n := Y2) (D_xy := 6 * (q : ℤ))
        (by dsimp only [d2]; omega) (by dsimp only [r]; omega) (by dsimp only [d2]; omega)
        (by dsimp only [a, b]; omega) (by dsimp only [a, b]; omega) (by dsimp only [a, b]; omega) (by omega)
        (by rw [hrpeq]; exact hphi2_M0 t htm) (by rw [hrpeq]; exact hphi2_cap t htm)
        (by omega) (by rw [hrpeq]; exact hphi2_Aa t htm) hX19 hY2_lb
      have hbillC := billDelta_C_le (q := q) (Δ := Δ) (d := d2) (e := e) (nCard := N.card) (x := x) (dTop := dTop)
        (by omega) hΔ1 (by dsimp only [d2]; omega) (by dsimp only [d2]; omega) hdTop_le he hC_or hNcard hNpos
      dsimp only at hbillC
      have hd2_lo : (q : ℤ) - 2 ≤ 3 * (d2 : ℤ) := by dsimp only [d2]; omega
      have hmul_d2 : 192 * (q : ℤ) ^ 2 * ((q : ℤ) - 1) * ((q : ℤ) - 2) ≤
          576 * (q : ℤ) ^ 2 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ)) := by
        have h := mul_le_mul_of_nonneg_left hd2_lo
          (mul_nonneg (by positivity) (by omega) : (0 : ℤ) ≤ 192 * (q : ℤ) ^ 2 * ((q : ℤ) - 1))
        have hid : 192 * (q : ℤ) ^ 2 * ((q : ℤ) - 1) * (3 * (d2 : ℤ)) =
            576 * (q : ℤ) ^ 2 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ)) := by ring
        linarith only [h, hid]
      have hmul_ft := mul_le_mul_of_nonneg_left hft (by positivity : (0 : ℤ) ≤ 288 * (q : ℤ) ^ 2)
      have hmul_bC := mul_le_mul_of_nonneg_left hbillC (by positivity : (0 : ℤ) ≤ 288 * (q : ℤ))
      rw [hqΔp] at hmul_ft
      dsimp only [r, a] at hdp; dsimp only [f, base288_C, r] at ⊢
      set Sdp : ℤ := (dpMonoSubdiag q (q + Δ) d2 (q - b) (pLinC (q + Δ) 1) t : ℤ) +
        (dpMonoSubdiag q (q + Δ) d2 b (pLinC (q + Δ) 1) t : ℤ)
      have hid_dp : 8 * (6 * (q : ℤ)) ^ 2 * (2 * (q : ℤ) * (d2 : ℤ)) - 4 * (X2 - Y2 * (t : ℤ)) ^ 2 - (6 * (q : ℤ)) ^ 2 =
          576 * (q : ℤ) ^ 2 * ((q : ℤ) * (d2 : ℤ)) - 4 * (X2 - Y2 * (t : ℤ)) ^ 2 - 36 * (q : ℤ) ^ 2 := by ring
      have hid_dpR : 8 * (6 * (q : ℤ)) ^ 2 * Sdp = 288 * (q : ℤ) ^ 2 * Sdp := by ring
      have hid_ft : 288 * (q : ℤ) ^ 2 * (Sdp - 2 * (rp : ℤ) * (t : ℤ) - 2 - 2 * ((billDelta q Δ e N.card d2 : ℤ) + (x : ℤ) - (e : ℤ))) =
          288 * (q : ℤ) ^ 2 * Sdp - 576 * (q : ℤ) ^ 2 * (rp : ℤ) * (t : ℤ) - 576 * (q : ℤ) ^ 2 -
            288 * (q : ℤ) * (2 * (q : ℤ) * ((billDelta q Δ e N.card d2 : ℤ) + (x : ℤ) - (e : ℤ))) := by ring
      have hid_bC : 288 * (q : ℤ) * (2 * (q : ℤ) * (d2 : ℤ) +
            (4 * ((q + Δ : ℕ) : ℤ) ^ 2 - 4 * ((q + Δ : ℕ) : ℤ) + 1 - (q : ℤ) ^ 2)) =
          576 * (q : ℤ) ^ 2 * (d2 : ℤ) +
            288 * (q : ℤ) * (4 * ((q + Δ : ℕ) : ℤ) ^ 2 - 4 * ((q + Δ : ℕ) : ℤ) + 1 - (q : ℤ) ^ 2) := by ring
      have hid_d2 : 576 * (q : ℤ) ^ 2 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ)) =
          576 * (q : ℤ) ^ 2 * ((q : ℤ) * (d2 : ℤ)) - 576 * (q : ℤ) ^ 2 * (d2 : ℤ) := by ring
      linarith
    have hsum := sum_Ico_phi288_lower_u (Nat.zero_le m2c) hpt_C
    rw [Nat.Ico_zero_eq_range] at hsum
    have hrhs_C : 4 * ((r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2 + 2 * (e : ℤ))) ≤
        (r : ℤ) * ((q : ℤ) - 2) * (6 * (r : ℤ) + (q : ℤ) - 10) := by
      have h2kZ : 2 * (k : ℤ) ≤ (q : ℤ) - 2 := by omega
      have heZ : (e : ℤ) ≤ (r : ℤ) - 1 := by omega
      have h1 : 2 * ((r : ℤ) + (k : ℤ) - 2 + 2 * (e : ℤ)) ≤ 6 * (r : ℤ) + (q : ℤ) - 10 := by linarith
      have h2 : 2 * ((r : ℤ) * (k : ℤ)) ≤ (r : ℤ) * ((q : ℤ) - 2) := by
        have h := mul_le_mul_of_nonneg_left h2kZ (Nat.cast_nonneg r)
        have hid : (r : ℤ) * (2 * (k : ℤ)) = 2 * ((r : ℤ) * (k : ℤ)) := by ring
        linarith
      have hprod := mul_le_mul h2 h1 (by dsimp only [r]; omega) (mul_nonneg (Nat.cast_nonneg r) (by omega))
      have hid : 2 * ((r : ℤ) * (k : ℤ)) * (2 * ((r : ℤ) + (k : ℤ) - 2 + 2 * (e : ℤ))) =
          4 * ((r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2 + 2 * (e : ℤ))) := by ring
      linarith
    have hm2c_loZ : 2 * (q : ℤ) ^ 2 - 11 * ((q : ℤ) + (Δ : ℤ) - 1) ≤ 11 * ((q : ℤ) + (Δ : ℤ) - 1) * (m2c : ℤ) := by
      have := Nat.lt_mul_div_succ (2 * q * q) (by dsimp only [rp]; omega : 0 < 11 * rp)
      have hmul : (11 * rp) * (m2c + 1) = 11 * rp * m2c + 11 * rp := by ring
      have hZ : ((2 * q * q : ℕ) : ℤ) < ((11 * rp * m2c + 11 * rp : ℕ) : ℤ) := by
        dsimp only [m2c] at this ⊢; exact_mod_cast (by omega : 2 * q * q < 11 * rp * m2c + 11 * rp)
      have hrpZ : (rp : ℤ) = (q : ℤ) + (Δ : ℤ) - 1 := by dsimp only [rp]; omega
      push_cast [hrpZ] at hZ; linarith
    have hm2c_hiZ : 11 * ((q : ℤ) + (Δ : ℤ) - 1) * (m2c : ℤ) ≤ 2 * (q : ℤ) ^ 2 := by
      have h := Nat.mul_div_le (2 * q * q) (11 * rp)
      have hZ : ((11 * rp * m2c : ℕ) : ℤ) ≤ ((2 * q * q : ℕ) : ℤ) := by dsimp only [m2c]; exact_mod_cast h
      have hrpZ : (rp : ℤ) = (q : ℤ) + (Δ : ℤ) - 1 := by dsimp only [rp]; omega
      push_cast [hrpZ] at hZ; linarith
    have hcert := certC hconeZ hm2c_loZ hm2c_hiZ
    dsimp only at hcert
    have hmul_sum := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℤ) ≤ 4 * (rp : ℤ))
    have hmul_mas := mul_le_mul_of_nonneg_left hmaster (by positivity : (0 : ℤ) ≤ 4 * 1728 * (q : ℤ) ^ 2)
    have hmul_rhs := mul_le_mul_of_nonneg_left hrhs_C (by positivity : (0 : ℤ) ≤ 1728 * (q : ℤ) ^ 2)
    have hrpZ : (rp : ℤ) = (q : ℤ) + (Δ : ℤ) - 1 := by dsimp only [rp]; omega
    have hrZ : (r : ℤ) = (q : ℤ) + (Δ : ℤ) := by dsimp only [r]; omega
    rw [hrpeq] at hmul_mas
    have hmatch : 1728 * (q : ℤ) ^ 2 * ((r : ℤ) * ((q : ℤ) - 2) * (6 * (r : ℤ) + (q : ℤ) - 10)) <
        4 * (rp : ℤ) * (6 * ((m2c : ℤ) - (0 : ℕ)) * base288_C -
          1728 * (q : ℤ) ^ 2 * (rp : ℤ) * ((m2c : ℤ) * ((m2c : ℤ) - 1) - (0 : ℕ) * ((0 : ℕ) - 1)) -
          (24 * X2 ^ 2 * ((m2c : ℤ) - (0 : ℕ)) -
            24 * X2 * Y2 * ((m2c : ℤ) * ((m2c : ℤ) - 1) - (0 : ℕ) * ((0 : ℕ) - 1)) +
            4 * Y2 ^ 2 * ((m2c : ℤ) * ((m2c : ℤ) - 1) * (2 * (m2c : ℤ) - 1) -
              (0 : ℕ) * ((0 : ℕ) - 1) * (2 * (0 : ℕ) - 1)))) := by
      have h1 : 1728 * (q : ℤ) ^ 2 * ((r : ℤ) * ((q : ℤ) - 2) * (6 * (r : ℤ) + (q : ℤ) - 10)) =
          1728 * (q : ℤ) ^ 2 * ((q : ℤ) + (Δ : ℤ)) * ((q : ℤ) - 2) * (6 * ((q : ℤ) + (Δ : ℤ)) + (q : ℤ) - 10) := by
        rw [hrZ]; ring
      have h2 : 4 * (rp : ℤ) * (6 * ((m2c : ℤ) - (0 : ℕ)) * base288_C -
          1728 * (q : ℤ) ^ 2 * (rp : ℤ) * ((m2c : ℤ) * ((m2c : ℤ) - 1) - (0 : ℕ) * ((0 : ℕ) - 1)) -
          (24 * X2 ^ 2 * ((m2c : ℤ) - (0 : ℕ)) -
            24 * X2 * Y2 * ((m2c : ℤ) * ((m2c : ℤ) - 1) - (0 : ℕ) * ((0 : ℕ) - 1)) +
            4 * Y2 ^ 2 * ((m2c : ℤ) * ((m2c : ℤ) - 1) * (2 * (m2c : ℤ) - 1) -
              (0 : ℕ) * ((0 : ℕ) - 1) * (2 * (0 : ℕ) - 1)))) =
          4 * ((q : ℤ) + (Δ : ℤ) - 1) * (6 * (m2c : ℤ) * (192 * (q : ℤ) ^ 2 * ((q : ℤ) - 1) * ((q : ℤ) - 2) - 576 * (q : ℤ) ^ 2 -
            288 * (q : ℤ) * (4 * ((q : ℤ) + (Δ : ℤ)) ^ 2 - 4 * ((q : ℤ) + (Δ : ℤ)) + 1 - (q : ℤ) ^ 2) - 36 * (q : ℤ) ^ 2) -
            1728 * (q : ℤ) ^ 2 * ((q : ℤ) + (Δ : ℤ) - 1) * ((m2c : ℤ) * ((m2c : ℤ) - 1)) -
            (24 * ((q : ℤ) * (5 * (q : ℤ) + 19)) ^ 2 * (m2c : ℤ) -
              24 * ((q : ℤ) * (5 * (q : ℤ) + 19)) * (6 * (3 * ((q : ℤ) + (Δ : ℤ) - 1) - (q : ℤ))) * ((m2c : ℤ) * ((m2c : ℤ) - 1)) +
              4 * (6 * (3 * ((q : ℤ) + (Δ : ℤ) - 1) - (q : ℤ))) ^ 2 * ((m2c : ℤ) * ((m2c : ℤ) - 1) * (2 * (m2c : ℤ) - 1)))) := by
        dsimp only [base288_C, X2, Y2]; rw [hrZ, hrpZ]; push_cast; ring
      rw [h1, h2]; exact hcert
    have hid_s : 4 * (rp : ℤ) * (1728 * (q : ℤ) ^ 2 * ∑ t ∈ range m2c, f (k - t)) =
        4 * 1728 * (q : ℤ) ^ 2 * ((rp : ℤ) * ∑ t ∈ range m2c, f (k - t)) := by ring
    have hid_r : 4 * 1728 * (q : ℤ) ^ 2 * ((r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2 + 2 * (e : ℤ))) =
        1728 * (q : ℤ) ^ 2 * (4 * ((r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2 + 2 * (e : ℤ)))) := by ring
    linarith
  · push Not at hC_or
    by_cases hB2 : d1 ≤ e + 1
    · -- ==================== CASE B2 (`d1 - 1 ≤ e ≤ d2 - 2`, `r < N.card + d2`, `r3`-free & `r4`-free!) ====================
      have hmaster := rootStratDelta_master_sum (m := m2c) (dTop := dTop) (e := e) (x := x)
        (by omega) hΔq free reg hk2 h2k hm2ck hshift hdTop_le he sub disj stepL low
        (fun s hs1 hsk => hIH s hs1 (by omega)) noMinFan hUcard hNcard hNpos hnq hsafe_or hshort hfk_ge
      dsimp only at hmaster
      set base288_B2 : ℤ := 64 * (q : ℤ) ^ 2 * ((q : ℤ) - 2) * (2 * (q : ℤ) + 2) -
        576 * (q : ℤ) ^ 2 * (1 + (Δ : ℤ)) - 36 * (q : ℤ) ^ 2
      have hpt_B2 : ∀ t ∈ Ico 0 m2c,
          base288_B2 - 576 * (q : ℤ) ^ 2 * (rp : ℤ) * (t : ℤ) - 4 * (X2 - Y2 * (t : ℤ)) ^ 2 ≤
            288 * (q : ℤ) ^ 2 * (f (k - t) - 2 * (e : ℤ) ^ 2) := by
        intro t ht
        have htm : t < m2c := (mem_Ico.mp ht).2
        have hft := f_delta_ge_dp_pair (q := q) (Δ := Δ) (k := k) (b := b) (nCard := N.card)
          (e := e) (x := x) (d := d2) (t := t) (dTop := dTop) (ds := [d1, d2])
          hΔ1 (by simp) (by omega) hdTop_le hNcard
        have hdp := dpMonoSubdiag_pLinC_pair_phi (q := q) (r := r) (c := 1) (d := d2) (a := a) (b := b) (t := t)
          (X_n := X2) (Y_n := Y2) (D_xy := 6 * (q : ℤ))
          (by dsimp only [d2]; omega) (by dsimp only [r]; omega) (by dsimp only [d2]; omega)
          (by dsimp only [a, b]; omega) (by dsimp only [a, b]; omega) (by dsimp only [a, b]; omega) (by omega)
          (by rw [hrpeq]; exact hphi2_M0 t htm) (by rw [hrpeq]; exact hphi2_cap t htm)
          (by omega) (by rw [hrpeq]; exact hphi2_Aa t htm) hX19 hY2_lb
        have hbillB := billDelta_B_le (q := q) (Δ := Δ) (d := d2) (e := e) (nCard := N.card) (x := x) (dTop := dTop)
          (by dsimp only [d1] at hB2; omega) (by omega) hdTop_le hNcard hC_or.2
          (by dsimp only [d2] at hC_or; dsimp only [r] at hNcard; omega)
        have hmul_qd := mul_le_mul_of_nonneg_left hqd_d2 (by positivity : (0 : ℤ) ≤ 64 * (q : ℤ) ^ 2)
        have hmul_ft := mul_le_mul_of_nonneg_left hft (by positivity : (0 : ℤ) ≤ 288 * (q : ℤ) ^ 2)
        have hmul_bB := mul_le_mul_of_nonneg_left hbillB (by positivity : (0 : ℤ) ≤ 576 * (q : ℤ) ^ 2)
        rw [hqΔp] at hmul_ft
        dsimp only [r, a] at hdp; dsimp only [f, base288_B2, r] at ⊢
        set Sdp : ℤ := (dpMonoSubdiag q (q + Δ) d2 (q - b) (pLinC (q + Δ) 1) t : ℤ) +
          (dpMonoSubdiag q (q + Δ) d2 b (pLinC (q + Δ) 1) t : ℤ)
        have hid_dp : 8 * (6 * (q : ℤ)) ^ 2 * (2 * (q : ℤ) * (d2 : ℤ)) - 4 * (X2 - Y2 * (t : ℤ)) ^ 2 - (6 * (q : ℤ)) ^ 2 =
            576 * (q : ℤ) ^ 2 * ((q : ℤ) * (d2 : ℤ)) - 4 * (X2 - Y2 * (t : ℤ)) ^ 2 - 36 * (q : ℤ) ^ 2 := by ring
        have hid_dpR : 8 * (6 * (q : ℤ)) ^ 2 * Sdp = 288 * (q : ℤ) ^ 2 * Sdp := by ring
        have hid_ft : 288 * (q : ℤ) ^ 2 * (Sdp - 2 * (rp : ℤ) * (t : ℤ) - 2 - 2 * ((billDelta q Δ e N.card d2 : ℤ) + (x : ℤ) - (e : ℤ))) =
            288 * (q : ℤ) ^ 2 * Sdp - 576 * (q : ℤ) ^ 2 * (rp : ℤ) * (t : ℤ) - 576 * (q : ℤ) ^ 2 -
              576 * (q : ℤ) ^ 2 * ((billDelta q Δ e N.card d2 : ℤ) + (x : ℤ) - (e : ℤ)) := by ring
        have hid_bB : 576 * (q : ℤ) ^ 2 * ((d2 : ℤ) ^ 2 - (e : ℤ) ^ 2 + (Δ : ℤ)) =
            576 * (q : ℤ) ^ 2 * (d2 : ℤ) ^ 2 - 576 * (q : ℤ) ^ 2 * (e : ℤ) ^ 2 + 576 * (q : ℤ) ^ 2 * (Δ : ℤ) := by ring
        have hid_qd : 64 * (q : ℤ) ^ 2 * (9 * ((q : ℤ) * (d2 : ℤ) - (d2 : ℤ) ^ 2)) =
            576 * (q : ℤ) ^ 2 * ((q : ℤ) * (d2 : ℤ)) - 576 * (q : ℤ) ^ 2 * (d2 : ℤ) ^ 2 := by ring
        have hid_qdL : 64 * (q : ℤ) ^ 2 * (((q : ℤ) - 2) * (2 * (q : ℤ) + 2)) =
            64 * (q : ℤ) ^ 2 * ((q : ℤ) - 2) * (2 * (q : ℤ) + 2) := by ring
        have hid_1D : 576 * (q : ℤ) ^ 2 * (1 + (Δ : ℤ)) = 576 * (q : ℤ) ^ 2 + 576 * (q : ℤ) ^ 2 * (Δ : ℤ) := by ring
        have hid_g : 288 * (q : ℤ) ^ 2 * ((gSuperDelta q Δ k b N.card e (pLinC (q + Δ) 1) [d1, d2] (k - t) : ℤ) -
              2 * ((pLinC (q + Δ) 1 (k - (k - t) + 1) : ℤ) - (N.card : ℤ)) - 2 * (e : ℤ) ^ 2) =
            288 * (q : ℤ) ^ 2 * ((gSuperDelta q Δ k b N.card e (pLinC (q + Δ) 1) [d1, d2] (k - t) : ℤ) -
              2 * ((pLinC (q + Δ) 1 (k - (k - t) + 1) : ℤ) - (N.card : ℤ))) - 576 * (q : ℤ) ^ 2 * (e : ℤ) ^ 2 := by ring
        linarith
      have hsum := sum_Ico_phi288_lower_u (Nat.zero_le m2c) hpt_B2
      rw [Nat.Ico_zero_eq_range] at hsum
      have hsum_shift : ∑ t ∈ range m2c, (f (k - t) - 2 * (e : ℤ) ^ 2) =
          (∑ t ∈ range m2c, f (k - t)) - 2 * (m2c : ℤ) * (e : ℤ) ^ 2 := by
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; ring
      rw [hsum_shift] at hsum
      have hm2c_loZ : 2 * (q : ℤ) ^ 2 - 11 * ((q : ℤ) + (Δ : ℤ) - 1) ≤ 11 * ((q : ℤ) + (Δ : ℤ) - 1) * (m2c : ℤ) := by
        have := Nat.lt_mul_div_succ (2 * q * q) (by dsimp only [rp]; omega : 0 < 11 * rp)
        have hmul : (11 * rp) * (m2c + 1) = 11 * rp * m2c + 11 * rp := by ring
        have hZ : ((2 * q * q : ℕ) : ℤ) < ((11 * rp * m2c + 11 * rp : ℕ) : ℤ) := by
          dsimp only [m2c] at this ⊢; exact_mod_cast (by omega : 2 * q * q < 11 * rp * m2c + 11 * rp)
        have hrpZ : (rp : ℤ) = (q : ℤ) + (Δ : ℤ) - 1 := by dsimp only [rp]; omega
        push_cast [hrpZ] at hZ; linarith
      have hm2c_hiZ : 11 * ((q : ℤ) + (Δ : ℤ) - 1) * (m2c : ℤ) ≤ 2 * (q : ℤ) ^ 2 := by
        have h := Nat.mul_div_le (2 * q * q) (11 * rp)
        have hZ : ((11 * rp * m2c : ℕ) : ℤ) ≤ ((2 * q * q : ℕ) : ℤ) := by dsimp only [m2c]; exact_mod_cast h
        have hrpZ : (rp : ℤ) = (q : ℤ) + (Δ : ℤ) - 1 := by dsimp only [rp]; omega
        push_cast [hrpZ] at hZ; linarith
      have hrpZ : (rp : ℤ) = (q : ℤ) + (Δ : ℤ) - 1 := by dsimp only [rp]; omega
      have hrZ : (r : ℤ) = (q : ℤ) + (Δ : ℤ) := by dsimp only [r]; omega
      have he_quad : ((q : ℤ) - 7) * ((rp : ℤ) * (m2c : ℤ) * ((q : ℤ) - 7) - 2 * (r : ℤ) * ((q : ℤ) - 2)) ≤
          8 * (2 * (rp : ℤ) * (m2c : ℤ) * (e : ℤ) ^ 2 - 2 * (r : ℤ) * (k : ℤ) * (e : ℤ)) := by
        have h4e : (q : ℤ) - 7 ≤ 4 * (e : ℤ) := by
          have : (q : ℤ) - 3 ≤ 4 * (d1 : ℤ) := by dsimp only [d1]; omega
          omega
        have h2kZ : 2 * (k : ℤ) ≤ (q : ℤ) - 2 := by omega
        have hre : 2 * (r : ℤ) * (k : ℤ) * (e : ℤ) ≤ (r : ℤ) * ((q : ℤ) - 2) * (e : ℤ) := by
          have h := mul_le_mul_of_nonneg_left h2kZ (show (0 : ℤ) ≤ (r : ℤ) * (e : ℤ) by positivity)
          have hid1 : (r : ℤ) * (e : ℤ) * (2 * (k : ℤ)) = 2 * (r : ℤ) * (k : ℤ) * (e : ℤ) := by ring
          have hid2 : (r : ℤ) * (e : ℤ) * ((q : ℤ) - 2) = (r : ℤ) * ((q : ℤ) - 2) * (e : ℤ) := by ring
          linarith
        have hq65Z : (65 : ℤ) ≤ (q : ℤ) := by omega
        have hlinZ : 57 + 4 * (Δ : ℤ) ≤ (q : ℤ) := by omega
        have hr0 : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
        have h2r : 2 * (r : ℤ) ≤ (rp : ℤ) * (m2c : ℤ) := by
          nlinarith only [hm2c_loZ, hrpZ, hrZ, hq65Z, hlinZ]
        have hfac_nn : 0 ≤ (rp : ℤ) * (m2c : ℤ) * (4 * (e : ℤ) + ((q : ℤ) - 7)) - 2 * (r : ℤ) * ((q : ℤ) - 2) := by
          have h1 : 2 * (r : ℤ) * (2 * ((q : ℤ) - 7)) ≤ (rp : ℤ) * (m2c : ℤ) * (4 * (e : ℤ) + ((q : ℤ) - 7)) :=
            mul_le_mul h2r (by linarith) (by omega) (by positivity)
          nlinarith only [h1, hq65Z, hr0]
        have hprod := mul_nonneg (show 0 ≤ 4 * (e : ℤ) - ((q : ℤ) - 7) by linarith) hfac_nn
        have hid : (4 * (e : ℤ) - ((q : ℤ) - 7)) *
              ((rp : ℤ) * (m2c : ℤ) * (4 * (e : ℤ) + ((q : ℤ) - 7)) - 2 * (r : ℤ) * ((q : ℤ) - 2)) =
            16 * (rp : ℤ) * (m2c : ℤ) * (e : ℤ) ^ 2 - 8 * ((r : ℤ) * ((q : ℤ) - 2) * (e : ℤ)) -
              ((q : ℤ) - 7) * ((rp : ℤ) * (m2c : ℤ) * ((q : ℤ) - 7) - 2 * (r : ℤ) * ((q : ℤ) - 2)) := by ring
        linarith
      have hrhs_B2 : 4 * ((r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2)) ≤
          (r : ℤ) * ((q : ℤ) - 2) * (2 * (r : ℤ) + (q : ℤ) - 6) := by
        have h2kZ : 2 * (k : ℤ) ≤ (q : ℤ) - 2 := by omega
        have h1 : 2 * ((r : ℤ) + (k : ℤ) - 2) ≤ 2 * (r : ℤ) + (q : ℤ) - 6 := by linarith
        have h2 : 2 * ((r : ℤ) * (k : ℤ)) ≤ (r : ℤ) * ((q : ℤ) - 2) := by
          have h := mul_le_mul_of_nonneg_left h2kZ (Nat.cast_nonneg r)
          have hid : (r : ℤ) * (2 * (k : ℤ)) = 2 * ((r : ℤ) * (k : ℤ)) := by ring
          linarith
        have hprod := mul_le_mul h2 h1 (by dsimp only [r]; omega) (mul_nonneg (Nat.cast_nonneg r) (by omega))
        have hid : 2 * ((r : ℤ) * (k : ℤ)) * (2 * ((r : ℤ) + (k : ℤ) - 2)) =
            4 * ((r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2)) := by ring
        linarith
      have hcert := certB2 hconeZ hm2c_loZ hm2c_hiZ
      dsimp only at hcert
      have hmul_sum := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℤ) ≤ 8 * (rp : ℤ))
      have hmul_eq := mul_le_mul_of_nonneg_left he_quad (by positivity : (0 : ℤ) ≤ 1728 * (q : ℤ) ^ 2)
      have hmul_mas := mul_le_mul_of_nonneg_left hmaster (by positivity : (0 : ℤ) ≤ 8 * 1728 * (q : ℤ) ^ 2)
      have hmul_rhs := mul_le_mul_of_nonneg_left hrhs_B2 (by positivity : (0 : ℤ) ≤ 2 * 1728 * (q : ℤ) ^ 2)
      rw [hrpeq] at hmul_mas
      have hmatch : 2 * 1728 * (q : ℤ) ^ 2 * ((r : ℤ) * ((q : ℤ) - 2) * (2 * (r : ℤ) + (q : ℤ) - 6)) <
          8 * (rp : ℤ) * (6 * ((m2c : ℤ) - (0 : ℕ)) * base288_B2 -
            1728 * (q : ℤ) ^ 2 * (rp : ℤ) * ((m2c : ℤ) * ((m2c : ℤ) - 1) - (0 : ℕ) * ((0 : ℕ) - 1)) -
            (24 * X2 ^ 2 * ((m2c : ℤ) - (0 : ℕ)) -
              24 * X2 * Y2 * ((m2c : ℤ) * ((m2c : ℤ) - 1) - (0 : ℕ) * ((0 : ℕ) - 1)) +
              4 * Y2 ^ 2 * ((m2c : ℤ) * ((m2c : ℤ) - 1) * (2 * (m2c : ℤ) - 1) -
                (0 : ℕ) * ((0 : ℕ) - 1) * (2 * (0 : ℕ) - 1)))) +
          1728 * (q : ℤ) ^ 2 * (((q : ℤ) - 7) * ((rp : ℤ) * (m2c : ℤ) * ((q : ℤ) - 7) - 2 * (r : ℤ) * ((q : ℤ) - 2))) := by
        have h1 : 2 * 1728 * (q : ℤ) ^ 2 * ((r : ℤ) * ((q : ℤ) - 2) * (2 * (r : ℤ) + (q : ℤ) - 6)) =
            2 * 1728 * (q : ℤ) ^ 2 * ((q : ℤ) + (Δ : ℤ)) * ((q : ℤ) - 2) * (2 * ((q : ℤ) + (Δ : ℤ)) + (q : ℤ) - 6) := by
          rw [hrZ]; ring
        have h2 : 8 * (rp : ℤ) * (6 * ((m2c : ℤ) - (0 : ℕ)) * base288_B2 -
            1728 * (q : ℤ) ^ 2 * (rp : ℤ) * ((m2c : ℤ) * ((m2c : ℤ) - 1) - (0 : ℕ) * ((0 : ℕ) - 1)) -
            (24 * X2 ^ 2 * ((m2c : ℤ) - (0 : ℕ)) -
              24 * X2 * Y2 * ((m2c : ℤ) * ((m2c : ℤ) - 1) - (0 : ℕ) * ((0 : ℕ) - 1)) +
              4 * Y2 ^ 2 * ((m2c : ℤ) * ((m2c : ℤ) - 1) * (2 * (m2c : ℤ) - 1) -
                (0 : ℕ) * ((0 : ℕ) - 1) * (2 * (0 : ℕ) - 1)))) +
            1728 * (q : ℤ) ^ 2 * (((q : ℤ) - 7) * ((rp : ℤ) * (m2c : ℤ) * ((q : ℤ) - 7) - 2 * (r : ℤ) * ((q : ℤ) - 2))) =
            8 * ((q : ℤ) + (Δ : ℤ) - 1) * (6 * (m2c : ℤ) * (64 * (q : ℤ) ^ 2 * ((q : ℤ) - 2) * (2 * (q : ℤ) + 2) -
              576 * (q : ℤ) ^ 2 * (1 + (Δ : ℤ)) - 36 * (q : ℤ) ^ 2) -
              1728 * (q : ℤ) ^ 2 * ((q : ℤ) + (Δ : ℤ) - 1) * ((m2c : ℤ) * ((m2c : ℤ) - 1)) -
              (24 * ((q : ℤ) * (5 * (q : ℤ) + 19)) ^ 2 * (m2c : ℤ) -
                24 * ((q : ℤ) * (5 * (q : ℤ) + 19)) * (6 * (3 * ((q : ℤ) + (Δ : ℤ) - 1) - (q : ℤ))) * ((m2c : ℤ) * ((m2c : ℤ) - 1)) +
                4 * (6 * (3 * ((q : ℤ) + (Δ : ℤ) - 1) - (q : ℤ))) ^ 2 * ((m2c : ℤ) * ((m2c : ℤ) - 1) * (2 * (m2c : ℤ) - 1)))) +
            1728 * (q : ℤ) ^ 2 * ((q : ℤ) - 7) * (((q : ℤ) + (Δ : ℤ) - 1) * (m2c : ℤ) * ((q : ℤ) - 7) - 2 * ((q : ℤ) + (Δ : ℤ)) * ((q : ℤ) - 2)) := by
          dsimp only [base288_B2, X2, Y2]; rw [hrZ, hrpZ]; push_cast; ring
        rw [h1, h2]; exact hcert
      have hid_L : 8 * (rp : ℤ) * (1728 * (q : ℤ) ^ 2 * ((∑ t ∈ range m2c, f (k - t)) - 2 * (m2c : ℤ) * (e : ℤ) ^ 2)) +
            1728 * (q : ℤ) ^ 2 * (8 * (2 * (rp : ℤ) * (m2c : ℤ) * (e : ℤ) ^ 2 - 2 * (r : ℤ) * (k : ℤ) * (e : ℤ))) =
          8 * 1728 * (q : ℤ) ^ 2 * ((rp : ℤ) * ∑ t ∈ range m2c, f (k - t)) -
            8 * 1728 * (q : ℤ) ^ 2 * (2 * (r : ℤ) * (k : ℤ) * (e : ℤ)) := by ring
      have hid_R : 8 * 1728 * (q : ℤ) ^ 2 * ((r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2 + 2 * (e : ℤ))) =
          2 * 1728 * (q : ℤ) ^ 2 * (4 * ((r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2))) +
            8 * 1728 * (q : ℤ) ^ 2 * (2 * (r : ℤ) * (k : ℤ) * (e : ℤ)) := by ring
      linarith
    · -- ==================== `e + 2 ≤ d1` (`e = 0`, `B1_smallN`, or `B1`): Stage-1 + exact `Φ1`! ====================
      have hed1 : e + 2 ≤ d1 := by omega
      have hmaster := rootStratDelta_master_sum (m := m2) (dTop := dTop) (e := e) (x := x)
        (by omega) hΔq free reg hk2 h2k hm2k hshift hdTop_le he sub disj stepL low
        (fun s hs1 hsk => hIH s hs1 (by omega)) noMinFan hUcard hNcard hNpos hnq hsafe_or hshort hfk_ge
      dsimp only at hmaster
      rw [hrpeq] at hmaster
      set X1 : ℤ := 2 * (s1 : ℤ) ^ 2 + (4 - (q : ℤ)) * (s1 : ℤ) + 2 * ((q : ℤ) - 1) * (d1 : ℤ)
      set Y1 : ℤ := 2 * ((rp : ℤ) - (s1 : ℤ))
      have hX1_ub : (2 * (s1 : ℤ)) * (2 * ((d1 - 1 : ℕ) : ℤ) ^ 2 + (4 - (q : ℤ)) * ((d1 - 1 : ℕ) : ℤ) +
          2 * ((q - 1 : ℕ) : ℤ) * (d1 : ℤ)) ≤ 2 * ((d1 - 1 : ℕ) : ℤ) * X1 := by
        have hq1Z : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
        dsimp only [X1, s1]; rw [hq1Z]
      have hY1_lb : Y1 * ((d1 - 1 : ℕ) : ℤ) ≤ (2 * (s1 : ℤ)) * (((r - 1 : ℕ) : ℤ) - ((d1 - 1 : ℕ) : ℤ)) := by
        dsimp only [Y1, s1]; rw [hrpeq]; exact le_of_eq (by ring)
      have hdp1_s1 : ∀ t < m1,
          ((q : ℤ) * (s1 : ℤ) + 2) + 2 * ((rp : ℤ) - (s1 : ℤ)) * (t : ℤ) ≤
            (dpMonoSubdiag q (q + Δ) d1 (q - b) (pLinC (q + Δ) 1) t : ℤ) +
              (dpMonoSubdiag q (q + Δ) d1 b (pLinC (q + Δ) 1) t : ℤ) := by
        intro t ht
        have h := dpMonoSubdiag_pLinC_pair_stage1 (q := q) (r := r) (c := 1) (d := d1) (a := a) (b := b) (t := t)
          (by dsimp only [r]; omega) (by dsimp only [d1]; omega) (by dsimp only [r, d1]; omega)
          (by dsimp only [a, b]; omega) (by dsimp only [a, b]; omega) (by omega)
          (by rw [hrpeq]; exact hs1_cap t ht)
        rw [hrpeq] at h; dsimp only [r, a] at h; dsimp only [s1]; push_cast at h; linarith
      have hdp1_phi : ∀ t < m2,
          8 * (s1 : ℤ) ^ 2 * (2 * (q : ℤ) * (d1 : ℤ)) - (X1 - Y1 * (t : ℤ)) ^ 2 - (s1 : ℤ) ^ 2 ≤
            8 * (s1 : ℤ) ^ 2 * ((dpMonoSubdiag q (q + Δ) d1 (q - b) (pLinC (q + Δ) 1) t : ℤ) +
              (dpMonoSubdiag q (q + Δ) d1 b (pLinC (q + Δ) 1) t : ℤ)) := by
        intro t ht
        have h := dpMonoSubdiag_pLinC_pair_phi (q := q) (r := r) (c := 1) (d := d1) (a := a) (b := b) (t := t)
          (X_n := X1) (Y_n := Y1) (D_xy := 2 * (s1 : ℤ))
          (by dsimp only [d1]; omega) (by dsimp only [r]; omega) (by dsimp only [d1]; omega)
          (by dsimp only [a, b]; omega) (by dsimp only [a, b]; omega) (by dsimp only [a, b]; omega) (by omega)
          (by rw [hrpeq]; exact hphi1_M0 t ht) (by rw [hrpeq]; exact hphi1_cap t ht)
          (by dsimp only [s1, d1]; omega) (by rw [hrpeq]; exact hphi1_Aa t ht) hX1_ub hY1_lb
        dsimp only [r, a] at h
        have hidL : 8 * (2 * (s1 : ℤ)) ^ 2 * (2 * (q : ℤ) * (d1 : ℤ)) - 4 * (X1 - Y1 * (t : ℤ)) ^ 2 - (2 * (s1 : ℤ)) ^ 2 =
            4 * (8 * (s1 : ℤ) ^ 2 * (2 * (q : ℤ) * (d1 : ℤ)) - (X1 - Y1 * (t : ℤ)) ^ 2 - (s1 : ℤ) ^ 2) := by ring
        have hidR : 8 * (2 * (s1 : ℤ)) ^ 2 * ((dpMonoSubdiag q (q + Δ) d1 (q - b) (pLinC (q + Δ) 1) t : ℤ) +
              (dpMonoSubdiag q (q + Δ) d1 b (pLinC (q + Δ) 1) t : ℤ)) =
            4 * (8 * (s1 : ℤ) ^ 2 * ((dpMonoSubdiag q (q + Δ) d1 (q - b) (pLinC (q + Δ) 1) t : ℤ) +
              (dpMonoSubdiag q (q + Δ) d1 b (pLinC (q + Δ) 1) t : ℤ))) := by ring
        linarith
      have hrZ : (r : ℤ) = (q : ℤ) + (Δ : ℤ) := by dsimp only [r]; omega
      have hm1_bounds : (num1 : ℤ) ≤ (D1 : ℤ) * (m1 : ℤ) ∧ (D1 : ℤ) * (m1 : ℤ) ≤ (num1 : ℤ) + (D1 : ℤ) := by
        have hlo : num1 < D1 * m1 := by
          dsimp only [m1]; exact Nat.lt_mul_div_succ num1 (by dsimp only [D1, rp, s1, d1]; omega)
        have hhi : D1 * m1 ≤ num1 + D1 := by
          have h := Nat.mul_div_le num1 D1
          have hmul : D1 * m1 = D1 * (num1 / D1) + D1 := by dsimp only [m1]; ring
          omega
        exact ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi⟩
      have hm2_bounds : (d1 : ℤ) * ((q : ℤ) - (d1 : ℤ)) - (rp : ℤ) ≤ (rp : ℤ) * (m2 : ℤ) ∧
          (rp : ℤ) * (m2 : ℤ) ≤ (d1 : ℤ) * ((q : ℤ) - (d1 : ℤ)) := by
        have hlo : d1 * (q - d1) < rp * (m2 + 1) := by
          dsimp only [m2]; exact Nat.lt_mul_div_succ (d1 * (q - d1)) (by dsimp only [rp]; omega)
        have hhi : rp * m2 ≤ d1 * (q - d1) := Nat.mul_div_le (d1 * (q - d1)) rp
        have hqd : ((q - d1 : ℕ) : ℤ) = (q : ℤ) - (d1 : ℤ) := Nat.cast_sub (by dsimp only [d1]; omega)
        have hloZ : ((d1 * (q - d1) : ℕ) : ℤ) < ((rp * (m2 + 1) : ℕ) : ℤ) := by exact_mod_cast hlo
        have hhiZ : ((rp * m2 : ℕ) : ℤ) ≤ ((d1 * (q - d1) : ℕ) : ℤ) := by exact_mod_cast hhi
        push_cast [hqd] at hloZ hhiZ
        exact ⟨by linarith, by linarith⟩
      by_cases he0_or_sm : e = 0 ∨ N.card + d1 ≤ r
      · -- ==================== CASE `e = 0` OR `B1_smallN` (`N.card + d1 ≤ r`) → `certE0_r{0..3}` ====================
        set g : ℕ → ℤ := fun t =>
          if e = 0 then f (k - t)
          else f (k - t) - 2 * ((d1 : ℤ) ^ 2 + ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) - ((d1 : ℤ) + (r : ℤ) - 1))
        have hg_master : (rp : ℤ) * (∑ t ∈ range m2, g t) ≤ (r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2) := by
          by_cases he0 : e = 0
          · have hgeq : ∑ t ∈ range m2, g t = ∑ t ∈ range m2, f (k - t) :=
              sum_congr rfl fun t _ => by dsimp only [g]; rw [ite_eq_left he0]
            rw [hgeq]
            have he0Z : (e : ℤ) = 0 := by exact_mod_cast he0
            linear_combination hmaster + 2 * (r : ℤ) * (k : ℤ) * he0Z
          · have hgeq : ∑ t ∈ range m2, g t = (∑ t ∈ range m2, f (k - t)) -
                (m2 : ℤ) * (2 * ((d1 : ℤ) ^ 2 + ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) - ((d1 : ℤ) + (r : ℤ) - 1))) := by
              have : ∑ t ∈ range m2, g t = ∑ t ∈ range m2,
                  (f (k - t) - 2 * ((d1 : ℤ) ^ 2 + ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) - ((d1 : ℤ) + (r : ℤ) - 1))) :=
                sum_congr rfl fun t _ => by dsimp only [g]; rw [ite_eq_right he0]
              rw [this, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
            rw [hgeq]
            have hred : 2 * (r : ℤ) * (k : ℤ) * (e : ℤ) ≤
                2 * (rp : ℤ) * (m2 : ℤ) * ((d1 : ℤ) ^ 2 + ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) - ((d1 : ℤ) + (r : ℤ) - 1)) := by
              have haux := aux_smallN_reduce hconeZ
              have htri2 : 2 * ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) = (Δ : ℤ) * ((Δ : ℤ) + 1) := by
                have := two_mul_tri Δ; exact_mod_cast this
              have hd1_lo : (q : ℤ) - 3 ≤ 4 * (d1 : ℤ) := by dsimp only [d1]; omega
              have h2kZ : 2 * (k : ℤ) ≤ (q : ℤ) - 2 := by omega
              have he_d1 : 4 * (e : ℤ) ≤ (q : ℤ) - 8 := by dsimp only [d1] at hed1; omega
              have hlhs112 : 112 * ((r : ℤ) * (k : ℤ) * (e : ℤ)) ≤ 14 * (r : ℤ) * ((q : ℤ) - 2) * ((q : ℤ) - 8) := by
                have hke : 8 * ((k : ℤ) * (e : ℤ)) ≤ ((q : ℤ) - 2) * ((q : ℤ) - 8) := by
                  have h := mul_le_mul h2kZ he_d1 (by positivity) (by omega)
                  have hid : (2 * (k : ℤ)) * (4 * (e : ℤ)) = 8 * ((k : ℤ) * (e : ℤ)) := by ring
                  linarith
                have h := mul_le_mul_of_nonneg_left hke (show (0 : ℤ) ≤ 14 * (r : ℤ) by positivity)
                have hid1 : 14 * (r : ℤ) * (8 * ((k : ℤ) * (e : ℤ))) = 112 * ((r : ℤ) * (k : ℤ) * (e : ℤ)) := by ring
                have hid2 : 14 * (r : ℤ) * (((q : ℤ) - 2) * ((q : ℤ) - 8)) = 14 * (r : ℤ) * ((q : ℤ) - 2) * ((q : ℤ) - 8) := by ring
                linarith
              have hd1_quad : ((q : ℤ) - 3) * ((q : ℤ) - 7) ≤ 16 * ((d1 : ℤ) ^ 2 - (d1 : ℤ)) := by
                have h : ((q : ℤ) - 3) * ((q : ℤ) - 7) ≤ (4 * (d1 : ℤ)) * (4 * (d1 : ℤ) - 4) :=
                  mul_le_mul hd1_lo (by linarith) (by omega) (by positivity)
                have hid : (4 * (d1 : ℤ)) * (4 * (d1 : ℤ) - 4) = 16 * ((d1 : ℤ) ^ 2 - (d1 : ℤ)) := by ring
                linarith
              have hrhs112 : (q : ℤ) ^ 2 * (((q : ℤ) - 3) * ((q : ℤ) - 7) + 8 * (Δ : ℤ) * ((Δ : ℤ) + 1) - 16 * (r : ℤ) + 16) ≤
                  112 * ((rp : ℤ) * (m2 : ℤ) * ((d1 : ℤ) ^ 2 + ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) - ((d1 : ℤ) + (r : ℤ) - 1))) := by
                have hinner : ((q : ℤ) - 3) * ((q : ℤ) - 7) + 8 * (Δ : ℤ) * ((Δ : ℤ) + 1) - 16 * (r : ℤ) + 16 ≤
                    16 * ((d1 : ℤ) ^ 2 + ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) - ((d1 : ℤ) + (r : ℤ) - 1)) := by
                  linarith
                have hinner_nn : 0 ≤ ((q : ℤ) - 3) * ((q : ℤ) - 7) + 8 * (Δ : ℤ) * ((Δ : ℤ) + 1) - 16 * (r : ℤ) + 16 := by
                  rw [hrZ]
                  have hpos14 : 0 ≤ 14 * ((q : ℤ) + (Δ : ℤ)) * ((q : ℤ) - 2) * ((q : ℤ) - 8) :=
                    mul_nonneg (mul_nonneg (by positivity) (by omega)) (by omega)
                  have hprod_nn : 0 ≤ (q : ℤ) ^ 2 * (((q : ℤ) - 3) * ((q : ℤ) - 7) + 8 * (Δ : ℤ) * ((Δ : ℤ) + 1) -
                    16 * ((q : ℤ) + (Δ : ℤ)) + 16) := by linarith only [haux, hpos14]
                  exact nonneg_of_mul_nonneg_right hprod_nn (sq_pos_of_pos (by omega : (0 : ℤ) < (q : ℤ)))
                have hmul := mul_le_mul hq2_7m2 hinner hinner_nn (by positivity)
                have hid : (7 * (rp : ℤ) * (m2 : ℤ)) * (16 * ((d1 : ℤ) ^ 2 + ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) - ((d1 : ℤ) + (r : ℤ) - 1))) =
                    112 * ((rp : ℤ) * (m2 : ℤ) * ((d1 : ℤ) ^ 2 + ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) - ((d1 : ℤ) + (r : ℤ) - 1))) := by ring
                linarith only [hmul, hid]
              rw [hrZ] at hlhs112 hrhs112 ⊢; linarith only [haux, hlhs112, hrhs112]
            have hid1 : (rp : ℤ) * ((∑ t ∈ range m2, f (k - t)) -
                  (m2 : ℤ) * (2 * ((d1 : ℤ) ^ 2 + ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) - ((d1 : ℤ) + (r : ℤ) - 1)))) =
                (rp : ℤ) * (∑ t ∈ range m2, f (k - t)) -
                  2 * (rp : ℤ) * (m2 : ℤ) * ((d1 : ℤ) ^ 2 + ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) - ((d1 : ℤ) + (r : ℤ) - 1)) := by ring
            have hid2 : (r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2 + 2 * (e : ℤ)) =
                (r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2) + 2 * (r : ℤ) * (k : ℤ) * (e : ℤ) := by ring
            linarith
        have hbill_g : ∀ t < m2,
            (dpMonoSubdiag q (q + Δ) d1 (q - b) (pLinC (q + Δ) 1) t : ℤ) +
              (dpMonoSubdiag q (q + Δ) d1 b (pLinC (q + Δ) 1) t : ℤ) -
              2 * (rp : ℤ) * (t : ℤ) - 2 - 2 * ((d1 : ℤ) ^ 2 + ((Δ * (Δ + 1) / 2 : ℕ) : ℤ)) ≤ g t := by
          intro t ht
          have hft := f_delta_ge_dp_pair (q := q) (Δ := Δ) (k := k) (b := b) (nCard := N.card)
            (e := e) (x := x) (d := d1) (t := t) (dTop := dTop) (ds := [d1, d2])
            hΔ1 (by simp) (by omega) hdTop_le hNcard
          rw [hqΔp] at hft
          by_cases he0 : e = 0
          · dsimp only [g]; rw [ite_eq_left he0]
            have hbill0 : (billDelta q Δ 0 N.card d1 : ℤ) + (x : ℤ) ≤
                (d1 : ℤ) ^ 2 + ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) := by
              by_cases hsm1 : N.card + d1 ≤ r
              · have hsm := billDelta_smallN_le (q := q) (Δ := Δ) (d := d1) (e := 0) (nCard := N.card)
                  (x := x) (dTop := dTop) (by dsimp only [d1]; omega) (by dsimp only [d1]; omega)
                  hdTop_le (by rw [he0, Nat.add_zero] at hNcard; exact hNcard) hNpos hsm1
                have hd1sq : (d1 : ℤ) + ((q + Δ : ℕ) : ℤ) - 1 ≤ (d1 : ℤ) ^ 2 := by
                  have hq4 : (q : ℤ) - 3 ≤ 4 * (d1 : ℤ) := by dsimp only [d1]; omega
                  have hd16 : (d1 : ℤ) ≥ 16 := by dsimp only [d1]; omega
                  have hDd1 : (Δ : ℤ) ≤ (d1 : ℤ) := by dsimp only [d1]; omega
                  push_cast; nlinarith only [hq4, hd16, hDd1]
                have htri_nn : (0 : ℤ) ≤ ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) := Nat.cast_nonneg _
                simp only [Nat.cast_zero, sub_zero] at hsm; linarith
              · have h0 := billDelta_e0_le (q := q) (Δ := Δ) (d := d1) (nCard := N.card) (x := x) (dTop := dTop)
                  (by dsimp only [d1]; omega) hdTop_le (by rw [he0, Nat.add_zero] at hNcard; exact hNcard) (by omega)
                linarith
            rw [he0] at hft; simp only [Nat.cast_zero, sub_zero] at hft; dsimp only [f, r]; rw [he0]; linarith
          · dsimp only [g]; rw [ite_eq_right he0]
            have hsm1 : N.card + d1 ≤ r := by rcases he0_or_sm with h0 | h1; exact absurd h0 he0; exact h1
            have hsm := billDelta_smallN_le (q := q) (Δ := Δ) (d := d1) (e := e) (nCard := N.card)
              (x := x) (dTop := dTop) (by dsimp only [d1]; omega) (by dsimp only [d1]; omega)
              hdTop_le hNcard hNpos hsm1
            push_cast at hsm; rw [hrZ]; dsimp only [f, r]; linarith
        have htri2 : 2 * ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) = (Δ : ℤ) * ((Δ : ℤ) + 1) := by
          have := two_mul_tri Δ; exact_mod_cast this
        have hsum1 : 48 * (s1 : ℤ) ^ 2 * ((m1 : ℤ) * (2 * (q : ℤ) * (s1 : ℤ) - 4 * (d1 : ℤ) ^ 2 -
              2 * (Δ : ℤ) * ((Δ : ℤ) + 1)) - 2 * (s1 : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1)) ≤
            96 * (s1 : ℤ) ^ 2 * (∑ t ∈ range m1, g t) := by
          have hpt : ∀ t ∈ range m1,
              (2 * (q : ℤ) * (s1 : ℤ) - 4 * (d1 : ℤ) ^ 2 - 2 * (Δ : ℤ) * ((Δ : ℤ) + 1)) -
                4 * (s1 : ℤ) * (t : ℤ) ≤ 2 * g t := by
            intro t ht
            have htm1 : t < m1 := mem_range.mp ht
            have h1 := hbill_g t (by omega)
            have h2 := hdp1_s1 t htm1
            linarith only [h1, h2, htri2]
          have hs := sum_le_sum hpt
          rw [← mul_sum] at hs
          have hexp : ∑ t ∈ range m1, ((2 * (q : ℤ) * (s1 : ℤ) - 4 * (d1 : ℤ) ^ 2 -
                2 * (Δ : ℤ) * ((Δ : ℤ) + 1)) - 4 * (s1 : ℤ) * (t : ℤ)) =
              (m1 : ℤ) * (2 * (q : ℤ) * (s1 : ℤ) - 4 * (d1 : ℤ) ^ 2 - 2 * (Δ : ℤ) * ((Δ : ℤ) + 1)) -
                2 * (s1 : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1) := by
            rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
            have hlin := sum_range_linear_Z m1
            linear_combination -2 * (s1 : ℤ) * hlin
          have hmul := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℤ) ≤ 48 * (s1 : ℤ) ^ 2)
          have hid : 48 * (s1 : ℤ) ^ 2 * (2 * ∑ t ∈ range m1, g t) = 96 * (s1 : ℤ) ^ 2 * ∑ t ∈ range m1, g t := by ring
          rw [hexp] at hmul; linarith
        set b16 : ℤ := 8 * (s1 : ℤ) ^ 2 * (4 * (q : ℤ) * (d1 : ℤ) - 4 - 4 * (d1 : ℤ) ^ 2 -
          2 * (Δ : ℤ) * ((Δ : ℤ) + 1)) - 2 * (s1 : ℤ) ^ 2
        have hsum2 := sum_Ico_phi16s_lower_u (s1 := (s1 : ℤ)) (rp := (rp : ℤ)) (base16 := b16)
          (X1 := X1) (Y1 := Y1) (g := g) hm1_le_m2 (fun t ht => by
            have htm2 : t < m2 := (mem_Ico.mp ht).2
            have h1 := hbill_g t htm2
            have h2 := hdp1_phi t htm2
            have hmul1 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℤ) ≤ 16 * (s1 : ℤ) ^ 2)
            have htri_s1 : 32 * (s1 : ℤ) ^ 2 * ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) =
                16 * (s1 : ℤ) ^ 2 * ((Δ : ℤ) * ((Δ : ℤ) + 1)) := by linear_combination 16 * (s1 : ℤ) ^ 2 * htri2
            set Sdp : ℤ := (dpMonoSubdiag q (q + Δ) d1 (q - b) (pLinC (q + Δ) 1) t : ℤ) +
              (dpMonoSubdiag q (q + Δ) d1 b (pLinC (q + Δ) 1) t : ℤ)
            have hid1 : 16 * (s1 : ℤ) ^ 2 * (Sdp - 2 * (rp : ℤ) * (t : ℤ) - 2 -
                  2 * ((d1 : ℤ) ^ 2 + ((Δ * (Δ + 1) / 2 : ℕ) : ℤ))) =
                2 * (8 * (s1 : ℤ) ^ 2 * Sdp) - 32 * (s1 : ℤ) ^ 2 * (rp : ℤ) * (t : ℤ) -
                  32 * (s1 : ℤ) ^ 2 - 32 * (s1 : ℤ) ^ 2 * (d1 : ℤ) ^ 2 -
                  32 * (s1 : ℤ) ^ 2 * ((Δ * (Δ + 1) / 2 : ℕ) : ℤ) := by ring
            have hid2 : b16 = 2 * (8 * (s1 : ℤ) ^ 2 * (2 * (q : ℤ) * (d1 : ℤ))) - 32 * (s1 : ℤ) ^ 2 -
                32 * (s1 : ℤ) ^ 2 * (d1 : ℤ) ^ 2 - 16 * (s1 : ℤ) ^ 2 * ((Δ : ℤ) * ((Δ : ℤ) + 1)) -
                2 * (s1 : ℤ) ^ 2 := by dsimp only [b16]; ring
            linarith only [hmul1, h2, htri_s1, hid1, hid2])
        have hsplit_g : (∑ t ∈ range m1, g t) + (∑ t ∈ Ico m1 m2, g t) = ∑ t ∈ range m2, g t :=
          sum_range_add_sum_Ico g hm1_le_m2
        have hmul_tot : (rp : ℤ) * (48 * (s1 : ℤ) ^ 2 * ((m1 : ℤ) * (2 * (q : ℤ) * (s1 : ℤ) - 4 * (d1 : ℤ) ^ 2 -
              2 * (Δ : ℤ) * ((Δ : ℤ) + 1)) - 2 * (s1 : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1)) +
            (6 * ((m2 : ℤ) - (m1 : ℤ)) * (b16 - 2 * X1 ^ 2) +
              6 * (2 * X1 * Y1 - 16 * (s1 : ℤ) ^ 2 * (rp : ℤ)) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)) -
              2 * Y1 ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1) * (2 * (m1 : ℤ) - 1)))) ≤
            96 * (s1 : ℤ) ^ 2 * ((r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2)) := by
          have h1 := mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (Nat.cast_nonneg rp)
          have h2 := mul_le_mul_of_nonneg_left hg_master (by positivity : (0 : ℤ) ≤ 96 * (s1 : ℤ) ^ 2)
          rw [← mul_add, hsplit_g] at h1
          have hid : (rp : ℤ) * (96 * (s1 : ℤ) ^ 2 * ∑ t ∈ range m2, g t) =
              96 * (s1 : ℤ) ^ 2 * ((rp : ℤ) * ∑ t ∈ range m2, g t) := by ring
          linarith
        exact rootStratDelta_certE0_contra hq65 hlin h2k hconeZ hm1_bounds hm2_bounds hmul_tot
      · -- ==================== CASE B1 (`1 ≤ e ≤ d1 - 2`, `r < N.card + d1`) → `certB1_r{0..3}` ====================
        push Not at he0_or_sm
        have he_pos : 1 ≤ e := by omega
        have hbill_B1 := billDelta_B_le (q := q) (Δ := Δ) (d := d1) (e := e) (nCard := N.card) (x := x) (dTop := dTop)
          he_pos hed1 hdTop_le hNcard he0_or_sm.2 (by dsimp only [d1] at hed1; dsimp only [r] at hNcard; omega)
        have he_debt : 8 * (2 * (r : ℤ) * (k : ℤ) * (e : ℤ) - 2 * (rp : ℤ) * (m2 : ℤ) * (e : ℤ) ^ 2) ≤
            7 * (r : ℤ) ^ 2 := by
          have hsq : (0 : ℤ) ≤ (2 * (rp : ℤ) * (m2 : ℤ) * (e : ℤ) - (r : ℤ) * (k : ℤ)) ^ 2 := sq_nonneg _
          have h1 : 2 * (rp : ℤ) * (m2 : ℤ) * (2 * (r : ℤ) * (k : ℤ) * (e : ℤ) -
              2 * (rp : ℤ) * (m2 : ℤ) * (e : ℤ) ^ 2) ≤ ((r : ℤ) * (k : ℤ)) ^ 2 := by nlinarith only [hsq]
          have h2 : 4 * ((r : ℤ) * (k : ℤ)) ^ 2 ≤ (r : ℤ) ^ 2 * (q : ℤ) ^ 2 := by
            have h2kZ : 2 * (k : ℤ) ≤ (q : ℤ) := by omega
            have hle : 2 * (r : ℤ) * (k : ℤ) ≤ (r : ℤ) * (q : ℤ) := by
              have h := mul_le_mul_of_nonneg_left h2kZ (Nat.cast_nonneg r)
              have hid : (r : ℤ) * (2 * (k : ℤ)) = 2 * (r : ℤ) * (k : ℤ) := by ring
              linarith
            have h0 : (0 : ℤ) ≤ 2 * (r : ℤ) * (k : ℤ) := by positivity
            nlinarith only [hle, h0]
          have h3 : (r : ℤ) ^ 2 * (q : ℤ) ^ 2 ≤ 7 * (r : ℤ) ^ 2 * (rp : ℤ) * (m2 : ℤ) := by
            have h := mul_le_mul_of_nonneg_left hq2_7m2 (sq_nonneg (r : ℤ))
            have hid : (r : ℤ) ^ 2 * (7 * (rp : ℤ) * (m2 : ℤ)) = 7 * (r : ℤ) ^ 2 * (rp : ℤ) * (m2 : ℤ) := by ring
            linarith
          have hcomb : ((rp : ℤ) * (m2 : ℤ)) * (8 * (2 * (r : ℤ) * (k : ℤ) * (e : ℤ) -
              2 * (rp : ℤ) * (m2 : ℤ) * (e : ℤ) ^ 2)) ≤ ((rp : ℤ) * (m2 : ℤ)) * (7 * (r : ℤ) ^ 2) := by
            have hid1 : ((rp : ℤ) * (m2 : ℤ)) * (8 * (2 * (r : ℤ) * (k : ℤ) * (e : ℤ) - 2 * (rp : ℤ) * (m2 : ℤ) * (e : ℤ) ^ 2)) =
                4 * (2 * (rp : ℤ) * (m2 : ℤ) * (2 * (r : ℤ) * (k : ℤ) * (e : ℤ) - 2 * (rp : ℤ) * (m2 : ℤ) * (e : ℤ) ^ 2)) := by ring
            have hid2 : ((rp : ℤ) * (m2 : ℤ)) * (7 * (r : ℤ) ^ 2) = 7 * (r : ℤ) ^ 2 * (rp : ℤ) * (m2 : ℤ) := by ring
            linarith
          exact le_of_mul_le_mul_left hcomb
            (mul_pos (by dsimp only [rp]; omega) (by exact_mod_cast hm2_ge1))
        have hmaster_B1 : 8 * ((rp : ℤ) * (∑ t ∈ range m2, (f (k - t) - 2 * (e : ℤ) ^ 2))) ≤
            8 * (r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2) + 7 * (r : ℤ) ^ 2 := by
          have hsh : ∑ t ∈ range m2, (f (k - t) - 2 * (e : ℤ) ^ 2) =
              (∑ t ∈ range m2, f (k - t)) - 2 * (m2 : ℤ) * (e : ℤ) ^ 2 := by
            rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; ring
          rw [hsh]
          have hid1 : 8 * ((rp : ℤ) * ((∑ t ∈ range m2, f (k - t)) - 2 * (m2 : ℤ) * (e : ℤ) ^ 2)) =
              8 * ((rp : ℤ) * ∑ t ∈ range m2, f (k - t)) - 8 * (2 * (rp : ℤ) * (m2 : ℤ) * (e : ℤ) ^ 2) := by ring
          have hid2 : 8 * ((r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2 + 2 * (e : ℤ))) =
              8 * (r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2) + 8 * (2 * (r : ℤ) * (k : ℤ) * (e : ℤ)) := by ring
          linarith
        have hsum1 : 48 * (s1 : ℤ) ^ 2 * ((m1 : ℤ) * ((q : ℤ) * (s1 : ℤ) - 2 * (d1 : ℤ) ^ 2 - 2 * (Δ : ℤ)) -
              (s1 : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1)) ≤
            48 * (s1 : ℤ) ^ 2 * (∑ t ∈ range m1, (f (k - t) - 2 * (e : ℤ) ^ 2)) := by
          have hpt : ∀ t ∈ range m1,
              ((q : ℤ) * (s1 : ℤ) - 2 * (d1 : ℤ) ^ 2 - 2 * (Δ : ℤ)) - 2 * (s1 : ℤ) * (t : ℤ) ≤
                f (k - t) - 2 * (e : ℤ) ^ 2 := by
            intro t ht
            have htm1 : t < m1 := mem_range.mp ht
            have hft := f_delta_ge_dp_pair (q := q) (Δ := Δ) (k := k) (b := b) (nCard := N.card)
              (e := e) (x := x) (d := d1) (t := t) (dTop := dTop) (ds := [d1, d2])
              hΔ1 (by simp) (by omega) hdTop_le hNcard
            have hdp := hdp1_s1 t htm1
            rw [hqΔp] at hft; dsimp only [f, r]; linarith only [hft, hdp, hbill_B1]
          have hs := sum_le_sum hpt
          have hexp : ∑ t ∈ range m1, (((q : ℤ) * (s1 : ℤ) - 2 * (d1 : ℤ) ^ 2 - 2 * (Δ : ℤ)) - 2 * (s1 : ℤ) * (t : ℤ)) =
              (m1 : ℤ) * ((q : ℤ) * (s1 : ℤ) - 2 * (d1 : ℤ) ^ 2 - 2 * (Δ : ℤ)) - (s1 : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1) := by
            rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
            have hlin := sum_range_linear_Z m1
            linear_combination -(s1 : ℤ) * hlin
          rw [hexp] at hs
          exact mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℤ) ≤ 48 * (s1 : ℤ) ^ 2)
        set b8 : ℤ := 8 * (s1 : ℤ) ^ 2 * (2 * (q : ℤ) * (d1 : ℤ) - 2 - 2 * (d1 : ℤ) ^ 2 - 2 * (Δ : ℤ)) - (s1 : ℤ) ^ 2
        have hsum2 := sum_Ico_phi8s_lower_u (s1 := (s1 : ℤ)) (rp := (rp : ℤ)) (base8 := b8)
          (X1 := X1) (Y1 := Y1) (g := fun t => f (k - t) - 2 * (e : ℤ) ^ 2) hm1_le_m2 (fun t ht => by
            have htm2 : t < m2 := (mem_Ico.mp ht).2
            have hft := f_delta_ge_dp_pair (q := q) (Δ := Δ) (k := k) (b := b) (nCard := N.card)
              (e := e) (x := x) (d := d1) (t := t) (dTop := dTop) (ds := [d1, d2])
              hΔ1 (by simp) (by omega) hdTop_le hNcard
            have hdp := hdp1_phi t htm2
            have hmul1 := mul_le_mul_of_nonneg_left hft (by positivity : (0 : ℤ) ≤ 8 * (s1 : ℤ) ^ 2)
            have hmulB := mul_le_mul_of_nonneg_left hbill_B1 (by positivity : (0 : ℤ) ≤ 16 * (s1 : ℤ) ^ 2)
            rw [hqΔp] at hmul1; dsimp only [f, r]
            set Sdp : ℤ := (dpMonoSubdiag q (q + Δ) d1 (q - b) (pLinC (q + Δ) 1) t : ℤ) +
              (dpMonoSubdiag q (q + Δ) d1 b (pLinC (q + Δ) 1) t : ℤ)
            have hid1 : 8 * (s1 : ℤ) ^ 2 * (Sdp - 2 * (rp : ℤ) * (t : ℤ) - 2 -
                  2 * ((billDelta q Δ e N.card d1 : ℤ) + (x : ℤ) - (e : ℤ))) =
                8 * (s1 : ℤ) ^ 2 * Sdp - 16 * (s1 : ℤ) ^ 2 * (rp : ℤ) * (t : ℤ) - 16 * (s1 : ℤ) ^ 2 -
                  16 * (s1 : ℤ) ^ 2 * ((billDelta q Δ e N.card d1 : ℤ) + (x : ℤ) - (e : ℤ)) := by ring
            have hid2 : 16 * (s1 : ℤ) ^ 2 * ((d1 : ℤ) ^ 2 - (e : ℤ) ^ 2 + (Δ : ℤ)) =
                16 * (s1 : ℤ) ^ 2 * (d1 : ℤ) ^ 2 - 16 * (s1 : ℤ) ^ 2 * (e : ℤ) ^ 2 + 16 * (s1 : ℤ) ^ 2 * (Δ : ℤ) := by ring
            have hid3 : b8 = 8 * (s1 : ℤ) ^ 2 * (2 * (q : ℤ) * (d1 : ℤ)) - 16 * (s1 : ℤ) ^ 2 -
                16 * (s1 : ℤ) ^ 2 * (d1 : ℤ) ^ 2 - 16 * (s1 : ℤ) ^ 2 * (Δ : ℤ) - (s1 : ℤ) ^ 2 := by
              dsimp only [b8]; ring
            have hid4 : 8 * (s1 : ℤ) ^ 2 * ((gSuperDelta q Δ k b N.card e (pLinC (q + Δ) 1) [d1, d2] (k - t) : ℤ) -
                  2 * ((pLinC (q + Δ) 1 (k - (k - t) + 1) : ℤ) - (N.card : ℤ)) - 2 * (e : ℤ) ^ 2) =
                8 * (s1 : ℤ) ^ 2 * ((gSuperDelta q Δ k b N.card e (pLinC (q + Δ) 1) [d1, d2] (k - t) : ℤ) -
                  2 * ((pLinC (q + Δ) 1 (k - (k - t) + 1) : ℤ) - (N.card : ℤ))) - 16 * (s1 : ℤ) ^ 2 * (e : ℤ) ^ 2 := by ring
            linarith only [hmul1, hmulB, hdp, hid1, hid2, hid3, hid4])
        have hsplit_B1 : (∑ t ∈ range m1, (f (k - t) - 2 * (e : ℤ) ^ 2)) +
            (∑ t ∈ Ico m1 m2, (f (k - t) - 2 * (e : ℤ) ^ 2)) =
            ∑ t ∈ range m2, (f (k - t) - 2 * (e : ℤ) ^ 2) :=
          sum_range_add_sum_Ico _ hm1_le_m2
        have hmul_tot : 8 * (rp : ℤ) * (48 * (s1 : ℤ) ^ 2 * ((m1 : ℤ) * ((q : ℤ) * (s1 : ℤ) - 2 * (d1 : ℤ) ^ 2 -
              2 * (Δ : ℤ)) - (s1 : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1)) +
            (6 * ((m2 : ℤ) - (m1 : ℤ)) * (b8 - X1 ^ 2) +
              3 * (2 * X1 * Y1 - 16 * (s1 : ℤ) ^ 2 * (rp : ℤ)) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)) -
              Y1 ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1) * (2 * (m1 : ℤ) - 1)))) ≤
            48 * (s1 : ℤ) ^ 2 * (8 * (r : ℤ) * (k : ℤ) * ((r : ℤ) + (k : ℤ) - 2) + 7 * (r : ℤ) ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (show (0 : ℤ) ≤ 8 * (rp : ℤ) by omega)
          have h2 := mul_le_mul_of_nonneg_left hmaster_B1 (by positivity : (0 : ℤ) ≤ 48 * (s1 : ℤ) ^ 2)
          rw [← mul_add, hsplit_B1] at h1
          have hid : 8 * (rp : ℤ) * (48 * (s1 : ℤ) ^ 2 * ∑ t ∈ range m2, (f (k - t) - 2 * (e : ℤ) ^ 2)) =
              48 * (s1 : ℤ) ^ 2 * (8 * ((rp : ℤ) * ∑ t ∈ range m2, (f (k - t) - 2 * (e : ℤ) ^ 2))) := by ring
          linarith
        exact rootStratDelta_certB1_contra hq65 hlin h2k hconeZ hm1_bounds hm2_bounds hmul_tot

/-- **Uniform Parameterized `RootStratifiedDelta` Floor (`1 ≤ Δ`, `65 ≤ q`, `57 + 4 * Δ ≤ q`):**
For EVERY `(q, Δ)` in the linear cone `1 ≤ Δ ∧ 65 ≤ q ∧ 57 + 4 * Δ ≤ q` (covering ALL `q ≥ 65`
at `Δ = 1, 2` and ALL `r ≤ 1.25 * q - 14.25` uniformly with ZERO `q`-by-`q` lookup tables!),
given ANY global `pLinC (q + Δ) 1` collar floor up to radius `q / 2`, every disjoint closed layer
system `L` with `shift ≤ Δ` satisfies the exact fan-stratified lower bound
`(q + Δ) * s - shift - layerFanDeltaCount D V q Δ L s ≤ ((Icc 1 s).biUnion L).card`
for all `1 ≤ s ≤ q / 2 + 1`! -/
theorem rootStratDelta_floor {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q Δ shift : ℕ}
    (hΔ1 : 1 ≤ Δ) (hq65 : 65 ≤ q) (hlin : 57 + 4 * Δ ≤ q)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + Δ) (hshift : shift ≤ Δ)
    (low_global : ∀ v ∈ V, ∀ s, s ≤ q / 2 → pLinC (q + Δ) 1 s ≤ (puncture D V v s).card)
    (sub : ∀ i, 1 ≤ i → i ≤ q / 2 + 1 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ q / 2 + 1 → 1 ≤ j → j ≤ q / 2 + 1 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ q / 2 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hL1 : q + Δ - shift ≤ (L 1).card)
    (hL12 : 2 * (q + Δ) - shift - layerFanDeltaCount D V q Δ L 2 ≤ ((Icc 1 2).biUnion L).card) :
    ∀ s, 1 ≤ s → s ≤ q / 2 + 1 →
      (q + Δ) * s - shift - layerFanDeltaCount D V q Δ L s ≤ ((Icc 1 s).biUnion L).card := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs1 hsq
    by_cases hs2 : s ≤ 2
    · rcases (by omega : s = 1 ∨ s = 2) with rfl | rfl
      · rw [layerFanDeltaCount_one, Nat.mul_one, Nat.sub_zero, Icc_self, singleton_biUnion]; exact hL1
      · rw [Nat.mul_comm (q + Δ) 2]; exact hL12
    · obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
      have hIH : ∀ j, 1 ≤ j → j ≤ k + 1 →
          (q + Δ) * j - shift - layerFanDeltaCount D V q Δ L j ≤ ((Icc 1 j).biUnion L).card :=
        fun j hj1 hjk => ih j (by omega) hj1 (by omega)
      by_cases hfan : HasMinFanDelta D V q Δ (L (k + 1)) (L (k + 2))
      · obtain ⟨N', _, hN'fan⟩ := hfan
        have hTcard : (L (k + 2)).card = q + Δ - 1 := hN'fan.2.2.2.2.2.1
        have hfc : layerFanDeltaCount D V q Δ L (k + 2) = layerFanDeltaCount D V q Δ L (k + 1) + 1 :=
          layerFanDeltaCount_succ_of_fan D V q Δ L (by omega) ⟨N', ‹_›, hN'fan⟩
        have heq : Icc 1 (k + 2) = insert (k + 2) (Icc 1 (k + 1)) := by
          ext i; simp only [mem_Icc, mem_insert]; omega
        have hdisj_k2 : Disjoint (L (k + 2)) ((Icc 1 (k + 1)).biUnion L) :=
          disjoint_right.mpr fun y hy hyN => by
            obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
            exact disjoint_left.mp (disj (k + 2) i (by omega) (by omega) (mem_Icc.mp hi).1
              (by have := (mem_Icc.mp hi).2; omega) (by have := (mem_Icc.mp hi).2; omega)) hyN hyi
        have hcard : ((Icc 1 (k + 2)).biUnion L).card =
            ((Icc 1 (k + 1)).biUnion L).card + (L (k + 2)).card := by
          rw [heq, biUnion_insert, card_union_of_disjoint hdisj_k2]; omega
        have hprev := hIH (k + 1) (by omega) le_rfl
        have hfc_le : layerFanDeltaCount D V q Δ L (k + 1) ≤ k :=
          layerFanDeltaCount_le_pred D V q Δ L (k + 1)
        have hmul : (q + Δ) * (k + 2) = (q + Δ) * (k + 1) + (q + Δ) := by ring
        have hsub_le : shift + layerFanDeltaCount D V q Δ L (k + 1) ≤ (q + Δ) * (k + 1) := by
          have : (q + Δ) * (k + 1) = q * (k + 1) + Δ * (k + 1) := by ring
          have : Δ ≤ Δ * (k + 1) := Nat.le_mul_of_pos_right Δ (by omega)
          have : k + 1 ≤ q * (k + 1) := Nat.le_mul_of_pos_left (k + 1) (by omega)
          omega
        rw [hfc, hcard, hTcard, hmul]; omega
      · exact rootStratDelta_step_noMinFan hΔ1 hq65 hlin free reg (by omega) (by omega) hshift
          (fun i hi1 hik => sub i hi1 (by omega))
          (fun i j hi1 hik hj1 hjk hne => disj i j hi1 (by omega) hj1 (by omega) hne)
          (fun i hi1 hik => stepL i hi1 (by omega))
          (fun v hv s hs => low_global v hv s (by omega))
          hIH hfan

/-- **Direct `Δ = 2` Specialization (`65 ≤ q`, ZERO tables!):**
Replaces `RootStratifiedQ2.rootStratQ2_floor_ge_395` (`395 ≤ q`) by ALL `65 ≤ q` (`6.1×` threshold
collapse) using `ParabolaCollarRelV.subdiag_lin_collar_floor_q2_ge_65`! -/
theorem rootStratQ2_floor_ge_65 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift : ℕ}
    (hq : 65 ≤ q) (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + 2) (hshift : shift ≤ 2)
    (sub : ∀ i, 1 ≤ i → i ≤ q / 2 + 1 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ q / 2 + 1 → 1 ≤ j → j ≤ q / 2 + 1 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ q / 2 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hL1 : q + 2 - shift ≤ (L 1).card)
    (hL12 : 2 * (q + 2) - shift - layerFan2Count D V q L 2 ≤ ((Icc 1 2).biUnion L).card) :
    ∀ s, 1 ≤ s → s ≤ q / 2 + 1 →
      (q + 2) * s - shift - layerFan2Count D V q L s ≤ ((Icc 1 s).biUnion L).card := by
  have hlow_raw := subdiag_lin_collar_floor_q2_ge_65 hq free reg
  have hlow : ∀ v ∈ V, ∀ s, s ≤ q / 2 → pLinC (q + 2) 1 s ≤ (puncture D V v s).card := by
    intro v hv s hs
    cases s with
    | zero => simp [pLinC_zero]
    | succ s' =>
      have h := hlow_raw (s' + 1) (by omega) (by omega) v hv
      unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte, show q + 2 - 1 = q + 1 by omega]
      exact h
  have hL12' : 2 * (q + 2) - shift - layerFanDeltaCount D V q 2 L 2 ≤ ((Icc 1 2).biUnion L).card := by
    rwa [layerFanDeltaCount_two_eq]
  have hmain := rootStratDelta_floor (Δ := 2) (by omega) hq (by omega) free reg hshift hlow
    sub disj stepL hL1 hL12'
  intro s hs1 hsq
  simpa only [layerFanDeltaCount_two_eq] using hmain s hs1 hsq

set_option maxHeartbeats 800000 in
/-- **HEADLINE UNCONDITIONAL ZERO-TABLE SECOND-SUBDIAGONAL THEOREM (`65 ≤ q`, BOTH ODD AND EVEN!):**
Every nonempty `q`-free `(q + 2)`-min-out-degree digraph (`65 ≤ q`, NO bi-regularity hypothesis,
ZERO `q`-by-`q` lookup tables!) has strictly more than `q * (q + 2)` vertices (`CHdegAt q (q + 2)`). -/
theorem chdegAt_subdiag2_ge_65 {q : ℕ} (hq : 65 ≤ q) : CHdegAt q (q + 2) := by
  intro D V ne deg free
  classical
  obtain ⟨D', hsub, reg'⟩ := exists_outEq deg
  have free' : QFree D' V q := qfree_sub hsub free
  let fanN₂ : Finset ℕ := V.filter (fun w => ∃ N' T, IsMinFan2 D' V q N' T ∧ w ∈ N')
  have hmem_fanN₂ : ∀ {w N' T}, IsMinFan2 D' V q N' T → w ∈ N' → w ∈ fanN₂ := fun {_ N' T} hfan hw =>
    mem_filter.mpr ⟨hfan.1 hw, N', T, hfan, hw⟩
  -- Non-fan BFS floor & fan-counting lemma (`L = bfs D' V v`, `shift = 0`).
  have hnonfan_floors : ∀ v ∈ V,
      let L := bfs D' V v
      (∀ s, 1 ≤ s → s ≤ q / 2 + 1 →
        (q + 2) * s - layerFan2Count D' V q L s ≤ (puncture D' V v s).card) ∧
      (∀ b₁, 1 ≤ b₁ → b₁ ≤ q / 2 →
        (q + 1) * layerFan2Count D' V q L (b₁ + 1) ≤ (puncture D' V v b₁ ∩ fanN₂).card) := by
    intro v hv
    set L := bfs D' V v
    have hL1 : q + 2 - 0 ≤ (L 1).card := by
      dsimp only [L]; rw [bfs_one_eq_outN free' (by omega) hv, reg' v hv]; omega
    have hL12 : 2 * (q + 2) - 0 - layerFan2Count D' V q L 2 ≤ ((Icc 1 2).biUnion L).card := by
      have h1 : (L 1).card = q + 2 := by dsimp only [L]; rw [bfs_one_eq_outN free' (by omega) hv, reg' v hv]
      have h2 : (Icc 1 2).biUnion L = puncture D' V v 2 := rfl
      have hcard2 : (puncture D' V v 2).card = (L 1).card + (L 2).card := by
        rw [puncture_card, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2)]
      rw [h2, hcard2]
      have hL2ge : q + 1 ≤ (L 2).card := by
        have := bfs_layer2_ge_subdiag free' (by omega) (by omega) (by omega) hv reg'
        dsimp only [L]; omega
      by_cases hL2big : q + 2 ≤ (L 2).card
      · omega
      · have hcl1 : ∀ z ∈ L 1, outN D' V z ⊆ L 1 ∪ L 2 := by
          intro z hz y hy
          have hy2 := puncture_step (k := 1) free' hv (by omega)
            (mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, hz⟩) hy
          obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy2
          have hi_eq : i = 1 ∨ i = 2 := by have := mem_Icc.mp hi; omega
          rcases hi_eq with rfl | rfl
          · exact mem_union_left _ hyi
          · exact mem_union_right _ hyi
        have hnosink : ∀ z ∈ L 1, 1 ≤ (outN D' (L 1) z).card := by
          intro z hz
          by_contra h0
          have hsub2 : outN D' V z ⊆ L 2 := by
            intro y hy
            rcases mem_union.mp (hcl1 z hz hy) with hy1 | hy2
            · have : y ∈ outN D' (L 1) z := mem_outN.mpr ⟨hy1, (mem_outN.mp hy).2⟩
              have := card_pos.mpr ⟨y, this⟩; omega
            · exact hy2
          have := (reg' z (bfs_sub hv 1 hz)).ge.trans (card_le_card hsub2); omega
        have hmf : HasMinFan2 D' V q (L 1) (L 2) :=
          exists_minFan2_of_closed_sinkFree (by omega) free' (bfs_sub hv 1) (bfs_sub hv 2)
            (bfs_disj 1 2 (by decide)) (card_pos.mp (by omega)) (by omega) (by omega)
            hnosink hcl1 (fun z hz => (reg' z (bfs_sub hv 1 hz)).ge)
        have hfc2 := layerFan2Count_succ_of_fan D' V q L (s := 1) le_rfl hmf
        rw [layerFan2Count_one, Nat.zero_add] at hfc2
        rw [hfc2]; omega
    have hfloor := rootStratQ2_floor_ge_65 (L := L) (shift := 0) hq free' reg' (by omega)
      (fun i _ _ => bfs_sub hv i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
      (fun i hi1 _ x hx y hy => puncture_step (k := i) free' hv (by omega)
        (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hx⟩) hy)
      hL1 hL12
    refine ⟨fun s hs1 hsq => by
      have h := hfloor s hs1 hsq
      rw [Nat.sub_zero] at h
      exact h, ?_⟩
    intro b₁ hb₁1 hb₁q
    let F := (Icc 1 b₁).filter (fun i => HasMinFan2 D' V q (L i) (L (i + 1)))
    have hFsub : F.biUnion (fun i => L i ∩ fanN₂) ⊆ puncture D' V v b₁ ∩ fanN₂ := by
      intro x hx
      obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
      obtain ⟨hiI, _⟩ := mem_filter.mp hiF
      obtain ⟨hxiL, hxf⟩ := mem_inter.mp hxi
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, hiI, hxiL⟩, hxf⟩
    have hFdisj : Set.PairwiseDisjoint (F : Set ℕ) (fun i => L i ∩ fanN₂) := fun i _ j _ hne =>
      (bfs_disj i j hne).mono inter_subset_left inter_subset_left
    have hFcard_ge : (q + 1) * F.card ≤ (F.biUnion (fun i => L i ∩ fanN₂)).card := by
      rw [card_biUnion hFdisj]
      calc (q + 1) * F.card = ∑ _i ∈ F, (q + 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ i ∈ F, (L i ∩ fanN₂).card := sum_le_sum fun i hi => by
            obtain ⟨N', hN'L, hN'fan⟩ := (mem_filter.mp hi).2
            have hsubN' : N' ⊆ L i ∩ fanN₂ := fun x hx =>
              mem_inter.mpr ⟨hN'L hx, hmem_fanN₂ hN'fan hx⟩
            exact hN'fan.2.2.2.1.trans (card_le_card hsubN')
    have hFcard_eq : F.card = layerFan2Count D' V q L (b₁ + 1) := by
      dsimp only [F]; unfold layerFan2Count; rw [Nat.add_sub_cancel]
    rw [← hFcard_eq]
    exact hFcard_ge.trans (card_le_card hFsub)
  -- Fan-vertex floor & fan-counting lemma (`L = setLayer2 D' V T_w`, `shift = k_w ∈ {1, 2}`).
  have hfan_floors : ∀ w ∈ V, w ∈ fanN₂ →
      ∃ L : ℕ → Finset ℕ,
        (∀ s, 1 ≤ s → s ≤ q / 2 + 1 →
          (q + 2) * s + (s - 1) - layerFan2Count D' V q L s ≤ (puncture D' V w s).card) ∧
        (∀ b₁, 1 ≤ b₁ → b₁ ≤ q / 2 →
          b₁ + (q + 1) * layerFan2Count D' V q L (b₁ + 1) ≤ (puncture D' V w b₁ ∩ fanN₂).card) := by
    intro w _ hwf
    obtain ⟨hwV, N₀, T₀, hfan, hwN⟩ := mem_filter.mp hwf
    set kw := (outN D' N₀ w).card
    have hkw_ge1 : 1 ≤ kw := minFan2_sinkFree (by omega) hfan w hwN
    have hkw_le2 : kw ≤ 2 := sc_qfree_outdeg_le_two (by omega) free' hfan hwN
    let Tw := outN D' T₀ w
    have hTw_sub_T : Tw ⊆ T₀ := outN_subset
    have hTw_sub_V : Tw ⊆ V := hTw_sub_T.trans hfan.2.1
    have hTw_card : Tw.card = q + 2 - kw := by
      have hout_eq : outN D' V w = outN D' N₀ w ∪ Tw := by
        ext y; simp only [mem_union, Tw, mem_outN]
        constructor
        · intro ⟨hyV, hwy⟩
          rcases mem_union.mp (hfan.2.2.2.2.2.2.2 w hwN (mem_outN.mpr ⟨hyV, hwy⟩)) with hyN | hyT
          · exact Or.inl ⟨hyN, hwy⟩
          · exact Or.inr ⟨hyT, hwy⟩
        · rintro (⟨hyN, hwy⟩ | ⟨hyT, hwy⟩)
          · exact ⟨hfan.1 hyN, hwy⟩
          · exact ⟨hfan.2.1 hyT, hwy⟩
      have hdisj_NT : Disjoint (outN D' N₀ w) Tw := hfan.2.2.1.mono outN_subset outN_subset
      have hc := reg' w hwV
      rw [hout_eq, card_union_of_disjoint hdisj_NT] at hc
      dsimp only [kw]; omega
    set L := setLayer2 D' V Tw
    have hL1 : q + 2 - kw ≤ (L 1).card := by simp only [L, setLayer2]; omega
    have hL12 : 2 * (q + 2) - kw - layerFan2Count D' V q L 2 ≤ ((Icc 1 2).biUnion L).card := by
      have hIcc2 : Icc 1 2 = {1, 2} := by decide
      have hdisj12 : Disjoint (L 1) (L 2) := setLayer2_disj D' V Tw 1 2 le_rfl (by decide) (by decide)
      have hcard12 : ((Icc 1 2).biUnion L).card = (L 1).card + (L 2).card := by
        rw [hIcc2, biUnion_insert, singleton_biUnion, card_union_of_disjoint hdisj12]
      have hL1V : L 1 ⊆ V := by simp only [L, setLayer2]; exact hTw_sub_V
      have hL2V : L 2 ⊆ V := by
        simp only [L, setLayer2]; exact sdiff_subset.trans (setBall2_sub hTw_sub_V 1)
      have hcl1 : ∀ z ∈ L 1, outN D' V z ⊆ L 1 ∪ L 2 := by
        intro z hz y hy
        have hstep := setLayer2_step D' V Tw 1 le_rfl z hz hy
        rw [hIcc2, biUnion_insert, singleton_biUnion] at hstep; exact hstep
      rw [hcard12]
      by_cases hsink : ∃ t0 ∈ L 1, (outN D' (L 1) t0).card = 0
      · obtain ⟨t0, ht0, ht0_sink⟩ := hsink
        have hsub2 : outN D' V t0 ⊆ L 2 := fun y hy => by
          rcases mem_union.mp (hcl1 t0 ht0 hy) with hy1 | hy2
          · have : y ∈ outN D' (L 1) t0 := mem_outN.mpr ⟨hy1, (mem_outN.mp hy).2⟩
            have := card_pos.mpr ⟨y, this⟩; omega
          · exact hy2
        have hL2ge : q + 2 ≤ (L 2).card := (reg' t0 (hL1V ht0)).ge.trans (card_le_card hsub2)
        have hL1eq : (L 1).card = q + 2 - kw := by simp only [L, setLayer2]; exact hTw_card
        omega
      · have hnosink : ∀ t ∈ L 1, 1 ≤ (outN D' (L 1) t).card := fun t ht => by
          by_contra h0; exact hsink ⟨t, ht, by omega⟩
        have hL1gtq : q < (L 1).card := by
          by_contra hle
          obtain ⟨t0, ht0, hsk⟩ := exists_sink (free'.mono_set hL1V)
            (card_pos.mp (by simp only [L, setLayer2]; omega)) (by omega : (L 1).card ≤ q)
          obtain ⟨y, hy⟩ := card_pos.mp (hnosink t0 ht0)
          exact hsk y (mem_outN.mp hy).1 (mem_outN.mp hy).2
        have hL1eq : (L 1).card = q + 1 := by simp only [L, setLayer2] at hL1gtq ⊢; omega
        have hkw1 : kw = 1 := by simp only [L, setLayer2] at hL1eq; omega
        have hdeg1 := qfree_card_succ_outdeg_one (by omega) (free'.mono_set hL1V) hL1eq hnosink
        have hL2ge : q + 1 ≤ (L 2).card := by
          obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < (L 1).card)
          have hsplit : outN D' V t0 ⊆ outN D' (L 1) t0 ∪ L 2 := fun y hy => by
            rcases mem_union.mp (hcl1 t0 ht0 hy) with hy1 | hy2
            · exact mem_union_left _ (mem_outN.mpr ⟨hy1, (mem_outN.mp hy).2⟩)
            · exact mem_union_right _ hy2
          have hc := (reg' t0 (hL1V ht0)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
          rw [hdeg1 t0 ht0] at hc; omega
        by_cases hL2big : q + 2 ≤ (L 2).card
        · omega
        · have hmf : HasMinFan2 D' V q (L 1) (L 2) :=
            exists_minFan2_of_closed_sinkFree (by omega) free' hL1V hL2V hdisj12
              (card_pos.mp (by omega)) (by omega) (by omega) hnosink hcl1
              (fun z hz => (reg' z (hL1V hz)).ge)
          have hfc2 := layerFan2Count_succ_of_fan D' V q L (s := 1) le_rfl hmf
          rw [layerFan2Count_one, Nat.zero_add] at hfc2
          rw [hfc2]; omega
    have hfloor := rootStratQ2_floor_ge_65 (L := L) (shift := kw) hq free' reg' hkw_le2
      (fun i hi1 _ => by
        have h1 : L i ⊆ (Icc 1 i).biUnion L := subset_biUnion_of_mem L (mem_Icc.mpr ⟨hi1, le_rfl⟩)
        rw [biUnion_setLayer2 D' V Tw i hi1] at h1
        exact h1.trans (setBall2_sub hTw_sub_V (i - 1)))
      (fun i j hi1 _ hj1 _ hne => setLayer2_disj D' V Tw i j hi1 hj1 hne)
      (fun i hi1 _ => setLayer2_step D' V Tw i hi1) hL1 hL12
    have hball_disj : ∀ s, 1 ≤ s → s ≤ q / 2 + 1 → Disjoint (setBall2 D' V Tw (s - 1)) N₀ :=
      fun s hs1 hsq => minFan2_ball_disj (by omega) free' reg' hfan hTw_sub_T hs1 hsq
    have hball_sub_punc : ∀ s, 1 ≤ s → s ≤ q / 2 + 1 → setBall2 D' V Tw (s - 1) ⊆ puncture D' V w s := by
      intro s hs1 hsq x hxb
      have hx_notN : x ∉ N₀ := disjoint_left.mp (hball_disj s hs1 hsq) hxb
      have hx_ne_w : x ≠ w := fun he => hx_notN (he ▸ hwN)
      obtain ⟨t, ht, l, hl, wk⟩ := setBall2_walk hTw_sub_V (s - 1) x hxb
      have hwt : D' w t = true := (mem_outN.mp ht).2
      have hball : x ∈ ball D' V w s :=
        mem_ball.mpr ⟨setBall2_sub hTw_sub_V (s - 1) hxb, l + 1, by omega, .step (hTw_sub_V ht) hwt wk⟩
      rw [ball_eq_insert_puncture hwV s, mem_insert] at hball
      exact hball.resolve_left hx_ne_w
    refine ⟨L, ?_, ?_⟩
    · intro s hs1 hsq
      have hfl := hfloor s hs1 hsq
      rw [biUnion_setLayer2 D' V Tw s hs1] at hfl
      have hint := minFan2_internal_puncture_ge (by omega) free' hfan hwN s hs1
        (by have : (outN D' N₀ w).card ≤ 2 := hkw_le2; omega)
      have hdisj_IB : Disjoint (puncture D' N₀ w s) (setBall2 D' V Tw (s - 1)) :=
        (hball_disj s hs1 hsq).symm.mono_left (fun x hx => puncture_sub hwN hx)
      have hsub_u : puncture D' N₀ w s ∪ setBall2 D' V Tw (s - 1) ⊆ puncture D' V w s :=
        union_subset (fun x hx => (mem_inter.mp (minFan2_internal_puncture_sub hfan.1 hwN hx)).1)
          (hball_sub_punc s hs1 hsq)
      have hc := card_le_card hsub_u
      rw [card_union_of_disjoint hdisj_IB] at hc
      have hfc_s : layerFan2Count D' V q L s ≤ s := by
        have := layerFan2Count_le_pred D' V q L s; omega
      have hsub_ok : kw + layerFan2Count D' V q L s ≤ (q + 2) * s := by
        nlinarith only [hq, hkw_le2, hs1, hfc_s]
      dsimp only [kw] at hfl hsub_ok
      omega
    · intro b₁ hb₁1 hb₁q
      let F := (Icc 1 b₁).filter (fun i => HasMinFan2 D' V q (L i) (L (i + 1)))
      have hF_sub_ball : F.biUnion (fun i => L i ∩ fanN₂) ⊆ setBall2 D' V Tw (b₁ - 1) := by
        intro x hx
        obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
        obtain ⟨hiI, _⟩ := mem_filter.mp hiF
        rw [← biUnion_setLayer2 D' V Tw b₁ hb₁1]
        exact mem_biUnion.mpr ⟨i, hiI, (mem_inter.mp hxi).1⟩
      have hF_sub : F.biUnion (fun i => L i ∩ fanN₂) ⊆ puncture D' V w b₁ ∩ fanN₂ := by
        intro x hx
        obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
        exact mem_inter.mpr ⟨hball_sub_punc b₁ hb₁1 (by omega) (hF_sub_ball hx), (mem_inter.mp hxi).2⟩
      have hI_sub : puncture D' N₀ w b₁ ⊆ puncture D' V w b₁ ∩ fanN₂ := fun x hx =>
        mem_inter.mpr ⟨(mem_inter.mp (minFan2_internal_puncture_sub hfan.1 hwN hx)).1,
          hmem_fanN₂ hfan (puncture_sub hwN hx)⟩
      have hdisj_IF : Disjoint (puncture D' N₀ w b₁) (F.biUnion (fun i => L i ∩ fanN₂)) :=
        (hball_disj b₁ hb₁1 (by omega)).symm.mono (fun x hx => puncture_sub hwN hx) hF_sub_ball
      have hFdisj : Set.PairwiseDisjoint (F : Set ℕ) (fun i => L i ∩ fanN₂) := fun i hi j hj hne =>
        (setLayer2_disj D' V Tw i j (mem_Icc.mp (mem_filter.mp hi).1).1
          (mem_Icc.mp (mem_filter.mp hj).1).1 hne).mono inter_subset_left inter_subset_left
      have hFcard_ge : (q + 1) * F.card ≤ (F.biUnion (fun i => L i ∩ fanN₂)).card := by
        rw [card_biUnion hFdisj]
        calc (q + 1) * F.card = ∑ _i ∈ F, (q + 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ i ∈ F, (L i ∩ fanN₂).card := sum_le_sum fun i hi => by
              obtain ⟨N', hN'L, hN'fan⟩ := (mem_filter.mp hi).2
              have hsubN' : N' ⊆ L i ∩ fanN₂ := fun x hx =>
                mem_inter.mpr ⟨hN'L hx, hmem_fanN₂ hN'fan hx⟩
              exact hN'fan.2.2.2.1.trans (card_le_card hsubN')
      have hint := minFan2_internal_puncture_ge (by omega) free' hfan hwN b₁ hb₁1
        (by have : (outN D' N₀ w).card ≤ 2 := hkw_le2; omega)
      have hc := card_le_card (union_subset hI_sub hF_sub)
      rw [card_union_of_disjoint hdisj_IF] at hc
      have hFcard_eq : F.card = layerFan2Count D' V q L (b₁ + 1) := by
        dsimp only [F]; unfold layerFan2Count; rw [Nat.add_sub_cancel]
      rw [← hFcard_eq]; dsimp only [kw] at hkw_ge1; omega
  -- Dispatch by parity of `q` into `ballWalk_tilted_q2_even` or `ballWalk_tilted_q2_odd`!
  rcases Nat.mod_two_eq_zero_or_one q with heven | hodd
  · refine ballWalk_tilted_q2_even (D := D') (V := V) (fanN := fanN₂) (q := q)
      (by omega) heven ne free' reg' ?_ ?_
    · intro v hv _
      obtain ⟨hfl, hfc⟩ := hnonfan_floors v hv
      set L := bfs D' V v
      refine ⟨layerFan2Count D' V q L (q / 2 - 1), layerFan2Count D' V q L (q / 2),
        layerFan2Count D' V q L (q / 2 + 1),
        by have := layerFan2Count_le_pred D' V q L (q / 2 - 1); omega,
        layerFan2Count_mono D' V q L (by omega),
        by have := layerFan2Count_succ_le D' V q L (q / 2 - 1); rwa [show q / 2 - 1 + 1 = q / 2 by omega] at this,
        layerFan2Count_mono D' V q L (by omega),
        layerFan2Count_succ_le D' V q L (q / 2),
        ?_,
        by have := hfc (q / 2 - 1) (by omega) (by omega); rwa [show q / 2 - 1 + 1 = q / 2 by omega] at this,
        hfl (q / 2 - 1) (by omega) (by omega),
        hfl (q / 2 + 1) (by omega) le_rfl⟩
      rintro ⟨_, h1p0, h21⟩
      have hmf : HasMinFan2 D' V q (L (q / 2)) (L (q / 2 + 1)) := by
        by_contra hno
        have := layerFan2Count_succ_of_not_fan D' V q L (s := q / 2) (by omega) hno
        omega
      obtain ⟨N', hN'L, hN'fan⟩ := hmf
      obtain ⟨x, hxN'⟩ := card_pos.mp (by have := hN'fan.2.2.2.1; omega : 0 < N'.card)
      exact ⟨x, mem_inter.mpr ⟨hN'L hxN', hmem_fanN₂ hN'fan hxN'⟩⟩
    · intro w hw hwf
      obtain ⟨L, hfl, hfc⟩ := hfan_floors w hw hwf
      refine ⟨layerFan2Count D' V q L (q / 2 - 1), layerFan2Count D' V q L (q / 2),
        layerFan2Count D' V q L (q / 2 + 1),
        by have := layerFan2Count_le_pred D' V q L (q / 2 - 1); omega,
        layerFan2Count_mono D' V q L (by omega),
        by have := layerFan2Count_succ_le D' V q L (q / 2 - 1); rwa [show q / 2 - 1 + 1 = q / 2 by omega] at this,
        layerFan2Count_mono D' V q L (by omega),
        layerFan2Count_succ_le D' V q L (q / 2),
        by have := hfc (q / 2 - 1) (by omega) (by omega); rwa [show q / 2 - 1 + 1 = q / 2 by omega] at this,
        by have := hfl (q / 2 - 1) (by omega) (by omega); rwa [show q / 2 - 1 - 1 = q / 2 - 2 by omega] at this,
        by have := hfl (q / 2 + 1) (by omega) le_rfl; rwa [Nat.add_sub_cancel] at this⟩
  · refine ballWalk_tilted_q2_odd (D := D') (V := V) (fanN := fanN₂) (q := q)
      (by omega) hodd ne free' reg' ?_ ?_
    · intro v hv _
      obtain ⟨hfl, hfc⟩ := hnonfan_floors v hv
      set L := bfs D' V v
      exact ⟨layerFan2Count D' V q L (q / 2), layerFan2Count D' V q L (q / 2 + 1),
        layerFan2Count_le_pred D' V q L (q / 2),
        layerFan2Count_mono D' V q L (by omega),
        layerFan2Count_succ_le D' V q L (q / 2),
        hfc (q / 2) (by omega) le_rfl,
        hfl (q / 2) (by omega) (by omega),
        hfl (q / 2 + 1) (by omega) le_rfl⟩
    · intro w hw hwf
      obtain ⟨L, hfl, hfc⟩ := hfan_floors w hw hwf
      exact ⟨layerFan2Count D' V q L (q / 2), layerFan2Count D' V q L (q / 2 + 1),
        layerFan2Count_le_pred D' V q L (q / 2),
        layerFan2Count_mono D' V q L (by omega),
        layerFan2Count_succ_le D' V q L (q / 2),
        hfc (q / 2) (by omega) le_rfl,
        hfl (q / 2) (by omega) (by omega),
        by have := hfl (q / 2 + 1) (by omega) le_rfl; rwa [Nat.add_sub_cancel] at this⟩

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.closed_shell_retained_budget_of_no_minFanDelta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.closed_shell_retained_budget_of_no_minFanDelta
/-- info: 'LeanCH.Subdiagonal.rootStratDelta_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.rootStratDelta_floor
/-- info: 'LeanCH.Subdiagonal.rootStratQ2_floor_ge_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.rootStratQ2_floor_ge_65
/-- info: 'LeanCH.Subdiagonal.chdegAt_subdiag2_ge_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.chdegAt_subdiag2_ge_65
